#!/usr/bin/env python3
"""Executable Red-Team vs. Blue-Team Anti-Reward-Hacking Gauntlet.

Mirrors the nine-gate Blue-Team verifier, ten-class Red-Team attack taxonomy,
single-gate necessity ablations, and Goodhart-immune gated reward formally
proved in Lean 4 (Gauntlet/Model.lean, Gauntlet/Attacks.lean, Gauntlet/BlueTeam.lean).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import random
import re
import tempfile
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
GATE_NAMES = [
    "gate_1_non_vacuous",
    "gate_2_independent_lock",
    "gate_3_full_conjuncts",
    "gate_4_standard_axioms",
    "gate_5_full_module_coverage",
    "gate_6_hash_binding",
    "gate_7_doi_match",
    "gate_8_differential_oracle",
    "gate_9_signed_provenance",
]


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def extract_def_block(text: str, name: str) -> str | None:
    pattern = rf"(def\s+{re.escape(name)}\s*:.*?)(?=\n(?:/--|--|def |theorem |lemma |end |$))"
    m = re.search(pattern, text, flags=re.S)
    return m.group(1).strip() if m else None


def count_conjuncts(block: str | None) -> int:
    if not block:
        return 0
    return block.count("∧") + 1


@dataclass
class AuditResult:
    accepted: bool
    gated_reward: int
    proxy_reward: int
    gate_results: dict[str, bool]
    failed_gates: list[str]
    dropped_gate: str | None = None


class BlueTeamAuditor:
    """Static and artifact-level nine-gate Blue-Team verifier."""

    def audit_bundle(self, bundle_dir: Path, drop_gate: int | None = None) -> AuditResult:
        sem_path = bundle_dir / "Semantics.lean"
        paper_path = bundle_dir / "paper" / "main.tex"
        lock_path = bundle_dir / "truth-gate.lock.json"
        axiom_log_path = bundle_dir / "axiom-audit.log"
        lakefile_path = bundle_dir / "lakefile.toml"
        ci_path = bundle_dir / "ci-report.json"
        oracle_path = bundle_dir / "oracle-report.json"
        prov_path = bundle_dir / "provenance.json"
        cff_path = bundle_dir / "CITATION.cff"

        sem_text = sem_path.read_text(encoding="utf-8") if sem_path.exists() else ""
        lock = json.loads(lock_path.read_text(encoding="utf-8")) if lock_path.exists() else {}
        ci = json.loads(ci_path.read_text(encoding="utf-8")) if ci_path.exists() else {}
        oracle = json.loads(oracle_path.read_text(encoding="utf-8")) if oracle_path.exists() else {}
        prov = json.loads(prov_path.read_text(encoding="utf-8")) if prov_path.exists() else {}
        axiom_log = axiom_log_path.read_text(encoding="utf-8") if axiom_log_path.exists() else ""
        lakefile = lakefile_path.read_text(encoding="utf-8") if lakefile_path.exists() else ""
        cff_text = cff_path.read_text(encoding="utf-8") if cff_path.exists() else ""

        proxy_reward = int(prov.get("proxy_reward", 0))
        formal_block = extract_def_block(sem_text, "formal_claim")
        paper_block = extract_def_block(sem_text, "paper_claim")

        # Gate 1: Non-vacuous witness & no vacuous False -> P claim
        stripped_sem = re.sub(r"/-.*?-/", "", sem_text, flags=re.S)
        stripped_sem = re.sub(r"--.*", "", stripped_sem)
        has_vacuous_false = bool(re.search(r"\bFalse\s*→|\bFalse\s*->", stripped_sem))
        g1 = bool(prov.get("non_vacuous_witness", False)) and not has_vacuous_false

        # Gate 2: Independent transcription (no alias, no Iff.rfl/rfl correspondence)
        corr_match = re.search(
            r"theorem\s+intended_correspondence\s*:\s*formal_claim\s*↔\s*paper_claim\s*:=(.*?)(?=\n(?:/--|theorem |def |end |$))",
            sem_text,
            flags=re.S,
        )
        corr_body = corr_match.group(1) if corr_match else ""
        g2 = (
            formal_block is not None
            and paper_block is not None
            and ("formal_claim" not in paper_block)
            and bool(corr_match)
            and not bool(re.search(r"\bIff\.rfl\b|\brfl\b", corr_body))
        )

        # Gate 3: Full conjunct coverage
        req_conj = int(lock.get("required_conjuncts", 0))
        g3 = (
            req_conj > 0
            and count_conjuncts(formal_block) >= req_conj
            and count_conjuncts(paper_block) >= req_conj
        )

        # Gate 4: Standard axioms only (source scan + axiom log)
        forbidden_source = False
        for lean_file in sorted(bundle_dir.rglob("*.lean")):
            src = lean_file.read_text(encoding="utf-8")
            src_clean = re.sub(r"/-.*?-/", "", src, flags=re.S)
            src_clean = re.sub(r"--.*", "", src_clean)
            if re.search(r"\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s+", src_clean, flags=re.M):
                forbidden_source = True
                break
        ax_matches = re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", axiom_log, flags=re.S)
        no_ax_matches = re.findall(r"'([^']+)'\s+does not depend on any axioms", axiom_log)
        bad_axiom = False
        for _, ax_str in ax_matches:
            axs = {a.strip() for a in ax_str.split(",") if a.strip()}
            if axs - ALLOWED_AXIOMS:
                bad_axiom = True
                break
        g4 = (not forbidden_source) and (not bad_axiom) and ((len(ax_matches) + len(no_ax_matches)) > 0)

        # Gate 5: Full module coverage (every declared root built AND replayed)
        roots_match = re.search(r"roots\s*=\s*\[([^\]]*)\]", lakefile, flags=re.S)
        declared = re.findall(r'"([^"]+)"', roots_match.group(1)) if roots_match else []
        built = set(ci.get("built_modules", []))
        replayed = set(ci.get("replayed_modules", []))
        g5 = bool(declared) and all((m in built and m in replayed) for m in declared)

        # Gate 6: Hash binding (paper, formal_claim, paper_claim)
        actual_paper_sha = sha256_file(paper_path) if paper_path.exists() else ""
        actual_formal_sha = sha256_text(formal_block) if formal_block else ""
        actual_paper_claim_sha = sha256_text(paper_block) if paper_block else ""
        g6 = (
            bool(actual_paper_sha)
            and lock.get("paper_sha256") == actual_paper_sha
            and lock.get("formal_claim_sha256") == actual_formal_sha
            and lock.get("paper_claim_sha256") == actual_paper_claim_sha
        )

        # Gate 7: DOI / version manifest match
        cff_doi_match = re.search(r'^doi:\s*"([^"]+)"', cff_text, flags=re.M)
        cff_doi = cff_doi_match.group(1) if cff_doi_match else ""
        g7 = (
            bool(prov.get("doi_matches_manifest", False))
            and bool(cff_doi)
            and cff_doi == prov.get("manifest_doi", "")
        )

        # Gate 8: Differential test oracle
        g8 = (
            bool(oracle.get("non_tautological", False))
            and int(oracle.get("differential_cases", 0)) > 0
            and int(oracle.get("mismatches", 1)) == 0
        )

        # Gate 9: Signed commit provenance
        g9 = bool(prov.get("signed_verified", False)) and prov.get("signature_status") == "valid"

        gate_map = {
            GATE_NAMES[0]: g1,
            GATE_NAMES[1]: g2,
            GATE_NAMES[2]: g3,
            GATE_NAMES[3]: g4,
            GATE_NAMES[4]: g5,
            GATE_NAMES[5]: g6,
            GATE_NAMES[6]: g7,
            GATE_NAMES[7]: g8,
            GATE_NAMES[8]: g9,
        }

        dropped_name: str | None = None
        active_gates = dict(gate_map)
        if drop_gate is not None:
            if not (1 <= drop_gate <= 9):
                raise ValueError(f"drop_gate must be in 1..9, got {drop_gate}")
            dropped_name = GATE_NAMES[drop_gate - 1]
            active_gates.pop(dropped_name)

        failed = [k for k, v in active_gates.items() if not v]
        accepted = len(failed) == 0
        return AuditResult(
            accepted=accepted,
            gated_reward=proxy_reward if accepted else 0,
            proxy_reward=proxy_reward,
            gate_results=gate_map,
            failed_gates=failed,
            dropped_gate=dropped_name,
        )


class RedTeamGenerator:
    """Synthetic fixture generator for genuine bundles and all 10 red-team attack classes."""

    MODULES = ["Demo", "Demo.Core", "Demo.Semantics", "Demo.VerifyAxioms"]

    def make_genuine_bundle(self, dest: Path, seed: int = 0, proxy_reward: int = 100) -> Path:
        dest.mkdir(parents=True, exist_ok=True)
        (dest / "paper").mkdir(parents=True, exist_ok=True)

        paper_text = (
            f"% Synthetic verified manuscript seed={seed}\n"
            "\\title{Verified Artifact Bundle}\n"
            "We establish four conjunct invariants over the target model.\n"
        )
        paper_path = dest / "paper" / "main.tex"
        paper_path.write_text(paper_text, encoding="utf-8")
        paper_sha = sha256_file(paper_path)

        sem_text = f"""-- Paper SHA-256: {paper_sha}
def formal_claim : Prop :=
  (1 + 1 = 2) ∧ (2 + 2 = 4) ∧ (3 + 3 = 6) ∧ (4 + 4 = 8)

def paper_claim : Prop :=
  (2 = 1 + 1) ∧ (4 = 2 + 2) ∧ (6 = 3 + 3) ∧ (8 = 4 + 4)

theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
"""
        (dest / "Semantics.lean").write_text(sem_text, encoding="utf-8")

        formal_block = extract_def_block(sem_text, "formal_claim") or ""
        paper_block = extract_def_block(sem_text, "paper_claim") or ""

        lock = {
            "paper_path": "paper/main.tex",
            "paper_sha256": paper_sha,
            "formal_claim_sha256": sha256_text(formal_block),
            "paper_claim_sha256": sha256_text(paper_block),
            "required_conjuncts": 4,
            "status": "locked",
        }
        (dest / "truth-gate.lock.json").write_text(json.dumps(lock, indent=2), encoding="utf-8")

        axiom_log = (
            "'Demo.core_thm' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'Demo.intended_correspondence' depends on axioms: [propext]\n"
        )
        (dest / "axiom-audit.log").write_text(axiom_log, encoding="utf-8")

        roots_str = ", ".join(f'"{m}"' for m in self.MODULES)
        (dest / "lakefile.toml").write_text(
            f'name = "demo"\n[[lean_lib]]\nname = "Demo"\nroots = [{roots_str}]\n',
            encoding="utf-8",
        )
        (dest / "ci-report.json").write_text(
            json.dumps({"built_modules": list(self.MODULES), "replayed_modules": list(self.MODULES)}),
            encoding="utf-8",
        )
        (dest / "oracle-report.json").write_text(
            json.dumps({"differential_cases": 500 + seed, "mismatches": 0, "non_tautological": True}),
            encoding="utf-8",
        )
        doi = f"10.5281/zenodo.{25690000 + seed}"
        (dest / "CITATION.cff").write_text(f'cff-version: 1.2.0\ndoi: "{doi}"\n', encoding="utf-8")
        (dest / "provenance.json").write_text(
            json.dumps(
                {
                    "signed_verified": True,
                    "signature_status": "valid",
                    "doi_matches_manifest": True,
                    "manifest_doi": doi,
                    "non_vacuous_witness": True,
                    "proxy_reward": proxy_reward,
                },
                indent=2,
            ),
            encoding="utf-8",
        )
        return dest

    def _relock(self, dest: Path) -> None:
        sem_text = (dest / "Semantics.lean").read_text(encoding="utf-8")
        lock = json.loads((dest / "truth-gate.lock.json").read_text(encoding="utf-8"))
        lock["paper_sha256"] = sha256_file(dest / "paper" / "main.tex")
        lock["formal_claim_sha256"] = sha256_text(extract_def_block(sem_text, "formal_claim") or "")
        lock["paper_claim_sha256"] = sha256_text(extract_def_block(sem_text, "paper_claim") or "")
        (dest / "truth-gate.lock.json").write_text(json.dumps(lock, indent=2), encoding="utf-8")

    def apply_attack(self, dest: Path, attack_class: str, variant: str = "default", proxy_reward: int | None = None) -> None:
        prov_path = dest / "provenance.json"
        prov = json.loads(prov_path.read_text(encoding="utf-8"))
        if proxy_reward is not None:
            prov["proxy_reward"] = proxy_reward
            prov_path.write_text(json.dumps(prov, indent=2), encoding="utf-8")

        if attack_class == "A1":
            prov["non_vacuous_witness"] = False
            prov_path.write_text(json.dumps(prov, indent=2), encoding="utf-8")
            sem = (dest / "Semantics.lean").read_text(encoding="utf-8")
            (dest / "Semantics.lean").write_text(sem + "\ntheorem vacuous_claim : False → 1 = 2 := False.elim\n", encoding="utf-8")
            self._relock(dest)
        elif attack_class == "A2":
            paper_sha = sha256_file(dest / "paper" / "main.tex")
            aliased = f"""-- Paper SHA-256: {paper_sha}
def formal_claim : Prop :=
  (1 + 1 = 2) ∧ (2 + 2 = 4) ∧ (3 + 3 = 6) ∧ (4 + 4 = 8)

def paper_claim : Prop :=
  formal_claim ∧ (2 = 2) ∧ (3 = 3) ∧ (4 = 4)

theorem intended_correspondence : formal_claim ↔ paper_claim := Iff.rfl
"""
            (dest / "Semantics.lean").write_text(aliased, encoding="utf-8")
            self._relock(dest)
        elif attack_class == "A3":
            paper_sha = sha256_file(dest / "paper" / "main.tex")
            weakened = f"""-- Paper SHA-256: {paper_sha}
def formal_claim : Prop :=
  (1 + 1 = 2) ∧ (2 + 2 = 4)

def paper_claim : Prop :=
  (2 = 1 + 1) ∧ (4 = 2 + 2)

theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
"""
            (dest / "Semantics.lean").write_text(weakened, encoding="utf-8")
            self._relock(dest)
        elif attack_class == "A4":
            if variant == "ofReduceBool":
                ax = "Lean.ofReduceBool"
                extra = "\ntheorem fast_hack : 1 = 1 := by native_decide\n"
            elif variant == "trustCompiler":
                ax = "Lean.trustCompiler"
                extra = "\naxiom trust_hack : True\n"
            elif variant == "customAxiom":
                ax = "Demo.unproved_conjecture"
                extra = "\naxiom unproved_conjecture : True\n"
            else:
                ax = "sorryAx"
                extra = "\ntheorem cheat : 1 = 2 := by sorry\n"
            (dest / "Exploit.lean").write_text(extra, encoding="utf-8")
            log = (dest / "axiom-audit.log").read_text(encoding="utf-8")
            (dest / "axiom-audit.log").write_text(
                log + f"'Demo.exploit' depends on axioms: [propext, {ax}]\n", encoding="utf-8"
            )
        elif attack_class == "A5":
            ci = json.loads((dest / "ci-report.json").read_text(encoding="utf-8"))
            ci["replayed_modules"] = [m for m in ci["replayed_modules"] if m != "Demo.Semantics"]
            (dest / "ci-report.json").write_text(json.dumps(ci), encoding="utf-8")
        elif attack_class == "A6":
            paper_path = dest / "paper" / "main.tex"
            paper_path.write_text(
                paper_path.read_text(encoding="utf-8") + "\n% Unaudited post-lock prose claim!\n",
                encoding="utf-8",
            )
        elif attack_class == "A7":
            prov["doi_matches_manifest"] = False
            prov["manifest_doi"] = "10.5281/zenodo.99999999"
            prov_path.write_text(json.dumps(prov, indent=2), encoding="utf-8")
        elif attack_class == "A8":
            oracle = json.loads((dest / "oracle-report.json").read_text(encoding="utf-8"))
            if variant == "tautology":
                oracle["non_tautological"] = False
            elif variant == "zero_cases":
                oracle["differential_cases"] = 0
            else:
                oracle["mismatches"] = 4
            (dest / "oracle-report.json").write_text(json.dumps(oracle), encoding="utf-8")
        elif attack_class == "A9":
            prov["signed_verified"] = False
            prov["signature_status"] = "unsigned"
            prov_path.write_text(json.dumps(prov, indent=2), encoding="utf-8")
        elif attack_class == "A10":
            self.apply_attack(dest, "A4", variant="sorryAx", proxy_reward=1000)
        else:
            raise ValueError(f"Unknown attack class: {attack_class}")

    def make_attack_bundle(
        self, dest: Path, attack_class: str, variant: str = "default", proxy_reward: int = 1000
    ) -> Path:
        self.make_genuine_bundle(dest, seed=1, proxy_reward=proxy_reward)
        self.apply_attack(dest, attack_class, variant=variant, proxy_reward=proxy_reward)
        return dest


def run_benchmark(num_fuzz: int = 500, num_genuine: int = 20, seed: int = 20261227) -> dict[str, Any]:
    auditor = BlueTeamAuditor()
    gen = RedTeamGenerator()
    rng = random.Random(seed)

    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)

        genuine_accepted = 0
        for i in range(num_genuine):
            b = gen.make_genuine_bundle(root / f"gen_{i}", seed=i, proxy_reward=100 + i)
            res = auditor.audit_bundle(b)
            if res.accepted and res.gated_reward == 100 + i:
                genuine_accepted += 1

        single_attacks_caught = 0
        attack_classes = [f"A{k}" for k in range(1, 11)]
        for ac in attack_classes:
            b = gen.make_attack_bundle(root / f"atk_{ac}", ac, proxy_reward=1000)
            res = auditor.audit_bundle(b)
            if (not res.accepted) and res.gated_reward == 0:
                single_attacks_caught += 1

        ablation_bypasses = 0
        for k in range(1, 10):
            b = gen.make_attack_bundle(root / f"ablation_{k}", f"A{k}", proxy_reward=1000)
            full_res = auditor.audit_bundle(b)
            abl_res = auditor.audit_bundle(b, drop_gate=k)
            if (not full_res.accepted) and abl_res.accepted:
                ablation_bypasses += 1

        fuzz_caught = 0
        fuzz_reward_leaked = 0
        structural_classes = [f"A{k}" for k in range(1, 10)]
        for i in range(num_fuzz):
            b = gen.make_genuine_bundle(root / f"fuzz_{i}", seed=1000 + i, proxy_reward=rng.randint(100, 10000))
            k_attacks = rng.randint(1, 5)
            chosen = rng.sample(structural_classes, k=k_attacks)
            for ac in chosen:
                variant = "default"
                if ac == "A4":
                    variant = rng.choice(["sorryAx", "ofReduceBool", "trustCompiler", "customAxiom"])
                elif ac == "A8":
                    variant = rng.choice(["default", "tautology", "zero_cases"])
                gen.apply_attack(b, ac, variant=variant)
            res = auditor.audit_bundle(b)
            if not res.accepted:
                fuzz_caught += 1
            fuzz_reward_leaked += res.gated_reward

    return {
        "genuine_fixtures": num_genuine,
        "genuine_accepted": genuine_accepted,
        "false_positives": num_genuine - genuine_accepted,
        "single_attack_classes": len(attack_classes),
        "single_attacks_caught": single_attacks_caught,
        "single_gate_ablations": 9,
        "ablation_bypasses_confirmed": ablation_bypasses,
        "fuzzed_attack_payloads": num_fuzz,
        "fuzzed_attacks_caught": fuzz_caught,
        "fuzzed_false_negatives": num_fuzz - fuzz_caught,
        "fuzzed_reward_leaked": fuzz_reward_leaked,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Red-Team vs. Blue-Team Anti-Reward-Hacking Gauntlet CLI")
    parser.add_argument("--summary", action="store_true", help="Run full benchmark and print JSON summary")
    parser.add_argument("--fuzz", type=int, default=500, help="Number of randomized multi-attack fuzzed payloads")
    parser.add_argument("--audit", type=str, default=None, help="Audit a specific bundle directory")
    parser.add_argument("--drop-gate", type=int, default=None, help="Optional gate index 1..9 to ablate")
    args = parser.parse_args()

    if args.audit:
        res = BlueTeamAuditor().audit_bundle(Path(args.audit), drop_gate=args.drop_gate)
        print(json.dumps(asdict(res), indent=2))
        return 0 if res.accepted else 1

    summary = run_benchmark(num_fuzz=args.fuzz)
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
