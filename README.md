# anti-reward-hacking-gauntlet-lean

[![Lean 4 CI](https://github.com/BenFrohman/anti-reward-hacking-gauntlet-lean/actions/workflows/lean-ci.yml/badge.svg)](https://github.com/BenFrohman/anti-reward-hacking-gauntlet-lean/actions/workflows/lean-ci.yml)
[![Truth Gate](https://github.com/BenFrohman/anti-reward-hacking-gauntlet-lean/actions/workflows/truth-gate.yml/badge.svg)](https://github.com/BenFrohman/anti-reward-hacking-gauntlet-lean/actions/workflows/truth-gate.yml)
[![Python CI](https://github.com/BenFrohman/anti-reward-hacking-gauntlet-lean/actions/workflows/python-ci.yml/badge.svg)](https://github.com/BenFrohman/anti-reward-hacking-gauntlet-lean/actions/workflows/python-ci.yml)
[![Citation check](https://github.com/BenFrohman/anti-reward-hacking-gauntlet-lean/actions/workflows/citation-check.yml/badge.svg)](https://github.com/BenFrohman/anti-reward-hacking-gauntlet-lean/actions/workflows/citation-check.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25735347.svg)](https://doi.org/10.5281/zenodo.25735347)
[![Kernel certificate](https://github.com/BenFrohman/anti-reward-hacking-gauntlet-lean/actions/workflows/kernel-certificate.yml/badge.svg)](https://github.com/BenFrohman/anti-reward-hacking-gauntlet-lean/actions/runs/52432208965)

**Red-Team vs. Blue-Team Anti-Reward-Hacking Gauntlet: Machine-Checked Soundness, Strict Gate Necessity, and Goodhart Immunity in Lean 4**

A pure Lean 4 (`v4.26.0`, zero Mathlib dependencies) formalization and executable Python Red-Team vs. Blue-Team adversarial gauntlet certifying:

- **10-Class Red-Team Attack Taxonomy (`Gauntlet/Attacks.lean`):** Vacuous hypotheses (A1), alias-lock tautologies (A2), dropped conjuncts (A3), non-standard axiom injection across `sorryAx`, `ofReduceBool`, `trustCompiler`, and custom axioms (A4), CI module skip-list laundering (A5), post-lock paper/claim hash drift (A6), DOI manifest spoofing (A7), tautological or mismatching differential test oracles (A8), unsigned commit provenance (A9), and Goodhart proxy-reward gaming (A10).
- **9-Gate Blue-Team Verifier & Meta-Theorems (`Gauntlet/BlueTeam.lean`):** Exact characterization (`blueTeam_iff_isGenuine`), completeness (`blueTeam_complete`), per-class and combined soundness (`blueTeam_sound`, `blueTeam_rejects_A1`..`A9`), strict necessity of every single gate via 9 constructive ablation theorems (`necessity_gate1`..`necessity_gate9`), unconstrained Goodhart vulnerability (`unconstrained_goodhart_vulnerability`), gated Goodhart immunity and strict reward dominance (`gatedReward_goodhart_immunity`, `gatedReward_strict_dominance`), and defense-in-depth monotonicity.
- **25-Conjunct Semantics Lock (`Gauntlet/Semantics.lean`):** Independent `paper_claim` transcription and componentwise `intended_correspondence` covering every theorem stated in `paper/main.tex`.
- **Kernel & Axiom Integrity:** 54/54 audited theorems use only standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, `native_decide`, or `True` placeholders, and pass external `lean4checker` replay across all 6 declared modules.
- **Executable Python Gauntlet (`python/gauntlet.py`, `python/test_gauntlet.py`):** 48/48 passing `pytest` checks covering 20 genuine fixtures (0% false positives), all 10 attack classes (100% caught), 9/9 single-gate ablation bypasses, and 500/500 randomized multi-attack fuzzed payloads (0 false negatives, 0 reward leaked).

## Quick Verification

```bash
# 1. Full Truth Gate lock, lake build, and 54-theorem axiom audit
bash scripts/verify-lock.sh

# 2. External lean4checker kernel replay across all 6 modules
lake exe lean4checker Gauntlet Gauntlet.Model Gauntlet.Attacks Gauntlet.BlueTeam Gauntlet.Semantics Gauntlet.VerifyAxioms

# 3. Executable Python Red-Team vs. Blue-Team gauntlet & pytest suite
python3 python/gauntlet.py --summary
PYTHONPATH=python pytest -v python/test_gauntlet.py
```

## Repository Layout

- `Gauntlet/Model.lean` — `AxiomKind`, `LockRecord`, `CIModuleRecord`, `OracleRecord`, `ProvenanceRecord`, `Submission`, `IsGenuine`, `baselineGenuine`.
- `Gauntlet/Attacks.lean` — Attack predicates `IsAttackA1`..`IsAttackA10`, `AnyStructuralAttack`, duality theorem, and constructive exploit witnesses.
- `Gauntlet/BlueTeam.lean` — 9 boolean gates, `blueTeamAccepts`, `gatedReward`, soundness/completeness, 9 single-gate necessity ablations, Goodhart immunity, and defense-in-depth theorems.
- `Gauntlet/Semantics.lean` — 25-conjunct Truth Gate lock (`formal_claim`, independent `paper_claim`, `intended_correspondence`). Locked `paper/main.tex` SHA-256: `9c67106123a695f8bc899906d0ca29c3994df7bf904be0cdf25366c4d0db973e`.
- `Gauntlet/VerifyAxioms.lean` — `#print axioms` audit across all 54 public theorems.
- `python/gauntlet.py` & `python/test_gauntlet.py` — On-disk 9-gate `BlueTeamAuditor`, 10-class `RedTeamGenerator`, and 500-payload fuzzer.
- `paper/main.tex`, `paper/references.bib`, `paper/main.pdf` — 4-page technical manuscript.

## Citation

If you use this repository or paper, please cite `CITATION.cff`.

- **Zenodo DOI:** [10.5281/zenodo.25735347](https://doi.org/10.5281/zenodo.25735347) (version 1.0.1, December 28, 2026; record [https://zenodo.org/records/25735347](https://zenodo.org/records/25735347)). Concept DOI: [10.5281/zenodo.25694871](https://doi.org/10.5281/zenodo.25694871).
- **Machine-checked kernel certificate:** [GitHub Actions run 52432208965](https://github.com/BenFrohman/anti-reward-hacking-gauntlet-lean/actions/runs/52432208965), artifact `kernel-certificate`, on commit `b3a3758b1e7d22962e45ea7dbda0df6fdd5384f9`: 104 theorems, 0 `sorry`, axioms within `propext`, `Classical.choice`, `Quot.sound`, stock `lean4checker` replay, replay-coverage gate 6 of 6 source modules replayed (PASS).

```bibtex
@software{frohman2026antirewardhacking,
  author  = {Frohman, Benjamin Stanley},
  title   = {Red-Team vs. Blue-Team Anti-Reward-Hacking Gauntlet: Machine-Checked Soundness, Strict Gate Necessity, and Goodhart Immunity in Lean 4},
  version = {1.0.1},
  year    = {2026},
  url     = {https://github.com/BenFrohman/anti-reward-hacking-gauntlet-lean},
  doi     = {10.5281/zenodo.25735347},
  note    = {ORCID: 0009-0006-7068-3718; Concept DOI: 10.5281/zenodo.25694871}
}
```

## License

Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
