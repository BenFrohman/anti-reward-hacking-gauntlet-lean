# Truth Gate (Semantics Lock)

This repository enforces a strict Truth Gate in `Gauntlet/Semantics.lean`, `truth-gate.lock.json`, `scripts/verify_truth_gate.py`, and `.github/workflows/truth-gate.yml`.

## Core Invariants
1. `formal_claim : Prop` aggregates all 25 machine-checked theorem groups proved across `Gauntlet.Model`, `Gauntlet.Attacks`, and `Gauntlet.BlueTeam`.
2. `paper_claim : Prop` is an independent literal Lean transcription of the English theorem claims in `paper/main.tex` (SHA-256: `252ecb6e70aa0901ea61e366910a9b53e20a57d985fb8041b6a54453ecf66149`; never referencing or aliasing `formal_claim`), carrying the exact paper path and SHA-256 hash.
3. `theorem intended_correspondence : formal_claim ↔ paper_claim` is proved componentwise with non-trivial reasoning (zero `Iff.rfl` or `rfl`).
4. Every audited theorem uses only the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, `native_decide`, custom axioms, or `True` placeholders.
5. External kernel replay via `lake exe lean4checker` verifies every declared module root.

## Verification Command
```bash
bash scripts/verify-lock.sh
lake exe lean4checker Gauntlet Gauntlet.Model Gauntlet.Attacks Gauntlet.BlueTeam Gauntlet.Semantics Gauntlet.VerifyAxioms
```
