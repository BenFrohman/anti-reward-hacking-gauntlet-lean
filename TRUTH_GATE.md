# Truth Gate (Semantics Lock)

This repository enforces a strict Truth Gate in `Gauntlet/Semantics.lean`, `truth-gate.lock.json`, `scripts/verify_truth_gate.py`, and `.github/workflows/truth-gate.yml`.

## Core Invariants
1. `formal_claim : Prop` aggregates all 25 machine-checked theorem groups proved across `Gauntlet.Model`, `Gauntlet.Attacks`, and `Gauntlet.BlueTeam`.
2. `paper_claim : Prop` is an independent literal Lean transcription of the English theorem claims in `paper/main.tex` (SHA-256: `720c1145cb3b8b18a9f0a41a3dd03978fd7f20172dc4d4b1af97eefbdcd6e8c1`; never referencing or aliasing `formal_claim`), carrying the exact paper path and SHA-256 hash.
3. `theorem intended_correspondence : formal_claim ↔ paper_claim` is proved componentwise with non-trivial reasoning (zero `Iff.rfl` or `rfl`).
4. Every audited theorem uses only the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, `native_decide`, custom axioms, or `True` placeholders.
5. External kernel replay via `lake exe lean4checker` verifies every declared module root.

## Verification Command
```bash
bash scripts/verify-lock.sh
lake exe lean4checker Gauntlet Gauntlet.Model Gauntlet.Attacks Gauntlet.BlueTeam Gauntlet.Semantics Gauntlet.VerifyAxioms
```
