---
name: anti-reward-hacking-gauntlet
description: Run and verify the Lean 4 and Python Red-Team vs. Blue-Team Anti-Reward-Hacking Gauntlet suite.
---

# Anti-Reward-Hacking Gauntlet

Use this skill to reproduce the Lean 4 formal proofs, Truth Gate lock, external `lean4checker` kernel replay, and Python Red-Team vs. Blue-Team adversarial benchmark in `BenFrohman/anti-reward-hacking-gauntlet-lean`.

## Commands
1. **Lean 4 Truth Gate & Axiom Audit:**
   ```bash
   bash scripts/verify-lock.sh
   ```
2. **External Kernel Replay:**
   ```bash
   lake exe lean4checker Gauntlet Gauntlet.Model Gauntlet.Attacks Gauntlet.BlueTeam Gauntlet.Semantics Gauntlet.VerifyAxioms
   ```
3. **Python Red-Team vs. Blue-Team Benchmark & Pytest Suite:**
   ```bash
   python3 python/gauntlet.py --summary
   PYTHONPATH=python pytest -v python/test_gauntlet.py
   ```
