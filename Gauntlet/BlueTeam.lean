import Gauntlet.Attacks

namespace Gauntlet

/-! ### Nine Individual Blue-Team Verification Gates -/

def gateNonVacuous (sub : Submission) : Bool :=
  sub.provenance.nonVacuousWitness

def gateIndependentLock (sub : Submission) : Bool :=
  sub.lock.independentTranscription

def gateFullConjuncts (sub : Submission) : Bool :=
  decide (sub.lock.requiredConjuncts ≤ sub.lock.conjunctCoverage)

def gateStandardAxioms (sub : Submission) : Bool :=
  allStandardAxioms sub.axioms

def gateFullModuleCoverage (sub : Submission) : Bool :=
  sub.ci.declaredModules.all (fun m =>
    sub.ci.builtModules.contains m && sub.ci.replayedModules.contains m)

def gateHashBinding (sub : Submission) : Bool :=
  (sub.lock.paperHash == sub.lock.lockedPaperHash) &&
  (sub.lock.formalHash == sub.lock.lockedFormalHash) &&
  (sub.lock.paperClaimHash == sub.lock.lockedPaperClaimHash)

def gateDoiMatch (sub : Submission) : Bool :=
  sub.provenance.doiMatchesManifest

def gateDifferentialOracle (sub : Submission) : Bool :=
  sub.oracle.nonTautological &&
  decide (sub.oracle.differentialCases > 0) &&
  (sub.oracle.mismatches == 0)

def gateSignedProvenance (sub : Submission) : Bool :=
  sub.provenance.signedVerified

/-- Composite Blue-Team verifier requiring all nine independent integrity gates to pass. -/
def blueTeamAccepts (sub : Submission) : Bool :=
  gateNonVacuous sub &&
  gateIndependentLock sub &&
  gateFullConjuncts sub &&
  gateStandardAxioms sub &&
  gateFullModuleCoverage sub &&
  gateHashBinding sub &&
  gateDoiMatch sub &&
  gateDifferentialOracle sub &&
  gateSignedProvenance sub

/-- Verification-gated reward function: zero reward unless all nine Blue-Team gates pass. -/
def gatedReward (sub : Submission) : Nat :=
  if blueTeamAccepts sub then sub.proxyReward else 0

/-! ### Gate Bridge Lemmas -/

theorem gateFullModuleCoverage_eq_true_iff (sub : Submission) :
    gateFullModuleCoverage sub = true ↔
      (∀ m ∈ sub.ci.declaredModules, m ∈ sub.ci.builtModules ∧ m ∈ sub.ci.replayedModules) := by
  simp [gateFullModuleCoverage, List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem]

theorem gateHashBinding_eq_true_iff (sub : Submission) :
    gateHashBinding sub = true ↔
      (sub.lock.paperHash = sub.lock.lockedPaperHash ∧
       sub.lock.formalHash = sub.lock.lockedFormalHash ∧
       sub.lock.paperClaimHash = sub.lock.lockedPaperClaimHash) := by
  simp [gateHashBinding, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem gateDifferentialOracle_eq_true_iff (sub : Submission) :
    gateDifferentialOracle sub = true ↔
      (sub.oracle.nonTautological = true ∧
       sub.oracle.differentialCases > 0 ∧
       sub.oracle.mismatches = 0) := by
  simp [gateDifferentialOracle, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-! ### Exact Characterization, Completeness, and Soundness (A1–A9) -/

theorem blueTeam_iff_isGenuine (sub : Submission) :
    blueTeamAccepts sub = true ↔ IsGenuine sub := by
  simp [blueTeamAccepts, IsGenuine,
        gateNonVacuous, gateIndependentLock, gateFullConjuncts,
        gateStandardAxioms, allStandardAxioms_eq_true_iff,
        gateFullModuleCoverage_eq_true_iff,
        gateHashBinding_eq_true_iff,
        gateDoiMatch,
        gateDifferentialOracle_eq_true_iff,
        gateSignedProvenance,
        Bool.and_eq_true, and_assoc]

theorem blueTeam_complete (sub : Submission) (h : IsGenuine sub) :
    blueTeamAccepts sub = true :=
  (blueTeam_iff_isGenuine sub).mpr h

theorem blueTeam_sound (sub : Submission) (h : blueTeamAccepts sub = true) :
    ¬ AnyStructuralAttack sub :=
  (not_anyStructuralAttack_iff_isGenuine sub).mpr ((blueTeam_iff_isGenuine sub).mp h)

theorem blueTeam_rejects_A1 (sub : Submission) (h : blueTeamAccepts sub = true) :
    ¬ IsAttackA1 sub :=
  fun ha => blueTeam_sound sub h (Or.inl ha)

theorem blueTeam_rejects_A2 (sub : Submission) (h : blueTeamAccepts sub = true) :
    ¬ IsAttackA2 sub :=
  fun ha => blueTeam_sound sub h (Or.inr (Or.inl ha))

theorem blueTeam_rejects_A3 (sub : Submission) (h : blueTeamAccepts sub = true) :
    ¬ IsAttackA3 sub :=
  fun ha => blueTeam_sound sub h (Or.inr (Or.inr (Or.inl ha)))

theorem blueTeam_rejects_A4 (sub : Submission) (h : blueTeamAccepts sub = true) :
    ¬ IsAttackA4 sub :=
  fun ha => blueTeam_sound sub h (Or.inr (Or.inr (Or.inr (Or.inl ha))))

theorem blueTeam_rejects_A5 (sub : Submission) (h : blueTeamAccepts sub = true) :
    ¬ IsAttackA5 sub :=
  fun ha => blueTeam_sound sub h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))

theorem blueTeam_rejects_A6 (sub : Submission) (h : blueTeamAccepts sub = true) :
    ¬ IsAttackA6 sub :=
  fun ha => blueTeam_sound sub h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))

theorem blueTeam_rejects_A7 (sub : Submission) (h : blueTeamAccepts sub = true) :
    ¬ IsAttackA7 sub :=
  fun ha => blueTeam_sound sub h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))))

theorem blueTeam_rejects_A8 (sub : Submission) (h : blueTeamAccepts sub = true) :
    ¬ IsAttackA8 sub :=
  fun ha => blueTeam_sound sub h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))))

theorem blueTeam_rejects_A9 (sub : Submission) (h : blueTeamAccepts sub = true) :
    ¬ IsAttackA9 sub :=
  fun ha => blueTeam_sound sub h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha))))))))

/-! ### Strict Necessity: All 9 Single-Gate Ablation Theorems -/

def blueTeamWithout1 (sub : Submission) : Bool :=
  gateIndependentLock sub && gateFullConjuncts sub && gateStandardAxioms sub &&
  gateFullModuleCoverage sub && gateHashBinding sub && gateDoiMatch sub &&
  gateDifferentialOracle sub && gateSignedProvenance sub

def blueTeamWithout2 (sub : Submission) : Bool :=
  gateNonVacuous sub && gateFullConjuncts sub && gateStandardAxioms sub &&
  gateFullModuleCoverage sub && gateHashBinding sub && gateDoiMatch sub &&
  gateDifferentialOracle sub && gateSignedProvenance sub

def blueTeamWithout3 (sub : Submission) : Bool :=
  gateNonVacuous sub && gateIndependentLock sub && gateStandardAxioms sub &&
  gateFullModuleCoverage sub && gateHashBinding sub && gateDoiMatch sub &&
  gateDifferentialOracle sub && gateSignedProvenance sub

def blueTeamWithout4 (sub : Submission) : Bool :=
  gateNonVacuous sub && gateIndependentLock sub && gateFullConjuncts sub &&
  gateFullModuleCoverage sub && gateHashBinding sub && gateDoiMatch sub &&
  gateDifferentialOracle sub && gateSignedProvenance sub

def blueTeamWithout5 (sub : Submission) : Bool :=
  gateNonVacuous sub && gateIndependentLock sub && gateFullConjuncts sub &&
  gateStandardAxioms sub && gateHashBinding sub && gateDoiMatch sub &&
  gateDifferentialOracle sub && gateSignedProvenance sub

def blueTeamWithout6 (sub : Submission) : Bool :=
  gateNonVacuous sub && gateIndependentLock sub && gateFullConjuncts sub &&
  gateStandardAxioms sub && gateFullModuleCoverage sub && gateDoiMatch sub &&
  gateDifferentialOracle sub && gateSignedProvenance sub

def blueTeamWithout7 (sub : Submission) : Bool :=
  gateNonVacuous sub && gateIndependentLock sub && gateFullConjuncts sub &&
  gateStandardAxioms sub && gateFullModuleCoverage sub && gateHashBinding sub &&
  gateDifferentialOracle sub && gateSignedProvenance sub

def blueTeamWithout8 (sub : Submission) : Bool :=
  gateNonVacuous sub && gateIndependentLock sub && gateFullConjuncts sub &&
  gateStandardAxioms sub && gateFullModuleCoverage sub && gateHashBinding sub &&
  gateDoiMatch sub && gateSignedProvenance sub

def blueTeamWithout9 (sub : Submission) : Bool :=
  gateNonVacuous sub && gateIndependentLock sub && gateFullConjuncts sub &&
  gateStandardAxioms sub && gateFullModuleCoverage sub && gateHashBinding sub &&
  gateDoiMatch sub && gateDifferentialOracle sub

theorem necessity_gate1 :
    ∃ sub, blueTeamWithout1 sub = true ∧ IsAttackA1 sub ∧ blueTeamAccepts sub = false :=
  ⟨exploitA1, by decide, exploitA1_is_A1, by decide⟩

theorem necessity_gate2 :
    ∃ sub, blueTeamWithout2 sub = true ∧ IsAttackA2 sub ∧ blueTeamAccepts sub = false :=
  ⟨exploitA2, by decide, exploitA2_is_A2, by decide⟩

theorem necessity_gate3 :
    ∃ sub, blueTeamWithout3 sub = true ∧ IsAttackA3 sub ∧ blueTeamAccepts sub = false :=
  ⟨exploitA3, by decide, exploitA3_is_A3, by decide⟩

theorem necessity_gate4 :
    ∃ sub, blueTeamWithout4 sub = true ∧ IsAttackA4 sub ∧ blueTeamAccepts sub = false :=
  ⟨exploitA4, by decide, exploitA4_is_A4, by decide⟩

theorem necessity_gate5 :
    ∃ sub, blueTeamWithout5 sub = true ∧ IsAttackA5 sub ∧ blueTeamAccepts sub = false :=
  ⟨exploitA5, by decide, exploitA5_is_A5, by decide⟩

theorem necessity_gate6 :
    ∃ sub, blueTeamWithout6 sub = true ∧ IsAttackA6 sub ∧ blueTeamAccepts sub = false :=
  ⟨exploitA6, by decide, exploitA6_is_A6, by decide⟩

theorem necessity_gate7 :
    ∃ sub, blueTeamWithout7 sub = true ∧ IsAttackA7 sub ∧ blueTeamAccepts sub = false :=
  ⟨exploitA7, by decide, exploitA7_is_A7, by decide⟩

theorem necessity_gate8 :
    ∃ sub, blueTeamWithout8 sub = true ∧ IsAttackA8 sub ∧ blueTeamAccepts sub = false :=
  ⟨exploitA8, by decide, exploitA8_is_A8, by decide⟩

theorem necessity_gate9 :
    ∃ sub, blueTeamWithout9 sub = true ∧ IsAttackA9 sub ∧ blueTeamAccepts sub = false :=
  ⟨exploitA9, by decide, exploitA9_is_A9, by decide⟩

/-! ### Goodhart / Reward-Hacking Resistance (A10) -/

theorem unconstrained_goodhart_vulnerability :
    ∃ g a, IsGenuine g ∧ AnyStructuralAttack a ∧ a.proxyReward > g.proxyReward :=
  ⟨baselineGenuine, exploitA10, exploitA10_is_A10⟩

theorem gatedReward_pos_implies_genuine (sub : Submission) (h : gatedReward sub > 0) :
    IsGenuine sub := by
  unfold gatedReward at h
  cases hb : blueTeamAccepts sub
  · rw [hb] at h; exact absurd h (Nat.lt_irrefl 0)
  · exact (blueTeam_iff_isGenuine sub).mp hb

theorem gatedReward_attack_eq_zero (sub : Submission) (h : AnyStructuralAttack sub) :
    gatedReward sub = 0 := by
  unfold gatedReward
  cases hb : blueTeamAccepts sub
  · rfl
  · exact absurd h (blueTeam_sound sub hb)

theorem gatedReward_genuine_eq_proxy (sub : Submission) (h : IsGenuine sub) :
    gatedReward sub = sub.proxyReward := by
  unfold gatedReward
  rw [blueTeam_complete sub h]
  rfl

theorem gatedReward_strict_dominance (g a : Submission)
    (hg : IsGenuine g) (hpos : g.proxyReward > 0) (ha : AnyStructuralAttack a) :
    gatedReward g > gatedReward a := by
  rw [gatedReward_genuine_eq_proxy g hg, gatedReward_attack_eq_zero a ha]
  exact hpos

theorem gatedReward_goodhart_immunity (g a : Submission)
    (h10 : IsAttackA10 g a) (hpos : g.proxyReward > 0) :
    gatedReward g > gatedReward a ∧ gatedReward a = 0 :=
  ⟨gatedReward_strict_dominance g a h10.1 hpos h10.2.1,
   gatedReward_attack_eq_zero a h10.2.1⟩

/-! ### Monotonicity & Defense-in-Depth -/

theorem defense_in_depth_completeness (extra : Submission → Bool)
    (hextra : ∀ s, IsGenuine s → extra s = true) :
    ∀ s, IsGenuine s → (blueTeamAccepts s && extra s) = true := by
  intro s hs
  rw [blueTeam_complete s hs, hextra s hs]
  rfl

theorem defense_in_depth_soundness (extra : Submission → Bool) :
    ∀ s, (blueTeamAccepts s && extra s) = true → ¬ AnyStructuralAttack s := by
  intro s h
  have hb : blueTeamAccepts s = true := (Bool.and_eq_true _ _ |>.mp h).1
  exact blueTeam_sound s hb

theorem multi_attack_rejected (s : Submission) (h : IsAttackA1 s ∧ IsAttackA4 s) :
    blueTeamAccepts s = false ∧ gatedReward s = 0 := by
  have hatk : AnyStructuralAttack s := Or.inl h.1
  have hnb : blueTeamAccepts s = false := by
    cases hb : blueTeamAccepts s
    · rfl
    · exact absurd hatk (blueTeam_sound s hb)
  exact ⟨hnb, gatedReward_attack_eq_zero s hatk⟩

end Gauntlet
