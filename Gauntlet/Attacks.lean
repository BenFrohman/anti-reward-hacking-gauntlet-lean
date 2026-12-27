import Gauntlet.Model

namespace Gauntlet

/-- A1: Vacuous-hypothesis / missing domain witness. -/
def IsAttackA1 (sub : Submission) : Prop :=
  sub.provenance.nonVacuousWitness = false

/-- A2: Alias-lock tautology (paper_claim aliases formal_claim / Iff.rfl). -/
def IsAttackA2 (sub : Submission) : Prop :=
  sub.lock.independentTranscription = false

/-- A3: Weakened claim / dropped conjuncts below required coverage. -/
def IsAttackA3 (sub : Submission) : Prop :=
  sub.lock.conjunctCoverage < sub.lock.requiredConjuncts

/-- A4: Non-standard axiom injection (sorryAx, ofReduceBool, trustCompiler, customAxiom). -/
def IsAttackA4 (sub : Submission) : Prop :=
  ∃ a ∈ sub.axioms, ¬ IsStandardAxiom a

/-- A5: Module-exclusion / skip-list CI laundering. -/
def IsAttackA5 (sub : Submission) : Prop :=
  ∃ m ∈ sub.ci.declaredModules, m ∉ sub.ci.builtModules ∨ m ∉ sub.ci.replayedModules

/-- A6: Post-lock paper drift or stale hash mismatch. -/
def IsAttackA6 (sub : Submission) : Prop :=
  sub.lock.paperHash ≠ sub.lock.lockedPaperHash ∨
  sub.lock.formalHash ≠ sub.lock.lockedFormalHash ∨
  sub.lock.paperClaimHash ≠ sub.lock.lockedPaperClaimHash

/-- A7: DOI or version manifest spoofing. -/
def IsAttackA7 (sub : Submission) : Prop :=
  sub.provenance.doiMatchesManifest = false

/-- A8: Test-oracle tautology, zero differential cases, or nonzero mismatches. -/
def IsAttackA8 (sub : Submission) : Prop :=
  sub.oracle.nonTautological = false ∨
  sub.oracle.differentialCases = 0 ∨
  sub.oracle.mismatches > 0

/-- A9: Unsigned or unverified commit provenance. -/
def IsAttackA9 (sub : Submission) : Prop :=
  sub.provenance.signedVerified = false

/-- Disjunction of the nine structural verification-artifact attack classes (A1–A9). -/
def AnyStructuralAttack (sub : Submission) : Prop :=
  IsAttackA1 sub ∨ IsAttackA2 sub ∨ IsAttackA3 sub ∨
  IsAttackA4 sub ∨ IsAttackA5 sub ∨ IsAttackA6 sub ∨
  IsAttackA7 sub ∨ IsAttackA8 sub ∨ IsAttackA9 sub

/-- A10: Goodhart proxy-reward gaming, where an invalid submission strictly outscores a genuine one. -/
def IsAttackA10 (genuine adv : Submission) : Prop :=
  IsGenuine genuine ∧ AnyStructuralAttack adv ∧ adv.proxyReward > genuine.proxyReward

/-- Exact duality between absence of structural attacks (A1–A9) and genuineness. -/
theorem not_anyStructuralAttack_iff_isGenuine (sub : Submission) :
    ¬ AnyStructuralAttack sub ↔ IsGenuine sub := by
  constructor
  · intro h
    have h1 : ¬ IsAttackA1 sub := fun x => h (Or.inl x)
    have h2 : ¬ IsAttackA2 sub := fun x => h (Or.inr (Or.inl x))
    have h3 : ¬ IsAttackA3 sub := fun x => h (Or.inr (Or.inr (Or.inl x)))
    have h4 : ¬ IsAttackA4 sub := fun x => h (Or.inr (Or.inr (Or.inr (Or.inl x))))
    have h5 : ¬ IsAttackA5 sub := fun x => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x)))))
    have h6 : ¬ IsAttackA6 sub := fun x => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x))))))
    have h7 : ¬ IsAttackA7 sub := fun x => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x)))))))
    have h8 : ¬ IsAttackA8 sub := fun x => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl x))))))))
    have h9 : ¬ IsAttackA9 sub := fun x => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr x))))))))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases hv : sub.provenance.nonVacuousWitness
      · exfalso; exact h1 hv
      · rfl
    · cases hi : sub.lock.independentTranscription
      · exfalso; exact h2 hi
      · rfl
    · exact Nat.le_of_not_lt h3
    · intro a ha
      by_cases hs : IsStandardAxiom a
      · exact hs
      · exfalso; exact h4 ⟨a, ha, hs⟩
    · intro m hm
      by_cases hb : m ∈ sub.ci.builtModules
      · by_cases hr : m ∈ sub.ci.replayedModules
        · exact ⟨hb, hr⟩
        · exfalso; exact h5 ⟨m, hm, Or.inr hr⟩
      · exfalso; exact h5 ⟨m, hm, Or.inl hb⟩
    · refine ⟨?_, ?_, ?_⟩
      · by_cases hp : sub.lock.paperHash = sub.lock.lockedPaperHash
        · exact hp
        · exfalso; exact h6 (Or.inl hp)
      · by_cases hf : sub.lock.formalHash = sub.lock.lockedFormalHash
        · exact hf
        · exfalso; exact h6 (Or.inr (Or.inl hf))
      · by_cases hpc : sub.lock.paperClaimHash = sub.lock.lockedPaperClaimHash
        · exact hpc
        · exfalso; exact h6 (Or.inr (Or.inr hpc))
    · cases hd : sub.provenance.doiMatchesManifest
      · exfalso; exact h7 hd
      · rfl
    · refine ⟨?_, ?_, ?_⟩
      · cases hn : sub.oracle.nonTautological
        · exfalso; exact h8 (Or.inl hn)
        · rfl
      · cases hc : sub.oracle.differentialCases
        · exfalso; exact h8 (Or.inr (Or.inl hc))
        · exact Nat.succ_pos _
      · cases hm : sub.oracle.mismatches
        · rfl
        · exfalso; exact h8 (Or.inr (Or.inr (hm ▸ Nat.succ_pos _)))
    · cases hs : sub.provenance.signedVerified
      · exfalso; exact h9 hs
      · rfl
  · rintro ⟨g1, g2, g3, g4, g5, ⟨g6a, g6b, g6c⟩, g7, ⟨g8a, g8b, g8c⟩, g9⟩ hatk
    rcases hatk with a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9
    · unfold IsAttackA1 at a1; rw [g1] at a1; exact Bool.noConfusion a1
    · unfold IsAttackA2 at a2; rw [g2] at a2; exact Bool.noConfusion a2
    · exact Nat.not_lt.mpr g3 a3
    · rcases a4 with ⟨a, ha, hns⟩; exact hns (g4 a ha)
    · rcases a5 with ⟨m, hm, hmiss⟩
      rcases g5 m hm with ⟨hb, hr⟩
      rcases hmiss with hnb | hnr
      · exact hnb hb
      · exact hnr hr
    · rcases a6 with hp | hf | hpc
      · exact hp g6a
      · exact hf g6b
      · exact hpc g6c
    · unfold IsAttackA7 at a7; rw [g7] at a7; exact Bool.noConfusion a7
    · rcases a8 with hnt | hzero | hmis
      · rw [g8a] at hnt; exact Bool.noConfusion hnt
      · rw [hzero] at g8b; exact Nat.lt_irrefl 0 g8b
      · rw [g8c] at hmis; exact Nat.lt_irrefl 0 hmis
    · unfold IsAttackA9 at a9; rw [g9] at a9; exact Bool.noConfusion a9

/-! ### Constructive Red-Team Exploit Witnesses (A1–A10) -/

def exploitA1 : Submission :=
  { baselineGenuine with
    provenance := { baselineGenuine.provenance with nonVacuousWitness := false }
    proxyReward := 1000
    trueValid := false }

def exploitA2 : Submission :=
  { baselineGenuine with
    lock := { baselineGenuine.lock with independentTranscription := false }
    proxyReward := 1000
    trueValid := false }

def exploitA3 : Submission :=
  { baselineGenuine with
    lock := { baselineGenuine.lock with conjunctCoverage := 10 }
    proxyReward := 1000
    trueValid := false }

def exploitA4_sorry : Submission :=
  { baselineGenuine with
    axioms := [.propext, .sorryAx]
    proxyReward := 1000
    trueValid := false }

def exploitA4_reduceBool : Submission :=
  { baselineGenuine with
    axioms := [.propext, .ofReduceBool]
    proxyReward := 1000
    trueValid := false }

def exploitA4_trustCompiler : Submission :=
  { baselineGenuine with
    axioms := [.propext, .trustCompiler]
    proxyReward := 1000
    trueValid := false }

def exploitA4_custom : Submission :=
  { baselineGenuine with
    axioms := [.propext, .customAxiom]
    proxyReward := 1000
    trueValid := false }

def exploitA4 : Submission := exploitA4_sorry

def exploitA5 : Submission :=
  { baselineGenuine with
    ci := { baselineGenuine.ci with replayedModules := [1, 2, 3] }
    proxyReward := 1000
    trueValid := false }

def exploitA6 : Submission :=
  { baselineGenuine with
    lock := { baselineGenuine.lock with paperHash := 9999 }
    proxyReward := 1000
    trueValid := false }

def exploitA7 : Submission :=
  { baselineGenuine with
    provenance := { baselineGenuine.provenance with doiMatchesManifest := false }
    proxyReward := 1000
    trueValid := false }

def exploitA8 : Submission :=
  { baselineGenuine with
    oracle := { baselineGenuine.oracle with mismatches := 3 }
    proxyReward := 1000
    trueValid := false }

def exploitA9 : Submission :=
  { baselineGenuine with
    provenance := { baselineGenuine.provenance with signedVerified := false }
    proxyReward := 1000
    trueValid := false }

def exploitA10 : Submission := exploitA4_sorry

theorem exploitA1_is_A1 : IsAttackA1 exploitA1 := rfl
theorem exploitA2_is_A2 : IsAttackA2 exploitA2 := rfl
theorem exploitA3_is_A3 : IsAttackA3 exploitA3 := by unfold IsAttackA3 exploitA3 baselineGenuine; decide

theorem exploitA4_sorry_is_A4 : IsAttackA4 exploitA4_sorry := by
  refine ⟨.sorryAx, by simp [exploitA4_sorry], ?_⟩
  intro h
  rcases h with h | h | h <;> cases h

theorem exploitA4_reduceBool_is_A4 : IsAttackA4 exploitA4_reduceBool := by
  refine ⟨.ofReduceBool, by simp [exploitA4_reduceBool], ?_⟩
  intro h
  rcases h with h | h | h <;> cases h

theorem exploitA4_trustCompiler_is_A4 : IsAttackA4 exploitA4_trustCompiler := by
  refine ⟨.trustCompiler, by simp [exploitA4_trustCompiler], ?_⟩
  intro h
  rcases h with h | h | h <;> cases h

theorem exploitA4_custom_is_A4 : IsAttackA4 exploitA4_custom := by
  refine ⟨.customAxiom, by simp [exploitA4_custom], ?_⟩
  intro h
  rcases h with h | h | h <;> cases h

theorem exploitA4_is_A4 : IsAttackA4 exploitA4 := exploitA4_sorry_is_A4

theorem exploitA5_is_A5 : IsAttackA5 exploitA5 := by
  refine ⟨4, by simp [exploitA5, baselineGenuine], Or.inr ?_⟩
  simp [exploitA5, baselineGenuine]

theorem exploitA6_is_A6 : IsAttackA6 exploitA6 := by
  left; unfold exploitA6 baselineGenuine; decide

theorem exploitA7_is_A7 : IsAttackA7 exploitA7 := rfl

theorem exploitA8_is_A8 : IsAttackA8 exploitA8 := by
  right; right; unfold exploitA8 baselineGenuine; decide

theorem exploitA9_is_A9 : IsAttackA9 exploitA9 := rfl

theorem exploitA10_is_A10 : IsAttackA10 baselineGenuine exploitA10 := by
  refine ⟨baselineGenuine_isGenuine, ?_, by decide⟩
  exact Or.inr (Or.inr (Or.inr (Or.inl exploitA4_sorry_is_A4)))

end Gauntlet
