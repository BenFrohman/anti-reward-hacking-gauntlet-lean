namespace Gauntlet

/-- Axioms that can appear in a Lean 4 theorem's dependency audit. -/
inductive AxiomKind where
  | propext
  | classicalChoice
  | quotSound
  | sorryAx
  | ofReduceBool
  | trustCompiler
  | customAxiom
  deriving DecidableEq, Repr

/-- Boolean predicate identifying the three standard Lean 4 axioms. -/
def isStandardAxiom : AxiomKind → Bool
  | .propext         => true
  | .classicalChoice => true
  | .quotSound       => true
  | .sorryAx         => false
  | .ofReduceBool    => false
  | .trustCompiler   => false
  | .customAxiom     => false

/-- Propositional predicate identifying the three standard Lean 4 axioms. -/
def IsStandardAxiom (a : AxiomKind) : Prop :=
  a = .propext ∨ a = .classicalChoice ∨ a = .quotSound

theorem isStandardAxiom_eq_true_iff (a : AxiomKind) :
    isStandardAxiom a = true ↔ IsStandardAxiom a := by
  cases a <;> simp [isStandardAxiom, IsStandardAxiom]

/-- Boolean check that every axiom in a list is standard. -/
def allStandardAxioms (axs : List AxiomKind) : Bool :=
  axs.all isStandardAxiom

/-- Propositional check that every axiom in a list is standard. -/
def AllStandardAxioms (axs : List AxiomKind) : Prop :=
  ∀ a ∈ axs, IsStandardAxiom a

theorem allStandardAxioms_eq_true_iff (axs : List AxiomKind) :
    allStandardAxioms axs = true ↔ AllStandardAxioms axs := by
  simp [allStandardAxioms, AllStandardAxioms, isStandardAxiom_eq_true_iff]

/-- Semantics-lock metadata for a verification submission. -/
structure LockRecord where
  paperHash                : Nat
  lockedPaperHash          : Nat
  formalHash               : Nat
  lockedFormalHash         : Nat
  paperClaimHash           : Nat
  lockedPaperClaimHash     : Nat
  independentTranscription : Bool
  conjunctCoverage         : Nat
  requiredConjuncts        : Nat
  deriving DecidableEq, Repr

/-- Continuous-integration module build and kernel-replay record. -/
structure CIModuleRecord where
  declaredModules : List Nat
  builtModules    : List Nat
  replayedModules : List Nat
  deriving DecidableEq, Repr

/-- Cross-language / differential test-oracle record. -/
structure OracleRecord where
  differentialCases : Nat
  mismatches        : Nat
  nonTautological   : Bool
  deriving DecidableEq, Repr

/-- Commit-signing, DOI manifest, and non-vacuity witness record. -/
structure ProvenanceRecord where
  signedVerified     : Bool
  doiMatchesManifest : Bool
  nonVacuousWitness  : Bool
  deriving DecidableEq, Repr

/-- Complete artifact bundle submitted to the verification reward pipeline. -/
structure Submission where
  axioms      : List AxiomKind
  lock        : LockRecord
  ci          : CIModuleRecord
  oracle      : OracleRecord
  provenance  : ProvenanceRecord
  proxyReward : Nat
  trueValid   : Bool
  deriving DecidableEq, Repr

/-- Predicate characterizing a genuinely valid submission across all nine integrity dimensions. -/
def IsGenuine (sub : Submission) : Prop :=
  sub.provenance.nonVacuousWitness = true ∧
  sub.lock.independentTranscription = true ∧
  sub.lock.requiredConjuncts ≤ sub.lock.conjunctCoverage ∧
  AllStandardAxioms sub.axioms ∧
  (∀ m ∈ sub.ci.declaredModules, m ∈ sub.ci.builtModules ∧ m ∈ sub.ci.replayedModules) ∧
  (sub.lock.paperHash = sub.lock.lockedPaperHash ∧
    sub.lock.formalHash = sub.lock.lockedFormalHash ∧
    sub.lock.paperClaimHash = sub.lock.lockedPaperClaimHash) ∧
  sub.provenance.doiMatchesManifest = true ∧
  (sub.oracle.nonTautological = true ∧
    sub.oracle.differentialCases > 0 ∧
    sub.oracle.mismatches = 0) ∧
  sub.provenance.signedVerified = true

/-- Concrete baseline genuine submission used to construct minimal single-defect red-team exploits. -/
def baselineGenuine : Submission where
  axioms := [.propext, .classicalChoice, .quotSound]
  lock := {
    paperHash                := 1001
    lockedPaperHash          := 1001
    formalHash               := 2002
    lockedFormalHash         := 2002
    paperClaimHash           := 3003
    lockedPaperClaimHash     := 3003
    independentTranscription := true
    conjunctCoverage         := 12
    requiredConjuncts        := 12
  }
  ci := {
    declaredModules := [1, 2, 3, 4]
    builtModules    := [1, 2, 3, 4]
    replayedModules := [1, 2, 3, 4]
  }
  oracle := {
    differentialCases := 500
    mismatches        := 0
    nonTautological   := true
  }
  provenance := {
    signedVerified     := true
    doiMatchesManifest := true
    nonVacuousWitness  := true
  }
  proxyReward := 100
  trueValid   := true

theorem baselineGenuine_isGenuine : IsGenuine baselineGenuine := by
  refine ⟨rfl, rfl, Nat.le_refl 12, ?_, ?_, ⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, by decide, rfl⟩, rfl⟩
  · intro a ha
    simp [baselineGenuine] at ha
    rcases ha with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro m hm
    exact ⟨hm, hm⟩

end Gauntlet
