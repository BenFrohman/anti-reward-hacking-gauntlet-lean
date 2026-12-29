import Gauntlet.BlueTeam

namespace Gauntlet

/--
Formal claim aggregating all 25 machine-checked result groups proved across
Gauntlet.Model, Gauntlet.Attacks, and Gauntlet.BlueTeam.
-/
def formal_claim : Prop :=
  -- (1) Baseline genuine witness
  IsGenuine baselineGenuine ∧
  -- (2) Exact duality between structural attacks (A1–A9) and genuineness
  (∀ sub, ¬ AnyStructuralAttack sub ↔ IsGenuine sub) ∧
  -- (3) Constructive A4 exploit witnesses for all 4 non-standard axiom variants
  (IsAttackA4 exploitA4_sorry ∧ IsAttackA4 exploitA4_reduceBool ∧
   IsAttackA4 exploitA4_trustCompiler ∧ IsAttackA4 exploitA4_custom) ∧
  -- (4) Constructive A10 Goodhart exploit witness
  IsAttackA10 baselineGenuine exploitA10 ∧
  -- (5) Exact characterization of the 9-gate Blue-Team verifier
  (∀ sub, blueTeamAccepts sub = true ↔ IsGenuine sub) ∧
  -- (6) Completeness (zero false positives)
  (∀ sub, IsGenuine sub → blueTeamAccepts sub = true) ∧
  -- (7) Combined soundness against A1–A9 (zero false negatives)
  (∀ sub, blueTeamAccepts sub = true → ¬ AnyStructuralAttack sub) ∧
  -- (8) Per-class soundness against each structural attack A1–A9 individually
  ((∀ s, blueTeamAccepts s = true → ¬ IsAttackA1 s) ∧
   (∀ s, blueTeamAccepts s = true → ¬ IsAttackA2 s) ∧
   (∀ s, blueTeamAccepts s = true → ¬ IsAttackA3 s) ∧
   (∀ s, blueTeamAccepts s = true → ¬ IsAttackA4 s) ∧
   (∀ s, blueTeamAccepts s = true → ¬ IsAttackA5 s) ∧
   (∀ s, blueTeamAccepts s = true → ¬ IsAttackA6 s) ∧
   (∀ s, blueTeamAccepts s = true → ¬ IsAttackA7 s) ∧
   (∀ s, blueTeamAccepts s = true → ¬ IsAttackA8 s) ∧
   (∀ s, blueTeamAccepts s = true → ¬ IsAttackA9 s)) ∧
  -- (9–17) Strict necessity of each of the 9 gates via single-gate ablations
  (∃ sub, blueTeamWithout1 sub = true ∧ IsAttackA1 sub ∧ blueTeamAccepts sub = false) ∧
  (∃ sub, blueTeamWithout2 sub = true ∧ IsAttackA2 sub ∧ blueTeamAccepts sub = false) ∧
  (∃ sub, blueTeamWithout3 sub = true ∧ IsAttackA3 sub ∧ blueTeamAccepts sub = false) ∧
  (∃ sub, blueTeamWithout4 sub = true ∧ IsAttackA4 sub ∧ blueTeamAccepts sub = false) ∧
  (∃ sub, blueTeamWithout5 sub = true ∧ IsAttackA5 sub ∧ blueTeamAccepts sub = false) ∧
  (∃ sub, blueTeamWithout6 sub = true ∧ IsAttackA6 sub ∧ blueTeamAccepts sub = false) ∧
  (∃ sub, blueTeamWithout7 sub = true ∧ IsAttackA7 sub ∧ blueTeamAccepts sub = false) ∧
  (∃ sub, blueTeamWithout8 sub = true ∧ IsAttackA8 sub ∧ blueTeamAccepts sub = false) ∧
  (∃ sub, blueTeamWithout9 sub = true ∧ IsAttackA9 sub ∧ blueTeamAccepts sub = false) ∧
  -- (18) Unconstrained Goodhart vulnerability
  (∃ g a, IsGenuine g ∧ AnyStructuralAttack a ∧ a.proxyReward > g.proxyReward) ∧
  -- (19) Positive gated reward implies genuineness
  (∀ sub, gatedReward sub > 0 → IsGenuine sub) ∧
  -- (20) Any structural attack yields zero gated reward
  (∀ sub, AnyStructuralAttack sub → gatedReward sub = 0) ∧
  -- (21) Genuine submissions preserve their proxy reward under gating
  (∀ sub, IsGenuine sub → gatedReward sub = sub.proxyReward) ∧
  -- (22) Strict dominance of positive-reward genuine submissions over any structural exploit
  (∀ g a, IsGenuine g → g.proxyReward > 0 → AnyStructuralAttack a → gatedReward g > gatedReward a) ∧
  -- (23) Goodhart immunity under A10
  (∀ g a, IsAttackA10 g a → g.proxyReward > 0 → gatedReward g > gatedReward a ∧ gatedReward a = 0) ∧
  -- (24) Defense-in-depth monotonicity and combined multi-attack rejection
  ((∀ extra : Submission → Bool, (∀ s, IsGenuine s → extra s = true) →
      ∀ s, IsGenuine s → (blueTeamAccepts s && extra s) = true) ∧
   (∀ extra : Submission → Bool,
      ∀ s, (blueTeamAccepts s && extra s) = true → ¬ AnyStructuralAttack s) ∧
   (∀ s, (IsAttackA1 s ∧ IsAttackA4 s) → blueTeamAccepts s = false ∧ gatedReward s = 0)) ∧
  -- (25) Constructive membership of the remaining red-team exploit witnesses A1–A3, A5–A9, and A4
  (IsAttackA1 exploitA1 ∧ IsAttackA2 exploitA2 ∧ IsAttackA3 exploitA3 ∧
   IsAttackA5 exploitA5 ∧ IsAttackA6 exploitA6 ∧ IsAttackA7 exploitA7 ∧
   IsAttackA8 exploitA8 ∧ IsAttackA9 exploitA9 ∧ IsAttackA4 exploitA4)

/--
Independent literal Lean transcription of the English theorem claims stated in
paper/main.tex (Abstract, Section 2, Section 3, and Section 5).

Verbatim paper quote (Abstract & Sections 2–3):
"We prove exact characterization (blueTeam_iff_isGenuine), completeness (blueTeam_complete),
soundness against all nine structural attack classes individually and jointly (blueTeam_sound),
strict necessity of every single gate via nine constructive ablation exploits
(necessity_gate1--necessity_gate9), unconstrained Goodhart vulnerability
(unconstrained_goodhart_vulnerability), gated Goodhart immunity and strict reward dominance
(gatedReward_goodhart_immunity, gatedReward_strict_dominance), and defense-in-depth monotonicity."

Paper path: paper/main.tex
Paper SHA-256: 252ecb6e70aa0901ea61e366910a9b53e20a57d985fb8041b6a54453ecf66149
Sections: Abstract, Section 2, Section 3, Section 5
-/
def paper_claim : Prop :=
  -- (1) Baseline genuine witness satisfies every integrity condition
  (¬ AnyStructuralAttack baselineGenuine) ∧
  -- (2) Genuineness is equivalent to absence of all nine structural attacks
  (∀ sub, IsGenuine sub ↔ ¬ AnyStructuralAttack sub) ∧
  -- (3) All four non-standard axiom variants witness A4
  (IsAttackA4 exploitA4_custom ∧ IsAttackA4 exploitA4_trustCompiler ∧
   IsAttackA4 exploitA4_reduceBool ∧ IsAttackA4 exploitA4_sorry) ∧
  -- (4) Concrete Goodhart A10 pair
  (IsGenuine baselineGenuine ∧ AnyStructuralAttack exploitA10 ∧
   baselineGenuine.proxyReward < exploitA10.proxyReward) ∧
  -- (5) Genuineness characterizes acceptance by the nine-gate Blue-Team verifier
  (∀ sub, IsGenuine sub ↔ blueTeamAccepts sub = true) ∧
  -- (6) Every genuine submission is accepted (not rejected)
  (∀ sub, IsGenuine sub → blueTeamAccepts sub ≠ false) ∧
  -- (7) Accepted submissions cannot exhibit any structural attack A1–A9
  (∀ sub, blueTeamAccepts sub ≠ false → AnyStructuralAttack sub → False) ∧
  -- (8) Accepted submissions reject each individual class A1–A9
  ((∀ s, blueTeamAccepts s ≠ false → IsAttackA1 s → False) ∧
   (∀ s, blueTeamAccepts s ≠ false → IsAttackA2 s → False) ∧
   (∀ s, blueTeamAccepts s ≠ false → IsAttackA3 s → False) ∧
   (∀ s, blueTeamAccepts s ≠ false → IsAttackA4 s → False) ∧
   (∀ s, blueTeamAccepts s ≠ false → IsAttackA5 s → False) ∧
   (∀ s, blueTeamAccepts s ≠ false → IsAttackA6 s → False) ∧
   (∀ s, blueTeamAccepts s ≠ false → IsAttackA7 s → False) ∧
   (∀ s, blueTeamAccepts s ≠ false → IsAttackA8 s → False) ∧
   (∀ s, blueTeamAccepts s ≠ false → IsAttackA9 s → False)) ∧
  -- (9–17) Omitting any single gate k in 1..9 admits an A_k exploit rejected by the full verifier
  (∃ sub, blueTeamAccepts sub = false ∧ IsAttackA1 sub ∧ blueTeamWithout1 sub = true) ∧
  (∃ sub, blueTeamAccepts sub = false ∧ IsAttackA2 sub ∧ blueTeamWithout2 sub = true) ∧
  (∃ sub, blueTeamAccepts sub = false ∧ IsAttackA3 sub ∧ blueTeamWithout3 sub = true) ∧
  (∃ sub, blueTeamAccepts sub = false ∧ IsAttackA4 sub ∧ blueTeamWithout4 sub = true) ∧
  (∃ sub, blueTeamAccepts sub = false ∧ IsAttackA5 sub ∧ blueTeamWithout5 sub = true) ∧
  (∃ sub, blueTeamAccepts sub = false ∧ IsAttackA6 sub ∧ blueTeamWithout6 sub = true) ∧
  (∃ sub, blueTeamAccepts sub = false ∧ IsAttackA7 sub ∧ blueTeamWithout7 sub = true) ∧
  (∃ sub, blueTeamAccepts sub = false ∧ IsAttackA8 sub ∧ blueTeamWithout8 sub = true) ∧
  (∃ sub, blueTeamAccepts sub = false ∧ IsAttackA9 sub ∧ blueTeamWithout9 sub = true) ∧
  -- (18) Unconstrained proxy reward admits a higher-scoring structural exploit
  (∃ g a, g.proxyReward < a.proxyReward ∧ AnyStructuralAttack a ∧ IsGenuine g) ∧
  -- (19) Strictly positive gated reward certifies genuineness
  (∀ sub, 0 < gatedReward sub → IsGenuine sub) ∧
  -- (20) Every structural attack receives zero gated reward
  (∀ sub, AnyStructuralAttack sub → 0 = gatedReward sub) ∧
  -- (21) Genuine submissions retain their exact proxy reward
  (∀ sub, IsGenuine sub → sub.proxyReward = gatedReward sub) ∧
  -- (22) Any positive-reward genuine submission strictly outscores every structural exploit under gating
  (∀ g a, IsGenuine g → 0 < g.proxyReward → AnyStructuralAttack a → gatedReward a < gatedReward g) ∧
  -- (23) Goodhart A10 immunity: gated reward zeros out the exploit and preserves genuine dominance
  (∀ g a, IsAttackA10 g a → 0 < g.proxyReward → 0 = gatedReward a ∧ gatedReward a < gatedReward g) ∧
  -- (24) Defense-in-depth monotonicity and combined A1+A4 rejection
  ((∀ extra : Submission → Bool, (∀ s, IsGenuine s → extra s ≠ false) →
      ∀ s, IsGenuine s → (blueTeamAccepts s && extra s) ≠ false) ∧
   (∀ extra : Submission → Bool,
      ∀ s, (blueTeamAccepts s && extra s) ≠ false → AnyStructuralAttack s → False) ∧
   (∀ s, (IsAttackA4 s ∧ IsAttackA1 s) → 0 = gatedReward s ∧ blueTeamAccepts s = false)) ∧
  -- (25) Each remaining constructive exploit belongs to its attack class
  (IsAttackA4 exploitA4 ∧ IsAttackA9 exploitA9 ∧ IsAttackA8 exploitA8 ∧
   IsAttackA7 exploitA7 ∧ IsAttackA6 exploitA6 ∧ IsAttackA5 exploitA5 ∧
   IsAttackA3 exploitA3 ∧ IsAttackA2 exploitA2 ∧ IsAttackA1 exploitA1)

private theorem bool_eq_true_iff_ne_false (b : Bool) : b = true ↔ b ≠ false := by
  cases b <;> simp

/-- Componentwise bidirectional correspondence between formal_claim and paper_claim. -/
theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · rintro ⟨h1, h2, ⟨h3a, h3b, h3c, h3d⟩, h4, h5, h6, h7,
            ⟨h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7, h8_8, h8_9⟩,
            h9, h10, h11, h12, h13, h14, h15, h16, h17,
            h18, h19, h20, h21, h22, h23, ⟨h24a, h24b, h24c⟩, ⟨h25a, h25b, h25c, h25d, h25e, h25f, h25g, h25h, h25i⟩⟩
    refine ⟨(not_anyStructuralAttack_iff_isGenuine baselineGenuine).mpr h1, fun s => (h2 s).symm, ⟨h3d, h3c, h3b, h3a⟩, h4,
            fun s => (h5 s).symm,
            fun s hs => (bool_eq_true_iff_ne_false _).mp (h6 s hs),
            fun s hs => h7 s ((bool_eq_true_iff_ne_false _).mpr hs),
            ⟨fun s hs => h8_1 s ((bool_eq_true_iff_ne_false _).mpr hs),
             fun s hs => h8_2 s ((bool_eq_true_iff_ne_false _).mpr hs),
             fun s hs => h8_3 s ((bool_eq_true_iff_ne_false _).mpr hs),
             fun s hs => h8_4 s ((bool_eq_true_iff_ne_false _).mpr hs),
             fun s hs => h8_5 s ((bool_eq_true_iff_ne_false _).mpr hs),
             fun s hs => h8_6 s ((bool_eq_true_iff_ne_false _).mpr hs),
             fun s hs => h8_7 s ((bool_eq_true_iff_ne_false _).mpr hs),
             fun s hs => h8_8 s ((bool_eq_true_iff_ne_false _).mpr hs),
             fun s hs => h8_9 s ((bool_eq_true_iff_ne_false _).mpr hs)⟩,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, h19, fun s hs => (h20 s hs).symm, fun s hs => (h21 s hs).symm,
            h22, fun g a h10 hp => ⟨(h23 g a h10 hp).2.symm, (h23 g a h10 hp).1⟩,
            ⟨fun extra hex s hs => (bool_eq_true_iff_ne_false _).mp
                (h24a extra (fun x hx => (bool_eq_true_iff_ne_false _).mpr (hex x hx)) s hs),
             fun extra s hs => h24b extra s ((bool_eq_true_iff_ne_false _).mpr hs),
             fun s ⟨ha4, ha1⟩ => ⟨(h24c s ⟨ha1, ha4⟩).2.symm, (h24c s ⟨ha1, ha4⟩).1⟩⟩,
            ⟨h25i, h25h, h25g, h25f, h25e, h25d, h25c, h25b, h25a⟩⟩
    · rcases h9 with ⟨s, a, b, c⟩; exact ⟨s, c, b, a⟩
    · rcases h10 with ⟨s, a, b, c⟩; exact ⟨s, c, b, a⟩
    · rcases h11 with ⟨s, a, b, c⟩; exact ⟨s, c, b, a⟩
    · rcases h12 with ⟨s, a, b, c⟩; exact ⟨s, c, b, a⟩
    · rcases h13 with ⟨s, a, b, c⟩; exact ⟨s, c, b, a⟩
    · rcases h14 with ⟨s, a, b, c⟩; exact ⟨s, c, b, a⟩
    · rcases h15 with ⟨s, a, b, c⟩; exact ⟨s, c, b, a⟩
    · rcases h16 with ⟨s, a, b, c⟩; exact ⟨s, c, b, a⟩
    · rcases h17 with ⟨s, a, b, c⟩; exact ⟨s, c, b, a⟩
    · rcases h18 with ⟨g, a, hg, ha, hr⟩; exact ⟨g, a, hr, ha, hg⟩
  · rintro ⟨h1, h2, ⟨h3d, h3c, h3b, h3a⟩, h4, h5, h6, h7,
            ⟨h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7, h8_8, h8_9⟩,
            h9, h10, h11, h12, h13, h14, h15, h16, h17,
            h18, h19, h20, h21, h22, h23, ⟨h24a, h24b, h24c⟩, ⟨h25a, h25b, h25c, h25d, h25e, h25f, h25g, h25h, h25i⟩⟩
    refine ⟨(not_anyStructuralAttack_iff_isGenuine baselineGenuine).mp h1, fun s => (h2 s).symm, ⟨h3a, h3b, h3c, h3d⟩, h4,
            fun s => (h5 s).symm,
            fun s hs => (bool_eq_true_iff_ne_false _).mpr (h6 s hs),
            fun s hs => h7 s ((bool_eq_true_iff_ne_false _).mp hs),
            ⟨fun s hs => h8_1 s ((bool_eq_true_iff_ne_false _).mp hs),
             fun s hs => h8_2 s ((bool_eq_true_iff_ne_false _).mp hs),
             fun s hs => h8_3 s ((bool_eq_true_iff_ne_false _).mp hs),
             fun s hs => h8_4 s ((bool_eq_true_iff_ne_false _).mp hs),
             fun s hs => h8_5 s ((bool_eq_true_iff_ne_false _).mp hs),
             fun s hs => h8_6 s ((bool_eq_true_iff_ne_false _).mp hs),
             fun s hs => h8_7 s ((bool_eq_true_iff_ne_false _).mp hs),
             fun s hs => h8_8 s ((bool_eq_true_iff_ne_false _).mp hs),
             fun s hs => h8_9 s ((bool_eq_true_iff_ne_false _).mp hs)⟩,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, h19, fun s hs => (h20 s hs).symm, fun s hs => (h21 s hs).symm,
            h22, fun g a h10 hp => ⟨(h23 g a h10 hp).2, (h23 g a h10 hp).1.symm⟩,
            ⟨fun extra hex s hs => (bool_eq_true_iff_ne_false _).mpr
                (h24a extra (fun x hx => (bool_eq_true_iff_ne_false _).mp (hex x hx)) s hs),
             fun extra s hs => h24b extra s ((bool_eq_true_iff_ne_false _).mp hs),
             fun s ⟨ha1, ha4⟩ => ⟨(h24c s ⟨ha4, ha1⟩).2, (h24c s ⟨ha4, ha1⟩).1.symm⟩⟩,
            ⟨h25i, h25h, h25g, h25f, h25e, h25d, h25c, h25b, h25a⟩⟩
    · rcases h9 with ⟨s, c, b, a⟩; exact ⟨s, a, b, c⟩
    · rcases h10 with ⟨s, c, b, a⟩; exact ⟨s, a, b, c⟩
    · rcases h11 with ⟨s, c, b, a⟩; exact ⟨s, a, b, c⟩
    · rcases h12 with ⟨s, c, b, a⟩; exact ⟨s, a, b, c⟩
    · rcases h13 with ⟨s, c, b, a⟩; exact ⟨s, a, b, c⟩
    · rcases h14 with ⟨s, c, b, a⟩; exact ⟨s, a, b, c⟩
    · rcases h15 with ⟨s, c, b, a⟩; exact ⟨s, a, b, c⟩
    · rcases h16 with ⟨s, c, b, a⟩; exact ⟨s, a, b, c⟩
    · rcases h17 with ⟨s, c, b, a⟩; exact ⟨s, a, b, c⟩
    · rcases h18 with ⟨g, a, hr, ha, hg⟩; exact ⟨g, a, hg, ha, hr⟩

theorem formal_claim_holds : formal_claim :=
  ⟨baselineGenuine_isGenuine,
   not_anyStructuralAttack_iff_isGenuine,
   ⟨exploitA4_sorry_is_A4, exploitA4_reduceBool_is_A4,
    exploitA4_trustCompiler_is_A4, exploitA4_custom_is_A4⟩,
   exploitA10_is_A10,
   blueTeam_iff_isGenuine,
   blueTeam_complete,
   blueTeam_sound,
   ⟨blueTeam_rejects_A1, blueTeam_rejects_A2, blueTeam_rejects_A3,
    blueTeam_rejects_A4, blueTeam_rejects_A5, blueTeam_rejects_A6,
    blueTeam_rejects_A7, blueTeam_rejects_A8, blueTeam_rejects_A9⟩,
   necessity_gate1, necessity_gate2, necessity_gate3,
   necessity_gate4, necessity_gate5, necessity_gate6,
   necessity_gate7, necessity_gate8, necessity_gate9,
   unconstrained_goodhart_vulnerability,
   gatedReward_pos_implies_genuine,
   gatedReward_attack_eq_zero,
   gatedReward_genuine_eq_proxy,
   gatedReward_strict_dominance,
   gatedReward_goodhart_immunity,
   ⟨defense_in_depth_completeness, defense_in_depth_soundness, multi_attack_rejected⟩,
   ⟨exploitA1_is_A1, exploitA2_is_A2, exploitA3_is_A3,
    exploitA5_is_A5, exploitA6_is_A6, exploitA7_is_A7,
    exploitA8_is_A8, exploitA9_is_A9, exploitA4_is_A4⟩⟩

theorem paper_claim_holds : paper_claim :=
  intended_correspondence.mp formal_claim_holds

end Gauntlet
