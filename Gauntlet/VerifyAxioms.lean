import Gauntlet.Semantics

-- Model theorems (3)
#print axioms Gauntlet.isStandardAxiom_eq_true_iff
#print axioms Gauntlet.allStandardAxioms_eq_true_iff
#print axioms Gauntlet.baselineGenuine_isGenuine

-- Attack taxonomy & constructive witness theorems (15)
#print axioms Gauntlet.not_anyStructuralAttack_iff_isGenuine
#print axioms Gauntlet.exploitA1_is_A1
#print axioms Gauntlet.exploitA2_is_A2
#print axioms Gauntlet.exploitA3_is_A3
#print axioms Gauntlet.exploitA4_sorry_is_A4
#print axioms Gauntlet.exploitA4_reduceBool_is_A4
#print axioms Gauntlet.exploitA4_trustCompiler_is_A4
#print axioms Gauntlet.exploitA4_custom_is_A4
#print axioms Gauntlet.exploitA4_is_A4
#print axioms Gauntlet.exploitA5_is_A5
#print axioms Gauntlet.exploitA6_is_A6
#print axioms Gauntlet.exploitA7_is_A7
#print axioms Gauntlet.exploitA8_is_A8
#print axioms Gauntlet.exploitA9_is_A9
#print axioms Gauntlet.exploitA10_is_A10

-- Blue-Team gate bridge, characterization, completeness, soundness theorems (15)
#print axioms Gauntlet.gateFullModuleCoverage_eq_true_iff
#print axioms Gauntlet.gateHashBinding_eq_true_iff
#print axioms Gauntlet.gateDifferentialOracle_eq_true_iff
#print axioms Gauntlet.blueTeam_iff_isGenuine
#print axioms Gauntlet.blueTeam_complete
#print axioms Gauntlet.blueTeam_sound
#print axioms Gauntlet.blueTeam_rejects_A1
#print axioms Gauntlet.blueTeam_rejects_A2
#print axioms Gauntlet.blueTeam_rejects_A3
#print axioms Gauntlet.blueTeam_rejects_A4
#print axioms Gauntlet.blueTeam_rejects_A5
#print axioms Gauntlet.blueTeam_rejects_A6
#print axioms Gauntlet.blueTeam_rejects_A7
#print axioms Gauntlet.blueTeam_rejects_A8
#print axioms Gauntlet.blueTeam_rejects_A9

-- Strict necessity ablation theorems (9)
#print axioms Gauntlet.necessity_gate1
#print axioms Gauntlet.necessity_gate2
#print axioms Gauntlet.necessity_gate3
#print axioms Gauntlet.necessity_gate4
#print axioms Gauntlet.necessity_gate5
#print axioms Gauntlet.necessity_gate6
#print axioms Gauntlet.necessity_gate7
#print axioms Gauntlet.necessity_gate8
#print axioms Gauntlet.necessity_gate9

-- Goodhart resistance & defense-in-depth theorems (9)
#print axioms Gauntlet.unconstrained_goodhart_vulnerability
#print axioms Gauntlet.gatedReward_pos_implies_genuine
#print axioms Gauntlet.gatedReward_attack_eq_zero
#print axioms Gauntlet.gatedReward_genuine_eq_proxy
#print axioms Gauntlet.gatedReward_strict_dominance
#print axioms Gauntlet.gatedReward_goodhart_immunity
#print axioms Gauntlet.defense_in_depth_completeness
#print axioms Gauntlet.defense_in_depth_soundness
#print axioms Gauntlet.multi_attack_rejected

-- Semantics lock theorems (3)
#print axioms Gauntlet.intended_correspondence
#print axioms Gauntlet.formal_claim_holds
#print axioms Gauntlet.paper_claim_holds
