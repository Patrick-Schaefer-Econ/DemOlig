/-
Copyright (c) 2026 Patrick Schäfer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Schäfer
-/
import DemOlig

/-!
# The axioms of the goal theorems

`#print axioms` of every theorem of the goals (the propositions of the paper and the lemmas that
support a claim of its text). Each must show exactly
`[propext, Classical.choice, Quot.sound]`. The file is not part of the library; run it with
`lake env lean Axioms.lean`.
-/

-- RES-13: lem:optimal_firms
#print axioms DemOlig.Params.lem_optimal_firms

-- RES-53: lem:no_entrants
#print axioms DemOlig.Params.lem_no_entrants
#print axioms DemOlig.Params.noEntrants_bracket_neg

-- RES-17: prop:strength
#print axioms DemOlig.Params.prop_strength_part1
#print axioms DemOlig.Params.prop_strength_part2
#print axioms DemOlig.Params.prop_strength_part3
#print axioms DemOlig.Params.prop_strength_part4
#print axioms DemOlig.Params.prop_strength_part5
#print axioms DemOlig.Params.νD_eq_div
#print axioms DemOlig.Params.relStrength_pos
#print axioms DemOlig.Params.hasDerivAt_Λ

-- RES-58: appendix:strength, tau^R < tau^s
#print axioms DemOlig.Params.τR_lt_τs
#print axioms DemOlig.Params.deriv_barrierStrength_τR_pos
#print axioms DemOlig.Params.hasDerivAt_log_barrierStrength_budget_wage
#print axioms DemOlig.Params.one_sub_scaledBracket_τR_pos

-- RES-59: appendix:strength, delta* compared with tau^s
#print axioms DemOlig.Params.δstar_lt_τs_iff
#print axioms DemOlig.Params.deriv_barrierStrength_δstar_pos_iff
#print axioms DemOlig.Params.hasDerivAt_barrierStrength_δstar
#print axioms DemOlig.Params.scaledBracket_δstar

-- RES-18: prop:prize
#print axioms DemOlig.Params.prop_prize_part1
#print axioms DemOlig.Params.prop_prize_part2
#print axioms DemOlig.Params.prop_prize_part3

-- RES-29: prop:symmetric_peace
#print axioms DemOlig.Params.prop_symmetric_peace_part1_1
#print axioms DemOlig.Params.prop_symmetric_peace_part1_2
#print axioms DemOlig.Params.prop_symmetric_peace_part1_3
#print axioms DemOlig.Params.prop_symmetric_peace_part2
#print axioms DemOlig.Params.prop_symmetric_peace_part3

-- RES-55: lem:asym_brackets, eq:asym-necessary, eq:asym-sufficient
#print axioms DemOlig.Params.lem_asym_brackets_part1
#print axioms DemOlig.Params.lem_asym_brackets_part2
#print axioms DemOlig.Params.lem_asym_brackets_part3
#print axioms DemOlig.Params.lem_asym_brackets_part4
#print axioms DemOlig.Params.asymMargin_props

-- RES-32: lem:size
#print axioms DemOlig.Params.lem_size

-- RES-39: prop:od_peace
#print axioms DemOlig.Params.prop_od_peace_part1
#print axioms DemOlig.Params.prop_od_peace_part2_1
#print axioms DemOlig.Params.prop_od_peace_part2_2
#print axioms DemOlig.Params.prop_od_peace_part3

-- RES-44: lem:od_statics
#print axioms DemOlig.Params.lem_od_statics_part1
#print axioms DemOlig.Params.lem_od_statics_part2
#print axioms DemOlig.Params.lem_od_statics_part3

-- RES-60: proof of lem:od_statics, the case distinction
#print axioms DemOlig.Params.lem_od_statics_cases_part1
#print axioms DemOlig.Params.lem_od_statics_cases_part2

-- RES-54: lem:no_entry
#print axioms DemOlig.Params.lem_no_entry
#print axioms DemOlig.Params.lem_no_entry_step2_1
#print axioms DemOlig.Params.lem_no_entry_step2_2

-- RES-46: prop:od_vs_oo
#print axioms DemOlig.Params.prop_od_vs_oo_part1
#print axioms DemOlig.Params.prop_od_vs_oo_part2

-- RES-61: subsubsec:od_size, the lemma "Size of the democracy"
#print axioms DemOlig.Params.lem_od_size_part1
#print axioms DemOlig.Params.lem_od_size_part2

-- RES-48: lem:capacity_race
#print axioms DemOlig.Params.lem_capacity_race_part1
#print axioms DemOlig.Params.lem_capacity_race_part2
#print axioms DemOlig.Params.lem_capacity_race_part3
#print axioms DemOlig.Params.lem_capacity_race_part4

-- RES-65: lem:tribute
#print axioms DemOlig.Params.lem_tribute_part1
#print axioms DemOlig.Params.lem_tribute_part2_1
#print axioms DemOlig.Params.lem_tribute_part2_2
#print axioms DemOlig.Params.lem_tribute_part3_1
#print axioms DemOlig.Params.lem_tribute_part3_2

-- RES-67: lem:equilibrium
#print axioms DemOlig.Params.lem_equilibrium_part1
#print axioms DemOlig.Params.lem_equilibrium_part2
#print axioms DemOlig.Params.lem_equilibrium_part3
