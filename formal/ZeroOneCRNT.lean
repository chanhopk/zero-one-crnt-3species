module

public import ZeroOneCRNT.Cone42Witness

/-! Root entry point for the three-species zero-one CRNT formalization. -/

#print axioms ZeroOneCRNT.reactant_iff_molecularity
#print axioms ZeroOneCRNT.standard_reaction_count
#print axioms ZeroOneCRNT.monomial_eq_mass_action
#print axioms ZeroOneCRNT.J_f_hasDerivAt
#print axioms ZeroOneCRNT.continuumRates_eq
#print axioms ZeroOneCRNT.degenerate_continuum_example

#print axioms ZeroOneCRNT.f21_eq_rows
#print axioms ZeroOneCRNT.J21_hasDerivAt
#print axioms ZeroOneCRNT.basisReaction_injective
#print axioms ZeroOneCRNT.basisReaction_contributes
#print axioms ZeroOneCRNT.ratesOfCoeff_basisReaction
#print axioms ZeroOneCRNT.sound_49_to_21
#print axioms ZeroOneCRNT.surjective_21_to_49

#print axioms ZeroOneCRNT.nondeg_pos_ss_implies_pos_sums
#print axioms ZeroOneCRNT.norm15_row_sums
#print axioms ZeroOneCRNT.norm_21_to_15

#print axioms ZeroOneCRNT.positive_N1_D1
#print axioms ZeroOneCRNT.norm15_positive_N1_D1
#print axioms ZeroOneCRNT.cleared_eq_subst
#print axioms ZeroOneCRNT.x_elimination_iff
#print axioms ZeroOneCRNT.global_x_elimination
#print axioms ZeroOneCRNT.J_F_hasDerivAt
#print axioms ZeroOneCRNT.schur_jacobian
#print axioms ZeroOneCRNT.elimination_preserves_nondegeneracy
#print axioms ZeroOneCRNT.nondegenerate_x_elimination_iff

#print axioms ZeroOneCRNT.coeffOfRates_agrees
#print axioms ZeroOneCRNT.ratesOfCoeff_agrees
#print axioms ZeroOneCRNT.global_x_elimination_of_sums

#print axioms ZeroOneCRNT.standard_reaction_count42
#print axioms ZeroOneCRNT.f21_injective
#print axioms ZeroOneCRNT.equiv_42_cone

#print axioms ZeroOneCRNT.charpoly_routhHurwitz
#print axioms ZeroOneCRNT.routhHurwitz_charpoly_root_re_neg
#print axioms ZeroOneCRNT.neg_det_implies_routhHurwitz
#print axioms ZeroOneCRNT.neg_det_implies_charpoly_root_re_neg
#print axioms ZeroOneCRNT.det_neg_iff_charpoly_root_re_neg
#print axioms ZeroOneCRNT.RatInterval.Expr.bounds_sound
#print axioms ZeroOneCRNT.witness_f21
#print axioms ZeroOneCRNT.witnessCone42_violations
#print axioms ZeroOneCRNT.witnessCoeff_not_inCone42
#print axioms ZeroOneCRNT.witnessRates_nat
#print axioms ZeroOneCRNT.witnessRates_bimolecular
#print axioms ZeroOneCRNT.witnessRates_inflows
#print axioms ZeroOneCRNT.exists_five_nondeg_pos_ss_tristable

#print axioms ZeroOneCRNT.m8_support_card
#print axioms ZeroOneCRNT.m7_support_card
#print axioms ZeroOneCRNT.m8Denominator_pos
#print axioms ZeroOneCRNT.m8_det_eq_of_root
#print axioms ZeroOneCRNT.exists_m8_five_nondeg_pos_ss_tristable
#print axioms ZeroOneCRNT.exists_m7_four_nondeg_pos_ss_bistable

#print axioms ZeroOneCRNT.RatInterval.jacobianBoxChecks_sound
#print axioms ZeroOneCRNT.exists_ordered_steady_states_from_boxes
#print axioms ZeroOneCRNT.cone42Rates_nonneg
#print axioms ZeroOneCRNT.cone42Rates_support
#print axioms ZeroOneCRNT.cone42Rates_card
#print axioms ZeroOneCRNT.cone42Rates_restricted
#print axioms ZeroOneCRNT.cone42Rates_nat_bound
#print axioms ZeroOneCRNT.cone42Rates_coeff
#print axioms ZeroOneCRNT.cone42_f
#print axioms ZeroOneCRNT.cone42Denominator_pos
#print axioms ZeroOneCRNT.cone42_reconstruction
#print axioms ZeroOneCRNT.exists_cone42_m11_five_nondeg_pos_ss_tristable
#print axioms ZeroOneCRNT.exists_cone42_m8_five_nondeg_pos_ss_tristable
#print axioms ZeroOneCRNT.exists_cone42_m8_exactly_five_pos_ss_tristable
#print axioms ZeroOneCRNT.cone42M7Reaction
#print axioms ZeroOneCRNT.cone42M7RateList
#print axioms ZeroOneCRNT.cone42M7Rates
#print axioms ZeroOneCRNT.cone42M7Rates_card42
#print axioms ZeroOneCRNT.cone42M7Rates_nat_bound
#print axioms ZeroOneCRNT.cone42M7Rates_max
#print axioms ZeroOneCRNT.cone42M7_f
#print axioms ZeroOneCRNT.cone42M7H
#print axioms ZeroOneCRNT.cone42M7Point
#print axioms ZeroOneCRNT.cone42M7Polynomial
#print axioms ZeroOneCRNT.cone42M7_reconstruction
#print axioms ZeroOneCRNT.cone42M7_pos_ss_iff
#print axioms ZeroOneCRNT.exists_cone42_m7_four_nondeg_pos_ss_bistable
#print axioms ZeroOneCRNT.exists_cone42_m7_exactly_four_pos_ss_bistable
#print axioms ZeroOneCRNT.cone42M7_det_neg_iff_charpoly_root_re_neg
