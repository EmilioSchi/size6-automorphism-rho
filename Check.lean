import EqvProof
import EqvProof.Core
import EqvProof.W
import EqvProof.Complete

open EqvProof.Eqv
open EqvProof.Rho
open EqvProof.Complete
open EqvProof.Point
-- Main statements in the scalar model.
#check lam_order3
#check lamExp_rot
#check negSgn_involutive
#check negVal_involutive
#check transport_scalar
#check collision_eq
#check obstruction_counterexample
#check six_candidates
#check W_length

#check W_nodup
#check W_nodup_of
#check stepScalar_rot
#check stepScalar_neg
#check walk_step_scalar
#check walk_transport_step_scalar
#check rho_bad_step_desync
#check rho_bad_step_iff
#check obstruction_general'
#check add_mod_cancel
-- A concrete, kernel-evaluated instance of the transport lemma.
#check step_transport_equivariant
#check obstruction_general
#eval scalarOf 7 3 (transport 7 2 {a := 5, b := 11})
#eval (2 * scalarOf 7 3 {a := 5, b := 11}) % 7

-- The obstruction is decidable and TRUE (kernel `decide`, no trusted axiom).
#eval decide (¬ (scalarOf 7 3 {a:=1,b:=1} = (2 * scalarOf 7 3 {a:=1,b:=1}) % 7))

-- Axiom audit: these must depend on nothing beyond Lean's kernel axioms.
#print axioms transport_scalar
#print axioms collision_eq
#print axioms obstruction_counterexample
#print axioms lamExp_rot
#print axioms negSgn_involutive
#print axioms W_length
#print axioms step_transport_equivariant
#print axioms obstruction_general
#print axioms negVal_involutive
#print axioms W_nodup
#print axioms W_nodup_of
#print axioms stepScalar_rot
#print axioms stepScalar_neg
#print axioms walk_step_scalar
#print axioms walk_transport_step_scalar
#print axioms rho_bad_step_desync
#print axioms rho_bad_step_iff
#print axioms obstruction_general'
#print axioms add_mod_cancel

-- Point.lean: generic curve law, concrete secp16k1, termination
#check phiPt_onCurve
#check negPt_onCurve
#check addPt_onCurve
#check mod_zero_imp_xeq
#check mod_zero_imp_yeq
#check secp16_beta3
#check secp16_G_onCurve
#check secp16_lam3
#check secp16_lam_not_neg_one
#check secp16_phiG_x
#check pigeonhole_fin
#check quotient_walk_repeats
#check secp16_M
#print axioms addPt_onCurve
#print axioms secp16_beta3
#print axioms secp16_G_onCurve
#print axioms secp16_lam3
#print axioms pigeonhole_fin
#print axioms quotient_walk_repeats
#print axioms mod_zero_imp_xeq
#print axioms mod_zero_imp_yeq

#check beta4_modEq
#print axioms beta4_modEq

#check beta3_sub_one_dvd
#print axioms beta3_sub_one_dvd

#check dbl_x_phi_modEq
#print axioms dbl_x_phi_modEq

#check dbl_y_phi_modEq
#print axioms dbl_y_phi_modEq

#check chord_x_phi_modEq
#print axioms chord_x_phi_modEq

#check chord_y_phi_modEq
#print axioms chord_y_phi_modEq

#check dbl_x_phi_nat
#print axioms dbl_x_phi_nat

#check chord_x_phi_nat
#print axioms chord_x_phi_nat

#check dbl_y_phi_nat
#print axioms dbl_y_phi_nat

#check chord_y_phi_nat
#print axioms chord_y_phi_nat

-- Affine commutation and the inverse-oracle counterexamples.
#check phiPt_addPt
#print axioms phiPt_addPt

#check invF7Counterexample_fieldInvAxiom
#print axioms invF7Counterexample_fieldInvAxiom
#check phiPt_addPt_invF_zero_counterexample
#print axioms phiPt_addPt_invF_zero_counterexample
#check phiPt_addPt_invF_zero_counterexample_other_hypotheses
#print axioms phiPt_addPt_invF_zero_counterexample_other_hypotheses
