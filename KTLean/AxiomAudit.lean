import KTLean.OctonionEuler
import KTLean.OctonionOrientation
import KTLean.SevenForcingCapstone
import KTLean.FanoAutomorphismCardinality
import KTLean.HurwitzBoundary
import KTLean.GlyphSpectralFibonacci
import KTLean.GlyphSpectralExponentialLimit
import KTLean.GlyphSpectralWallisLimit
import KTLean.GravityRegistrationCertificate

/-!
# Axiom dependencies of retained mathematical results

This selection covers the six frozen octonion/Euler modules, the finite
Fano results, dimensions of constructed carriers, classical recurrence
limits, and numerical enclosures of the explicitly conjectured formula.

Run `lake env lean KTLean/AxiomAudit.lean` to reproduce the output.
Logical dependency output does not establish a physical interpretation or
a derivation of a definition. The full library is built by Lake globs.
-/

/-! ## OctonionUnits -/

#print axioms OctonionUnits.cdMul_unit
#print axioms OctonionUnits.unit_zero_identity
#print axioms OctonionUnits.imaginary_unit_sq
#print axioms OctonionUnits.imaginary_units_anticommute
#print axioms OctonionUnits.imaginary_product_is_third

/-! ## OctonionUnitTriples -/

#print axioms OctonionUnitTriples.third_is_product_index
#print axioms OctonionUnitTriples.third_self
#print axioms OctonionUnitTriples.third_comm
#print axioms OctonionUnitTriples.third_left
#print axioms OctonionUnitTriples.tripleSystem_nondegenerate
#print axioms OctonionUnitTriples.card_imaginary_units

/-! ## OctonionFanoBridge -/

#print axioms OctonionFanoBridge.toFano_injective
#print axioms OctonionFanoBridge.toFano_surjective
#print axioms OctonionFanoBridge.toFano_third
#print axioms OctonionFanoBridge.imaginary_units_are_fano

/-! ## OctonionOrientation -/

#print axioms OctonionOrientation.reversal_flips_sign
#print axioms OctonionOrientation.sign_is_cyclic_on_lines

/-! ## OctonionComplexPlanes -/

#print axioms OctonionComplexPlanes.plane_mul
#print axioms OctonionComplexPlanes.plane_one
#print axioms OctonionComplexPlanes.plane_unit
#print axioms OctonionComplexPlanes.plane_injective

/-! ## OctonionEuler -/

#print axioms OctonionEuler.turn_add
#print axioms OctonionEuler.turn_eq_carry_exp
#print axioms OctonionEuler.carry_mul
#print axioms OctonionEuler.euler_identity
#print axioms OctonionEuler.half_turn
#print axioms OctonionEuler.half_turns_coincide
#print axioms OctonionEuler.quarter_turn
#print axioms OctonionEuler.quarter_turns_close
#print axioms OctonionEuler.turn_zero
#print axioms OctonionEuler.full_turn

/-! ## SevenForcingCapstone -/

#print axioms SevenForcingCapstone.seven_is_least_nondegenerate_cardinality
#print axioms SevenForcingCapstone.cardinal_minimal_nondegenerate_card_eq_seven

/-! ## FanoAutomorphismCardinality -/

#print axioms FanoAutomorphismCardinality.card_automorphism

/-! ## HurwitzBoundary -/

#print axioms HurwitzBoundary.quaternion_finrank
#print axioms HurwitzBoundary.carrier_finrank

/-! ## GlyphSpectralFibonacci -/

#print axioms GlyphSpectralFibonacci.existsUnique_positiveStableRatio
#print axioms GlyphSpectralFibonacci.inversePhi_mul_phi

/-! ## GlyphSpectralExponentialLimit -/

#print axioms GlyphSpectralExponentialLimit.orbit_accumulated_tendsto_exp_one

/-! ## GlyphSpectralWallisLimit -/

#print axioms GlyphSpectralWallisLimit.tendsto_realWallisProduct_pi_div_two
#print axioms GlyphSpectralWallisLimit.inverse_pi_mul_pi

/-! ## GravityRegistrationCertificate -/

#print axioms GravityRegistrationCertificate.conjecturedPairCoupling_enclosure
#print axioms GravityRegistrationCertificate.conjecturedPairCoupling_enclosure_codata2022
#print axioms GravityRegistrationCertificate.conjecturedRegistration_enclosure_codata2022
#print axioms GravityRegistrationCertificate.conjecturedPairCoupling_enclosure_kosmoplex
