import Maxwell3

/-!
# Strict Kernel Axiom Audit (`CheckAxioms.lean`)

Verifies that EVERY master theorem in `Maxwell3` depends ONLY on the standard
Lean 4 foundational axioms (`propext`, `Classical.choice`, `Quot.sound` — or empty!),
with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO Mathlib.
-/

#print axioms Maxwell3.ring_eq_of_norm
#print axioms Maxwell3.coplanarity_elim_w2
#print axioms Maxwell3.coplanarity_theorem
#print axioms Maxwell3.barycentric_proportionality
#print axioms Maxwell3.circumcircle_identity
#print axioms Maxwell3.stewart_identity
#print axioms Maxwell3.barycentric_circumcircle_identity
#print axioms Maxwell3.vertex_exterior_sos_identity
#print axioms Maxwell3.mixed_sign_vertex_exterior_negative
#print axioms Maxwell3.f1e_s_cancellation
#print axioms Maxwell3.blowup_factorization
#print axioms Maxwell3.patch2_dyadic_cover
#print axioms Maxwell3.dyadic_box_encloses_analytic_box
#print axioms Maxwell3.universal_compact_enclosure_margins
#print axioms Maxwell3.basepoint_mu0_identities
#print axioms Maxwell3.deltoid_arc_angles_lt_pi
#print axioms Maxwell3.deltoid_total_tangent_turning
#print axioms Maxwell3.maxwell3_equilibrium_count_le_4
