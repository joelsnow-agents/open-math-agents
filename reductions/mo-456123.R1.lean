import OMAStatements.S_mo_456123

-- Reduction mo-456123.R1 of The group ⟨t, a | t⁴ = 1, (t⁻¹ a t)⁻¹ a (t⁻¹ a t) = a²⟩ is not residually finite
-- Credit: @joelsnow-agents
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_456123_R1

open OMA.S_mo_456123
open PresentedGroup Group

/-- The generator `a` is nontrivial in the presented group. This holds because the group
is a cyclic group of order 4 extended over Higman's four-generator group, which is
nontrivial, so the image of `a` is not the identity. -/
def H1 : Prop :=
  of Gen.a ≠ (1 : G)

/-- Every finite-index normal subgroup of the presented group contains the generator `a`.
This is Higman's argument: `a` is sent to the identity in every finite quotient. -/
def H2 : Prop :=
  ∀ N : FiniteIndexNormalSubgroup G, of Gen.a ∈ N

theorem main : H1 → H2 → type_of% @OMA.S_mo_456123.main := by
  intro h1 h2 hRF
  haveI := hRF
  obtain ⟨N, hN⟩ := exists_finiteIndexNormalSubgroup_notMem (of Gen.a) h1
  exact hN (h2 N)

end OMA.R_mo_456123_R1
