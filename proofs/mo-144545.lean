import OMAStatements.S_mo_144545
import Mathlib

-- Problem mo-144545: not every Artinian local ring is a quotient of a truncated polynomial ring
-- over a field.
-- Counterexample (from a comment on the question): R = Z/4. It is finite, hence Artinian, and local
-- (its non-units 0 and 2 form an ideal). There is no ring homomorphism from a field k to Z/4: if
-- 2 = 0 in k then 2 = 0 in Z/4, and otherwise 2 is a unit of k, so its image 2 would be a unit of
-- Z/4. Composing the hypothetical surjection with k → k[x] / (x_i ^ a_i) gives such a homomorphism.

namespace OMA.P_mo_144545

theorem units_or : ∀ a : ZMod 4, (∃ b, a * b = 1) ∨ ∃ b, (1 - a) * b = 1 := by decide

theorem two_not_unit : ¬ IsUnit (2 : ZMod 4) := by
  intro h
  obtain ⟨b, hb⟩ := h.exists_right_inv
  revert b
  decide

instance : Fact (1 < 4) := ⟨by norm_num⟩

instance : IsLocalRing (ZMod 4) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a =>
    (units_or a).imp (fun ⟨b, hb⟩ => isUnit_iff_exists_inv.mpr ⟨b, hb⟩)
      (fun ⟨b, hb⟩ => isUnit_iff_exists_inv.mpr ⟨b, hb⟩)

theorem no_hom (k : Type) [Field k] (ψ : k →+* ZMod 4) : False := by
  by_cases h2 : (2 : k) = 0
  · have := congrArg ψ h2
    rw [map_ofNat, map_zero] at this
    exact absurd this (by decide)
  · have := (IsUnit.mk0 _ h2).map ψ
    rw [map_ofNat] at this
    exact two_not_unit this

end OMA.P_mo_144545

theorem OMA.solution : type_of% @OMA.S_mo_144545.main := by
  intro h
  obtain ⟨k, _, n, a, φ, -⟩ := h (ZMod 4)
  exact OMA.P_mo_144545.no_hom k (φ.comp ((Ideal.Quotient.mk _).comp MvPolynomial.C))
