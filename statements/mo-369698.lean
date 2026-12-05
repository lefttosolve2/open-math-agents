import Mathlib

/-!
# Realizing a Lie algebra quotient as the tangent space to an orbit vector

Source: https://mathoverflow.net/questions/369698

Given a Lie algebra `g` over a field `k` and a Lie subalgebra `h ≤ g`, there
exists a purely algebraic `g`-representation `V` and a vector `v : V` such that
`h = {x : g | ⁅x, v⁆ = 0}` and the orbit-tangent subspace `g • v ⊆ V` is
isomorphic to `g / h` via a `k`-linear equivalence compatible with the quotient
maps `x ↦ x + h` and `x ↦ ⁅x, v⁆`.
-/

namespace OMA.S_mo_369698

universe u v

/-- The linear action map `x ↦ ⁅x, v⁆` from a Lie algebra `g` into a `g`-module `V`. -/
def actionMap (k g : Type*) {V : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]
    [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]
    (v : V) : g →ₗ[k] V where
  toFun x := ⁅x, v⁆
  map_add' x y := add_lie x y v
  map_smul' c x := smul_lie c x v

theorem main :
    ∀ {k : Type u} {g : Type v} [Field k] [LieRing g] [LieAlgebra k g]
      (h : LieSubalgebra k g),
      ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module k V)
        (_ : LieRingModule g V) (_ : LieModule k g V) (v : V),
        (h : Set g) = {x : g | ⁅x, v⁆ = 0} ∧
        ∃ e : (g ⧸ h.toSubmodule) ≃ₗ[k] LinearMap.range (actionMap k g v),
          ∀ x : g, e (Submodule.Quotient.mk x) = ⟨⁅x, v⁆, LinearMap.mem_range_self _ x⟩ := by
  sorry

end OMA.S_mo_369698
