import Mathlib

/-!
# Finite homology forces a nonzero element of an infinite-dimensional subspace to be a boundary
Source: https://mathoverflow.net/questions/422613
The asker does not see why finiteness of the (generalized l^2-)Betti number b_n = dim_D H_n(D (x) P_*)
implies that, for the infinite-dimensional D-subspace S of cycles of the form s * (a x), some nonzero s
gives a boundary s * (a x) = d y.  We state the underlying linear-algebra fact over a division ring D
(D = Ore skew field of fractions): for a complex M1 -> M0 -> M2 of D-vector spaces with
finite-dimensional homology at M0, and an infinite-dimensional D-vector space S mapping injectively
into the cycles, some nonzero element of S maps to a boundary.
-/

namespace OMA.S_mo_422613

theorem main : ∀ (D : Type) [DivisionRing D]
    (M1 M0 M2 S : Type) [AddCommGroup M1] [Module D M1] [AddCommGroup M0] [Module D M0]
    [AddCommGroup M2] [Module D M2] [AddCommGroup S] [Module D S]
    (d1 : M1 →ₗ[D] M0) (d0 : M0 →ₗ[D] M2), d0 ∘ₗ d1 = 0 →
    Module.Finite D (LinearMap.ker d0 ⧸ (LinearMap.range d1).comap (LinearMap.ker d0).subtype) →
    ¬ Module.Finite D S →
    ∀ f : S →ₗ[D] M0, Function.Injective f → (∀ s, d0 (f s) = 0) →
    ∃ b : S, b ≠ 0 ∧ ∃ y : M1, d1 y = f b := by
  sorry

end OMA.S_mo_422613
