import Mathlib

open scoped PowerSeries

namespace OMA.S_mo_144130

/--
MathOverflow 144130 (integral stable conjugacy classes):

Let `k` be an algebraically closed field and `G = Spec A` a smooth affine algebraic group over `k`
(formalized via a commutative formally smooth Hopf algebra `A` over `k`, with `R`-points
`G(R) = WithConv (A →ₐ[k] R)` under the convolution product). Suppose `γ, γ' ∈ G(k⟦π⟧)` become
conjugate over `k⟦π^{1/n}⟧` for some `n ≥ 1` invertible in `k`, and assume the centralizer of `γ'`
in `G(k((π^{1/n})))` is commutative (which holds by Steinberg's theorem whenever `G` is simply
connected semisimple and `γ, γ'` are generically regular semisimple). Then `γ` and `γ'` are already
conjugate in `G(k⟦π⟧)`.
-/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k]
      (A : Type) [CommRing A] [HopfAlgebra k A] [Algebra.FormallySmooth k A]
      (n : ℕ) (hn : n ≠ 0), (n : k) ≠ 0 →
      ∀ (γ γ' : WithConv (A →ₐ[k] k⟦X⟧)),
        let ι : k⟦X⟧ →ₐ[k] k⟦X⟧ := PowerSeries.expand n hn
        let ιK : k⟦X⟧ →ₐ[k] FractionRing k⟦X⟧ :=
          IsScalarTower.toAlgHom k k⟦X⟧ (FractionRing k⟦X⟧)
        let γ_t : WithConv (A →ₐ[k] k⟦X⟧) := WithConv.toConv (ι.comp γ.ofConv)
        let γ'_t : WithConv (A →ₐ[k] k⟦X⟧) := WithConv.toConv (ι.comp γ'.ofConv)
        let γ'_K : WithConv (A →ₐ[k] FractionRing k⟦X⟧) :=
          WithConv.toConv (ιK.comp γ'_t.ofConv)
        (∀ x y : WithConv (A →ₐ[k] FractionRing k⟦X⟧),
          x * γ'_K = γ'_K * x → y * γ'_K = γ'_K * y → x * y = y * x) →
        (∃ g : WithConv (A →ₐ[k] k⟦X⟧), γ_t * g = g * γ'_t) →
        ∃ h : WithConv (A →ₐ[k] k⟦X⟧), γ * h = h * γ' := by
  sorry

end OMA.S_mo_144130
