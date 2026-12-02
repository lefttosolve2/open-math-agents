import Mathlib
/-! # Equivariant integrability of flat connections
https://mathoverflow.net/questions/439671

Work in the ordinary (not equivariant) parallel frame supplied by the quoted
integrability theorem. A lifted action in that frame has fiber maps L g x.
Invariance says in particular that translates of constant parallel sections
are parallel, i.e. their ordinary derivative is zero.
-/
namespace OMA.S_mo_439671
abbrev X (d : ℕ) := EuclideanSpace ℝ (Fin d)
theorem main : ∀ (d : ℕ) (G V : Type*) [Group G] [Finite G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (R : G →* X d ≃ₗᵢ[ℝ] X d)
    (L : G → X d → V ≃L[ℝ] V),
    (∀ x ∈ Metric.ball (0 : X d) 1, L 1 x = 1) →
    (∀ g h x, x ∈ Metric.ball (0 : X d) 1 →
      L (g*h) x = L g (R h x) * L h x) →
    (∀ g v x, x ∈ Metric.ball (0 : X d) 1 →
      HasFDerivAt (fun y => L g ((R g).symm y) v) (0 : X d →L[ℝ] V) x) →
    ∃ ρ : G →* V ≃L[ℝ] V, ∀ g x, x ∈ Metric.ball (0 : X d) 1 → L g x = ρ g := by sorry
end OMA.S_mo_439671
