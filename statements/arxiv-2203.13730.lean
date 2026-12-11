import Mathlib

/-!
# Orthonormal orbit bases of the regular representation

Arnav Tripathy and Max Zimet, *Orbifold resolution via hyperkahler quotients:
the D₂ ALF manifold*, Lemma 2.51.
https://arxiv.org/abs/2203.13730

A finite-group unitary representation has an orthonormal basis given by the
group-indexed translates of a single vector exactly when it is unitarily
equivalent to the regular representation. The regular representation is
realized on Euclidean coordinate space with its standard Hermitian metric.
-/

namespace OMA.S_arxiv_2203_13730

noncomputable def regularAction {G : Type*} [Group G] [Fintype G] (g : G) :
    EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G :=
  (EuclideanSpace.basisFun G ℂ).equiv (EuclideanSpace.basisFun G ℂ) (Equiv.mulLeft g)

theorem main : ∀ {G V : Type*} [Group G] [Fintype G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : Representation ℂ G V),
    (∀ g v, ‖ρ g v‖ = ‖v‖) →
    ((∃ v : V, ∃ b : OrthonormalBasis G ℂ V, ∀ g, b g = ρ g v) ↔
      ∃ U : EuclideanSpace ℂ G ≃ₗᵢ[ℂ] V, ∀ g x, U (regularAction g x) = ρ g (U x)) := by
  sorry

end OMA.S_arxiv_2203_13730
