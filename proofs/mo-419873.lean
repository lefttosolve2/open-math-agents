import OMAStatements.S_mo_419873
import Mathlib

-- Credit: @Oceanswave

/-!
For equivalent Galois categories `e : C ≌ D` with a natural isomorphism `η : e.functor ⋙ G ≅ F`
between fiber functors, precomposition by `e.functor` followed by conjugation by `η` defines a
group isomorphism `φ : Aut G ≃* Aut F`. Since the Krull topology on `Aut F` is induced by the
evaluation embedding into `∀ X, Aut (F.obj X)` with discrete factors, `φ` is continuous, and
compactness of `Aut G` together with Hausdorffness of `Aut F` makes `φ` a topological group
isomorphism. For the absolute Galois group of `ℚ`, `ProfiniteGrp.isIso_toLimit` gives that the
canonical map to the inverse limit of finite quotients is an isomorphism.
-/

open CategoryTheory CategoryTheory.PreGaloisCategory OMA.S_mo_419873
open scoped CategoryTheory.PreGaloisCategory

theorem OMA.solution : type_of% @OMA.S_mo_419873.main := by
  refine ⟨?_, ProfiniteGrp.isIso_toLimit (absoluteGroup ℚ)⟩
  intro C D _ _ _ _ F G _ _ e η
  let φ : Aut G ≃* Aut F :=
    (e.congrLeft.fullyFaithfulInverse.autMulEquivOfFullyFaithful G).trans
      (Aut.autMulEquivOfIso η)
  have hcont : Continuous φ := by
    rw [Topology.IsInducing.continuous_iff (autEmbedding_isClosedEmbedding F).isInducing,
      continuous_pi_iff]
    intro X
    change Continuous (fun σ : Aut G => autEmbedding F (φ σ) X)
    have heq : (fun σ : Aut G => autEmbedding F (φ σ) X) =
        (fun τ : Aut (G.obj (e.functor.obj X)) => Aut.autMulEquivOfIso (η.app X) τ) ∘
        (fun p : ∀ Y : D, Aut (G.obj Y) => p (e.functor.obj X)) ∘
        autEmbedding G := by
      funext _
      exact Iso.ext rfl
    rw [heq]
    exact continuous_of_discreteTopology.comp
      ((continuous_apply (e.functor.obj X)).comp continuous_induced_dom)
  exact ⟨{
    __ := φ
    continuous_toFun := hcont
    continuous_invFun :=
      Continuous.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv) hcont }⟩
