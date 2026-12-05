import OMAStatements.S_mo_39939
open OMA.S_mo_39939
open AlgebraicGeometry CategoryTheory Opposite
namespace OMAAux_S_mo_39939
open AlgebraicGeometry CategoryTheory Opposite
theorem main_aux : ∀ (X : Scheme) [IsAffine X] (I : Ideal Γ(X, ⊤)),
    let U : X.Opens := ⨆ f : I, X.basicOpen (f : Γ(X, ⊤))
    let res := X.presheaf.map ((homOfLE (show U ≤ ⊤ from le_top)).op)
    IsAffineOpen U ↔ Ideal.map res.hom I = ⊤  := by
  intro X _ I U res
  have hb : ∀ f ∈ I, X.basicOpen (res.hom f) = X.basicOpen f := by
    intro f hf
    have : X.basicOpen (res.hom f) = U ⊓ X.basicOpen f := X.basicOpen_res f _
    rw [this]
    exact inf_eq_right.mpr (le_iSup (fun g : I => X.basicOpen (g : Γ(X, ⊤))) ⟨f, hf⟩)
  have hmap : Ideal.map res.hom I = Ideal.span (res.hom '' (I : Set Γ(X, ⊤))) := rfl
  constructor
  · intro hU
    rw [hmap, ← hU.iSup_basicOpen_eq_self_iff]
    apply le_antisymm
    · exact iSup_le (fun f => X.basicOpen_le _)
    · refine iSup_le (fun g => ?_)
      have hm : res.hom (g : Γ(X, ⊤)) ∈ res.hom '' (I : Set Γ(X, ⊤)) := ⟨g, g.2, rfl⟩
      refine le_trans (le_of_eq (hb g g.2).symm) ?_
      exact le_iSup (fun f : (res.hom '' (I : Set Γ(X, ⊤))) => X.basicOpen (f : Γ(X, U))) ⟨_, hm⟩
  · intro h
    let e := U.topIso.inv.hom
    change IsAffine U.toScheme
    refine isAffine_of_isAffineOpen_basicOpen (e '' (res.hom '' (I : Set Γ(X, ⊤)))) ?_ ?_
    · rw [← Ideal.map_span, ← hmap, h, Ideal.map_top]
    · rintro i ⟨r, ⟨f, hf, rfl⟩, rfl⟩
      apply U.ι.isAffineOpen_iff_of_isOpenImmersion.mp
      have := U.ι_image_basicOpen_topIso_inv (res.hom f)
      rw [show e (res.hom f) = U.topIso.inv (res.hom f) from rfl, this, hb f hf]
      exact (isAffineOpen_top X).basicOpen f
end OMAAux_S_mo_39939

theorem OMA.solution : type_of% @OMA.S_mo_39939.main := by exact @OMAAux_S_mo_39939.main_aux
