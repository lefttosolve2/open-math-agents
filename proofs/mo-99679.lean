import OMAStatements.S_mo_99679
namespace FiniteDescent
open TensorProduct
variable (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]

lemma finite_support (x : S ⊗[R] M) :
    ∃ N : Submodule R M, N.FG ∧ x ∈ N.baseChange S := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⊥,Submodule.fg_bot,Submodule.zero_mem _⟩
  | tmul s m =>
    exact ⟨R ∙ m,Submodule.fg_span_singleton m,
      Submodule.tmul_mem_baseChange_of_mem s (Submodule.mem_span_singleton_self m)⟩
  | add x y hx hy =>
    obtain ⟨P,hP,hx⟩ := hx
    obtain ⟨Q,hQ,hy⟩ := hy
    refine ⟨P ⊔ Q,hP.sup hQ,?_⟩
    exact Submodule.add_mem _
      (Submodule.baseChange_mono S le_sup_left hx)
      (Submodule.baseChange_mono S le_sup_right hy)

lemma descend [Module.FaithfullyFlat R S] [Module.Finite S (S ⊗[R] M)] :
    Module.Finite R M := by
  classical
  obtain ⟨t,ht⟩ := Module.Finite.fg_top (R := S) (M := S ⊗[R] M)
  choose N hfg hmem using fun x : t => finite_support R S M x.val
  let P : Submodule R M := ⨆ x : t, N x
  have hfgP : P.FG := Submodule.fg_iSup _ hfg
  have hext : P.baseChange S=⊤ := by
    apply top_unique
    rw [←ht]
    apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.baseChange_mono S (le_iSup N ⟨x,hx⟩) (hmem ⟨x,hx⟩)
  have hsurj : Function.Surjective (P.subtype.baseChange S) :=
    LinearMap.range_eq_top.mp hext
  have hsurj0 : Function.Surjective P.subtype :=
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective R S P.subtype).mp hsurj
  have hP : P=⊤ := by
    ext m
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨x,hx⟩ := hsurj0 m
      exact hx ▸ x.property
  exact ⟨hP ▸ hfgP⟩
end FiniteDescent

theorem OMA.solution : type_of% @OMA.S_mo_99679.main := by
  intro R S M _ _ _ _ _ _ hflat hfinite
  letI := hflat
  letI := hfinite
  exact FiniteDescent.descend R S M
