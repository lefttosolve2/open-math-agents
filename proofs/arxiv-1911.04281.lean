import OMAStatements.S_arxiv_1911_04281

/-!
Full splitting criterion in a locally finite complex-linear abelian category.
Source: Erez Lapid and Alberto Minguez, Conjectures and results about parabolic induction of representations of GL_n(F), Section5.7, splitting criterion for sequence5.4, Inventiones Mathematicae222(2020)695-747, https://arxiv.org/abs/1911.04281, https://doi.org/10.1007/s00222-020-00982-7. Refereed journal article.
The source criterion is credited. The Hom-space rank-nullity argument and all Lean
are authored here; no external target proof code or merged proof is reused.
This is the categorical splitting lemma, not the parabolic-induction conjectures.
-/

open CategoryTheory CategoryTheory.Limits
namespace OwnSplitMiddle

noncomputable def biprodHom {k : Type*} [Field k] {C : Type*} [Category C]
    [Abelian C] [Linear k C] (A X Z : C) :
    (A ⟶ X ⊞ Z) ≃ₗ[k] ((A ⟶ X) × (A ⟶ Z)) where
  toFun f := (f ≫ biprod.fst,f ≫ biprod.snd)
  invFun p := biprod.lift p.1 p.2
  left_inv f := by apply biprod.hom_ext <;> simp
  right_inv p := by ext <;> simp
  map_add' f g := by ext <;> simp
  map_smul' c f := by ext <;> simp

lemma own_root : type_of% @OMA.S_arxiv_1911_04281.main := by
  intro C _ _ _ hfd S hS ⟨e⟩
  letI (X Y : C) : FiniteDimensional ℂ (X ⟶ Y) := hfd X Y
  haveI : Mono S.f := hS.mono_f
  let T := Linear.rightComp ℂ S.X₃ S.f
  let U := Linear.rightComp ℂ S.X₃ S.g
  have hT : Function.Injective T := by
    intro a b h
    exact (cancel_mono S.f).mp h
  have hker : LinearMap.ker U=LinearMap.range T := by
    ext a
    constructor
    · intro ha
      change a ≫ S.g=0 at ha
      obtain ⟨b,hb⟩ := hS.exact.lift' a ha
      exact ⟨b,hb⟩
    · rintro ⟨b,rfl⟩
      change (b ≫ S.f) ≫ S.g=0
      simp [Category.assoc,S.zero]
  let E := (Linear.homCongr ℂ (Iso.refl S.X₃) e).trans
    (biprodHom S.X₃ S.X₁ S.X₃)
  have hdim := E.finrank_eq
  rw [Module.finrank_prod] at hdim
  have hTdim := LinearMap.finrank_range_of_inj hT
  have hrank := U.finrank_range_add_finrank_ker
  rw [hker,hTdim] at hrank
  have hU : Function.Surjective U := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    omega
  obtain ⟨r,hr⟩ := hU (𝟙 S.X₃)
  exact ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact r hr hS.mono_f⟩

end OwnSplitMiddle

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_04281.main := OwnSplitMiddle.own_root
