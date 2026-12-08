import OMAStatements.S_mo_247808

open CategoryTheory

lemma conj_aux1 {X Y : Type*} [Category X] [Category Y] {Fa Fx : X} (R : X ⥤ Y) {B : Y}
    (ia : R.obj Fa ≅ B) (ix : R.obj Fx ≅ B) (a : Fa ≅ Fa) (g : B ≅ B) (γ : Fa ≅ Fx)
    (hs : ia.symm ≪≫ R.mapIso a ≪≫ ia = g) (hγ : R.mapIso γ = ia ≪≫ ix.symm) :
    ix.symm ≪≫ R.mapIso (γ.symm ≪≫ a ≪≫ γ) ≪≫ ix = g := by
  rw [← hs]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, hγ]
  ext; simp

lemma conj_aux2 {X : Type*} [Category X] {Fa Fx : X} (a : Fa ≅ Fa) (γ δ : Fa ≅ Fx) :
    δ.symm ≪≫ a ≪≫ δ =
      (γ.symm ≪≫ δ).symm ≪≫ (γ.symm ≪≫ a ≪≫ γ) ≪≫ (γ.symm ≪≫ δ) := by
  ext; simp

lemma conj_aux3 {X : Type*} [Category X] {Fa Fx : X} (a : Fa ≅ Fa) (γ : Fa ≅ Fx) (k : Fx ≅ Fx) :
    k.symm ≪≫ (γ.symm ≪≫ a ≪≫ γ) ≪≫ k = (γ ≪≫ k).symm ≪≫ a ≪≫ (γ ≪≫ k) := by
  ext; simp

lemma conj_aux4 {X Y : Type*} [Category X] [Category Y] {Fa Fx : X} (R : X ⥤ Y) {B : Y}
    (ia : R.obj Fa ≅ B) (ix : R.obj Fx ≅ B) (γ : Fa ≅ Fx) (k : Fx ≅ Fx)
    (hγ : R.mapIso γ = ia ≪≫ ix.symm) (hk : R.mapIso k = Iso.refl (R.obj Fx)) :
    R.mapIso (γ ≪≫ k) = ia ≪≫ ix.symm := by
  rw [Functor.mapIso_trans, hγ, hk]; ext; simp

theorem OMA.solution : type_of% @OMA.S_mo_247808.main := by
  intro C D _ _ Fₐ Fₓ R B iₐ iₓ s hs γ hγ
  refine ⟨fun g => conj_aux1 R iₐ iₓ (s g) g γ (hs g) hγ, fun t => ?_⟩
  constructor
  · rintro ⟨δ, hδ, ht⟩
    refine ⟨γ.symm ≪≫ δ, ?_, fun g => ?_⟩
    · rw [Functor.mapIso_trans, Functor.mapIso_symm, hγ, hδ]; ext; simp
    · rw [ht g]; exact conj_aux2 (s g) γ δ
  · rintro ⟨k, hk, ht⟩
    refine ⟨γ ≪≫ k, ?_, fun g => ?_⟩
    · exact conj_aux4 R iₐ iₓ γ k hγ hk
    · rw [ht g]; exact conj_aux3 (s g) γ k
