import OMAStatements.S_mo_331904

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_331904

universe u v w

namespace OMA.P_mo_331904

lemma isZero_of_hasCoproducts
    {C : Type v} [Category.{u} C] [Preadditive C]
    {D : Type w} [Category.{u} D] (F : C ⥤ D) [F.Faithful]
    {I : Type u} (r : I → D)
    (hr : ∀ X : C, ∃ i, Nonempty (r i ≅ F.obj X))
    [HasCoproducts.{u} C] (X : C) : IsZero X := by
  by_contra hX
  have hne : (𝟙 X : X ⟶ X) ≠ 0 := by
    intro h
    apply hX
    rw [IsZero.iff_id_eq_zero]
    exact h
  let T : Type u := Σ i : I, (r i ⟶ F.obj X)
  let Y : C := ∐ (fun _ : T => X)
  obtain ⟨i, ⟨e⟩⟩ := hr Y
  let φ : (T → Bool) → T := fun b =>
    ⟨i, e.hom ≫ F.map (Sigma.desc (fun t => if b t then 𝟙 X else 0))⟩
  have hφ : Function.Injective φ := by
    intro b₁ b₂ h
    have h2 : e.hom ≫ F.map (Sigma.desc (fun t => if b₁ t then 𝟙 X else 0)) =
        e.hom ≫ F.map (Sigma.desc (fun t => if b₂ t then 𝟙 X else 0)) :=
      eq_of_heq (Sigma.mk.inj h).2
    have h3 : F.map (Sigma.desc (fun t => if b₁ t then 𝟙 X else 0)) =
        F.map (Sigma.desc (fun t => if b₂ t then 𝟙 X else 0)) :=
      (cancel_epi e.hom).mp h2
    have h4 : Sigma.desc (fun t => if b₁ t then 𝟙 X else 0) =
        Sigma.desc (fun t => if b₂ t then 𝟙 X else 0) :=
      F.map_injective h3
    funext t
    have h5 : (if b₁ t then 𝟙 X else 0) = (if b₂ t then 𝟙 X else 0) := by
      have := congrArg (fun f => Sigma.ι (fun _ : T => X) t ≫ f) h4
      simpa using this
    cases hb1 : b₁ t <;> cases hb2 : b₂ t <;> simp_all
  classical
  let b : T → Bool := fun t =>
    if h : ∃ g : T → Bool, φ g = t then !(Classical.choose h t) else false
  have hex : ∃ g : T → Bool, φ g = φ b := ⟨b, rfl⟩
  have hchoose : Classical.choose hex = b := hφ (Classical.choose_spec hex)
  have hcontra : b (φ b) = !(b (φ b)) := by
    change (if h : ∃ g : T → Bool, φ g = φ b then !(Classical.choose h (φ b)) else false) = !(b (φ b))
    rw [dif_pos hex, hchoose]
  cases h : b (φ b) <;> simp [h] at hcontra

lemma hasCoproducts_of_all_isZero
    {C : Type v} [Category.{u} C] [Preadditive C]
    (hC : Nonempty C) (hZ : ∀ X : C, IsZero X) : HasCoproducts.{u} C := by
  obtain ⟨Z⟩ := hC
  intro J
  refine ⟨fun K => ?_⟩
  refine HasColimit.mk ⟨⟨Z, ⟨fun _ => 0, fun _ _ _ => (hZ _).eq_of_src _ _⟩⟩, ?_⟩
  exact
    { desc := fun _ => 0
      fac := fun _ _ => (hZ _).eq_of_src _ _
      uniq := fun _ _ _ => (hZ Z).eq_of_src _ _ }

lemma classification_of_family
    {C : Type v} [Category.{u} C] [Preadditive C]
    {D : Type w} [Category.{u} D] (F : C ⥤ D) [F.Faithful]
    {I : Type u} (r : I → D)
    (hr : ∀ X : C, ∃ i, Nonempty (r i ≅ F.obj X)) :
    Classification C := by
  refine ⟨⟨?_, fun ⟨hC, hZ⟩ => hasCoproducts_of_all_isZero hC hZ⟩, ?_⟩
  · intro h
    exact ⟨⟨colimit (Discrete.functor (PEmpty.elim : PEmpty.{u + 1} → C))⟩,
      fun X => isZero_of_hasCoproducts F r hr X⟩
  · intro h
    have hZ : ∀ X : C, IsZero X := fun X => isZero_of_hasCoproducts F r hr X
    refine ⟨?_, ?_⟩
    · intro X J A s _
      refine ⟨fun p q _ => ?_, fun y => ⟨0, (hZ X).eq_of_src _ _⟩⟩
      ext j
      exact (hZ X).eq_of_src _ _
    · intro G P _ hP
      ext X
      simp only [Set.mem_univ, iff_true]
      let s : Cofan (PEmpty.elim : PEmpty.{u + 1} → C) := Cofan.mk X (fun i => PEmpty.elim i)
      have hs : IsColimit s :=
        { desc := fun _ => 0
          fac := fun _ j => PEmpty.elim j.as
          uniq := fun _ _ _ => (hZ X).eq_of_src _ _ }
      exact hP PEmpty.{u + 1} PEmpty.elim s hs (fun i => PEmpty.elim i)

end OMA.P_mo_331904

theorem OMA.solution : type_of% @OMA.S_mo_331904.main := by
  intro C _ _ D _ F _
  refine ⟨fun I r hr => OMA.P_mo_331904.classification_of_family F r hr, ?_⟩
  intro R _ Q hQ
  let I := Σ n : ℕ, Submodule R (Fin n → R)
  let r : I → D := fun p => Q.obj (ModuleCat.of R ((Fin p.1 → R) ⧸ p.2))
  refine OMA.P_mo_331904.classification_of_family F r (fun X => ?_)
  obtain ⟨M, hfin, ⟨eM⟩⟩ := hQ X
  obtain ⟨n, S, ⟨e⟩⟩ := Module.Finite.exists_fin_quot_equiv R M
  exact ⟨⟨n, S⟩, ⟨Q.mapIso e.toModuleIso ≪≫ eM⟩⟩
