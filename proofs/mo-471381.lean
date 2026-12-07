import OMAStatements.S_mo_471381
import Mathlib

open CategoryTheory
open OMA.S_mo_471381

private def qCat : Fin 4 ⥤ Fin 3 where
  obj x := ⟨if x.1 = 0 then 0 else if x.1 ≤ 2 then 1 else 2, by split_ifs <;> omega⟩
  map {x y} f := homOfLE (by
    have h : x ≤ y := leOfHom f
    fin_cases x <;> fin_cases y <;> simp_all [Fin.le_def])

private lemma id_isCart {C : Type} [Category C] {X Y : C} (f : X ⟶ Y) :
    IsCartesian (𝟭 C) f := by
  intro Z g u h
  exact ⟨u, ⟨rfl, h⟩, fun h' ⟨hh', _⟩ => hh'⟩

private lemma id_isCocart {C : Type} [Category C] {X Y : C} (f : X ⟶ Y) :
    IsCocartesian (𝟭 C) f := by
  intro Z g u h
  exact ⟨u, ⟨rfl, h⟩, fun h' ⟨hh', _⟩ => hh'⟩

private lemma id_isBifib (C : Type) [Category C] : IsBifibration (𝟭 C) :=
  ⟨fun _ a u => ⟨a, rfl, u, id_isCart u, by simp⟩,
   fun _ b u => ⟨b, rfl, u, id_isCocart u, by simp⟩⟩

private lemma cart_id {E A : Type} [Category E] [Category A] (p : E ⥤ A) (X : E) :
    IsCartesian p (𝟙 X) := by
  intro Z g u hu
  refine ⟨g, ⟨?_, by simp⟩, fun h ⟨_, hh⟩ => by simpa using hh⟩
  simpa using hu.symm

private lemma cocart_id {E A : Type} [Category E] [Category A] (p : E ⥤ A) (X : E) :
    IsCocartesian p (𝟙 X) := by
  intro Z g u hu
  refine ⟨g, ⟨?_, by simp⟩, fun h ⟨_, hh⟩ => by simpa using hh⟩
  simpa using hu.symm

private lemma qCat_isBifib : IsBifibration qCat := by
  constructor
  · intro Y a u
    have hau : a ≤ qCat.obj Y := leOfHom u
    by_cases h_eq : a = qCat.obj Y
    · subst h_eq
      exact ⟨Y, rfl, 𝟙 Y, cart_id qCat Y, Subsingleton.elim _ _⟩
    · have hlt : a.1 < (qCat.obj Y).1 := lt_of_le_of_ne hau (fun h => h_eq (Fin.ext h))
      by_cases ha0 : a.1 = 0
      · have ha : a = 0 := Fin.ext ha0
        subst ha
        have hX : qCat.obj 0 = 0 := by rfl
        have h0Y : (0 : Fin 4) ≤ Y := Fin.zero_le Y
        refine ⟨0, hX, homOfLE h0Y, ?_, Subsingleton.elim _ _⟩
        intro Z g u' _
        have hZ0 : Z = 0 := by
          have hle : qCat.obj Z ≤ qCat.obj 0 := leOfHom u'
          dsimp [qCat] at hle
          fin_cases Z <;> simp at hle ⊢
        subst hZ0
        exact ⟨𝟙 0, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
          fun _ _ => Subsingleton.elim _ _⟩
      · have ha1 : a = 1 := by
          ext
          dsimp [qCat] at hlt
          omega
        subst ha1
        have hY3 : Y = 3 := by
          dsimp [qCat] at hlt
          fin_cases Y <;> simp at hlt ⊢
        subst hY3
        have hX : qCat.obj 2 = 1 := by rfl
        refine ⟨2, hX, homOfLE (by decide : (2 : Fin 4) ≤ 3), ?_, Subsingleton.elim _ _⟩
        intro Z g u' _
        have hZ2 : Z ≤ 2 := by
          have hle : qCat.obj Z ≤ qCat.obj 2 := leOfHom u'
          dsimp [qCat] at hle
          fin_cases Z <;> simp at hle ⊢ <;> decide
        exact ⟨homOfLE hZ2, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
          fun _ _ => Subsingleton.elim _ _⟩
  · intro X b u
    have hbu : qCat.obj X ≤ b := leOfHom u
    by_cases h_eq : b = qCat.obj X
    · subst h_eq
      exact ⟨X, rfl, 𝟙 X, cocart_id qCat X, Subsingleton.elim _ _⟩
    · have hlt : (qCat.obj X).1 < b.1 := lt_of_le_of_ne hbu (fun h => h_eq (Fin.ext h.symm))
      by_cases hb1 : b.1 = 1
      · have hb : b = 1 := Fin.ext hb1
        subst hb
        have hX0 : X = 0 := by
          dsimp [qCat] at hlt
          fin_cases X <;> simp at hlt ⊢
        subst hX0
        have hY : qCat.obj 1 = 1 := by rfl
        refine ⟨1, hY, homOfLE (by decide : (0 : Fin 4) ≤ 1), ?_, Subsingleton.elim _ _⟩
        intro Z g u' _
        have h1Z : (1 : Fin 4) ≤ Z := by
          have hle : qCat.obj 1 ≤ qCat.obj Z := leOfHom u'
          dsimp [qCat] at hle
          fin_cases Z <;> simp at hle ⊢ <;> decide
        exact ⟨homOfLE h1Z, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
          fun _ _ => Subsingleton.elim _ _⟩
      · have hb2 : b = 2 := by
          ext
          dsimp [qCat] at hlt
          omega
        subst hb2
        have hY : qCat.obj 3 = 2 := by rfl
        refine ⟨3, hY, homOfLE (Fin.le_last X), ?_, Subsingleton.elim _ _⟩
        intro Z g u' _
        have hZ3 : Z = 3 := by
          have hle : qCat.obj 3 ≤ qCat.obj Z := leOfHom u'
          dsimp [qCat] at hle
          fin_cases Z <;> simp at hle ⊢
        subst hZ3
        exact ⟨𝟙 3, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
          fun _ _ => Subsingleton.elim _ _⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471381.main) := by
  intro hmain
  have hcod : IsBifibration (codFunctor (𝟭 (Fin 3)) qCat) :=
    hmain (Fin 3) (Fin 3) (Fin 4) (Fin 3) (𝟭 (Fin 3)) qCat (id_isBifib (Fin 3)) qCat_isBifib
  let u₂ : Fin 3 ⥤ Fin 3 := (Functor.const (Fin 3)).obj 2
  let F₂ : Fin 3 ⥤ Fin 4 := (Functor.const (Fin 3)).obj 3
  let H₂ : BiFibHom (𝟭 (Fin 3)) qCat :=
    { u := u₂
      F := F₂
      comm := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
      presCart := fun _ _ _ _ => cart_id qCat 3
      presCocart := fun _ _ _ _ => cocart_id qCat 3 }
  let τ : (𝟭 (Fin 3)) ⟶ H₂.u :=
    { app := fun i => homOfLE (Fin.le_last i)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  rcases hcod.1 H₂ (𝟭 (Fin 3)) τ with ⟨H₁, hu₁, _, _, _⟩
  have hobj : ∀ i : Fin 3, qCat.obj (H₁.F.obj i) = i := fun i => by
    have h1 : qCat.obj (H₁.F.obj i) = H₁.u.obj i := Functor.congr_obj H₁.comm i
    have h2 : H₁.u.obj i = i := Functor.congr_obj hu₁ i
    exact h1.trans h2
  have h0 : H₁.F.obj 0 = 0 := by
    have hq0 := hobj 0
    generalize H₁.F.obj 0 = x at hq0
    dsimp [qCat] at hq0
    fin_cases x <;> simp at hq0 ⊢
  have h2 : H₁.F.obj 2 = 3 := by
    have hq2 := hobj 2
    generalize H₁.F.obj 2 = x at hq2
    dsimp [qCat] at hq2
    fin_cases x <;> simp at hq2 ⊢
  have hcocart : IsCocartesian qCat (H₁.F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))) :=
    H₁.presCocart _ (id_isCocart _)
  have h01 : H₁.F.obj 0 ≤ 1 := by
    rw [h0]
    decide
  have hq1 : qCat.obj (H₁.F.obj 1) ≤ qCat.obj 1 := by
    rw [hobj 1]
    rfl
  rcases (hcocart 1 (homOfLE h01) (homOfLE hq1) (Subsingleton.elim _ _)).exists with ⟨k₁, _, _⟩
  have h1_le : H₁.F.obj 1 ≤ 1 := leOfHom k₁
  have h1 : H₁.F.obj 1 = 1 := by
    have hq := hobj 1
    generalize H₁.F.obj 1 = x at hq h1_le
    dsimp [qCat] at hq
    fin_cases x <;> simp at hq h1_le ⊢
  have hcart : IsCartesian qCat (H₁.F.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) :=
    H₁.presCart _ (id_isCart _)
  have h23 : (2 : Fin 4) ≤ H₁.F.obj 2 := by
    rw [h2]
    decide
  have hq2 : qCat.obj 2 ≤ qCat.obj (H₁.F.obj 1) := by
    rw [h1]
    rfl
  rcases (hcart 2 (homOfLE h23) (homOfLE hq2) (Subsingleton.elim _ _)).exists with ⟨k₂, _, _⟩
  have h2_le_1 : (2 : Fin 4) ≤ H₁.F.obj 1 := leOfHom k₂
  rw [h1] at h2_le_1
  exact absurd h2_le_1 (by decide)
