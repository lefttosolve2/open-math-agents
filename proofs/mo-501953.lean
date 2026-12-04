import OMAStatements.S_mo_501953

open OMA.S_mo_501953
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_501953.main := by
  intro C hC
  let A := Σ X Y : C, X ⟶ Y
  let s : Set (A × C) := {p | p.1.1 = p.2}
  let t : Set (A × C) := {p | p.1.2.1 = p.2}
  let i : Set (C × A) := {p | p.2 = ⟨p.1, p.1, 𝟙 p.1⟩}
  let m : Set (A × A × A) := {p |
    ∃ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z),
      p.1 = ⟨X, Y, f⟩ ∧ p.2.1 = ⟨Y, Z, g⟩ ∧ p.2.2 = ⟨X, Z, f ≫ g⟩}
  refine ⟨A, Equiv.refl A, s, t, i, m, ?_, ?_, ?_, ?_, ?_⟩
  · intros
    rfl
  · intros
    rfl
  · intros
    rfl
  · intros
    rfl
  · intro X Y Z f g h
    change (∃ (X' Y' Z' : C) (f' : X' ⟶ Y') (g' : Y' ⟶ Z'),
      (⟨X, Y, f⟩ : A) = ⟨X', Y', f'⟩ ∧
      (⟨Y, Z, g⟩ : A) = ⟨Y', Z', g'⟩ ∧
      (⟨X, Z, h⟩ : A) = ⟨X', Z', f' ≫ g'⟩) ↔ f ≫ g = h
    constructor
    · rintro ⟨X', Y', Z', f', g', hf, hg, hh⟩
      have hX : X = X' := congrArg (fun a : A => a.1) hf
      have hY : Y = Y' := congrArg (fun a : A => a.1) hg
      have hZ : Z = Z' := congrArg (fun a : A => a.2.1) hg
      subst X'
      subst Y'
      subst Z'
      have ef : f = f' := by simpa using hf
      have eg : g = g' := by simpa using hg
      have eh : h = f' ≫ g' := by simpa using hh
      rw [ef, eg, eh]
    · intro he
      exact ⟨X, Y, Z, f, g, rfl, rfl, by rw [he]⟩
