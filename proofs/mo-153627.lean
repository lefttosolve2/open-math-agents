import OMAStatements.S_mo_153627
import Mathlib

private lemma liftP {α : Type} (p : Poly α) : IsPoly (fun v : Option α → ℕ => p (v ∘ some)) := by
  obtain ⟨f,h⟩ := p
  induction h <;> constructor <;> assumption

theorem OMA.solution : type_of% @OMA.S_mo_153627.main := by
  intro α p
  let r : Poly (Option α) := ⟨_, liftP p⟩
  let x : Poly (Option α) := ⟨fun v => (v none : ℤ), by constructor⟩
  let q := r - x
  have h : ∀ v : Option α → ℕ, p (v ∘ some) = (v none : ℤ) ↔ q v = 0 := fun v => sub_eq_zero.symm
  exact ⟨q, h, Dioph.of_no_dummies _ q h⟩
