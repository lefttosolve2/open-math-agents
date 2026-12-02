import OMAStatements.S_mo_371030
import Mathlib

open OMA.S_mo_371030

theorem OMA.solution : type_of% @OMA.S_mo_371030.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    show x + 1 ≠ 0
    simp
  · intro x y h
    have h' : x + 1 = y + 1 := h
    cases x with
    | top =>
      cases y with
      | top => rfl
      | coe m =>
        exfalso
        have h2 : ((m + 1 : ℕ) : ℕ∞) = ⊤ := by
          rw [top_add] at h'
          push_cast
          exact h'.symm
        exact ENat.coe_ne_top _ h2
    | coe n =>
      cases y with
      | top =>
        exfalso
        have h2 : ((n + 1 : ℕ) : ℕ∞) = ⊤ := by
          rw [top_add] at h'
          push_cast
          exact h'
        exact ENat.coe_ne_top _ h2
      | coe m =>
        have h2 : ((n + 1 : ℕ) : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) := by
          push_cast
          exact h'
        have h3 : n + 1 = m + 1 := by exact_mod_cast h2
        have h4 : n = m := by omega
        rw [h4]
  · intro x
    cases x with
    | top => exact Or.inr ⟨⊤, (top_add (a := (1 : ℕ∞))).symm⟩
    | coe n =>
      cases n with
      | zero => exact Or.inl rfl
      | succ k =>
        refine Or.inr ⟨(k : ℕ∞), ?_⟩
        show ((k + 1 : ℕ) : ℕ∞) = (k : ℕ∞) + 1
        push_cast
        rfl
  · intro x
    exact add_zero x
  · intro x y
    show x + (y + 1) = x + y + 1
    rw [add_assoc]
  · intro x
    exact mul_zero x
  · intro x y
    show x * (y + 1) = x * y + x
    rw [mul_add, mul_one]
  · intro a
    refine ⟨⊤, ?_⟩
    show (⊤ : ℕ∞) + 1 + a = ⊤
    rw [top_add, top_add]
