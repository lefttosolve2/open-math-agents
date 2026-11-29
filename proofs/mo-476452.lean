import OMAStatements.S_mo_476452
import Mathlib

open OMA.S_mo_476452

theorem OMA.solution : type_of% @OMA.S_mo_476452.main := by
  intro c hc
  have hclosed (n : ℕ) : seq c n = ((n:ℤ)+c)*(n.factorial:ℤ) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [seq]
    | one => simp [seq]; ring
    | more n h₀ h₁ =>
      rw [seq, h₀, h₁, Nat.factorial_succ (n+1), Nat.factorial_succ n]
      push_cast
      ring
  have hratio (k : ℕ) : ratio c k = formula c k := by
    rw [ratio, formula, hclosed, hclosed, Nat.factorial_succ]
    push_cast
    have hk : (k.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hc' : (0:ℚ) < c := by exact_mod_cast (show 0 < c by omega)
    have hd : (k:ℚ)+c ≠ 0 := by positivity
    field_simp
    <;> ring
  exact ⟨hclosed, fun n u => hratio (n+u), fun n => hratio (2*n)⟩
