import OMAReductions.R_mse_5038841_R1
import Mathlib.Tactic
-- Step mse-5038841.R1.H1: hypothesis H1 of reduction mse-5038841.R1
-- Credit: @ehsanmok
-- The plain Collatz moves (halve an even number, 3 m + 1 for an odd one) are allowed moves; every
-- n < 1000 reaches 1 within 200 Collatz steps, checked by decide +kernel.

namespace OMA.Amse5038841H1

open OMA.S_mse_5038841

def col (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

def reach : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k + 1, n => n == 1 || reach k (col n)

theorem move_col (n : ℕ) : Move n (col n) := by
  unfold Move col
  split_ifs with h
  · exact Or.inl ⟨Nat.even_iff.mpr h, rfl⟩
  · exact Or.inr (Or.inr ⟨Nat.odd_iff.mpr (by omega), rfl⟩)

theorem reach_sound (k n : ℕ) (h : reach k n = true) : Relation.ReflTransGen Move n 1 := by
  induction k generalizing n with
  | zero =>
    simp only [reach, beq_iff_eq] at h
    subst h; exact Relation.ReflTransGen.refl
  | succ k ih =>
    simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head (move_col n) (ih _ h)

theorem check : (List.range 999).all (fun i => reach 200 (i + 1)) = true := by decide +kernel

end OMA.Amse5038841H1

open OMA.Amse5038841H1

theorem OMA.solution : OMA.R_mse_5038841_R1.H1 := by
  intro n h0 h1000
  have h := List.all_eq_true.mp check (n - 1) (List.mem_range.mpr (by omega))
  rw [show n - 1 + 1 = n by omega] at h
  exact reach_sound _ _ h
