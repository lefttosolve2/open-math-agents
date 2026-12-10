import OMAStatements.S_mse_511378
import Mathlib

namespace P511378

theorem summ : Summable (fun n : ℕ => 1 / ((n:ℝ) + 1) ^ 3) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ) ^ 3) 1).2
    (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3))
  refine h.congr (fun n => ?_)
  push_cast
  ring

theorem partial_le : ∀ N : ℕ, 2 ≤ N →
    ∑ i ∈ Finset.range N, 1 / ((i:ℝ) + 1) ^ 3 ≤ (29:ℝ) / 24 - 1 / (2 * (N:ℝ) * ((N:ℝ) + 1)) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => norm_num [Finset.sum_range_succ]
  | succ N hN ih =>
    rw [Finset.sum_range_succ]
    have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
    have key : 1 / ((N:ℝ) + 1) ^ 3 ≤ 1 / (2 * (N:ℝ) * ((N:ℝ) + 1)) -
        1 / (2 * ((N:ℝ) + 1) * (((N:ℝ) + 1) + 1)) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((N:ℝ)), mul_pos (by linarith : (0:ℝ) < N) (by linarith : (0:ℝ) < N)]
    push_cast
    linarith

end P511378

open OMA.S_mse_511378 P511378 in
theorem OMA.solution : type_of% @OMA.S_mse_511378.main := by
  have hlow : (6:ℝ) / 5 < zetaThree := by
    have h := summ.sum_le_tsum (Finset.range 25) (fun i _ => by positivity)
    have hs : (6:ℝ) / 5 < ∑ i ∈ Finset.range 25, 1 / ((i:ℝ) + 1) ^ 3 := by
      norm_num [Finset.sum_range_succ]
    unfold zetaThree
    linarith
  have hup : zetaThree < (11:ℝ) / 9 := by
    have h : zetaThree ≤ 29 / 24 := by
      unfold zetaThree
      apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
      intro N
      rcases Nat.lt_or_ge N 2 with h | h
      · interval_cases N <;> norm_num [Finset.sum_range_succ]
      · have := partial_le N h
        have : (0:ℝ) ≤ 1 / (2 * (N:ℝ) * ((N:ℝ) + 1)) := by positivity
        linarith
    linarith
  refine ⟨hlow, hup, fun a b hb hb10 h => ?_⟩
  rw [h] at hlow hup
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  rw [lt_div_iff₀ hbr] at hlow
  rw [div_lt_iff₀ hbr] at hup
  have h1 : 6 * (b:ℤ) < 5 * a := by
    have : (6:ℝ) * ((b:ℤ):ℝ) < 5 * (a:ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h2 : 9 * a < 11 * (b:ℤ) := by
    have : (9:ℝ) * (a:ℝ) < 11 * ((b:ℤ):ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega
