import OMAStatements.S_mo_354779
import Mathlib

open OMA.S_mo_354779

theorem OMA.solution : type_of% @OMA.S_mo_354779.main := by
  intro n a b c hab
  constructor
  · intro h u v hu hv
    have h' := h (u-v)
    refine le_trans h' (add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _)
    change (if 0 ≤ u i - v i then a i else b i) * (u i - v i) ^ 2 ≤ _
    split_ifs with hi
    · have hsq := mul_self_le_mul_self hi (show u i - v i ≤ u i by linarith [hv i])
      have hnon := mul_nonneg (le_of_lt (hab i).2) (sq_nonneg (v i))
      have hp := mul_le_mul_of_nonneg_left hsq (le_of_lt (hab i).1)
      simp only [← pow_two] at hp
      linarith
    · have hh : 0 ≤ v i - u i := by linarith [lt_of_not_ge hi]
      have hsq := mul_self_le_mul_self hh (show v i - u i ≤ v i by linarith [hu i])
      have hnon := mul_nonneg (le_of_lt (hab i).1) (sq_nonneg (u i))
      have hp := mul_le_mul_of_nonneg_left hsq (le_of_lt (hab i).2)
      have eq : (v i - u i) * (v i - u i) = (u i - v i)^2 := by ring
      rw [eq, ← pow_two] at hp
      linarith
  · intro h x
    let u : Fin n → ℝ := fun i => max (x i) 0
    let v : Fin n → ℝ := fun i => max (-x i) 0
    have huv : u-v = x := by
      funext i
      change max (x i) 0 - max (-x i) 0 = x i
      by_cases hi : 0 ≤ x i
      · rw [max_eq_left hi, max_eq_right (by linarith)]
        ring
      · rw [max_eq_right (by linarith [lt_of_not_ge hi]), max_eq_left (by linarith [lt_of_not_ge hi])]
        ring
    have h' := h u v (fun i => le_max_right _ _) (fun i => le_max_right _ _)
    rw [huv] at h'
    convert h' using 2
    apply Finset.sum_congr rfl
    intro i _
    change (if 0 ≤ x i then a i else b i) * (x i)^2 =
      a i * max (x i) 0 ^ 2 + b i * max (-x i) 0 ^ 2
    by_cases hi : 0 ≤ x i
    · rw [if_pos hi, max_eq_left hi, max_eq_right (by linarith)]
      ring
    · rw [if_neg hi, max_eq_right (by linarith [lt_of_not_ge hi]), max_eq_left (by linarith [lt_of_not_ge hi])]
      ring
