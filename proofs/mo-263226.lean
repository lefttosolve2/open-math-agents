import OMAStatements.S_mo_263226
import Mathlib
open OMA.S_mo_263226
theorem OMA.solution : type_of% @OMA.S_mo_263226.main := by
  intro k hk
  have shift (a : ℕ) (b : Fin (k+1)) : row k (a+(k+2)) b = (-1 : ℝ)^(b.val+1) * row k a b := by
    unfold row
    push_cast
    have h : Real.pi * (↑a + (↑k + 2) + 1) * (↑b.val + 1) / (↑k + 2) = Real.pi * (↑a + 1) * (↑b.val + 1) / (↑k + 2) + (↑(b.val+1) : ℝ) * Real.pi := by
      push_cast
      field_simp
      <;> ring
    rw [h, Real.sin_add_nat_mul_pi]
  refine ⟨shift, ?_⟩
  rintro ⟨c, hc⟩
  have pos (b : Fin (k+1)) : 0 < row k 0 b := by
    unfold row
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · push_cast
      apply (div_lt_iff₀ (by positivity)).2
      have hb : (b.val : ℝ) < (k : ℝ) + 1 := by exact_mod_cast b.isLt
      nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr hb)]
  let i : Fin (k+1) := ⟨0, by omega⟩
  let j : Fin (k+1) := ⟨1, by omega⟩
  have hi := (shift 0 i).symm.trans (hc i)
  have hj := (shift 0 j).symm.trans (hc j)
  have ci := mul_right_cancel₀ (ne_of_gt (pos i)) hi
  have cj := mul_right_cancel₀ (ne_of_gt (pos j)) hj
  norm_num [i,j] at ci cj
  linarith
