import OMAStatements.S_mo_107992
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107992.main) := by
  intro h
  obtain ⟨B, hB⟩ := h 1 2 1 1 one_pos one_pos
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he
  have hen : ‖e‖ = 1 := by simp [he]
  have hee : inner ℝ e e = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hen]; norm_num
  set M : ℝ := |B| + 1 with hM
  have hMpos : 0 < M := by positivity
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![M • e, (-M) • e]
  have key := hB x x ((1/3 : ℝ) • e) ((-1/3 : ℝ) • e) 0 1 ?_ ?_ ?_ ?_
  · have : x 0 - x 1 = (2 * M) • e := by
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [← sub_smul]; ring_nf
    rw [this, norm_smul, hen, Real.norm_eq_abs, abs_of_pos (by positivity)] at key
    have := le_abs_self B
    linarith
  · rw [← sub_smul, norm_smul, hen]; norm_num
  · intro j; simp
  · intro j
    fin_cases j <;> simp [x, inner_smul_left, inner_smul_right, hee] <;> nlinarith
  · intro j
    fin_cases j <;> simp [x, inner_smul_left, inner_smul_right, hee] <;> nlinarith
