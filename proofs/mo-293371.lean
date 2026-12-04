import OMAStatements.S_mo_293371
import Mathlib

theorem OMA.aux_inv (y : ℝ) (hy : Real.sqrt 2 ≤ y) :
    Real.sqrt 2 ≤ OMA.S_mo_293371.f y := by
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold OMA.S_mo_293371.f
  split_ifs with h
  · exact Real.sqrt_le_sqrt h
  · have h' : y < 2 := lt_of_not_ge h
    have hpos : 0 < 2 - y := by linarith
    rw [le_div_iff₀ hpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) hs0]

theorem OMA.aux_start : Real.sqrt 2 ≤ (1 + Real.sqrt 5) / 2 := by
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have ht0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have ht2 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h1 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  have h2 : 2 ≤ Real.sqrt 5 := by nlinarith
  linarith

theorem OMA.aux_all (n : ℕ) : Real.sqrt 2 ≤ OMA.S_mo_293371.x n := by
  induction n with
  | zero =>
    unfold OMA.S_mo_293371.x
    simpa using OMA.aux_start
  | succ k ih =>
    have hstep : OMA.S_mo_293371.x (k + 1) = OMA.S_mo_293371.f (OMA.S_mo_293371.x k) := by
      unfold OMA.S_mo_293371.x
      exact Function.iterate_succ_apply' _ _ _
    rw [hstep]
    exact OMA.aux_inv _ ih

theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  refine ⟨fun n _ => OMA.aux_all n, ?_, ?_⟩
  · exact not_lt.mpr (le_trans (Real.sqrt_nonneg 2) (OMA.aux_all 11))
  · intro h
    have h1 : Real.sqrt 2 ≤ 0 := ge_of_tendsto' h (fun n => OMA.aux_all n)
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
