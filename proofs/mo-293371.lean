import OMAStatements.S_mo_293371
import Mathlib

open OMA.S_mo_293371 Filter Topology

private lemma orbit_bound (n : ℕ) : Real.sqrt 2 ≤ x n := by
  have h₂ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hs : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  induction n with
  | zero =>
    change Real.sqrt 2 ≤ (1 + Real.sqrt 5) / 2
    have h₅ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    have a : Real.sqrt 2 ≤ 3/2 := by nlinarith
    have b : 2 ≤ Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg (5:ℝ)]
    linarith
  | succ n ih =>
    change _ ≤ f^[n+1] _
    rw [Function.iterate_succ_apply']
    change _ ≤ f (x n)
    unfold f
    split_ifs with h
    · exact Real.sqrt_le_sqrt h
    · apply (le_div_iff₀ (by linarith : 0 < 2 - x n)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr ih) (Real.sqrt_nonneg 2)]

theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  refine ⟨fun n _ => orbit_bound n, ?_, ?_⟩
  · linarith [orbit_bound 11, Real.sqrt_nonneg (2:ℝ)]
  · intro h
    have hz : Real.sqrt 2 ≤ (0:ℝ) := le_of_tendsto_of_tendsto' tendsto_const_nhds h orbit_bound
    linarith [Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)]
