import OMAStatements.S_mse_571973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_571973.main := by
  have hpos : ∀ x : ℝ, 0 < x ^ 2 - x + 1 := fun x => by nlinarith [sq_nonneg (x - 1 / 2)]
  have hterm : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) ^ 4 + (n : ℝ) ^ 2 + 1) = (1 / 2) * (1 / ((n : ℝ) ^ 2 - n + 1) - 1 / (((n : ℝ) + 1) ^ 2 - ((n : ℝ) + 1) + 1)) := by
    intro n
    have a := hpos (n : ℝ)
    have b := hpos ((n : ℝ) + 1)
    have c : (0 : ℝ) < (n : ℝ) ^ 4 + (n : ℝ) ^ 2 + 1 := by positivity
    have a' := a.ne'
    have b' := b.ne'
    have hAB : ((n : ℝ) ^ 2 - n + 1) * (((n : ℝ) + 1) ^ 2 - ((n : ℝ) + 1) + 1) = (n : ℝ) ^ 4 + (n : ℝ) ^ 2 + 1 := by ring
    rw [div_sub_div _ _ a' b', hAB, ← mul_div_assoc]
    congr 1
    ring
  have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, (i : ℝ) / ((i : ℝ) ^ 4 + (i : ℝ) ^ 2 + 1) = (1 / 2) * (1 - 1 / ((N : ℝ) ^ 2 - N + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hterm m]
      push_cast
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) (1 / 2)]
  have hq : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ 2 - N + 1) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun N => ?_) tendsto_natCast_atTop_atTop
    nlinarith [sq_nonneg ((N : ℝ) - 1)]
  have ht : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) * (1 - 1 / ((N : ℝ) ^ 2 - N + 1))) Filter.atTop (nhds ((1 / 2) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hq))
  have e : (1 / 2 : ℝ) * (1 - 0) = 1 / 2 := by norm_num
  rw [e] at ht
  exact ht.congr (fun N => (hsum N).symm)
