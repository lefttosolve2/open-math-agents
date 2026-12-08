import OMAStatements.S_mse_3090048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3090048.main := by
  have hP : ∀ m : ℕ, 0 < ∏ k ∈ Finset.range m, (2 * (k : ℝ) + 1) :=
    fun m => Finset.prod_pos (fun k _ => by positivity)
  have hstep : ∀ m : ℕ, ∏ k ∈ Finset.range (m + 2), (2 * (k : ℝ) + 1) = (∏ k ∈ Finset.range (m + 1), (2 * (k : ℝ) + 1)) * (2 * (m : ℝ) + 3) := by
    intro m
    show ∏ k ∈ Finset.range (m + 1 + 1), (2 * (k : ℝ) + 1) = _
    rw [Finset.prod_range_succ]
    push_cast
    ring
  have hstep' : ∀ m : ℕ, ∏ k ∈ Finset.range (m + 1 + 1), (2 * (k : ℝ) + 1) = (∏ k ∈ Finset.range (m + 1), (2 * (k : ℝ) + 1)) * (2 * (m : ℝ) + 3) :=
    fun m => hstep m
  have key : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n : ℝ) + 1) / ∏ k ∈ Finset.range (n + 2), (2 * (k : ℝ) + 1) = 1 / 2 - 1 / (2 * ∏ k ∈ Finset.range (N + 1), (2 * (k : ℝ) + 1)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [hstep m, hstep' m]
      have hp := hP (m + 1)
      generalize ∏ k ∈ Finset.range (m + 1), (2 * (k : ℝ) + 1) = p at hp ⊢
      have h1 : p ≠ 0 := hp.ne'
      have h2 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
      field_simp
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => div_nonneg (by positivity) (hP _).le)]
  have hlow : ∀ N : ℕ, (N : ℝ) + 1 ≤ ∏ k ∈ Finset.range (N + 1), (2 * (k : ℝ) + 1) := by
    intro N
    induction N with
    | zero => norm_num
    | succ m ih =>
      rw [hstep' m]
      have := hP (m + 1)
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast
      nlinarith
  have hz : Filter.Tendsto (fun N : ℕ => 1 / (2 * ∏ k ∈ Finset.range (N + 1), (2 * (k : ℝ) + 1))) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun N => ?_) (fun N => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    · exact (div_pos one_pos (mul_pos two_pos (hP _))).le
    · have h1 := hlow N
      have h2 := hP (N + 1)
      rw [div_le_div_iff₀ (mul_pos two_pos (hP _)) (by positivity)]
      linarith
  have hT : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) - 1 / (2 * ∏ k ∈ Finset.range (N + 1), (2 * (k : ℝ) + 1))) Filter.atTop (nhds (1 / 2 - 0)) :=
    tendsto_const_nhds.sub hz
  rw [sub_zero] at hT
  exact hT.congr (fun N => (key N).symm)
