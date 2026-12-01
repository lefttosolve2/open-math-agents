import OMAStatements.S_mo_159834
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_159834.main := by
  intro H
  have key := H (fun n x => max 0 (min 1 (((n : ℝ) + 1) * x + 1))) ?c ?b ?p ?bot ?top
  · obtain ⟨h1, -⟩ := key 0
    have h2 := h1 (fun n => -(1 / ((n : ℝ) + 1))) ?_
    · have h0 : ∀ n : ℕ, max (0 : ℝ) (min 1 (((n : ℝ) + 1) * (-(1 / ((n : ℝ) + 1))) + 1)) = 0 := by
        intro n
        have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
        have h3 : ((n : ℝ) + 1) * (-(1 / ((n : ℝ) + 1))) + 1 = 0 := by
          field_simp
          ring
        rw [h3]
        simp
      simp only [h0] at h2
      rw [Filter.liminf_const] at h2
      have hI : OMA.S_mo_159834.I 0 = 1 := by simp [OMA.S_mo_159834.I]
      rw [hI, EReal.coe_le_coe_iff] at h2
      linarith
    · have h4 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      simpa using h4
  case c =>
    intro n
    fun_prop
  case b =>
    intro n x
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  case p =>
    intro x
    unfold OMA.S_mo_159834.I
    split_ifs with hx
    · apply tendsto_const_nhds.congr'
      filter_upwards with n
      have h5 : (1 : ℝ) ≤ ((n : ℝ) + 1) * x + 1 := by
        have : (0 : ℝ) ≤ ((n : ℝ) + 1) * x := by positivity
        linarith
      rw [min_eq_left h5]
      simp
    · rw [not_le] at hx
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (-x))
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hx' : 0 < -x := by linarith
      have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h6 : 1 < (n : ℝ) * (-x) := by
        rw [div_lt_iff₀ hx'] at hN
        nlinarith
      have h7 : ((n : ℝ) + 1) * x + 1 ≤ 0 := by nlinarith
      have h8 : min 1 (((n : ℝ) + 1) * x + 1) ≤ 0 := le_trans (min_le_right _ _) h7
      exact (max_eq_left h8).symm
  case bot =>
    intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_le_atBot (-(1 / ((n : ℝ) + 1)))] with x hx
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h7 : ((n : ℝ) + 1) * x + 1 ≤ 0 := by
      have : ((n : ℝ) + 1) * x ≤ ((n : ℝ) + 1) * (-(1 / ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hx hn.le
      have h9 : ((n : ℝ) + 1) * (-(1 / ((n : ℝ) + 1))) = -1 := by
        field_simp
      linarith
    have h8 : min 1 (((n : ℝ) + 1) * x + 1) ≤ 0 := le_trans (min_le_right _ _) h7
    exact (max_eq_left h8).symm
  case top =>
    intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop 0] with x hx
    have h5 : (1 : ℝ) ≤ ((n : ℝ) + 1) * x + 1 := by
      have : (0 : ℝ) ≤ ((n : ℝ) + 1) * x := by positivity
      linarith
    rw [min_eq_left h5]
    simp
