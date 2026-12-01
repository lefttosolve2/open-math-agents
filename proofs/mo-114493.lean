import OMAStatements.S_mo_114493
import Mathlib

open OMA.S_mo_114493

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114493.main) := by
  intro H
  have hball : ∀ z ∈ Metric.ball (0 : Fin 2 → ℂ) 1, ‖z 0‖ < 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact lt_of_le_of_lt (norm_le_pi_norm z 0) hz
  obtain ⟨g, hg, hsum⟩ := H 2 le_rfl 1 (fun _ z => 1 - z 0)
    (fun _ => ⟨by fun_prop, 2, fun z hz => by
      have := hball z hz
      calc ‖1 - z 0‖ ≤ ‖(1 : ℂ)‖ + ‖z 0‖ := norm_sub_le _ _
        _ ≤ 2 := by simp; linarith⟩)
    (fun z hz => ⟨0, by
      have := hball z hz
      intro h
      have h1 : z 0 = 1 := by linear_combination -h
      rw [h1] at this
      simp at this⟩)
  obtain ⟨-, M, hM⟩ := hg 0
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set t : ℝ := 1 - 1 / (2 * (M' + 1)) with ht
  have ht0 : 0 ≤ t := by
    rw [ht, sub_nonneg, div_le_one (by positivity)]; linarith
  have ht1 : t < 1 := by
    have : 0 < 1 / (2 * (M' + 1)) := by positivity
    rw [ht]; linarith
  let z : Fin 2 → ℂ := fun j => if j = 0 then (t : ℂ) else 0
  have hz : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff one_pos]
    intro j
    simp only [z]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]; exact ht1
    · simp
  have h1 := hsum z hz
  rw [Fin.sum_univ_one] at h1
  have hz0 : z 0 = (t : ℂ) := by simp [z]
  rw [hz0] at h1
  have hne : (1 - (t : ℂ)) ≠ 0 := by
    intro h
    have : (t : ℂ) = 1 := by linear_combination -h
    exact_mod_cast (show t ≠ 1 by linarith) (by exact_mod_cast this)
  have hgz : g 0 z = 1 / (1 - (t : ℂ)) := by
    field_simp
    linear_combination h1
  have hb := hM z hz
  rw [hgz] at hb
  have hval : (1 : ℂ) / (1 - (t : ℂ)) = ((2 * (M' + 1) : ℝ) : ℂ) := by
    rw [ht]
    push_cast
    rw [sub_sub_cancel, one_div_one_div]
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hb
  have : M ≤ M' := le_max_left _ _
  linarith
