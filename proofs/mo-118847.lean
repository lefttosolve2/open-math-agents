import OMAStatements.S_mo_118847
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_118847.main := by
  intro T hT h
  obtain ⟨δ, hδ, H⟩ := h (fun _ => 0) continuousOn_const 1 one_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ ^ 2)
  have key := H (fun x => (1 - x) ^ m) (by fun_prop) ?_ T ⟨hT.le, le_refl T⟩
  · simp [OMA.S_mo_118847.spatialL2, OMA.S_mo_118847.solution] at key
  · unfold OMA.S_mo_118847.spatialL2
    have h2 : ∫ x in (0:ℝ)..1, ((1 - x) ^ m - 0) ^ 2 = 1 / (2 * (m:ℝ) + 1) := by
      have h1 : ∀ x : ℝ, ((1 - x) ^ m - 0) ^ 2 = (1 - x) ^ (2 * m) := by
        intro x; ring
      simp only [h1]
      rw [intervalIntegral.integral_comp_sub_left (fun y => y ^ (2 * m))]
      rw [integral_pow]
      simp
    rw [h2, Real.sqrt_lt' hδ]
    have hd : 0 < δ ^ 2 := by positivity
    have h3 : 1 < (m:ℝ) * δ ^ 2 := by rwa [div_lt_iff₀ hd] at hm
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
