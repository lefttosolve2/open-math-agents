import OMAStatements.S_mo_314857
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314857.main := by
  intro u hu hhom x
  have hzero : u 0 = 0 := by
    have h := hhom 2 (by norm_num) 0
    have hi : ∀ i, u 0 i = (2⁻¹ : ℝ) * u 0 i := by
      intro i
      have ht := congrFun h i
      simpa [smul_eq_mul] using ht
    funext i
    have hh := hi i
    norm_num at hh ⊢
    linarith
  have hc : Filter.Tendsto u (nhds (0 : OMA.S_mo_314857.V)) (nhds (u 0)) := hu
  rw [hzero] at hc
  have hb : Metric.ball (0 : OMA.S_mo_314857.V) 1 ∈ nhds 0 :=
    Metric.ball_mem_nhds _ one_pos
  have hcont : ∀ᶠ y in nhds (0 : OMA.S_mo_314857.V), ‖u y‖ < 1 := by
    have he := hc.eventually hb
    simpa [Metric.mem_ball] using he
  rcases (Metric.mem_nhds_iff.mp hcont) with ⟨δ, hδ, hball⟩
  by_contra hux
  have hn : 0 < ‖u x‖ := norm_pos_iff.mpr hux
  let c : ℝ := min (δ / (‖x‖ + 1)) (‖u x‖ / 2)
  have hcpos : 0 < c := by
    dsimp [c]
    exact lt_min (div_pos hδ (by positivity)) (div_pos hn (by norm_num))
  have hcδ : c * ‖x‖ < δ := by
    have hc_le : c ≤ δ / (‖x‖ + 1) := min_le_left _ _
    have hden : 0 < ‖x‖ + 1 := by positivity
    calc
      c * ‖x‖ ≤ (δ / (‖x‖ + 1)) * ‖x‖ := by gcongr
      _ < δ := by
        rw [div_mul_eq_mul_div]
        apply (div_lt_iff₀ hden).2
        nlinarith [norm_nonneg x]
  have hmem : c • x ∈ Metric.ball (0 : OMA.S_mo_314857.V) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
    exact hcδ
  have hsmall : ‖u (c • x)‖ < 1 := by
    exact hball hmem
  have heq := hhom c hcpos x
  have hnorm : ‖c⁻¹ • u x‖ = c⁻¹ * ‖u x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
  rw [heq, hnorm] at hsmall
  have hcle : c ≤ ‖u x‖ / 2 := min_le_right _ _
  have hcupper : c⁻¹ * ‖u x‖ ≥ 2 := by
    rw [ge_iff_le, inv_mul_eq_div]
    apply (le_div_iff₀ hcpos).2
    nlinarith
  linarith
