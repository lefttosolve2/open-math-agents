import OMAStatements.S_mo_283673

open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_283673.main := by
  intro X _ _ Λ
  constructor
  · rintro ⟨ε, hε, h⟩
    by_cases hs : Λ.support.Nonempty
    · obtain ⟨y0, hy0⟩ := hs
      have hεtop : ε ≠ ⊤ := by
        intro hT
        have := h 1 one_pos y0 hy0 y0 hy0
        rw [hT] at this
        rcases eq_or_ne (Λ (Metric.ball y0 1)) 0 with h0 | h0
        · rw [h0] at this; simp at this
        · rw [ENNReal.top_mul h0] at this; exact not_top_lt this
      have hfin : ∀ r : ℝ, 0 < r → ∀ x ∈ Λ.support,
          Λ (Metric.ball x r) ≠ 0 ∧ Λ (Metric.ball x r) ≠ ⊤ := by
        intro r hr x hx
        have := h r hr x hx x hx
        refine ⟨fun h0 => ?_, fun hT => ?_⟩
        · rw [h0, mul_zero] at this; exact lt_irrefl _ this
        · rw [hT, ENNReal.mul_top hε.ne'] at this; exact lt_irrefl _ this
      have hε1 : ε ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have := h 1 one_pos y0 hy0 y0 hy0
        have h2 := hfin 1 one_pos y0 hy0
        have : Λ (Metric.ball y0 1) ≤ ε * Λ (Metric.ball y0 1) := by
          calc Λ (Metric.ball y0 1) = 1 * Λ (Metric.ball y0 1) := (one_mul _).symm
            _ ≤ ε * Λ (Metric.ball y0 1) := by gcongr
        exact absurd (lt_of_le_of_lt this ‹_›) (lt_irrefl _)
      refine ⟨fun r => Λ (Metric.ball y0 r), fun r s hrs => measure_mono
        (Metric.ball_subset_ball hrs), fun r => ⟨pos_iff_ne_zero.mpr (hfin r r.2 y0 hy0).1,
        lt_top_iff_ne_top.mpr (hfin r r.2 y0 hy0).2⟩, ε⁻¹, ENNReal.one_le_inv.mpr hε1,
        ENNReal.inv_lt_top.mpr hε, fun r x hx => ⟨?_, ?_⟩⟩
      · rw [inv_inv]
        exact (h r r.2 x hx y0 hy0).le
      · have := h r r.2 y0 hy0 x hx
        calc Λ (Metric.ball x r) = ε⁻¹ * ε * Λ (Metric.ball x r) := by
              rw [ENNReal.inv_mul_cancel hε.ne' hεtop, one_mul]
          _ = ε⁻¹ * (ε * Λ (Metric.ball x r)) := mul_assoc _ _ _
          _ ≤ ε⁻¹ * Λ (Metric.ball y0 r) := by gcongr
    · refine ⟨fun _ => 1, fun _ _ _ => le_rfl, fun _ => ⟨one_pos, ENNReal.one_lt_top⟩, 1, le_rfl,
        ENNReal.one_lt_top, fun r x hx => absurd ⟨x, hx⟩ hs⟩
  · rintro ⟨V, _, hV, K, hK1, hKtop, hb⟩
    have hK0 : K ≠ 0 := (lt_of_lt_of_le one_pos hK1).ne'
    have hKT : K ≠ ⊤ := hKtop.ne
    refine ⟨2⁻¹ * K⁻¹ * K⁻¹, ?_, fun r hr x hx y hy => ?_⟩
    · have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
      have hKi : K⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hKT
      exact ENNReal.mul_pos (ENNReal.mul_pos h2 hKi).ne' hKi
    set r' : Set.Ioi (0 : ℝ) := ⟨r, hr⟩
    obtain ⟨hxl, hxu⟩ := hb r' x hx
    obtain ⟨-, hyu⟩ := hb r' y hy
    have hVa : V r' ≤ K * Λ (Metric.ball x r) := by
      calc V r' = K * K⁻¹ * V r' := by rw [ENNReal.mul_inv_cancel hK0 hKT, one_mul]
        _ = K * (K⁻¹ * V r') := mul_assoc _ _ _
        _ ≤ K * Λ (Metric.ball x r) := by gcongr
    have ha0 : Λ (Metric.ball x r) ≠ 0 := by
      intro h0
      rw [h0] at hxl
      have : K⁻¹ * V r' = 0 := le_antisymm hxl (zero_le)
      rcases mul_eq_zero.mp this with h | h
      · exact (ENNReal.inv_ne_zero.mpr hKT) h
      · exact (hV r').1.ne' h
    have haT : Λ (Metric.ball x r) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top hKT (hV r').2.ne) hxu
    calc 2⁻¹ * K⁻¹ * K⁻¹ * Λ (Metric.ball y r)
        ≤ 2⁻¹ * K⁻¹ * K⁻¹ * (K * (K * Λ (Metric.ball x r))) := by
          gcongr
          exact hyu.trans (by gcongr)
      _ = 2⁻¹ * (K⁻¹ * K) * (K⁻¹ * K) * Λ (Metric.ball x r) := by ring
      _ = Λ (Metric.ball x r) / 2 := by
          rw [ENNReal.inv_mul_cancel hK0 hKT, mul_one, mul_one, ENNReal.div_eq_inv_mul]
      _ < Λ (Metric.ball x r) := ENNReal.half_lt_self ha0 haT
