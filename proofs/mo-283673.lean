import OMAStatements.S_mo_283673
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_283673.main := by
  intro X _ _ Λ
  constructor
  · rintro ⟨ε, hε, h⟩
    by_cases hs : Λ.support.Nonempty
    · obtain ⟨x0, hx0⟩ := hs
      set V : Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun r => Λ (Metric.ball x0 r) with hV
      have hpos : ∀ r : Set.Ioi (0 : ℝ), 0 < V r := fun r =>
        (Measure.mem_support_iff_forall x0).mp hx0 _ (Metric.ball_mem_nhds x0 r.2)
      have hself : ∀ r : Set.Ioi (0 : ℝ), ε * V r < V r := fun r => h r r.2 x0 hx0 x0 hx0
      have hfin : ∀ r : Set.Ioi (0 : ℝ), V r ≠ ⊤ := by
        intro r htop
        have := hself r
        rw [htop, ENNReal.mul_top hε.ne'] at this
        exact lt_irrefl _ this
      obtain ⟨r1, hr1⟩ : ∃ r : Set.Ioi (0 : ℝ), True := ⟨⟨1, by norm_num⟩, trivial⟩
      have hε1 : ε ≤ 1 := by
        by_contra hc
        push Not at hc
        have := hself r1
        have h2 : V r1 ≤ ε * V r1 := by
          calc V r1 = 1 * V r1 := (one_mul _).symm
            _ ≤ ε * V r1 := mul_le_mul_left hc.le _
        exact absurd (lt_of_le_of_lt h2 this) (lt_irrefl _)
      have hεtop : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε1
      refine ⟨V, ?_, fun r => ⟨hpos r, (hfin r).lt_top⟩, ε⁻¹, ENNReal.one_le_inv.mpr hε1,
        ENNReal.inv_lt_top.mpr hε, ?_⟩
      · intro r s hrs
        exact measure_mono (Metric.ball_subset_ball hrs)
      · intro r x hx
        constructor
        · rw [inv_inv]
          exact (h r r.2 x hx x0 hx0).le
        · have h1 := (h r r.2 x0 hx0 x hx).le
          calc Λ (Metric.ball x r) = ε⁻¹ * (ε * Λ (Metric.ball x r)) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hε.ne' hεtop, one_mul]
            _ ≤ ε⁻¹ * V r := mul_le_mul_right h1 _
    · refine ⟨fun _ => 1, fun _ _ _ => le_rfl, fun _ => ⟨one_pos, ENNReal.one_lt_top⟩, 1, le_rfl,
        ENNReal.one_lt_top, ?_⟩
      intro r x hx
      exact absurd ⟨x, hx⟩ hs
  · rintro ⟨V, _, hV, K, hK1, hKtop, hb⟩
    have hK0 : K ≠ 0 := by
      intro h0; rw [h0] at hK1; exact absurd hK1 (by norm_num)
    have hKi0 : K⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hKtop.ne
    have hKitop : K⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hK0
    refine ⟨(K⁻¹ * K⁻¹) / 2, ENNReal.half_pos (mul_ne_zero hKi0 hKi0), ?_⟩
    intro r hr x hx y hy
    have hy' := (hb ⟨r, hr⟩ y hy).2
    have hx' := (hb ⟨r, hr⟩ x hx).1
    obtain ⟨hVp, hVt⟩ := hV ⟨r, hr⟩
    calc (K⁻¹ * K⁻¹) / 2 * Λ (Metric.ball y r) ≤ (K⁻¹ * K⁻¹) / 2 * (K * V ⟨r, hr⟩) :=
          mul_le_mul_right hy' _
      _ = (K⁻¹ * K) * ((K⁻¹ * V ⟨r, hr⟩) / 2) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
      _ = (K⁻¹ * V ⟨r, hr⟩) / 2 := by
          rw [ENNReal.inv_mul_cancel hK0 hKtop.ne, one_mul]
      _ < K⁻¹ * V ⟨r, hr⟩ := ENNReal.half_lt_self (mul_ne_zero hKi0 hVp.ne')
          (ENNReal.mul_ne_top hKitop hVt.ne)
      _ ≤ Λ (Metric.ball x r) := hx'
