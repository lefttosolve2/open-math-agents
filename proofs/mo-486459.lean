import OMAStatements.S_mo_486459
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecificLimits.Basic

open OMA.S_mo_486459
open MeasureTheory
open scoped ENNReal

private theorem mulNorm {f g : ℤ → ℝ} {p q r : ℝ≥0∞} [p.HolderTriple q r] :
    eLpNorm (fun m => f m * g m) r Measure.count ≤
      eLpNorm f p Measure.count * eLpNorm g q Measure.count := by
  have hf : Measurable f := measurable_of_countable f
  have hg : Measurable g := measurable_of_countable g
  simpa only [ENNReal.coe_one, one_mul] using
    (eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm
      (μ := (Measure.count : Measure ℤ)) (p := p) (q := q) (r := r)
      hf.aestronglyMeasurable hg.aestronglyMeasurable (· * ·) 1 (by simp [nnnorm_mul]))

private theorem shiftNorm (f : ℤ → ℝ) (p : ℝ≥0∞) (v : ℤ) :
    eLpNorm (fun m => f (v + m)) p Measure.count = eLpNorm f p Measure.count := by
  have hf : Measurable f := measurable_of_countable f
  exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
    (measurePreserving_add_left Measure.count v)

theorem OMA.solution : type_of% @OMA.S_mo_486459.main := by
  intro d δ u F G H p₁ p₂ p₃ q₁ q₂ q₃ s₁ s₂ s₃ K ρ hK hρ hq _ a b c ha hb hc hblock
  let r := (q₁⁻¹ + q₂⁻¹)⁻¹
  let _ : q₁.HolderTriple q₂ r := ENNReal.HolderTriple.of q₁ q₂
  let _ : r.HolderTriple q₃ 1 := ⟨by simpa [r] using hq⟩
  let A := eLpNorm a q₁ Measure.count * eLpNorm b q₂ Measure.count * eLpNorm c q₃ Measure.count
  have hshift (k : ℕ) (j : Fin d) :
      (∑' m : ℤ, ‖a (m + u - k) * b m * c (m + δ j)‖ₑ) ≤ A := by
    let a' : ℤ → ℝ := fun m => a (m + u - k)
    let c' : ℤ → ℝ := fun m => c (m + δ j)
    have qa : eLpNorm a' q₁ Measure.count = eLpNorm a q₁ Measure.count := by
      simpa only [a', sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
        shiftNorm a q₁ (u - k)
    have qc : eLpNorm c' q₃ Measure.count = eLpNorm c q₃ Measure.count := by
      simpa only [c', add_comm] using shiftNorm c q₃ (δ j)
    let ab : ℤ → ℝ := fun m => a' m * b m
    change (∑' m : ℤ, ‖ab m * c' m‖ₑ) ≤ A
    rw [← lintegral_count, ← eLpNorm_one_eq_lintegral_enorm]
    calc
      _ ≤ eLpNorm ab r Measure.count * eLpNorm c' q₃ Measure.count := mulNorm
      _ ≤ A := by
        rw [qc]
        exact mul_le_mul_of_nonneg_right ((mulNorm (f := a') (g := b) (p := q₁) (q := q₂)
          (r := r)).trans_eq (by rw [qa])) zero_le
  have hinner (k : ℕ) (j : Fin d) :
      (∑' m : ℤ, ‖interaction F G H δ u (k, j, m)‖ₑ) ≤ K * ρ ^ k * A := by
    calc
      _ ≤ ∑' m : ℤ, K * ρ ^ k * ‖a (m + u - k) * b m * c (m + δ j)‖ₑ :=
        ENNReal.tsum_le_tsum (hblock k j)
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (hshift k j) zero_le
  have htotal : (∑' i, ‖interaction F G H δ u i‖ₑ) ≤ d * K * (1 - ρ)⁻¹ * A := by
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_prod']
    calc
      _ ≤ ∑' (k : ℕ) (_ : Fin d), K * ρ ^ k * A :=
        ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum (hinner k)
      _ = _ := by
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp_rw [← mul_assoc]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hfinite : d * K * (1 - ρ)⁻¹ * A < ∞ := by
    have hgeo : (1 - ρ)⁻¹ < ∞ := by
      exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hρ)
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hK) hgeo)
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ha.2 hb.2) hc.2)
  refine ⟨?_, htotal⟩
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (htotal.trans_lt hfinite).ne
