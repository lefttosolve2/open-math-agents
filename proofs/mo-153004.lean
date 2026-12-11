import OMAStatements.S_mo_153004
import Mathlib

namespace OMA.P_mo_153004

open MeasureTheory Set
open scoped ENNReal

private lemma part1 (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (OMA.S_mo_153004.green x y) (y / (Real.pi * (x ^ 2 + y ^ 2))) 0 := by
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hne : x ^ 2 + (y + 0) ^ 2 ≠ 0 := by simpa using hpos.ne'
  have hne' : x ^ 2 + (y - 0) ^ 2 ≠ 0 := by simpa using hpos.ne'
  have h1 := (hasDerivAt_const 0 (x ^ 2)).add (((hasDerivAt_const 0 y).add (hasDerivAt_id 0)).pow 2)
  have h2 := (hasDerivAt_const 0 (x ^ 2)).add (((hasDerivAt_const 0 y).sub (hasDerivAt_id 0)).pow 2)
  have hlog1 := h1.log hne
  have hlog2 := h2.log hne'
  have hsub := (hlog1.sub hlog2).div_const (4 * Real.pi)
  refine hsub.congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hxy : x ^ 2 + y ^ 2 ≠ 0 := hpos.ne'
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat]
  field_simp
  ring

private lemma part2 :
    (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (p.1 / (Real.pi * (p.2 ^ 2 + p.1 ^ 2)))) = ∞ := by
  let f : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (p.1 / (Real.pi * (p.2 ^ 2 + p.1 ^ 2)))
  have hf_meas : Measurable f := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact continuous_fst.measurable.div
      (measurable_const.mul ((continuous_snd.measurable.pow_const 2).add
        (continuous_fst.measurable.pow_const 2)))
  have hset_meas : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  have hind_meas : Measurable ((Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator f) :=
    hf_meas.indicator hset_meas
  have hprod : (∫⁻ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), f p) =
      ∫⁻ y : ℝ, ∫⁻ x : ℝ, (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator f (y, x) := by
    rw [← lintegral_indicator hset_meas, Measure.volume_eq_prod]
    exact lintegral_prod _ hind_meas.aemeasurable
  rw [hprod]
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * Real.pi))
  have hc_pos : c ≠ 0 := by
    simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hlower : ∀ y : ℝ,
      (Ioi (0 : ℝ)).indicator (fun _ => c) y ≤
        ∫⁻ x : ℝ, (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator f (y, x) := by
    intro y
    by_cases hy : 0 < y
    · rw [indicator_of_mem (mem_Ioi.mpr hy)]
      have hinner : ∀ x : ℝ,
          (Icc 0 y).indicator (fun _ => ENNReal.ofReal (1 / (2 * Real.pi * y))) x ≤
            (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator f (y, x) := by
        intro x
        by_cases hx : x ∈ Icc 0 y
        · rw [indicator_of_mem hx, indicator_of_mem (mk_mem_prod (mem_Ioi.mpr hy) (mem_univ x))]
          apply ENNReal.ofReal_le_ofReal
          have hx0 : 0 ≤ x := hx.1
          have hxy : x ≤ y := hx.2
          have hx2 : x ^ 2 ≤ y ^ 2 := by nlinarith
          have hden1 : 0 < Real.pi * (x ^ 2 + y ^ 2) := by positivity
          have hden2 : 0 < 2 * Real.pi * y := by positivity
          rw [div_le_div_iff₀ hden2 hden1]
          nlinarith [Real.pi_pos]
        · rw [indicator_of_notMem hx]
          exact zero_le
      have hlin : (∫⁻ x : ℝ, (Icc 0 y).indicator (fun _ => ENNReal.ofReal (1 / (2 * Real.pi * y))) x) ≤
          ∫⁻ x : ℝ, (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator f (y, x) := lintegral_mono hinner
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
        sub_zero, ← ENNReal.ofReal_mul (by positivity)] at hlin
      have hmul : (1 / (2 * Real.pi * y)) * y = 1 / (2 * Real.pi) := by
        have hy0 : y ≠ 0 := hy.ne'
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
      rw [hmul] at hlin
      exact hlin
    · rw [indicator_of_notMem (by simpa using hy)]
      exact zero_le
  have htop : (⊤ : ℝ≥0∞) ≤
      ∫⁻ y : ℝ, ∫⁻ x : ℝ, (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator f (y, x) := by
    calc (⊤ : ℝ≥0∞) = c * ⊤ := (ENNReal.mul_top hc_pos).symm
      _ = c * volume (Ioi (0 : ℝ)) := by rw [Real.volume_Ioi]
      _ = ∫⁻ y in Ioi (0 : ℝ), c := (setLIntegral_const (Ioi (0 : ℝ)) c).symm
      _ = ∫⁻ y : ℝ, (Ioi (0 : ℝ)).indicator (fun _ => c) y :=
        (lintegral_indicator measurableSet_Ioi (fun _ => c)).symm
      _ ≤ ∫⁻ y : ℝ, ∫⁻ x : ℝ, (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator f (y, x) :=
        lintegral_mono hlower
  exact eq_top_iff.mpr htop

end OMA.P_mo_153004

theorem OMA.solution : type_of% @OMA.S_mo_153004.main :=
  ⟨OMA.P_mo_153004.part1, OMA.P_mo_153004.part2⟩
