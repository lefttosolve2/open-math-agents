import OMAStatements.S_mo_413303
import Mathlib

namespace OMA.MO413303
open OMA.S_mo_413303 MeasureTheory

lemma key {s K c : ℝ} (hs : s ≤ -1) (hK : 0 < K) (hc : 0 < c) :
    ∫⁻ z in Set.Ioo 0 c, ENNReal.ofReal (z ^ s * K) = ⊤ := by
  by_contra hne
  have hlt : ∫⁻ z in Set.Ioo 0 c, ENNReal.ofReal (z ^ s * K) < ⊤ := lt_top_iff_ne_top.mpr hne
  have hmeas : AEStronglyMeasurable (fun z : ℝ => z ^ s * K) (volume.restrict (Set.Ioo 0 c)) :=
    ((measurable_id.pow_const s).mul_const K).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 c)] (fun z : ℝ => z ^ s * K) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact mul_nonneg (Real.rpow_nonneg hz.1.le s) hK.le
  have hint : IntegrableOn (fun z : ℝ => z ^ s * K) (Set.Ioo 0 c) :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr hlt⟩
  have hint2 : IntegrableOn (fun z : ℝ => z ^ s) (Set.Ioo 0 c) := by
    have h3 : IntegrableOn (fun z : ℝ => z ^ s * K * K⁻¹) (Set.Ioo 0 c) := hint.mul_const K⁻¹
    refine IntegrableOn.congr_fun h3 ?_ measurableSet_Ioo
    intro z _
    field_simp
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hc).mp hint2
  linarith

lemma integral_top {n : ℕ} (hn : 48 < n) {B : ℝ} (hB : 1 ≤ B) {q : ℕ} (hq : 1 ≤ q) :
    ∫⁻ z in Set.Icc (-(1 / (q * B ^ 2))) (1 / (q * B ^ 2)), integrand n B z = ⊤ := by
  have hB0 : 0 < B := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set a := 1 / (q * B ^ 2) with ha
  have ha0 : 0 < a := by positivity
  set c := min a (B ^ 4)⁻¹ with hc
  have hc0 : 0 < c := lt_min ha0 (by positivity)
  set s : ℝ := -(n : ℝ) / 24 with hs
  have hs1 : s ≤ -1 := by
    have : (48 : ℝ) < n := by exact_mod_cast hn
    rw [hs]; linarith
  have hK : 0 < (B ^ 4) ^ s := Real.rpow_pos_of_pos (by positivity) s
  have hsub : Set.Ioo 0 c ⊆ Set.Icc (-a) a := by
    intro z hz
    have : c ≤ a := min_le_left _ _
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have heq : Set.EqOn (fun z => integrand n B z) (fun z => ENNReal.ofReal (z ^ s * (B ^ 4) ^ s))
      (Set.Ioo 0 c) := by
    intro z hz
    simp only [integrand]
    congr 1
    have hz1 : |z| * B ^ 4 ≤ 1 := by
      rw [abs_of_pos hz.1]
      have : z ≤ (B ^ 4)⁻¹ := le_trans hz.2.le (min_le_right _ _)
      calc z * B ^ 4 ≤ (B ^ 4)⁻¹ * B ^ 4 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    rw [min_eq_right hz1, abs_of_pos hz.1, ← hs, Real.mul_rpow hz.1.le (by positivity)]
  apply top_le_iff.mp
  calc (⊤ : ENNReal) = ∫⁻ z in Set.Ioo 0 c, ENNReal.ofReal (z ^ s * (B ^ 4) ^ s) :=
        (key hs1 hK hc0).symm
    _ = ∫⁻ z in Set.Ioo 0 c, integrand n B z := (setLIntegral_congr_fun measurableSet_Ioo heq).symm
    _ ≤ ∫⁻ z in Set.Icc (-a) a, integrand n B z := lintegral_mono_set hsub

end OMA.MO413303

open OMA.MO413303 in
theorem OMA.solution : type_of% @OMA.S_mo_413303.main := by
  intro n hn B hB
  refine ⟨fun q hq => integral_top hn hB hq, ?_⟩
  have hfl : 1 ≤ ⌊B ^ 2⌋₊ := by
    apply Nat.le_floor
    push_cast
    nlinarith
  have hmem : 1 ∈ Finset.Icc 1 ⌊B ^ 2⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, hfl⟩
  apply top_le_iff.mp
  have h1 := Finset.single_le_sum (f := fun q : ℕ => ENNReal.ofReal ((q : ℝ) ^ (1 - (n : ℝ) / 24)) *
      ∫⁻ z in Set.Icc (-(1 / (q * B ^ 2))) (1 / (q * B ^ 2)), OMA.S_mo_413303.integrand n B z)
    (fun _ _ => bot_le) hmem
  refine le_trans (le_of_eq ?_) h1
  show ⊤ = ENNReal.ofReal (((1 : ℕ) : ℝ) ^ (1 - (n : ℝ) / 24)) *
      ∫⁻ z in Set.Icc (-(1 / (((1 : ℕ) : ℝ) * B ^ 2))) (1 / (((1 : ℕ) : ℝ) * B ^ 2)),
        OMA.S_mo_413303.integrand n B z
  rw [integral_top hn hB le_rfl]
  simp
