import OMAStatements.S_mo_242530
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.MeanInequalities

open MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_242530

abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def weight {n : ℕ} (R E : ℝ) (c x : X n) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ‖x - c‖ / R) ^ (-E))

theorem peetre {n : ℕ} {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E)
    (c x y : X n) : weight R E c x ≤ weight R (-E) y x * weight R E c y := by
  have hx : 0 ≤ ‖x - c‖ / R := by positivity
  have hd : 0 ≤ ‖x - y‖ / R := by positivity
  have hy : 0 ≤ ‖y - c‖ / R := by positivity
  have ht : ‖y - c‖ ≤ ‖x - y‖ + ‖x - c‖ := by
    simpa [norm_sub_rev y x, add_comm] using (norm_sub_le_norm_sub_add_norm_sub y x c)
  have ht' := (div_le_div_iff_of_pos_right hR).2 ht
  rw [add_div] at ht'
  have hb : 1 + ‖y - c‖ / R ≤ (1 + ‖x - y‖ / R) * (1 + ‖x - c‖ / R) := by
    nlinarith [mul_nonneg hd hx]
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + ‖y - c‖ / R) hb hE
  rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
  unfold weight
  rw [neg_neg, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x - c‖ / R),
    Real.rpow_neg (by positivity : 0 ≤ 1 + ‖y - c‖ / R), ← div_eq_mul_inv]
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  simpa [mul_comm] using hpow

theorem replacement {n : ℕ} {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E)
    (c : X n) (K : X n → ℂ) (y : X n) :
    ∫⁻ x, ‖K (x - y)‖ₑ * weight R E c x ≤
      (∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) * weight R E c y := by
  let F (z : X n) := ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)
  calc
    _ ≤ ∫⁻ x, F (x - y) * weight R E c y := by
      apply lintegral_mono
      intro x
      dsimp only [F]
      rw [mul_assoc]
      gcongr
      simpa [weight] using peetre hR hE c x y
    _ = _ := by
      rw [lintegral_mul_const' _ _ (by simp [weight]), lintegral_sub_right_eq_self F y]

theorem holderStep {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (f K : X n → ℂ)
    (hf : Measurable f) (hK : Measurable K) (x : X n) :
    ‖∫ y, f y * K (x - y)‖ₑ ^ p ≤
      (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) * (∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 ≤ 1 / p := by positivity
  have hb : 0 ≤ 1 - 1 / p := by rw [sub_nonneg, div_le_iff₀ hp0, one_mul]; exact hp
  let A (y : X n) := ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ
  let B (y : X n) := ‖K (x - y)‖ₑ
  have hA : Measurable A := by unfold A; fun_prop
  have hB : Measurable B := by unfold B; fun_prop
  have hh := ENNReal.lintegral_mul_norm_pow_le (μ := volume) hA.aemeasurable hB.aemeasurable ha hb
    (by ring : 1 / p + (1 - 1 / p) = 1)
  have hprod (y : X n) : A y ^ (1 / p) * B y ^ (1 - 1 / p) = ‖f y * K (x - y)‖ₑ := by
    simp only [A, ENNReal.mul_rpow_of_nonneg _ _ ha, ← ENNReal.rpow_mul,
      show p * (1 / p) = 1 by field_simp, ENNReal.rpow_one, mul_assoc, enorm_mul]
    rw [← ENNReal.rpow_add_of_nonneg _ _ ha hb, show 1 / p + (1 - 1 / p) = 1 by ring,
      ENNReal.rpow_one]
  simp_rw [hprod] at hh
  have h := ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans hh) hp0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show 1 / p * p = 1 by field_simp, show (1 - 1 / p) * p = p - 1 by field_simp <;> ring,
    ENNReal.rpow_one, mul_comm, show (∫⁻ y, B y) = ∫⁻ z, ‖K z‖ₑ from
      lintegral_sub_left_eq_self (fun z => ‖K z‖ₑ) x] at h

theorem convolution {n : ℕ} {p R E : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hE : 0 ≤ E)
    (c : X n) (f K : X n → ℂ) (hf : Measurable f) (hK : Measurable K) :
    ∫⁻ x, ‖∫ y, f y * K (x - y)‖ₑ ^ p * weight R E c x ≤
      (∫⁻ z, ‖K z‖ₑ) ^ (p - 1) *
      (∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)) *
      ∫⁻ y, ‖f y‖ₑ ^ p * weight R E c y := by
  let w := weight R E c
  let D (xy : X n × X n) := ‖f xy.2‖ₑ ^ p * (‖K (xy.1 - xy.2)‖ₑ * w xy.1)
  have hw : Measurable w := by unfold w weight; fun_prop
  have hD : Measurable D := by unfold D; fun_prop
  let k := (∫⁻ z, ‖K z‖ₑ) ^ (p - 1)
  let m := ∫⁻ z, ‖K z‖ₑ * ENNReal.ofReal ((1 + ‖z‖ / R) ^ E)
  calc
    _ ≤ ∫⁻ x, k * ((∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ) * w x) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← mul_assoc]
      gcongr
      exact holderStep hp f K hf hK x
    _ = k * (∫⁻ x, ∫⁻ y, D (x,y)) := by
      rw [lintegral_const_mul]
      · congr 1
        apply lintegral_congr
        intro x
        rw [← lintegral_mul_const _ (by fun_prop)]
        simp only [D, mul_assoc]
      · have hm (x : X n) :
            (∫⁻ y, ‖f y‖ₑ ^ p * ‖K (x - y)‖ₑ) * w x = ∫⁻ y, D (x,y) := by
          rw [← lintegral_mul_const _ (by fun_prop)]
          simp only [D, mul_assoc]
        simpa only [hm] using hD.lintegral_prod_right'
    _ = k * (∫⁻ y, ∫⁻ x, D (x,y)) := by
      rw [← lintegral_prod _ hD.aemeasurable, lintegral_prod_symm' _ hD]
    _ ≤ k * (m * ∫⁻ y, ‖f y‖ₑ ^ p * w y) := by
      gcongr 1
      rw [← lintegral_const_mul _ (by fun_prop)]
      apply lintegral_mono
      intro y
      dsimp only [D]
      rw [lintegral_const_mul _ (by fun_prop), mul_left_comm m]
      gcongr
      exact replacement hR hE c K y
    _ = _ := by rw [mul_assoc]

end OMA.P_mo_242530

open OMA.P_mo_242530

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_242530.main := by
  classical
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro n R E hR hE c K
    exact ⟨fun x y => by simpa [weight] using peetre hR hE c x y, replacement hR hE c K⟩
  · exact @convolution
  · intro n N ι _ _ p R E hp hR hE c P hcover hdisj f K hf hK K₂ M₁ M₂ hM₁ hM₂
    intro _ _ _ hEq hLoc
    let w := weight R E c
    let T (θ : ι) (x : X n) := ∫ y, f θ y * K θ (x - y)
    let G (j : Fin N) (x : X n) := ∑ θ ∈ P j, T θ x
    let L (g : X n → ℂ) := (∫⁻ x, ‖g x‖ₑ ^ p * w x) ^ (1 / p)
    let C := M₁ ^ (1 - 1 / p) * M₂ ^ (1 / p)
    have hp0 : 0 < p := by linarith
    have hq : 0 ≤ 1 / p := by positivity
    have hg (j : Fin N) : StronglyMeasurable (G j) := by
      have hT (θ : ι) : StronglyMeasurable (T θ) := by
        have H : Measurable (fun xy : X n × X n => f θ xy.2 * K θ (xy.1 - xy.2)) := by
          have := hf θ
          have := hK θ
          fun_prop
        exact H.stronglyMeasurable.integral_prod_right'
      have hsum : G j = ∑ θ ∈ P j, T θ := by
        funext x
        simp [G, Finset.sum_apply]
      rw [hsum]
      exact Finset.stronglyMeasurable_sum _ fun θ _ => hT θ
    have hw : Measurable w := by unfold w weight; fun_prop
    have hnorm (g : X n → ℂ) (hm : StronglyMeasurable g) :
        L g = eLpNorm' g p (volume.withDensity w) := by
      rw [eLpNorm'_eq_lintegral_enorm, lintegral_withDensity_eq_lintegral_mul _ hw (by fun_prop)]
      simp [L, Pi.mul_apply, mul_comm]
    have htri : L (fun x => ∑ j, G j x) ≤ ∑ j, L (G j) := by
      have hs : StronglyMeasurable (∑ j, G j) := Finset.stronglyMeasurable_sum _ fun j _ => hg j
      have he : (fun x => ∑ j, G j x) = ∑ j, G j := by
        funext x
        simp [Finset.sum_apply]
      rw [he]
      simp_rw [hnorm _ hs, fun j => hnorm _ (hg j)]
      exact
        (eLpNorm'_sum_le (μ := volume.withDensity w) (s := Finset.univ)
          (fun j _ => (hg j).aestronglyMeasurable) hp)
    have hcut (θ : ι) : L (T θ) ≤ C * L (f θ) := by
      have H := convolution hp hR hE c (f θ) (K θ) (hf θ) (hK θ)
      refine (ENNReal.rpow_le_rpow H hq).trans ?_
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul, C, L, w,
        show (p - 1) * (1 / p) = 1 - 1 / p by field_simp <;> ring]
      gcongr
      · exact sub_nonneg.mpr ((div_le_iff₀ hp0).2 (by simpa using hp))
      · exact hM₁ θ
      · exact hM₂ θ
    let a (j : Fin N) := (∑ θ ∈ P j, L (T θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
    have hcs : ∑ j, a j ≤ (N : ℝ≥0∞) ^ ((1 : ℝ) / 2) *
        (∑ j, ∑ θ ∈ P j, L (T θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
      have H := ENNReal.inner_le_Lp_mul_Lq Finset.univ (fun _ : Fin N => (1 : ℝ≥0∞)) a
        (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ :
          Real.HolderConjugate 2 2)
      have ha (j : Fin N) : a j ^ (2 : ℝ) = ∑ θ ∈ P j, L (T θ) ^ (2 : ℝ) := by
        dsimp only [a]
        rw [← ENNReal.rpow_mul, show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one]
      simpa [ha] using H
    have hu : Finset.univ.biUnion P = (Finset.univ : Finset ι) := by
      ext θ
      simpa using hcover θ
    have hs (g : ι → ℝ≥0∞) : ∑ j, ∑ θ ∈ P j, g θ = ∑ θ, g θ := by
      rw [← Finset.sum_biUnion (fun j _ k _ hjk => hdisj j k hjk), hu]
    have htot : (∑ θ, L (T θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
        C * (∑ θ, L (f θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
      calc
        _ ≤ (∑ θ, (C * L (f θ)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          gcongr with θ
          exact hcut θ
        _ = _ := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
            ← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    change L (fun x => ∑ θ, f θ x) ≤ _
    have he : (fun x => ∑ θ, f θ x) = fun x => ∑ j, G j x := funext hEq
    rw [he]
    calc
      _ ≤ ∑ j, L (G j) := htri
      _ ≤ ∑ j, K₂ * a j := Finset.sum_le_sum fun j _ => hLoc j
      _ = K₂ * ∑ j, a j := (Finset.mul_sum ..).symm
      _ ≤ K₂ * ((N : ℝ≥0∞) ^ ((1 : ℝ) / 2) *
          (C * (∑ θ, L (f θ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2))) := by
        rw [hs] at hcs
        gcongr 1
        refine hcs.trans ?_
        gcongr
      _ = _ := by change _ = (N : ℝ≥0∞) ^ ((1 : ℝ) / 2) * _ * _ * _ * _; unfold C; ac_rfl
