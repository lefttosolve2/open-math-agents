import OMAStatements.S_mo_365164
import Mathlib

open OMA.S_mo_365164
open MeasureTheory
open scoped Topology

namespace MO365164Proof

private def box (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi)

private lemma measurableSet_box (d : ℕ) : MeasurableSet (box d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

private lemma isCompact_box (d : ℕ) : IsCompact (box d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma volume_box (d : ℕ) : volume (box d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  have h1 : volume (box d) = ∏ _ : Fin d, volume (Set.Icc (-Real.pi) Real.pi) := by
    simp only [box]
    exact Measure.pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi)
  rw [h1]
  have h2 : volume (Set.Icc (-Real.pi) Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
    rw [Real.volume_Icc]
    congr 1; ring
  simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

private lemma gam_nonneg {d : ℕ} (k : Fin d → ℝ) : 0 ≤ gam k := by
  dsimp only [gam]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => ?_)
  linarith [Real.cos_le_one (k j)]

private lemma gam_neg {d : ℕ} (k : Fin d → ℝ) : gam (-k) = gam k := by
  simp only [gam, Pi.neg_apply, Real.cos_neg]

private lemma gam_add_p_pos {d : ℕ} {p : ℝ} (hp : 0 < p) (k : Fin d → ℝ) : 0 < gam k + p :=
  add_pos_of_nonneg_of_pos (gam_nonneg k) hp

private lemma continuous_gam (d : ℕ) : Continuous (gam (d := d)) := by
  unfold gam
  fun_prop

private lemma G_im_eq_zero (d : ℕ) {p : ℝ} (hp : 0 < p) (z : Fin d → ℤ) : (G d p z).im = 0 := by
  let f : (Fin d → ℝ) → ℂ := fun k =>
    Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) / ((gam k + p : ℝ) : ℂ)
      / (((2 * Real.pi) ^ d : ℝ) : ℂ)
  have hf_cont : Continuous f := by
    refine Continuous.div (Continuous.div ?_ ?_ ?_) continuous_const ?_
    · refine Complex.continuous_exp.comp (continuous_const.mul ?_)
      exact continuous_finset_sum _ fun j _ =>
        (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const
    · exact Complex.continuous_ofReal.comp ((continuous_gam d).add continuous_const)
    · intro k; exact Complex.ofReal_ne_zero.mpr (ne_of_gt (gam_add_p_pos hp k))
    · intro _; exact Complex.ofReal_ne_zero.mpr (ne_of_gt (pow_pos (by positivity : 0 < 2 * Real.pi) d))
  have hf_int : IntegrableOn f (box d) volume :=
    hf_cont.continuousOn.integrableOn_compact (isCompact_box d)
  change (∫ k in box d, f k).im = 0
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hf_int]
  simp only [Complex.imCLM_apply]
  have hodd : ∀ k : Fin d → ℝ, (f (-k)).im = -(f k).im := by
    intro k
    have hdenom : ∀ c : ℝ, ∀ w : ℂ, (w / (c : ℂ)).im = w.im / c := fun c w => by
      rw [Complex.div_ofReal_im]
    have hθ : (∑ j : Fin d, (((-k) j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) =
        -((∑ j : Fin d, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ))) := by
      simp [Pi.neg_apply, Finset.sum_neg_distrib]
    have hθ_real : (∑ j : Fin d, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) =
        ((∑ j : Fin d, k j * (z j : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    simp only [f, hdenom, gam_neg, hθ, hθ_real]
    rw [mul_neg, mul_comm Complex.I, ← neg_mul, ← Complex.ofReal_neg,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  have hneg_box : (fun k : Fin d → ℝ => -k) ⁻¹' box d = box d := by
    ext k
    simp only [Set.mem_preimage, box, Set.mem_univ_pi, Pi.neg_apply, Set.mem_Icc]
    constructor <;> intro h j <;> have := h j <;> constructor <;> linarith
  have hmp : MeasurePreserving (fun k : Fin d → ℝ => -k) volume volume :=
    Measure.measurePreserving_neg volume
  have hchange : (∫ k in box d, (f (-k)).im) = ∫ k in box d, (f k).im := by
    have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (Fin d → ℝ)).measurableEmbedding
      (fun k => (f k).im) (box d)
    rw [hneg_box] at h
    exact h
  have hneg_eq : (∫ k in box d, (f (-k)).im) = -(∫ k in box d, (f k).im) := by
    simp_rw [hodd]
    exact integral_neg _
  linarith

private lemma integral_exp_I_mul_int_eq_zero {n : ℤ} (hn : n ≠ 0) :
    (∫ x in Set.Icc (-Real.pi) Real.pi, Complex.exp (Complex.I * (x : ℂ) * (n : ℂ))) = 0 := by
  have hrew : (∫ x in Set.Icc (-Real.pi) Real.pi, Complex.exp (Complex.I * (x : ℂ) * (n : ℂ))) =
      ∫ x in (-Real.pi)..Real.pi, Complex.exp ((Complex.I * (n : ℂ)) * (x : ℂ)) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    refine intervalIntegral.integral_congr fun x _ => ?_
    congr 1; ring
  rw [hrew]
  have hne : Complex.I * (n : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
  have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ => Complex.exp ((Complex.I * (n : ℂ)) * (t : ℂ)) / (Complex.I * (n : ℂ)))
        (Complex.exp ((Complex.I * (n : ℂ)) * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (Complex.I * (n : ℂ)) * (t : ℂ)) (Complex.I * (n : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (n : ℂ))
    have h2 := h1.cexp.div_const (Complex.I * (n : ℂ))
    simpa [mul_div_cancel_right₀ _ hne] using h2
  have hint : IntervalIntegrable (fun x : ℝ => Complex.exp ((Complex.I * (n : ℂ)) * (x : ℂ)))
      volume (-Real.pi) Real.pi :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp_eq : Complex.exp ((Complex.I * (n : ℂ)) * (Real.pi : ℂ)) =
      Complex.exp ((Complex.I * (n : ℂ)) * ((-Real.pi : ℝ) : ℂ)) := by
    have h1 : (Complex.I * (n : ℂ)) * (Real.pi : ℂ) = ((n : ℤ) : ℂ) * (Real.pi * Complex.I) := by ring
    have h2 : (Complex.I * (n : ℂ)) * ((-Real.pi : ℝ) : ℂ) = ((-n : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, h2, Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [zpow_neg, ← inv_zpow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
  rw [hexp_eq, sub_self]

private lemma integral_box_prod {d : ℕ} (g : Fin d → ℝ → ℂ) :
    (∫ k in box d, ∏ j : Fin d, g j (k j)) = ∏ j : Fin d, ∫ x in Set.Icc (-Real.pi) Real.pi, g j x := by
  have hrestrict : (volume : Measure (Fin d → ℝ)).restrict (box d) =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)) := by
    simp only [box]
    exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ))
      (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi)
  rw [hrestrict]
  exact MeasureTheory.integral_fintype_prod_eq_prod g

private noncomputable def Csum {d : ℕ} (k : Fin d → ℝ) : ℂ :=
  ∑ j : Fin d, (Complex.exp (Complex.I * (k j : ℂ)) + Complex.exp (-Complex.I * (k j : ℂ)))

private lemma Csum_eq_two_cos {d : ℕ} (k : Fin d → ℝ) :
    Csum k = ((2 * ∑ j : Fin d, Real.cos (k j) : ℝ) : ℂ) := by
  simp only [Csum, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_cos, Complex.cos]
  have h1 : (k j : ℂ) * Complex.I = Complex.I * (k j : ℂ) := mul_comm _ _
  have h2 : -(k j : ℂ) * Complex.I = -Complex.I * (k j : ℂ) := by ring
  rw [h1, h2]; ring

private lemma integral_exp_mul_Csum_pow_eq_zero {d : ℕ} :
    ∀ (m : ℕ) (z : Fin d → ℤ), (∃ j₀ : Fin d, m < (z j₀).natAbs) →
      (∫ k in box d, Complex.exp (Complex.I * ∑ j, (k j : ℂ) * (z j : ℂ)) * (Csum k) ^ m) = 0
  | 0, z, ⟨j₀, hj₀⟩ => by
    simp only [pow_zero, mul_one]
    have hprod : ∀ k : Fin d → ℝ,
        Complex.exp (Complex.I * ∑ j, (k j : ℂ) * (z j : ℂ)) =
        ∏ j : Fin d, Complex.exp (Complex.I * (k j : ℂ) * (z j : ℂ)) := by
      intro k
      rw [Finset.mul_sum, Complex.exp_sum]
      refine Finset.prod_congr rfl fun j _ => by congr 1; ring
    simp_rw [hprod]
    rw [integral_box_prod (fun j x => Complex.exp (Complex.I * (x : ℂ) * (z j : ℂ)))]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    exact integral_exp_I_mul_int_eq_zero (Int.natAbs_pos.mp hj₀)
  | m + 1, z, ⟨j₀, hj₀⟩ => by
    have hstep : ∀ k : Fin d → ℝ,
        Complex.exp (Complex.I * ∑ j, (k j : ℂ) * (z j : ℂ)) * (Csum k) ^ (m + 1) =
        ∑ l : Fin d,
          (Complex.exp (Complex.I * ∑ j, (k j : ℂ) * (((z + (Pi.single l 1 : Fin d → ℤ)) j : ℤ) : ℂ)) * (Csum k) ^ m +
           Complex.exp (Complex.I * ∑ j, (k j : ℂ) * (((z - (Pi.single l 1 : Fin d → ℤ)) j : ℤ) : ℂ)) * (Csum k) ^ m) := by
      intro k
      rw [pow_succ, ← mul_assoc]
      dsimp only [Csum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hplus : Complex.exp (Complex.I * ∑ j, (k j : ℂ) * (((z + (Pi.single l 1 : Fin d → ℤ)) j : ℤ) : ℂ)) =
          Complex.exp (Complex.I * ∑ j, (k j : ℂ) * (z j : ℂ)) * Complex.exp (Complex.I * (k l : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        have hsum : (∑ j : Fin d, (k j : ℂ) * (((z + (Pi.single l 1 : Fin d → ℤ)) j : ℤ) : ℂ)) =
            (∑ j : Fin d, (k j : ℂ) * (z j : ℂ)) + (k l : ℂ) := by
          have : ∀ j : Fin d, (k j : ℂ) * (((z + (Pi.single l 1 : Fin d → ℤ)) j : ℤ) : ℂ) =
              (k j : ℂ) * (z j : ℂ) + if j = l then (k l : ℂ) else 0 := by
            intro j
            simp only [Pi.add_apply, Pi.single_apply]
            split_ifs with hjl
            · subst hjl; push_cast; ring
            · push_cast; ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hsum]; ring
      have hminus : Complex.exp (Complex.I * ∑ j, (k j : ℂ) * (((z - (Pi.single l 1 : Fin d → ℤ)) j : ℤ) : ℂ)) =
          Complex.exp (Complex.I * ∑ j, (k j : ℂ) * (z j : ℂ)) * Complex.exp (-Complex.I * (k l : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        have hsum : (∑ j : Fin d, (k j : ℂ) * (((z - (Pi.single l 1 : Fin d → ℤ)) j : ℤ) : ℂ)) =
            (∑ j : Fin d, (k j : ℂ) * (z j : ℂ)) - (k l : ℂ) := by
          have : ∀ j : Fin d, (k j : ℂ) * (((z - (Pi.single l 1 : Fin d → ℤ)) j : ℤ) : ℂ) =
              (k j : ℂ) * (z j : ℂ) - if j = l then (k l : ℂ) else 0 := by
            intro j
            simp only [Pi.sub_apply, Pi.single_apply]
            split_ifs with hjl
            · subst hjl; push_cast; ring
            · push_cast; ring
          simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hsum]; ring
      rw [hplus, hminus]; ring
    simp_rw [hstep]
    have hint_term : ∀ (w : Fin d → ℤ),
        IntegrableOn (fun k => Complex.exp (Complex.I * ∑ j, (k j : ℂ) * (w j : ℂ)) * (Csum k) ^ m)
          (box d) volume := by
      intro w
      refine ContinuousOn.integrableOn_compact (isCompact_box d) (Continuous.continuousOn ?_)
      have hc1 : Continuous (fun k : Fin d → ℝ => Complex.exp (Complex.I * ∑ j, (k j : ℂ) * (w j : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul
          (continuous_finset_sum _ fun j _ => (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const))
      have hc2 : Continuous (fun k : Fin d → ℝ => (Csum k) ^ m) := by
        simp_rw [Csum_eq_two_cos]
        exact (Complex.continuous_ofReal.comp (continuous_const.mul
          (continuous_finset_sum _ fun j _ => Real.continuous_cos.comp (continuous_apply j)))).pow m
      exact hc1.mul hc2
    have hsum_int :
        (∫ k in box d, ∑ l : Fin d,
          (Complex.exp (Complex.I * ∑ j, (k j : ℂ) * (((z + (Pi.single l 1 : Fin d → ℤ)) j : ℤ) : ℂ)) * (Csum k) ^ m +
           Complex.exp (Complex.I * ∑ j, (k j : ℂ) * (((z - (Pi.single l 1 : Fin d → ℤ)) j : ℤ) : ℂ)) * (Csum k) ^ m)) =
        ∑ l : Fin d, ∫ k in box d,
          (Complex.exp (Complex.I * ∑ j, (k j : ℂ) * (((z + (Pi.single l 1 : Fin d → ℤ)) j : ℤ) : ℂ)) * (Csum k) ^ m +
           Complex.exp (Complex.I * ∑ j, (k j : ℂ) * (((z - (Pi.single l 1 : Fin d → ℤ)) j : ℤ) : ℂ)) * (Csum k) ^ m) :=
      integral_finset_sum Finset.univ fun l _ =>
        (hint_term (z + (Pi.single l 1 : Fin d → ℤ))).add (hint_term (z - (Pi.single l 1 : Fin d → ℤ)))
    rw [hsum_int]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [integral_add (hint_term _) (hint_term _)]
    have h1 : m < ((z + (Pi.single l 1 : Fin d → ℤ)) j₀).natAbs := by
      simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> omega
    have h2 : m < ((z - (Pi.single l 1 : Fin d → ℤ)) j₀).natAbs := by
      simp only [Pi.sub_apply, Pi.single_apply]
      split_ifs <;> omega
    rw [integral_exp_mul_Csum_pow_eq_zero m _ ⟨j₀, h1⟩,
        integral_exp_mul_Csum_pow_eq_zero m _ ⟨j₀, h2⟩, add_zero]

private lemma norm_G_le (d : ℕ) {p : ℝ} (hp : 0 < p) (hd : 1 ≤ d) (z : Fin d → ℤ) :
    let r : ℝ := 2 * (d : ℝ) / (p + 2 * (d : ℝ))
    ‖G d p z‖ ≤ (1 / p) * Real.exp (-(-Real.log r) * ‖z‖) := by
  intro r
  set B : ℝ := p + 2 * (d : ℝ)
  have hB_pos : 0 < B := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    dsimp only [r, B]
    rw [div_lt_one hB_pos]
    linarith
  set M : ℕ := Finset.univ.sup (fun j : Fin d => (z j).natAbs)
  have hnorm_z : ‖z‖ = (M : ℝ) := by
    rw [Pi.norm_def]
    have hcast : ∀ j : Fin d, (‖z j‖₊ : NNReal) = ((z j).natAbs : NNReal) := by
      intro j
      ext
      simp [Int.norm_eq_abs]
    simp_rw [hcast]
    have hsup : Finset.univ.sup (fun j : Fin d => ((z j).natAbs : NNReal)) = (M : NNReal) := by
      simpa [M] using (Finset.comp_sup_eq_sup_comp (Finset.univ : Finset (Fin d))
        (f := fun j => (z j).natAbs) (g := fun n : ℕ => (n : NNReal))
        (fun a b => Nat.cast_max a b) Nat.cast_zero).symm
    rw [hsup]
    rfl
  let F : ℕ → (Fin d → ℝ) → ℂ := fun m k =>
    Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) * (Csum k / (B : ℂ)) ^ m /
      ((B * (2 * Real.pi) ^ d : ℝ) : ℂ)
  have hCsum_le : ∀ k : Fin d → ℝ, ‖Csum k‖ ≤ 2 * (d : ℝ) := by
    intro k
    rw [Csum_eq_two_cos, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum : |∑ j : Fin d, Real.cos (k j)| ≤ (d : ℝ) := by
      calc |∑ j : Fin d, Real.cos (k j)|
          ≤ ∑ j : Fin d, |Real.cos (k j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _
        _ = (d : ℝ) := by simp
    linarith
  have hw_le : ∀ k : Fin d → ℝ, ‖Csum k / (B : ℂ)‖ ≤ r := by
    intro k
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB_pos]
    exact div_le_div_of_nonneg_right (hCsum_le k) (le_of_lt hB_pos)
  have hF_norm_le : ∀ m k, ‖F m k‖ ≤ r ^ m / (B * (2 * Real.pi) ^ d) := by
    intro m k
    dsimp only [F]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < B * (2 * Real.pi) ^ d)]
    have hexp1 : ‖Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ))‖ = 1 := by
      have hre : (∑ j : Fin d, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) =
          ((∑ j : Fin d, k j * (z j : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hre, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, one_mul]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw_le k) m) (by positivity)
  have hF_int : ∀ m, IntegrableOn (F m) (box d) volume := by
    intro m
    refine ContinuousOn.integrableOn_compact (isCompact_box d) (Continuous.continuousOn ?_)
    have hc1 : Continuous (fun k : Fin d → ℝ =>
        Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (continuous_finset_sum _ fun j _ => (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const))
    have hc2 : Continuous (fun k : Fin d → ℝ => (Csum k / (B : ℂ)) ^ m) := by
      simp_rw [Csum_eq_two_cos]
      exact ((Complex.continuous_ofReal.comp (continuous_const.mul
        (continuous_finset_sum _ fun j _ => Real.continuous_cos.comp (continuous_apply j)))).div_const _).pow m
    exact (hc1.mul hc2).div_const _
  have hpointwise : ∀ k : Fin d → ℝ,
      Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) / ((gam k + p : ℝ) : ℂ) /
        (((2 * Real.pi) ^ d : ℝ) : ℂ) = ∑' m : ℕ, F m k := by
    intro k
    have hw_lt : ‖Csum k / (B : ℂ)‖ < 1 := lt_of_le_of_lt (hw_le k) hr_lt
    have hgeom := tsum_geometric_of_norm_lt_one hw_lt
    have h1sub : (1 : ℂ) - Csum k / (B : ℂ) = ((gam k + p : ℝ) : ℂ) / (B : ℂ) := by
      rw [Csum_eq_two_cos]
      have hBne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hB_pos)
      field_simp [hBne]
      have hgam_eq : gam k + p = B - 2 * ∑ j : Fin d, Real.cos (k j) := by
        dsimp only [gam, B]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        ring
      rw [hgam_eq]; push_cast; ring
    have hinv : ((gam k + p : ℝ) : ℂ)⁻¹ = (B : ℂ)⁻¹ * ∑' m : ℕ, (Csum k / (B : ℂ)) ^ m := by
      rw [hgeom, h1sub, inv_div]
      have hBne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hB_pos)
      field_simp [hBne]
    calc Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) / ((gam k + p : ℝ) : ℂ) /
          (((2 * Real.pi) ^ d : ℝ) : ℂ)
        = (Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) /
            ((B * (2 * Real.pi) ^ d : ℝ) : ℂ)) * ∑' m : ℕ, (Csum k / (B : ℂ)) ^ m := by
            rw [div_eq_mul_inv, div_eq_mul_inv, hinv]; push_cast; ring
      _ = ∑' m : ℕ, (Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) /
            ((B * (2 * Real.pi) ^ d : ℝ) : ℂ)) * (Csum k / (B : ℂ)) ^ m := by
            rw [tsum_mul_left]
      _ = ∑' m : ℕ, F m k := by
            congr 1; ext m; dsimp only [F]; ring
  have hnorm_int_le : ∀ m : ℕ, ∫ k in box d, ‖F m k‖ ≤ r ^ m / B := by
    intro m
    calc ∫ k in box d, ‖F m k‖
        ≤ ∫ _k in box d, (r ^ m / (B * (2 * Real.pi) ^ d)) := by
          refine setIntegral_mono_on (hF_int m).norm (integrableOn_const (by rw [volume_box]; exact ENNReal.ofReal_ne_top))
            (measurableSet_box d) fun k _ => hF_norm_le m k
      _ = (volume (box d)).toReal * (r ^ m / (B * (2 * Real.pi) ^ d)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ = (2 * Real.pi) ^ d * (r ^ m / (B * (2 * Real.pi) ^ d)) := by
          rw [volume_box, ENNReal.toReal_ofReal (by positivity)]
      _ = r ^ m / B := by
          have hpi : (2 * Real.pi) ^ d ≠ 0 := ne_of_gt (by positivity)
          field_simp [hpi]
  have hlintegral_sum_lt : (∑' m : ℕ, ∫⁻ k in box d, ‖F m k‖ₑ) ≠ ⊤ := by
    have hterm_le : ∀ m : ℕ, (∫⁻ k in box d, ‖F m k‖ₑ) ≤ ENNReal.ofReal (r ^ m / B) := by
      intro m
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hF_int m)]
      exact ENNReal.ofReal_le_ofReal (hnorm_int_le m)
    have hsum_le : (∑' m : ℕ, ∫⁻ k in box d, ‖F m k‖ₑ) ≤ ∑' m : ℕ, ENNReal.ofReal (r ^ m / B) :=
      ENNReal.tsum_le_tsum hterm_le
    have hgeom_r : Summable (fun m : ℕ => r ^ m / B) :=
      (summable_geometric_of_lt_one (le_of_lt hr_pos) hr_lt).div_const B
    have hfin : (∑' m : ℕ, ENNReal.ofReal (r ^ m / B)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hgeom_r]
      exact ENNReal.ofReal_lt_top
    exact ne_of_lt (lt_of_le_of_lt hsum_le hfin)
  have hG_tsum : G d p z = ∑' m : ℕ, ∫ k in box d, F m k := by
    dsimp only [G]
    simp_rw [hpointwise]
    exact integral_tsum (fun m => (hF_int m).aestronglyMeasurable) hlintegral_sum_lt
  have hvanish : ∀ m < M, (∫ k in box d, F m k) = 0 := by
    intro m hm
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
      exact ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin d => (z j).natAbs)
    have hF_rew : ∀ k, F m k =
        (Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) * (Csum k) ^ m) /
          (((B : ℂ) ^ m) * ((B * (2 * Real.pi) ^ d : ℝ) : ℂ)) := by
      intro k; dsimp only [F]; rw [div_pow]; ring
    simp_rw [hF_rew]
    rw [integral_div, integral_exp_mul_Csum_pow_eq_zero m z ⟨j₀, by omega⟩, zero_div]
  have hterm_norm : ∀ m : ℕ, ‖∫ k in box d, F m k‖ ≤ if m < M then 0 else r ^ m / B := by
    intro m
    split_ifs with hm
    · rw [hvanish m hm, norm_zero]
    · exact le_trans (norm_integral_le_integral_norm _) (hnorm_int_le m)
  have hsummable_rhs : Summable (fun m : ℕ => if m < M then (0 : ℝ) else r ^ m / B) := by
    refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_)
      ((summable_geometric_of_lt_one (le_of_lt hr_pos) hr_lt).div_const B)
    split_ifs <;> [positivity; exact le_rfl]
  have hsummable_norm : Summable (fun m : ℕ => ‖∫ k in box d, F m k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm hsummable_rhs
  have hsum_rhs : (∑' m : ℕ, if m < M then (0 : ℝ) else r ^ m / B) = (1 / p) * r ^ M := by
    rw [← Summable.sum_add_tsum_nat_add M hsummable_rhs]
    have hhead : (∑ m ∈ Finset.range M, if m < M then (0 : ℝ) else r ^ m / B) = 0 :=
      Finset.sum_eq_zero fun m hm => if_pos (Finset.mem_range.mp hm)
    rw [hhead, zero_add]
    have htail : (fun n : ℕ => if n + M < M then (0 : ℝ) else r ^ (n + M) / B) =
        fun n : ℕ => (r ^ M / B) * r ^ n := by
      ext n
      rw [if_neg (by omega), pow_add]; ring
    rw [htail, tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hr_pos) hr_lt]
    have h1r : 1 - r = p / B := by
      dsimp only [r, B]
      have hBne : p + 2 * (d : ℝ) ≠ 0 := ne_of_gt hB_pos
      field_simp [hBne]; ring
    rw [h1r]
    have hBne : B ≠ 0 := ne_of_gt hB_pos
    have hpne : p ≠ 0 := ne_of_gt hp
    field_simp [hBne, hpne]
  have hexp_eq : Real.exp (-(-Real.log r) * ‖z‖) = r ^ M := by
    rw [hnorm_z, neg_neg, ← Real.rpow_def_of_pos hr_pos, Real.rpow_natCast]
  rw [hG_tsum, hexp_eq, ← hsum_rhs]
  exact le_trans (norm_tsum_le_tsum_norm hsummable_norm)
    (Summable.tsum_le_tsum hterm_norm hsummable_norm hsummable_rhs)

private lemma main_proof :
    ∀ (d : ℕ) (p : ℝ), 0 < p → ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ x y : Fin d → ℤ,
        (G d p (x - y)).im = 0 ∧
        ‖G d p (x - y)‖ ≤ K * Real.exp (-α * ‖x - y‖) ∧
        ‖G d p (x - y)‖ ≤ K * Real.exp (α * ‖x - y‖) := by
  intro d p hp
  by_cases hd : d = 0
  · subst hd
    refine ⟨1 / p, 1, by positivity, zero_lt_one, fun x y => ?_⟩
    have hnorm0 : ‖x - y‖ = 0 := by
      have : x - y = 0 := Subsingleton.elim _ _
      rw [this, norm_zero]
    have hG0 : G 0 p (x - y) = ((1 / p : ℝ) : ℂ) := by
      have hbox : G 0 p (x - y) = ∫ _k in box 0, (((1 / p : ℝ) : ℂ)) := by
        dsimp only [G, box, gam]
        refine setIntegral_congr_fun (measurableSet_box 0) fun k _ => ?_
        simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Complex.exp_zero, zero_add,
          pow_zero, Complex.ofReal_one, div_one, Complex.ofReal_div]
      rw [hbox, setIntegral_const, Measure.real_def, volume_box 0]
      simp only [pow_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    refine ⟨by rw [hG0]; simp, ?_, ?_⟩
    · rw [hG0, hnorm0, mul_zero, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 / p)]
    · rw [hG0, hnorm0, mul_zero, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 / p)]
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    let r : ℝ := 2 * (d : ℝ) / (p + 2 * (d : ℝ))
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hr_pos : 0 < r := by positivity
    have hr_lt : r < 1 := by
      dsimp only [r]
      rw [div_lt_one (by positivity)]
      linarith
    have hα_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr_pos hr_lt)
    refine ⟨1 / p, -Real.log r, by positivity, hα_pos, fun x y => ?_⟩
    have hdecay := norm_G_le d hp hd1 (x - y)
    refine ⟨G_im_eq_zero d hp (x - y), hdecay, ?_⟩
    refine le_trans hdecay ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hnn : 0 ≤ -Real.log r * ‖x - y‖ := mul_nonneg (le_of_lt hα_pos) (norm_nonneg _)
    linarith

end MO365164Proof

theorem OMA.solution : type_of% @OMA.S_mo_365164.main :=
  MO365164Proof.main_proof
