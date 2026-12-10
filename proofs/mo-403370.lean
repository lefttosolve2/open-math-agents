import OMAStatements.S_mo_403370
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Disproof of attainment of maximum inscribed 3-ellipse perimeter in a triangle

For the obtuse isosceles triangle in `ℂ` with vertices `-1`, `1`, and `(1 / 10000) * I`,
inscribed filled three-focus ellipses with distinct foci and nonempty interior attain
perimeters arbitrarily close to `4` (sending two foci symmetrically to infinity to
approximate inscribed conic ellipses along the base), whereas every filled three-focus
ellipse contained in the triangle has perimeter strictly less than `4`.
-/

namespace MO403370

open Set MeasureTheory OMA.S_mo_403370

private noncomputable def h₀ : ℝ := 1 / 10000

private noncomputable def v₀ : Fin 3 → ℂ :=
  ![(-1 : ℂ), (1 : ℂ), (h₀ : ℂ) * Complex.I]

private noncomputable def T₀ : Set ℂ := triangle v₀

private lemma v₀_affineIndependent : AffineIndependent ℝ v₀ := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v₀ (0 : Fin 3)]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : g ⟨1, by omega⟩ • (v₀ 1 - v₀ 0) + g ⟨2, by omega⟩ • (v₀ 2 - v₀ 0) = 0 := by
    have h1 : (∑ j : {x : Fin 3 // x ≠ 0}, g j • (v₀ j -ᵥ v₀ 0)) =
        g ⟨1, by omega⟩ • (v₀ 1 - v₀ 0) + g ⟨2, by omega⟩ • (v₀ 2 - v₀ 0) := by
      simp only [vsub_eq_sub]
      rw [Finset.sum_eq_add ⟨1, by omega⟩ ⟨2, by omega⟩]
      · intro hb
        have : (1 : Fin 3) = 2 := congr_arg Subtype.val hb
        omega
      · rintro ⟨x, hx⟩ _ ⟨hne1, hne2⟩
        have hxv : x.val = 1 ∨ x.val = 2 := by
          have : x.val ≠ 0 := fun h => hx (Fin.ext h)
          omega
        rcases hxv with h | h
        · exact False.elim (hne1 (Subtype.ext (Fin.ext h)))
        · exact False.elim (hne2 (Subtype.ext (Fin.ext h)))
      · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rwa [h1] at hg
  have him := congr_arg Complex.im hsum
  have hre := congr_arg Complex.re hsum
  simp only [v₀, h₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, Complex.zero_im, Complex.zero_re] at him hre
  rcases i with ⟨iv, hiv⟩
  have hcases : iv = 1 ∨ iv = 2 := by
    have hne : iv.val ≠ 0 := fun h => hiv (Fin.ext h)
    rcases iv with ⟨v, hv⟩
    have : v = 1 ∨ v = 2 := by dsimp at hne; omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hcases with rfl | rfl
  · linarith
  · linarith

private lemma mem_T₀_iff (z : ℂ) :
    z ∈ T₀ ↔ 0 ≤ z.im ∧ h₀ * z.re + z.im ≤ h₀ ∧ -h₀ * z.re + z.im ≤ h₀ := by
  have hh : (0 : ℝ) < h₀ := by norm_num [h₀]
  constructor
  · intro hz
    let S : Set ℂ := {w : ℂ | 0 ≤ w.im ∧ h₀ * w.re + w.im ≤ h₀ ∧ -h₀ * w.re + w.im ≤ h₀}
    have hconv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_, ?_⟩
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
        nlinarith [hx.1, hy.1]
      · simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
        nlinarith [hx.2.1, hy.2.1]
      · simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
        nlinarith [hx.2.2, hy.2.2]
    have hsub : Set.range v₀ ⊆ S := by
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp [S, v₀, h₀]
    exact convexHull_min hsub hconv hz
  · rintro ⟨h1, h2, h3⟩
    have hrange : Set.range v₀ = (↑(Finset.univ.image v₀) : Set ℂ) := by
      simp
    change z ∈ convexHull ℝ (Set.range v₀)
    rw [convexHull_range_eq_exists_affineCombination]
    let w : Fin 3 → ℝ :=
      ![(h₀ - h₀ * z.re - z.im) / (2 * h₀),
        (h₀ + h₀ * z.re - z.im) / (2 * h₀),
        z.im / h₀]
    refine ⟨Finset.univ, w, ?_, ?_, ?_⟩
    · intro i _
      fin_cases i
      · exact div_nonneg (by linarith) (by positivity)
      · exact div_nonneg (by linarith) (by positivity)
      · exact div_nonneg h1 hh.le
    · simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      ring
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ (by
        simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp; ring)]
      apply Complex.ext
      · simp only [Fin.sum_univ_three, w, v₀, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.neg_re,
          Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        field_simp
        ring
      · simp only [Fin.sum_univ_three, w, v₀, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.neg_im,
          Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        field_simp
        ring

private lemma T₀_bounds {z : ℂ} (hz : z ∈ T₀) :
    -1 ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im ∧ z.im ≤ h₀ ∧ ‖z‖ ≤ 2 := by
  rw [mem_T₀_iff] at hz
  rcases hz with ⟨h1, h2, h3⟩
  have hre1 : -1 ≤ z.re := by norm_num [h₀] at h2 h3; linarith
  have hre2 : z.re ≤ 1 := by norm_num [h₀] at h2 h3; linarith
  have him2 : z.im ≤ h₀ := by norm_num [h₀] at h2 h3 ⊢; linarith
  refine ⟨hre1, hre2, h1, him2, ?_⟩
  have hnsq : ‖z‖ ^ 2 ≤ 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [h₀] at him2
    nlinarith
  nlinarith [norm_nonneg z]

private lemma integral_abs_cos_pi :
    (∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ|) = 2 := by
  have hci : IntervalIntegrable (fun θ => |Real.cos θ|) volume 0 (Real.pi / 2) :=
    (Real.continuous_cos.abs).intervalIntegrable _ _
  have hci2 : IntervalIntegrable (fun θ => |Real.cos θ|) volume (Real.pi / 2) Real.pi :=
    (Real.continuous_cos.abs).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hci hci2]
  have h1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le (by positivity)] at hθ
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
  have h2 : (∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ|) =
      ∫ θ in (Real.pi / 2)..Real.pi, -Real.cos θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hnp : Real.cos θ ≤ 0 := by
      have hsub : 0 ≤ Real.cos (Real.pi - θ) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
      rw [Real.cos_pi_sub] at hsub
      linarith
    exact abs_of_nonpos hnp
  rw [h1, h2]
  have hi1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ) =
      Real.sin (Real.pi / 2) - Real.sin 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable _ _)
  have hi2 : (∫ θ in (Real.pi / 2)..Real.pi, -Real.cos θ) =
      (-Real.sin Real.pi) - (-Real.sin (Real.pi / 2)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (Real.hasDerivAt_sin x).neg) (Real.continuous_cos.neg.intervalIntegrable _ _)
  rw [hi1, hi2, Real.sin_pi_div_two, Real.sin_zero, Real.sin_pi]
  ring

private lemma integral_sin_pi :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ) = 2 := by
  have hi : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ) =
      (-Real.cos Real.pi) - (-Real.cos 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => by simpa using (Real.hasDerivAt_cos x).neg)
      (Real.continuous_sin.intervalIntegrable _ _)
  rw [hi, Real.cos_pi, Real.cos_zero]
  ring

private lemma proj_bddAbove {E : Set ℂ} (hE : E ⊆ T₀) (θ : ℝ) :
    BddAbove (projection θ '' E) := by
  refine ⟨4, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hb := T₀_bounds (hE hz)
  have hc := Real.abs_cos_le_one θ
  have hs := Real.abs_sin_le_one θ
  rw [abs_le] at hc hs
  simp only [projection]
  have hh : h₀ ≤ 1 := by norm_num [h₀]
  nlinarith

private lemma proj_bddBelow {E : Set ℂ} (hE : E ⊆ T₀) (θ : ℝ) :
    BddBelow (projection θ '' E) := by
  refine ⟨-4, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hb := T₀_bounds (hE hz)
  have hc := Real.abs_cos_le_one θ
  have hs := Real.abs_sin_le_one θ
  rw [abs_le] at hc hs
  simp only [projection]
  have hh : h₀ ≤ 1 := by norm_num [h₀]
  nlinarith

private lemma width_continuous {E : Set ℂ} (hne : E.Nonempty) (hE : E ⊆ T₀) :
    Continuous (fun θ : ℝ => sSup (projection θ '' E) - sInf (projection θ '' E)) := by
  have hsup : Continuous (fun θ : ℝ => sSup (projection θ '' E)) := by
    rw [Metric.continuous_iff]
    intro θ ε hε
    refine ⟨ε / 4, by positivity, fun φ hφ => ?_⟩
    rw [Real.dist_eq] at hφ ⊢
    have hstep : ∀ a b : ℝ, |a - b| < ε / 4 →
        sSup (projection a '' E) ≤ sSup (projection b '' E) + 3 * (ε / 4) := by
      intro a b hab
      apply csSup_le (hne.image _)
      rintro _ ⟨z, hz, rfl⟩
      have hbnd := T₀_bounds (hE hz)
      have hcos : |Real.cos a - Real.cos b| ≤ |a - b| := by
        have hmvt : ∀ u v : ℝ, u < v → |Real.cos v - Real.cos u| ≤ v - u := by
          intro u v huv
          obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope Real.cos huv
            Real.continuous_cos.continuousOn
            (fun x _ => (Real.hasDerivAt_cos x).differentiableAt.differentiableWithinAt)
          rw [(Real.hasDerivAt_cos ξ).deriv] at hξ
          have hs : |Real.cos v - Real.cos u| / (v - u) ≤ 1 := by
            rw [← abs_of_pos (sub_pos.mpr huv), ← abs_div, ← hξ, abs_neg]
            exact Real.abs_sin_le_one ξ
          exact (div_le_one (sub_pos.mpr huv)).mp hs
        rcases lt_trichotomy a b with h | rfl | h
        · rw [abs_sub_comm, abs_sub_comm a b, abs_of_pos (sub_pos.mpr h)]; exact hmvt a b h
        · simp
        · rw [abs_of_pos (sub_pos.mpr h)]; exact hmvt b a h
      have hsin : |Real.sin a - Real.sin b| ≤ |a - b| := by
        have hmvt : ∀ u v : ℝ, u < v → |Real.sin v - Real.sin u| ≤ v - u := by
          intro u v huv
          obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope Real.sin huv
            Real.continuous_sin.continuousOn
            (fun x _ => (Real.hasDerivAt_sin x).differentiableAt.differentiableWithinAt)
          rw [(Real.hasDerivAt_sin ξ).deriv] at hξ
          have hs : |Real.sin v - Real.sin u| / (v - u) ≤ 1 := by
            rw [← abs_of_pos (sub_pos.mpr huv), ← abs_div, ← hξ]
            exact Real.abs_cos_le_one ξ
          exact (div_le_one (sub_pos.mpr huv)).mp hs
        rcases lt_trichotomy a b with h | rfl | h
        · rw [abs_sub_comm, abs_sub_comm a b, abs_of_pos (sub_pos.mpr h)]; exact hmvt a b h
        · simp
        · rw [abs_of_pos (sub_pos.mpr h)]; exact hmvt b a h
      have hdiff : projection a z - projection b z ≤ 3 * (ε / 4) := by
        have h1 : |projection a z - projection b z| ≤
            |z.re| * |Real.cos a - Real.cos b| + |z.im| * |Real.sin a - Real.sin b| := by
          have heq : projection a z - projection b z =
              z.re * (Real.cos a - Real.cos b) + z.im * (Real.sin a - Real.sin b) := by
            simp only [projection]; ring
          rw [heq]
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        have hzre : |z.re| ≤ 1 := abs_le.mpr ⟨hbnd.1, hbnd.2.1⟩
        have hzim : |z.im| ≤ 1 := abs_le.mpr ⟨by linarith [hbnd.2.2.1],
          by norm_num [h₀] at hbnd; linarith [hbnd.2.2.2.1]⟩
        have h2 : |projection a z - projection b z| ≤ 2 * |a - b| := by
          nlinarith [abs_nonneg (Real.cos a - Real.cos b), abs_nonneg (Real.sin a - Real.sin b)]
        linarith [(abs_le.mp h2).2]
      have hmem : projection b z ≤ sSup (projection b '' E) :=
        le_csSup (proj_bddAbove hE b) ⟨z, hz, rfl⟩
      linarith
    have h1 := hstep θ φ (by rwa [abs_sub_comm])
    have h2 := hstep φ θ hφ
    rw [abs_lt]
    constructor <;> linarith
  have hinf : Continuous (fun θ : ℝ => sInf (projection θ '' E)) := by
    have heq : (fun θ : ℝ => sInf (projection θ '' E)) =
        fun θ : ℝ => -sSup (projection (θ + Real.pi) '' E) := by
      ext θ
      have himg : sInf (projection θ '' E) = -sSup (projection (θ + Real.pi) '' E) := by
        apply le_antisymm
        · rw [le_neg]
          apply csSup_le (hne.image _)
          rintro _ ⟨z, hz, rfl⟩
          have hp : projection (θ + Real.pi) z = -projection θ z := by
            simp only [projection, Real.cos_add_pi, Real.sin_add_pi]; ring
          rw [hp, neg_le_neg_iff]
          exact csInf_le (proj_bddBelow hE θ) ⟨z, hz, rfl⟩
        · apply le_csInf (hne.image _)
          rintro _ ⟨z, hz, rfl⟩
          have hp : -projection θ z = projection (θ + Real.pi) z := by
            simp only [projection, Real.cos_add_pi, Real.sin_add_pi]; ring
          have hm : projection (θ + Real.pi) z ≤ sSup (projection (θ + Real.pi) '' E) :=
            le_csSup (proj_bddAbove hE (θ + Real.pi)) ⟨z, hz, rfl⟩
          linarith
      exact himg
    rw [heq]
    exact (hsup.comp (continuous_id.add continuous_const)).neg
  exact hsup.sub hinf

private lemma perimeter_le_box {E : Set ℂ} (hne : E.Nonempty) (hE : E ⊆ T₀) :
    perimeter E ≤
      2 * (sSup (Complex.re '' E) - sInf (Complex.re '' E)) +
      2 * sSup (Complex.im '' E) := by
  set xm := sInf (Complex.re '' E)
  set xp := sSup (Complex.re '' E)
  set yp := sSup (Complex.im '' E)
  have hre_above : BddAbove (Complex.re '' E) :=
    ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact (T₀_bounds (hE hz)).2.1⟩
  have hre_below : BddBelow (Complex.re '' E) :=
    ⟨-1, by rintro _ ⟨z, hz, rfl⟩; exact (T₀_bounds (hE hz)).1⟩
  have him_above : BddAbove (Complex.im '' E) :=
    ⟨h₀, by rintro _ ⟨z, hz, rfl⟩; exact (T₀_bounds (hE hz)).2.2.2.1⟩
  have hpw : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      sSup (projection θ '' E) - sInf (projection θ '' E) ≤
        (xp - xm) * |Real.cos θ| + yp * Real.sin θ := by
    intro θ hθ
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
    have hle1 : ∀ z ∈ E, ∀ w ∈ E,
        projection θ z - projection θ w ≤ (xp - xm) * |Real.cos θ| + yp * Real.sin θ := by
      intro z hz w hw
      have hzr1 : xm ≤ z.re := csInf_le hre_below ⟨z, hz, rfl⟩
      have hzr2 : z.re ≤ xp := le_csSup hre_above ⟨z, hz, rfl⟩
      have hwr1 : xm ≤ w.re := csInf_le hre_below ⟨w, hw, rfl⟩
      have hwr2 : w.re ≤ xp := le_csSup hre_above ⟨w, hw, rfl⟩
      have hzi : z.im ≤ yp := le_csSup him_above ⟨z, hz, rfl⟩
      have hwi : 0 ≤ w.im := (T₀_bounds (hE hw)).2.2.1
      have hterm1 : (z.re - w.re) * Real.cos θ ≤ (xp - xm) * |Real.cos θ| := by
        calc (z.re - w.re) * Real.cos θ
            ≤ |(z.re - w.re) * Real.cos θ| := le_abs_self _
          _ = |z.re - w.re| * |Real.cos θ| := abs_mul _ _
          _ ≤ (xp - xm) * |Real.cos θ| := by
              apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
              rw [abs_le]; constructor <;> linarith
      have hterm2 : (z.im - w.im) * Real.sin θ ≤ yp * Real.sin θ :=
        mul_le_mul_of_nonneg_right (by linarith) hsin
      simp only [projection]
      linarith
    have hsup_le : sSup (projection θ '' E) ≤
        sInf (projection θ '' E) + ((xp - xm) * |Real.cos θ| + yp * Real.sin θ) := by
      apply csSup_le (hne.image _)
      rintro _ ⟨z, hz, rfl⟩
      have hinf_ge : projection θ z - ((xp - xm) * |Real.cos θ| + yp * Real.sin θ) ≤
          sInf (projection θ '' E) := by
        apply le_csInf (hne.image _)
        rintro _ ⟨w, hw, rfl⟩
        linarith [hle1 z hz w hw]
      linarith
    linarith
  have hint1 : IntervalIntegrable
      (fun θ => sSup (projection θ '' E) - sInf (projection θ '' E)) volume 0 Real.pi :=
    (width_continuous hne hE).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun θ => (xp - xm) * |Real.cos θ| + yp * Real.sin θ) volume 0 Real.pi :=
    (((Real.continuous_cos.abs.const_mul _).add
      (Real.continuous_sin.const_mul _))).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le hint1 hint2 hpw
  have hrhs : (∫ θ in (0 : ℝ)..Real.pi, (xp - xm) * |Real.cos θ| + yp * Real.sin θ) =
      2 * (xp - xm) + 2 * yp := by
    rw [intervalIntegral.integral_add
      ((Real.continuous_cos.abs.const_mul _).intervalIntegrable _ _)
      ((Real.continuous_sin.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_abs_cos_pi, integral_sin_pi]
    ring
  change (∫ θ in (0 : ℝ)..Real.pi, sSup (projection θ '' E) - sInf (projection θ '' E)) ≤ _
  linarith

private lemma norm_sub_scale_ge (w u : ℂ) (hu : u.re ^ 2 + u.im ^ 2 = 1) (R : ℝ) :
    R - (w.re * u.re + w.im * u.im) ≤ ‖w - (R : ℂ) * u‖ := by
  by_cases hpos : R - (w.re * u.re + w.im * u.im) ≤ 0
  · exact hpos.trans (norm_nonneg _)
  · have hnn : 0 ≤ R - (w.re * u.re + w.im * u.im) := by linarith
    have hsq : (R - (w.re * u.re + w.im * u.im)) ^ 2 ≤ ‖w - (R : ℂ) * u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      have hlag : (w.re - (R * u.re - 0 * u.im)) * (w.re - (R * u.re - 0 * u.im)) +
          (w.im - (R * u.im + 0 * u.re)) * (w.im - (R * u.im + 0 * u.re)) -
          (R - (w.re * u.re + w.im * u.im)) ^ 2 =
          (w.re * u.im - w.im * u.re) ^ 2 +
          (u.re ^ 2 + u.im ^ 2 - 1) * (R ^ 2 - w.re ^ 2 - w.im ^ 2) := by ring
      have h0 : u.re ^ 2 + u.im ^ 2 - 1 = 0 := by linarith only [hu]
      rw [h0] at hlag
      linarith only [hlag, sq_nonneg (w.re * u.im - w.im * u.re)]
    nlinarith [norm_nonneg (w - (R : ℂ) * u)]

private lemma norm_sub_scale_le (w u : ℂ) (hu : u.re ^ 2 + u.im ^ 2 = 1)
    {R : ℝ} (hR : 6 ≤ R) (hw : ‖w‖ ≤ 3) :
    ‖w - (R : ℂ) * u‖ ≤ R - (w.re * u.re + w.im * u.im) + ‖w‖ ^ 2 / R := by
  have hRpos : 0 < R := by linarith
  have hwsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hcs : |w.re * u.re + w.im * u.im| ≤ ‖w‖ := by
    have h1 : (w.re * u.re + w.im * u.im) ^ 2 ≤ ‖w‖ ^ 2 := by
      have hlag : ‖w‖ ^ 2 - (w.re * u.re + w.im * u.im) ^ 2 =
          (w.re * u.im - w.im * u.re) ^ 2 := by
        rw [← hwsq]
        calc w.re ^ 2 + w.im ^ 2 - (w.re * u.re + w.im * u.im) ^ 2
            = (w.re ^ 2 + w.im ^ 2) * (u.re ^ 2 + u.im ^ 2) -
                (w.re * u.re + w.im * u.im) ^ 2 := by rw [hu, mul_one]
          _ = (w.re * u.im - w.im * u.re) ^ 2 := by ring
      linarith only [hlag, sq_nonneg (w.re * u.im - w.im * u.re)]
    exact abs_le_of_sq_le_sq h1 (norm_nonneg w)
  have hrhs_nn : 0 ≤ R - (w.re * u.re + w.im * u.im) + ‖w‖ ^ 2 / R := by
    have : 0 ≤ ‖w‖ ^ 2 / R := by positivity
    linarith [(abs_le.mp hcs).2]
  have hsq : ‖w - (R : ℂ) * u‖ ^ 2 ≤
      (R - (w.re * u.re + w.im * u.im) + ‖w‖ ^ 2 / R) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    set ip := w.re * u.re + w.im * u.im
    have hip1 : -‖w‖ ≤ ip := (abs_le.mp hcs).1
    have hip2 : ip ≤ ‖w‖ := (abs_le.mp hcs).2
    have hdiff : (R - ip + ‖w‖ ^ 2 / R) ^ 2 - (R ^ 2 - 2 * R * ip + ‖w‖ ^ 2) =
        ‖w‖ ^ 2 * (1 - 2 * ip / R) + ip ^ 2 + (‖w‖ ^ 2 / R) ^ 2 := by
      field_simp; ring
    have h2ip : 2 * ip / R ≤ 1 := by
      rw [div_le_one hRpos]; linarith
    have hexp : (w.re - (R * u.re - 0 * u.im)) * (w.re - (R * u.re - 0 * u.im)) +
        (w.im - (R * u.im + 0 * u.re)) * (w.im - (R * u.im + 0 * u.re)) =
        R ^ 2 - 2 * R * ip + ‖w‖ ^ 2 := by
      nlinarith [hu, hwsq]
    rw [hexp]
    have : 0 ≤ ‖w‖ ^ 2 * (1 - 2 * ip / R) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith [sq_nonneg ip, sq_nonneg (‖w‖ ^ 2 / R)]
  nlinarith [norm_nonneg (w - (R : ℂ) * u)]

private lemma exists_inscribed_perimeter_gt {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set ℂ, threeEllipse E ∧ E ⊆ T₀ ∧ 4 - δ < perimeter E := by
  set d := min δ 1
  have hd_pos : 0 < d := lt_min hδ zero_lt_one
  have hd_le1 : d ≤ 1 := min_le_right _ _
  have hd_leδ : d ≤ δ := min_le_left _ _
  set a := 1 - d / 8 with ha_def
  set η := h₀ * (d / 16) with hη_def
  have hh0_val : h₀ = 1 / 10000 := rfl
  have ha_pos : 0 < a := by linarith only [ha_def, hd_le1]
  have ha_gt : 3 / 4 < a := by linarith only [ha_def, hd_le1]
  have hη_pos : 0 < η := by rw [hη_def, hh0_val]; positivity
  have hη_lt_a : η < a := by
    have hη_val : η = d / 160000 := by rw [hη_def, hh0_val]; ring
    linarith only [ha_def, hη_val, hd_le1]
  set c := Real.sqrt (a ^ 2 - η ^ 2)
  have hc_sq : c ^ 2 = a ^ 2 - η ^ 2 := Real.sq_sqrt (by nlinarith only [hη_pos, hη_lt_a])
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith only [hη_pos, hη_lt_a])
  have hc_lt_a : c < a := by nlinarith only [hc_sq, hη_pos, ha_pos, hc_pos]
  set e := c / a
  have he_pos : 0 < e := div_pos hc_pos ha_pos
  have he_lt1 : e < 1 := (div_lt_one ha_pos).mpr hc_lt_a
  have hce : a * e = c := mul_div_cancel₀ c ha_pos.ne'
  set γ := e / 2 with hγ_def
  set σ := Real.sqrt (1 - γ ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by nlinarith only [hγ_def, he_pos, he_lt1])
  have hσ_sq : σ ^ 2 = 1 - γ ^ 2 := Real.sq_sqrt (by nlinarith only [hγ_def, he_pos, he_lt1])
  let u₁ : ℂ := ⟨γ, σ⟩
  let u₂ : ℂ := ⟨γ, -σ⟩
  have hu₁ : u₁.re ^ 2 + u₁.im ^ 2 = 1 := by simp only [u₁]; linarith only [hσ_sq]
  have hu₂ : u₂.re ^ 2 + u₂.im ^ 2 = 1 := by simp only [u₂, neg_sq]; linarith only [hσ_sq]
  let f₀ : ℂ := ⟨-c, η⟩
  set ε := min (d / 16) (a - c)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith only [hc_lt_a])
  have hε_le1 : ε ≤ d / 16 := min_le_left _ _
  have hε_le2 : ε ≤ a - c := min_le_right _ _
  set R := max 6 (20 / ((1 - e) * ε))
  have hR6 : 6 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith only [hR6]
  have hR_big : 20 / ((1 - e) * ε) ≤ R := le_max_right _ _
  let f : Fin 3 → ℂ := ![f₀, f₀ + (R : ℂ) * u₁, f₀ + (R : ℂ) * u₂]
  set r := 2 * R + a * (1 - e ^ 2) with hr_def
  have hp_pos : 0 < a * (1 - e ^ 2) := mul_pos ha_pos (by nlinarith only [he_pos, he_lt1])
  let E := focalBody f r
  have hRσ_pos : 0 < R * σ := mul_pos hR_pos hσ_pos
  have hinj : Function.Injective f := by
    intro i j hij
    have him := congr_arg Complex.im hij
    have hR0 : R ≠ 0 := hR_pos.ne'
    have hσ0 : σ ≠ 0 := hσ_pos.ne'
    fin_cases i <;> fin_cases j
    · rfl
    · dsimp only [f, f₀, u₁, u₂] at him; simp [hR0, hσ0] at him
    · dsimp only [f, f₀, u₁, u₂] at him; simp [hR0, hσ0] at him
    · dsimp only [f, f₀, u₁, u₂] at him; simp [hR0, hσ0] at him
    · rfl
    · dsimp only [f, f₀, u₁, u₂] at him; simp at him; linarith only [him, hRσ_pos]
    · dsimp only [f, f₀, u₁, u₂] at him; simp [hR0, hσ0] at him
    · dsimp only [f, f₀, u₁, u₂] at him; simp at him; linarith only [him, hRσ_pos]
    · rfl
  have hsub : E ⊆ T₀ := by
    intro z hz
    change ∑ i : Fin 3, dist z (f i) ≤ r at hz
    rw [Fin.sum_univ_three] at hz
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      dist_eq_norm] at hz
    have h1 : R - ((z - f₀).re * u₁.re + (z - f₀).im * u₁.im) ≤ ‖z - (f₀ + (R : ℂ) * u₁)‖ := by
      have : z - (f₀ + (R : ℂ) * u₁) = (z - f₀) - (R : ℂ) * u₁ := by ring
      rw [this]; exact norm_sub_scale_ge (z - f₀) u₁ hu₁ R
    have h2 : R - ((z - f₀).re * u₂.re + (z - f₀).im * u₂.im) ≤ ‖z - (f₀ + (R : ℂ) * u₂)‖ := by
      have : z - (f₀ + (R : ℂ) * u₂) = (z - f₀) - (R : ℂ) * u₂ := by ring
      rw [this]; exact norm_sub_scale_ge (z - f₀) u₂ hu₂ R
    have hsum_ip : (z - f₀).re * u₁.re + (z - f₀).im * u₁.im +
        ((z - f₀).re * u₂.re + (z - f₀).im * u₂.im) = e * (z.re + c) := by
      simp only [u₁, u₂, f₀, Complex.sub_re, Complex.sub_im, γ]; ring
    have hfoc : ‖z - f₀‖ ≤ a + e * z.re := by
      have : a * (1 - e ^ 2) + e * c = a := by
        have : e * c = a * e ^ 2 := by nlinarith [hce]
        linarith
      linarith
    have hnn : 0 ≤ a + e * z.re := (norm_nonneg _).trans hfoc
    have hsq : (z.re + c) ^ 2 + (z.im - η) ^ 2 ≤ (a + e * z.re) ^ 2 := by
      have hzf : ‖z - f₀‖ ^ 2 = (z.re + c) ^ 2 + (z.im - η) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [f₀, Complex.sub_re, Complex.sub_im]; ring
      nlinarith only [hfoc, hnn, hzf, norm_nonneg (z - f₀)]
    have hell : (1 - e ^ 2) * z.re ^ 2 + (z.im - η) ^ 2 ≤ η ^ 2 := by
      have hid : (a + e * z.re) ^ 2 - ((z.re + c) ^ 2 + (z.im - η) ^ 2) =
          a ^ 2 - c ^ 2 + 2 * (a * e - c) * z.re -
            ((1 - e ^ 2) * z.re ^ 2 + (z.im - η) ^ 2) := by ring
      rw [hce, sub_self, mul_zero, zero_mul, add_zero] at hid
      linarith only [hsq, hid, hc_sq]
    have hre_sq : z.re ^ 2 ≤ a ^ 2 := by
      have h1 : (1 - e ^ 2) * z.re ^ 2 ≤ η ^ 2 := by
        linarith only [hell, sq_nonneg (z.im - η)]
      have h2 : a ^ 2 * (1 - e ^ 2) = η ^ 2 := by
        have : a ^ 2 * (1 - e ^ 2) = a ^ 2 - (a * e) ^ 2 := by ring
        rw [this, hce]; linarith only [hc_sq]
      have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
      have heq : a ^ 2 * ((1 - e ^ 2) * z.re ^ 2) = z.re ^ 2 * η ^ 2 := by
        calc a ^ 2 * ((1 - e ^ 2) * z.re ^ 2) = z.re ^ 2 * (a ^ 2 * (1 - e ^ 2)) := by ring
          _ = z.re ^ 2 * η ^ 2 := by rw [h2]
      rw [heq] at hmul
      exact le_of_mul_le_mul_right (by linarith only [hmul]) (sq_pos_of_pos hη_pos)
    have hre_abs : |z.re| ≤ a := abs_le_of_sq_le_sq hre_sq ha_pos.le
    have him_abs : |z.im - η| ≤ η := by
      have hnn : 0 ≤ (1 - e ^ 2) * z.re ^ 2 :=
        mul_nonneg (by nlinarith only [he_pos, he_lt1]) (sq_nonneg z.re)
      exact abs_le_of_sq_le_sq (by linarith only [hell, hnn]) hη_pos.le
    rw [abs_le] at hre_abs him_abs
    rw [mem_T₀_iff]
    have hh : 0 < h₀ := by rw [hh0_val]; norm_num
    have haη : h₀ * a + 2 * η = h₀ := by rw [ha_def, hη_def]; ring
    refine ⟨by linarith only [him_abs.1], ?_, ?_⟩
    · have hm := mul_le_mul_of_nonneg_left hre_abs.2 hh.le
      linarith only [hm, him_abs.2, haη]
    · have hm := mul_le_mul_of_nonneg_left (neg_le_neg hre_abs.1) hh.le
      linarith only [hm, him_abs.2, haη, show h₀ * -z.re = -h₀ * z.re by ring]
  have hint : (interior E).Nonempty := by
    refine ⟨f₀, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hcont : Continuous (fun z : ℂ => ∑ i : Fin 3, dist z (f i)) :=
      continuous_finsetSum _ fun i _ => continuous_id.dist continuous_const
    have hval : (∑ i : Fin 3, dist f₀ (f i)) < r := by
      rw [Fin.sum_univ_three]
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        dist_self, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le]
      have hnu1 : ‖u₁‖ = 1 := by
        have h1 : ‖u₁‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; linarith only [hu₁]
        nlinarith only [h1, norm_nonneg u₁]
      have hnu2 : ‖u₂‖ = 1 := by
        have h1 : ‖u₂‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; linarith only [hu₂]
        nlinarith only [h1, norm_nonneg u₂]
      rw [hnu1, hnu2]; linarith only [hr_def, hp_pos]
    exact Filter.mem_of_superset ((isOpen_lt hcont continuous_const).mem_nhds hval)
      fun w hw => show ∑ i : Fin 3, dist w (f i) ≤ r from le_of_lt hw
  have hmem_seg : ∀ x : ℝ, (x = a - ε ∨ x = -a + ε) → (⟨x, η⟩ : ℂ) ∈ E := by
    intro x hx
    let z : ℂ := ⟨x, η⟩
    change ∑ i : Fin 3, dist z (f i) ≤ r
    rw [Fin.sum_univ_three]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dist_eq_norm]
    have hw_norm : ‖z - f₀‖ = |x + c| := by
      have : z - f₀ = ((x + c : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [z, f₀]
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    have hw3 : ‖z - f₀‖ ≤ 3 := by
      rw [hw_norm, abs_le]
      rcases hx with rfl | rfl <;> (constructor <;> linarith)
    have h1 : ‖z - (f₀ + (R : ℂ) * u₁)‖ ≤
        R - ((z - f₀).re * u₁.re + (z - f₀).im * u₁.im) + ‖z - f₀‖ ^ 2 / R := by
      have : z - (f₀ + (R : ℂ) * u₁) = (z - f₀) - (R : ℂ) * u₁ := by ring
      rw [this]; exact norm_sub_scale_le (z - f₀) u₁ hu₁ hR6 hw3
    have h2 : ‖z - (f₀ + (R : ℂ) * u₂)‖ ≤
        R - ((z - f₀).re * u₂.re + (z - f₀).im * u₂.im) + ‖z - f₀‖ ^ 2 / R := by
      have : z - (f₀ + (R : ℂ) * u₂) = (z - f₀) - (R : ℂ) * u₂ := by ring
      rw [this]; exact norm_sub_scale_le (z - f₀) u₂ hu₂ hR6 hw3
    have hsum_ip : (z - f₀).re * u₁.re + (z - f₀).im * u₁.im +
        ((z - f₀).re * u₂.re + (z - f₀).im * u₂.im) = e * (x + c) := by
      simp only [u₁, u₂, z, f₀, Complex.sub_re, Complex.sub_im, γ]; ring
    have herr : 2 * (‖z - f₀‖ ^ 2 / R) ≤ (1 - e) * ε := by
      have h18 : 2 * ‖z - f₀‖ ^ 2 ≤ 20 := by nlinarith only [hw3, norm_nonneg (z - f₀)]
      have hpe : 0 < (1 - e) * ε := mul_pos (by linarith only [he_lt1]) hε_pos
      have h20 : 20 ≤ R * ((1 - e) * ε) := (div_le_iff₀ hpe).mp hR_big
      rw [← mul_div_assoc, div_le_iff₀ hR_pos]
      linarith only [h18, h20, show (1 - e) * ε * R = R * ((1 - e) * ε) by ring]
    have haec : a * (1 - e ^ 2) + e * c = a := by
      have hec : e * c = a * e ^ 2 := by rw [← hce]; ring
      linarith only [hec]
    have hmain : |x + c| - e * x + (1 - e) * ε ≤ a := by
      rcases hx with rfl | rfl
      · rw [abs_of_nonneg (by linarith only [hε_le2, hc_pos])]
        linarith only [hce]
      · rw [abs_of_nonpos (by linarith only [hε_le2])]
        nlinarith only [hce, he_pos, hε_pos]
    linarith only [hw_norm, h1, h2, hsum_ip, herr, haec, hmain, hr_def]
  let zR : ℂ := ⟨a - ε, η⟩
  let zL : ℂ := ⟨-a + ε, η⟩
  have hzR : zR ∈ E := hmem_seg _ (Or.inl rfl)
  have hzL : zL ∈ E := hmem_seg _ (Or.inr rfl)
  have hne : E.Nonempty := ⟨zR, hzR⟩
  have hper : 4 - δ < perimeter E := by
    have hpw : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
        2 * (a - ε) * |Real.cos θ| ≤
          sSup (projection θ '' E) - sInf (projection θ '' E) := by
      intro θ _
      have hr1 : projection θ zR ≤ sSup (projection θ '' E) :=
        le_csSup (proj_bddAbove hsub θ) ⟨zR, hzR, rfl⟩
      have hr2 : sInf (projection θ '' E) ≤ projection θ zR :=
        csInf_le (proj_bddBelow hsub θ) ⟨zR, hzR, rfl⟩
      have hl1 : projection θ zL ≤ sSup (projection θ '' E) :=
        le_csSup (proj_bddAbove hsub θ) ⟨zL, hzL, rfl⟩
      have hl2 : sInf (projection θ '' E) ≤ projection θ zL :=
        csInf_le (proj_bddBelow hsub θ) ⟨zL, hzL, rfl⟩
      have hdiff : projection θ zR - projection θ zL = 2 * (a - ε) * Real.cos θ := by
        simp only [projection, zR, zL]; ring
      have habs : |projection θ zR - projection θ zL| ≤
          sSup (projection θ '' E) - sInf (projection θ '' E) := by
        rw [abs_le]; constructor <;> linarith
      have hpos_ae : 0 ≤ 2 * (a - ε) := by linarith
      rw [hdiff, abs_mul, abs_of_nonneg hpos_ae] at habs
      exact habs
    have hint1 : IntervalIntegrable (fun θ => 2 * (a - ε) * |Real.cos θ|) volume 0 Real.pi :=
      (Real.continuous_cos.abs.const_mul _).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun θ => sSup (projection θ '' E) - sInf (projection θ '' E)) volume 0 Real.pi :=
      (width_continuous hne hsub).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le hint1 hint2 hpw
    have hlhs : (∫ θ in (0 : ℝ)..Real.pi, 2 * (a - ε) * |Real.cos θ|) = 4 * (a - ε) := by
      rw [intervalIntegral.integral_const_mul, integral_abs_cos_pi]; ring
    change 4 - δ < ∫ θ in (0 : ℝ)..Real.pi, sSup (projection θ '' E) - sInf (projection θ '' E)
    linarith
  exact ⟨E, ⟨f, r, hinj, rfl, hint⟩, hsub, hper⟩

-- Normalized focal sum and single-focus midpoint bounds (Subcases 0 and 1)

private noncomputable def rdist (x y a b : ℝ) : ℝ :=
  Real.sqrt ((x - a) ^ 2 + (y - b) ^ 2)

private noncomputable def Gsum (a b : Fin 3 → ℝ) (x y : ℝ) : ℝ :=
  ∑ i : Fin 3, rdist x y (a i) (b i)

private lemma rdist_nonneg (x y a b : ℝ) : 0 ≤ rdist x y a b :=
  Real.sqrt_nonneg _

private lemma rdist_sq (x y a b : ℝ) :
    rdist x y a b ^ 2 = (x - a) ^ 2 + (y - b) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma rdist_eq_norm (x y a b : ℝ) :
    rdist x y a b = ‖(⟨x, y⟩ : ℂ) - ⟨a, b⟩‖ := by
  have h1 : (x - a) ^ 2 + (y - b) ^ 2 = ‖(⟨x, y⟩ : ℂ) - ⟨a, b⟩‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  simp only [rdist, h1, Real.sqrt_sq (norm_nonneg _)]

private lemma rdist_triangle (x₁ y₁ x₂ y₂ a b : ℝ) :
    |rdist x₁ y₁ a b - rdist x₂ y₂ a b| ≤ Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [rdist_eq_norm, rdist_eq_norm]
  have h : ‖(⟨x₁, y₁⟩ : ℂ) - ⟨x₂, y₂⟩‖ = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :=
    (rdist_eq_norm x₁ y₁ x₂ y₂).symm
  rw [← h]
  have hsub : ((⟨x₁, y₁⟩ : ℂ) - ⟨a, b⟩) - ((⟨x₂, y₂⟩ : ℂ) - ⟨a, b⟩) =
      (⟨x₁, y₁⟩ : ℂ) - ⟨x₂, y₂⟩ := by ring
  rw [← hsub]
  exact abs_norm_sub_norm_le _ _

private lemma rdist_lip_y (x y₁ y₂ a b : ℝ) :
    |rdist x y₁ a b - rdist x y₂ a b| ≤ |y₁ - y₂| := by
  refine (rdist_triangle x y₁ x y₂ a b).trans ?_
  simp [Real.sqrt_sq_eq_abs]

private lemma rdist_lip_x (x₁ x₂ y a b : ℝ) :
    |rdist x₁ y a b - rdist x₂ y a b| ≤ |x₁ - x₂| := by
  refine (rdist_triangle x₁ y x₂ y a b).trans ?_
  simp [Real.sqrt_sq_eq_abs]

private lemma rdist_mid_nonneg (x₁ y₁ x₂ y₂ a b : ℝ) :
    0 ≤ (rdist x₁ y₁ a b + rdist x₂ y₂ a b) / 2 -
      rdist ((x₁ + x₂) / 2) ((y₁ + y₂) / 2) a b := by
  rw [rdist_eq_norm, rdist_eq_norm, rdist_eq_norm]
  have heq : (⟨(x₁ + x₂) / 2, (y₁ + y₂) / 2⟩ : ℂ) - ⟨a, b⟩ =
      ((1 / 2 : ℝ) : ℂ) * ((⟨x₁, y₁⟩ : ℂ) - ⟨a, b⟩) +
      ((1 / 2 : ℝ) : ℂ) * ((⟨x₂, y₂⟩ : ℂ) - ⟨a, b⟩) := by
    apply Complex.ext <;> simp <;> ring
  rw [heq]
  have htri := norm_add_le
    (((1 / 2 : ℝ) : ℂ) * ((⟨x₁, y₁⟩ : ℂ) - ⟨a, b⟩))
    (((1 / 2 : ℝ) : ℂ) * ((⟨x₂, y₂⟩ : ℂ) - ⟨a, b⟩))
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
  linarith

private lemma single_focus_near {a b s : ℝ} (hs : 0 < s) (hs_ub : s ≤ 1 / 5000)
    (hD : (rdist (-1) 0 a b + rdist 1 0 a b) / 2 - rdist 0 0 a b ≤ 3 / 10000 * s) :
    let ρ := rdist 0 0 a b
    1 - 3 / 10000 * s ≤ ρ ∧
    b ^ 2 ≤ 1 / 1000 * s * ρ ^ 3 ∧
    (a ≤ 0 → ρ ≤ 100 / s → a ≤ -1 + 3 / 2500 * s) ∧
    (ρ ≤ 100 / s → |b| ≤ 1 / 3 * ρ ∧ 9 / 10 * ρ ≤ |a| ∧
      (a < 0 → 4 / 5 < (rdist 1 0 a b - rdist (-1) 0 a b) / 2) ∧
      (0 < a → (rdist 1 0 a b - rdist (-1) 0 a b) / 2 < -(4 / 5))) := by
  intro ρ
  have hρ_def : ρ = rdist 0 0 a b := rfl
  set ε := 3 / 10000 * s with hε_def
  set rm := rdist (-1) 0 a b
  set rp := rdist 1 0 a b
  have hε_pos : 0 < ε := by positivity
  have hε_ub : ε ≤ 6 / 100000000 := by linarith only [hε_def, hs_ub]
  have hrm_nn : 0 ≤ rm := rdist_nonneg _ _ _ _
  have hrp_nn : 0 ≤ rp := rdist_nonneg _ _ _ _
  have hρ_nn : 0 ≤ ρ := rdist_nonneg _ _ _ _
  have hrm_sq : rm ^ 2 = (a + 1) ^ 2 + b ^ 2 := by
    have h := rdist_sq (-1) 0 a b; change rm ^ 2 = _ at h; linarith only [h]
  have hrp_sq : rp ^ 2 = (a - 1) ^ 2 + b ^ 2 := by
    have h := rdist_sq 1 0 a b; change rp ^ 2 = _ at h; linarith only [h]
  have hρ_sq : ρ ^ 2 = a ^ 2 + b ^ 2 := by
    have h := rdist_sq 0 0 a b; change ρ ^ 2 = _ at h; linarith only [h]
  have hrm_ge : |a + 1| ≤ rm := abs_le_of_sq_le_sq (by nlinarith only [hrm_sq, sq_nonneg b]) hrm_nn
  have hrp_ge : |a - 1| ≤ rp := abs_le_of_sq_le_sq (by nlinarith only [hrp_sq, sq_nonneg b]) hrp_nn
  have hsum_ge2 : 2 ≤ rm + rp := by
    have h1 := (abs_le.mp hrm_ge).2
    have h2 := (abs_le.mp hrp_ge).1
    linarith only [h1, h2]
  have hD' : (rm + rp) / 2 - ρ ≤ ε := hD
  have hρ_ge : 1 - ε ≤ ρ := by linarith only [hsum_ge2, hD']
  have hρ_gt : 99 / 100 ≤ ρ := by linarith only [hρ_ge, hε_ub]
  have hprod_ub : rm * rp ≤ ρ ^ 2 - 1 + 4 * ε * ρ + 2 * ε ^ 2 := by
    have hsq : (rm + rp) ^ 2 ≤ (2 * ρ + 2 * ε) ^ 2 := by
      nlinarith only [hrm_nn, hrp_nn, hD']
    nlinarith only [hsq, hrm_sq, hrp_sq, hρ_sq]
  have hprod_id : (rm * rp) ^ 2 = (ρ ^ 2 - 1) ^ 2 + 4 * b ^ 2 := by
    rw [mul_pow, hrm_sq, hrp_sq, hρ_sq]; ring
  have hb_sq : b ^ 2 ≤ 1 / 1000 * s * ρ ^ 3 := by
    have hnn : 0 ≤ ρ ^ 2 - 1 + 4 * ε * ρ + 2 * ε ^ 2 :=
      le_trans (mul_nonneg hrm_nn hrp_nn) hprod_ub
    have hrmrp_nn : 0 ≤ rm * rp := mul_nonneg hrm_nn hrp_nn
    have hsq : (rm * rp) ^ 2 ≤ (ρ ^ 2 - 1 + 4 * ε * ρ + 2 * ε ^ 2) ^ 2 := by
      nlinarith only [hrmrp_nn, hprod_ub]
    set t := 4 * ε * ρ + 2 * ε ^ 2 with ht_def
    have h4b : 4 * b ^ 2 ≤ t * (2 * (ρ ^ 2 - 1) + t) := by
      nlinarith only [hsq, hprod_id, ht_def]
    have ht_ub : t ≤ 41 / 10 * ε * ρ := by nlinarith only [ht_def, hε_pos, hε_ub, hρ_gt]
    have h2_ub : 2 * (ρ ^ 2 - 1) + t ≤ 21 / 10 * ρ ^ 2 := by
      nlinarith only [ht_ub, hε_pos, hε_ub, hρ_gt]
    have hmul : t * (2 * (ρ ^ 2 - 1) + t) ≤ (41 / 10 * ε * ρ) * (21 / 10 * ρ ^ 2) := by
      have ht_nn : 0 ≤ t := by rw [ht_def]; positivity
      calc t * (2 * (ρ ^ 2 - 1) + t)
          ≤ t * (21 / 10 * ρ ^ 2) := mul_le_mul_of_nonneg_left h2_ub ht_nn
        _ ≤ (41 / 10 * ε * ρ) * (21 / 10 * ρ ^ 2) :=
            mul_le_mul_of_nonneg_right ht_ub (by positivity)
    have hcomb : 4 * b ^ 2 ≤ 861 / 100 * (3 / 10000) * (s * ρ ^ 3) := by
      have : (41 / 10 * ε * ρ) * (21 / 10 * ρ ^ 2) = 861 / 100 * (3 / 10000) * (s * ρ ^ 3) := by
        rw [hε_def]; ring
      linarith only [h4b, hmul, this]
    have hsρ3 : 0 ≤ s * ρ ^ 3 := by positivity
    linarith only [hcomb, hsρ3]
  have ha_le : a ≤ 0 → ρ ≤ 100 / s → a ≤ -1 + 3 / 2500 * s := by
    intro ha0 hρ_ub
    have hsρ : s * ρ ≤ 100 := (le_div_iff₀' hs).mp hρ_ub
    by_cases hρ2 : (11 / 10 : ℝ) ≤ ρ
    · have hb2 : b ^ 2 ≤ 1 / 10 * ρ ^ 2 := by
        have h1 : 1 / 1000 * s * ρ ^ 3 = 1 / 1000 * (s * ρ) * ρ ^ 2 := by ring
        have h2 : 1 / 1000 * (s * ρ) * ρ ^ 2 ≤ 1 / 10 * ρ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hsρ]) (sq_nonneg ρ)
        linarith only [hb_sq, h1, h2]
      have ha2 : (1 : ℝ) ≤ a ^ 2 := by nlinarith only [hρ_sq, hb2, hρ2]
      have : a ≤ -1 := by nlinarith only [ha2, ha0]
      linarith only [this, hs]
    · by_cases ha1 : a ≤ -1
      · linarith only [ha1, hs]
      · have hb_small : b ^ 2 ≤ 2 / 1000 * s := by
          have hρ3 : ρ ^ 3 ≤ 2 := by
            have hρ2s : ρ ^ 2 ≤ 121 / 100 := by nlinarith only [hρ2, hρ_nn]
            nlinarith only [hρ2s, hρ2, hρ_nn]
          have hm := mul_le_mul_of_nonneg_left hρ3 (by positivity : 0 ≤ 1 / 1000 * s)
          linarith only [hb_sq, hm, show 1 / 1000 * s * ρ ^ 3 = 1 / 1000 * s * ρ ^ 3 from rfl]
        have habs : |b| ≤ 5 * ε := by
          have h2b : 2 * |b| ≤ rm * rp := by
            have h1 : (2 * |b|) ^ 2 ≤ (rm * rp) ^ 2 := by
              rw [mul_pow, sq_abs, hprod_id]
              have := sq_nonneg (ρ ^ 2 - 1)
              linarith only [this]
            have hrmrp_nn : 0 ≤ rm * rp := mul_nonneg hrm_nn hrp_nn
            nlinarith only [h1, hrmrp_nn, abs_nonneg b]
          have hρ2_ub : ρ ^ 2 - 1 ≤ b ^ 2 := by nlinarith only [hρ_sq, ha1, ha0]
          have hb_lt1 : |b| ≤ 1 / 2 :=
            abs_le_of_sq_le_sq (by linarith only [hb_small, hs_ub]) (by norm_num)
          have hbs : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
          nlinarith only [h2b, hprod_ub, hρ2_ub, hb_lt1, hbs, abs_nonneg b, hρ2, hε_pos, hε_ub]
        have hb2 : b ^ 2 ≤ 25 * ε ^ 2 := by
          have hbs := sq_abs b
          nlinarith only [habs, hbs, abs_nonneg b]
        have hbig : (1 - 4 * ε) ^ 2 ≤ a ^ 2 := by
          nlinarith only [hρ_sq, hρ_ge, hb2, hε_pos, hε_ub]
        have habs_a : 1 - 4 * ε ≤ -a := by
          nlinarith only [hbig, ha0, hε_ub]
        linarith only [habs_a, hε_def]
  have hnear : ρ ≤ 100 / s → |b| ≤ 1 / 3 * ρ ∧ 9 / 10 * ρ ≤ |a| ∧
      (a < 0 → 4 / 5 < (rp - rm) / 2) ∧ (0 < a → (rp - rm) / 2 < -(4 / 5)) := by
    intro hρ_ub
    have hsρ : s * ρ ≤ 100 := (le_div_iff₀' hs).mp hρ_ub
    have hb2 : b ^ 2 ≤ 1 / 10 * ρ ^ 2 := by
      have h1 : 1 / 1000 * s * ρ ^ 3 = 1 / 1000 * (s * ρ) * ρ ^ 2 := by ring
      have h2 : 1 / 1000 * (s * ρ) * ρ ^ 2 ≤ 1 / 10 * ρ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hsρ]) (sq_nonneg ρ)
      linarith only [hb_sq, h1, h2]
    have hb_abs : |b| ≤ 1 / 3 * ρ :=
      abs_le_of_sq_le_sq (by nlinarith only [hb2]) (by positivity)
    have ha_abs : 9 / 10 * ρ ≤ |a| := by
      have h1 : (9 / 10 * ρ) ^ 2 ≤ |a| ^ 2 := by rw [sq_abs]; nlinarith only [hρ_sq, hb2]
      nlinarith only [h1, abs_nonneg a, hρ_nn]
    have hdiff_id : (rp - rm) * (rp + rm) = -4 * a := by linarith only [hrp_sq, hrm_sq]
    have hsum_pos : 0 < rp + rm := by linarith only [hsum_ge2]
    have hsum_ub : rp + rm ≤ 2 * ρ + 2 * ε := by linarith only [hD']
    refine ⟨hb_abs, ha_abs, ?_, ?_⟩
    · intro haneg
      have ha' : 9 / 10 * ρ ≤ -a := by rwa [abs_of_neg haneg] at ha_abs
      have h1 : 8 / 5 * (rp + rm) < -4 * a := by
        linarith only [ha', hsum_ub, hρ_gt, hε_ub]
      nlinarith only [h1, hdiff_id, hsum_pos]
    · intro hapos
      have ha' : 9 / 10 * ρ ≤ a := by rwa [abs_of_pos hapos] at ha_abs
      have h1 : 8 / 5 * (rp + rm) < 4 * a := by
        linarith only [ha', hsum_ub, hρ_gt, hε_ub]
      nlinarith only [h1, hdiff_id, hsum_pos]
  exact ⟨hρ_ge, hb_sq, ha_le, hnear⟩

private lemma kill_zero_or_one_far (a b : Fin 3 → ℝ) (r s : ℝ)
    (hs : 0 < s) (hs_ub : s ≤ 1 / 5000)
    (hDsum : ∑ i : Fin 3, ((rdist (-1) 0 (a i) (b i) + rdist 1 0 (a i) (b i)) / 2 -
      rdist 0 0 (a i) (b i)) ≤ 3 / 10000 * s)
    (hbal : |Gsum a b 1 0 - Gsum a b (-1) 0| ≤ 3 / 10000 * s)
    (hg0 : Gsum a b 0 0 ≤ r + 3 / 10000 * s)
    (hbot : r ≤ Gsum a b 0 (-s))
    (htop : r ≤ Gsum a b 0 (2 * s))
    (h0 : rdist 0 0 (a 0) (b 0) ≤ 100 / s)
    (h1 : rdist 0 0 (a 1) (b 1) ≤ 100 / s) : False := by
  have hDi : ∀ i : Fin 3,
      (rdist (-1) 0 (a i) (b i) + rdist 1 0 (a i) (b i)) / 2 -
        rdist 0 0 (a i) (b i) ≤ 3 / 10000 * s := by
    intro i
    have hnn : ∀ j : Fin 3,
        0 ≤ (rdist (-1) 0 (a j) (b j) + rdist 1 0 (a j) (b j)) / 2 -
          rdist 0 0 (a j) (b j) := by
      intro j
      have h := rdist_mid_nonneg (-1) 0 1 0 (a j) (b j)
      have hx1 : ((-1 : ℝ) + 1) / 2 = 0 := by norm_num
      have hy1 : ((0 : ℝ) + 0) / 2 = 0 := by norm_num
      rwa [hx1, hy1] at h
    rw [Fin.sum_univ_three] at hDsum
    have h0n := hnn 0; have h1n := hnn 1; have h2n := hnn 2
    fin_cases i
    · change (rdist (-1) 0 (a 0) (b 0) + rdist 1 0 (a 0) (b 0)) / 2 - rdist 0 0 (a 0) (b 0) ≤ _
      linarith only [hDsum, h1n, h2n]
    · change (rdist (-1) 0 (a 1) (b 1) + rdist 1 0 (a 1) (b 1)) / 2 - rdist 0 0 (a 1) (b 1) ≤ _
      linarith only [hDsum, h0n, h2n]
    · change (rdist (-1) 0 (a 2) (b 2) + rdist 1 0 (a 2) (b 2)) / 2 - rdist 0 0 (a 2) (b 2) ≤ _
      linarith only [hDsum, h0n, h1n]
  let δ : Fin 3 → ℝ := fun i => (rdist 1 0 (a i) (b i) - rdist (-1) 0 (a i) (b i)) / 2
  have hδ_le1 : ∀ i : Fin 3, |δ i| ≤ 1 := by
    intro i
    have := rdist_lip_x 1 (-1) 0 (a i) (b i)
    norm_num at this
    simp only [δ]
    rw [abs_le] at this ⊢
    constructor <;> linarith
  have hδ_near : ∀ i : Fin 3, rdist 0 0 (a i) (b i) ≤ 100 / s → 4 / 5 < |δ i| := by
    intro i hi
    rcases single_focus_near hs hs_ub (hDi i) with ⟨hρg, _, _, hnr⟩
    rcases hnr hi with ⟨_, ha_ge, hneg, hpos⟩
    have hane : a i ≠ 0 := by
      intro h0a
      rw [h0a, abs_zero] at ha_ge
      rw [h0a] at hρg
      linarith only [hρg, hs_ub, ha_ge]
    rcases lt_or_gt_of_ne hane with hlt | hgt
    · exact lt_of_lt_of_le (hneg hlt) (le_abs_self (δ i))
    · have hp : δ i < -(4 / 5) := hpos hgt
      rw [abs_of_neg (by linarith only [hp])]; linarith only [hp]
  have hδ_sum : |δ 0 + δ 1 + δ 2| ≤ 3 / 20000 * s := by
    have : Gsum a b 1 0 - Gsum a b (-1) 0 = 2 * (δ 0 + δ 1 + δ 2) := by
      simp only [Gsum, Fin.sum_univ_three, δ]; ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbal
    linarith
  have hδ0 : 4 / 5 < |δ 0| := hδ_near 0 h0
  have hδ1 : 4 / 5 < |δ 1| := hδ_near 1 h1
  by_cases h2 : rdist 0 0 (a 2) (b 2) ≤ 100 / s
  · have hδ2 : 4 / 5 < |δ 2| := hδ_near 2 h2
    have h01 := hδ_le1 0; have h11 := hδ_le1 1; have h21 := hδ_le1 2
    rw [abs_le] at h01 h11 h21 hδ_sum
    rcases lt_abs.mp hδ0 with _ | _ <;> rcases lt_abs.mp hδ1 with _ | _ <;>
      rcases lt_abs.mp hδ2 with _ | _ <;> linarith
  · have h2_gt : 100 / s < rdist 0 0 (a 2) (b 2) := lt_of_not_ge h2
    set ρ₂ := rdist 0 0 (a 2) (b 2)
    have hρ₂_big : 500000 < ρ₂ := by
      have : (500000 : ℝ) ≤ 100 / s := by rw [le_div_iff₀ hs]; linarith
      linarith
    have hδ2_small : |δ 2| ≤ 1 / 4 := by
      have h01 := hδ_le1 0; have h11 := hδ_le1 1; have h21 := hδ_le1 2
      rw [abs_le] at h01 h11 h21 hδ_sum ⊢
      rcases lt_abs.mp hδ0 with _ | _ <;> rcases lt_abs.mp hδ1 with _ | _ <;>
        (constructor <;> linarith)
    have ha2_ub : |a 2| ≤ 3 / 10 * ρ₂ := by
      have hrm_ub : rdist (-1) 0 (a 2) (b 2) ≤ ρ₂ + 1 := by
        have := (abs_le.mp (rdist_lip_x (-1) 0 0 (a 2) (b 2))).2; norm_num at this; linarith
      have hrp_ub : rdist 1 0 (a 2) (b 2) ≤ ρ₂ + 1 := by
        have := (abs_le.mp (rdist_lip_x 1 0 0 (a 2) (b 2))).2; norm_num at this; linarith
      have hid : (rdist 1 0 (a 2) (b 2) - rdist (-1) 0 (a 2) (b 2)) *
          (rdist 1 0 (a 2) (b 2) + rdist (-1) 0 (a 2) (b 2)) = -4 * a 2 := by
        have h1s := rdist_sq 1 0 (a 2) (b 2)
        have h2s := rdist_sq (-1) 0 (a 2) (b 2)
        linarith
      have h4a : 4 * |a 2| =
          2 * |δ 2| * (rdist 1 0 (a 2) (b 2) + rdist (-1) 0 (a 2) (b 2)) := by
        have habs := congr_arg abs hid
        have h4eq : |(-4 : ℝ)| = 4 := by norm_num
        rw [abs_mul, abs_mul, h4eq,
          abs_of_nonneg (add_nonneg (rdist_nonneg _ _ _ _) (rdist_nonneg _ _ _ _))] at habs
        have hd2eq : |rdist 1 0 (a 2) (b 2) - rdist (-1) 0 (a 2) (b 2)| = 2 * |δ 2| := by
          simp only [δ, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        rw [hd2eq] at habs
        exact habs.symm
      nlinarith only [h4a, hrm_ub, hrp_ub, hδ2_small, hρ₂_big, abs_nonneg (δ 2)]
    have hb2_lb : 9 / 10 * ρ₂ ≤ |b 2| := by
      have hρ2s : ρ₂ ^ 2 = a 2 ^ 2 + b 2 ^ 2 := by
        have h := rdist_sq 0 0 (a 2) (b 2); linarith only [h]
      have ha2s : a 2 ^ 2 ≤ (3 / 10 * ρ₂) ^ 2 := by
        rw [← sq_abs (a 2)]; nlinarith only [ha2_ub, abs_nonneg (a 2)]
      have h1 : (9 / 10 * ρ₂) ^ 2 ≤ |b 2| ^ 2 := by
        rw [sq_abs]; nlinarith only [hρ2s, ha2s]
      nlinarith only [h1, abs_nonneg (b 2), hρ₂_big]
    have hnear_step : ∀ i : Fin 3, rdist 0 0 (a i) (b i) ≤ 100 / s →
        ∀ t : ℝ, |t| ≤ 2 * s →
          rdist 0 t (a i) (b i) - rdist 0 0 (a i) (b i) ≤ 2 / 5 * |t| := by
      intro i hi t ht
      set ρ := rdist 0 0 (a i) (b i)
      rcases single_focus_near hs hs_ub (hDi i) with ⟨hρg, _, _, hnr⟩
      rcases hnr hi with ⟨hb_ub, _, _, _⟩
      change 1 - 3 / 10000 * s ≤ ρ at hρg
      change |b i| ≤ 1 / 3 * ρ at hb_ub
      set rt := rdist 0 t (a i) (b i)
      have hrt_nn : 0 ≤ rt := rdist_nonneg _ _ _ _
      have hid : (rt - ρ) * (rt + ρ) = t ^ 2 - 2 * b i * t := by
        have h1s := rdist_sq 0 t (a i) (b i)
        have h2s := rdist_sq 0 0 (a i) (b i)
        change rt ^ 2 = _ at h1s; change ρ ^ 2 = _ at h2s
        linarith only [h1s, h2s]
      have hbt : |b i * t| ≤ 1 / 3 * ρ * |t| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb_ub (abs_nonneg t)
      have hrt_ge : ρ - |t| ≤ rt := by
        have h := (abs_le.mp (rdist_lip_y 0 0 t (a i) (b i))).2
        rw [zero_sub, abs_neg] at h
        change ρ - rt ≤ |t| at h
        linarith only [h]
      have ht_ub : |t| ≤ 1 / 2500 := by linarith only [ht, hs_ub]
      have ht_sq : t ^ 2 ≤ 1 / 2500 * |t| := by
        rw [← sq_abs t]; nlinarith only [ht_ub, abs_nonneg t]
      have hρ_pos : 99 / 100 ≤ ρ := by linarith only [hρg, hs_ub]
      have hnum : t ^ 2 - 2 * b i * t ≤ 2 / 5 * |t| * (rt + ρ) := by
        have hbt2 : -(1 / 3 * (ρ * |t|)) ≤ b i * t := by
          have := (abs_le.mp hbt).1; linarith only [this]
        have hρt : 99 / 100 * |t| ≤ ρ * |t| := mul_le_mul_of_nonneg_right hρ_pos (abs_nonneg t)
        have ht2 : |t| * |t| ≤ 1 / 2500 * |t| := mul_le_mul_of_nonneg_right ht_ub (abs_nonneg t)
        have hrtt : ρ * |t| - |t| * |t| ≤ rt * |t| := by
          have := mul_le_mul_of_nonneg_right hrt_ge (abs_nonneg t)
          linarith only [this, show (ρ - |t|) * |t| = ρ * |t| - |t| * |t| by ring]
        have hrhs_eq : 2 / 5 * |t| * (rt + ρ) = 2 / 5 * (rt * |t|) + 2 / 5 * (ρ * |t|) := by ring
        rw [hrhs_eq]
        linarith only [ht_sq, hbt2, hρt, ht2, hrtt, abs_nonneg t]
      have hsp : 0 < rt + ρ := by linarith only [hrt_nn, hρ_pos]
      exact le_of_mul_le_mul_right (by linarith only [hid, hnum]) hsp
    by_cases hb2_sign : b 2 ≤ 0
    · have hb2' : 9 / 10 * ρ₂ ≤ -b 2 := by rwa [abs_of_nonpos hb2_sign] at hb2_lb
      set rt := rdist 0 (-s) (a 2) (b 2)
      have hrt_nn : 0 ≤ rt := rdist_nonneg _ _ _ _
      have hrt_ub : rt ≤ ρ₂ + s := by
        have h := (abs_le.mp (rdist_lip_y 0 (-s) 0 (a 2) (b 2))).2
        rw [sub_zero, abs_neg, abs_of_pos hs] at h
        linarith only [h]
      have hid : (rt - ρ₂) * (rt + ρ₂) = s ^ 2 + 2 * b 2 * s := by
        have h1s := rdist_sq 0 (-s) (a 2) (b 2)
        have h2s := rdist_sq 0 0 (a 2) (b 2)
        change rt ^ 2 = _ at h1s; change ρ₂ ^ 2 = _ at h2s
        linarith only [h1s, h2s]
      have hstep2 : rt - ρ₂ ≤ -(17 / 20) * s := by
        have hsp : 0 < rt + ρ₂ := by linarith only [hrt_nn, hρ₂_big]
        have hsρ2 : 100 < ρ₂ * s := (div_lt_iff₀ hs).mp h2_gt
        have hm : (rt - ρ₂) * (rt + ρ₂) ≤ -(17 / 20) * s * (rt + ρ₂) := by
          nlinarith only [hid, hb2', hrt_ub, hrt_nn, hs, hs_ub, hsρ2]
        exact le_of_mul_le_mul_right hm hsp
      have hs0 := hnear_step 0 h0 (-s) (by rw [abs_neg, abs_of_pos hs]; linarith only [hs])
      have hs1 := hnear_step 1 h1 (-s) (by rw [abs_neg, abs_of_pos hs]; linarith only [hs])
      rw [abs_neg, abs_of_pos hs] at hs0 hs1
      have htot : Gsum a b 0 (-s) - Gsum a b 0 0 ≤ -(1 / 20) * s := by
        simp only [Gsum, Fin.sum_univ_three]
        change (rdist 0 (-s) (a 0) (b 0) + rdist 0 (-s) (a 1) (b 1) + rt) -
          (rdist 0 0 (a 0) (b 0) + rdist 0 0 (a 1) (b 1) + ρ₂) ≤ _
        linarith only [hs0, hs1, hstep2]
      linarith only [htot, hg0, hbot, hs]
    · have hb2' : 9 / 10 * ρ₂ ≤ b 2 := by
        rw [abs_of_pos (lt_of_not_ge hb2_sign)] at hb2_lb; exact hb2_lb
      set rt := rdist 0 (2 * s) (a 2) (b 2)
      have hrt_nn : 0 ≤ rt := rdist_nonneg _ _ _ _
      have h2s_abs : |2 * s| = 2 * s := abs_of_pos (by positivity)
      have hrt_ub : rt ≤ ρ₂ + 2 * s := by
        have h := (abs_le.mp (rdist_lip_y 0 (2 * s) 0 (a 2) (b 2))).2
        rw [sub_zero, h2s_abs] at h
        linarith only [h]
      have hid : (rt - ρ₂) * (rt + ρ₂) = 4 * s ^ 2 - 4 * b 2 * s := by
        have h1s := rdist_sq 0 (2 * s) (a 2) (b 2)
        have h2s := rdist_sq 0 0 (a 2) (b 2)
        change rt ^ 2 = _ at h1s; change ρ₂ ^ 2 = _ at h2s
        linarith only [h1s, h2s]
      have hstep2 : rt - ρ₂ ≤ -(17 / 10) * s := by
        have hsp : 0 < rt + ρ₂ := by linarith only [hrt_nn, hρ₂_big]
        have hsρ2 : 100 < ρ₂ * s := (div_lt_iff₀ hs).mp h2_gt
        have hm : (rt - ρ₂) * (rt + ρ₂) ≤ -(17 / 10) * s * (rt + ρ₂) := by
          nlinarith only [hid, hb2', hrt_ub, hrt_nn, hs, hs_ub, hsρ2]
        exact le_of_mul_le_mul_right hm hsp
      have hs0 := hnear_step 0 h0 (2 * s) (by rw [h2s_abs])
      have hs1 := hnear_step 1 h1 (2 * s) (by rw [h2s_abs])
      rw [h2s_abs] at hs0 hs1
      have htot : Gsum a b 0 (2 * s) - Gsum a b 0 0 ≤ -(1 / 10) * s := by
        simp only [Gsum, Fin.sum_univ_three]
        change (rdist 0 (2 * s) (a 0) (b 0) + rdist 0 (2 * s) (a 1) (b 1) + rt) -
          (rdist 0 0 (a 0) (b 0) + rdist 0 0 (a 1) (b 1) + ρ₂) ≤ _
        linarith only [hs0, hs1, hstep2]
      linarith only [htot, hg0, htop, hs]

private lemma hasDerivAt_rdist_y {x y a b : ℝ} (h : rdist x y a b ≠ 0) :
    HasDerivAt (fun t => rdist x t a b) ((y - b) / rdist x y a b) y := by
  have hpos : (x - a) ^ 2 + (y - b) ^ 2 ≠ 0 := by
    intro h0; apply h; simp [rdist, h0]
  have hinner : HasDerivAt (fun t => (x - a) ^ 2 + (t - b) ^ 2) (2 * (y - b)) y := by
    have h1 : HasDerivAt (fun t => t - b) 1 y := (hasDerivAt_id y).sub_const b
    have h2 : HasDerivAt (fun t => (t - b) * (t - b))
        (1 * (y - b) + (y - b) * 1) y := h1.mul h1
    have h3 : HasDerivAt (fun t => (t - b) ^ 2) (2 * (y - b)) y := by
      have hfn : (fun t => (t - b) * (t - b)) = fun t => (t - b) ^ 2 := by ext t; ring
      have hd : 1 * (y - b) + (y - b) * 1 = 2 * (y - b) := by ring
      rwa [hfn, hd] at h2
    have h4 := h3.const_add ((x - a) ^ 2)
    exact h4
  have hsq : HasDerivAt (fun t => rdist x t a b)
      (2 * (y - b) / (2 * rdist x y a b)) y := hinner.sqrt hpos
  have hval : 2 * (y - b) / (2 * rdist x y a b) = (y - b) / rdist x y a b := by ring
  rwa [hval] at hsq

private lemma gsum_deriv_y_eq_zero {a b : Fin 3 → ℝ} {x y₀ : ℝ}
    (hmin : ∀ y : ℝ, Gsum a b x y₀ ≤ Gsum a b x y)
    (hnz : ∀ i : Fin 3, rdist x y₀ (a i) (b i) ≠ 0) :
    ∑ i : Fin 3, (y₀ - b i) / rdist x y₀ (a i) (b i) = 0 := by
  have hd : HasDerivAt (fun y => Gsum a b x y)
      (∑ i : Fin 3, (y₀ - b i) / rdist x y₀ (a i) (b i)) y₀ :=
    HasDerivAt.fun_sum fun i _ => hasDerivAt_rdist_y (hnz i)
  have hloc : IsLocalMin (fun y => Gsum a b x y) y₀ :=
    Filter.Eventually.of_forall hmin
  exact hloc.hasDerivAt_eq_zero hd

-- Lemma F1: far-focus vertical derivative expansion
private lemma far_psi_approx {a b x y : ℝ}
    (hρ : 1000 ≤ rdist 0 0 a b) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    let ρ := rdist 0 0 a b
    let c := a / ρ
    let σ := b / ρ
    |(y - b) / rdist x y a b - (-σ - c * σ * x / ρ + c ^ 2 * y / ρ)| ≤
      8 * (|σ| + |y|) / ρ ^ 2 ∧ rdist x y a b ≠ 0 := by
  intro ρ c σ
  have hρ_pos : 0 < ρ := by linarith
  have hρ_sq : a ^ 2 + b ^ 2 = ρ ^ 2 := by have := rdist_sq 0 0 a b; linarith
  have ha : a = ρ * c := by simp only [c]; field_simp
  have hb : b = ρ * σ := by simp only [σ]; field_simp
  have hcs : c ^ 2 + σ ^ 2 = 1 := by
    simp only [c, σ]; field_simp; linarith
  have hc_abs : |c| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg σ]) zero_le_one
  have hσ_abs : |σ| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg c]) zero_le_one
  set R := rdist x y a b
  set u := (c * x + σ * y) / ρ
  set q := (x ^ 2 + y ^ 2) / ρ ^ 2
  have hu_abs : |u| ≤ 2 / ρ := by
    rw [abs_div, abs_of_pos hρ_pos]
    apply div_le_div_of_nonneg_right _ hρ_pos.le
    have h1 : |c * x| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg x]
    have h2 : |σ * y| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg σ, abs_nonneg y]
    exact (abs_add_le _ _).trans (by linarith)
  have hq_nn : 0 ≤ q := by positivity
  have hq_ub : q ≤ 2 / ρ ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    have hy2 : y ^ 2 ≤ 1 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
    linarith
  set t := R / ρ
  have ht_nn : 0 ≤ t := div_nonneg (rdist_nonneg _ _ _ _) hρ_pos.le
  have ht_sq : t ^ 2 = 1 - 2 * u + q := by
    have hRs : R ^ 2 = (x - a) ^ 2 + (y - b) ^ 2 := rdist_sq x y a b
    have hnum : R ^ 2 = ρ ^ 2 - 2 * ρ * (c * x + σ * y) + (x ^ 2 + y ^ 2) := by
      rw [hRs, ha, hb]
      have : (ρ * c) ^ 2 + (ρ * σ) ^ 2 = ρ ^ 2 := by rw [← ha, ← hb, hρ_sq]
      linarith only [this]
    have htd : t = R / ρ := rfl
    have hud : u = (c * x + σ * y) / ρ := rfl
    have hqd : q = (x ^ 2 + y ^ 2) / ρ ^ 2 := rfl
    rw [htd, hud, hqd, div_pow, hnum]
    field_simp
  have hu_small : |u| ≤ 1 / 500 := by
    have h1 : 2 / ρ ≤ 1 / 500 := by rw [div_le_iff₀ hρ_pos]; linarith only [hρ]
    linarith only [hu_abs, h1]
  have ht_ge : 9 / 10 ≤ t := by
    have h1 : (9 / 10 : ℝ) ^ 2 ≤ t ^ 2 := by
      rw [ht_sq]; linarith only [(abs_le.mp hu_small).2, hq_nn]
    nlinarith only [h1, ht_nn]
  have hR_pos : 0 < R := by
    have ht_p : 0 < t := by linarith only [ht_ge]
    exact (div_pos_iff_of_pos_right hρ_pos).mp ht_p
  refine ⟨?_, hR_pos.ne'⟩
  have hu2_ub : u ^ 2 ≤ 4 / ρ ^ 2 := by
    have h1 : |u| ^ 2 ≤ (2 / ρ) ^ 2 := by nlinarith only [hu_abs, abs_nonneg u]
    rw [sq_abs] at h1; convert h1 using 1; ring
  have ht_diff : |t - (1 - u)| ≤ 3 / ρ ^ 2 := by
    have hid : (t - (1 - u)) * (t + (1 - u)) = q - u ^ 2 := by linarith only [ht_sq]
    have hsp : 9 / 5 ≤ t + (1 - u) := by linarith only [ht_ge, (abs_le.mp hu_small).2]
    have hq_sub : |q - u ^ 2| ≤ 4 / ρ ^ 2 := by
      have h24 : 2 / ρ ^ 2 ≤ 4 / ρ ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      rw [abs_le]
      exact ⟨by linarith only [hq_nn, hu2_ub], by linarith only [hq_ub, h24, sq_nonneg u]⟩
    have habs := congr_arg abs hid
    rw [abs_mul, abs_of_pos (by linarith only [hsp] : 0 < t + (1 - u))] at habs
    have h1 : |t - (1 - u)| * (9 / 5) ≤ 4 / ρ ^ 2 := by
      nlinarith only [habs, hsp, hq_sub, abs_nonneg (t - (1 - u))]
    have h4 : (4 : ℝ) / ρ ^ 2 ≤ 3 / ρ ^ 2 * (9 / 5) := by
      calc (4 : ℝ) / ρ ^ 2 ≤ (27 / 5) / ρ ^ 2 :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
        _ = 3 / ρ ^ 2 * (9 / 5) := by ring
    linarith only [h1, h4]
  have hinv_diff : |1 / t - (1 + u)| ≤ 8 / ρ ^ 2 := by
    have ht_pos : 0 < t := by linarith only [ht_ge]
    have heq : 1 / t - (1 + u) = (1 - t * (1 + u)) / t := by field_simp
    rw [heq, abs_div, abs_of_pos ht_pos]
    have hnum : |1 - t * (1 + u)| ≤ 71 / 10 / ρ ^ 2 := by
      have hid2 : 1 - t * (1 + u) = u ^ 2 - (t - (1 - u)) * (1 + u) := by ring
      rw [hid2]
      have h1u : |1 + u| ≤ 501 / 500 := by
        have g := abs_le.mp hu_small
        exact abs_le.mpr ⟨by linarith only [g.1], by linarith only [g.2]⟩
      have hprod : |(t - (1 - u)) * (1 + u)| ≤ 3 / ρ ^ 2 * (501 / 500) := by
        rw [abs_mul]
        exact mul_le_mul ht_diff h1u (abs_nonneg _) (by positivity)
      have htri : |u ^ 2 - (t - (1 - u)) * (1 + u)| ≤
          |u ^ 2| + |(t - (1 - u)) * (1 + u)| := abs_sub _ _
      rw [abs_of_nonneg (sq_nonneg u)] at htri
      have hc1 : 4 / ρ ^ 2 + 3 / ρ ^ 2 * (501 / 500) ≤ 71 / 10 / ρ ^ 2 := by
        calc 4 / ρ ^ 2 + 3 / ρ ^ 2 * (501 / 500)
            = (4 + 3 * (501 / 500)) / ρ ^ 2 := by ring
          _ ≤ (71 / 10) / ρ ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [htri, hu2_ub, hprod, hc1]
    rw [div_le_iff₀ ht_pos]
    have hc2 : 71 / 10 / ρ ^ 2 ≤ 8 / ρ ^ 2 * (9 / 10) := by
      calc (71 / 10 : ℝ) / ρ ^ 2 ≤ (72 / 10) / ρ ^ 2 :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
        _ = 8 / ρ ^ 2 * (9 / 10) := by ring
    have hc3 : 8 / ρ ^ 2 * (9 / 10) ≤ 8 / ρ ^ 2 * t :=
      mul_le_mul_of_nonneg_left ht_ge (by positivity)
    linarith only [hnum, hc2, hc3]
  have hmain_id : (y - b) / R - (-σ - c * σ * x / ρ + c ^ 2 * y / ρ) =
      (y / ρ - σ) * (1 / t - (1 + u)) + (y / ρ) * u := by
    have hc2 : c ^ 2 = 1 - σ ^ 2 := by linarith only [hcs]
    have htd : t = R / ρ := rfl
    have hud : u = (c * x + σ * y) / ρ := rfl
    rw [htd, hud, hb, hc2]
    field_simp
    ring
  rw [hmain_id]
  have htri := abs_add_le ((y / ρ - σ) * (1 / t - (1 + u))) (y / ρ * u)
  have hp1 : |(y / ρ - σ) * (1 / t - (1 + u))| ≤ (|σ| + |y| / ρ) * (8 / ρ ^ 2) := by
    rw [abs_mul]
    apply mul_le_mul _ hinv_diff (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_of_pos hρ_pos]; linarith only [abs_nonneg y, abs_nonneg σ]
  have hp2 : |y / ρ * u| ≤ 2 * |y| / ρ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos hρ_pos]
    calc |y| / ρ * |u| ≤ |y| / ρ * (2 / ρ) :=
          mul_le_mul_of_nonneg_left hu_abs (by positivity)
      _ = 2 * |y| / ρ ^ 2 := by ring
  have hcomb : (|σ| + |y| / ρ) * (8 / ρ ^ 2) + 2 * |y| / ρ ^ 2 ≤
      8 * (|σ| + |y|) / ρ ^ 2 := by
    have h1 : |y| / ρ ≤ |y| / 1000 := by
      rw [div_le_div_iff₀ hρ_pos (by norm_num : (0 : ℝ) < 1000)]
      nlinarith only [hρ, abs_nonneg y]
    have h2 : (|σ| + |y| / ρ) * (8 / ρ ^ 2) ≤ (|σ| + |y| / 1000) * (8 / ρ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity)
    have h3 : (|σ| + |y| / 1000) * (8 / ρ ^ 2) + 2 * |y| / ρ ^ 2 =
        (8 * |σ| + (2 + 8 / 1000) * |y|) / ρ ^ 2 := by ring
    have h4 : (8 * |σ| + (2 + 8 / 1000) * |y|) / ρ ^ 2 ≤ 8 * (|σ| + |y|) / ρ ^ 2 :=
      div_le_div_of_nonneg_right (by linarith only [abs_nonneg y]) (by positivity)
    linarith only [h2, h3, h4]
  linarith only [htri, hp1, hp2, hcomb]

-- Lemma F3: far-focus vertical increment expansion (via MVT on F1)
private lemma far_vert_inc {a b x y₁ y₂ s : ℝ}
    (hρ : 1000 ≤ rdist 0 0 a b) (hx : |x| ≤ 1)
    (hs : 0 < s) (hs_ub : s ≤ 1 / 5000)
    (hy₁ : |y₁| ≤ 2 * s) (hy₂ : |y₂| ≤ 2 * s) :
    let ρ := rdist 0 0 a b
    let c := a / ρ
    let σ := b / ρ
    |rdist x y₂ a b - rdist x y₁ a b -
      (y₂ - y₁) * (-σ - c * σ * x / ρ + c ^ 2 * ((y₁ + y₂) / 2) / ρ)| ≤
      8 * |y₂ - y₁| * (|σ| + 2 * s) / ρ ^ 2 := by
  intro ρ c σ
  by_cases heq : y₁ = y₂
  · subst heq; simp
  · let φ : ℝ → ℝ := fun t =>
      rdist x t a b - ((-σ - c * σ * x / ρ) * t + c ^ 2 / ρ * (t ^ 2 / 2))
    have hderiv : ∀ t : ℝ, |t| ≤ 2 * s →
        ∃ d : ℝ, HasDerivAt φ d t ∧ |d| ≤ 8 * (|σ| + 2 * s) / ρ ^ 2 := by
      intro t ht
      have ht1 : |t| ≤ 1 := by linarith
      rcases far_psi_approx hρ hx ht1 with ⟨happ, hnz⟩
      refine ⟨(t - b) / rdist x t a b - (-σ - c * σ * x / ρ + c ^ 2 * t / ρ), ?_, ?_⟩
      · have hd1 := hasDerivAt_rdist_y hnz
        have hd2 : HasDerivAt (fun u => (-σ - c * σ * x / ρ) * u) (-σ - c * σ * x / ρ) t := by
          simpa using (hasDerivAt_id t).const_mul (-σ - c * σ * x / ρ)
        have hd3 : HasDerivAt (fun u => c ^ 2 / ρ * (u ^ 2 / 2)) (c ^ 2 * t / ρ) t := by
          have hmul : HasDerivAt (fun u : ℝ => u * u) (1 * t + t * 1) t :=
            (hasDerivAt_id t).mul (hasDerivAt_id t)
          have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
            have hf : (fun u : ℝ => u * u) = fun u => u ^ 2 := by ext u; ring
            have hv : 1 * t + t * 1 = 2 * t := by ring
            rwa [hf, hv] at hmul
          have h4 := (hsq.div_const 2).const_mul (c ^ 2 / ρ)
          have hv2 : c ^ 2 / ρ * (2 * t / 2) = c ^ 2 * t / ρ := by ring
          rwa [hv2] at h4
        exact hd1.sub (hd2.add hd3)
      · refine happ.trans ?_
        apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hmvt : ∀ u v : ℝ, u < v → |u| ≤ 2 * s → |v| ≤ 2 * s →
        |φ v - φ u| ≤ (v - u) * (8 * (|σ| + 2 * s) / ρ ^ 2) := by
      intro u v huv hu hv
      have hsub : ∀ t ∈ Set.Icc u v, |t| ≤ 2 * s := by
        intro t ht
        rw [abs_le] at hu hv ⊢
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hcont : ContinuousOn φ (Set.Icc u v) := by
        intro t ht
        exact (hderiv t (hsub t ht)).choose_spec.1.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ φ (Set.Ioo u v) := by
        intro t ht
        exact (hderiv t (hsub t ⟨ht.1.le, ht.2.le⟩)).choose_spec.1.differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope φ huv hcont hdiff
      have hdξ : |(φ v - φ u) / (v - u)| ≤ 8 * (|σ| + 2 * s) / ρ ^ 2 := by
        rcases hderiv ξ (hsub ξ ⟨hξ.1.le, hξ.2.le⟩) with ⟨d, hd, hdb⟩
        rw [← hslope, hd.deriv]
        exact hdb
      have hvp : 0 < v - u := sub_pos.mpr huv
      rw [abs_div, abs_of_pos hvp, div_le_iff₀ hvp, mul_comm] at hdξ
      exact hdξ
    have hφ_bound : |φ y₂ - φ y₁| ≤ 8 * |y₂ - y₁| * (|σ| + 2 * s) / ρ ^ 2 := by
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have h := hmvt y₁ y₂ hlt hy₁ hy₂
        rw [abs_of_pos (sub_pos.mpr hlt)]
        convert h using 1; ring
      · have h := hmvt y₂ y₁ hgt hy₂ hy₁
        rw [abs_sub_comm (φ y₂) (φ y₁), abs_of_neg (sub_neg.mpr hgt)]
        convert h using 1; ring
    have hφ_eq : φ y₂ - φ y₁ = rdist x y₂ a b - rdist x y₁ a b -
        (y₂ - y₁) * (-σ - c * σ * x / ρ + c ^ 2 * ((y₁ + y₂) / 2) / ρ) := by
      simp only [φ]; ring
    rwa [← hφ_eq]

-- Lemma F2: far-focus midpoint defect lower bound
private lemma far_mid_defect {a b y₁ y₂ : ℝ}
    (hρ : 1000 ≤ rdist 0 0 a b)
    (hy₁0 : 0 ≤ y₁) (hy₁1 : y₁ ≤ 1) (hy₂0 : 0 ≤ y₂) (hy₂1 : y₂ ≤ 1) :
    let ρ := rdist 0 0 a b
    let σ := b / ρ
    2 / 5 * σ ^ 2 / ρ - |σ| * |y₂ - y₁| / ρ - (y₁ + y₂) ^ 2 / ρ ≤
      (rdist (-1) y₁ a b + rdist 1 y₂ a b) / 2 - rdist 0 ((y₁ + y₂) / 2) a b := by
  intro ρ σ
  have hρ_pos : 0 < ρ := by linarith
  set c := a / ρ
  have hρ_sq : a ^ 2 + b ^ 2 = ρ ^ 2 := by have := rdist_sq 0 0 a b; linarith
  have ha : a = ρ * c := by simp only [c]; field_simp
  have hb : b = ρ * σ := by simp only [σ]; field_simp
  have hcs : c ^ 2 + σ ^ 2 = 1 := by simp only [c, σ]; field_simp; linarith
  have hc_abs : |c| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg σ]) zero_le_one
  have hσ_abs : |σ| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg c]) zero_le_one
  have hdecomp : ∀ x y : ℝ, rdist x y a b ^ 2 =
      (ρ - (c * x + σ * y)) ^ 2 + (σ * x - c * y) ^ 2 := by
    intro x y
    rw [rdist_sq, ha, hb]
    have h1 : (c * x + σ * y) ^ 2 + (σ * x - c * y) ^ 2 = x ^ 2 + y ^ 2 := by
      calc (c * x + σ * y) ^ 2 + (σ * x - c * y) ^ 2
          = (c ^ 2 + σ ^ 2) * (x ^ 2 + y ^ 2) := by ring
        _ = x ^ 2 + y ^ 2 := by rw [hcs, one_mul]
    have h2 : (x - ρ * c) ^ 2 + (y - ρ * σ) ^ 2 =
        ρ ^ 2 * (c ^ 2 + σ ^ 2) - 2 * ρ * (c * x + σ * y) + (x ^ 2 + y ^ 2) := by ring
    rw [hcs, mul_one] at h2
    linarith only [h1, h2]
  have hlb : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      ρ - (c * x + σ * y) + 2 / 5 * (σ * x - c * y) ^ 2 / ρ ≤ rdist x y a b := by
    intro x y hx hy
    set p := c * x + σ * y
    set v := σ * x - c * y
    have hp : |p| ≤ 2 := by
      have h1 : |c * x| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg x]
      have h2 : |σ * y| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg σ, abs_nonneg y]
      exact (abs_add_le _ _).trans (by linarith)
    have hv : |v| ≤ 2 := by
      have h1 : |σ * x| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg σ, abs_nonneg x]
      have h2 : |c * y| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg y]
      exact (abs_sub _ _).trans (by linarith)
    have hv2 : v ^ 2 ≤ 4 := by rw [← sq_abs v]; nlinarith [abs_nonneg v]
    have hA_ub : ρ - p ≤ 1002 / 1000 * ρ := by linarith [(abs_le.mp hp).1]
    have hnn : 0 ≤ ρ - p + 2 / 5 * v ^ 2 / ρ := by
      have : 0 ≤ 2 / 5 * v ^ 2 / ρ := by positivity
      linarith [(abs_le.mp hp).2]
    have hsq : (ρ - p + 2 / 5 * v ^ 2 / ρ) ^ 2 ≤ rdist x y a b ^ 2 := by
      rw [hdecomp x y]
      have hcoef : 4 / 5 * (ρ - p) / ρ + 4 / 25 * v ^ 2 / ρ ^ 2 ≤ 1 := by
        have h1 : 4 / 5 * (ρ - p) / ρ ≤ 4 / 5 * (1002 / 1000) := by
          rw [div_le_iff₀ hρ_pos]; linarith
        have h2 : 4 / 25 * v ^ 2 / ρ ^ 2 ≤ 4 / 25 * 4 / 1000000 := by
          rw [div_le_iff₀ (by positivity : 0 < ρ ^ 2)]
          nlinarith
        linarith
      have hexp : (ρ - p + 2 / 5 * v ^ 2 / ρ) ^ 2 =
          (ρ - p) ^ 2 + v ^ 2 * (4 / 5 * (ρ - p) / ρ + 4 / 25 * v ^ 2 / ρ ^ 2) := by
        field_simp; ring
      rw [hexp]
      nlinarith [sq_nonneg v]
    exact le_of_sq_le_sq hsq (rdist_nonneg _ _ _ _)
  set ym := (y₁ + y₂) / 2 with hym_def
  have hub : rdist 0 ym a b ≤ ρ - σ * ym + (y₁ + y₂) ^ 2 / ρ := by
    have hp : |σ * ym| ≤ 1 := by
      rw [abs_mul]
      have hym1 : |ym| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [hym_def, hy₁0, hy₂0], by linarith only [hym_def, hy₁1, hy₂1]⟩
      nlinarith only [hσ_abs, hym1, abs_nonneg σ, abs_nonneg ym]
    have hnn : 0 ≤ ρ - σ * ym + (y₁ + y₂) ^ 2 / ρ := by
      have hq : 0 ≤ (y₁ + y₂) ^ 2 / ρ := by positivity
      linarith only [hρ, (abs_le.mp hp).2, hq]
    have hsq : rdist 0 ym a b ^ 2 ≤ (ρ - σ * ym + (y₁ + y₂) ^ 2 / ρ) ^ 2 := by
      rw [hdecomp 0 ym]
      simp only [mul_zero, zero_add, zero_sub, neg_sq]
      have h1 : c ^ 2 * ym ^ 2 ≤ (y₁ + y₂) ^ 2 / 4 := by
        have hc1 : c ^ 2 ≤ 1 := by nlinarith only [hcs, sq_nonneg σ]
        have hyms : ym ^ 2 = (y₁ + y₂) ^ 2 / 4 := by rw [hym_def]; ring
        rw [hyms]; nlinarith only [hc1, sq_nonneg (y₁ + y₂)]
      have h2 : (y₁ + y₂) ^ 2 ≤ 2 * (ρ - σ * ym) * ((y₁ + y₂) ^ 2 / ρ) := by
        have hA : ρ / 2 ≤ ρ - σ * ym := by linarith only [hρ, (abs_le.mp hp).2]
        calc (y₁ + y₂) ^ 2 = 2 * (ρ / 2) * ((y₁ + y₂) ^ 2 / ρ) := by field_simp
          _ ≤ 2 * (ρ - σ * ym) * ((y₁ + y₂) ^ 2 / ρ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity)
      nlinarith only [h1, h2, sq_nonneg ((y₁ + y₂) ^ 2 / ρ)]
    nlinarith only [hsq, hnn, rdist_nonneg 0 ym a b]
  have h1 := hlb (-1) y₁ (by norm_num) (abs_le.mpr ⟨by linarith only [hy₁0], hy₁1⟩)
  have h2 := hlb 1 y₂ (by norm_num) (abs_le.mpr ⟨by linarith only [hy₂0], hy₂1⟩)
  have hv_sum : 2 * σ ^ 2 - 2 * |σ| * |y₂ - y₁| ≤
      (σ * (-1) - c * y₁) ^ 2 + (σ * 1 - c * y₂) ^ 2 := by
    have hexp : (σ * (-1) - c * y₁) ^ 2 + (σ * 1 - c * y₂) ^ 2 =
        2 * σ ^ 2 + 2 * c * σ * (y₁ - y₂) + c ^ 2 * (y₁ ^ 2 + y₂ ^ 2) := by ring
    rw [hexp]
    have hprod : |c * σ * (y₁ - y₂)| ≤ |σ| * |y₂ - y₁| := by
      rw [abs_mul, abs_mul, abs_sub_comm y₁ y₂]
      calc |c| * |σ| * |y₂ - y₁| ≤ 1 * |σ| * |y₂ - y₁| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_abs (abs_nonneg σ))
              (abs_nonneg _)
        _ = |σ| * |y₂ - y₁| := by ring
    have hc2y : 0 ≤ c ^ 2 * (y₁ ^ 2 + y₂ ^ 2) := by positivity
    linarith only [(abs_le.mp hprod).1, hc2y]
  have hdiv : 2 / 5 * σ ^ 2 / ρ - 2 / 5 * |σ| * |y₂ - y₁| / ρ ≤
      (2 / 5 * (σ * (-1) - c * y₁) ^ 2 / ρ + 2 / 5 * (σ * 1 - c * y₂) ^ 2 / ρ) / 2 := by
    have hd : 2 / 5 * (2 * σ ^ 2 - 2 * |σ| * |y₂ - y₁|) / (2 * ρ) ≤
        2 / 5 * ((σ * (-1) - c * y₁) ^ 2 + (σ * 1 - c * y₂) ^ 2) / (2 * ρ) :=
      div_le_div_of_nonneg_right (by linarith only [hv_sum]) (by positivity)
    convert hd using 1 <;> ring
  have hsub_term : 2 / 5 * |σ| * |y₂ - y₁| / ρ ≤ |σ| * |y₂ - y₁| / ρ := by
    have hnn : 0 ≤ |σ| * |y₂ - y₁| := by positivity
    have hd := div_le_div_of_nonneg_right (by linarith only [hnn] :
      2 / 5 * |σ| * |y₂ - y₁| ≤ |σ| * |y₂ - y₁|) hρ_pos.le
    exact hd
  have hlin_cancel : (ρ - (c * (-1) + σ * y₁) + (ρ - (c * 1 + σ * y₂))) / 2 - (ρ - σ * ym) = 0 := by
    rw [hym_def]; ring
  linarith only [h1, h2, hub, hdiv, hsub_term, hlin_cancel]

-- Helper for Subcase 2B: refine E2 ≤ 5 * s * W ^ 2 from H ≤ 3 * s ^ 2 * W
private lemma three_far_E2_fine {ρ σ : Fin 3 → ℝ} {s : ℝ}
    (hs : 0 < s) (hρ_pos : ∀ i : Fin 3, 0 < ρ i)
    (hH_ub : (∑ i : Fin 3, σ i ^ 2 / ρ i) ≤ 3 * s ^ 2 * (∑ i : Fin 3, 1 / ρ i)) :
    (∑ i : Fin 3, (|σ i| + 2 * s) / ρ i ^ 2) ≤ 5 * s * (∑ i : Fin 3, 1 / ρ i) ^ 2 := by
  set W := ∑ i : Fin 3, 1 / ρ i with hW_def
  set H := ∑ i : Fin 3, σ i ^ 2 / ρ i with hH_def
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => one_div_pos.mpr (hρ_pos i)) Finset.univ_nonempty
  have hinv_le_W : ∀ i : Fin 3, 1 / ρ i ≤ W := by
    intro i
    have h0n : 0 ≤ 1 / ρ 0 := (one_div_pos.mpr (hρ_pos 0)).le
    have h1n : 0 ≤ 1 / ρ 1 := (one_div_pos.mpr (hρ_pos 1)).le
    have h2n : 0 ≤ 1 / ρ 2 := (one_div_pos.mpr (hρ_pos 2)).le
    have hW3 : W = 1 / ρ 0 + 1 / ρ 1 + 1 / ρ 2 := by rw [hW_def, Fin.sum_univ_three]
    fin_cases i
    · change 1 / ρ 0 ≤ W; linarith only [hW3, h1n, h2n]
    · change 1 / ρ 1 ≤ W; linarith only [hW3, h0n, h2n]
    · change 1 / ρ 2 ≤ W; linarith only [hW3, h0n, h1n]
  have hterm : ∀ i : Fin 3,
      |σ i| / ρ i ^ 2 ≤ W / (2 * s) * (σ i ^ 2 / ρ i) + s / (2 * W) * (1 / ρ i) ^ 3 := by
    intro i
    have hp := hρ_pos i
    have hsq : 0 ≤ (|σ i| * W * ρ i - s) ^ 2 := sq_nonneg _
    have hexp : W / (2 * s) * (σ i ^ 2 / ρ i) + s / (2 * W) * (1 / ρ i) ^ 3 -
        |σ i| / ρ i ^ 2 = (|σ i| * W * ρ i - s) ^ 2 / (2 * s * W * ρ i ^ 3) := by
      have hab : σ i ^ 2 = |σ i| ^ 2 := (sq_abs _).symm
      rw [hab]; field_simp; ring
    have hnn : 0 ≤ (|σ i| * W * ρ i - s) ^ 2 / (2 * s * W * ρ i ^ 3) := by positivity
    linarith only [hexp, hnn, hsq]
  have hsum_sq : ∑ i : Fin 3, (1 / ρ i) ^ 2 ≤ W ^ 2 := by
    rw [hW_def, Fin.sum_univ_three, Fin.sum_univ_three]
    nlinarith only [one_div_pos.mpr (hρ_pos 0), one_div_pos.mpr (hρ_pos 1),
      one_div_pos.mpr (hρ_pos 2)]
  have hsum_cu : ∑ i : Fin 3, (1 / ρ i) ^ 3 ≤ W ^ 3 := by
    calc ∑ i : Fin 3, (1 / ρ i) ^ 3 ≤ ∑ i : Fin 3, W * (1 / ρ i) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have he : (1 / ρ i) ^ 3 = (1 / ρ i) * (1 / ρ i) ^ 2 := by ring
            rw [he]; exact mul_le_mul_of_nonneg_right (hinv_le_W i) (sq_nonneg _)
      _ = W * ∑ i : Fin 3, (1 / ρ i) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ W * W ^ 2 := mul_le_mul_of_nonneg_left hsum_sq hW_pos.le
      _ = W ^ 3 := by ring
  have h1 : W / (2 * s) * H ≤ 3 / 2 * s * W ^ 2 := by
    calc W / (2 * s) * H ≤ W / (2 * s) * (3 * s ^ 2 * W) :=
          mul_le_mul_of_nonneg_left hH_ub (by positivity)
      _ = 3 / 2 * s * W ^ 2 := by field_simp
  have h2 : s / (2 * W) * ∑ i : Fin 3, (1 / ρ i) ^ 3 ≤ 1 / 2 * s * W ^ 2 := by
    calc s / (2 * W) * ∑ i : Fin 3, (1 / ρ i) ^ 3 ≤ s / (2 * W) * W ^ 3 :=
          mul_le_mul_of_nonneg_left hsum_cu (by positivity)
      _ = 1 / 2 * s * W ^ 2 := by field_simp
  have hsum1 : ∑ i : Fin 3, |σ i| / ρ i ^ 2 ≤
      W / (2 * s) * H + s / (2 * W) * ∑ i : Fin 3, (1 / ρ i) ^ 3 := by
    calc ∑ i : Fin 3, |σ i| / ρ i ^ 2
        ≤ ∑ i : Fin 3, (W / (2 * s) * (σ i ^ 2 / ρ i) +
            s / (2 * W) * (1 / ρ i) ^ 3) := Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by rw [hH_def, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; ring
  have hsplit : (∑ i : Fin 3, (|σ i| + 2 * s) / ρ i ^ 2) =
      (∑ i : Fin 3, |σ i| / ρ i ^ 2) + 2 * s * ∑ i : Fin 3, (1 / ρ i) ^ 2 := by
    simp only [Fin.sum_univ_three]; ring
  have h3 : 2 * s * ∑ i : Fin 3, (1 / ρ i) ^ 2 ≤ 2 * s * W ^ 2 :=
    mul_le_mul_of_nonneg_left hsum_sq (by positivity)
  have hsw2 : 0 ≤ s * W ^ 2 := by positivity
  linarith only [hsplit, hsum1, h1, h2, h3, hsw2]

-- Helper for Subcase 2B: coarse AM-GM bound s * E2 ≤ 1/200 * H + 3 * s^2 * W^2
private lemma three_far_E2_coarse {ρ σ : Fin 3 → ℝ} {s : ℝ}
    (hs : 0 < s) (hρ_pos : ∀ i : Fin 3, 0 < ρ i)
    (hinv_ub : ∀ i : Fin 3, 1 / ρ i ≤ s / 100) (hs_ub : s ≤ 1 / 5000) :
    s * (∑ i : Fin 3, (|σ i| + 2 * s) / ρ i ^ 2) ≤
      1 / 200 * (∑ i : Fin 3, σ i ^ 2 / ρ i) + 3 * s ^ 2 * (∑ i : Fin 3, 1 / ρ i) ^ 2 := by
  have hterm : ∀ i : Fin 3,
      s * ((|σ i| + 2 * s) / ρ i ^ 2) ≤
        1 / 200 * (σ i ^ 2 / ρ i) + 3 * s ^ 2 * (1 / ρ i) ^ 2 := by
    intro i
    have hp := hρ_pos i
    have ham : s * |σ i| ≤ 1 / 200 * σ i ^ 2 * ρ i + 50 * s ^ 2 / ρ i := by
      have hexp : 1 / 200 * σ i ^ 2 * ρ i + 50 * s ^ 2 / ρ i - s * |σ i| =
          (|σ i| * ρ i - 100 * s) ^ 2 / (200 * ρ i) := by
        have hab : σ i ^ 2 = |σ i| ^ 2 := (sq_abs _).symm
        rw [hab]; field_simp; ring
      have hnn : 0 ≤ (|σ i| * ρ i - 100 * s) ^ 2 / (200 * ρ i) := by positivity
      linarith only [hexp, hnn]
    have hd := div_le_div_of_nonneg_right ham (sq_nonneg (ρ i))
    have h1 : s * (|σ i| / ρ i ^ 2) ≤
        1 / 200 * (σ i ^ 2 / ρ i) + 50 * s ^ 2 * (1 / ρ i) ^ 3 := by
      have hl : s * (|σ i| / ρ i ^ 2) = s * |σ i| / ρ i ^ 2 := by ring
      have hr : 1 / 200 * (σ i ^ 2 / ρ i) + 50 * s ^ 2 * (1 / ρ i) ^ 3 =
          (1 / 200 * σ i ^ 2 * ρ i + 50 * s ^ 2 / ρ i) / ρ i ^ 2 := by field_simp
      rw [hl, hr]; exact hd
    have hcu : 50 * s ^ 2 * (1 / ρ i) ^ 3 ≤ s ^ 2 * (1 / ρ i) ^ 2 := by
      have hi : 50 * (1 / ρ i) ≤ 1 := by linarith only [hinv_ub i, hs_ub]
      have he : 50 * s ^ 2 * (1 / ρ i) ^ 3 = (50 * (1 / ρ i)) * (s ^ 2 * (1 / ρ i) ^ 2) := by ring
      rw [he]
      have := mul_le_mul_of_nonneg_right hi (mul_nonneg (sq_nonneg s) (sq_nonneg (1 / ρ i)))
      linarith only [this]
    have hsp : s * ((|σ i| + 2 * s) / ρ i ^ 2) =
        s * (|σ i| / ρ i ^ 2) + 2 * s ^ 2 * (1 / ρ i) ^ 2 := by ring
    linarith only [hsp, h1, hcu]
  have hsqW : ∑ i : Fin 3, (1 / ρ i) ^ 2 ≤ (∑ i : Fin 3, 1 / ρ i) ^ 2 := by
    simp only [Fin.sum_univ_three]
    nlinarith only [one_div_pos.mpr (hρ_pos 0), one_div_pos.mpr (hρ_pos 1),
      one_div_pos.mpr (hρ_pos 2)]
  calc s * (∑ i : Fin 3, (|σ i| + 2 * s) / ρ i ^ 2)
      = ∑ i : Fin 3, s * ((|σ i| + 2 * s) / ρ i ^ 2) := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin 3, (1 / 200 * (σ i ^ 2 / ρ i) + 3 * s ^ 2 * (1 / ρ i) ^ 2) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 1 / 200 * (∑ i : Fin 3, σ i ^ 2 / ρ i) + 3 * s ^ 2 * ∑ i : Fin 3, (1 / ρ i) ^ 2 := by
        simp only [Fin.sum_univ_three]; ring
    _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left hsqW
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg s))
        linarith only [hm]

private lemma three_far_mid_lb {a b : Fin 3 → ℝ} {s y₁ y₂ : ℝ}
    (hs_ub : s ≤ 1 / 5000)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hysum : y₁ + y₂ ≤ s / 10000)
    (hρ1000 : ∀ i : Fin 3, 1000 ≤ rdist 0 0 (a i) (b i)) :
    39 / 100 * (∑ i : Fin 3, (b i / rdist 0 0 (a i) (b i)) ^ 2 / rdist 0 0 (a i) (b i)) -
      s ^ 2 / 100 * (∑ i : Fin 3, 1 / rdist 0 0 (a i) (b i)) ≤
      (Gsum a b (-1) y₁ + Gsum a b 1 y₂) / 2 - Gsum a b 0 ((y₁ + y₂) / 2) := by
  have heq : (Gsum a b (-1) y₁ + Gsum a b 1 y₂) / 2 - Gsum a b 0 ((y₁ + y₂) / 2) =
      ∑ i : Fin 3, ((rdist (-1) y₁ (a i) (b i) + rdist 1 y₂ (a i) (b i)) / 2 -
        rdist 0 ((y₁ + y₂) / 2) (a i) (b i)) := by
    simp only [Gsum, Fin.sum_univ_three]; ring
  rw [heq]
  have hterm : ∀ i : Fin 3,
      39 / 100 * ((b i / rdist 0 0 (a i) (b i)) ^ 2 / rdist 0 0 (a i) (b i)) -
        s ^ 2 / 100 * (1 / rdist 0 0 (a i) (b i)) ≤
        (rdist (-1) y₁ (a i) (b i) + rdist 1 y₂ (a i) (b i)) / 2 -
          rdist 0 ((y₁ + y₂) / 2) (a i) (b i) := by
    intro i
    set ρi := rdist 0 0 (a i) (b i)
    set σi := b i / ρi
    have hρp : 0 < ρi := by linarith only [hρ1000 i]
    refine le_trans ?_ (far_mid_defect (hρ1000 i) hy₁ (by linarith only [hy₂, hysum, hs_ub])
      hy₂ (by linarith only [hy₁, hysum, hs_ub]))
    have hdiff : |y₂ - y₁| ≤ s / 10000 := abs_le.mpr
      ⟨by linarith only [hy₁, hy₂, hysum], by linarith only [hy₁, hy₂, hysum]⟩
    have ham : |σi| * |y₂ - y₁| ≤ 1 / 100 * σi ^ 2 + 25 * s ^ 2 / 100000000 := by
      have h1 := mul_le_mul_of_nonneg_left hdiff (abs_nonneg σi)
      have h2 : 0 ≤ (|σi| / 10 - 5 * s / 10000) ^ 2 := sq_nonneg _
      rw [← sq_abs σi]
      linarith only [h1, h2]
    have hsq_sum : (y₁ + y₂) ^ 2 ≤ s ^ 2 / 100000000 := by nlinarith only [hy₁, hy₂, hysum]
    have hnum : 39 / 100 * σi ^ 2 - s ^ 2 / 100 ≤
        2 / 5 * σi ^ 2 - |σi| * |y₂ - y₁| - (y₁ + y₂) ^ 2 := by
      linarith only [ham, hsq_sum, sq_nonneg s]
    have hd := div_le_div_of_nonneg_right hnum hρp.le
    convert hd using 1 <;> ring
  calc 39 / 100 * (∑ i : Fin 3, (b i / rdist 0 0 (a i) (b i)) ^ 2 / rdist 0 0 (a i) (b i)) -
        s ^ 2 / 100 * (∑ i : Fin 3, 1 / rdist 0 0 (a i) (b i))
      = ∑ i : Fin 3, (39 / 100 * ((b i / rdist 0 0 (a i) (b i)) ^ 2 / rdist 0 0 (a i) (b i)) -
          s ^ 2 / 100 * (1 / rdist 0 0 (a i) (b i))) := by
        simp only [Fin.sum_univ_three]; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i

private lemma three_far_bot_ub {a b : Fin 3 → ℝ} {s y₁ y₂ : ℝ}
    (hs : 0 < s) (hs_ub : s ≤ 1 / 5000)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hysum : y₁ + y₂ ≤ s / 10000)
    (hρ1000 : ∀ i : Fin 3, 1000 ≤ rdist 0 0 (a i) (b i))
    (hS_ub : |∑ i : Fin 3, b i / rdist 0 0 (a i) (b i)| ≤
      s / 10000 * (∑ i : Fin 3, 1 / rdist 0 0 (a i) (b i)) +
      8 * (∑ i : Fin 3, (|b i / rdist 0 0 (a i) (b i)| + 2 * s) / rdist 0 0 (a i) (b i) ^ 2)) :
    Gsum a b 0 (-s) - Gsum a b 0 ((y₁ + y₂) / 2) ≤
      7 / 10 * s ^ 2 * (∑ i : Fin 3, 1 / rdist 0 0 (a i) (b i)) +
      18 * s * (∑ i : Fin 3, (|b i / rdist 0 0 (a i) (b i)| + 2 * s) /
        rdist 0 0 (a i) (b i) ^ 2) := by
  let ρ : Fin 3 → ℝ := fun i => rdist 0 0 (a i) (b i)
  have hρ_pos : ∀ i : Fin 3, 0 < ρ i := fun i => by linarith only [hρ1000 i]
  let c : Fin 3 → ℝ := fun i => a i / ρ i
  let σ : Fin 3 → ℝ := fun i => b i / ρ i
  set W := ∑ i : Fin 3, 1 / ρ i
  set M := ∑ i : Fin 3, c i ^ 2 / ρ i
  set S := ∑ i : Fin 3, σ i
  set E2 := ∑ i : Fin 3, (|σ i| + 2 * s) / ρ i ^ 2
  set ym := (y₁ + y₂) / 2 with hym_def
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => one_div_pos.mpr (hρ_pos i)) Finset.univ_nonempty
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hρ_pos i).le
  have hM_le : M ≤ W := Finset.sum_le_sum fun i _ => by
    apply div_le_div_of_nonneg_right _ (hρ_pos i).le
    have hsq := rdist_sq 0 0 (a i) (b i); change ρ i ^ 2 = _ at hsq
    have hne := (hρ_pos i).ne'
    have hcs : c i ^ 2 + σ i ^ 2 = 1 := by simp only [c, σ]; field_simp; linarith only [hsq]
    nlinarith only [hcs, sq_nonneg (σ i)]
  have hE2_nn : 0 ≤ E2 := Finset.sum_nonneg fun i _ =>
    div_nonneg (add_nonneg (abs_nonneg _) (by positivity)) (sq_nonneg _)
  have hym_nn : 0 ≤ ym := by linarith only [hym_def, hy₁, hy₂]
  have hym_ub : ym ≤ s / 20000 := by linarith only [hym_def, hysum]
  have hym_2s : |ym| ≤ 2 * s := abs_le.mpr ⟨by linarith only [hym_nn, hs], by linarith only [hym_ub, hs]⟩
  have hms_2s : |-s| ≤ 2 * s := by rw [abs_neg, abs_of_pos hs]; linarith only [hs]
  have hdy : |-s - ym| = s + ym := by rw [abs_of_neg (by linarith only [hs, hym_nn])]; ring
  have hdy_ub : s + ym ≤ 11 / 10 * s := by linarith only [hym_ub, hs]
  have happ : |Gsum a b 0 (-s) - Gsum a b 0 ym -
      (-s - ym) * (-S + M * ((ym + -s) / 2))| ≤ 8 * (s + ym) * E2 := by
    have heq : Gsum a b 0 (-s) - Gsum a b 0 ym - (-s - ym) * (-S + M * ((ym + -s) / 2)) =
        ∑ i : Fin 3, (rdist 0 (-s) (a i) (b i) - rdist 0 ym (a i) (b i) -
          (-s - ym) * (-σ i - c i * σ i * 0 / ρ i + c i ^ 2 * ((ym + -s) / 2) / ρ i)) := by
      simp only [Gsum, S, M, Fin.sum_univ_three]; ring
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hrhs : 8 * (s + ym) * E2 = ∑ i : Fin 3, 8 * |-s - ym| * (|σ i| + 2 * s) / ρ i ^ 2 := by
      rw [hdy]; simp only [E2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrhs]
    exact Finset.sum_le_sum fun i _ =>
      far_vert_inc (hρ1000 i) (by norm_num : |(0 : ℝ)| ≤ 1) hs hs_ub hym_2s hms_2s
  have hlin : (-s - ym) * (-S + M * ((ym + -s) / 2)) ≤ (s + ym) * (|S| + 1 / 2 * s * W) := by
    have heq : (-s - ym) * (-S + M * ((ym + -s) / 2)) =
        (s + ym) * (S + M * ((s - ym) / 2)) := by ring
    rw [heq]
    apply mul_le_mul_of_nonneg_left _ (by linarith only [hs, hym_nn])
    have h1 : S ≤ |S| := le_abs_self S
    have h2 : M * ((s - ym) / 2) ≤ M * (s / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hym_nn]) hM_nn
    have h3 : M * (s / 2) ≤ W * (s / 2) :=
      mul_le_mul_of_nonneg_right hM_le (div_nonneg hs.le (by norm_num))
    linarith only [h1, h2, h3, show W * (s / 2) = 1 / 2 * s * W by ring]
  have hstep := (abs_le.mp happ).2
  have hst1 : Gsum a b 0 (-s) - Gsum a b 0 ym ≤ (s + ym) * (|S| + 1 / 2 * s * W + 8 * E2) := by
    linarith only [hstep, hlin, show (s + ym) * (|S| + 1 / 2 * s * W + 8 * E2) =
      (s + ym) * (|S| + 1 / 2 * s * W) + 8 * (s + ym) * E2 by ring]
  have hn1 : 0 ≤ |S| + 1 / 2 * s * W + 8 * E2 :=
    add_nonneg (add_nonneg (abs_nonneg S)
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hs.le) hW_pos.le))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hE2_nn)
  have hst2 := mul_le_mul hdy_ub (by linarith only [hS_ub] :
      |S| + 1 / 2 * s * W + 8 * E2 ≤ s / 10000 * W + 1 / 2 * s * W + 16 * E2)
    hn1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 10) hs.le)
  have hst2_eq : (11 / 10 * s) * (s / 10000 * W + 1 / 2 * s * W + 16 * E2) =
      55011 / 100000 * (s ^ 2 * W) + 88 / 5 * (s * E2) := by ring
  linarith only [hst1, hst2, hst2_eq, mul_nonneg (sq_nonneg s) hW_pos.le, mul_nonneg hs.le hE2_nn]

-- Subcase 2B: all three foci satisfy 100 / s < ρ i
private lemma kill_three_far (a b : Fin 3 → ℝ) (r s y₁ y₂ x₀ : ℝ)
    (hs : 0 < s) (hs_ub : s ≤ 1 / 5000)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hysum : y₁ + y₂ ≤ s / 10000)
    (hx₀ : |x₀| ≤ 1)
    (hp₁ : Gsum a b (-1) y₁ ≤ r) (hp₂ : Gsum a b 1 y₂ ≤ r) (hq : Gsum a b x₀ s ≤ r)
    (hmin₁ : ∀ y : ℝ, r ≤ Gsum a b (-1) y)
    (hmin₂ : ∀ y : ℝ, r ≤ Gsum a b 1 y)
    (hbot : r ≤ Gsum a b 0 (-s))
    (hq0 : r ≤ Gsum a b x₀ 0)
    (hfar : ∀ i : Fin 3, 100 / s < rdist 0 0 (a i) (b i)) : False := by
  let ρ : Fin 3 → ℝ := fun i => rdist 0 0 (a i) (b i)
  have hρ1000 : ∀ i : Fin 3, 1000 ≤ ρ i := by
    intro i
    have : (500000 : ℝ) ≤ 100 / s := by rw [le_div_iff₀ hs]; linarith
    linarith [hfar i]
  have hρ_pos : ∀ i : Fin 3, 0 < ρ i := fun i => by linarith [hρ1000 i]
  have hinv_ub : ∀ i : Fin 3, 1 / ρ i ≤ s / 100 := by
    intro i
    rw [div_le_div_iff₀ (hρ_pos i) (by norm_num : (0 : ℝ) < 100)]
    have := (div_lt_iff₀ hs).mp (hfar i)
    linarith
  let c : Fin 3 → ℝ := fun i => a i / ρ i
  let σ : Fin 3 → ℝ := fun i => b i / ρ i
  have hcs : ∀ i : Fin 3, c i ^ 2 + σ i ^ 2 = 1 := by
    intro i
    have hsq : a i ^ 2 + b i ^ 2 = ρ i ^ 2 := by
      have h := rdist_sq 0 0 (a i) (b i); change ρ i ^ 2 = _ at h; linarith only [h]
    have hne : ρ i ≠ 0 := (hρ_pos i).ne'
    simp only [c, σ]; field_simp; exact hsq
  set W := ∑ i : Fin 3, 1 / ρ i with hW_def
  set H := ∑ i : Fin 3, σ i ^ 2 / ρ i with hH_def
  set M := ∑ i : Fin 3, c i ^ 2 / ρ i with hM_def
  set S := ∑ i : Fin 3, σ i with hS_def
  set K := ∑ i : Fin 3, -(c i * σ i / ρ i) with hK_def
  set E2 := ∑ i : Fin 3, (|σ i| + 2 * s) / ρ i ^ 2 with hE2_def
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => one_div_pos.mpr (hρ_pos i)) Finset.univ_nonempty
  have hW_ub : W ≤ 3 / 100 * s := by
    rw [hW_def, Fin.sum_univ_three]
    linarith [hinv_ub 0, hinv_ub 1, hinv_ub 2]
  have hinv_le_W : ∀ i : Fin 3, 1 / ρ i ≤ W := by
    intro i
    have h0n : 0 ≤ 1 / ρ 0 := (one_div_pos.mpr (hρ_pos 0)).le
    have h1n : 0 ≤ 1 / ρ 1 := (one_div_pos.mpr (hρ_pos 1)).le
    have h2n : 0 ≤ 1 / ρ 2 := (one_div_pos.mpr (hρ_pos 2)).le
    have hW3 : W = 1 / ρ 0 + 1 / ρ 1 + 1 / ρ 2 := by rw [hW_def, Fin.sum_univ_three]
    fin_cases i
    · change 1 / ρ 0 ≤ W; linarith only [hW3, h1n, h2n]
    · change 1 / ρ 1 ≤ W; linarith only [hW3, h0n, h2n]
    · change 1 / ρ 2 ≤ W; linarith only [hW3, h0n, h1n]
  have hHM : H + M = W := by
    simp only [H, M, W, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_div, add_comm, hcs i]
  have hH_nn : 0 ≤ H := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hρ_pos i).le
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hρ_pos i).le
  have hM_le : M ≤ W := by linarith only [hHM, hH_nn]
  have hE2_nn : 0 ≤ E2 := Finset.sum_nonneg fun i _ =>
    div_nonneg (add_nonneg (abs_nonneg _) (by positivity)) (sq_nonneg _)
  have hy₁_2s : |y₁| ≤ 2 * s := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy₂_2s : |y₂| ≤ 2 * s := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy₁_1 : |y₁| ≤ 1 := by linarith
  have hy₂_1 : |y₂| ≤ 1 := by linarith
  -- Endpoint vertical derivative = 0 at (-1, y₁) and (1, y₂)
  have hd₁ : |-S - K + M * y₁| ≤ 8 * E2 := by
    have h0 := gsum_deriv_y_eq_zero (fun y => hp₁.trans (hmin₁ y))
      (fun i => (far_psi_approx (hρ1000 i) (by norm_num) hy₁_1).2)
    have heq : -S - K + M * y₁ =
        -(∑ i : Fin 3, ((y₁ - b i) / rdist (-1) y₁ (a i) (b i) -
          (-σ i - c i * σ i * (-1) / ρ i + c i ^ 2 * y₁ / ρ i))) := by
      rw [Finset.sum_sub_distrib, h0, zero_sub, neg_neg]
      simp only [S, K, M, Fin.sum_univ_three]; ring
    rw [heq, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum : ∑ i : Fin 3, 8 * (|σ i| + 2 * s) / ρ i ^ 2 = 8 * E2 := by
      simp only [E2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [← hsum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (far_psi_approx (hρ1000 i) (by norm_num) hy₁_1).1.trans ?_
    apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hd₂ : |-S + K + M * y₂| ≤ 8 * E2 := by
    have h0 := gsum_deriv_y_eq_zero (fun y => hp₂.trans (hmin₂ y))
      (fun i => (far_psi_approx (hρ1000 i) (by norm_num) hy₂_1).2)
    have heq : -S + K + M * y₂ =
        -(∑ i : Fin 3, ((y₂ - b i) / rdist 1 y₂ (a i) (b i) -
          (-σ i - c i * σ i * 1 / ρ i + c i ^ 2 * y₂ / ρ i))) := by
      rw [Finset.sum_sub_distrib, h0, zero_sub, neg_neg]
      simp only [S, K, M, Fin.sum_univ_three]; ring
    rw [heq, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum : ∑ i : Fin 3, 8 * (|σ i| + 2 * s) / ρ i ^ 2 = 8 * E2 := by
      simp only [E2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [← hsum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (far_psi_approx (hρ1000 i) (by norm_num) hy₂_1).1.trans ?_
    apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hMy1 : M * y₁ ≤ s / 10000 * W := by nlinarith
  have hMy2 : M * y₂ ≤ s / 10000 * W := by nlinarith
  have hS_ub : |S| ≤ s / 10000 * W + 8 * E2 := by
    rw [abs_le] at hd₁ hd₂ ⊢; constructor <;> nlinarith
  have hK_ub : |K| ≤ s / 10000 * W + 8 * E2 := by
    rw [abs_le] at hd₁ hd₂ ⊢; constructor <;> nlinarith
  -- Midpoint vs bottom (0, -s) gives H ≤ 3 * s ^ 2 * W
  set ym := (y₁ + y₂) / 2 with hym_def
  have hym_nn : 0 ≤ ym := by linarith only [hym_def, hy₁, hy₂]
  have hym_ub : ym ≤ s / 20000 := by linarith only [hym_def, hysum]
  have hmid_le_bot : (Gsum a b (-1) y₁ + Gsum a b 1 y₂) / 2 - Gsum a b 0 ym ≤
      Gsum a b 0 (-s) - Gsum a b 0 ym := by linarith only [hp₁, hp₂, hbot]
  have hmid_lb : 39 / 100 * H - s ^ 2 / 100 * W ≤
      (Gsum a b (-1) y₁ + Gsum a b 1 y₂) / 2 - Gsum a b 0 ym :=
    three_far_mid_lb hs_ub hy₁ hy₂ hysum hρ1000
  have hbot_ub : Gsum a b 0 (-s) - Gsum a b 0 ym ≤
      7 / 10 * s ^ 2 * W + 18 * s * E2 :=
    three_far_bot_ub hs hs_ub hy₁ hy₂ hysum hρ1000 hS_ub
  have hsE2_coarse : s * E2 ≤ 1 / 200 * H + 3 * s ^ 2 * W ^ 2 :=
    three_far_E2_coarse hs hρ_pos hinv_ub hs_ub
  have hH_ub : H ≤ 3 * s ^ 2 * W := by
    have hsw : 0 ≤ s ^ 2 * W := mul_nonneg (sq_nonneg s) hW_pos.le
    have hW2' : s ^ 2 * W ^ 2 ≤ 1 / 1000 * (s ^ 2 * W) := by
      have h1 : W ≤ 1 / 1000 := by linarith only [hW_ub, hs_ub]
      have h2 := mul_le_mul_of_nonneg_left h1 hsw
      linarith only [h2, show s ^ 2 * W * W = s ^ 2 * W ^ 2 by ring]
    linarith only [hmid_lb, hmid_le_bot, hbot_ub, hsE2_coarse, hW2', hsw]
  have hE2_fine : E2 ≤ 5 * s * W ^ 2 := three_far_E2_fine hs hρ_pos hH_ub
  have hE2_final : E2 ≤ 1 / 5 * s ^ 2 * W := by
    have h1 : W ^ 2 ≤ 3 / 100 * s * W := by nlinarith only [hW_pos, hW_ub]
    have h2 : 5 * s * W ^ 2 ≤ 5 * s * (3 / 100 * s * W) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hs.le)
    have hsw : 0 ≤ s ^ 2 * W := mul_nonneg (sq_nonneg s) hW_pos.le
    linarith only [hE2_fine, h2, hsw,
      show 5 * s * (3 / 100 * s * W) = 3 / 20 * (s ^ 2 * W) by ring]
  -- Final contradiction from Gsum a b x₀ s ≤ Gsum a b x₀ 0
  have htop_inc : |Gsum a b x₀ s - Gsum a b x₀ 0 - s * (-S + K * x₀ + 1 / 2 * M * s)| ≤
      8 * s * E2 := by
    have heq : Gsum a b x₀ s - Gsum a b x₀ 0 - s * (-S + K * x₀ + 1 / 2 * M * s) =
        ∑ i : Fin 3, (rdist x₀ s (a i) (b i) - rdist x₀ 0 (a i) (b i) -
          (s - 0) * (-σ i - c i * σ i * x₀ / ρ i + c i ^ 2 * ((0 + s) / 2) / ρ i)) := by
      simp only [Gsum, S, K, M, Fin.sum_univ_three]; ring
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hrhs : 8 * s * E2 = ∑ i : Fin 3, 8 * |s - 0| * (|σ i| + 2 * s) / ρ i ^ 2 := by
      rw [sub_zero, abs_of_pos hs]
      simp only [E2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrhs]
    have h0_2s : |(0 : ℝ)| ≤ 2 * s := by rw [abs_zero]; linarith only [hs]
    have hs_2s : |s| ≤ 2 * s := by rw [abs_of_pos hs]; linarith only [hs]
    exact Finset.sum_le_sum fun i _ =>
      far_vert_inc (hρ1000 i) hx₀ hs hs_ub h0_2s hs_2s
  have hle0 : Gsum a b x₀ s - Gsum a b x₀ 0 ≤ 0 := by linarith only [hq, hq0]
  have hdiv : -S + K * x₀ + 1 / 2 * M * s ≤ 8 * E2 := by
    have h1 := (abs_le.mp htop_inc).1
    have h2 : s * (-S + K * x₀ + 1 / 2 * M * s) ≤ s * (8 * E2) := by linarith only [h1, hle0]
    exact le_of_mul_le_mul_left h2 hs
  have hKx : |K * x₀| ≤ |K| := by
    rw [abs_mul]; calc |K| * |x₀| ≤ |K| * 1 := mul_le_mul_of_nonneg_left hx₀ (abs_nonneg K)
      _ = |K| := mul_one _
  have hM_lb : 99 / 100 * W ≤ M := by
    have h1 : 3 * s ^ 2 ≤ 1 / 100 := by nlinarith only [hs, hs_ub]
    have h2 : 3 * s ^ 2 * W ≤ 1 / 100 * W := mul_le_mul_of_nonneg_right h1 hW_pos.le
    linarith only [hHM, hH_ub, h2]
  have hsW_pos : 0 < s * W := mul_pos hs hW_pos
  have hs2W : s ^ 2 * W ≤ 1 / 5000 * (s * W) := by
    have h := mul_le_mul_of_nonneg_right hs_ub hsW_pos.le
    linarith only [h]
  have hMs : 99 / 200 * (s * W) ≤ 1 / 2 * M * s := by
    have h := mul_le_mul_of_nonneg_left hM_lb hs.le
    linarith only [h]
  linarith only [hdiv, (abs_le.mp hS_ub).2, (abs_le.mp hKx).1, hK_ub, hE2_final, hs2W, hMs, hsW_pos]

-- Unit-vector lemma for Subcase 2A
private lemma two_unit_sig_lb {c₁ σ₁ c₂ σ₂ : ℝ}
    (h1 : c₁ ^ 2 + σ₁ ^ 2 = 1) (h2 : c₂ ^ 2 + σ₂ ^ 2 = 1)
    (hc_lb : 3 / 4 ≤ c₁ + c₂) (hc_ub : c₁ + c₂ ≤ 101 / 100)
    (hσ_ub : |σ₁ + σ₂| ≤ 2 / 5) :
    1 / 4 ≤ σ₁ ^ 2 ∧ 1 / 4 ≤ σ₂ ^ 2 := by
  have hsingle : ∀ u₁ w₁ u₂ w₂ : ℝ,
      u₁ ^ 2 + w₁ ^ 2 = 1 → u₂ ^ 2 + w₂ ^ 2 = 1 →
      3 / 4 ≤ u₁ + u₂ → u₁ + u₂ ≤ 101 / 100 → |w₁ + w₂| ≤ 2 / 5 →
      1 / 4 ≤ w₁ ^ 2 := by
    intro u₁ w₁ u₂ w₂ g1 g2 gcl gcu gw
    by_contra hlt
    have hu1_sq : 3 / 4 < u₁ ^ 2 := by linarith only [g1, hlt]
    have hu2_abs : |u₂| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith only [g2, sq_nonneg w₂]) zero_le_one
    have hu1_pos : 17 / 20 < u₁ := by
      by_cases hnn : 0 ≤ u₁
      · nlinarith only [hu1_sq, hnn]
      · have hn : u₁ < -(17 / 20) := by nlinarith only [hu1_sq, hnn]
        linarith only [gcl, hn, (abs_le.mp hu2_abs).2]
    have hw1_abs : |w₁| ≤ 1 / 2 := abs_le_of_sq_le_sq (by linarith only [hlt]) (by norm_num)
    have hu2_ub : u₂ ≤ 1 / 5 := by linarith only [gcu, hu1_pos]
    have hu2_lb : -(1 / 4) ≤ u₂ := by
      have hu1_le : u₁ ≤ 1 :=
        (abs_le.mp (abs_le_of_sq_le_sq (by nlinarith only [g1, sq_nonneg w₁]) zero_le_one)).2
      linarith only [gcl, hu1_le]
    have hw2_sq : (19 / 20 : ℝ) ^ 2 ≤ w₂ ^ 2 := by nlinarith only [g2, hu2_lb, hu2_ub]
    have hw2_abs : 19 / 20 ≤ |w₂| := by
      rw [← sq_abs w₂] at hw2_sq; nlinarith only [hw2_sq, abs_nonneg w₂]
    have htri : |w₂| ≤ |w₁ + w₂| + |w₁| := by
      have h := abs_add_le (w₁ + w₂) (-w₁)
      have heq : w₁ + w₂ + -w₁ = w₂ := by ring
      rw [heq, abs_neg] at h
      exact h
    linarith only [htri, hw2_abs, gw, hw1_abs]
  exact ⟨hsingle c₁ σ₁ c₂ σ₂ h1 h2 hc_lb hc_ub hσ_ub,
    hsingle c₂ σ₂ c₁ σ₁ h2 h1 (by linarith only [hc_lb]) (by linarith only [hc_ub])
      (by rwa [add_comm])⟩

private lemma rdist_add_lip (x₁ y₁ x₂ y₂ a b : ℝ) :
    |rdist x₁ y₁ a b - rdist x₂ y₂ a b| ≤ |x₁ - x₂| + |y₁ - y₂| := by
  have hle : ∀ u₁ w₁ u₂ w₂ : ℝ,
      rdist u₁ w₁ a b ≤ rdist u₂ w₂ a b + |u₁ - u₂| + |w₁ - w₂| := by
    intro u₁ w₁ u₂ w₂
    set R₂ := rdist u₂ w₂ a b
    have hR₂ : 0 ≤ R₂ := rdist_nonneg _ _ _ _
    have hR₂s : R₂ ^ 2 = (u₂ - a) ^ 2 + (w₂ - b) ^ 2 := rdist_sq u₂ w₂ a b
    have hx : |u₂ - a| ≤ R₂ :=
      abs_le_of_sq_le_sq (by nlinarith only [hR₂s, sq_nonneg (w₂ - b)]) hR₂
    have hy : |w₂ - b| ≤ R₂ :=
      abs_le_of_sq_le_sq (by nlinarith only [hR₂s, sq_nonneg (u₂ - a)]) hR₂
    have h1 : (u₁ - u₂) * (u₂ - a) ≤ |u₁ - u₂| * R₂ :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    have h2 : (w₁ - w₂) * (w₂ - b) ≤ |w₁ - w₂| * R₂ :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    have hsq : rdist u₁ w₁ a b ^ 2 ≤ (R₂ + |u₁ - u₂| + |w₁ - w₂|) ^ 2 := by
      have h1s := rdist_sq u₁ w₁ a b
      have heq : (u₁ - a) ^ 2 + (w₁ - b) ^ 2 =
          R₂ ^ 2 + 2 * (u₁ - u₂) * (u₂ - a) + 2 * (w₁ - w₂) * (w₂ - b) +
          |u₁ - u₂| ^ 2 + |w₁ - w₂| ^ 2 := by
        rw [sq_abs, sq_abs]; linarith only [hR₂s]
      have hmn : 0 ≤ |u₁ - u₂| * |w₁ - w₂| := by positivity
      linarith only [h1s, heq, h1, h2, hmn,
        show (R₂ + |u₁ - u₂| + |w₁ - w₂|) ^ 2 =
          R₂ ^ 2 + 2 * |u₁ - u₂| * R₂ + 2 * |w₁ - w₂| * R₂ +
          |u₁ - u₂| ^ 2 + |w₁ - w₂| ^ 2 + 2 * (|u₁ - u₂| * |w₁ - w₂|) by ring]
    have hrnn : 0 ≤ R₂ + |u₁ - u₂| + |w₁ - w₂| := by positivity
    nlinarith only [hsq, hrnn, rdist_nonneg u₁ w₁ a b]
  have g1 := hle x₁ y₁ x₂ y₂
  have g2 := hle x₂ y₂ x₁ y₁
  rw [abs_sub_comm x₂ x₁, abs_sub_comm y₂ y₁] at g2
  exact abs_le.mpr ⟨by linarith only [g2], by linarith only [g1]⟩

private lemma rdist_mid_nn (x₁ y₁ x₂ y₂ a b : ℝ) :
    0 ≤ (rdist x₁ y₁ a b + rdist x₂ y₂ a b) / 2 -
      rdist ((x₁ + x₂) / 2) ((y₁ + y₂) / 2) a b := by
  set r1 := rdist x₁ y₁ a b
  set r2 := rdist x₂ y₂ a b
  set rm := rdist ((x₁ + x₂) / 2) ((y₁ + y₂) / 2) a b
  have h1n : 0 ≤ r1 := rdist_nonneg _ _ _ _
  have h2n : 0 ≤ r2 := rdist_nonneg _ _ _ _
  have hmn : 0 ≤ rm := rdist_nonneg _ _ _ _
  have h1s : r1 ^ 2 = (x₁ - a) ^ 2 + (y₁ - b) ^ 2 := rdist_sq _ _ _ _
  have h2s : r2 ^ 2 = (x₂ - a) ^ 2 + (y₂ - b) ^ 2 := rdist_sq _ _ _ _
  have hms : rm ^ 2 = ((x₁ + x₂) / 2 - a) ^ 2 + ((y₁ + y₂) / 2 - b) ^ 2 := rdist_sq _ _ _ _
  have hcs : (x₁ - a) * (x₂ - a) + (y₁ - b) * (y₂ - b) ≤ r1 * r2 := by
    have hlag : (r1 * r2) ^ 2 - ((x₁ - a) * (x₂ - a) + (y₁ - b) * (y₂ - b)) ^ 2 =
        ((x₁ - a) * (y₂ - b) - (x₂ - a) * (y₁ - b)) ^ 2 := by
      rw [mul_pow, h1s, h2s]; ring
    have hnn := mul_nonneg h1n h2n
    nlinarith only [hlag, sq_nonneg ((x₁ - a) * (y₂ - b) - (x₂ - a) * (y₁ - b)), hnn]
  have hsq : rm ^ 2 ≤ ((r1 + r2) / 2) ^ 2 := by nlinarith only [h1s, h2s, hms, hcs]
  nlinarith only [hsq, h1n, h2n, hmn]

private lemma far_del_approx {ax bx : ℝ} (hbig : 500000 < rdist 0 0 ax bx) :
    |(rdist 1 0 ax bx - rdist (-1) 0 ax bx) / 2 + ax / rdist 0 0 ax bx| ≤ 1 / 1000 := by
  set ρ := rdist 0 0 ax bx
  set rp := rdist 1 0 ax bx
  set rm := rdist (-1) 0 ax bx
  have hρp : 0 < ρ := by linarith only [hbig]
  have hid : (rp - rm) * (rp + rm) = -4 * ax := by
    have h1 := rdist_sq 1 0 ax bx; have h2 := rdist_sq (-1) 0 ax bx
    change rp ^ 2 = _ at h1; change rm ^ 2 = _ at h2
    linarith only [h1, h2]
  have hsq : ax ^ 2 + bx ^ 2 = ρ ^ 2 := by
    have h := rdist_sq 0 0 ax bx; change ρ ^ 2 = _ at h; linarith only [h]
  have hax : |ax| ≤ ρ := abs_le_of_sq_le_sq (by nlinarith only [hsq, sq_nonneg bx]) hρp.le
  have hrp_b : |rp - ρ| ≤ 1 := by
    have h := rdist_add_lip 1 0 0 0 ax bx; norm_num at h; exact h
  have hrm_b : |rm - ρ| ≤ 1 := by
    have h := rdist_add_lip (-1) 0 0 0 ax bx; norm_num at h; exact h
  have hsum_lb : 2 * ρ - 2 ≤ rp + rm := by
    linarith only [(abs_le.mp hrp_b).1, (abs_le.mp hrm_b).1]
  have hsp : 0 < rp + rm := by linarith only [hsum_lb, hbig]
  have hrew : (rp - rm) / 2 + ax / ρ = ax * (rp + rm - 2 * ρ) / (ρ * (rp + rm)) := by
    field_simp
    have hmul : (rp - rm) * (rp + rm) * ρ = -4 * ax * ρ := by rw [hid]
    linarith only [hmul]
  rw [hrew, abs_div, abs_mul, abs_of_pos (mul_pos hρp hsp), div_le_iff₀ (mul_pos hρp hsp)]
  have hsum_d : |rp + rm - 2 * ρ| ≤ 2 := abs_le.mpr
    ⟨by linarith only [(abs_le.mp hrp_b).1, (abs_le.mp hrm_b).1],
     by linarith only [(abs_le.mp hrp_b).2, (abs_le.mp hrm_b).2]⟩
  have hm : |ax| * |rp + rm - 2 * ρ| ≤ 2 * ρ := by
    nlinarith only [hax, hsum_d, abs_nonneg ax, abs_nonneg (rp + rm - 2 * ρ)]
  nlinarith only [hm, hsum_lb, hbig]

-- Bracket bound helper for Subcase 2A
private lemma two_far_bracket_bound
    {a₀ b₀ s y₁ y₂ x₀ : ℝ}
    (hs : 0 < s) (hs_ub : s ≤ 1 / 5000)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hysum : y₁ + y₂ ≤ s / 10000)
    (hx₀_lb : -1 + 9000 * s ≤ x₀) (hx₀_ub : x₀ ≤ 1 - 9000 * s)
    (ha0_ub : a₀ ≤ -1 + 3 / 2500 * s)
    (hRm_ge : 99 / 100 ≤ rdist 0 ((y₁ + y₂) / 2) a₀ b₀)
    (hRm_ub_ρ : rdist 0 ((y₁ + y₂) / 2) a₀ b₀ ≤ rdist 0 0 a₀ b₀ + s)
    (hsRm_ub : s * rdist 0 ((y₁ + y₂) / 2) a₀ b₀ ≤ 101)
    (ha0_near : 9 / 10 * rdist 0 0 a₀ b₀ ≤ -a₀)
    (hRm_diff1 : |rdist (-1) y₁ a₀ b₀ - rdist 0 ((y₁ + y₂) / 2) a₀ b₀| ≤ 11 / 10)
    (hRp_diff1 : |rdist 1 y₂ a₀ b₀ - rdist 0 ((y₁ + y₂) / 2) a₀ b₀| ≤ 11 / 10)
    (hb0_tiny : |b₀| ≤ 1 / 10 * s * rdist 0 ((y₁ + y₂) / 2) a₀ b₀) :
    let Rminus := rdist (-1) y₁ a₀ b₀
    let Rplus := rdist 1 y₂ a₀ b₀
    let Rm := rdist 0 ((y₁ + y₂) / 2) a₀ b₀
    let Rx := (rdist x₀ s a₀ b₀ + rdist x₀ 0 a₀ b₀) / 2
    let Δ := Rplus - Rminus
    |2 * Rminus * Rplus - Rx * (Rplus + Rminus) + x₀ * Rx * Δ| ≤
      30 + 2 * s ^ 2 * Rm ^ 2 := by
  intro Rminus Rplus Rm Rx Δ
  have hΔ_def : Δ = Rplus - Rminus := rfl
  have hRx_def : Rx = (rdist x₀ s a₀ b₀ + rdist x₀ 0 a₀ b₀) / 2 := rfl
  set Rtop := rdist x₀ s a₀ b₀
  set Rbot := rdist x₀ 0 a₀ b₀
  set X₀ := x₀ - a₀ with hX₀_def
  set ym := (y₁ + y₂) / 2 with hym_def
  have hym_nn : 0 ≤ ym := by linarith only [hym_def, hy₁, hy₂]
  have hym_ub : ym ≤ s / 20000 := by linarith only [hym_def, hysum]
  have hRminus_nn : 0 ≤ Rminus := rdist_nonneg _ _ _ _
  have hRplus_nn : 0 ≤ Rplus := rdist_nonneg _ _ _ _
  have hRminus_le : Rminus ≤ 3 * Rm := by linarith only [(abs_le.mp hRm_diff1).2, hRm_ge]
  have hRplus_le : Rplus ≤ 3 * Rm := by linarith only [(abs_le.mp hRp_diff1).2, hRm_ge]
  have hΔ_ub : Δ ≤ 3 := by
    linarith only [hΔ_def, (abs_le.mp hRp_diff1).2, (abs_le.mp hRm_diff1).1]
  have hX₀_lb : 8999 * s ≤ X₀ := by linarith only [hX₀_def, hx₀_lb, ha0_ub, hs]
  have hX₀_pos : 0 < X₀ := by linarith only [hX₀_lb, hs]
  have hRtop_ge : X₀ ≤ Rtop := by
    have h1 := rdist_sq x₀ s a₀ b₀; change Rtop ^ 2 = X₀ ^ 2 + _ at h1
    nlinarith only [h1, sq_nonneg (s - b₀), rdist_nonneg x₀ s a₀ b₀, hX₀_pos]
  have hRbot_ge : X₀ ≤ Rbot := by
    have h1 := rdist_sq x₀ 0 a₀ b₀; change Rbot ^ 2 = X₀ ^ 2 + _ at h1
    nlinarith only [h1, sq_nonneg (0 - b₀), rdist_nonneg x₀ 0 a₀ b₀, hX₀_pos]
  have hRx_ge : X₀ ≤ Rx := by linarith only [hRx_def, hRtop_ge, hRbot_ge]
  have hRx_pos : 0 < Rx := by linarith only [hX₀_pos, hRx_ge]
  have hx0_1 : |x₀| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hx₀_lb, hs], by linarith only [hx₀_ub, hs]⟩
  have hRx_diff_m : |Rx - Rm| ≤ 2 := by
    have h1 : |Rtop - Rm| ≤ 2 := by
      refine (rdist_add_lip x₀ s 0 ym a₀ b₀).trans ?_
      rw [sub_zero]
      have hsy : |s - ym| ≤ s := abs_le.mpr
        ⟨by linarith only [hym_ub, hs], by linarith only [hym_nn, hs]⟩
      linarith only [hx0_1, hsy, hs_ub]
    have h2 : |Rbot - Rm| ≤ 2 := by
      refine (rdist_add_lip x₀ 0 0 ym a₀ b₀).trans ?_
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hym_nn]
      linarith only [hx0_1, hym_ub, hs_ub]
    exact abs_le.mpr
      ⟨by linarith only [hRx_def, (abs_le.mp h1).1, (abs_le.mp h2).1],
       by linarith only [hRx_def, (abs_le.mp h1).2, (abs_le.mp h2).2]⟩
  have hRx_le_Rm : Rx ≤ 4 * Rm := by linarith only [(abs_le.mp hRx_diff_m).2, hRm_ge]
  have hns : 0 ≤ s ^ 2 * Rm ^ 2 := mul_nonneg (sq_nonneg s) (sq_nonneg Rm)
  by_cases ha1 : a₀ ≤ -1
  · set em := Rminus - (-1 - a₀) with hem_def
    set ep := Rplus - (1 - a₀) with hep_def
    set ex := Rx - X₀ with hex_def
    have hem_nn : 0 ≤ em := by
      have h1 := rdist_sq (-1) y₁ a₀ b₀; change Rminus ^ 2 = _ at h1
      have : -1 - a₀ ≤ Rminus := by nlinarith only [h1, sq_nonneg (y₁ - b₀), hRminus_nn, ha1]
      linarith only [hem_def, this]
    have hep_nn : 0 ≤ ep := by
      have h1 := rdist_sq 1 y₂ a₀ b₀; change Rplus ^ 2 = _ at h1
      have : 1 - a₀ ≤ Rplus := by nlinarith only [h1, sq_nonneg (y₂ - b₀), hRplus_nn, ha1]
      linarith only [hep_def, this]
    have hex_nn : 0 ≤ ex := by linarith only [hex_def, hRx_ge]
    have hRm_nn : 0 ≤ Rm := by linarith only [hRm_ge]
    have hyb1 : (y₁ - b₀) ^ 2 ≤ 1 / 50 * s ^ 2 * Rm ^ 2 := by
      have h1 : |y₁ - b₀| ≤ 11 / 100 * s * Rm := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg hy₁]
        have hm := mul_le_mul_of_nonneg_left hRm_ge hy₁
        have hm2 := mul_le_mul_of_nonneg_right hysum hRm_nn
        have p0 : 0 ≤ y₂ * Rm := mul_nonneg hy₂ hRm_nn
        have hsrm : 0 ≤ s * Rm := mul_nonneg hs.le hRm_nn
        linarith only [hm, hm2, p0, hsrm, hb0_tiny]
      have hsq : |y₁ - b₀| ^ 2 ≤ (11 / 100 * s * Rm) ^ 2 := by
        nlinarith only [h1, abs_nonneg (y₁ - b₀)]
      rw [sq_abs] at hsq; linarith only [hsq, hns]
    have hyb2 : (y₂ - b₀) ^ 2 ≤ 1 / 50 * s ^ 2 * Rm ^ 2 := by
      have h1 : |y₂ - b₀| ≤ 11 / 100 * s * Rm := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg hy₂]
        have hm := mul_le_mul_of_nonneg_left hRm_ge hy₂
        have hm2 := mul_le_mul_of_nonneg_right hysum hRm_nn
        have p0 : 0 ≤ y₁ * Rm := mul_nonneg hy₁ hRm_nn
        have hsrm : 0 ≤ s * Rm := mul_nonneg hs.le hRm_nn
        linarith only [hm, hm2, p0, hsrm, hb0_tiny]
      have hsq : |y₂ - b₀| ^ 2 ≤ (11 / 100 * s * Rm) ^ 2 := by
        nlinarith only [h1, abs_nonneg (y₂ - b₀)]
      rw [sq_abs] at hsq; linarith only [hsq, hns]
    have hep_ub : ep * Rplus ≤ 1 / 50 * s ^ 2 * Rm ^ 2 := by
      have hid : ep * (Rplus + (1 - a₀)) = (y₂ - b₀) ^ 2 := by
        have h1 := rdist_sq 1 y₂ a₀ b₀; change Rplus ^ 2 = _ at h1
        nlinarith only [hep_def, h1]
      have hle : ep * Rplus ≤ ep * (Rplus + (1 - a₀)) := by nlinarith only [hep_nn, ha1]
      linarith only [hle, hid, hyb2]
    have hem_ub : em * Rminus ≤ 1 / 50 * s ^ 2 * Rm ^ 2 := by
      have hid : em * (Rminus + (-1 - a₀)) = (y₁ - b₀) ^ 2 := by
        have h1 := rdist_sq (-1) y₁ a₀ b₀; change Rminus ^ 2 = _ at h1
        nlinarith only [hem_def, h1]
      have hle : em * Rminus ≤ em * (Rminus + (-1 - a₀)) := by nlinarith only [hem_nn, ha1]
      linarith only [hle, hid, hyb1]
    have hem_ub1 : em ≤ 1 / 3 := by
      by_cases hRm3 : (3 : ℝ) ≤ Rm
      · have hrl : Rm / 2 ≤ Rminus := by linarith only [(abs_le.mp hRm_diff1).1, hRm3]
        have h1 : em * (Rm / 2) ≤ 1 / 50 * s ^ 2 * Rm ^ 2 := by nlinarith only [hem_ub, hrl, hem_nn]
        have h2 : em ≤ 1 / 25 * (s * (s * Rm)) := by
          have h3 : em * Rm ≤ 1 / 25 * (s * (s * Rm)) * Rm := by
            linarith only [h1, show 1 / 50 * s ^ 2 * Rm ^ 2 =
              1 / 2 * (1 / 25 * (s * (s * Rm)) * Rm) by ring]
          exact le_of_mul_le_mul_right h3 (by linarith only [hRm3])
        have h4 : s * (s * Rm) ≤ s * 101 := mul_le_mul_of_nonneg_left hsRm_ub hs.le
        linarith only [h2, h4, hs_ub]
      · have h1 : em ≤ |y₁ - b₀| := by
          have h2 := (abs_le.mp (rdist_add_lip (-1) y₁ (-1) b₀ a₀ b₀)).2
          have h3 : rdist (-1) b₀ a₀ b₀ = -1 - a₀ := by
            simp only [rdist, sub_self, sq, zero_mul, add_zero]
            rw [← sq, Real.sqrt_sq (by linarith only [ha1])]
          rw [sub_self, abs_zero, zero_add, h3] at h2
          linarith only [hem_def, h2]
        have h2 : |y₁ - b₀| ≤ y₁ + |b₀| := (abs_sub _ _).trans (by rw [abs_of_nonneg hy₁])
        have hsrm : s * Rm ≤ s * 3 := mul_le_mul_of_nonneg_left (by linarith only [hRm3]) hs.le
        linarith only [h1, h2, hb0_tiny, hsrm, hs_ub, hy₁, hy₂, hysum]
    have hex_ub : ex * X₀ ≤ 2 * s ^ 2 + 1 / 50 * s ^ 2 * Rm ^ 2 := by
      have h1 : (Rtop - X₀) * X₀ ≤ (s - b₀) ^ 2 := by
        have hs1 := rdist_sq x₀ s a₀ b₀; change Rtop ^ 2 = X₀ ^ 2 + (s - b₀) ^ 2 at hs1
        nlinarith only [hs1, hRtop_ge]
      have h2 : (Rbot - X₀) * X₀ ≤ b₀ ^ 2 := by
        have hs2 := rdist_sq x₀ 0 a₀ b₀; change Rbot ^ 2 = X₀ ^ 2 + (0 - b₀) ^ 2 at hs2
        nlinarith only [hs2, hRbot_ge]
      have hb02 : b₀ ^ 2 ≤ 1 / 100 * s ^ 2 * Rm ^ 2 := by
        have hsq : |b₀| ^ 2 ≤ (1 / 10 * s * Rm) ^ 2 := by
          nlinarith only [hb0_tiny, abs_nonneg b₀]
        rw [sq_abs] at hsq; linarith only [hsq]
      have hsb2 : (s - b₀) ^ 2 ≤ 2 * s ^ 2 + 2 * b₀ ^ 2 := by
        nlinarith only [sq_nonneg (s + b₀)]
      have havg : ex * X₀ = ((Rtop - X₀) * X₀ + (Rbot - X₀) * X₀) / 2 := by
        rw [hex_def, hRx_def]; ring
      linarith only [havg, h1, h2, hb02, hsb2, sq_nonneg s, hns]
    have hex_Rm : ex * Rm ≤ 1 + 1 / 10 * s ^ 2 * Rm ^ 2 := by
      by_cases ha3 : a₀ ≤ -3
      · have hX_ge : Rm / 3 ≤ X₀ := by
          have h1 : Rm ≤ 3 / 2 * (-a₀) := by linarith only [hRm_ub_ρ, ha0_near, ha3, hs_ub]
          linarith only [h1, hX₀_def, hx₀_lb, hs, hs_ub, ha3]
        have hm := mul_le_mul_of_nonneg_left hX_ge hex_nn
        have hs2 : 6 * s ^ 2 ≤ 1 := by nlinarith only [hs, hs_ub]
        linarith only [hm, hex_ub, hs2, hns]
      · have hRm_le5 : Rm ≤ 5 := by linarith only [hRm_ub_ρ, ha0_near, ha3, hs_ub]
        have hex_le : ex ≤ 1 / 5 := by
          have hm := mul_le_mul_of_nonneg_left hX₀_lb hex_nn
          have hRm25 : Rm ^ 2 ≤ 25 := by nlinarith only [hRm_le5, hRm_nn]
          have h3 : 2 * s ^ 2 + 1 / 50 * s ^ 2 * Rm ^ 2 ≤ 3 * s ^ 2 := by
            have := mul_le_mul_of_nonneg_left hRm25 (sq_nonneg s)
            linarith only [this, sq_nonneg s]
          have h4 : ex * 8999 ≤ 3 * s :=
            le_of_mul_le_mul_right (by linarith only [hm, hex_ub, h3]) hs
          linarith only [h4, hs_ub]
        have hm := mul_le_mul_of_nonneg_right hex_le hRm_nn
        linarith only [hm, hRm_le5, hns]
    have hexp : 2 * Rminus * Rplus - Rx * (Rplus + Rminus) + x₀ * Rx * Δ =
        2 * (x₀ ^ 2 - 1) + (2 * (em * Rplus) + 2 * ((-1 - a₀) * ep)) -
        (ex * (Rplus + Rminus) + (X₀ * ep + X₀ * em)) +
        x₀ * (2 * ex + Rx * ep - Rx * em) := by
      rw [hem_def, hep_def, hex_def, hX₀_def, hΔ_def]; ring
    have hemRp : em * Rplus ≤ 1 + 1 / 50 * s ^ 2 * Rm ^ 2 := by
      have hid_em : em * Rplus = em * Rminus + em * Δ := by rw [hΔ_def]; ring
      have hemd : em * Δ ≤ 1 := by nlinarith only [hem_ub1, hem_nn, hΔ_ub]
      linarith only [hid_em, hem_ub, hemd]
    have haep : (-1 - a₀) * ep ≤ 1 / 50 * s ^ 2 * Rm ^ 2 := by
      have hle : -1 - a₀ ≤ Rplus := by linarith only [hep_def, hep_nn]
      nlinarith only [hep_ub, hle, hep_nn]
    have hXRp : X₀ ≤ Rplus := by linarith only [hX₀_def, hx₀_ub, hs, hep_def, hep_nn]
    have hXep : X₀ * ep ≤ 1 / 50 * s ^ 2 * Rm ^ 2 := by nlinarith only [hep_ub, hXRp, hep_nn]
    have hXem : X₀ * em ≤ 1 + 1 / 50 * s ^ 2 * Rm ^ 2 := by nlinarith only [hemRp, hXRp, hem_nn]
    have hexRp : ex * (Rplus + Rminus) ≤ 6 + 6 / 10 * s ^ 2 * Rm ^ 2 := by
      have h6 : Rplus + Rminus ≤ 6 * Rm := by linarith only [hRplus_le, hRminus_le]
      have hm := mul_le_mul_of_nonneg_left h6 hex_nn
      linarith only [hm, hex_Rm]
    have hRx_ep : Rx * ep ≤ 4 / 25 * s ^ 2 * Rm ^ 2 := by
      have h1 : Rm / 2 ≤ Rplus := by
        have g1 : 2 ≤ Rplus := by linarith only [hep_def, hep_nn, ha1]
        linarith only [g1, (abs_le.mp hRp_diff1).1]
      have h2 : Rx ≤ 8 * Rplus := by linarith only [hRx_le_Rm, h1]
      nlinarith only [h2, hep_ub, hep_nn]
    have hRx_em : Rx * em ≤ 2 + 1 / 50 * s ^ 2 * Rm ^ 2 := by
      have h1 : Rx ≤ Rminus + 4 := by
        linarith only [(abs_le.mp hRx_diff_m).2, (abs_le.mp hRm_diff1).1]
      nlinarith only [h1, hem_ub, hem_ub1, hem_nn]
    have h2ex : 2 * ex ≤ 3 + 1 / 4 * s ^ 2 * Rm ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hRm_ge hex_nn
      linarith only [hm, hex_Rm, hns]
    have hx0_term : |x₀ * (2 * ex + Rx * ep - Rx * em)| ≤ 7 + 1 / 2 * s ^ 2 * Rm ^ 2 := by
      rw [abs_mul]
      have n1 : 0 ≤ Rx * ep := mul_nonneg hRx_pos.le hep_nn
      have n2 : 0 ≤ Rx * em := mul_nonneg hRx_pos.le hem_nn
      have hmid : |2 * ex + Rx * ep - Rx * em| ≤ 7 + 1 / 2 * s ^ 2 * Rm ^ 2 := abs_le.mpr
        ⟨by linarith only [hex_nn, n1, hRx_em, hns],
         by linarith only [h2ex, hRx_ep, n2, hns]⟩
      calc |x₀| * |2 * ex + Rx * ep - Rx * em|
          ≤ 1 * (7 + 1 / 2 * s ^ 2 * Rm ^ 2) :=
            mul_le_mul hx0_1 hmid (abs_nonneg _) (by linarith only [hns])
        _ = _ := one_mul _
    have hx02 : |2 * (x₀ ^ 2 - 1)| ≤ 2 := by
      have hx2 : x₀ ^ 2 ≤ 1 := by rw [← sq_abs x₀]; nlinarith only [hx0_1, abs_nonneg x₀]
      exact abs_le.mpr ⟨by linarith only [sq_nonneg x₀], by linarith only [hx2]⟩
    rw [hexp]
    have n1 : 0 ≤ em * Rplus := mul_nonneg hem_nn hRplus_nn
    have n2 : 0 ≤ (-1 - a₀) * ep := mul_nonneg (by linarith only [ha1]) hep_nn
    have n3 : 0 ≤ ex * (Rplus + Rminus) := mul_nonneg hex_nn (add_nonneg hRplus_nn hRminus_nn)
    have n4 : 0 ≤ X₀ * ep := mul_nonneg hX₀_pos.le hep_nn
    have n5 : 0 ≤ X₀ * em := mul_nonneg hX₀_pos.le hem_nn
    exact abs_le.mpr
      ⟨by linarith only [(abs_le.mp hx02).1, (abs_le.mp hx0_term).1,
          n1, n2, hexRp, hXep, hXem, hns],
       by linarith only [(abs_le.mp hx02).2, (abs_le.mp hx0_term).2,
          hemRp, haep, n3, n4, n5, hns]⟩
  · have hRm_le2 : Rm ≤ 2 := by linarith only [hRm_ub_ρ, ha0_near, ha1, hs_ub]
    have hb0_small : |b₀| ≤ 1 / 5 := by
      have hsrm : s * Rm ≤ s * 2 := mul_le_mul_of_nonneg_left hRm_le2 hs.le
      linarith only [hb0_tiny, hsrm, hs_ub]
    have h0r : rdist a₀ b₀ a₀ b₀ = 0 := by simp [rdist]
    have hpt : ∀ ux uy : ℝ, |ux - a₀| ≤ 21 / 10 → |uy - b₀| ≤ 1 / 2 →
        rdist ux uy a₀ b₀ ≤ 3 := by
      intro ux uy hux huy
      have h3 := (abs_le.mp (rdist_add_lip ux uy a₀ b₀ a₀ b₀)).2
      rw [h0r, sub_zero] at h3
      linarith only [h3, hux, huy]
    have hRm_s : Rminus ≤ 1 := by
      have h1 : |-1 - a₀| ≤ 1 / 2 := abs_le.mpr
        ⟨by linarith only [ha0_ub, hs_ub], by linarith only [ha1]⟩
      have h2 : |y₁ - b₀| ≤ 1 / 2 := (abs_sub _ _).trans
        (by rw [abs_of_nonneg hy₁]; linarith only [hb0_small, hs_ub, hy₁, hy₂, hysum])
      have h3 := (abs_le.mp (rdist_add_lip (-1) y₁ a₀ b₀ a₀ b₀)).2
      rw [h0r, sub_zero] at h3; linarith only [h3, h1, h2]
    have hRp_le3 : Rplus ≤ 3 := hpt 1 y₂
      (abs_le.mpr ⟨by linarith only [ha0_ub, hs_ub], by linarith only [ha1]⟩)
      ((abs_sub _ _).trans
        (by rw [abs_of_nonneg hy₂]; linarith only [hb0_small, hs_ub, hy₁, hy₂, hysum]))
    have hRt_le3 : Rtop ≤ 3 := hpt x₀ s
      (abs_le.mpr ⟨by linarith only [hX₀_def, hX₀_pos], by linarith only [hx₀_ub, ha1, hs]⟩)
      ((abs_sub _ _).trans (by rw [abs_of_pos hs]; linarith only [hb0_small, hs_ub]))
    have hRb_le3 : Rbot ≤ 3 := hpt x₀ 0
      (abs_le.mpr ⟨by linarith only [hX₀_def, hX₀_pos], by linarith only [hx₀_ub, ha1, hs]⟩)
      (by rw [zero_sub, abs_neg]; linarith only [hb0_small])
    have hRx_le3 : Rx ≤ 3 := by linarith only [hRx_def, hRt_le3, hRb_le3]
    have hΔ_abs : |Δ| ≤ 3 := abs_le.mpr
      ⟨by linarith only [hΔ_def, hRplus_nn, hRm_s], hΔ_ub⟩
    have hxrd : |x₀ * Rx * Δ| ≤ 9 := by
      rw [abs_mul, abs_mul, abs_of_pos hRx_pos]
      have p1 : Rx * |Δ| ≤ 9 := by nlinarith only [hRx_le3, hΔ_abs, hRx_pos, abs_nonneg Δ]
      nlinarith only [p1, hx0_1, abs_nonneg x₀, abs_nonneg Δ]
    have p2 : Rminus * Rplus ≤ 3 := by nlinarith only [hRm_s, hRp_le3, hRminus_nn, hRplus_nn]
    have p3 : Rx * (Rplus + Rminus) ≤ 12 := by
      nlinarith only [hRx_le3, hRp_le3, hRm_s, hRx_pos, hRminus_nn, hRplus_nn]
    have n2 : 0 ≤ Rminus * Rplus := mul_nonneg hRminus_nn hRplus_nn
    have n3 : 0 ≤ Rx * (Rplus + Rminus) :=
      mul_nonneg hRx_pos.le (add_nonneg hRplus_nn hRminus_nn)
    exact abs_le.mpr
      ⟨by linarith only [n2, p3, (abs_le.mp hxrd).1, hns],
       by linarith only [p2, n3, (abs_le.mp hxrd).2, hns]⟩

-- Algebraic contradiction at the final step of Subcase 2A
private lemma two_far_top_contradiction
    {a₀ b₀ s y₁ y₂ x₀ W2 K V εp : ℝ}
    (hs : 0 < s) (hs_ub : s ≤ 1 / 5000)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hysum : y₁ + y₂ ≤ s / 10000)
    (hx₀_lb : -1 + 9000 * s ≤ x₀) (hx₀_ub : x₀ ≤ 1 - 9000 * s)
    (ha0_ub : a₀ ≤ -1 + 3 / 2500 * s)
    (hρ0_lb : 1 - 3 / 10000 * s ≤ rdist 0 0 a₀ b₀)
    (hρ0_ub : rdist 0 0 a₀ b₀ ≤ 100 / s)
    (ha0_near : 9 / 10 * rdist 0 0 a₀ b₀ ≤ -a₀)
    (hW2_pos : 0 < W2) (hW2_ub : W2 ≤ s / 50)
    (hK_abs : |K| ≤ 1 / 2 * W2)
    (hεp_def : εp = 9 * W2 ^ 2 + s / 10000 * W2)
    (hΔ_lb : 1 ≤ rdist 1 y₂ a₀ b₀ - rdist (-1) y₁ a₀ b₀)
    (hb0_eq : |b₀ * (rdist 1 y₂ a₀ b₀ - rdist (-1) y₁ a₀ b₀) -
      (y₁ * rdist 1 y₂ a₀ b₀ - y₂ * rdist (-1) y₁ a₀ b₀ -
        2 * K * rdist (-1) y₁ a₀ b₀ * rdist 1 y₂ a₀ b₀)| ≤
      2 * εp * rdist (-1) y₁ a₀ b₀ * rdist 1 y₂ a₀ b₀)
    (hV_eq : |V * (rdist 1 y₂ a₀ b₀ - rdist (-1) y₁ a₀ b₀) -
      (y₂ - y₁ + K * (rdist 1 y₂ a₀ b₀ + rdist (-1) y₁ a₀ b₀))| ≤
      εp * ((rdist 1 y₂ a₀ b₀ - rdist (-1) y₁ a₀ b₀) + 2 * rdist (-1) y₁ a₀ b₀))
    (hW2_Rm : W2 * rdist 0 ((y₁ + y₂) / 2) a₀ b₀ ≤ 100 * s ^ 2)
    (hinc : (s - 2 * b₀) / (rdist x₀ s a₀ b₀ + rdist x₀ 0 a₀ b₀) - V + K * x₀ ≤ 12 * W2 ^ 2) :
    False := by
  set ρ₀ := rdist 0 0 a₀ b₀
  set ym := (y₁ + y₂) / 2 with hym_def
  set Rminus := rdist (-1) y₁ a₀ b₀
  set Rplus := rdist 1 y₂ a₀ b₀
  set Rm := rdist 0 ym a₀ b₀
  set Δ := Rplus - Rminus with hΔ_def
  have hRminus_nn : 0 ≤ Rminus := rdist_nonneg _ _ _ _
  have hRplus_nn : 0 ≤ Rplus := rdist_nonneg _ _ _ _
  have hΔ_pos : 0 < Δ := by linarith only [hΔ_lb]
  have hym_nn : 0 ≤ ym := by linarith only [hym_def, hy₁, hy₂]
  have hym_ub : ym ≤ s / 20000 := by linarith only [hym_def, hysum]
  have hεp_nn : 0 ≤ εp := by rw [hεp_def]; positivity
  have hRm_ge : 99 / 100 ≤ Rm := by
    have h := (abs_le.mp (rdist_add_lip 0 0 0 ym a₀ b₀)).2
    have ha : |0 - ym| = ym := by rw [zero_sub, abs_neg, abs_of_nonneg hym_nn]
    rw [sub_self, abs_zero, zero_add, ha] at h
    change ρ₀ - Rm ≤ ym at h
    linarith only [h, hρ0_lb, hym_ub, hs_ub]
  have hRm_ub_ρ : Rm ≤ ρ₀ + s := by
    have h := (abs_le.mp (rdist_add_lip 0 ym 0 0 a₀ b₀)).2
    rw [sub_self, abs_zero, zero_add, sub_zero, abs_of_nonneg hym_nn] at h
    change Rm - ρ₀ ≤ ym at h
    linarith only [h, hym_ub, hs]
  have hsRm_ub : s * Rm ≤ 101 := by
    have hsρ : s * ρ₀ ≤ 100 := (le_div_iff₀' hs).mp hρ0_ub
    have hm := mul_le_mul_of_nonneg_left hRm_ub_ρ hs.le
    nlinarith only [hm, hsρ, hs, hs_ub]
  have hRm_diff1 : |Rminus - Rm| ≤ 11 / 10 := by
    refine (rdist_add_lip (-1) y₁ 0 ym a₀ b₀).trans ?_
    have h1 : |(-1 : ℝ) - 0| = 1 := by norm_num
    have h2 : |y₁ - ym| ≤ s := abs_le.mpr
      ⟨by linarith only [hy₁, hym_ub, hs], by linarith only [hym_nn, hy₂, hysum, hs]⟩
    linarith only [h1, h2, hs_ub]
  have hRp_diff1 : |Rplus - Rm| ≤ 11 / 10 := by
    refine (rdist_add_lip 1 y₂ 0 ym a₀ b₀).trans ?_
    have h1 : |(1 : ℝ) - 0| = 1 := by norm_num
    have h2 : |y₂ - ym| ≤ s := abs_le.mpr
      ⟨by linarith only [hy₂, hym_ub, hs], by linarith only [hym_nn, hy₁, hysum, hs]⟩
    linarith only [h1, h2, hs_ub]
  have hRminus_le : Rminus ≤ 22 / 10 * Rm := by linarith only [(abs_le.mp hRm_diff1).2, hRm_ge]
  have hRplus_le : Rplus ≤ 22 / 10 * Rm := by linarith only [(abs_le.mp hRp_diff1).2, hRm_ge]
  have hΔ_ub : Δ ≤ 3 := by
    linarith only [hΔ_def, (abs_le.mp hRp_diff1).2, (abs_le.mp hRm_diff1).1]
  have hεp_Rm2 : εp * Rm ^ 2 ≤ 11 / 10 * s ^ 2 := by
    have hWR_nn : 0 ≤ W2 * Rm := by positivity
    have g1 : (W2 * Rm) ^ 2 ≤ (100 * s ^ 2) ^ 2 := by nlinarith only [hW2_Rm, hWR_nn]
    have g2 : s / 10000 * W2 * Rm ^ 2 ≤ 101 / 100 * s ^ 2 := by
      have heq : s / 10000 * W2 * Rm ^ 2 = (s * Rm) * (W2 * Rm) / 10000 := by ring
      rw [heq]
      have hm := mul_le_mul hsRm_ub hW2_Rm hWR_nn (by norm_num)
      linarith only [hm, sq_nonneg s]
    have g3 : 9 * (100 * s ^ 2) ^ 2 ≤ 1 / 100 * s ^ 2 := by
      have hs2 : s ^ 2 ≤ (1 / 5000 : ℝ) ^ 2 := by nlinarith only [hs, hs_ub]
      nlinarith only [hs2, sq_nonneg s]
    have hexp : εp * Rm ^ 2 = 9 * (W2 * Rm) ^ 2 + s / 10000 * W2 * Rm ^ 2 := by
      rw [hεp_def]; ring
    have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
    linarith only [hexp, g1, g2, g3, hs2_nn]
  -- Bound |b₀| ≤ 1 / 10 * s * Rm
  have hb0_tiny : |b₀| ≤ 1 / 10 * s * Rm := by
    set rhs0 := y₁ * Rplus - y₂ * Rminus - 2 * K * Rminus * Rplus with hrhs0_def
    have h1 : |b₀ * Δ| ≤ |rhs0| + 2 * εp * Rminus * Rplus := by
      have ht := abs_add_le (b₀ * Δ - rhs0) rhs0
      rw [sub_add_cancel] at ht
      linarith only [ht, hb0_eq]
    have h2 : |rhs0| ≤ y₁ * Rplus + y₂ * Rminus + W2 * Rminus * Rplus := by
      rw [hrhs0_def]
      have t1 := abs_sub (y₁ * Rplus - y₂ * Rminus) (2 * K * Rminus * Rplus)
      have t2 := abs_sub (y₁ * Rplus) (y₂ * Rminus)
      rw [abs_of_nonneg (mul_nonneg hy₁ hRplus_nn),
        abs_of_nonneg (mul_nonneg hy₂ hRminus_nn)] at t2
      have hRR_nn : 0 ≤ Rminus * Rplus := mul_nonneg hRminus_nn hRplus_nn
      have t3 : |2 * K * Rminus * Rplus| ≤ W2 * Rminus * Rplus := by
        have heq : 2 * K * Rminus * Rplus = 2 * K * (Rminus * Rplus) := by ring
        rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hRR_nn]
        have := mul_le_mul_of_nonneg_right hK_abs hRR_nn
        linarith only [this]
      linarith only [t1, t2, t3]
    have hRR : Rminus * Rplus ≤ 484 / 100 * Rm ^ 2 := by
      have := mul_le_mul hRminus_le hRplus_le hRplus_nn (by linarith only [hRm_ge])
      linarith only [this]
    have hWRR : W2 * Rminus * Rplus ≤ 484 * s ^ 2 * Rm := by
      calc W2 * Rminus * Rplus = W2 * (Rminus * Rplus) := by ring
        _ ≤ W2 * (484 / 100 * Rm ^ 2) := mul_le_mul_of_nonneg_left hRR hW2_pos.le
        _ = 484 / 100 * (W2 * Rm) * Rm := by ring
        _ ≤ 484 / 100 * (100 * s ^ 2) * Rm :=
            mul_le_mul_of_nonneg_right (by linarith only [hW2_Rm]) (by linarith only [hRm_ge])
        _ = 484 * s ^ 2 * Rm := by ring
    have hεRR : 2 * εp * Rminus * Rplus ≤ 11 * s ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left hRR hεp_nn
      have h3' : 2 * εp * Rminus * Rplus ≤ 968 / 100 * (εp * Rm ^ 2) := by
        have e1 : 2 * εp * Rminus * Rplus = 2 * (εp * (Rminus * Rplus)) := by ring
        have e2 : εp * (484 / 100 * Rm ^ 2) = 484 / 100 * (εp * Rm ^ 2) := by ring
        linarith only [h3, e1, e2]
      linarith only [h3', hεp_Rm2, sq_nonneg s]
    have hεRR' : 11 * s ^ 2 ≤ 12 * s ^ 2 * Rm := by
      have hm := mul_le_mul_of_nonneg_left hRm_ge (sq_nonneg s)
      linarith only [hm, sq_nonneg s]
    have hyR : y₁ * Rplus + y₂ * Rminus ≤ 3 / 10000 * s * Rm := by
      have p1 := mul_le_mul_of_nonneg_left hRplus_le hy₁
      have p2 := mul_le_mul_of_nonneg_left hRminus_le hy₂
      have p3 := mul_le_mul_of_nonneg_right hysum (by linarith only [hRm_ge] : 0 ≤ Rm)
      linarith only [p1, p2, p3, mul_nonneg hs.le (by linarith only [hRm_ge] : 0 ≤ Rm)]
    have hs2m : s ^ 2 * Rm ≤ 1 / 5000 * (s * Rm) := by
      have hm := mul_le_mul_of_nonneg_right hs_ub (by positivity : 0 ≤ s * Rm)
      linarith only [hm]
    rw [abs_mul, abs_of_pos hΔ_pos] at h1
    have hbd : |b₀| ≤ |b₀| * Δ := by
      have hm := mul_le_mul_of_nonneg_left hΔ_lb (abs_nonneg b₀)
      linarith only [hm]
    have hsRm_nn : 0 ≤ s * Rm := by positivity
    linarith only [hbd, h1, h2, hWRR, hεRR, hεRR', hyR, hs2m, hsRm_nn]
  -- Evaluate at x₀
  set X₀ := x₀ - a₀ with hX₀_def
  have hX₀_lb : 8999 * s ≤ X₀ := by linarith only [hX₀_def, hx₀_lb, ha0_ub, hs]
  have hX₀_pos : 0 < X₀ := by linarith only [hX₀_lb, hs]
  set Rtop := rdist x₀ s a₀ b₀
  set Rbot := rdist x₀ 0 a₀ b₀
  set Rx := (Rtop + Rbot) / 2 with hRx_def
  have hRtop_ge : X₀ ≤ Rtop := by
    have h1 := rdist_sq x₀ s a₀ b₀; change Rtop ^ 2 = X₀ ^ 2 + _ at h1
    nlinarith only [h1, sq_nonneg (s - b₀), rdist_nonneg x₀ s a₀ b₀, hX₀_pos]
  have hRbot_ge : X₀ ≤ Rbot := by
    have h1 := rdist_sq x₀ 0 a₀ b₀; change Rbot ^ 2 = X₀ ^ 2 + _ at h1
    nlinarith only [h1, sq_nonneg (0 - b₀), rdist_nonneg x₀ 0 a₀ b₀, hX₀_pos]
  have hRx_ge : X₀ ≤ Rx := by linarith only [hRx_def, hRtop_ge, hRbot_ge]
  have hRx_pos : 0 < Rx := by linarith only [hX₀_pos, hRx_ge]
  have hx0_1 : |x₀| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hx₀_lb, hs], by linarith only [hx₀_ub, hs]⟩
  have hRx_diff_m : |Rx - Rm| ≤ 2 := by
    have h1 : |Rtop - Rm| ≤ 2 := by
      refine (rdist_add_lip x₀ s 0 ym a₀ b₀).trans ?_
      rw [sub_zero]
      have : |s - ym| ≤ s := abs_le.mpr
        ⟨by linarith only [hym_ub, hs], by linarith only [hym_nn, hs]⟩
      linarith only [hx0_1, this, hs_ub]
    have h2 : |Rbot - Rm| ≤ 2 := by
      refine (rdist_add_lip x₀ 0 0 ym a₀ b₀).trans ?_
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hym_nn]
      linarith only [hx0_1, hym_ub, hs_ub]
    exact abs_le.mpr
      ⟨by linarith only [hRx_def, (abs_le.mp h1).1, (abs_le.mp h2).1],
       by linarith only [hRx_def, (abs_le.mp h1).2, (abs_le.mp h2).2]⟩
  have hRx_le_Rm : Rx ≤ 4 * Rm := by linarith only [(abs_le.mp hRx_diff_m).2, hRm_ge]
  have hinc' : (s - 2 * b₀) / (2 * Rx) - V + K * x₀ ≤ 12 * W2 ^ 2 := by
    have h2r : Rtop + Rbot = 2 * Rx := by linarith only [hRx_def]
    rwa [← h2r]
  have hmul_eq : ((s - 2 * b₀) / (2 * Rx) - V + K * x₀) * (2 * Rx * Δ) =
      s * Δ -
      2 * (b₀ * Δ - (y₁ * Rplus - y₂ * Rminus - 2 * K * Rminus * Rplus)) -
      2 * Rx * (V * Δ - (y₂ - y₁ + K * (Rplus + Rminus))) -
      2 * (y₁ * (Rplus - Rx) + y₂ * (Rx - Rminus)) +
      2 * K * (2 * Rminus * Rplus - Rx * (Rplus + Rminus) + x₀ * Rx * Δ) := by
    have hne : Rx ≠ 0 := hRx_pos.ne'
    field_simp; ring
  have hub_rhs : 12 * W2 ^ 2 * (2 * Rx * Δ) ≤ 1 / 100 * s * Δ := by
    have h1 : 24 * W2 ^ 2 * Rx ≤ 96 * ((W2 * Rm) * W2) := by
      have hm := mul_le_mul_of_nonneg_left hRx_le_Rm (by positivity : 0 ≤ 24 * W2 ^ 2)
      linarith only [hm, show 24 * W2 ^ 2 * (4 * Rm) = 96 * ((W2 * Rm) * W2) by ring]
    have h2 : (W2 * Rm) * W2 ≤ (100 * s ^ 2) * (s / 50) :=
      mul_le_mul hW2_Rm hW2_ub hW2_pos.le (by positivity)
    have h3 : 96 * ((100 * s ^ 2) * (s / 50)) ≤ 1 / 100 * s := by
      have hs2 : s ^ 2 ≤ (1 / 5000 : ℝ) ^ 2 := by nlinarith only [hs, hs_ub]
      nlinarith only [hs2, hs]
    have h4 : 24 * W2 ^ 2 * Rx ≤ 1 / 100 * s := by linarith only [h1, h2, h3]
    have hm := mul_le_mul_of_nonneg_right h4 hΔ_pos.le
    linarith only [hm, show 12 * W2 ^ 2 * (2 * Rx * Δ) = 24 * W2 ^ 2 * Rx * Δ by ring]
  have he_b0 : |2 * (b₀ * Δ - (y₁ * Rplus - y₂ * Rminus - 2 * K * Rminus * Rplus))| ≤
      1 / 100 * s * Δ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hRR : Rminus * Rplus ≤ 5 * Rm ^ 2 := by
      have := mul_le_mul hRminus_le hRplus_le hRplus_nn (by linarith only [hRm_ge])
      linarith only [this, sq_nonneg Rm]
    have h1 : 4 * εp * Rminus * Rplus ≤ 22 * s ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hRR hεp_nn
      linarith only [hm, hεp_Rm2]
    have h2 : 22 * s ^ 2 ≤ 1 / 100 * s := by nlinarith only [hs, hs_ub]
    have h3 : 1 / 100 * s ≤ 1 / 100 * s * Δ := by
      have hm := mul_le_mul_of_nonneg_left hΔ_lb (by positivity : 0 ≤ 1 / 100 * s)
      linarith only [hm]
    linarith only [hb0_eq, h1, h2, h3]
  have he_V : |2 * Rx * (V * Δ - (y₂ - y₁ + K * (Rplus + Rminus)))| ≤ 1 / 50 * s * Δ := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Rx)]
    have h1 : Δ + 2 * Rminus ≤ 7 * Rm := by
      linarith only [hΔ_def, hRplus_le, hRminus_le, hRminus_nn, hRm_ge]
    have h2 : Rx * (Δ + 2 * Rminus) ≤ 28 * Rm ^ 2 := by
      have hm := mul_le_mul hRx_le_Rm h1 (by linarith only [hΔ_pos, hRminus_nn])
        (by linarith only [hRm_ge])
      linarith only [hm]
    have h3 : 2 * Rx * (εp * (Δ + 2 * Rminus)) ≤ 62 * s ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h2 hεp_nn
      have hm' : 2 * Rx * (εp * (Δ + 2 * Rminus)) ≤ 56 * (εp * Rm ^ 2) := by
        have e1 : 2 * Rx * (εp * (Δ + 2 * Rminus)) = 2 * (εp * (Rx * (Δ + 2 * Rminus))) := by
          ring
        have e2 : εp * (28 * Rm ^ 2) = 28 * (εp * Rm ^ 2) := by ring
        linarith only [hm, e1, e2]
      linarith only [hm', hεp_Rm2, sq_nonneg s]
    have h4 := mul_le_mul_of_nonneg_left hV_eq (by positivity : 0 ≤ 2 * Rx)
    have h5 : 62 * s ^ 2 ≤ 1 / 50 * s := by nlinarith only [hs, hs_ub]
    have h6 : 1 / 50 * s ≤ 1 / 50 * s * Δ := by
      have hm := mul_le_mul_of_nonneg_left hΔ_lb (by positivity : 0 ≤ 1 / 50 * s)
      linarith only [hm]
    linarith only [h3, h4, h5, h6]
  have he_y : |2 * (y₁ * (Rplus - Rx) + y₂ * (Rx - Rminus))| ≤ 1 / 100 * s * Δ := by
    have hd1 : |Rplus - Rx| ≤ 4 := abs_le.mpr
      ⟨by linarith only [(abs_le.mp hRp_diff1).1, (abs_le.mp hRx_diff_m).2],
       by linarith only [(abs_le.mp hRp_diff1).2, (abs_le.mp hRx_diff_m).1]⟩
    have hd2 : |Rx - Rminus| ≤ 4 := abs_le.mpr
      ⟨by linarith only [(abs_le.mp hRx_diff_m).1, (abs_le.mp hRm_diff1).2],
       by linarith only [(abs_le.mp hRx_diff_m).2, (abs_le.mp hRm_diff1).1]⟩
    have p1 : |y₁ * (Rplus - Rx)| ≤ 4 * y₁ := by
      rw [abs_mul, abs_of_nonneg hy₁]; linarith only [mul_le_mul_of_nonneg_left hd1 hy₁]
    have p2 : |y₂ * (Rx - Rminus)| ≤ 4 * y₂ := by
      rw [abs_mul, abs_of_nonneg hy₂]; linarith only [mul_le_mul_of_nonneg_left hd2 hy₂]
    have ht := abs_add_le (y₁ * (Rplus - Rx)) (y₂ * (Rx - Rminus))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h3 : 1 / 100 * s ≤ 1 / 100 * s * Δ := by
      have hm := mul_le_mul_of_nonneg_left hΔ_lb (by positivity : 0 ≤ 1 / 100 * s)
      linarith only [hm]
    linarith only [ht, p1, p2, hysum, h3, hs]
  have he_K : |2 * K * (2 * Rminus * Rplus - Rx * (Rplus + Rminus) + x₀ * Rx * Δ)| ≤
      3 / 4 * s * Δ := by
    have hbr : |2 * Rminus * Rplus - Rx * (Rplus + Rminus) + x₀ * Rx * Δ| ≤
        30 + 2 * s ^ 2 * Rm ^ 2 :=
      two_far_bracket_bound hs hs_ub hy₁ hy₂ hysum hx₀_lb hx₀_ub ha0_ub
        hRm_ge hRm_ub_ρ hsRm_ub ha0_near hRm_diff1 hRp_diff1 hb0_tiny
    have heq : 2 * K * (2 * Rminus * Rplus - Rx * (Rplus + Rminus) + x₀ * Rx * Δ) =
        (2 * K) * (2 * Rminus * Rplus - Rx * (Rplus + Rminus) + x₀ * Rx * Δ) := by ring
    rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2K : 2 * |K| ≤ W2 := by linarith only [hK_abs]
    have hprod := mul_le_mul h2K hbr (abs_nonneg _) hW2_pos.le
    have hw1 : 30 * W2 ≤ 3100 * s ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hRm_ge hW2_pos.le
      linarith only [hm, hW2_Rm, sq_nonneg s]
    have hw2 : W2 * (2 * s ^ 2 * Rm ^ 2) ≤ 21000 * s ^ 3 := by
      have hid : W2 * (2 * s ^ 2 * Rm ^ 2) = 2 * ((W2 * Rm) * (s * Rm) * s) := by ring
      rw [hid]
      have hRm_nn : 0 ≤ Rm := by linarith only [hRm_ge]
      have hm := mul_le_mul hW2_Rm hsRm_ub (mul_nonneg hs.le hRm_nn)
        (mul_nonneg (by norm_num) (sq_nonneg s))
      have hm2 := mul_le_mul_of_nonneg_right hm hs.le
      have hsc2 : 2 * (100 * s ^ 2 * 101 * s) = 20200 * s ^ 3 := by ring
      have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs.le 3
      linarith only [hm2, hsc2, hs3]
    have hsc : 3100 * s ^ 2 + 21000 * s ^ 3 ≤ 3 / 4 * s := by
      have hs2 : s ^ 2 ≤ (1 / 5000 : ℝ) ^ 2 := by nlinarith only [hs, hs_ub]
      nlinarith only [hs2, hs, hs_ub]
    have hΔs : 3 / 4 * s ≤ 3 / 4 * s * Δ := by
      have hm := mul_le_mul_of_nonneg_left hΔ_lb
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) hs.le)
      linarith only [hm]
    linarith only [hprod, hw1, hw2, hsc, hΔs]
  have hprod_le : ((s - 2 * b₀) / (2 * Rx) - V + K * x₀) * (2 * Rx * Δ) ≤
      12 * W2 ^ 2 * (2 * Rx * Δ) :=
    mul_le_mul_of_nonneg_right hinc' (mul_nonneg (mul_nonneg (by norm_num) hRx_pos.le) hΔ_pos.le)
  have hsΔ_pos : 0 < s * Δ := mul_pos hs hΔ_pos
  linarith only [hmul_eq, hprod_le, hub_rhs, hsΔ_pos,
    (abs_le.mp he_b0).2, (abs_le.mp he_V).2, (abs_le.mp he_y).2, (abs_le.mp he_K).1]

private lemma two_far_W2_Rm_bound
    {a₀ b₀ s y₁ y₂ W2 H2 K V εp : ℝ}
    (hs : 0 < s) (hs_ub : s ≤ 1 / 5000)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hysum : y₁ + y₂ ≤ s / 10000)
    (hρ0_lb : 1 - 3 / 10000 * s ≤ rdist 0 0 a₀ b₀)
    (hρ0_ub : rdist 0 0 a₀ b₀ ≤ 100 / s)
    (hW2_pos : 0 < W2) (hW2_ub : W2 ≤ s / 50)
    (hW2_4H : W2 ≤ 4 * H2)
    (hK_abs : |K| ≤ 1 / 2 * W2)
    (hεp_nn : 0 ≤ εp) (hεp_ub : εp ≤ 1 / 5 * s * W2)
    (hΔ_lb : 1 ≤ rdist 1 y₂ a₀ b₀ - rdist (-1) y₁ a₀ b₀)
    (hb0_eq : |b₀ * (rdist 1 y₂ a₀ b₀ - rdist (-1) y₁ a₀ b₀) -
      (y₁ * rdist 1 y₂ a₀ b₀ - y₂ * rdist (-1) y₁ a₀ b₀ -
        2 * K * rdist (-1) y₁ a₀ b₀ * rdist 1 y₂ a₀ b₀)| ≤
      2 * εp * rdist (-1) y₁ a₀ b₀ * rdist 1 y₂ a₀ b₀)
    (hV_eq : |V * (rdist 1 y₂ a₀ b₀ - rdist (-1) y₁ a₀ b₀) -
      (y₂ - y₁ + K * (rdist 1 y₂ a₀ b₀ + rdist (-1) y₁ a₀ b₀))| ≤
      εp * ((rdist 1 y₂ a₀ b₀ - rdist (-1) y₁ a₀ b₀) + 2 * rdist (-1) y₁ a₀ b₀))
    (hmid_bot : 2 / 5 * H2 - 1 / 1000 * W2 ≤
      (rdist 0 (-s) a₀ b₀ - rdist 0 ((y₁ + y₂) / 2) a₀ b₀) +
      (s + (y₁ + y₂) / 2) * (V + s * W2 + 12 * W2 ^ 2)) :
    W2 * rdist 0 ((y₁ + y₂) / 2) a₀ b₀ ≤ 100 * s ^ 2 := by
  set ρ₀ := rdist 0 0 a₀ b₀
  set ym := (y₁ + y₂) / 2 with hym_def
  set Rminus := rdist (-1) y₁ a₀ b₀
  set Rplus := rdist 1 y₂ a₀ b₀
  set Rm := rdist 0 ym a₀ b₀
  set Δ := Rplus - Rminus with hΔ_def
  set Rs := rdist 0 (-s) a₀ b₀
  have hym_nn : 0 ≤ ym := by linarith only [hym_def, hy₁, hy₂]
  have hym_ub : ym ≤ s / 20000 := by linarith only [hym_def, hysum]
  have hRminus_nn : 0 ≤ Rminus := rdist_nonneg _ _ _ _
  have hRplus_nn : 0 ≤ Rplus := rdist_nonneg _ _ _ _
  have hRm_ge : 99 / 100 ≤ Rm := by
    have h := (abs_le.mp (rdist_add_lip 0 0 0 ym a₀ b₀)).2
    rw [sub_self, abs_zero, zero_add, zero_sub, abs_neg, abs_of_nonneg hym_nn] at h
    change ρ₀ - Rm ≤ ym at h
    linarith only [h, hρ0_lb, hym_ub, hs_ub]
  have hRm_pos : 0 < Rm := by linarith only [hRm_ge]
  have hRm_ub_ρ : Rm ≤ ρ₀ + s := by
    have h := (abs_le.mp (rdist_add_lip 0 ym 0 0 a₀ b₀)).2
    rw [sub_self, abs_zero, zero_add, sub_zero, abs_of_nonneg hym_nn] at h
    change Rm - ρ₀ ≤ ym at h
    linarith only [h, hym_ub, hs]
  have hsRm_ub : s * Rm ≤ 101 := by
    have hsρ : s * ρ₀ ≤ 100 := (le_div_iff₀' hs).mp hρ0_ub
    have hm := mul_le_mul_of_nonneg_left hRm_ub_ρ hs.le
    nlinarith only [hm, hsρ, hs, hs_ub]
  have hRm_d : |Rminus - Rm| ≤ 11 / 10 := (rdist_add_lip (-1) y₁ 0 ym a₀ b₀).trans (by
    have h1 : |(-1 : ℝ) - 0| = 1 := by norm_num
    have h2 : |y₁ - ym| ≤ s := abs_le.mpr
      ⟨by linarith only [hy₁, hym_ub, hs], by linarith only [hym_nn, hy₂, hysum, hs]⟩
    linarith only [h1, h2, hs_ub])
  have hRp_d : |Rplus - Rm| ≤ 11 / 10 := (rdist_add_lip 1 y₂ 0 ym a₀ b₀).trans (by
    have h1 : |(1 : ℝ) - 0| = 1 := by norm_num
    have h2 : |y₂ - ym| ≤ s := abs_le.mpr
      ⟨by linarith only [hy₂, hym_ub, hs], by linarith only [hym_nn, hy₁, hysum, hs]⟩
    linarith only [h1, h2, hs_ub])
  have hRminus_le : Rminus ≤ 22 / 10 * Rm := by linarith only [(abs_le.mp hRm_d).2, hRm_ge]
  have hRplus_le : Rplus ≤ 22 / 10 * Rm := by linarith only [(abs_le.mp hRp_d).2, hRm_ge]
  have hRs_d : |Rs - Rm| ≤ s + ym := by
    have h := rdist_add_lip 0 (-s) 0 ym a₀ b₀
    have ha : |-s - ym| = s + ym := by rw [abs_of_neg (by linarith only [hs, hym_nn])]; ring
    rwa [sub_self, abs_zero, zero_add, ha] at h
  have hRs_pos : 0 < Rs + Rm := by linarith only [(abs_le.mp hRs_d).1, hRm_ge, hs_ub, hym_ub]
  have hid0 : Rs - Rm = (s + ym) * ((s - ym + 2 * b₀) / (Rs + Rm)) := by
    have h1 := rdist_sq 0 (-s) a₀ b₀; have h2 := rdist_sq 0 ym a₀ b₀
    change Rs ^ 2 = _ at h1; change Rm ^ 2 = _ at h2
    field_simp; linarith only [h1, h2]
  have hb0_diff : 2 * b₀ / (Rs + Rm) - b₀ / Rm ≤ s / Rm := by
    have heq : 2 * b₀ / (Rs + Rm) - b₀ / Rm =
        b₀ * (Rm - Rs) / ((Rs + Rm) * Rm) := by
      have : Rm ≠ 0 := hRm_pos.ne'
      field_simp; ring
    rw [heq, div_le_div_iff₀ (mul_pos hRs_pos hRm_pos) hRm_pos]
    have h1 : |Rm - Rs| ≤ s + ym := by rwa [abs_sub_comm]
    have h2 : |b₀| ≤ Rm + ym := by
      have hms := rdist_sq 0 ym a₀ b₀; change Rm ^ 2 = _ at hms
      have hyb : |ym - b₀| ≤ Rm :=
        abs_le_of_sq_le_sq (by nlinarith only [hms, sq_nonneg (0 - a₀)]) hRm_pos.le
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp hyb).2, hym_nn],
        by linarith only [(abs_le.mp hyb).1]⟩
    have h3 : b₀ * (Rm - Rs) ≤ (Rm + ym) * (s + ym) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity))
    have h4 : (Rm + ym) * (s + ym) ≤ s * (Rs + Rm) := by
      nlinarith only [(abs_le.mp hRs_d).1, hRm_ge, hs, hs_ub, hym_nn, hym_ub]
    nlinarith only [h3, h4, hRm_pos]
  have hsy_ub : (s - ym) / (Rs + Rm) ≤ s / Rm := by
    rw [div_le_div_iff₀ hRs_pos hRm_pos]
    nlinarith only [(abs_le.mp hRs_d).1, hRm_ge, hs, hs_ub, hym_nn, hym_ub]
  have hVb : V + b₀ / Rm ≤ s / (10 * Rm) + 4 * W2 + 15 * εp * Rm := by
    have hcomb : (V + b₀ / Rm) * (Δ * Rm) =
        (V * Δ - (y₂ - y₁ + K * (Rplus + Rminus))) * Rm +
        (b₀ * Δ - (y₁ * Rplus - y₂ * Rminus - 2 * K * Rminus * Rplus)) +
        (y₂ * (Rm - Rminus) + y₁ * (Rplus - Rm)) +
        K * (Rplus * (Rm - Rminus) - Rminus * (Rplus - Rm)) := by
      have : Rm ≠ 0 := hRm_pos.ne'
      field_simp; ring
    have ht1 : (V * Δ - (y₂ - y₁ + K * (Rplus + Rminus))) * Rm ≤
        εp * (Δ + 2 * Rminus) * Rm :=
      mul_le_mul_of_nonneg_right (abs_le.mp hV_eq).2 hRm_pos.le
    have ht2 := (abs_le.mp hb0_eq).2
    have ht3 : y₂ * (Rm - Rminus) + y₁ * (Rplus - Rm) ≤ s / 10 * Δ := by
      have p1 := mul_le_mul_of_nonneg_left (neg_le.mp (abs_le.mp hRm_d).1) hy₂
      have p2 := mul_le_mul_of_nonneg_left (abs_le.mp hRp_d).2 hy₁
      have p3 := mul_le_mul_of_nonneg_left hΔ_lb
        (mul_nonneg hs.le (by norm_num : (0 : ℝ) ≤ 1 / 10))
      linarith only [p1, p2, p3, hysum, hs, show Rm - Rminus = -(Rminus - Rm) by ring,
        show s * (1 / 10) * Δ = s / 10 * Δ by ring]
    have ht4 : K * (Rplus * (Rm - Rminus) - Rminus * (Rplus - Rm)) ≤ 4 * W2 * (Δ * Rm) := by
      have hbr : |Rplus * (Rm - Rminus) - Rminus * (Rplus - Rm)| ≤ 7 * Rm := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hRplus_nn, abs_of_nonneg hRminus_nn,
          abs_sub_comm Rm Rminus]
        nlinarith only [hRplus_le, hRminus_le, hRm_d, hRp_d,
          abs_nonneg (Rminus - Rm), abs_nonneg (Rplus - Rm), hRm_pos]
      have hp : K * (Rplus * (Rm - Rminus) - Rminus * (Rplus - Rm)) ≤ 7 / 2 * (W2 * Rm) := by
        have h1 : |K * (Rplus * (Rm - Rminus) - Rminus * (Rplus - Rm))| ≤
            1 / 2 * W2 * (7 * Rm) := by
          rw [abs_mul]
          exact mul_le_mul hK_abs hbr (abs_nonneg _)
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hW2_pos.le)
        have h2 := (le_abs_self _).trans h1
        linarith only [h2, show 1 / 2 * W2 * (7 * Rm) = 7 / 2 * (W2 * Rm) by ring]
      have hm := mul_le_mul_of_nonneg_left hΔ_lb (mul_nonneg hW2_pos.le hRm_pos.le)
      linarith only [hp, hm, mul_nonneg hW2_pos.le hRm_pos.le,
        show (W2 * Rm) * Δ = W2 * (Δ * Rm) by ring]
    have hε_c : εp * (Δ + 2 * Rminus) * Rm + 2 * εp * Rminus * Rplus ≤
        15 * εp * Rm * (Δ * Rm) := by
      have g1 : Δ + 2 * Rminus ≤ 44 / 10 * Rm := by
        linarith only [hΔ_def, hRplus_le, hRminus_le]
      have g2 : Rminus * Rplus ≤ 5 * Rm ^ 2 := by
        have := mul_le_mul hRminus_le hRplus_le hRplus_nn (by linarith only [hRm_pos])
        linarith only [this, sq_nonneg Rm]
      have p1 : εp * (Δ + 2 * Rminus) * Rm ≤ 5 * (εp * Rm ^ 2) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g1 hεp_nn) hRm_pos.le
        linarith only [this, mul_nonneg hεp_nn (sq_nonneg Rm),
          show εp * (44 / 10 * Rm) * Rm = 44 / 10 * (εp * Rm ^ 2) by ring]
      have p2 : 2 * εp * Rminus * Rplus ≤ 10 * (εp * Rm ^ 2) := by
        have := mul_le_mul_of_nonneg_left g2 hεp_nn
        linarith only [this, show 2 * εp * Rminus * Rplus = 2 * (εp * (Rminus * Rplus)) by ring]
      have p3 := mul_le_mul_of_nonneg_left hΔ_lb (mul_nonneg hεp_nn (sq_nonneg Rm))
      linarith only [p1, p2, p3, show εp * Rm ^ 2 * Δ = εp * Rm * (Δ * Rm) by ring]
    have hsc : s / (10 * Rm) * (Δ * Rm) = s / 10 * Δ := by
      have : Rm ≠ 0 := hRm_pos.ne'
      field_simp
    have hΔp : 0 < Δ * Rm := mul_pos (by linarith only [hΔ_lb]) hRm_pos
    have htot : (V + b₀ / Rm) * (Δ * Rm) ≤
        (s / (10 * Rm) + 4 * W2 + 15 * εp * Rm) * (Δ * Rm) := by
      have hexp : (s / (10 * Rm) + 4 * W2 + 15 * εp * Rm) * (Δ * Rm) =
          s / (10 * Rm) * (Δ * Rm) + 4 * W2 * (Δ * Rm) + 15 * εp * Rm * (Δ * Rm) := by ring
      linarith only [hcomb, ht1, ht2, ht3, ht4, hε_c, hsc, hexp]
    exact le_of_mul_le_mul_right htot hΔp
  have hsum_step : Rs - Rm + (s + ym) * (V + s * W2 + 12 * W2 ^ 2) ≤
      (s + ym) * (21 / 10 * (s / Rm) + 5 * W2 + 15 * εp * Rm) := by
    rw [hid0, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by linarith only [hs, hym_nn])
    have h1 : s * W2 + 12 * W2 ^ 2 ≤ W2 := by nlinarith only [hW2_pos, hW2_ub, hs_ub]
    have h2 : s / (10 * Rm) = 1 / 10 * (s / Rm) := by ring
    have h3 : (s - ym + 2 * b₀) / (Rs + Rm) + (V + s * W2 + 12 * W2 ^ 2) =
        (s - ym) / (Rs + Rm) + (2 * b₀ / (Rs + Rm) - b₀ / Rm) + (V + b₀ / Rm) +
        (s * W2 + 12 * W2 ^ 2) := by ring
    linarith only [h3, hsy_ub, hb0_diff, hVb, h1, h2]
  have hsy_ub2 : s + ym ≤ 11 / 10 * s := by linarith only [hym_ub, hs]
  have hnn_r : 0 ≤ 21 / 10 * (s / Rm) + 5 * W2 + 15 * εp * Rm := by
    have n1 : 0 ≤ s / Rm := div_nonneg hs.le hRm_pos.le
    have n2 : 0 ≤ εp * Rm := mul_nonneg hεp_nn hRm_pos.le
    linarith only [n1, n2, hW2_pos]
  have hprod := mul_le_mul_of_nonneg_right hsy_ub2 hnn_r
  have hsW_small : (11 / 10 * s) * (5 * W2) ≤ 1 / 200 * W2 := by
    nlinarith only [hs, hs_ub, hW2_pos]
  have hsε_small : (11 / 10 * s) * (15 * εp * Rm) ≤ 67 / 1000 * W2 := by
    have hid : (11 / 10 * s) * (15 * εp * Rm) = 165 / 10 * ((s * Rm) * εp) := by ring
    rw [hid]
    have hm := mul_le_mul hsRm_ub hεp_ub hεp_nn (by norm_num : (0 : ℝ) ≤ 101)
    have hsc2 : 165 / 10 * (101 * (1 / 5 * s * W2)) = 3333 / 10 * (s * W2) := by ring
    have hsW : s * W2 ≤ 1 / 5000 * W2 := mul_le_mul_of_nonneg_right hs_ub hW2_pos.le
    linarith only [hm, hsc2, hsW, hW2_pos]
  have h9 : 99 / 1000 * W2 ≤ 2 / 5 * H2 - 1 / 1000 * W2 := by linarith only [hW2_4H]
  have hcomb2 : 25 / 1000 * W2 ≤ 231 / 100 * (s ^ 2 / Rm) := by
    have hex : (11 / 10 * s) * (21 / 10 * (s / Rm) + 5 * W2 + 15 * εp * Rm) =
        231 / 100 * (s ^ 2 / Rm) + (11 / 10 * s) * (5 * W2) + (11 / 10 * s) * (15 * εp * Rm) := by
      ring
    linarith only [h9, hmid_bot, hsum_step, hprod, hex, hsW_small, hsε_small, hW2_pos]
  have hm := mul_le_mul_of_nonneg_right hcomb2 hRm_pos.le
  have hsr : s ^ 2 / Rm * Rm = s ^ 2 := div_mul_cancel₀ _ hRm_pos.ne'
  have hrew : 231 / 100 * (s ^ 2 / Rm) * Rm = 231 / 100 * (s ^ 2 / Rm * Rm) := by ring
  rw [hrew, hsr] at hm
  linarith only [hm, sq_nonneg s, show 25 / 1000 * W2 * Rm = 25 / 1000 * (W2 * Rm) by ring]

-- Top-increment helper for Subcase 2A
private lemma two_far_top_inc {a b : Fin 3 → ℝ} {r s x₀ : ℝ}
    (hs : 0 < s) (hs_ub : s ≤ 1 / 5000)
    (hx₀_lb : -1 + 9000 * s ≤ x₀) (hx₀_ub : x₀ ≤ 1 - 9000 * s)
    (ha0_ub : a 0 ≤ -1 + 3 / 2500 * s)
    (hρ₁_1k : 1000 ≤ rdist 0 0 (a 1) (b 1)) (hρ₂_1k : 1000 ≤ rdist 0 0 (a 2) (b 2))
    (hq : Gsum a b x₀ s ≤ r) (hq0 : r ≤ Gsum a b x₀ 0) :
    let ρ₁ := rdist 0 0 (a 1) (b 1)
    let ρ₂ := rdist 0 0 (a 2) (b 2)
    let V := b 1 / ρ₁ + b 2 / ρ₂
    let K := -((a 1 / ρ₁) * (b 1 / ρ₁) / ρ₁) - (a 2 / ρ₂) * (b 2 / ρ₂) / ρ₂
    let W2 := 1 / ρ₁ + 1 / ρ₂
    (s - 2 * b 0) / (rdist x₀ s (a 0) (b 0) + rdist x₀ 0 (a 0) (b 0)) - V + K * x₀ ≤
      12 * W2 ^ 2 := by
  intro ρ₁ ρ₂ V K W2
  have hρ₁_pos : 0 < ρ₁ := by linarith only [hρ₁_1k]
  have hρ₂_pos : 0 < ρ₂ := by linarith only [hρ₂_1k]
  set c₁ := a 1 / ρ₁; set σ₁ := b 1 / ρ₁ with hσ₁_d
  set c₂ := a 2 / ρ₂; set σ₂ := b 2 / ρ₂ with hσ₂_d
  have hσ1 : |σ₁| ≤ 1 := by
    have h := rdist_sq 0 0 (a 1) (b 1); change ρ₁ ^ 2 = _ at h
    refine abs_le_of_sq_le_sq ?_ zero_le_one
    rw [one_pow, hσ₁_d, div_pow, div_le_one (sq_pos_of_pos hρ₁_pos)]
    nlinarith only [h, sq_nonneg (a 1)]
  have hσ2 : |σ₂| ≤ 1 := by
    have h := rdist_sq 0 0 (a 2) (b 2); change ρ₂ ^ 2 = _ at h
    refine abs_le_of_sq_le_sq ?_ zero_le_one
    rw [one_pow, hσ₂_d, div_pow, div_le_one (sq_pos_of_pos hρ₂_pos)]
    nlinarith only [h, sq_nonneg (a 2)]
  have hEp : 8 * (|σ₁| + 2 * s) / ρ₁ ^ 2 + 8 * (|σ₂| + 2 * s) / ρ₂ ^ 2 ≤ 12 * W2 ^ 2 := by
    have d1 := div_le_div_of_nonneg_right (by linarith only [hσ1, hs_ub] : 8 * (|σ₁| + 2 * s) ≤ 12) (sq_nonneg ρ₁)
    have d2 := div_le_div_of_nonneg_right (by linarith only [hσ2, hs_ub] : 8 * (|σ₂| + 2 * s) ≤ 12) (sq_nonneg ρ₂)
    have hsq : 1 / ρ₁ ^ 2 + 1 / ρ₂ ^ 2 ≤ W2 ^ 2 := by
      have hid : W2 ^ 2 - (1 / ρ₁ ^ 2 + 1 / ρ₂ ^ 2) = 2 * (1 / ρ₁) * (1 / ρ₂) := by
        change (1 / ρ₁ + 1 / ρ₂) ^ 2 - _ = _; ring
      linarith only [hid, show 0 ≤ 2 * (1 / ρ₁) * (1 / ρ₂) by positivity]
    linarith only [d1, d2, hsq, show 12 / ρ₁ ^ 2 + 12 / ρ₂ ^ 2 = 12 * (1 / ρ₁ ^ 2 + 1 / ρ₂ ^ 2) by ring]
  have hsp : 0 < rdist x₀ s (a 0) (b 0) + rdist x₀ 0 (a 0) (b 0) := by
    have h1 := rdist_sq x₀ 0 (a 0) (b 0)
    have hxp : 0 < x₀ - a 0 := by linarith only [hx₀_lb, ha0_ub, hs]
    have hrp : 0 < rdist x₀ 0 (a 0) (b 0) := by
      nlinarith only [h1, sq_nonneg (0 - b 0), rdist_nonneg x₀ 0 (a 0) (b 0), hxp]
    linarith only [hrp, rdist_nonneg x₀ s (a 0) (b 0)]
  have hd0 : rdist x₀ s (a 0) (b 0) - rdist x₀ 0 (a 0) (b 0) =
      s * ((s - 2 * b 0) / (rdist x₀ s (a 0) (b 0) + rdist x₀ 0 (a 0) (b 0))) := by
    have h1 := rdist_sq x₀ s (a 0) (b 0); have h2 := rdist_sq x₀ 0 (a 0) (b 0)
    field_simp; linarith only [h1, h2]
  have hx1 : |x₀| ≤ 1 := abs_le.mpr ⟨by linarith only [hx₀_lb, hs], by linarith only [hx₀_ub, hs]⟩
  have h0s : |(0 : ℝ)| ≤ 2 * s := by rw [abs_zero]; linarith only [hs]
  have hss : |s| ≤ 2 * s := by rw [abs_of_pos hs]; linarith only [hs]
  have gv1 := (abs_le.mp (far_vert_inc hρ₁_1k hx1 hs hs_ub h0s hss)).1
  have gv2 := (abs_le.mp (far_vert_inc hρ₂_1k hx1 hs hs_ub h0s hss)).1
  rw [sub_zero, abs_of_pos hs] at gv1 gv2
  have herr := mul_le_mul_of_nonneg_left hEp hs.le
  have hle0 : Gsum a b x₀ s - Gsum a b x₀ 0 ≤ 0 := by linarith only [hq, hq0]
  have hsp2 : Gsum a b x₀ s - Gsum a b x₀ 0 =
      (rdist x₀ s (a 0) (b 0) - rdist x₀ 0 (a 0) (b 0)) +
      (rdist x₀ s (a 1) (b 1) - rdist x₀ 0 (a 1) (b 1)) +
      (rdist x₀ s (a 2) (b 2) - rdist x₀ 0 (a 2) (b 2)) := by
    simp only [Gsum, Fin.sum_univ_three]; ring
  set M2 := c₁ ^ 2 / ρ₁ + c₂ ^ 2 / ρ₂
  have hm2nn : 0 ≤ 1 / 2 * M2 * s ^ 2 := by positivity
  have hlin : s * (-σ₁ - c₁ * σ₁ * x₀ / ρ₁ + c₁ ^ 2 * ((0 + s) / 2) / ρ₁) +
      s * (-σ₂ - c₂ * σ₂ * x₀ / ρ₂ + c₂ ^ 2 * ((0 + s) / 2) / ρ₂) =
      s * (-V + K * x₀) + 1 / 2 * M2 * s ^ 2 := by
    change _ = s * (-(σ₁ + σ₂) + (-(c₁ * σ₁ / ρ₁) - c₂ * σ₂ / ρ₂) * x₀) +
      1 / 2 * (c₁ ^ 2 / ρ₁ + c₂ ^ 2 / ρ₂) * s ^ 2
    ring
  have hmul : s * ((s - 2 * b 0) / (rdist x₀ s (a 0) (b 0) + rdist x₀ 0 (a 0) (b 0)) -
      V + K * x₀) ≤ s * (12 * W2 ^ 2) := by
    linarith only [hle0, hsp2, hd0, gv1, gv2, hlin, hm2nn, herr,
      show s * (8 * (|σ₁| + 2 * s) / ρ₁ ^ 2 + 8 * (|σ₂| + 2 * s) / ρ₂ ^ 2) =
        8 * s * (|σ₁| + 2 * s) / ρ₁ ^ 2 + 8 * s * (|σ₂| + 2 * s) / ρ₂ ^ 2 by ring]
  exact le_of_mul_le_mul_left hmul hs

-- Complete Subcase 2A: focus 0 near (a₀ ≤ 0, ρ₀ ≤ 100/s), foci 1 and 2 far (100/s < ρ₁, ρ₂)
private lemma kill_two_far (a b : Fin 3 → ℝ) (r s y₁ y₂ x₀ : ℝ)
    (hs : 0 < s) (hs_ub : s ≤ 1 / 5000)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hysum : y₁ + y₂ ≤ s / 10000)
    (hx₀_lb : -1 + 9000 * s ≤ x₀) (hx₀_ub : x₀ ≤ 1 - 9000 * s)
    (hp₁ : Gsum a b (-1) y₁ ≤ r) (hp₂ : Gsum a b 1 y₂ ≤ r) (hq : Gsum a b x₀ s ≤ r)
    (hmin₁ : ∀ y : ℝ, r ≤ Gsum a b (-1) y)
    (hmin₂ : ∀ y : ℝ, r ≤ Gsum a b 1 y)
    (hbot : r ≤ Gsum a b 0 (-s))
    (hq0 : r ≤ Gsum a b x₀ 0)
    (hbal : |Gsum a b 1 0 - Gsum a b (-1) 0| ≤ 3 / 10000 * s)
    (hρ0_lb : 1 - 3 / 10000 * s ≤ rdist 0 0 (a 0) (b 0))
    (hρ0_ub : rdist 0 0 (a 0) (b 0) ≤ 100 / s)
    (ha0_ub : a 0 ≤ -1 + 3 / 2500 * s)
    (hb0_near : |b 0| ≤ 1 / 3 * rdist 0 0 (a 0) (b 0))
    (ha0_near : 9 / 10 * rdist 0 0 (a 0) (b 0) ≤ -a 0)
    (hδ0_lb : 4 / 5 < (rdist 1 0 (a 0) (b 0) - rdist (-1) 0 (a 0) (b 0)) / 2)
    (hfar1 : 100 / s < rdist 0 0 (a 1) (b 1))
    (hfar2 : 100 / s < rdist 0 0 (a 2) (b 2)) : False := by
  set ρ₀ := rdist 0 0 (a 0) (b 0)
  set ρ₁ := rdist 0 0 (a 1) (b 1)
  set ρ₂ := rdist 0 0 (a 2) (b 2)
  have h500k : (500000 : ℝ) ≤ 100 / s := by rw [le_div_iff₀ hs]; linarith only [hs_ub]
  have hρ₁_1k : 1000 ≤ ρ₁ := by linarith only [h500k, hfar1]
  have hρ₂_1k : 1000 ≤ ρ₂ := by linarith only [h500k, hfar2]
  have hρ₁_pos : 0 < ρ₁ := by linarith only [hρ₁_1k]
  have hρ₂_pos : 0 < ρ₂ := by linarith only [hρ₂_1k]
  have hinv1 : 1 / ρ₁ ≤ s / 100 := by
    rw [div_le_div_iff₀ hρ₁_pos (by norm_num : (0 : ℝ) < 100)]
    linarith only [(div_lt_iff₀ hs).mp hfar1]
  have hinv2 : 1 / ρ₂ ≤ s / 100 := by
    rw [div_le_div_iff₀ hρ₂_pos (by norm_num : (0 : ℝ) < 100)]
    linarith only [(div_lt_iff₀ hs).mp hfar2]
  set c₁ := a 1 / ρ₁; set σ₁ := b 1 / ρ₁
  set c₂ := a 2 / ρ₂; set σ₂ := b 2 / ρ₂
  have hcs1 : c₁ ^ 2 + σ₁ ^ 2 = 1 := by
    have h := rdist_sq 0 0 (a 1) (b 1); change ρ₁ ^ 2 = _ at h
    have hne := hρ₁_pos.ne'; simp only [c₁, σ₁]; field_simp; linarith only [h]
  have hcs2 : c₂ ^ 2 + σ₂ ^ 2 = 1 := by
    have h := rdist_sq 0 0 (a 2) (b 2); change ρ₂ ^ 2 = _ at h
    have hne := hρ₂_pos.ne'; simp only [c₂, σ₂]; field_simp; linarith only [h]
  have hσ1_le1 : |σ₁| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith only [hcs1, sq_nonneg c₁]) zero_le_one
  have hσ2_le1 : |σ₂| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith only [hcs2, sq_nonneg c₂]) zero_le_one
  set W2 := 1 / ρ₁ + 1 / ρ₂ with hW2_def
  set H2 := σ₁ ^ 2 / ρ₁ + σ₂ ^ 2 / ρ₂ with hH2_def
  set M2 := c₁ ^ 2 / ρ₁ + c₂ ^ 2 / ρ₂ with hM2_def
  set V := σ₁ + σ₂ with hV_def
  set K := -(c₁ * σ₁ / ρ₁) - c₂ * σ₂ / ρ₂ with hK_def
  set εp := 9 * W2 ^ 2 + s / 10000 * W2 with hεp_def
  have hW2_pos : 0 < W2 := add_pos (one_div_pos.mpr hρ₁_pos) (one_div_pos.mpr hρ₂_pos)
  have hW2_ub : W2 ≤ s / 50 := by linarith only [hW2_def, hinv1, hinv2]
  have hM2_nn : 0 ≤ M2 := add_nonneg (div_nonneg (sq_nonneg _) hρ₁_pos.le)
    (div_nonneg (sq_nonneg _) hρ₂_pos.le)
  have hM2_le : M2 ≤ W2 := add_le_add
    (div_le_div_of_nonneg_right (by nlinarith only [hcs1, sq_nonneg σ₁]) hρ₁_pos.le)
    (div_le_div_of_nonneg_right (by nlinarith only [hcs2, sq_nonneg σ₂]) hρ₂_pos.le)
  have hK_abs : |K| ≤ 1 / 2 * W2 := by
    have h1 : |c₁ * σ₁| ≤ 1 / 2 := abs_le.mpr
      ⟨by nlinarith only [hcs1, sq_nonneg (c₁ + σ₁)],
       by nlinarith only [hcs1, sq_nonneg (c₁ - σ₁)]⟩
    have h2 : |c₂ * σ₂| ≤ 1 / 2 := abs_le.mpr
      ⟨by nlinarith only [hcs2, sq_nonneg (c₂ + σ₂)],
       by nlinarith only [hcs2, sq_nonneg (c₂ - σ₂)]⟩
    have heq : K = -(c₁ * σ₁) / ρ₁ + -(c₂ * σ₂) / ρ₂ := by rw [hK_def]; ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_neg, abs_neg, abs_of_pos hρ₁_pos, abs_of_pos hρ₂_pos]
    have d1 := div_le_div_of_nonneg_right h1 hρ₁_pos.le
    have d2 := div_le_div_of_nonneg_right h2 hρ₂_pos.le
    linarith only [hW2_def, d1, d2, show (1 / 2 : ℝ) / ρ₁ + (1 / 2) / ρ₂ = 1 / 2 * (1 / ρ₁ + 1 / ρ₂) by ring]
  have hE_pair9 : 8 * (|σ₁| + 2 * s) / ρ₁ ^ 2 + 8 * (|σ₂| + 2 * s) / ρ₂ ^ 2 ≤ 9 * W2 ^ 2 := by
    have d1 := div_le_div_of_nonneg_right
      (by linarith only [hσ1_le1, hs_ub] : 8 * (|σ₁| + 2 * s) ≤ 9) (sq_nonneg ρ₁)
    have d2 := div_le_div_of_nonneg_right
      (by linarith only [hσ2_le1, hs_ub] : 8 * (|σ₂| + 2 * s) ≤ 9) (sq_nonneg ρ₂)
    have hsq : 1 / ρ₁ ^ 2 + 1 / ρ₂ ^ 2 ≤ W2 ^ 2 := by
      have hid : W2 ^ 2 - (1 / ρ₁ ^ 2 + 1 / ρ₂ ^ 2) = 2 * (1 / ρ₁) * (1 / ρ₂) := by
        rw [hW2_def]; ring
      have hnn : 0 ≤ 2 * (1 / ρ₁) * (1 / ρ₂) := by positivity
      linarith only [hid, hnn]
    linarith only [d1, d2, hsq, show 9 / ρ₁ ^ 2 + 9 / ρ₂ ^ 2 = 9 * (1 / ρ₁ ^ 2 + 1 / ρ₂ ^ 2) by ring]
  have hE_pair : 8 * (|σ₁| + 2 * s) / ρ₁ ^ 2 + 8 * (|σ₂| + 2 * s) / ρ₂ ^ 2 ≤ 12 * W2 ^ 2 :=
    hE_pair9.trans (by nlinarith only [sq_nonneg W2])
  have hεp_nn : 0 ≤ εp := by rw [hεp_def]; positivity
  have hεp_ub : εp ≤ 1 / 5 * s * W2 := by
    have h1 : W2 ^ 2 ≤ s / 50 * W2 := by nlinarith only [hW2_pos, hW2_ub]
    have hsW : 0 ≤ s * W2 := mul_nonneg hs.le hW2_pos.le
    linarith only [hεp_def, h1, hsW]
  -- Endpoint derivative helper at x ∈ {-1, 1}
  have hend : ∀ x y : ℝ, |x| ≤ 1 → 0 ≤ y → y ≤ s / 10000 →
      (∀ t : ℝ, Gsum a b x y ≤ Gsum a b x t) → rdist x y (a 0) (b 0) ≠ 0 →
      |V - K * x - (y - b 0) / rdist x y (a 0) (b 0)| ≤ εp := by
    intro x y hx hy0 hys hmin hnz0
    have hy1 : |y| ≤ 1 := abs_le.mpr ⟨by linarith only [hy0], by linarith only [hys, hs_ub]⟩
    have hf1 := far_psi_approx hρ₁_1k hx hy1
    have hf2 := far_psi_approx hρ₂_1k hx hy1
    have h0 := gsum_deriv_y_eq_zero hmin (fun i => by
      fin_cases i
      · exact hnz0
      · exact hf1.2
      · exact hf2.2)
    rw [Fin.sum_univ_three] at h0
    set e1 := (y - b 1) / rdist x y (a 1) (b 1) - (-σ₁ - c₁ * σ₁ * x / ρ₁ + c₁ ^ 2 * y / ρ₁)
    set e2 := (y - b 2) / rdist x y (a 2) (b 2) - (-σ₂ - c₂ * σ₂ * x / ρ₂ + c₂ ^ 2 * y / ρ₂)
    have hid : V - K * x - (y - b 0) / rdist x y (a 0) (b 0) = e1 + e2 + M2 * y := by
      have hsum : (y - b 0) / rdist x y (a 0) (b 0) +
          (e1 + (-σ₁ - c₁ * σ₁ * x / ρ₁ + c₁ ^ 2 * y / ρ₁)) +
          (e2 + (-σ₂ - c₂ * σ₂ * x / ρ₂ + c₂ ^ 2 * y / ρ₂)) = 0 := by
        convert h0 using 2 <;> ring
      rw [hV_def, hK_def, hM2_def]
      linarith only [hsum, show (-(c₁ * σ₁ / ρ₁) - c₂ * σ₂ / ρ₂) * x =
        -(c₁ * σ₁ * x / ρ₁) - c₂ * σ₂ * x / ρ₂ by ring,
        show (c₁ ^ 2 / ρ₁ + c₂ ^ 2 / ρ₂) * y = c₁ ^ 2 * y / ρ₁ + c₂ ^ 2 * y / ρ₂ by ring]
    rw [hid]
    have ht := (abs_add_le (e1 + e2) (M2 * y)).trans
      (add_le_add (abs_add_le e1 e2) (le_refl _))
    have b1 : |e1| ≤ 8 * (|σ₁| + 2 * s) / ρ₁ ^ 2 := hf1.1.trans
      (div_le_div_of_nonneg_right (by rw [abs_of_nonneg hy0]; linarith only [hys, hs]) (sq_nonneg _))
    have b2 : |e2| ≤ 8 * (|σ₂| + 2 * s) / ρ₂ ^ 2 := hf2.1.trans
      (div_le_div_of_nonneg_right (by rw [abs_of_nonneg hy0]; linarith only [hys, hs]) (sq_nonneg _))
    have b3 : |M2 * y| ≤ s / 10000 * W2 := by
      rw [abs_of_nonneg (mul_nonneg hM2_nn hy0)]
      have := mul_le_mul hM2_le hys hy0 hW2_pos.le
      linarith only [this]
    linarith only [ht, b1, b2, b3, hE_pair9, hεp_def]
  set Rminus := rdist (-1) y₁ (a 0) (b 0)
  set Rplus := rdist 1 y₂ (a 0) (b 0)
  set Δ := Rplus - Rminus with hΔ_def
  have hRminus_nn : 0 ≤ Rminus := rdist_nonneg _ _ _ _
  have hRp_ge : 1 - a 0 ≤ Rplus := by
    have h := rdist_sq 1 y₂ (a 0) (b 0); change Rplus ^ 2 = _ at h
    nlinarith only [h, sq_nonneg (y₂ - b 0), rdist_nonneg 1 y₂ (a 0) (b 0), ha0_ub, hs_ub]
  have hRp_pos : 0 < Rplus := by linarith only [hRp_ge, ha0_ub, hs_ub]
  have heq_plus : |V - K - (y₂ - b 0) / Rplus| ≤ εp := by
    have h := hend 1 y₂ (by norm_num) hy₂ (by linarith only [hy₁, hysum])
      (fun t => hp₂.trans (hmin₂ t)) hRp_pos.ne'
    rwa [mul_one] at h
  -- Prove 1 ≤ Δ
  have hΔ_lb : 1 ≤ Δ := by
    have hid : Δ * (Rplus + Rminus) = -4 * a 0 + (y₂ - y₁) * (y₂ + y₁ - 2 * b 0) := by
      have h1 := rdist_sq 1 y₂ (a 0) (b 0); have h2 := rdist_sq (-1) y₁ (a 0) (b 0)
      change Rplus ^ 2 = _ at h1; change Rminus ^ 2 = _ at h2
      rw [hΔ_def]; linarith only [h1, h2]
    have hRp_u : Rplus ≤ ρ₀ + 1 + y₂ := by
      have h := (abs_le.mp (rdist_add_lip 1 y₂ 0 0 (a 0) (b 0))).2
      rw [sub_zero, sub_zero, abs_of_pos zero_lt_one, abs_of_nonneg hy₂] at h
      linarith only [h]
    have hRm_u : Rminus ≤ ρ₀ + 1 + y₁ := by
      have h := (abs_le.mp (rdist_add_lip (-1) y₁ 0 0 (a 0) (b 0))).2
      have h1 : |(-1 : ℝ) - 0| = 1 := by norm_num
      rw [h1, sub_zero, abs_of_nonneg hy₁] at h
      linarith only [h]
    have hdy : |(y₂ - y₁) * (y₂ + y₁ - 2 * b 0)| ≤ 1 / 100 * (1 + ρ₀) := by
      rw [abs_mul]
      have g1 : |y₂ - y₁| ≤ 1 / 10000 := abs_le.mpr
        ⟨by linarith only [hy₁, hy₂, hysum, hs_ub], by linarith only [hy₁, hy₂, hysum, hs_ub]⟩
      have g2 : |y₂ + y₁ - 2 * b 0| ≤ 1 + ρ₀ := abs_le.mpr
        ⟨by linarith only [hy₁, hy₂, (abs_le.mp hb0_near).2, hρ0_lb, hs_ub],
         by linarith only [hysum, hs_ub, (abs_le.mp hb0_near).1, hρ0_lb]⟩
      nlinarith only [g1, g2, abs_nonneg (y₂ - y₁), abs_nonneg (y₂ + y₁ - 2 * b 0), hρ0_lb, hs_ub]
    have hsp : 0 < Rplus + Rminus := add_pos_of_pos_of_nonneg hRp_pos hRminus_nn
    have hm : 1 * (Rplus + Rminus) ≤ Δ * (Rplus + Rminus) := by
      by_cases hρ_big : (3 / 2 : ℝ) ≤ ρ₀
      · linarith only [hid, hRp_u, hRm_u, (abs_le.mp hdy).1, ha0_near, hρ_big, hysum, hs_ub]
      · have hRm_s : Rminus ≤ 11 / 10 := by
          have g0 : rdist (a 0) (b 0) (a 0) (b 0) = 0 := by simp [rdist]
          have g1 := (abs_le.mp (rdist_add_lip (-1) y₁ (a 0) (b 0) (a 0) (b 0))).2
          rw [g0, sub_zero] at g1
          have gx : |-1 - a 0| ≤ 11 / 20 := abs_le.mpr
            ⟨by linarith only [ha0_ub, hs_ub],
             by have : -a 0 ≤ ρ₀ := by
                  have h0s := rdist_sq 0 0 (a 0) (b 0); change ρ₀ ^ 2 = _ at h0s
                  nlinarith only [h0s, sq_nonneg (b 0), hρ0_lb, hs_ub]
                linarith only [this, hρ_big]⟩
          have gy : |y₁ - b 0| ≤ 11 / 20 := (abs_sub _ _).trans
            (by rw [abs_of_nonneg hy₁]; linarith only [hb0_near, hρ_big, hy₂, hysum, hs_ub])
          linarith only [g1, gx, gy]
        linarith only [hid, hRp_u, hRm_s, (abs_le.mp hdy).1, ha0_ub, hρ_big, hρ0_lb, hy₁, hy₂, hysum, hs_ub]
    exact le_of_mul_le_mul_right hm hsp
  have hΔ_pos : 0 < Δ := by linarith only [hΔ_lb]
  -- Prove W2 ≤ 4 * H2
  have hW2_4H : W2 ≤ 4 * H2 := by
    have hd1 := far_del_approx (by linarith only [h500k, hfar1] : 500000 < ρ₁)
    have hd2 := far_del_approx (by linarith only [h500k, hfar2] : 500000 < ρ₂)
    set δ₀ := (rdist 1 0 (a 0) (b 0) - rdist (-1) 0 (a 0) (b 0)) / 2 with hδ₀_def
    have hδ0_ub : δ₀ ≤ 1 := by
      have h := (abs_le.mp (rdist_add_lip 1 0 (-1) 0 (a 0) (b 0))).2
      have h2 : |(1 : ℝ) - -1| + |(0 : ℝ) - 0| = 2 := by norm_num
      linarith only [hδ₀_def, h, h2]
    have hbal' : |δ₀ + (rdist 1 0 (a 1) (b 1) - rdist (-1) 0 (a 1) (b 1)) / 2 +
        (rdist 1 0 (a 2) (b 2) - rdist (-1) 0 (a 2) (b 2)) / 2| ≤ 3 / 20000 * s := by
      have he : Gsum a b 1 0 - Gsum a b (-1) 0 =
          2 * (δ₀ + (rdist 1 0 (a 1) (b 1) - rdist (-1) 0 (a 1) (b 1)) / 2 +
            (rdist 1 0 (a 2) (b 2) - rdist (-1) 0 (a 2) (b 2)) / 2) := by
        simp only [Gsum, Fin.sum_univ_three, hδ₀_def]; ring
      rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbal
      linarith only [hbal]
    set δ₁ := (rdist 1 0 (a 1) (b 1) - rdist (-1) 0 (a 1) (b 1)) / 2
    set δ₂ := (rdist 1 0 (a 2) (b 2) - rdist (-1) 0 (a 2) (b 2)) / 2
    have hc_lb : 3 / 4 ≤ c₁ + c₂ := by
      have g1 : -(1 / 1000) ≤ δ₁ + c₁ := (abs_le.mp hd1).1
      have g2 : -(1 / 1000) ≤ δ₂ + c₂ := (abs_le.mp hd2).1
      have g0 : 4 / 5 < δ₀ := hδ0_lb
      have gb : δ₀ + δ₁ + δ₂ ≤ 3 / 20000 * s := (abs_le.mp hbal').2
      linarith only [g1, g2, gb, g0, hs_ub]
    have hc_ub : c₁ + c₂ ≤ 101 / 100 := by
      have g1 : δ₁ + c₁ ≤ 1 / 1000 := (abs_le.mp hd1).2
      have g2 : δ₂ + c₂ ≤ 1 / 1000 := (abs_le.mp hd2).2
      have gb : -(3 / 20000 * s) ≤ δ₀ + δ₁ + δ₂ := (abs_le.mp hbal').1
      linarith only [g1, g2, gb, hδ0_ub, hs_ub]
    have hpsi0 : |(y₂ - b 0) / Rplus| ≤ 38 / 100 := by
      rw [abs_div, abs_of_pos hRp_pos, div_le_iff₀ hRp_pos]
      have h1 : |y₂ - b 0| ≤ y₂ + |b 0| := (abs_sub _ _).trans (by rw [abs_of_nonneg hy₂])
      linarith only [h1, hb0_near, ha0_near, hRp_ge, hρ0_lb, hy₁, hysum, hs_ub]
    have hεp_tiny : εp ≤ 1 / 1000 := by nlinarith only [hεp_ub, hW2_ub, hW2_pos, hs, hs_ub]
    have hV_ub : |V| ≤ 2 / 5 := abs_le.mpr
      ⟨by linarith only [(abs_le.mp heq_plus).1, (abs_le.mp hpsi0).1, (abs_le.mp hK_abs).1,
          hεp_tiny, hW2_ub, hs_ub],
       by linarith only [(abs_le.mp heq_plus).2, (abs_le.mp hpsi0).2, (abs_le.mp hK_abs).2,
          hεp_tiny, hW2_ub, hs_ub]⟩
    rcases two_unit_sig_lb hcs1 hcs2 hc_lb hc_ub hV_ub with ⟨hs1, hs2⟩
    have d1 := div_le_div_of_nonneg_right hs1 hρ₁_pos.le
    have d2 := div_le_div_of_nonneg_right hs2 hρ₂_pos.le
    linarith only [hW2_def, hH2_def, d1, d2,
      show (1 / 4 : ℝ) / ρ₁ + (1 / 4) / ρ₂ = 1 / 4 * (1 / ρ₁ + 1 / ρ₂) by ring]
  -- Unified hb0_eq and hV_eq
  have hb0_eq : |b 0 * Δ - (y₁ * Rplus - y₂ * Rminus - 2 * K * Rminus * Rplus)| ≤
      2 * εp * Rminus * Rplus := by
    by_cases hRm0 : Rminus = 0
    · have hb0y1 : b 0 = y₁ := by
        have h := rdist_sq (-1) y₁ (a 0) (b 0); change Rminus ^ 2 = _ at h
        rw [hRm0] at h
        have h0 : (y₁ - b 0) ^ 2 = 0 := by nlinarith only [h, sq_nonneg (-1 - a 0)]
        linarith only [sq_eq_zero_iff.mp h0]
      simp [hΔ_def, hRm0, hb0y1]
    · have hRmp : 0 < Rminus := lt_of_le_of_ne hRminus_nn (Ne.symm hRm0)
      have heq_minus : |V + K - (y₁ - b 0) / Rminus| ≤ εp := by
        have h := hend (-1) y₁ (by norm_num) hy₁ (by linarith only [hy₂, hysum])
          (fun t => hp₁.trans (hmin₁ t)) hRm0
        convert h using 2; ring
      have hsub : |(y₁ - b 0) / Rminus - (y₂ - b 0) / Rplus - 2 * K| ≤ 2 * εp := abs_le.mpr
        ⟨by linarith only [(abs_le.mp heq_plus).1, (abs_le.mp heq_minus).2],
         by linarith only [(abs_le.mp heq_plus).2, (abs_le.mp heq_minus).1]⟩
      have hRR_pos : 0 < Rminus * Rplus := mul_pos hRmp hRp_pos
      have hmul := mul_le_mul_of_nonneg_right hsub hRR_pos.le
      have hid2 : ((y₁ - b 0) / Rminus - (y₂ - b 0) / Rplus - 2 * K) * (Rminus * Rplus) =
          -(b 0 * Δ - (y₁ * Rplus - y₂ * Rminus - 2 * K * Rminus * Rplus)) := by
        have h1 : Rminus ≠ 0 := hRm0; have h2 : Rplus ≠ 0 := hRp_pos.ne'
        rw [hΔ_def]; field_simp; ring
      have hmul2 : |((y₁ - b 0) / Rminus - (y₂ - b 0) / Rplus - 2 * K) * (Rminus * Rplus)| ≤
          2 * εp * (Rminus * Rplus) := by
        rw [abs_mul, abs_of_pos hRR_pos]; exact hmul
      rw [hid2, abs_neg] at hmul2
      linarith only [hmul2, show 2 * εp * (Rminus * Rplus) = 2 * εp * Rminus * Rplus by ring]
  have hV_eq : |V * Δ - (y₂ - y₁ + K * (Rplus + Rminus))| ≤ εp * (Δ + 2 * Rminus) := by
    have hid : V * Δ - (y₂ - y₁ + K * (Rplus + Rminus)) =
        (V - K - (y₂ - b 0) / Rplus) * Δ -
        (b 0 * Δ - (y₁ * Rplus - y₂ * Rminus - 2 * K * Rminus * Rplus)) / Rplus := by
      have h2 : Rplus ≠ 0 := hRp_pos.ne'
      rw [hΔ_def]; field_simp; ring
    rw [hid]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hΔ_pos, abs_div, abs_of_pos hRp_pos]
    have p1 := mul_le_mul_of_nonneg_right heq_plus hΔ_pos.le
    have p2 : |b 0 * Δ - (y₁ * Rplus - y₂ * Rminus - 2 * K * Rminus * Rplus)| / Rplus ≤
        2 * εp * Rminus := (div_le_iff₀ hRp_pos).mpr hb0_eq
    linarith only [p1, p2]
  -- Apply two_far_W2_Rm_bound
  set ym := (y₁ + y₂) / 2 with hym_def
  have hym_nn : 0 ≤ ym := by linarith only [hym_def, hy₁, hy₂]
  have hym_ub : ym ≤ s / 20000 := by linarith only [hym_def, hysum]
  have hmid_bot : 2 / 5 * H2 - 1 / 1000 * W2 ≤
      (rdist 0 (-s) (a 0) (b 0) - rdist 0 ym (a 0) (b 0)) +
      (s + ym) * (V + s * W2 + 12 * W2 ^ 2) := by
    have hmb : (Gsum a b (-1) y₁ + Gsum a b 1 y₂) / 2 - Gsum a b 0 ym ≤
        Gsum a b 0 (-s) - Gsum a b 0 ym := by linarith only [hp₁, hp₂, hbot]
    have hd0 : 0 ≤ (Rminus + Rplus) / 2 - rdist 0 ym (a 0) (b 0) := by
      have h := rdist_mid_nn (-1) y₁ 1 y₂ (a 0) (b 0)
      have hx : ((-1 : ℝ) + 1) / 2 = 0 := by norm_num
      rwa [hx] at h
    have hf1 := far_mid_defect hρ₁_1k hy₁ (by linarith only [hy₂, hysum, hs_ub])
      hy₂ (by linarith only [hy₁, hysum, hs_ub])
    have hf2 := far_mid_defect hρ₂_1k hy₁ (by linarith only [hy₂, hysum, hs_ub])
      hy₂ (by linarith only [hy₁, hysum, hs_ub])
    have hdy : |y₂ - y₁| ≤ s / 10000 := abs_le.mpr
      ⟨by linarith only [hy₁, hy₂, hysum], by linarith only [hy₁, hy₂, hysum]⟩
    have he1 : |σ₁| * |y₂ - y₁| / ρ₁ + (y₁ + y₂) ^ 2 / ρ₁ ≤ 1 / 1000 * (1 / ρ₁) := by
      have hn : |σ₁| * |y₂ - y₁| + (y₁ + y₂) ^ 2 ≤ 1 / 1000 := by
        nlinarith only [hσ1_le1, hdy, abs_nonneg σ₁, abs_nonneg (y₂ - y₁), hy₁, hy₂, hysum, hs_ub]
      have hd := div_le_div_of_nonneg_right hn hρ₁_pos.le
      linarith only [hd, show (|σ₁| * |y₂ - y₁| + (y₁ + y₂) ^ 2) / ρ₁ =
        |σ₁| * |y₂ - y₁| / ρ₁ + (y₁ + y₂) ^ 2 / ρ₁ by ring,
        show (1 / 1000 : ℝ) / ρ₁ = 1 / 1000 * (1 / ρ₁) by ring]
    have he2 : |σ₂| * |y₂ - y₁| / ρ₂ + (y₁ + y₂) ^ 2 / ρ₂ ≤ 1 / 1000 * (1 / ρ₂) := by
      have hn : |σ₂| * |y₂ - y₁| + (y₁ + y₂) ^ 2 ≤ 1 / 1000 := by
        nlinarith only [hσ2_le1, hdy, abs_nonneg σ₂, abs_nonneg (y₂ - y₁), hy₁, hy₂, hysum, hs_ub]
      have hd := div_le_div_of_nonneg_right hn hρ₂_pos.le
      linarith only [hd, show (|σ₂| * |y₂ - y₁| + (y₁ + y₂) ^ 2) / ρ₂ =
        |σ₂| * |y₂ - y₁| / ρ₂ + (y₁ + y₂) ^ 2 / ρ₂ by ring,
        show (1 / 1000 : ℝ) / ρ₂ = 1 / 1000 * (1 / ρ₂) by ring]
    have hlb : 2 / 5 * H2 - 1 / 1000 * W2 ≤
        (Gsum a b (-1) y₁ + Gsum a b 1 y₂) / 2 - Gsum a b 0 ym := by
      have hsp : (Gsum a b (-1) y₁ + Gsum a b 1 y₂) / 2 - Gsum a b 0 ym =
          ((Rminus + Rplus) / 2 - rdist 0 ym (a 0) (b 0)) +
          ((rdist (-1) y₁ (a 1) (b 1) + rdist 1 y₂ (a 1) (b 1)) / 2 - rdist 0 ym (a 1) (b 1)) +
          ((rdist (-1) y₁ (a 2) (b 2) + rdist 1 y₂ (a 2) (b 2)) / 2 - rdist 0 ym (a 2) (b 2)) := by
        simp only [Gsum, Fin.sum_univ_three]; ring
      rw [hsp, hH2_def, hW2_def]
      linarith only [hd0, hf1, hf2, he1, he2,
        show 2 / 5 * (σ₁ ^ 2 / ρ₁ + σ₂ ^ 2 / ρ₂) =
          2 / 5 * σ₁ ^ 2 / ρ₁ + 2 / 5 * σ₂ ^ 2 / ρ₂ by ring]
    have hym2 : |ym| ≤ 2 * s := abs_le.mpr ⟨by linarith only [hym_nn, hs], by linarith only [hym_ub, hs]⟩
    have hms2 : |-s| ≤ 2 * s := by rw [abs_neg, abs_of_pos hs]; linarith only [hs]
    have gv1 := (abs_le.mp (far_vert_inc hρ₁_1k (by norm_num : |(0 : ℝ)| ≤ 1) hs hs_ub hym2 hms2)).2
    have gv2 := (abs_le.mp (far_vert_inc hρ₂_1k (by norm_num : |(0 : ℝ)| ≤ 1) hs hs_ub hym2 hms2)).2
    have hdya : |-s - ym| = s + ym := by rw [abs_of_neg (by linarith only [hs, hym_nn])]; ring
    rw [hdya] at gv1 gv2
    have herr := mul_le_mul_of_nonneg_left hE_pair (by linarith only [hs, hym_nn] : 0 ≤ s + ym)
    have hm2 : (s + ym) * (M2 * ((s - ym) / 2)) ≤ (s + ym) * (s * W2) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hM2_nn, hM2_le, hym_nn, hs])
        (by linarith only [hs, hym_nn])
    have hub : Gsum a b 0 (-s) - Gsum a b 0 ym ≤
        (rdist 0 (-s) (a 0) (b 0) - rdist 0 ym (a 0) (b 0)) +
        (s + ym) * (V + s * W2 + 12 * W2 ^ 2) := by
      have hsp : Gsum a b 0 (-s) - Gsum a b 0 ym =
          (rdist 0 (-s) (a 0) (b 0) - rdist 0 ym (a 0) (b 0)) +
          (rdist 0 (-s) (a 1) (b 1) - rdist 0 ym (a 1) (b 1)) +
          (rdist 0 (-s) (a 2) (b 2) - rdist 0 ym (a 2) (b 2)) := by
        simp only [Gsum, Fin.sum_univ_three]; ring
      have hlin : (-s - ym) * (-σ₁ - c₁ * σ₁ * 0 / ρ₁ + c₁ ^ 2 * ((ym + -s) / 2) / ρ₁) +
          (-s - ym) * (-σ₂ - c₂ * σ₂ * 0 / ρ₂ + c₂ ^ 2 * ((ym + -s) / 2) / ρ₂) =
          (s + ym) * V + (s + ym) * (M2 * ((s - ym) / 2)) := by
        rw [hV_def, hM2_def]; ring
      rw [hsp]
      linarith only [gv1, gv2, hlin, herr, hm2,
        show (s + ym) * (8 * (|σ₁| + 2 * s) / ρ₁ ^ 2 + 8 * (|σ₂| + 2 * s) / ρ₂ ^ 2) =
          8 * (s + ym) * (|σ₁| + 2 * s) / ρ₁ ^ 2 + 8 * (s + ym) * (|σ₂| + 2 * s) / ρ₂ ^ 2 by ring]
    linarith only [hlb, hmb, hub]
  have hW2_Rm : W2 * rdist 0 ym (a 0) (b 0) ≤ 100 * s ^ 2 :=
    two_far_W2_Rm_bound hs hs_ub hy₁ hy₂ hysum hρ0_lb hρ0_ub
      hW2_pos hW2_ub hW2_4H hK_abs hεp_nn hεp_ub hΔ_lb hb0_eq hV_eq hmid_bot
  have hinc : (s - 2 * b 0) / (rdist x₀ s (a 0) (b 0) + rdist x₀ 0 (a 0) (b 0)) -
      V + K * x₀ ≤ 12 * W2 ^ 2 :=
    two_far_top_inc hs hs_ub hx₀_lb hx₀_ub ha0_ub hρ₁_1k hρ₂_1k hq hq0
  exact two_far_top_contradiction hs hs_ub hy₁ hy₂ hysum hx₀_lb hx₀_ub ha0_ub
    hρ0_lb hρ0_ub ha0_near hW2_pos hW2_ub hK_abs hεp_def hΔ_lb hb0_eq hV_eq hW2_Rm hinc

private lemma thin_normalized_impossible (a b : Fin 3 → ℝ) (r s y₁ y₂ x₀ : ℝ)
    (hs : 0 < s) (hs_ub : s ≤ 1 / 5000)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hysum : y₁ + y₂ ≤ s / 10000)
    (hx₀_lb : -1 + 9000 * s ≤ x₀) (hx₀_ub : x₀ ≤ 1 - 9000 * s)
    (hp₁ : Gsum a b (-1) y₁ ≤ r) (hp₂ : Gsum a b 1 y₂ ≤ r) (hq : Gsum a b x₀ s ≤ r)
    (hmin₁ : ∀ y : ℝ, r ≤ Gsum a b (-1) y)
    (hmin₂ : ∀ y : ℝ, r ≤ Gsum a b 1 y)
    (hbot : ∀ x : ℝ, r ≤ Gsum a b x (-s))
    (hbot0 : ∀ x : ℝ, r ≤ Gsum a b x 0)
    (htop : ∀ x : ℝ, r ≤ Gsum a b x (2 * s)) : False := by
  have hg_lip : ∀ x t₁ t₂ : ℝ, |Gsum a b x t₁ - Gsum a b x t₂| ≤ 3 * |t₁ - t₂| := by
    intro x t₁ t₂
    have heq : Gsum a b x t₁ - Gsum a b x t₂ =
        ∑ i : Fin 3, (rdist x t₁ (a i) (b i) - rdist x t₂ (a i) (b i)) := by
      simp only [Gsum, Fin.sum_univ_three]; ring
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith only [rdist_lip_y x t₁ t₂ (a 0) (b 0), rdist_lip_y x t₁ t₂ (a 1) (b 1),
      rdist_lip_y x t₁ t₂ (a 2) (b 2)]
  have hg1_0 : Gsum a b (-1) 0 ≤ r + 3 * y₁ := by
    have h := (abs_le.mp (hg_lip (-1) 0 y₁)).2
    rw [zero_sub, abs_neg, abs_of_nonneg hy₁] at h
    linarith only [h, hp₁]
  have hg2_0 : Gsum a b 1 0 ≤ r + 3 * y₂ := by
    have h := (abs_le.mp (hg_lip 1 0 y₂)).2
    rw [zero_sub, abs_neg, abs_of_nonneg hy₂] at h
    linarith only [h, hp₂]
  have hDsum : ∑ i : Fin 3, ((rdist (-1) 0 (a i) (b i) + rdist 1 0 (a i) (b i)) / 2 -
      rdist 0 0 (a i) (b i)) ≤ 3 / 10000 * s := by
    have heq : ∑ i : Fin 3, ((rdist (-1) 0 (a i) (b i) + rdist 1 0 (a i) (b i)) / 2 -
        rdist 0 0 (a i) (b i)) = (Gsum a b (-1) 0 + Gsum a b 1 0) / 2 - Gsum a b 0 0 := by
      simp only [Gsum, Fin.sum_univ_three]; ring
    rw [heq]
    linarith only [hg1_0, hg2_0, hbot0 0, hysum, hs]
  have hbal : |Gsum a b 1 0 - Gsum a b (-1) 0| ≤ 3 / 10000 * s := abs_le.mpr
    ⟨by linarith only [hmin₂ 0, hg1_0, hy₂, hysum],
     by linarith only [hmin₁ 0, hg2_0, hy₁, hysum]⟩
  have hg0 : Gsum a b 0 0 ≤ r + 3 / 10000 * s := by
    have hnn : 0 ≤ ∑ i : Fin 3, ((rdist (-1) 0 (a i) (b i) + rdist 1 0 (a i) (b i)) / 2 -
        rdist 0 0 (a i) (b i)) := Finset.sum_nonneg fun i _ => by
      have h := rdist_mid_nn (-1) 0 1 0 (a i) (b i)
      have hx : ((-1 : ℝ) + 1) / 2 = 0 := by norm_num
      have hy : ((0 : ℝ) + 0) / 2 = 0 := by norm_num
      rwa [hx, hy] at h
    have heq : ∑ i : Fin 3, ((rdist (-1) 0 (a i) (b i) + rdist 1 0 (a i) (b i)) / 2 -
        rdist 0 0 (a i) (b i)) = (Gsum a b (-1) 0 + Gsum a b 1 0) / 2 - Gsum a b 0 0 := by
      simp only [Gsum, Fin.sum_univ_three]; ring
    rw [heq] at hnn
    linarith only [hnn, hg1_0, hg2_0, hysum, hs]
  -- Helper for permuting the 3 foci
  have hperm_G : ∀ (σ : Equiv.Perm (Fin 3)) (x y : ℝ),
      Gsum (a ∘ σ) (b ∘ σ) x y = Gsum a b x y := fun σ x y =>
    Equiv.sum_comp σ (fun i => rdist x y (a i) (b i))
  have hperm_D : ∀ σ : Equiv.Perm (Fin 3),
      (∑ i : Fin 3, ((rdist (-1) 0 ((a ∘ σ) i) ((b ∘ σ) i) +
        rdist 1 0 ((a ∘ σ) i) ((b ∘ σ) i)) / 2 - rdist 0 0 ((a ∘ σ) i) ((b ∘ σ) i))) =
      ∑ i : Fin 3, ((rdist (-1) 0 (a i) (b i) + rdist 1 0 (a i) (b i)) / 2 -
        rdist 0 0 (a i) (b i)) := fun σ =>
    Equiv.sum_comp σ (fun i => (rdist (-1) 0 (a i) (b i) + rdist 1 0 (a i) (b i)) / 2 -
      rdist 0 0 (a i) (b i))
  have hkill01 : ∀ σ : Equiv.Perm (Fin 3),
      rdist 0 0 (a (σ 0)) (b (σ 0)) ≤ 100 / s →
      rdist 0 0 (a (σ 1)) (b (σ 1)) ≤ 100 / s → False := by
    intro σ h0 h1
    exact kill_zero_or_one_far (a ∘ σ) (b ∘ σ) r s hs hs_ub
      (by rwa [hperm_D]) (by rwa [hperm_G, hperm_G]) (by rwa [hperm_G])
      (by rw [hperm_G]; exact hbot 0) (by rw [hperm_G]; exact htop 0) h0 h1
  have hkill2 : ∀ σ : Equiv.Perm (Fin 3),
      rdist 0 0 (a (σ 0)) (b (σ 0)) ≤ 100 / s →
      100 / s < rdist 0 0 (a (σ 1)) (b (σ 1)) →
      100 / s < rdist 0 0 (a (σ 2)) (b (σ 2)) → False := by
    intro σ h0 h1 h2
    let ap : Fin 3 → ℝ := a ∘ σ
    let bp : Fin 3 → ℝ := b ∘ σ
    have hD0 : (rdist (-1) 0 (ap 0) (bp 0) + rdist 1 0 (ap 0) (bp 0)) / 2 -
        rdist 0 0 (ap 0) (bp 0) ≤ 3 / 10000 * s := by
      have hDs : ∑ i : Fin 3, ((rdist (-1) 0 (ap i) (bp i) + rdist 1 0 (ap i) (bp i)) / 2 -
          rdist 0 0 (ap i) (bp i)) ≤ 3 / 10000 * s := by rwa [hperm_D]
      have hn : ∀ j : Fin 3, 0 ≤ (rdist (-1) 0 (ap j) (bp j) + rdist 1 0 (ap j) (bp j)) / 2 -
          rdist 0 0 (ap j) (bp j) := fun j => by
        have h := rdist_mid_nn (-1) 0 1 0 (ap j) (bp j)
        have hx : ((-1 : ℝ) + 1) / 2 = 0 := by norm_num
        have hy : ((0 : ℝ) + 0) / 2 = 0 := by norm_num
        rwa [hx, hy] at h
      rw [Fin.sum_univ_three] at hDs
      linarith only [hDs, hn 1, hn 2]
    rcases single_focus_near hs hs_ub hD0 with ⟨hρg, _, ha_le, hnr⟩
    rcases hnr h0 with ⟨hb_nr, ha_nr, hδ_neg, _⟩
    by_cases ha_sgn : ap 0 ≤ 0
    · have ha_lt : ap 0 < 0 := by
        have hlt := ha_le ha_sgn h0
        linarith only [hlt, hs_ub]
      rw [abs_of_neg ha_lt] at ha_nr
      exact kill_two_far ap bp r s y₁ y₂ x₀ hs hs_ub hy₁ hy₂ hysum hx₀_lb hx₀_ub
        (by rwa [hperm_G]) (by rwa [hperm_G]) (by rwa [hperm_G])
        (fun y => by rw [hperm_G]; exact hmin₁ y)
        (fun y => by rw [hperm_G]; exact hmin₂ y)
        (by rw [hperm_G]; exact hbot 0) (by rw [hperm_G]; exact hbot0 x₀)
        (by rwa [hperm_G, hperm_G])
        hρg h0 (ha_le ha_sgn h0) hb_nr ha_nr (hδ_neg ha_lt) h1 h2
    · -- Reflect horizontally: x ↦ -x
      let ar : Fin 3 → ℝ := fun i => -ap i
      have hrefl : ∀ x y i, rdist x y (ar i) (bp i) = rdist (-x) y (ap i) (bp i) := by
        intro x y i
        simp only [rdist, ar]
        congr 1; ring
      have hreflG : ∀ x y, Gsum ar bp x y = Gsum ap bp (-x) y := by
        intro x y; simp only [Gsum, hrefl]
      have hDr0 : (rdist (-1) 0 (ar 0) (bp 0) + rdist 1 0 (ar 0) (bp 0)) / 2 -
          rdist 0 0 (ar 0) (bp 0) ≤ 3 / 10000 * s := by
        rw [hrefl, hrefl, hrefl, neg_neg, neg_zero]
        linarith only [hD0]
      have hr0 : rdist 0 0 (ar 0) (bp 0) ≤ 100 / s := by rw [hrefl, neg_zero]; exact h0
      have hr1 : 100 / s < rdist 0 0 (ar 1) (bp 1) := by rw [hrefl, neg_zero]; exact h1
      have hr2 : 100 / s < rdist 0 0 (ar 2) (bp 2) := by rw [hrefl, neg_zero]; exact h2
      have har_neg : ar 0 < 0 := by simp only [ar]; linarith only [ha_sgn]
      rcases single_focus_near hs hs_ub hDr0 with ⟨hρgr, _, ha_ler, hnrr⟩
      rcases hnrr hr0 with ⟨hb_nrr, ha_nrr, hδ_negr, _⟩
      rw [abs_of_neg har_neg] at ha_nrr
      exact kill_two_far ar bp r s y₂ y₁ (-x₀) hs hs_ub hy₂ hy₁ (by linarith only [hysum])
        (by linarith only [hx₀_ub]) (by linarith only [hx₀_lb])
        (by rw [hreflG, neg_neg, hperm_G]; exact hp₂)
        (by rw [hreflG, hperm_G]; exact hp₁)
        (by rw [hreflG, neg_neg, hperm_G]; exact hq)
        (fun y => by rw [hreflG, neg_neg, hperm_G]; exact hmin₂ y)
        (fun y => by rw [hreflG, hperm_G]; exact hmin₁ y)
        (by rw [hreflG, neg_zero, hperm_G]; exact hbot 0)
        (by rw [hreflG, neg_neg, hperm_G]; exact hbot0 x₀)
        (by rw [hreflG, hreflG, neg_neg, hperm_G, hperm_G, abs_sub_comm]; exact hbal)
        hρgr hr0 (ha_ler har_neg.le hr0) hb_nrr ha_nrr (hδ_negr har_neg) hr1 hr2
  -- Exhaust the 8 cases on whether ρ i ≤ 100 / s for i = 0, 1, 2
  by_cases c0 : rdist 0 0 (a 0) (b 0) ≤ 100 / s
  · by_cases c1 : rdist 0 0 (a 1) (b 1) ≤ 100 / s
    · exact hkill01 (Equiv.refl _) c0 c1
    · by_cases c2 : rdist 0 0 (a 2) (b 2) ≤ 100 / s
      · have s0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        have s1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := Equiv.swap_apply_left 1 2
        exact hkill01 (Equiv.swap 1 2) (by rw [s0]; exact c0) (by rw [s1]; exact c2)
      · exact hkill2 (Equiv.refl _) c0 (lt_of_not_ge c1) (lt_of_not_ge c2)
  · by_cases c1 : rdist 0 0 (a 1) (b 1) ≤ 100 / s
    · by_cases c2 : rdist 0 0 (a 2) (b 2) ≤ 100 / s
      · have s0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := Equiv.swap_apply_left 0 2
        have s1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        exact hkill01 (Equiv.swap 0 2) (by rw [s0]; exact c2) (by rw [s1]; exact c1)
      · have s0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := Equiv.swap_apply_left 0 1
        have s1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := Equiv.swap_apply_right 0 1
        have s2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        exact hkill2 (Equiv.swap 0 1) (by rw [s0]; exact c1)
          (by rw [s1]; exact lt_of_not_ge c0) (by rw [s2]; exact lt_of_not_ge c2)
    · by_cases c2 : rdist 0 0 (a 2) (b 2) ≤ 100 / s
      · have s0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := Equiv.swap_apply_left 0 2
        have s1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        have s2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := Equiv.swap_apply_right 0 2
        exact hkill2 (Equiv.swap 0 2) (by rw [s0]; exact c2)
          (by rw [s1]; exact lt_of_not_ge c1) (by rw [s2]; exact lt_of_not_ge c0)
      · exact kill_three_far a b r s y₁ y₂ x₀ hs hs_ub hy₁ hy₂ hysum
          (abs_le.mpr ⟨by linarith only [hx₀_lb, hs], by linarith only [hx₀_ub, hs]⟩)
          hp₁ hp₂ hq hmin₁ hmin₂ (hbot 0) (hbot0 x₀) (fun i => by
            fin_cases i
            · exact lt_of_not_ge c0
            · exact lt_of_not_ge c1
            · exact lt_of_not_ge c2)

private lemma inscribed_perimeter_lt_four {E : Set ℂ}
    (hE3 : threeEllipse E) (hET : E ⊆ T₀) : perimeter E < 4 := by
  rcases hE3 with ⟨f, r, _, rfl, hint⟩
  set E := focalBody f r
  rcases hint with ⟨z₀, hz₀⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz₀
  rcases hz₀ with ⟨ε, hε_pos, hball⟩
  have hz₀_mem : z₀ ∈ E := hball (Metric.mem_ball_self hε_pos)
  have hne : E.Nonempty := ⟨z₀, hz₀_mem⟩
  have hcont_g : Continuous (fun z : ℂ => ∑ i : Fin 3, dist z (f i)) :=
    continuous_finsetSum _ fun i _ => continuous_id.dist continuous_const
  have hclosed : IsClosed E := isClosed_le hcont_g continuous_const
  have hbdd : Bornology.IsBounded E :=
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (T₀_bounds (hET hz)).2.2.2.2
  have hcomp : IsCompact E := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hre_a : BddAbove (Complex.re '' E) :=
    ⟨1, by rintro _ ⟨z, hz, rfl⟩; exact (T₀_bounds (hET hz)).2.1⟩
  have hre_b : BddBelow (Complex.re '' E) :=
    ⟨-1, by rintro _ ⟨z, hz, rfl⟩; exact (T₀_bounds (hET hz)).1⟩
  have him_a : BddAbove (Complex.im '' E) :=
    ⟨h₀, by rintro _ ⟨z, hz, rfl⟩; exact (T₀_bounds (hET hz)).2.2.2.1⟩
  set xm := sInf (Complex.re '' E)
  set xp := sSup (Complex.re '' E)
  set yp := sSup (Complex.im '' E)
  obtain ⟨pm, hpm_mem, hpm_eq⟩ := (hcomp.image Complex.continuous_re).sInf_mem (hne.image _)
  obtain ⟨pp, hpp_mem, hpp_eq⟩ := (hcomp.image Complex.continuous_re).sSup_mem (hne.image _)
  obtain ⟨q, hq_mem, hq_eq⟩ := (hcomp.image Complex.continuous_im).sSup_mem (hne.image _)
  change pm.re = xm at hpm_eq
  change pp.re = xp at hpp_eq
  change q.im = yp at hq_eq
  have hyp_pos : 0 < yp := by
    let z₁ : ℂ := z₀ + ((ε / 2 : ℝ) : ℂ) * Complex.I
    have hz₁ : z₁ ∈ E := hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      have : z₁ - z₀ = ((ε / 2 : ℝ) : ℂ) * Complex.I := by simp [z₁]
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith only [hε_pos])
    have hz₁_im : ε / 2 ≤ z₁.im := by
      have hz0i := (T₀_bounds (hET hz₀_mem)).2.2.1
      simp only [z₁, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      linarith only [hz0i]
    have hle : z₁.im ≤ yp := le_csSup him_a ⟨z₁, hz₁, rfl⟩
    linarith only [hε_pos, hz₁_im, hle]
  have hh0_val : h₀ = 1 / 10000 := rfl
  have hyp_ub : yp ≤ h₀ := hq_eq ▸ (T₀_bounds (hET hq_mem)).2.2.2.1
  have hxm_lb : -1 ≤ xm := hpm_eq ▸ (T₀_bounds (hET hpm_mem)).1
  have hxp_ub : xp ≤ 1 := hpp_eq ▸ (T₀_bounds (hET hpp_mem)).2.1
  have hper_box := perimeter_le_box hne hET
  change perimeter E ≤ 2 * (xp - xm) + 2 * yp at hper_box
  suffices hstrict : yp < (1 + xm) + (1 - xp) by linarith only [hper_box, hstrict]
  by_contra hge
  have hsum_d : (1 + xm) + (1 - xp) ≤ yp := le_of_not_gt hge
  set L := xp - xm with hL_def
  set cx := (xm + xp) / 2 with hcx_def
  have hL_lb : 19999 / 10000 ≤ L := by linarith only [hL_def, hsum_d, hyp_ub, hh0_val]
  have hL_ub : L ≤ 2 := by linarith only [hL_def, hxm_lb, hxp_ub]
  have hL_pos : 0 < L := by linarith only [hL_lb]
  set k := 2 / L with hk_def
  have hk_pos : 0 < k := div_pos (by norm_num) hL_pos
  have hk_ge1 : 1 ≤ k := (one_le_div hL_pos).mpr hL_ub
  have hk_ub : k ≤ 20000 / 19999 := by rw [hk_def, div_le_iff₀ hL_pos]; linarith only [hL_lb]
  have hkL : k * L = 2 := div_mul_cancel₀ 2 hL_pos.ne'
  let a : Fin 3 → ℝ := fun i => k * ((f i).re - cx)
  let b : Fin 3 → ℝ := fun i => k * (f i).im
  set s := k * yp with hs_def
  set y₁ := k * pm.im with hy₁_def
  set y₂ := k * pp.im with hy₂_def
  set x₀ := k * (q.re - cx) with hx₀_def
  have hscale : ∀ x y : ℝ,
      Gsum a b x y = k * ∑ i : Fin 3, dist (⟨cx + x / k, y / k⟩ : ℂ) (f i) := by
    intro x y
    simp only [Gsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rdist_eq_norm, dist_eq_norm]
    have hknorm : k * ‖(⟨cx + x / k, y / k⟩ : ℂ) - f i‖ =
        ‖(k : ℂ) * ((⟨cx + x / k, y / k⟩ : ℂ) - f i)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk_pos.le]
    rw [hknorm]
    congr 1
    apply Complex.ext
    · dsimp only [a]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      have hkn : k ≠ 0 := hk_pos.ne'; field_simp; ring
    · dsimp only [b]
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      have hkn : k ≠ 0 := hk_pos.ne'; field_simp; ring
  have hmem_G : ∀ z : ℂ, z ∈ E → Gsum a b (k * (z.re - cx)) (k * z.im) ≤ k * r := by
    intro z hz
    rw [hscale]
    have hpt : (⟨cx + k * (z.re - cx) / k, k * z.im / k⟩ : ℂ) = z := by
      have hne_k : k ≠ 0 := hk_pos.ne'
      apply Complex.ext
      · dsimp; field_simp; ring
      · dsimp; field_simp
    rw [hpt]
    exact mul_le_mul_of_nonneg_left hz hk_pos.le
  have hout_G : ∀ x y : ℝ,
      (∀ z : ℂ, z ∈ E → z ≠ ⟨cx + x / k, y / k⟩) → k * r ≤ Gsum a b x y := by
    intro x y hout
    by_contra hlt
    have hlt1 : Gsum a b x y < k * r := lt_of_not_ge hlt
    rw [hscale] at hlt1
    have hlt' : (∑ i : Fin 3, dist (⟨cx + x / k, y / k⟩ : ℂ) (f i)) < r :=
      lt_of_mul_lt_mul_left hlt1 hk_pos.le
    have hmem : (⟨cx + x / k, y / k⟩ : ℂ) ∈ E :=
      show (∑ i : Fin 3, dist (⟨cx + x / k, y / k⟩ : ℂ) (f i)) ≤ r from hlt'.le
    exact hout _ hmem rfl
  have hmin₁ : ∀ y : ℝ, k * r ≤ Gsum a b (-1) y := by
    intro y
    by_contra hlt
    have hlt' : (∑ i : Fin 3, dist (⟨xm, y / k⟩ : ℂ) (f i)) < r := by
      have hcx1 : cx + (-1) / k = xm := by
        have h1 : k ≠ 0 := hk_pos.ne'
        have h2 : cx * k = k * ((xm + xp) / 2) := by rw [hcx_def]; ring
        have h3 : k * ((xm + xp) / 2) - 1 = k * xm := by
          have : k * ((xm + xp) / 2) - k * xm = k * L / 2 := by rw [hL_def]; ring
          linarith only [this, hkL]
        field_simp; linarith only [h2, h3]
      rw [hscale, hcx1] at hlt
      exact lt_of_mul_lt_mul_left (lt_of_not_ge hlt) hk_pos.le
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont_g continuous_const) _ hlt'
    let w : ℂ := ⟨xm - δ / 2, y / k⟩
    have hw_lt : (∑ i : Fin 3, dist w (f i)) < r := hsub (by
      rw [Metric.mem_ball, dist_eq_norm]
      have : w - ⟨xm, y / k⟩ = ((-(δ / 2) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [w]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      linarith only [hδ])
    have hwE : w ∈ E := show (∑ i : Fin 3, dist w (f i)) ≤ r from hw_lt.le
    have hge_xm : xm ≤ w.re := csInf_le hre_b ⟨w, hwE, rfl⟩
    dsimp only [w] at hge_xm
    linarith only [hge_xm, hδ]
  have hmin₂ : ∀ y : ℝ, k * r ≤ Gsum a b 1 y := by
    intro y
    by_contra hlt
    have hlt' : (∑ i : Fin 3, dist (⟨xp, y / k⟩ : ℂ) (f i)) < r := by
      have hcx1 : cx + 1 / k = xp := by
        have h1 : k ≠ 0 := hk_pos.ne'
        have h2 : cx * k = k * ((xm + xp) / 2) := by rw [hcx_def]; ring
        have h3 : k * ((xm + xp) / 2) + 1 = k * xp := by
          have : k * xp - k * ((xm + xp) / 2) = k * L / 2 := by rw [hL_def]; ring
          linarith only [this, hkL]
        field_simp; linarith only [h2, h3]
      rw [hscale, hcx1] at hlt
      exact lt_of_mul_lt_mul_left (lt_of_not_ge hlt) hk_pos.le
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont_g continuous_const) _ hlt'
    let w : ℂ := ⟨xp + δ / 2, y / k⟩
    have hw_lt : (∑ i : Fin 3, dist w (f i)) < r := hsub (by
      rw [Metric.mem_ball, dist_eq_norm]
      have : w - ⟨xp, y / k⟩ = ((δ / 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [w]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith only [hδ])
    have hwE : w ∈ E := show (∑ i : Fin 3, dist w (f i)) ≤ r from hw_lt.le
    have hle_xp : w.re ≤ xp := le_csSup hre_a ⟨w, hwE, rfl⟩
    dsimp only [w] at hle_xp
    linarith only [hle_xp, hδ]
  have hbot_all : ∀ x y : ℝ, y ≤ 0 → k * r ≤ Gsum a b x y := by
    intro x y hy
    by_contra hlt
    have hlt' : (∑ i : Fin 3, dist (⟨cx + x / k, y / k⟩ : ℂ) (f i)) < r := by
      rw [hscale] at hlt; exact lt_of_mul_lt_mul_left (lt_of_not_ge hlt) hk_pos.le
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (isOpen_lt hcont_g continuous_const) _ hlt'
    let w : ℂ := ⟨cx + x / k, y / k - δ / 2⟩
    have hw_lt : (∑ i : Fin 3, dist w (f i)) < r := hsub (by
      rw [Metric.mem_ball, dist_eq_norm]
      have : w - ⟨cx + x / k, y / k⟩ = ((-(δ / 2) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [w]
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      linarith only [hδ])
    have hwE : w ∈ E := show (∑ i : Fin 3, dist w (f i)) ≤ r from hw_lt.le
    have hwi : 0 ≤ w.im := (T₀_bounds (hET hwE)).2.2.1
    have hyk : y / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy hk_pos.le
    dsimp only [w] at hwi
    linarith only [hwi, hyk, hδ]
  have htop_all : ∀ x : ℝ, k * r ≤ Gsum a b x (2 * s) := by
    intro x
    refine hout_G x (2 * s) fun z hz heq => ?_
    have hzi : z.im ≤ yp := le_csSup him_a ⟨z, hz, rfl⟩
    have hzim : z.im = 2 * yp := by
      rw [heq]; dsimp
      rw [hs_def]; have : k ≠ 0 := hk_pos.ne'; field_simp
    linarith only [hzi, hzim, hyp_pos]
  have hs_pos : 0 < s := mul_pos hk_pos hyp_pos
  have hs_ub : s ≤ 1 / 5000 := by
    have hm := mul_le_mul hk_ub hyp_ub hyp_pos.le (by norm_num)
    linarith only [hs_def, hm, hh0_val]
  have hpm_T := (mem_T₀_iff pm).mp (hET hpm_mem)
  have hpp_T := (mem_T₀_iff pp).mp (hET hpp_mem)
  have hq_T := (mem_T₀_iff q).mp (hET hq_mem)
  have hy₁_nn : 0 ≤ y₁ := mul_nonneg hk_pos.le hpm_T.1
  have hy₂_nn : 0 ≤ y₂ := mul_nonneg hk_pos.le hpp_T.1
  have hysum : y₁ + y₂ ≤ s / 10000 := by
    have h1 : pm.im ≤ h₀ * (1 + xm) := by rw [hpm_eq] at hpm_T; linarith only [hpm_T.2.2]
    have h2 : pp.im ≤ h₀ * (1 - xp) := by rw [hpp_eq] at hpp_T; linarith only [hpp_T.2.1]
    have h3 : pm.im + pp.im ≤ yp / 10000 := by
      rw [hh0_val] at h1 h2; linarith only [h1, h2, hsum_d]
    have hm := mul_le_mul_of_nonneg_left h3 hk_pos.le
    linarith only [hy₁_def, hy₂_def, hs_def, hm]
  have hx₀_lb : -1 + 9000 * s ≤ x₀ := by
    have h1 : 1 + q.re ≥ 10000 * yp := by rw [hq_eq, hh0_val] at hq_T; linarith only [hq_T.2.2]
    have h2 : 1 + xm ≤ yp := by linarith only [hsum_d, hxp_ub]
    have h3 : 9999 * yp ≤ q.re - xm := by linarith only [h1, h2]
    have hm := mul_le_mul_of_nonneg_left h3 hk_pos.le
    have hid : k * (q.re - xm) = x₀ + 1 := by
      rw [hx₀_def]
      calc k * (q.re - xm) = k * (q.re - cx) + k * L / 2 := by rw [hcx_def, hL_def]; ring
        _ = k * (q.re - cx) + 1 := by rw [hkL]; norm_num
    linarith only [hm, hid, hs_def, hs_pos]
  have hx₀_ub : x₀ ≤ 1 - 9000 * s := by
    have h1 : 1 - q.re ≥ 10000 * yp := by rw [hq_eq, hh0_val] at hq_T; linarith only [hq_T.2.1]
    have h2 : 1 - xp ≤ yp := by linarith only [hsum_d, hxm_lb]
    have h3 : 9999 * yp ≤ xp - q.re := by linarith only [h1, h2]
    have hm := mul_le_mul_of_nonneg_left h3 hk_pos.le
    have hid : k * (xp - q.re) = 1 - x₀ := by
      rw [hx₀_def]
      calc k * (xp - q.re) = k * L / 2 - k * (q.re - cx) := by rw [hcx_def, hL_def]; ring
        _ = 1 - k * (q.re - cx) := by rw [hkL]; norm_num
    linarith only [hm, hid, hs_def, hs_pos]
  have hp₁ : Gsum a b (-1) y₁ ≤ k * r := by
    have h := hmem_G pm hpm_mem
    have hx : k * (pm.re - cx) = -1 := by
      rw [hpm_eq, hcx_def]
      calc k * (xm - (xm + xp) / 2) = -(k * L) / 2 := by rw [hL_def]; ring
        _ = -1 := by rw [hkL]; norm_num
    rwa [hx] at h
  have hp₂ : Gsum a b 1 y₂ ≤ k * r := by
    have h := hmem_G pp hpp_mem
    have hx : k * (pp.re - cx) = 1 := by
      rw [hpp_eq, hcx_def]
      calc k * (xp - (xm + xp) / 2) = k * L / 2 := by rw [hL_def]; ring
        _ = 1 := by rw [hkL]; norm_num
    rwa [hx] at h
  have hqG : Gsum a b x₀ s ≤ k * r := by
    have h := hmem_G q hq_mem
    rwa [hq_eq] at h
  exact thin_normalized_impossible a b (k * r) s y₁ y₂ x₀ hs_pos hs_ub
    hy₁_nn hy₂_nn hysum hx₀_lb hx₀_ub hp₁ hp₂ hqG hmin₁ hmin₂
    (fun x => hbot_all x (-s) (by linarith only [hs_pos]))
    (fun x => hbot_all x 0 (le_refl 0)) htop_all

end MO403370

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403370.main) := by
  intro hmain
  rcases (hmain MO403370.v₀ MO403370.v₀_affineIndependent).2.2.2 with ⟨E, hE3, hET, hmax⟩
  have hlt : OMA.S_mo_403370.perimeter E < 4 := MO403370.inscribed_perimeter_lt_four hE3 hET
  obtain ⟨E', hE'3, hE'T, hgt⟩ := MO403370.exists_inscribed_perimeter_gt (sub_pos.mpr hlt)
  have hle : OMA.S_mo_403370.perimeter E' ≤ OMA.S_mo_403370.perimeter E := hmax E' hE'3 hE'T
  linarith
