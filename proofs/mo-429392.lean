import OMAStatements.S_mo_429392
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.PSeries

open scoped BigOperators Topology

namespace OMA.P_mo_429392

open OMA.S_mo_429392 (term dbarTerm)

private abbrev al (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
private abbrev G := {mn : ℤ × ℤ // mn ≠ (0, 0)}

private lemma q1 {mn : ℤ × ℤ} (hmn : mn ≠ (0, 0)) {x y : ℝ} (hy : 0 < y) :
    (mn.1 : ℂ) + (al x y) * (mn.2 : ℂ) ≠ 0 := by
  intro hz
  have him : (((mn.1 : ℂ) + (al x y) * (mn.2 : ℂ))).im = 0 := by
    rw [hz]; simp
  have hre : (((mn.1 : ℂ) + (al x y) * (mn.2 : ℂ))).re = 0 := by
    rw [hz]; simp
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero, sub_zero, Complex.I_im, mul_one,
    zero_add, Complex.intCast_re, add_zero] at him hre
  have w1 : mn.2 = 0 := by
    rcases mul_eq_zero.mp him with hy0 | w1
    · linarith
    · exact Int.cast_eq_zero.mp w1
  have hm0 : mn.1 = 0 := by
    rw [w1, Int.cast_zero, mul_zero, add_zero] at hre
    exact Int.cast_eq_zero.mp hre
  exact hmn (Prod.ext hm0 w1)

private lemma q2 {mn : ℤ × ℤ} (x y : ℝ) :
    ‖(mn.1 : ℂ) + (al x y) * (mn.2 : ℂ)‖ ^ 2 =
      ((mn.1 : ℝ) + x * (mn.2 : ℝ)) ^ 2 + (y * (mn.2 : ℝ)) ^ 2 := by
  have w2 : Complex.normSq ((mn.1 : ℂ) + (al x y) * (mn.2 : ℂ)) =
      ((mn.1 : ℝ) + x * (mn.2 : ℝ)) ^ 2 + (y * (mn.2 : ℝ)) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.intCast_im,
      Complex.add_im, Complex.mul_im, zero_add]
    ring
  rw [← Complex.normSq_eq_norm_sq, w2]

private lemma q3 {mn : ℤ × ℤ} (hmn : mn ≠ (0, 0)) {x y : ℝ} (hy : 0 < y) :
    0 < ‖(mn.1 : ℂ) + (al x y) * (mn.2 : ℂ)‖ :=
  norm_pos_iff.mpr (q1 hmn hy)

private lemma q4 {mn : ℤ × ℤ} (hmn : mn ≠ (0, 0)) (s : ℝ) {x y : ℝ} (hy : 0 < y) :
    ‖(mn.1 : ℂ) + (al x y) * (mn.2 : ℂ)‖ ^ (-s) =
      (((mn.1 : ℝ) + x * (mn.2 : ℝ)) ^ 2 + (y * (mn.2 : ℝ)) ^ 2) ^ (-s / 2) := by
  have hpos : 0 < ((mn.1 : ℝ) + x * (mn.2 : ℝ)) ^ 2 + (y * (mn.2 : ℝ)) ^ 2 := by
    rw [← q2 x y]
    exact sq_pos_of_pos (q3 hmn hy)
  have w3 : ‖(mn.1 : ℂ) + (al x y) * (mn.2 : ℂ)‖ =
      (((mn.1 : ℝ) + x * (mn.2 : ℝ)) ^ 2 + (y * (mn.2 : ℝ)) ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← q2 x y, Real.sqrt_sq (norm_nonneg _)]
  rw [w3, ← Real.rpow_mul hpos.le]
  congr 1
  ring

private lemma q5 (s : ℝ) {mn : ℤ × ℤ} (hmn : mn ≠ (0, 0)) {x y : ℝ} (hy : 0 < y) :
    dbarTerm s mn x y =
      -((s : ℂ) / 2) * (mn.2 : ℂ) *
        star ((mn.1 : ℂ) + (al x y) * (mn.2 : ℂ)) *
        ((‖(mn.1 : ℂ) + (al x y) * (mn.2 : ℂ)‖ ^ (-s - 4) : ℝ) : ℂ) := by
  let z : ℝ → ℝ → ℂ := fun t u => (mn.1 : ℂ) + ((t : ℂ) + (u : ℂ) * Complex.I) * (mn.2 : ℂ)
  let r2 : ℝ → ℝ → ℝ := fun t u => ((mn.1 : ℝ) + t * (mn.2 : ℝ)) ^ 2 + (u * (mn.2 : ℝ)) ^ 2
  have w4 : z x y ≠ 0 := q1 hmn hy
  have w5 : 0 < ‖z x y‖ := norm_pos_iff.mpr w4
  have w6 : 0 < r2 x y := by
    dsimp [r2]
    rw [← q2 x y]
    exact sq_pos_of_pos w5
  have w7 : HasDerivAt (fun t : ℝ => z t y) (mn.2 : ℂ) x := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h1 := ((ht.add_const ((y : ℂ) * Complex.I)).mul_const (mn.2 : ℂ)).const_add (mn.1 : ℂ)
    simpa [z] using h1
  have w8 : HasDerivAt (fun u : ℝ => z x u) ((mn.2 : ℂ) * Complex.I) y := by
    have hu : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    have h1 := (((hu.mul_const Complex.I).const_add (x : ℂ)).mul_const (mn.2 : ℂ)).const_add (mn.1 : ℂ)
    exact h1.congr_deriv (by ring)
  have w9 : HasDerivAt (fun t : ℝ => r2 t y) (2 * ((mn.1 : ℝ) + x * (mn.2 : ℝ)) * (mn.2 : ℝ)) x := by
    have ht : HasDerivAt (fun t : ℝ => (mn.1 : ℝ) + t * (mn.2 : ℝ)) (mn.2 : ℝ) x := by
      simpa using (((hasDerivAt_id x).mul_const (mn.2 : ℝ)).const_add (mn.1 : ℝ))
    exact ((ht.pow 2).add_const ((y * (mn.2 : ℝ)) ^ 2)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  have w10 : HasDerivAt (fun u : ℝ => r2 x u) (2 * (y * (mn.2 : ℝ)) * (mn.2 : ℝ)) y := by
    have hu : HasDerivAt (fun u : ℝ => u * (mn.2 : ℝ)) (mn.2 : ℝ) y := by
      simpa using (hasDerivAt_id y).mul_const (mn.2 : ℝ)
    exact ((hu.pow 2).const_add (((mn.1 : ℝ) + x * (mn.2 : ℝ)) ^ 2)).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
  have w11 : HasDerivAt (fun t : ℝ => (r2 t y) ^ (-s / 2))
      ((-s / 2) * (r2 x y) ^ (-s / 2 - 1) * (2 * ((mn.1 : ℝ) + x * (mn.2 : ℝ)) * (mn.2 : ℝ))) x := by
    convert w9.rpow_const (Or.inl w6.ne') using 1
    ring
  have w12 : HasDerivAt (fun u : ℝ => (r2 x u) ^ (-s / 2))
      ((-s / 2) * (r2 x y) ^ (-s / 2 - 1) * (2 * (y * (mn.2 : ℝ)) * (mn.2 : ℝ))) y := by
    convert w10.rpow_const (Or.inl w6.ne') using 1
    ring
  have w13 : HasDerivAt (fun t : ℝ => ((r2 t y ^ (-s / 2) : ℝ) : ℂ))
      (((-s / 2) * (r2 x y) ^ (-s / 2 - 1) * (2 * ((mn.1 : ℝ) + x * (mn.2 : ℝ)) * (mn.2 : ℝ)) : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x w11
  have w14 : HasDerivAt (fun u : ℝ => ((r2 x u ^ (-s / 2) : ℝ) : ℂ))
      (((-s / 2) * (r2 x y) ^ (-s / 2 - 1) * (2 * (y * (mn.2 : ℝ)) * (mn.2 : ℝ)) : ℝ) : ℂ) y :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y w12
  have w15 : ∀ t : ℝ, term s mn t y = (z t y ^ 2)⁻¹ * (((r2 t y) ^ (-s / 2) : ℝ) : ℂ) := by
    intro t
    dsimp [term, z, r2]
    rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    congr 2
    exact q4 hmn s hy
  have w16 : ∀ u : ℝ, 0 < u → term s mn x u = (z x u ^ 2)⁻¹ * (((r2 x u) ^ (-s / 2) : ℝ) : ℂ) := by
    intro u hu
    dsimp [term, z, r2]
    rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    congr 2
    exact q4 hmn s hu
  have hdx : HasDerivAt (fun t : ℝ => term s mn t y)
      ((-((2 : ℕ) * z x y ^ (2 - 1) * (mn.2 : ℂ)) / (z x y ^ 2) ^ 2) * (((r2 x y) ^ (-s / 2) : ℝ) : ℂ) +
        (z x y ^ 2)⁻¹ * (((-s / 2) * (r2 x y) ^ (-s / 2 - 1) * (2 * ((mn.1 : ℝ) + x * (mn.2 : ℝ)) * (mn.2 : ℝ)) : ℝ) : ℂ)) x := by
    have hpow := ((w7.pow 2).inv (pow_ne_zero 2 w4)).mul w13
    exact hpow.congr_of_eventuallyEq (Filter.Eventually.of_forall w15)
  have w17 : HasDerivAt (fun u : ℝ => (z x u ^ 2)⁻¹ * (((r2 x u) ^ (-s / 2) : ℝ) : ℂ))
      ((-((2 : ℕ) * z x y ^ (2 - 1) * ((mn.2 : ℂ) * Complex.I)) / (z x y ^ 2) ^ 2) * (((r2 x y) ^ (-s / 2) : ℝ) : ℂ) +
        (z x y ^ 2)⁻¹ * (((-s / 2) * (r2 x y) ^ (-s / 2 - 1) * (2 * (y * (mn.2 : ℝ)) * (mn.2 : ℝ)) : ℝ) : ℂ)) y :=
    ((w8.pow 2).inv (pow_ne_zero 2 w4)).mul w14
  have hdy : HasDerivAt (fun u : ℝ => term s mn x u)
      ((-((2 : ℕ) * z x y ^ (2 - 1) * ((mn.2 : ℂ) * Complex.I)) / (z x y ^ 2) ^ 2) * (((r2 x y) ^ (-s / 2) : ℝ) : ℂ) +
        (z x y ^ 2)⁻¹ * (((-s / 2) * (r2 x y) ^ (-s / 2 - 1) * (2 * (y * (mn.2 : ℝ)) * (mn.2 : ℝ)) : ℝ) : ℂ)) y := by
    refine w17.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hy] with u hu
    exact w16 u hu
  dsimp [dbarTerm]
  rw [hdx.deriv, hdy.deriv]
  have w18 : (r2 x y) ^ (-s / 2 - 1) = ‖z x y‖ ^ (-s - 2) := by
    have w19 : r2 x y = ‖z x y‖ ^ 2 := (q2 x y).symm
    rw [w19, show (‖z x y‖ ^ 2 : ℝ) = ‖z x y‖ ^ (2 : ℝ) by simp,
      ← Real.rpow_mul w5.le]
    congr 1; ring
  have w20 : (z x y ^ 2)⁻¹ * z x y = star (z x y) * ((‖z x y‖ ^ (-2 : ℝ) : ℝ) : ℂ) := by
    have w21 : (z x y ^ 2)⁻¹ * z x y = (z x y)⁻¹ := by
      field_simp [w4]
    rw [w21, Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.star_def]
    congr 1
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg w5.le, Real.rpow_natCast]
  have w22 : ‖z x y‖ ^ (-s - 2) * ‖z x y‖ ^ (-2 : ℝ) = ‖z x y‖ ^ (-s - 4) := by
    rw [← Real.rpow_add w5]
    congr 1; ring
  have w23 : (-((2 : ℕ) * z x y ^ (2 - 1) * (mn.2 : ℂ)) / (z x y ^ 2) ^ 2) * (((r2 x y) ^ (-s / 2) : ℝ) : ℂ) +
      Complex.I * ((-((2 : ℕ) * z x y ^ (2 - 1) * ((mn.2 : ℂ) * Complex.I)) / (z x y ^ 2) ^ 2) * (((r2 x y) ^ (-s / 2) : ℝ) : ℂ)) = 0 := by
    calc _ = ((-((2 : ℕ) * z x y ^ (2 - 1) * (mn.2 : ℂ)) / (z x y ^ 2) ^ 2) * (((r2 x y) ^ (-s / 2) : ℝ) : ℂ)) * (1 + Complex.I * Complex.I) := by ring
      _ = 0 := by simp [Complex.I_mul_I]
  have w24 : (((mn.1 : ℝ) + x * (mn.2 : ℝ) : ℝ) : ℂ) + Complex.I * ((y * (mn.2 : ℝ) : ℝ) : ℂ) = z x y := by
    dsimp [z]; push_cast; ring
  calc (1 / 2 : ℂ) *
        (((-((2 : ℕ) * z x y ^ (2 - 1) * (mn.2 : ℂ)) / (z x y ^ 2) ^ 2) * (((r2 x y) ^ (-s / 2) : ℝ) : ℂ) +
          (z x y ^ 2)⁻¹ * (((-s / 2) * r2 x y ^ (-s / 2 - 1) * (2 * ((mn.1 : ℝ) + x * (mn.2 : ℝ)) * (mn.2 : ℝ)) : ℝ) : ℂ)) +
        Complex.I *
          ((-((2 : ℕ) * z x y ^ (2 - 1) * ((mn.2 : ℂ) * Complex.I)) / (z x y ^ 2) ^ 2) * (((r2 x y) ^ (-s / 2) : ℝ) : ℂ) +
          (z x y ^ 2)⁻¹ * (((-s / 2) * r2 x y ^ (-s / 2 - 1) * (2 * (y * (mn.2 : ℝ)) * (mn.2 : ℝ)) : ℝ) : ℂ)))
      = (1 / 2 : ℂ) *
          (((-((2 : ℕ) * z x y ^ (2 - 1) * (mn.2 : ℂ)) / (z x y ^ 2) ^ 2) * (((r2 x y) ^ (-s / 2) : ℝ) : ℂ) +
            Complex.I * ((-((2 : ℕ) * z x y ^ (2 - 1) * ((mn.2 : ℂ) * Complex.I)) / (z x y ^ 2) ^ 2) * (((r2 x y) ^ (-s / 2) : ℝ) : ℂ))) +
          (z x y ^ 2)⁻¹ * (-(s : ℂ) * (mn.2 : ℂ) * (((r2 x y) ^ (-s / 2 - 1) : ℝ) : ℂ) *
            ((((mn.1 : ℝ) + x * (mn.2 : ℝ) : ℝ) : ℂ) + Complex.I * ((y * (mn.2 : ℝ) : ℝ) : ℂ)))) := by
          push_cast; ring
    _ = -((s : ℂ) / 2) * (mn.2 : ℂ) * ((z x y ^ 2)⁻¹ * z x y) * (((r2 x y) ^ (-s / 2 - 1) : ℝ) : ℂ) := by
          rw [w23, zero_add, w24]; ring
    _ = -((s : ℂ) / 2) * (mn.2 : ℂ) * star (z x y) * ((‖z x y‖ ^ (-s - 4) : ℝ) : ℂ) := by
          rw [w20, w18, ← w22]
          push_cast; ring

private lemma q6 (s : ℝ) {mn : ℤ × ℤ} (hmn : mn ≠ (0, 0)) {x y : ℝ} (hy : 0 < y) :
    (dbarTerm s mn x y).im =
      (s / 2) * y * (mn.2 : ℝ) ^ 2 *
        ‖(mn.1 : ℂ) + (al x y) * (mn.2 : ℂ)‖ ^ (-s - 4) := by
  rw [q5 s hmn hy]
  simp only [Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.ofReal_re, add_zero,
    Complex.neg_re, Complex.div_ofNat_re, Complex.intCast_re, Complex.intCast_im,
    Complex.star_def, Complex.conj_im, Complex.add_im, Complex.mul_re, Complex.I_re,
    Complex.I_im, mul_one, zero_add, sub_zero, Complex.neg_im, Complex.div_ofNat_im]
  ring

private lemma q7 {s : ℝ} (hs : 0 < s) {mn : ℤ × ℤ} (hmn : mn ≠ (0, 0))
    {x y : ℝ} (hy : 0 < y) :
    ‖dbarTerm s mn x y‖ ≤
      (s / (2 * y)) *
        ‖(mn.1 : ℂ) + (al x y) * (mn.2 : ℂ)‖ ^ (-s - 2) := by
  let z : ℂ := (mn.1 : ℂ) + (al x y) * (mn.2 : ℂ)
  have hzp : 0 < ‖z‖ := q3 hmn hy
  rw [q5 s hmn hy]
  change ‖-((s : ℂ) / 2) * (mn.2 : ℂ) * star z * ((‖z‖ ^ (-s - 4) : ℝ) : ℂ)‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_div, Complex.norm_real,
    Complex.norm_real, Complex.norm_intCast, Complex.star_def, Complex.norm_conj,
    Real.norm_of_nonneg hs.le, Complex.norm_ofNat,
    Real.norm_of_nonneg (Real.rpow_nonneg hzp.le _)]
  have hy_abs : y * |(mn.2 : ℝ)| ≤ ‖z‖ := by
    have him : z.im = y * (mn.2 : ℝ) := by
      dsimp [z]
      simp [Complex.add_im, Complex.mul_im]
    calc y * |(mn.2 : ℝ)| = |y * (mn.2 : ℝ)| := by rw [abs_mul, abs_of_pos hy]
      _ = |z.im| := by rw [him]
      _ ≤ ‖z‖ := Complex.abs_im_le_norm z
  have h1 : |(mn.2 : ℝ)| ≤ ‖z‖ / y := (le_div_iff₀ hy).mpr (by linarith)
  have hmul : ‖z‖ * ‖z‖ ^ (-s - 4) = ‖z‖ ^ (-s - 3) := by
    conv_lhs => lhs; rw [← Real.rpow_one ‖z‖]
    rw [← Real.rpow_add hzp]
    congr 1; ring
  have w25 : (‖z‖ / y) * ‖z‖ * ‖z‖ ^ (-s - 4) = (1 / y) * ‖z‖ ^ (-s - 2) := by
    calc (‖z‖ / y) * ‖z‖ * ‖z‖ ^ (-s - 4)
        = (1 / y) * (‖z‖ ^ (2 : ℝ) * ‖z‖ ^ (-s - 4)) := by
            rw [Real.rpow_two]; ring
      _ = (1 / y) * ‖z‖ ^ (-s - 2) := by
            rw [← Real.rpow_add hzp]; congr 2; ring
  calc (s / 2) * |(mn.2 : ℝ)| * ‖z‖ * ‖z‖ ^ (-s - 4)
      ≤ (s / 2) * (‖z‖ / y) * ‖z‖ * ‖z‖ ^ (-s - 4) := by
        gcongr
    _ = (s / (2 * y)) * ‖z‖ ^ (-s - 2) := by
        rw [show (s / 2) * (‖z‖ / y) * ‖z‖ * ‖z‖ ^ (-s - 4) =
          (s / 2) * ((‖z‖ / y) * ‖z‖ * ‖z‖ ^ (-s - 4)) by ring, w25]
        ring

private lemma q8 (mn : ℤ × ℤ) {x y : ℝ} (hy : 0 < y) :
    (mn.1 : ℝ) ^ 2 + (mn.2 : ℝ) ^ 2 ≤
      (2 + (1 + 2 * x ^ 2) / y ^ 2) *
        ‖(mn.1 : ℂ) + (al x y) * (mn.2 : ℂ)‖ ^ 2 := by
  rw [q2 x y]
  have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
  have hn : (mn.2 : ℝ) ^ 2 = (1 / y ^ 2) * (y * (mn.2 : ℝ)) ^ 2 := by
    field_simp [hy.ne']
  have hm : (mn.1 : ℝ) ^ 2 ≤ 2 * ((mn.1 : ℝ) + x * (mn.2 : ℝ)) ^ 2 + 2 * x ^ 2 * (mn.2 : ℝ) ^ 2 := by
    have h := sq_nonneg (((mn.1 : ℝ) + x * (mn.2 : ℝ)) + x * (mn.2 : ℝ))
    linarith [show ((mn.1 : ℝ) + x * (mn.2 : ℝ) + x * (mn.2 : ℝ)) ^ 2 =
      ((mn.1 : ℝ) + x * (mn.2 : ℝ)) ^ 2 + 2 * ((mn.1 : ℝ) + x * (mn.2 : ℝ)) * (x * (mn.2 : ℝ)) +
        (x * (mn.2 : ℝ)) ^ 2 by ring,
      show (mn.1 : ℝ) ^ 2 = (((mn.1 : ℝ) + x * (mn.2 : ℝ)) - x * (mn.2 : ℝ)) ^ 2 by ring]
  calc (mn.1 : ℝ) ^ 2 + (mn.2 : ℝ) ^ 2
      ≤ 2 * ((mn.1 : ℝ) + x * (mn.2 : ℝ)) ^ 2 + (1 + 2 * x ^ 2) * (mn.2 : ℝ) ^ 2 := by linarith
    _ = 2 * ((mn.1 : ℝ) + x * (mn.2 : ℝ)) ^ 2 + ((1 + 2 * x ^ 2) / y ^ 2) * (y * (mn.2 : ℝ)) ^ 2 := by
          rw [hn]; ring
    _ ≤ (2 + (1 + 2 * x ^ 2) / y ^ 2) *
          (((mn.1 : ℝ) + x * (mn.2 : ℝ)) ^ 2 + (y * (mn.2 : ℝ)) ^ 2) := by
          have h1 : 0 ≤ (1 + 2 * x ^ 2) / y ^ 2 := by positivity
          have h2 : 0 ≤ ((mn.1 : ℝ) + x * (mn.2 : ℝ)) ^ 2 := sq_nonneg _
          have h3 : 0 ≤ (y * (mn.2 : ℝ)) ^ 2 := sq_nonneg _
          nlinarith

private lemma q9 (k : ℕ) (hk : 1 ≤ k) :
    ((Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
      (fun mn : ℤ × ℤ => max mn.1.natAbs mn.2.natAbs = k)).card ≤ 12 * k := by
  let S₁ : Finset (ℤ × ℤ) := ({-(k : ℤ), (k : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(k : ℤ)) k
  let S₂ : Finset (ℤ × ℤ) := Finset.Icc (-(k : ℤ)) k ×ˢ ({-(k : ℤ), (k : ℤ)} : Finset ℤ)
  have hsub : ((Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
      (fun mn : ℤ × ℤ => max mn.1.natAbs mn.2.natAbs = k)) ⊆ S₁ ∪ S₂ := by
    intro mn hmn
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmn
    rcases hmn with ⟨⟨hm, hn⟩, hmax⟩
    have w26 : mn.1.natAbs = k ∨ mn.2.natAbs = k := by
      rcases le_total mn.1.natAbs mn.2.natAbs with h | h
      · right; rwa [max_eq_right h] at hmax
      · left; rwa [max_eq_left h] at hmax
    rw [Finset.mem_union]
    rcases w26 with hm_eq | hn_eq
    · left
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_Icc.mpr hn⟩
      rcases Int.natAbs_eq mn.1 with h1 | h1
      · rw [h1, hm_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rw [h1, hm_eq]; exact Finset.mem_insert_self _ _
    · right
      rw [Finset.mem_product]
      refine ⟨Finset.mem_Icc.mpr hm, ?_⟩
      rcases Int.natAbs_eq mn.2 with h2 | h2
      · rw [h2, hn_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rw [h2, hn_eq]; exact Finset.mem_insert_self _ _
  have w27 : (Finset.Icc (-(k : ℤ)) k).card = 2 * k + 1 := by
    rw [Int.card_Icc]
    omega
  have hS₁ : S₁.card ≤ 2 * (2 * k + 1) := by
    rw [Finset.card_product, w27]
    exact Nat.mul_le_mul_right _ (Finset.card_le_two)
  have hS₂ : S₂.card ≤ (2 * k + 1) * 2 := by
    rw [Finset.card_product, w27]
    exact Nat.mul_le_mul_left _ (Finset.card_le_two)
  calc _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ ≤ 2 * (2 * k + 1) + (2 * k + 1) * 2 := add_le_add hS₁ hS₂
    _ ≤ 12 * k := by omega

private lemma q10 {s : ℝ} (hs : 0 < s) {x y : ℝ} (hy : 0 < y) :
    Summable (fun mn : G => dbarTerm s mn.1 x y) := by
  refine Summable.of_norm ?_
  let C : ℝ := 2 + (1 + 2 * x ^ 2) / y ^ 2
  have hC : 0 < C := by positivity
  let M : ℝ := (s / (2 * y)) * C ^ (1 + s / 2) * 12
  have hM : 0 ≤ M := by positivity
  have w28 : Summable (fun k : ℕ => M * (k : ℝ) ^ (-(1 + s))) := by
    refine ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + s)).mul_left M).congr
      fun k => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg k)]
  refine summable_of_sum_le (c := M * ∑' k : ℕ, (k : ℝ) ^ (-(1 + s)))
    (fun _ => norm_nonneg _) (fun S => ?_)
  let K : ℕ := S.sup (fun mn => max mn.1.1.natAbs mn.1.2.natAbs)
  have w29 : ∀ mn : G,
      ‖dbarTerm s mn.1 x y‖ ≤
        (s / (2 * y)) * C ^ (1 + s / 2) *
          ((max mn.1.1.natAbs mn.1.2.natAbs : ℕ) : ℝ) ^ (-(2 + s)) := by
    intro mn
    let k : ℕ := max mn.1.1.natAbs mn.1.2.natAbs
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      have h1 : mn.1.1.natAbs = 0 := by omega
      have h2 : mn.1.2.natAbs = 0 := by omega
      exact mn.2 (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
    have w30 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    let z : ℂ := (mn.1.1 : ℂ) + (al x y) * (mn.1.2 : ℂ)
    have hzp : 0 < ‖z‖ := q3 mn.2 hy
    have hkz : (k : ℝ) ^ 2 ≤ C * ‖z‖ ^ 2 := by
      have w31 : (k : ℝ) ^ 2 ≤ (mn.1.1 : ℝ) ^ 2 + (mn.1.2 : ℝ) ^ 2 := by
        rcases le_total mn.1.1.natAbs mn.1.2.natAbs with h | h
        · have hk_def : (k : ℝ) = |(mn.1.2 : ℝ)| := by
            dsimp [k]; rw [max_eq_right h, Nat.cast_natAbs, Int.cast_abs]
          rw [hk_def, sq_abs]
          linarith [sq_nonneg (mn.1.1 : ℝ)]
        · have hk_def : (k : ℝ) = |(mn.1.1 : ℝ)| := by
            dsimp [k]; rw [max_eq_left h, Nat.cast_natAbs, Int.cast_abs]
          rw [hk_def, sq_abs]
          linarith [sq_nonneg (mn.1.2 : ℝ)]
      exact w31.trans (q8 mn.1 hy)
    have hrpow_le : ‖z‖ ^ (-s - 2) ≤ C ^ (1 + s / 2) * (k : ℝ) ^ (-(2 + s)) := by
      have h1 : (k : ℝ) ^ 2 / C ≤ ‖z‖ ^ 2 := (div_le_iff₀ hC).mpr (by linarith)
      have h2 : ‖z‖ ^ (-s - 2) ≤ ((k : ℝ) ^ 2 / C) ^ (-(1 + s / 2)) := by
        have hpow_le := Real.rpow_le_rpow_of_nonpos (div_pos (sq_pos_of_pos w30) hC) h1
          (by linarith : -(1 + s / 2) ≤ 0)
        have heq : ‖z‖ ^ (-s - 2) = (‖z‖ ^ 2) ^ (-(1 + s / 2)) := by
          rw [show (‖z‖ ^ 2 : ℝ) = ‖z‖ ^ (2 : ℝ) by simp, ← Real.rpow_mul hzp.le]
          congr 1; ring
        rwa [heq]
      have hdiv : ((k : ℝ) ^ 2 / C) ^ (-(1 + s / 2)) =
          C ^ (1 + s / 2) * (k : ℝ) ^ (-(2 + s)) := by
        rw [Real.div_rpow (sq_nonneg _) hC.le, Real.rpow_neg hC.le, div_inv_eq_mul,
          show ((k : ℝ) ^ 2) = (k : ℝ) ^ (2 : ℝ) by simp, ← Real.rpow_mul w30.le,
          show (2 : ℝ) * -(1 + s / 2) = -(2 + s) by ring]
        ring
      rw [hdiv] at h2
      exact h2
    calc ‖dbarTerm s mn.1 x y‖ ≤ (s / (2 * y)) * ‖z‖ ^ (-s - 2) := q7 hs mn.2 hy
      _ ≤ (s / (2 * y)) * (C ^ (1 + s / 2) * (k : ℝ) ^ (-(2 + s))) := by
          gcongr
      _ = (s / (2 * y)) * C ^ (1 + s / 2) * (k : ℝ) ^ (-(2 + s)) := by ring
  let w32 : Finset (ℤ × ℤ) := Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K
  have w33 : ∀ mn ∈ S, mn.1 ∈ w32 := by
    intro mn hmn
    have hle : max mn.1.1.natAbs mn.1.2.natAbs ≤ K :=
      Finset.le_sup (f := fun mn : G => max mn.1.1.natAbs mn.1.2.natAbs) hmn
    have h1 : -(K : ℤ) ≤ mn.1.1 ∧ mn.1.1 ≤ K := by omega
    have h2 : -(K : ℤ) ≤ mn.1.2 ∧ mn.1.2 ≤ K := by omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h1, Finset.mem_Icc.mpr h2⟩
  calc ∑ mn ∈ S, ‖dbarTerm s mn.1 x y‖
      ≤ ∑ mn ∈ S, (s / (2 * y)) * C ^ (1 + s / 2) *
          ((max mn.1.1.natAbs mn.1.2.natAbs : ℕ) : ℝ) ^ (-(2 + s)) :=
        Finset.sum_le_sum fun mn _ => w29 mn
    _ ≤ ∑ mn ∈ S.image Subtype.val, (s / (2 * y)) * C ^ (1 + s / 2) *
          ((max mn.1.natAbs mn.2.natAbs : ℕ) : ℝ) ^ (-(2 + s)) := by
        rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
    _ ≤ ∑ mn ∈ w32.filter (fun mn : ℤ × ℤ => mn ≠ (0, 0)),
          (s / (2 * y)) * C ^ (1 + s / 2) *
            ((max mn.1.natAbs mn.2.natAbs : ℕ) : ℝ) ^ (-(2 + s)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro mn hmn
        rcases Finset.mem_image.mp hmn with ⟨⟨mn', hne⟩, hmS, rfl⟩
        exact Finset.mem_filter.mpr ⟨w33 ⟨mn', hne⟩ hmS, hne⟩
    _ = ∑ k ∈ Finset.Icc 1 K,
          ∑ mn ∈ (w32.filter (fun mn : ℤ × ℤ => mn ≠ (0, 0))).filter
            (fun mn : ℤ × ℤ => max mn.1.natAbs mn.2.natAbs = k),
            (s / (2 * y)) * C ^ (1 + s / 2) *
              ((max mn.1.natAbs mn.2.natAbs : ℕ) : ℝ) ^ (-(2 + s)) := by
        refine (Finset.sum_fiberwise_of_maps_to
          (s := w32.filter (fun mn : ℤ × ℤ => mn ≠ (0, 0)))
          (t := Finset.Icc 1 K)
          (g := fun mn : ℤ × ℤ => max mn.1.natAbs mn.2.natAbs)
          (fun mn hmn => ?_)
          (fun mn => (s / (2 * y)) * C ^ (1 + s / 2) *
            ((max mn.1.natAbs mn.2.natAbs : ℕ) : ℝ) ^ (-(2 + s)))).symm
        rcases Finset.mem_filter.mp hmn with ⟨hbx, hne⟩
        rcases Finset.mem_product.mp hbx with ⟨h1, h2⟩
        rw [Finset.mem_Icc] at h1 h2 ⊢
        have hk0 : max mn.1.natAbs mn.2.natAbs ≠ 0 := by
          intro h0
          have : mn.1.natAbs = 0 ∧ mn.2.natAbs = 0 := by omega
          exact hne (Prod.ext (Int.natAbs_eq_zero.mp this.1) (Int.natAbs_eq_zero.mp this.2))
        omega
    _ = ∑ k ∈ Finset.Icc 1 K,
          ∑ mn ∈ (w32.filter (fun mn : ℤ × ℤ => mn ≠ (0, 0))).filter
            (fun mn : ℤ × ℤ => max mn.1.natAbs mn.2.natAbs = k),
            (s / (2 * y)) * C ^ (1 + s / 2) * (k : ℝ) ^ (-(2 + s)) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun mn hmn => ?_
        rw [(Finset.mem_filter.mp hmn).2]
    _ ≤ ∑ k ∈ Finset.Icc 1 K, ∑ mn ∈ w32.filter (fun mn : ℤ × ℤ => max mn.1.natAbs mn.2.natAbs = k),
          (s / (2 * y)) * C ^ (1 + s / 2) * (k : ℝ) ^ (-(2 + s)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro mn hmn
        simp only [Finset.mem_filter] at hmn ⊢
        exact ⟨hmn.1.1, hmn.2⟩
    _ ≤ ∑ k ∈ Finset.Icc 1 K, M * (k : ℝ) ^ (-(1 + s)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have w34 : w32.filter (fun mn : ℤ × ℤ => max mn.1.natAbs mn.2.natAbs = k) ⊆
            (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
              (fun mn : ℤ × ℤ => max mn.1.natAbs mn.2.natAbs = k) := by
          intro mn hmn
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmn ⊢
          have h1 : -(k : ℤ) ≤ mn.1 ∧ mn.1 ≤ k := by omega
          have h2 : -(k : ℤ) ≤ mn.2 ∧ mn.2 ≤ k := by omega
          exact ⟨⟨h1, h2⟩, hmn.2⟩
        have w35 : (w32.filter (fun mn : ℤ × ℤ => max mn.1.natAbs mn.2.natAbs = k)).card ≤ 12 * k :=
          (Finset.card_le_card w34).trans (q9 k hk1)
        rw [Finset.sum_const, nsmul_eq_mul]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have w36 : (12 * (k : ℝ)) * ((s / (2 * y)) * C ^ (1 + s / 2) * (k : ℝ) ^ (-(2 + s))) =
            M * (k : ℝ) ^ (-(1 + s)) := by
          calc (12 * (k : ℝ)) * ((s / (2 * y)) * C ^ (1 + s / 2) * (k : ℝ) ^ (-(2 + s)))
              = M * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(2 + s))) := by
                dsimp [M]; rw [Real.rpow_one]; ring
            _ = M * (k : ℝ) ^ (-(1 + s)) := by
                rw [← Real.rpow_add hk_pos]; congr 2; ring
        calc ((w32.filter (fun mn : ℤ × ℤ => max mn.1.natAbs mn.2.natAbs = k)).card : ℝ) *
              ((s / (2 * y)) * C ^ (1 + s / 2) * (k : ℝ) ^ (-(2 + s)))
            ≤ (12 * (k : ℝ)) * ((s / (2 * y)) * C ^ (1 + s / 2) * (k : ℝ) ^ (-(2 + s))) := by
              gcongr
              exact_mod_cast w35
          _ = M * (k : ℝ) ^ (-(1 + s)) := w36
    _ ≤ ∑' k : ℕ, M * (k : ℝ) ^ (-(1 + s)) :=
        w28.sum_le_tsum _ (fun k _ => by positivity)
    _ = M * ∑' k : ℕ, (k : ℝ) ^ (-(1 + s)) := tsum_mul_left

private lemma q11 {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (N₀ : ℕ) (hN₀ : 1 ≤ N₀) :
    (1 : ℝ) / (8 * (N₀ : ℝ)) ≤
      s * ∑ n ∈ Finset.Ico N₀ (N₀ * 2 ^ Nat.ceil (1 / s)), (n : ℝ) ^ (-(1 + s)) := by
  let L : ℕ := Nat.ceil (1 / s)
  have w37 : 1 / s ≤ (L : ℝ) := Nat.le_ceil (1 / s)
  have hLs : 1 ≤ (L : ℝ) * s := (div_le_iff₀ hs).mp w37
  have w38 : ∀ j : ℕ,
      (N₀ : ℝ) ^ (-s) * (2 : ℝ) ^ (-(1 + s)) * ((2 : ℝ) ^ (-s)) ^ j ≤
        ∑ n ∈ Finset.Ico (N₀ * 2 ^ j) (N₀ * 2 ^ (j + 1)), (n : ℝ) ^ (-(1 + s)) := by
    intro j
    have w39 : (Finset.Ico (N₀ * 2 ^ j) (N₀ * 2 ^ (j + 1))).card = N₀ * 2 ^ j := by
      rw [Nat.card_Ico, show N₀ * 2 ^ (j + 1) = 2 * (N₀ * 2 ^ j) by ring]
      omega
    have w40 : ∀ n ∈ Finset.Ico (N₀ * 2 ^ j) (N₀ * 2 ^ (j + 1)),
        ((N₀ * 2 ^ (j + 1) : ℕ) : ℝ) ^ (-(1 + s)) ≤ (n : ℝ) ^ (-(1 + s)) := by
      intro n hn
      have hn1 : N₀ * 2 ^ j ≤ n := (Finset.mem_Ico.mp hn).1
      have hn2 : n ≤ N₀ * 2 ^ (j + 1) := (Finset.mem_Ico.mp hn).2.le
      have w41 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by
        have : 0 < N₀ * 2 ^ j := Nat.mul_pos hN₀ (pow_pos (by norm_num) _)
        omega)
      exact Real.rpow_le_rpow_of_nonpos w41 (by exact_mod_cast hn2) (by linarith)
    calc (N₀ : ℝ) ^ (-s) * (2 : ℝ) ^ (-(1 + s)) * ((2 : ℝ) ^ (-s)) ^ j
        = (N₀ * (2 : ℝ) ^ j) * ((N₀ : ℝ) * (2 : ℝ) ^ (j + 1)) ^ (-(1 + s)) := by
          have w42 : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
          have w43 : (0 : ℝ) < (2 : ℝ) := by norm_num
          have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          rw [Real.mul_rpow w42.le (by positivity), ← Real.rpow_natCast (2 : ℝ) (j + 1),
            ← Real.rpow_mul w43.le, ← Real.rpow_natCast (2 : ℝ) j,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) j, ← Real.rpow_mul w43.le, hj1]
          have w44 : (N₀ : ℝ) * (N₀ : ℝ) ^ (-(1 + s)) = (N₀ : ℝ) ^ (-s) := by
            conv_lhs => lhs; rw [← Real.rpow_one (N₀ : ℝ)]
            rw [← Real.rpow_add w42]
            congr 1; ring
          have w45 : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((j : ℝ) + 1) * -(1 + s)) =
              (2 : ℝ) ^ (-(1 + s)) * (2 : ℝ) ^ (-s * (j : ℝ)) := by
            rw [← Real.rpow_add w43, ← Real.rpow_add w43]
            congr 1; ring
          calc (N₀ : ℝ) ^ (-s) * (2 : ℝ) ^ (-(1 + s)) * (2 : ℝ) ^ (-s * (j : ℝ))
              = ((N₀ : ℝ) * (N₀ : ℝ) ^ (-(1 + s))) * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (((j : ℝ) + 1) * -(1 + s))) := by
                rw [w44, w45]; ring
            _ = (N₀ : ℝ) * (2 : ℝ) ^ (j : ℝ) * ((N₀ : ℝ) ^ (-(1 + s)) * (2 : ℝ) ^ (((j : ℝ) + 1) * -(1 + s))) := by
                ring
      _ = (Finset.Ico (N₀ * 2 ^ j) (N₀ * 2 ^ (j + 1))).card •
            ((N₀ * 2 ^ (j + 1) : ℕ) : ℝ) ^ (-(1 + s)) := by
          rw [w39, nsmul_eq_mul]
          push_cast; rfl
      _ ≤ ∑ n ∈ Finset.Ico (N₀ * 2 ^ j) (N₀ * 2 ^ (j + 1)), (n : ℝ) ^ (-(1 + s)) := by
          rw [← Finset.sum_const]
          exact Finset.sum_le_sum w40
  have w46 : ∑ n ∈ Finset.Ico N₀ (N₀ * 2 ^ L), (n : ℝ) ^ (-(1 + s)) =
      ∑ j ∈ Finset.range L, ∑ n ∈ Finset.Ico (N₀ * 2 ^ j) (N₀ * 2 ^ (j + 1)), (n : ℝ) ^ (-(1 + s)) := by
    induction L with
    | zero => simp
    | succ k ih =>
      have hk1 : N₀ ≤ N₀ * 2 ^ k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))
      have hk2 : N₀ * 2 ^ k ≤ N₀ * 2 ^ (k + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
      rw [Finset.sum_range_succ, ← ih, Finset.sum_Ico_consecutive _ hk1 hk2]
  have w47 : (1 - ((2 : ℝ) ^ (-s)) ^ L) / (1 - (2 : ℝ) ^ (-s)) =
      ∑ j ∈ Finset.range L, ((2 : ℝ) ^ (-s)) ^ j := by
    have w48 : (2 : ℝ) ^ (-s) ≠ 1 := by
      have : (2 : ℝ) ^ (-s) < (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      linarith [Real.rpow_zero (2 : ℝ)]
    rw [geom_sum_eq w48]
    field_simp [sub_ne_zero.mpr w48]
    ring
  have w49 : ((2 : ℝ) ^ (-s)) ^ L ≤ 1 / 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) L, ← Real.rpow_mul (by norm_num)]
    calc (2 : ℝ) ^ (-s * (L : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have w50 : 0 < 1 - (2 : ℝ) ^ (-s) := by
    have : (2 : ℝ) ^ (-s) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    linarith [Real.rpow_zero (2 : ℝ)]
  have w51 : 1 - (2 : ℝ) ^ (-s) ≤ s := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
    have hexp : 1 - s * Real.log 2 ≤ (2 : ℝ) ^ (-s) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      linarith [Real.add_one_le_exp (Real.log 2 * (-s))]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hN0_rpow : (1 : ℝ) / (N₀ : ℝ) ≤ (N₀ : ℝ) ^ (-s) := by
    rw [one_div, ← Real.rpow_neg_one (N₀ : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN₀) (by linarith)
  have h2_rpow : (1 : ℝ) / 4 ≤ (2 : ℝ) ^ (-(1 + s)) := by
    rw [show (1 : ℝ) / 4 = (2 : ℝ) ^ (-2 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hsum_ge : (N₀ : ℝ) ^ (-s) * (2 : ℝ) ^ (-(1 + s)) * ((1 / 2) / s) ≤
      ∑ n ∈ Finset.Ico N₀ (N₀ * 2 ^ L), (n : ℝ) ^ (-(1 + s)) := by
    have h12 : (1 / 2 : ℝ) ≤ 1 - ((2 : ℝ) ^ (-s)) ^ L := by linarith [w49]
    have w52 : (1 / 2 : ℝ) / s ≤ (1 - ((2 : ℝ) ^ (-s)) ^ L) / (1 - (2 : ℝ) ^ (-s)) :=
      div_le_div₀ (by positivity) h12 w50 w51
    calc (N₀ : ℝ) ^ (-s) * (2 : ℝ) ^ (-(1 + s)) * ((1 / 2) / s)
        ≤ (N₀ : ℝ) ^ (-s) * (2 : ℝ) ^ (-(1 + s)) * ((1 - ((2 : ℝ) ^ (-s)) ^ L) / (1 - (2 : ℝ) ^ (-s))) :=
          mul_le_mul_of_nonneg_left w52 (by positivity)
      _ = ∑ j ∈ Finset.range L, (N₀ : ℝ) ^ (-s) * (2 : ℝ) ^ (-(1 + s)) * ((2 : ℝ) ^ (-s)) ^ j := by
          rw [w47, Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range L, ∑ n ∈ Finset.Ico (N₀ * 2 ^ j) (N₀ * 2 ^ (j + 1)), (n : ℝ) ^ (-(1 + s)) :=
          Finset.sum_le_sum fun j _ => w38 j
      _ = ∑ n ∈ Finset.Ico N₀ (N₀ * 2 ^ L), (n : ℝ) ^ (-(1 + s)) := w46.symm
  calc (1 : ℝ) / (8 * (N₀ : ℝ)) = ((1 : ℝ) / (N₀ : ℝ)) * (1 / 4) * (1 / 2) := by ring
    _ ≤ (N₀ : ℝ) ^ (-s) * (2 : ℝ) ^ (-(1 + s)) * (1 / 2) := by gcongr
    _ = s * ((N₀ : ℝ) ^ (-s) * (2 : ℝ) ^ (-(1 + s)) * ((1 / 2) / s)) := by
        field_simp [hs.ne']
    _ ≤ s * ∑ n ∈ Finset.Ico N₀ (N₀ * 2 ^ L), (n : ℝ) ^ (-(1 + s)) := by
        gcongr

theorem mo_429392 :
    ∀ (x y : ℝ), 0 < y →
      (∀ (s : ℝ), 0 < s →
        Summable (fun mn : {mn : ℤ × ℤ // mn ≠ (0, 0)} => dbarTerm s mn.1 x y)) ∧
      ¬ Filter.Tendsto
          (fun s : ℝ => ∑' mn : {mn : ℤ × ℤ // mn ≠ (0, 0)}, dbarTerm s mn.1 x y)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds 0) := by
  intro x y hy
  refine ⟨fun s hs => q10 hs hy, ?_⟩
  intro htend
  let N₀ : ℕ := max 1 (Nat.ceil (2 / y))
  have w53 : 1 ≤ N₀ := le_max_left 1 _
  have hyN₀ : 2 ≤ y * (N₀ : ℝ) := by
    have hceil : 2 / y ≤ (N₀ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    exact (div_le_iff₀ hy).mp hceil |>.trans_eq (mul_comm _ _)
  let Y : ℝ := max (y ^ 2) (y ^ 3)
  have hY : 0 < Y := lt_of_lt_of_le (sq_pos_of_pos hy) (le_max_left _ _)
  let c₀ : ℝ := 1 / (1024 * (N₀ : ℝ) * Y)
  have hc₀ : 0 < c₀ := by positivity
  have w54 : ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      c₀ ≤ (∑' mn : G, dbarTerm s mn.1 x y).im := by
    intro s hs hs1
    have w55 := q10 hs (x := x) hy
    have w56 : Summable (fun mn : G => (dbarTerm s mn.1 x y).im) :=
      Complex.imCLM.summable w55
    have w57 : (∑' mn : G, dbarTerm s mn.1 x y).im =
        ∑' mn : G, (dbarTerm s mn.1 x y).im :=
      Complex.imCLM.map_tsum w55
    rw [w57]
    let L : ℕ := Nat.ceil (1 / s)
    let Ns : Finset ℕ := Finset.Ico N₀ (N₀ * 2 ^ L)
    let w58 : ℕ → ℕ → G := fun n k =>
      if h : n = 0 then ⟨(1, 0), by simp⟩
      else ⟨(Int.ceil (-x * (n : ℝ)) + (k : ℤ), (n : ℤ)), by
        intro h0
        exact h (Int.ofNat.inj (congrArg Prod.snd h0))⟩
    let w59 : ℕ → Finset G := fun n =>
      (Finset.range (Nat.floor (y * (n : ℝ)))).image (w58 n)
    let S : Finset G := Ns.biUnion w59
    have w60 : (Ns : Set ℕ).PairwiseDisjoint w59 := by
      intro n₁ hn₁ n₂ hn₂ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro mn h1 h2
      rcases Finset.mem_image.mp h1 with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨k₂, _, h_eq⟩
      have w61 : n₁ ≠ 0 := by have := (Finset.mem_Ico.mp hn₁).1; omega
      have w62 : n₂ ≠ 0 := by have := (Finset.mem_Ico.mp hn₂).1; omega
      simp only [w58, dif_neg w61, dif_neg w62, Subtype.mk.injEq, Prod.mk.injEq] at h_eq
      exact hne (Int.ofNat.inj h_eq.2).symm
    have w63 : ∑ mn ∈ S, (dbarTerm s mn.1 x y).im ≤
        ∑' mn : G, (dbarTerm s mn.1 x y).im := by
      refine w56.sum_le_tsum S (fun mn _ => ?_)
      rw [q6 s mn.2 hy]
      positivity
    have w64 : ∀ n ∈ Ns,
        (s / (128 * Y)) * (n : ℝ) ^ (-(1 + s)) ≤ ∑ mn ∈ w59 n, (dbarTerm s mn.1 x y).im := by
      intro n hn
      have hn_ge : N₀ ≤ n := (Finset.mem_Ico.mp hn).1
      have w65 : n ≠ 0 := by omega
      have w66 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hyn2 : 2 ≤ y * (n : ℝ) := by
        calc (2 : ℝ) ≤ y * (N₀ : ℝ) := hyN₀
          _ ≤ y * (n : ℝ) := by gcongr
      have hinj : Set.InjOn (w58 n) ↑(Finset.range (Nat.floor (y * (n : ℝ)))) := by
        intro k₁ _ k₂ _ h_eq
        simp only [w58, dif_neg w65, Subtype.mk.injEq, Prod.mk.injEq] at h_eq
        omega
      rw [Finset.sum_image hinj]
      have w67 : ∀ k ∈ Finset.range (Nat.floor (y * (n : ℝ))),
          (s / (64 * (y ^ (3 + s) * (n : ℝ) ^ (2 + s)))) ≤ (dbarTerm s (w58 n k).1 x y).im := by
        intro k hk
        have w68 : k < Nat.floor (y * (n : ℝ)) := Finset.mem_range.mp hk
        have w69 : (w58 n k).1 = (Int.ceil (-x * (n : ℝ)) + (k : ℤ), (n : ℤ)) := by
          simp [w58, dif_neg w65]
        rw [q6 s (w58 n k).2 hy, w69]
        dsimp only
        let m : ℤ := Int.ceil (-x * (n : ℝ)) + (k : ℤ)
        have hm_lo : 0 ≤ (m : ℝ) + x * (n : ℝ) := by
          have := Int.le_ceil (-x * (n : ℝ))
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          dsimp [m]; push_cast; linarith
        have hm_hi : (m : ℝ) + x * (n : ℝ) < y * (n : ℝ) := by
          have hceil : (Int.ceil (-x * (n : ℝ)) : ℝ) < -x * (n : ℝ) + 1 :=
            Int.ceil_lt_add_one _
          have hk_le : (k : ℝ) + 1 ≤ (Nat.floor (y * (n : ℝ)) : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt w68
          have hfl : (Nat.floor (y * (n : ℝ)) : ℝ) ≤ y * (n : ℝ) :=
            Nat.floor_le (by positivity)
          dsimp [m]; push_cast; linarith
        have w70 : (m, (n : ℤ)) ≠ (0, 0) := by
          intro h0
          exact w65 (Int.ofNat.inj (congrArg Prod.snd h0))
        have w71 : ‖(m : ℂ) + (al x y) * (n : ℂ)‖ ≤
            √2 * (y * (n : ℝ)) := by
          have hsq : ‖(m : ℂ) + (al x y) * (n : ℂ)‖ ^ 2 ≤
              (√2 * (y * (n : ℝ))) ^ 2 := by
            have hns := q2 (mn := (m, (n : ℤ))) x y
            push_cast at hns
            rw [hns]
            rw [mul_pow (√2), Real.sq_sqrt (by norm_num)]
            have h1 : ((m : ℝ) + x * (n : ℝ)) ^ 2 ≤ (y * (n : ℝ)) ^ 2 := by
              nlinarith
            linarith
          have w72 := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at w72
        have hrpow_ge : (√2 * (y * (n : ℝ))) ^ (-s - 4) ≤
            ‖(m : ℂ) + (al x y) * (n : ℂ)‖ ^ (-s - 4) := by
          have w73 : 0 < ‖(m : ℂ) + (al x y) * (n : ℂ)‖ := by
            simpa using q3 (x := x) w70 hy
          exact Real.rpow_le_rpow_of_nonpos w73 w71 (by linarith)
        have h2pow : (1 : ℝ) / 32 ≤ (√2) ^ (-s - 4) := by
          have w74 : √2 ≤ 2 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_le_sqrt (by norm_num)
          have h1 : (2 : ℝ) ^ (-s - 4) ≤ (√2) ^ (-s - 4) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) w74 (by linarith)
          have h4 : (2 : ℝ) ^ (-5 : ℝ) ≤ (2 : ℝ) ^ (-s - 4) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          calc (1 : ℝ) / 32 = (2 : ℝ) ^ (-5 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ (-s - 4) := h4
            _ ≤ (√2) ^ (-s - 4) := h1
        have w75 : (√2 * (y * (n : ℝ))) ^ (-s - 4) =
            (√2) ^ (-s - 4) * (y ^ (-s - 4) * (n : ℝ) ^ (-s - 4)) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hy.le w66.le]
        have w76 : y * y ^ (-s - 4) = 1 / y ^ (3 + s) := by
          conv_lhs => lhs; rw [← Real.rpow_one y]
          rw [← Real.rpow_add hy, show (1 : ℝ) + (-s - 4) = -(3 + s) by ring,
            Real.rpow_neg hy.le, one_div]
        have w77 : ((n : ℤ) : ℝ) ^ 2 * (n : ℝ) ^ (-s - 4) = 1 / (n : ℝ) ^ (2 + s) := by
          push_cast
          rw [show ((n : ℝ) ^ 2) = (n : ℝ) ^ (2 : ℝ) by simp, ← Real.rpow_add w66,
            show (2 : ℝ) + (-s - 4) = -(2 + s) by ring, Real.rpow_neg w66.le, one_div]
        calc s / (64 * (y ^ (3 + s) * (n : ℝ) ^ (2 + s)))
            = (s / 2) * (1 / 32) * (1 / y ^ (3 + s)) * (1 / (n : ℝ) ^ (2 + s)) := by ring
          _ ≤ (s / 2) * (√2) ^ (-s - 4) * (1 / y ^ (3 + s)) * (1 / (n : ℝ) ^ (2 + s)) := by
              gcongr
          _ = (s / 2) * y * ((n : ℤ) : ℝ) ^ 2 *
                ((√2) ^ (-s - 4) * (y ^ (-s - 4) * (n : ℝ) ^ (-s - 4))) := by
              rw [← w76, ← w77]; ring
          _ = (s / 2) * y * ((n : ℤ) : ℝ) ^ 2 * (√2 * (y * (n : ℝ))) ^ (-s - 4) := by
              rw [w75]
          _ ≤ (s / 2) * y * ((n : ℤ) : ℝ) ^ 2 *
                ‖(m : ℂ) + (al x y) * (n : ℂ)‖ ^ (-s - 4) := by
              gcongr
      have hfloor_ge : (1 / 2 : ℝ) * (y * (n : ℝ)) ≤ (Nat.floor (y * (n : ℝ)) : ℝ) := by
        have := Nat.lt_floor_add_one (y * (n : ℝ))
        linarith
      have hy_ub : y ^ (2 + s) ≤ Y := by
        rcases le_total y 1 with hy1 | hy1
        · calc y ^ (2 + s) ≤ y ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)
            _ = y ^ 2 := by simp
            _ ≤ Y := le_max_left _ _
        · calc y ^ (2 + s) ≤ y ^ (3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
            _ = y ^ 3 := by simp
            _ ≤ Y := le_max_right _ _
      have w78 : y ^ (3 + s) = y * y ^ (2 + s) := by
        conv_rhs => lhs; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hy]
        congr 1; ring
      have w79 : (n : ℝ) ^ (2 + s) = (n : ℝ) * (n : ℝ) ^ (1 + s) := by
        conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add w66]
        congr 1; ring
      calc (s / (128 * Y)) * (n : ℝ) ^ (-(1 + s))
          = ((1 / 2 : ℝ) * (y * (n : ℝ))) * (s / (64 * (y * Y * ((n : ℝ) * (n : ℝ) ^ (1 + s))))) := by
            rw [Real.rpow_neg w66.le]
            field_simp [hy.ne', hY.ne', w66.ne']
            ring
        _ ≤ (Nat.floor (y * (n : ℝ)) : ℝ) * (s / (64 * (y ^ (3 + s) * (n : ℝ) ^ (2 + s)))) := by
            have h1 : s / (64 * (y * Y * ((n : ℝ) * (n : ℝ) ^ (1 + s)))) ≤
                s / (64 * (y ^ (3 + s) * (n : ℝ) ^ (2 + s))) := by
              rw [w78, w79]
              gcongr
            calc ((1 / 2 : ℝ) * (y * (n : ℝ))) * (s / (64 * (y * Y * ((n : ℝ) * (n : ℝ) ^ (1 + s)))))
                ≤ ((1 / 2 : ℝ) * (y * (n : ℝ))) * (s / (64 * (y ^ (3 + s) * (n : ℝ) ^ (2 + s)))) := by
                  gcongr
              _ ≤ (Nat.floor (y * (n : ℝ)) : ℝ) * (s / (64 * (y ^ (3 + s) * (n : ℝ) ^ (2 + s)))) := by
                  gcongr
        _ = ∑ _k ∈ Finset.range (Nat.floor (y * (n : ℝ))),
              (s / (64 * (y ^ (3 + s) * (n : ℝ) ^ (2 + s)))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range (Nat.floor (y * (n : ℝ))), (dbarTerm s (w58 n k).1 x y).im :=
            Finset.sum_le_sum w67
    calc c₀ = (1 / (128 * Y)) * (1 / (8 * (N₀ : ℝ))) := by dsimp [c₀]; ring
      _ ≤ (1 / (128 * Y)) * (s * ∑ n ∈ Ns, (n : ℝ) ^ (-(1 + s))) := by
          gcongr
          exact q11 hs hs1 N₀ w53
      _ = ∑ n ∈ Ns, (s / (128 * Y)) * (n : ℝ) ^ (-(1 + s)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_; ring
      _ ≤ ∑ n ∈ Ns, ∑ mn ∈ w59 n, (dbarTerm s mn.1 x y).im :=
          Finset.sum_le_sum w64
      _ = ∑ mn ∈ S, (dbarTerm s mn.1 x y).im := (Finset.sum_biUnion w60).symm
      _ ≤ ∑' mn : G, (dbarTerm s mn.1 x y).im := w63
  have w80 : Filter.Tendsto
      (fun s : ℝ => (∑' mn : G, dbarTerm s mn.1 x y).im)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : (0 : ℝ) = (0 : ℂ).im := by simp
    rw [h0]
    exact Complex.continuous_im.continuousAt.tendsto.comp htend
  have hev := (w80.eventually (gt_mem_nhds hc₀)).and
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))
  obtain ⟨s, ⟨hs_lt, hs_pos⟩, hs_Ioo⟩ :=
    (hev.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
  have w81 : s ≤ 1 := hs_Ioo.2.le
  linarith [w54 hs_pos w81, hs_lt]

end OMA.P_mo_429392

theorem OMA.solution : type_of% @OMA.S_mo_429392.main :=
  OMA.P_mo_429392.mo_429392
