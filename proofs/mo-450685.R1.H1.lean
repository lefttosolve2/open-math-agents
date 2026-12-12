import OMAReductions.R_mo_450685_R1
import Mathlib

/-!
# Proof of MO 450685.R1.H1

We prove the determinant inequality `1024 Π³ < Δ²` for strictly increasing positive integer triples
`a, b : Fin 3 → ℕ` such that `a i * b j + 1` is a square for all `i, j : Fin 3`.

Let `M i j = √(a i * b j + 1) ∈ ℤ`. Modulo 2, `M i j ≡ a i * b j + 1`, so `M.det` is even.
Using 1D fundamental theorem of calculus reductions, `-M.det` is represented as a 3-fold integral
of a 3×3 determinant `E(s3, s2; c)` over `0 ≤ s2 ≤ s3 ≤ s1 < c 0 / 3`, where `c j = b j + 1 / a 2`.
Applying 1D FTC again in the columns yields a positive lower bound and the upper bound
`E(s3, s2; c) ≤ Δ_c / (c 0 * c 1 * c 2 * √(c 0 * c 1 * c 2)) < Δ_b / (b 0 * b 1 * b 2 * √(b 0 * b 1 * b 2))`.
Integrating gives `0 < -(M.det : ℝ) < Δ / (16 * Π * √Π)`. Since `M.det` is a negative even integer,
`2 ≤ -(M.det : ℝ)`, whence `32 * Π * √Π < Δ` and squaring yields `1024 * Π³ < Δ²`.
-/

namespace OMA.P_mo_450685_R1_H1

noncomputable section

open intervalIntegral
open MeasureTheory (volume)

private def det3 (r0 r1 r2 : Fin 3 → ℝ) : ℝ :=
  r0 0 * r1 1 * r2 2 - r0 0 * r1 2 * r2 1 - r0 1 * r1 0 * r2 2 +
  r0 1 * r1 2 * r2 0 + r0 2 * r1 0 * r2 1 - r0 2 * r1 1 * r2 0

private lemma det3_eq_matrix_det (f : Fin 3 → Fin 3 → ℝ) :
    (Matrix.of f).det = det3 (f 0) (f 1) (f 2) := by
  simp [Matrix.det_fin_three, det3]

private lemma det3_row_mul (k0 k1 k2 : ℝ) (r0 r1 r2 : Fin 3 → ℝ) :
    det3 (fun j => k0 * r0 j) (fun j => k1 * r1 j) (fun j => k2 * r2 j) =
      k0 * k1 * k2 * det3 r0 r1 r2 := by
  dsimp [det3]; ring

private lemma det3_col_mul (k : Fin 3 → ℝ) (r0 r1 r2 : Fin 3 → ℝ) :
    det3 (fun j => k j * r0 j) (fun j => k j * r1 j) (fun j => k j * r2 j) =
      k 0 * k 1 * k 2 * det3 r0 r1 r2 := by
  dsimp [det3]; ring

private lemma det3_sub_rows (r0 r1 r2 : Fin 3 → ℝ) :
    det3 r0 r1 r2 = det3 (fun j => r0 j - r1 j) (fun j => r1 j - r2 j) r2 := by
  dsimp [det3]; ring

private lemma det3_sub_row0 (r0 r1 r2 : Fin 3 → ℝ) :
    det3 r0 r1 r2 = det3 (fun j => r0 j - r1 j) r1 r2 := by
  dsimp [det3]; ring

private lemma det3_last_one (p q : Fin 3 → ℝ) :
    det3 p q (fun _ => 1) =
      (p 1 - p 0) * (q 2 - q 1) - (p 2 - p 1) * (q 1 - q 0) := by
  dsimp [det3]; ring

private lemma det3_integral_row0 {a b : ℝ} (u : ℝ → Fin 3 → ℝ) (r1 r2 : Fin 3 → ℝ)
    (hu : ∀ j, IntervalIntegrable (fun t => u t j) volume a b) :
    det3 (fun j => ∫ t in a..b, u t j) r1 r2 = ∫ t in a..b, det3 (u t) r1 r2 := by
  have h0 : det3 (fun j => ∫ t in a..b, u t j) r1 r2 =
      (∫ t in a..b, u t 0) * (r1 1 * r2 2 - r1 2 * r2 1) +
      (∫ t in a..b, u t 1) * (r1 2 * r2 0 - r1 0 * r2 2) +
      (∫ t in a..b, u t 2) * (r1 0 * r2 1 - r1 1 * r2 0) := by
    dsimp [det3]; ring
  have h1 : ∀ t, det3 (u t) r1 r2 =
      u t 0 * (r1 1 * r2 2 - r1 2 * r2 1) +
      u t 1 * (r1 2 * r2 0 - r1 0 * r2 2) +
      u t 2 * (r1 0 * r2 1 - r1 1 * r2 0) := by
    intro t; dsimp [det3]; ring
  rw [h0]
  simp_rw [h1]
  have i0 := (hu 0).mul_const (r1 1 * r2 2 - r1 2 * r2 1)
  have i1 := (hu 1).mul_const (r1 2 * r2 0 - r1 0 * r2 2)
  have i2 := (hu 2).mul_const (r1 0 * r2 1 - r1 1 * r2 0)
  rw [integral_add (i0.add i1) i2, integral_add i0 i1,
    integral_mul_const, integral_mul_const, integral_mul_const]

private lemma det3_integral_row1 {a b : ℝ} (r0 : Fin 3 → ℝ) (u : ℝ → Fin 3 → ℝ) (r2 : Fin 3 → ℝ)
    (hu : ∀ j, IntervalIntegrable (fun t => u t j) volume a b) :
    det3 r0 (fun j => ∫ t in a..b, u t j) r2 = ∫ t in a..b, det3 r0 (u t) r2 := by
  have h0 : det3 r0 (fun j => ∫ t in a..b, u t j) r2 =
      (∫ t in a..b, u t 0) * (r0 2 * r2 1 - r0 1 * r2 2) +
      (∫ t in a..b, u t 1) * (r0 0 * r2 2 - r0 2 * r2 0) +
      (∫ t in a..b, u t 2) * (r0 1 * r2 0 - r0 0 * r2 1) := by
    dsimp [det3]; ring
  have h1 : ∀ t, det3 r0 (u t) r2 =
      u t 0 * (r0 2 * r2 1 - r0 1 * r2 2) +
      u t 1 * (r0 0 * r2 2 - r0 2 * r2 0) +
      u t 2 * (r0 1 * r2 0 - r0 0 * r2 1) := by
    intro t; dsimp [det3]; ring
  rw [h0]
  simp_rw [h1]
  have i0 := (hu 0).mul_const (r0 2 * r2 1 - r0 1 * r2 2)
  have i1 := (hu 1).mul_const (r0 0 * r2 2 - r0 2 * r2 0)
  have i2 := (hu 2).mul_const (r0 1 * r2 0 - r0 0 * r2 1)
  rw [integral_add (i0.add i1) i2, integral_add i0 i1,
    integral_mul_const, integral_mul_const, integral_mul_const]

private lemma det_M_even (a b : Fin 3 → ℕ) (m : Fin 3 → Fin 3 → ℕ)
    (hm : ∀ i j, m i j ^ 2 = a i * b j + 1) :
    (2 : ℤ) ∣ (Matrix.of (fun i j => (m i j : ℤ))).det := by
  change ((2 : ℕ) : ℤ) ∣ (Matrix.of (fun i j => (m i j : ℤ))).det
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hz2 : ∀ z : ZMod 2, z ^ 2 = z := by intro z; fin_cases z <;> rfl
  have hmz : ∀ i j, ((m i j : ℤ) : ZMod 2) = (a i : ZMod 2) * (b j : ZMod 2) + 1 := by
    intro i j
    have h1 := congrArg (fun n : ℕ => (n : ZMod 2)) (hm i j)
    push_cast at h1
    rw [hz2] at h1
    simpa using h1
  simp only [Matrix.det_fin_three, Matrix.of_apply, Int.cast_sub, Int.cast_add, Int.cast_mul, hmz]
  ring

private lemma hasDerivAt_sqrt_add (c t : ℝ) (ht : 0 < t + c) :
    HasDerivAt (fun s => Real.sqrt (s + c)) (1 / (2 * Real.sqrt (t + c))) t := by
  have h1 : HasDerivAt (fun s => s + c) 1 t := (hasDerivAt_id t).add_const c
  have h2 := (Real.hasDerivAt_sqrt (ne_of_gt ht)).comp t h1
  exact h2.congr_deriv (by simp [one_div])

private lemma hasDerivAt_inv_sqrt_add (c t : ℝ) (ht : 0 < t + c) :
    HasDerivAt (fun s => 1 / Real.sqrt (s + c))
      (-(1 / (2 * (t + c) * Real.sqrt (t + c)))) t := by
  have hs : Real.sqrt (t + c) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have h1 := hasDerivAt_sqrt_add c t ht
  have h2 := h1.inv hs
  have hsq : Real.sqrt (t + c) ^ 2 = t + c := Real.sq_sqrt (le_of_lt ht)
  have hfn : (fun s => 1 / Real.sqrt (s + c)) = (fun s => Real.sqrt (s + c))⁻¹ := by
    funext s; simp [one_div]
  rw [hfn]
  exact h2.congr_deriv (by rw [hsq]; field_simp [hs, ne_of_gt ht])

private lemma integral_inv_sqrt_add (c a b : ℝ) (hab : a ≤ b) (hac : 0 < a + c) :
    Real.sqrt (b + c) - Real.sqrt (a + c) =
      (1 / 2) * ∫ s in a..b, 1 / Real.sqrt (s + c) := by
  have hpos : ∀ s ∈ Set.uIcc a b, 0 < s + c := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    linarith [hs.1]
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t => Real.sqrt (t + c)) (1 / (2 * Real.sqrt (s + c))) s :=
    fun s hs => hasDerivAt_sqrt_add c s (hpos s hs)
  have hcont : ContinuousOn (fun s => 1 / (2 * Real.sqrt (s + c))) (Set.uIcc a b) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact continuousOn_const.mul ((continuousOn_id.add continuousOn_const).sqrt)
    · intro s hs
      exact mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (hpos s hs)))
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [← hftc]
  have hrew : (fun s => 1 / (2 * Real.sqrt (s + c))) =
      fun s => (1 / 2) * (1 / Real.sqrt (s + c)) := by
    ext s; ring
  rw [hrew, integral_const_mul]

private lemma integral_inv_mul_sqrt_add (c a b : ℝ) (hab : a ≤ b) (hac : 0 < a + c) :
    1 / Real.sqrt (b + c) - 1 / Real.sqrt (a + c) =
      -(1 / 2) * ∫ s in a..b, 1 / ((s + c) * Real.sqrt (s + c)) := by
  have hpos : ∀ s ∈ Set.uIcc a b, 0 < s + c := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    linarith [hs.1]
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t => 1 / Real.sqrt (t + c))
        (-(1 / (2 * (s + c) * Real.sqrt (s + c)))) s :=
    fun s hs => hasDerivAt_inv_sqrt_add c s (hpos s hs)
  have hcont : ContinuousOn (fun s => -(1 / (2 * (s + c) * Real.sqrt (s + c)))) (Set.uIcc a b) := by
    refine (ContinuousOn.div continuousOn_const ?_ ?_).neg
    · exact (continuousOn_const.mul (continuousOn_id.add continuousOn_const)).mul
        ((continuousOn_id.add continuousOn_const).sqrt)
    · intro s hs
      have hp := hpos s hs
      exact mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hp))
        (ne_of_gt (Real.sqrt_pos.mpr hp))
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [← hftc]
  have hrew : (fun s => -(1 / (2 * (s + c) * Real.sqrt (s + c)))) =
      fun s => -(1 / 2) * (1 / ((s + c) * Real.sqrt (s + c))) := by
    ext s
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hrew, integral_const_mul]

private def g0 (s3 w : ℝ) : ℝ := 1 / (Real.sqrt w * (s3 + w) * Real.sqrt (s3 + w))
private def g1 (s2 w : ℝ) : ℝ := 1 / (Real.sqrt w * Real.sqrt (s2 + w))
private def h0 (s3 w : ℝ) : ℝ := (4 * w + s3) / (2 * w * Real.sqrt w * (s3 + w) ^ 2 * Real.sqrt (s3 + w))
private def h1 (s2 w : ℝ) : ℝ := (2 * w + s2) / (2 * w * Real.sqrt w * (s2 + w) * Real.sqrt (s2 + w))
private def Rfun (s2 s3 w : ℝ) : ℝ :=
  (4 * w + s3) * (s2 + w) * Real.sqrt (s2 + w) /
    ((2 * w + s2) * (s3 + w) ^ 2 * Real.sqrt (s3 + w))
private def Rpoly (s2 s3 w : ℝ) : ℝ :=
  3 * (4 * w - s3) * (w + s2) * (2 * w + s2) - (2 * w - s2) * (4 * w + s3) * (w + s3)
private def negR' (s2 s3 w : ℝ) : ℝ :=
  Rpoly s2 s3 w * Real.sqrt (s2 + w) /
    (2 * (2 * w + s2) ^ 2 * (s3 + w) ^ 3 * Real.sqrt (s3 + w))

private lemma hasDerivAt_g1 (s2 w : ℝ) (hs2 : 0 ≤ s2) (hw : 0 < w) :
    HasDerivAt (g1 s2) (-(h1 s2 w)) w := by
  have hsw : 0 < s2 + w := by linarith
  have hsqw : Real.sqrt w ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hw)
  have hsqsw : Real.sqrt (s2 + w) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsw)
  have h1' : HasDerivAt (fun t => Real.sqrt t) (1 / (2 * Real.sqrt w)) w :=
    (Real.hasDerivAt_sqrt (ne_of_gt hw)).congr_deriv (by simp [one_div])
  have h2' : HasDerivAt (fun t => Real.sqrt (s2 + t)) (1 / (2 * Real.sqrt (s2 + w))) w := by
    have hd := hasDerivAt_sqrt_add s2 w (by linarith)
    have hfn : (fun t => Real.sqrt (s2 + t)) = (fun t => Real.sqrt (t + s2)) := by
      funext t; ring_nf
    rw [hfn]
    exact hd.congr_deriv (by ring_nf)
  have hprod := h1'.mul h2'
  have hinv := hprod.inv (mul_ne_zero hsqw hsqsw)
  have hsq1 : Real.sqrt w ^ 2 = w := Real.sq_sqrt (le_of_lt hw)
  have hsq2 : Real.sqrt (s2 + w) ^ 2 = s2 + w := Real.sq_sqrt (le_of_lt hsw)
  have hfn : g1 s2 = ((fun t => Real.sqrt t) * (fun t => Real.sqrt (s2 + t)))⁻¹ := by
    funext t; simp [g1, one_div]
  rw [hfn]
  refine hinv.congr_deriv ?_
  simp only [h1, Pi.mul_apply, mul_pow, hsq1, hsq2]
  field_simp [hsqw, hsqsw, ne_of_gt hw, ne_of_gt hsw]
  have hq1 : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt (le_of_lt hw)
  have hq2 : Real.sqrt (s2 + w) * Real.sqrt (s2 + w) = s2 + w := Real.mul_self_sqrt (le_of_lt hsw)
  nlinarith [hq1, hq2]

private lemma hasDerivAt_g0 (s3 w : ℝ) (hs3 : 0 ≤ s3) (hw : 0 < w) :
    HasDerivAt (g0 s3) (-(h0 s3 w)) w := by
  have hsw : 0 < s3 + w := by linarith
  have hsqw : Real.sqrt w ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hw)
  have hsqsw : Real.sqrt (s3 + w) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsw)
  have h1' : HasDerivAt (fun t => Real.sqrt t) (1 / (2 * Real.sqrt w)) w :=
    (Real.hasDerivAt_sqrt (ne_of_gt hw)).congr_deriv (by simp [one_div])
  have h2' : HasDerivAt (fun t => s3 + t) 1 w := (hasDerivAt_id w).const_add s3
  have h3' : HasDerivAt (fun t => Real.sqrt (s3 + t)) (1 / (2 * Real.sqrt (s3 + w))) w := by
    have hd := hasDerivAt_sqrt_add s3 w (by linarith)
    have hfn : (fun t => Real.sqrt (s3 + t)) = (fun t => Real.sqrt (t + s3)) := by
      funext t; ring_nf
    rw [hfn]
    exact hd.congr_deriv (by ring_nf)
  have hprod := (h1'.mul h2').mul h3'
  have hden : Real.sqrt w * (s3 + w) * Real.sqrt (s3 + w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsqw (ne_of_gt hsw)) hsqsw
  have hinv := hprod.inv hden
  have hsq1 : Real.sqrt w ^ 2 = w := Real.sq_sqrt (le_of_lt hw)
  have hsq2 : Real.sqrt (s3 + w) ^ 2 = s3 + w := Real.sq_sqrt (le_of_lt hsw)
  have hfn : g0 s3 = (((fun t => Real.sqrt t) * (fun t => s3 + t)) * (fun t => Real.sqrt (s3 + t)))⁻¹ := by
    funext t; simp [g0, one_div]
  rw [hfn]
  refine hinv.congr_deriv ?_
  simp only [h0, Pi.mul_apply, mul_pow, hsq1, hsq2]
  field_simp [hsqw, hsqsw, ne_of_gt hw, ne_of_gt hsw]
  rw [hsq1, hsq2]
  ring

private lemma h0_eq_R_mul_h1 (s2 s3 w : ℝ) (hs2 : 0 ≤ s2) (hs3 : 0 ≤ s3) (hw : 0 < w) :
    h0 s3 w = Rfun s2 s3 w * h1 s2 w := by
  have hsw2 : 0 < s2 + w := by linarith
  have hsw3 : 0 < s3 + w := by linarith
  have h2w : 0 < 2 * w + s2 := by linarith
  dsimp [h0, h1, Rfun]
  field_simp [ne_of_gt hw, ne_of_gt hsw2, ne_of_gt hsw3, ne_of_gt h2w,
    ne_of_gt (Real.sqrt_pos.mpr hw),
    ne_of_gt (Real.sqrt_pos.mpr hsw2),
    ne_of_gt (Real.sqrt_pos.mpr hsw3)]

private lemma hasDerivAt_Rfun (s2 s3 w : ℝ) (hs2 : 0 ≤ s2) (hs3 : 0 ≤ s3) (hw : 0 < w) :
    HasDerivAt (Rfun s2 s3) (-(negR' s2 s3 w)) w := by
  have hsw2 : 0 < s2 + w := by linarith
  have hsw3 : 0 < s3 + w := by linarith
  have h2w : 0 < 2 * w + s2 := by linarith
  have hsq2 : Real.sqrt (s2 + w) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsw2)
  have hsq3 : Real.sqrt (s3 + w) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsw3)
  have ha : HasDerivAt (fun t => 4 * t + s3) 4 w := by
    simpa using ((hasDerivAt_id w).const_mul 4).add_const s3
  have hb : HasDerivAt (fun t => s2 + t) 1 w := (hasDerivAt_id w).const_add s2
  have hc : HasDerivAt (fun t => Real.sqrt (s2 + t)) (1 / (2 * Real.sqrt (s2 + w))) w := by
    have hd := hasDerivAt_sqrt_add s2 w (by linarith)
    have hfn : (fun t => Real.sqrt (s2 + t)) = (fun t => Real.sqrt (t + s2)) := by
      funext t; ring_nf
    rw [hfn]
    exact hd.congr_deriv (by ring_nf)
  have hnum := (ha.mul hb).mul hc
  have hd1 : HasDerivAt (fun t => 2 * t + s2) 2 w := by
    simpa using ((hasDerivAt_id w).const_mul 2).add_const s2
  have hd2 : HasDerivAt (fun t => (s3 + t) ^ 2) (2 * (s3 + w)) w := by
    have h := ((hasDerivAt_id w).const_add s3).pow 2
    exact h.congr_deriv (by norm_num)
  have hd3 : HasDerivAt (fun t => Real.sqrt (s3 + t)) (1 / (2 * Real.sqrt (s3 + w))) w := by
    have hd := hasDerivAt_sqrt_add s3 w (by linarith)
    have hfn : (fun t => Real.sqrt (s3 + t)) = (fun t => Real.sqrt (t + s3)) := by
      funext t; ring_nf
    rw [hfn]
    exact hd.congr_deriv (by ring_nf)
  have hden := (hd1.mul hd2).mul hd3
  have hden_ne : (2 * w + s2) * (s3 + w) ^ 2 * Real.sqrt (s3 + w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ne_of_gt h2w) (pow_ne_zero 2 (ne_of_gt hsw3))) hsq3
  have hq := hnum.div hden hden_ne
  have hfn : Rfun s2 s3 =
      (((fun t => 4 * t + s3) * (fun t => s2 + t)) * (fun t => Real.sqrt (s2 + t))) /
      (((fun t => 2 * t + s2) * (fun t => (s3 + t) ^ 2)) * (fun t => Real.sqrt (s3 + t))) := by
    funext t; simp [Rfun]
  rw [hfn]
  refine hq.congr_deriv ?_
  have hr2 : Real.sqrt (s2 + w) ^ 2 = s2 + w := Real.sq_sqrt (le_of_lt hsw2)
  have hr3 : Real.sqrt (s3 + w) ^ 2 = s3 + w := Real.sq_sqrt (le_of_lt hsw3)
  simp only [negR', Rpoly, Pi.mul_apply, mul_pow, hr3]
  have hnum_simp :
      ((4 * (s2 + w) + (4 * w + s3) * 1) * Real.sqrt (s2 + w) +
          (4 * w + s3) * (s2 + w) * (1 / (2 * Real.sqrt (s2 + w)))) =
        (2 * (4 * (s2 + w) + (4 * w + s3)) * (s2 + w) + (4 * w + s3) * (s2 + w)) /
          (2 * Real.sqrt (s2 + w)) := by
    field_simp [hsq2]; rw [hr2]; ring
  have hden_simp :
      ((2 * (s3 + w) ^ 2 + (2 * w + s2) * (2 * (s3 + w))) * Real.sqrt (s3 + w) +
          (2 * w + s2) * (s3 + w) ^ 2 * (1 / (2 * Real.sqrt (s3 + w)))) =
        (2 * (2 * (s3 + w) ^ 2 + (2 * w + s2) * (2 * (s3 + w))) * (s3 + w) +
          (2 * w + s2) * (s3 + w) ^ 2) / (2 * Real.sqrt (s3 + w)) := by
    field_simp [hsq3]; rw [hr3]; ring
  rw [hnum_simp, hden_simp]
  field_simp [ne_of_gt h2w, ne_of_gt hsw2, ne_of_gt hsw3, hsq2, hsq3]
  rw [hr2, hr3]
  ring

private lemma h1_le_inv_sq (s2 w : ℝ) (hs2 : 0 ≤ s2) (hw : 0 < w) :
    h1 s2 w ≤ 1 / w ^ 2 := by
  have hsw : 0 < s2 + w := by linarith
  have hden : 0 < 2 * w * Real.sqrt w * (s2 + w) * Real.sqrt (s2 + w) := by positivity
  dsimp [h1]
  rw [div_le_div_iff₀ hden (pow_pos hw 2)]
  have hnonneg : 0 ≤ (2 * w + s2) * w ^ 2 := by positivity
  have hsq : ((2 * w + s2) * w ^ 2) ^ 2 ≤
      (1 * (2 * w * Real.sqrt w * (s2 + w) * Real.sqrt (s2 + w))) ^ 2 := by
    have hr1 : Real.sqrt w ^ 2 = w := Real.sq_sqrt (le_of_lt hw)
    have hr2 : Real.sqrt (s2 + w) ^ 2 = s2 + w := Real.sq_sqrt (le_of_lt hsw)
    have hcalc : (1 * (2 * w * Real.sqrt w * (s2 + w) * Real.sqrt (s2 + w))) ^ 2 =
        4 * w ^ 3 * (s2 + w) ^ 3 := by
      calc
        (1 * (2 * w * Real.sqrt w * (s2 + w) * Real.sqrt (s2 + w))) ^ 2
            = 4 * w ^ 2 * Real.sqrt w ^ 2 * (s2 + w) ^ 2 * Real.sqrt (s2 + w) ^ 2 := by ring
        _ = 4 * w ^ 2 * w * (s2 + w) ^ 2 * (s2 + w) := by rw [hr1, hr2]
        _ = 4 * w ^ 3 * (s2 + w) ^ 3 := by ring
    rw [hcalc]
    have hdiff : 4 * w ^ 3 * (s2 + w) ^ 3 - ((2 * w + s2) * w ^ 2) ^ 2 =
        w ^ 3 * (4 * s2 ^ 3 + 11 * s2 ^ 2 * w + 8 * s2 * w ^ 2) := by ring
    have hnn : 0 ≤ w ^ 3 * (4 * s2 ^ 3 + 11 * s2 ^ 2 * w + 8 * s2 * w ^ 2) := by positivity
    linarith
  nlinarith [sq_nonneg ((2 * w + s2) * w ^ 2 -
    1 * (2 * w * Real.sqrt w * (s2 + w) * Real.sqrt (s2 + w)))]

private lemma h1_lower (s2 w c0 c2 : ℝ) (hs2 : 0 ≤ s2) (hs2_le : s2 ≤ c0 / 2)
    (hc0 : 0 < c0) (hw0 : c0 ≤ w) (hw2 : w ≤ c2) :
    c0 / (4 * c2 ^ 3) ≤ h1 s2 w := by
  have hw : 0 < w := by linarith
  have hc2 : 0 < c2 := by linarith
  have hsw : 0 < s2 + w := by linarith
  have hsw_le : s2 + w ≤ 2 * c2 := by linarith
  have hden : 0 < 2 * w * Real.sqrt w * (s2 + w) * Real.sqrt (s2 + w) := by positivity
  have hden_le : 2 * w * Real.sqrt w * (s2 + w) * Real.sqrt (s2 + w) ≤ 8 * c2 ^ 3 := by
    have hsq_le : Real.sqrt w * Real.sqrt (s2 + w) ≤ 2 * c2 := by
      have h1 : Real.sqrt w ≤ Real.sqrt (2 * c2) := Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt (s2 + w) ≤ Real.sqrt (2 * c2) := Real.sqrt_le_sqrt hsw_le
      calc
        Real.sqrt w * Real.sqrt (s2 + w) ≤ Real.sqrt (2 * c2) * Real.sqrt (2 * c2) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 * c2 := Real.mul_self_sqrt (by linarith)
    calc
      2 * w * Real.sqrt w * (s2 + w) * Real.sqrt (s2 + w)
          = 2 * (w * (s2 + w)) * (Real.sqrt w * Real.sqrt (s2 + w)) := by ring
      _ ≤ 2 * (c2 * (2 * c2)) * (2 * c2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul hw2 hsw_le (le_of_lt hsw) (le_of_lt hc2)) (by norm_num))
            hsq_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
      _ = 8 * c2 ^ 3 := by ring
  dsimp [h1]
  rw [div_le_div_iff₀ (by positivity) hden]
  have hnum : 2 * c0 ≤ 2 * w + s2 := by linarith
  calc
    c0 * (2 * w * Real.sqrt w * (s2 + w) * Real.sqrt (s2 + w))
        ≤ c0 * (8 * c2 ^ 3) := mul_le_mul_of_nonneg_left hden_le (le_of_lt hc0)
    _ = 2 * c0 * (4 * c2 ^ 3) := by ring
    _ ≤ (2 * w + s2) * (4 * c2 ^ 3) := mul_le_mul_of_nonneg_right hnum (by positivity)

private lemma negR'_le (s2 s3 w : ℝ) (hs2 : 0 ≤ s2) (hs23 : s2 ≤ s3) (hw : 0 < w) :
    negR' s2 s3 w ≤ 2 / w ^ 2 := by
  have hsw2 : 0 < s2 + w := by linarith
  have hsw3 : 0 < s3 + w := by linarith
  have h2w : 0 < 2 * w + s2 := by linarith
  have hden : 0 < 2 * (2 * w + s2) ^ 2 * (s3 + w) ^ 3 * Real.sqrt (s3 + w) := by positivity
  dsimp [negR']
  rw [div_le_div_iff₀ hden (pow_pos hw 2)]
  set d : ℝ := s3 - s2
  have hd : 0 ≤ d := sub_nonneg.mpr hs23
  have hs3_eq : s3 = s2 + d := by dsimp [d]; ring
  have hpoly : w ^ 2 * Rpoly s2 s3 w ≤ 4 * (2 * w + s2) ^ 2 * (s3 + w) ^ 3 := by
    have hdiff : 4 * (2 * w + s2) ^ 2 * (s3 + w) ^ 3 - w ^ 2 * Rpoly s2 s3 w =
        64 * w ^ 4 * d + 50 * w ^ 3 * d ^ 2 + 16 * w ^ 2 * d ^ 3 +
        40 * w ^ 4 * s2 + 152 * w ^ 3 * s2 * d + 95 * w ^ 2 * s2 * d ^ 2 + 16 * w * s2 * d ^ 3 +
        94 * w ^ 3 * s2 ^ 2 + 157 * w ^ 2 * s2 ^ 2 * d + 60 * w * s2 ^ 2 * d ^ 2 + 4 * s2 ^ 2 * d ^ 3 +
        78 * w ^ 2 * s2 ^ 3 + 72 * w * s2 ^ 3 * d + 12 * s2 ^ 3 * d ^ 2 +
        28 * w * s2 ^ 4 + 12 * s2 ^ 4 * d + 4 * s2 ^ 5 := by
      rw [hs3_eq]; dsimp [Rpoly]; ring
    have hnn : 0 ≤ 4 * (2 * w + s2) ^ 2 * (s3 + w) ^ 3 - w ^ 2 * Rpoly s2 s3 w := by
      rw [hdiff]; positivity
    linarith
  have hsqrt_le : Real.sqrt (s2 + w) ≤ Real.sqrt (s3 + w) := Real.sqrt_le_sqrt (by linarith)
  by_cases hp : 0 ≤ Rpoly s2 s3 w
  · calc
      Rpoly s2 s3 w * Real.sqrt (s2 + w) * w ^ 2
          = (w ^ 2 * Rpoly s2 s3 w) * Real.sqrt (s2 + w) := by ring
      _ ≤ (4 * (2 * w + s2) ^ 2 * (s3 + w) ^ 3) * Real.sqrt (s3 + w) :=
          mul_le_mul hpoly hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * (2 * (2 * w + s2) ^ 2 * (s3 + w) ^ 3 * Real.sqrt (s3 + w)) := by ring
  · have hneg : Rpoly s2 s3 w * Real.sqrt (s2 + w) * w ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp)
        (Real.sqrt_nonneg _)) (sq_nonneg w)
    have hpos : 0 ≤ 2 * (2 * (2 * w + s2) ^ 2 * (s3 + w) ^ 3 * Real.sqrt (s3 + w)) := by positivity
    linarith

private lemma negR'_lower (s2 s3 w c0 c2 : ℝ) (hs2 : 0 ≤ s2) (hs23 : s2 ≤ s3)
    (hs3_le : s3 ≤ c0 / 2) (hc0 : 0 < c0) (hw0 : c0 ≤ w) (hw2 : w ≤ c2) :
    (15 / 2) * c0 ^ 3 * Real.sqrt c0 / (2 * (3 * c2) ^ 2 * (2 * c2) ^ 3 * Real.sqrt (2 * c2)) ≤
      negR' s2 s3 w := by
  have hw : 0 < w := by linarith
  have hc2 : 0 < c2 := by linarith
  have hs3w : s3 ≤ w / 2 := by linarith
  have hs2w : s2 ≤ w / 2 := by linarith
  have h2w_pos : 0 < 2 * w + s2 := by linarith
  have hsw3_pos : 0 < s3 + w := by linarith
  have h4ws3_pos : 0 < 4 * w + s3 := by linarith
  have hpoly : (15 / 2) * w ^ 3 ≤ Rpoly s2 s3 w := by
    have h1 : 21 * w ^ 3 ≤ 3 * (4 * w - s3) * (w + s2) * (2 * w + s2) := by
      have ha : (7 / 2) * w ≤ 4 * w - s3 := by linarith
      have hb : w ≤ w + s2 := by linarith
      have hc : 2 * w ≤ 2 * w + s2 := by linarith
      have h12 : (7 / 2) * w * w ≤ (4 * w - s3) * (w + s2) :=
        mul_le_mul ha hb (le_of_lt hw) (by linarith)
      have h123 : (7 / 2) * w * w * (2 * w) ≤ (4 * w - s3) * (w + s2) * (2 * w + s2) :=
        mul_le_mul h12 hc (by positivity) (by nlinarith)
      linarith
    have h2 : (2 * w - s2) * (4 * w + s3) * (w + s3) ≤ (27 / 2) * w ^ 3 := by
      have ha : 2 * w - s2 ≤ 2 * w := by linarith
      have hb : 4 * w + s3 ≤ (9 / 2) * w := by linarith
      have hc : w + s3 ≤ (3 / 2) * w := by linarith
      have h12 : (2 * w - s2) * (4 * w + s3) ≤ (2 * w) * ((9 / 2) * w) :=
        mul_le_mul ha hb (by linarith) (by positivity)
      have h123 : (2 * w - s2) * (4 * w + s3) * (w + s3) ≤
          ((2 * w) * ((9 / 2) * w)) * ((3 / 2) * w) :=
        mul_le_mul h12 hc (by linarith) (by positivity)
      linarith
    dsimp [Rpoly]; linarith
  have hRpoly_nn : 0 ≤ Rpoly s2 s3 w := le_trans (by positivity) hpoly
  have hnum_ge : (15 / 2) * c0 ^ 3 * Real.sqrt c0 ≤ Rpoly s2 s3 w * Real.sqrt (s2 + w) := by
    have hc3 : c0 ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ (le_of_lt hc0) hw0 3
    have hsq : Real.sqrt c0 ≤ Real.sqrt (s2 + w) := Real.sqrt_le_sqrt (by linarith)
    exact mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) hRpoly_nn
  have hden_le : 2 * (2 * w + s2) ^ 2 * (s3 + w) ^ 3 * Real.sqrt (s3 + w) ≤
      2 * (3 * c2) ^ 2 * (2 * c2) ^ 3 * Real.sqrt (2 * c2) := by
    have h1 : (2 * w + s2) ^ 2 ≤ (3 * c2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (s3 + w) ^ 3 ≤ (2 * c2) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h3 : Real.sqrt (s3 + w) ≤ Real.sqrt (2 * c2) := Real.sqrt_le_sqrt (by linarith)
    have h12 : 2 * (2 * w + s2) ^ 2 * (s3 + w) ^ 3 ≤ 2 * (3 * c2) ^ 2 * (2 * c2) ^ 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (pow_nonneg (le_of_lt hsw3_pos) 3)
        (by positivity)
    exact mul_le_mul h12 h3 (Real.sqrt_nonneg _) (by positivity)
  have hden1 : 0 < 2 * (3 * c2) ^ 2 * (2 * c2) ^ 3 * Real.sqrt (2 * c2) := by positivity
  have hden2 : 0 < 2 * (2 * w + s2) ^ 2 * (s3 + w) ^ 3 * Real.sqrt (s3 + w) := by positivity
  dsimp [negR']
  rw [div_le_div_iff₀ hden1 hden2]
  exact mul_le_mul hnum_ge hden_le (le_of_lt hden2) (mul_nonneg hRpoly_nn (Real.sqrt_nonneg _))

private lemma Rfun_sub_bounds (s2 s3 u v c0 c2 : ℝ) (hs2 : 0 ≤ s2) (hs23 : s2 ≤ s3)
    (hs3_le : s3 ≤ c0 / 2) (hc0 : 0 < c0) (hu0 : c0 ≤ u) (huv : u ≤ v) (hv2 : v ≤ c2) :
    ((15 / 2) * c0 ^ 3 * Real.sqrt c0 / (2 * (3 * c2) ^ 2 * (2 * c2) ^ 3 * Real.sqrt (2 * c2))) *
        (v - u) ≤ Rfun s2 s3 u - Rfun s2 s3 v ∧
      Rfun s2 s3 u - Rfun s2 s3 v ≤ 2 / u - 2 / v := by
  have hpos : ∀ w ∈ Set.uIcc u v, 0 < w := by
    intro w hw; rw [Set.uIcc_of_le huv] at hw; linarith [hw.1]
  have hderiv : ∀ w ∈ Set.uIcc u v, HasDerivAt (Rfun s2 s3) (-(negR' s2 s3 w)) w :=
    fun w hw => hasDerivAt_Rfun s2 s3 w hs2 (le_trans hs2 hs23) (hpos w hw)
  have hcont_negR' : ContinuousOn (negR' s2 s3) (Set.uIcc u v) := by
    unfold negR' Rpoly
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (((continuousOn_const.mul (continuousOn_const.mul continuousOn_id |>.sub continuousOn_const)
          |>.mul (continuousOn_id.add continuousOn_const)
          |>.mul ((continuousOn_const.mul continuousOn_id).add continuousOn_const)).sub
          (((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
            |>.mul ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
            |>.mul (continuousOn_id.add continuousOn_const))).mul
          ((continuousOn_const.add continuousOn_id).sqrt))
    · exact (((continuousOn_const.mul
        (((continuousOn_const.mul continuousOn_id).add continuousOn_const).pow 2)).mul
        ((continuousOn_const.add continuousOn_id).pow 3)).mul
        ((continuousOn_const.add continuousOn_id).sqrt))
    · intro w hw
      have hwp := hpos w hw
      have h2w : 0 < 2 * w + s2 := by linarith
      have hsw : 0 < s3 + w := by linarith
      positivity
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hcont_negR'.neg.intervalIntegrable
  have hRsub : Rfun s2 s3 u - Rfun s2 s3 v = ∫ w in u..v, negR' s2 s3 w := by
    rw [integral_neg] at hftc
    linarith
  rw [hRsub]
  constructor
  · set δR := (15 / 2) * c0 ^ 3 * Real.sqrt c0 /
      (2 * (3 * c2) ^ 2 * (2 * c2) ^ 3 * Real.sqrt (2 * c2))
    have hconst : ∫ _w in u..v, δR = δR * (v - u) := by
      rw [integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine integral_mono_on huv intervalIntegrable_const hcont_negR'.intervalIntegrable ?_
    intro w hw
    exact negR'_lower s2 s3 w c0 c2 hs2 hs23 hs3_le hc0 (le_trans hu0 hw.1) (le_trans hw.2 hv2)
  · have hderiv2 : ∀ w ∈ Set.uIcc u v, HasDerivAt (fun t => -(2 / t)) (2 / w ^ 2) w := by
      intro w hw
      have hwp := hpos w hw
      have h1 := ((hasDerivAt_id w).inv (ne_of_gt hwp)).const_mul (-2 : ℝ)
      have hfn : (fun t : ℝ => -(2 / t)) = fun y => -2 * id⁻¹ y := by
        funext t; simp [Pi.inv_apply]; ring
      rw [hfn]
      exact h1.congr_deriv (by simp [id_eq]; ring)
    have hcont2 : ContinuousOn (fun w : ℝ => 2 / w ^ 2) (Set.uIcc u v) :=
      ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
        (fun w hw => pow_ne_zero 2 (ne_of_gt (hpos w hw)))
    have hftc2 := integral_eq_sub_of_hasDerivAt hderiv2 hcont2.intervalIntegrable
    have hrhs : 2 / u - 2 / v = ∫ w in u..v, 2 / w ^ 2 := by linarith
    rw [hrhs]
    refine integral_mono_on huv hcont_negR'.intervalIntegrable hcont2.intervalIntegrable ?_
    intro w hw
    exact negR'_le s2 s3 w hs2 hs23 (hpos w (Set.uIcc_of_le huv ▸ hw))

private lemma integral_inv_pow (a b : ℝ) (hab : a ≤ b) (ha : 0 < a) :
    (∫ t in a..b, 1 / t ^ 2 = 1 / a - 1 / b) ∧
    (∫ t in a..b, 2 / t ^ 3 = 1 / a ^ 2 - 1 / b ^ 2) := by
  have hpos : ∀ t ∈ Set.uIcc a b, 0 < t := by
    intro t ht; rw [Set.uIcc_of_le hab] at ht; linarith [ht.1]
  constructor
  · have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x => -(1 / x)) (1 / t ^ 2) t := by
      intro t ht
      have h := ((hasDerivAt_id t).inv (ne_of_gt (hpos t ht))).neg
      have hfn : (fun x : ℝ => -(1 / x)) = -id⁻¹ := by
        funext x; simp [Pi.neg_apply, Pi.inv_apply, one_div]
      rw [hfn]
      exact h.congr_deriv (by simp [id_eq]; ring)
    have hc : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Set.uIcc a b) :=
      ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
        (fun t ht => pow_ne_zero 2 (ne_of_gt (hpos t ht)))
    have hf := integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    linarith
  · have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x => -(1 / x ^ 2)) (2 / t ^ 3) t := by
      intro t ht
      have h := (((hasDerivAt_id t).pow 2).inv (pow_ne_zero 2 (ne_of_gt (hpos t ht)))).neg
      have hfn : (fun x : ℝ => -(1 / x ^ 2)) = -(id ^ 2)⁻¹ := by
        funext x; simp [Pi.neg_apply, Pi.inv_apply, Pi.pow_apply, one_div]
      rw [hfn]
      exact h.congr_deriv (by simp [id_eq]; field_simp [ne_of_gt (hpos t ht)])
    have hc : ContinuousOn (fun t : ℝ => 2 / t ^ 3) (Set.uIcc a b) :=
      ContinuousOn.div continuousOn_const (continuousOn_id.pow 3)
        (fun t ht => pow_ne_zero 3 (ne_of_gt (hpos t ht)))
    have hf := integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    linarith

private lemma integral_linear_sub (a b u : ℝ) :
    ∫ v in a..b, (v - u) = (b ^ 2 - a ^ 2) / 2 - u * (b - a) := by
  have hd : ∀ v ∈ Set.uIcc a b, HasDerivAt (fun x => x ^ 2 / 2 - u * x) (v - u) v := by
    intro v _
    have h1 := ((hasDerivAt_id v).pow 2).div_const 2
    have h2 := (hasDerivAt_id v).const_mul u
    exact (h1.sub h2).congr_deriv (by norm_num)
  have hc : ContinuousOn (fun v : ℝ => v - u) (Set.uIcc a b) :=
    continuousOn_id.sub continuousOn_const
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

private lemma integral_sub_linear (a b c1 c2 : ℝ) :
    ∫ u in a..b, ((c2 ^ 2 - c1 ^ 2) / 2 - u * (c2 - c1)) =
      (b - a) * (c2 - c1) * (c2 + c1 - (b + a)) / 2 := by
  have hd : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x => ((c2 ^ 2 - c1 ^ 2) / 2) * x - (x ^ 2 / 2) * (c2 - c1))
        ((c2 ^ 2 - c1 ^ 2) / 2 - u * (c2 - c1)) u := by
    intro u _
    have h1 := (hasDerivAt_id u).const_mul ((c2 ^ 2 - c1 ^ 2) / 2)
    have h2 := (((hasDerivAt_id u).pow 2).div_const 2).mul_const (c2 - c1)
    exact (h1.sub h2).congr_deriv (by norm_num)
  have hc : ContinuousOn (fun u : ℝ => (c2 ^ 2 - c1 ^ 2) / 2 - u * (c2 - c1)) (Set.uIcc a b) :=
    continuousOn_const.sub (continuousOn_id.mul continuousOn_const)
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

private def Efun (s3 s2 : ℝ) (c : Fin 3 → ℝ) : ℝ :=
  det3 (fun j => 1 / ((s3 + c j) * Real.sqrt (s3 + c j)))
       (fun j => 1 / Real.sqrt (s2 + c j))
       (fun j => Real.sqrt (c j))

private lemma cont_h0 (s3 a b : ℝ) (hs3 : 0 ≤ s3) (hab : a ≤ b) (ha : 0 < a) :
    ContinuousOn (h0 s3) (Set.uIcc a b) := by
  have hpos : ∀ w ∈ Set.uIcc a b, 0 < w := by
    intro w hw; rw [Set.uIcc_of_le hab] at hw; linarith [hw.1]
  unfold h0
  refine ContinuousOn.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const) ?_ ?_
  · exact ((((continuousOn_const.mul continuousOn_id).mul continuousOn_id.sqrt).mul
      ((continuousOn_const.add continuousOn_id).pow 2)).mul
      ((continuousOn_const.add continuousOn_id).sqrt))
  · intro w hw
    have hwp := hpos w hw
    have hsw : 0 < s3 + w := by linarith
    positivity

private lemma cont_h1 (s2 a b : ℝ) (hs2 : 0 ≤ s2) (hab : a ≤ b) (ha : 0 < a) :
    ContinuousOn (h1 s2) (Set.uIcc a b) := by
  have hpos : ∀ w ∈ Set.uIcc a b, 0 < w := by
    intro w hw; rw [Set.uIcc_of_le hab] at hw; linarith [hw.1]
  unfold h1
  refine ContinuousOn.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const) ?_ ?_
  · exact ((((continuousOn_const.mul continuousOn_id).mul continuousOn_id.sqrt).mul
      (continuousOn_const.add continuousOn_id)).mul
      ((continuousOn_const.add continuousOn_id).sqrt))
  · intro w hw
    have hwp := hpos w hw
    have hsw : 0 < s2 + w := by linarith
    positivity

private lemma Efun_bounds (s2 s3 : ℝ) (c : Fin 3 → ℝ)
    (hc0 : 0 < c 0) (hc01 : c 0 < c 1) (hc12 : c 1 < c 2)
    (hs2 : 0 ≤ s2) (hs23 : s2 ≤ s3) (hs3_le : s3 ≤ c 0 / 2) :
    let δ1 := c 0 / (4 * c 2 ^ 3)
    let δR := (15 / 2) * c 0 ^ 3 * Real.sqrt (c 0) /
      (2 * (3 * c 2) ^ 2 * (2 * c 2) ^ 3 * Real.sqrt (2 * c 2))
    let Δc := (c 1 - c 0) * (c 2 - c 0) * (c 2 - c 1)
    let Pc := c 0 * c 1 * c 2
    Real.sqrt Pc * (δ1 ^ 2 * δR * (Δc / 2)) ≤ Efun s3 s2 c ∧
      Efun s3 s2 c ≤ Δc / (Pc * Real.sqrt Pc) := by
  intro δ1 δR Δc Pc
  have hc1 : 0 < c 1 := by linarith
  have hc2 : 0 < c 2 := by linarith
  have hPc : 0 < Pc := by positivity
  have hs3 : 0 ≤ s3 := le_trans hs2 hs23
  have hE_col : Efun s3 s2 c =
      Real.sqrt Pc * det3 (fun j => g0 s3 (c j)) (fun j => g1 s2 (c j)) (fun _ => 1) := by
    have hsqP : Real.sqrt Pc = Real.sqrt (c 0) * Real.sqrt (c 1) * Real.sqrt (c 2) := by
      dsimp [Pc]
      rw [Real.sqrt_mul (mul_nonneg (le_of_lt hc0) (le_of_lt hc1)),
          Real.sqrt_mul (le_of_lt hc0)]
    rw [hsqP, ← det3_col_mul (fun j => Real.sqrt (c j))]
    dsimp [Efun, g0, g1]
    congr 1 <;> ext j <;>
    · have hcj : 0 < c j := by fin_cases j <;> dsimp <;> linarith
      have hsq : Real.sqrt (c j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hcj)
      field_simp [hsq]
  rw [hE_col, det3_last_one]
  have hftc_g0 : ∀ a b, 0 < a → a ≤ b → g0 s3 b - g0 s3 a = -(∫ t in a..b, h0 s3 t) := by
    intro a b ha hab
    have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (g0 s3) (-(h0 s3 t)) t := by
      intro t ht; rw [Set.uIcc_of_le hab] at ht
      exact hasDerivAt_g0 s3 t hs3 (by linarith [ht.1])
    have hf := integral_eq_sub_of_hasDerivAt hd (cont_h0 s3 a b hs3 hab ha).neg.intervalIntegrable
    rw [integral_neg] at hf; linarith
  have hftc_g1 : ∀ a b, 0 < a → a ≤ b → g1 s2 b - g1 s2 a = -(∫ t in a..b, h1 s2 t) := by
    intro a b ha hab
    have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt (g1 s2) (-(h1 s2 t)) t := by
      intro t ht; rw [Set.uIcc_of_le hab] at ht
      exact hasDerivAt_g1 s2 t hs2 (by linarith [ht.1])
    have hf := integral_eq_sub_of_hasDerivAt hd (cont_h1 s2 a b hs2 hab ha).neg.intervalIntegrable
    rw [integral_neg] at hf; linarith
  have ih0_01 : IntervalIntegrable (h0 s3) volume (c 0) (c 1) :=
    (cont_h0 s3 (c 0) (c 1) hs3 (le_of_lt hc01) hc0).intervalIntegrable
  have ih1_01 : IntervalIntegrable (h1 s2) volume (c 0) (c 1) :=
    (cont_h1 s2 (c 0) (c 1) hs2 (le_of_lt hc01) hc0).intervalIntegrable
  have ih0_12 : IntervalIntegrable (h0 s3) volume (c 1) (c 2) :=
    (cont_h0 s3 (c 1) (c 2) hs3 (le_of_lt hc12) hc1).intervalIntegrable
  have ih1_12 : IntervalIntegrable (h1 s2) volume (c 1) (c 2) :=
    (cont_h1 s2 (c 1) (c 2) hs2 (le_of_lt hc12) hc1).intervalIntegrable
  set A0 := ∫ v in c 1..c 2, h0 s3 v
  set A1 := ∫ v in c 1..c 2, h1 s2 v
  set K : ℝ → ℝ := fun u => h0 s3 u * A1 - h1 s2 u * A0
  have hdet_eq : (g0 s3 (c 1) - g0 s3 (c 0)) * (g1 s2 (c 2) - g1 s2 (c 1)) -
      (g0 s3 (c 2) - g0 s3 (c 1)) * (g1 s2 (c 1) - g1 s2 (c 0)) =
      ∫ u in c 0..c 1, K u := by
    rw [hftc_g0 (c 0) (c 1) hc0 (le_of_lt hc01), hftc_g1 (c 1) (c 2) hc1 (le_of_lt hc12),
        hftc_g0 (c 1) (c 2) hc1 (le_of_lt hc12), hftc_g1 (c 0) (c 1) hc0 (le_of_lt hc01)]
    dsimp [K]
    rw [integral_sub (ih0_01.mul_const A1) (ih1_01.mul_const A0),
        integral_mul_const, integral_mul_const]
    ring
  have hK_bounds : ∀ u ∈ Set.Icc (c 0) (c 1),
      δ1 ^ 2 * δR * ((c 2 ^ 2 - c 1 ^ 2) / 2 - u * (c 2 - c 1)) ≤ K u ∧
      K u ≤ (2 / u ^ 3) * (1 / c 1 - 1 / c 2) - (1 / u ^ 2) * (1 / c 1 ^ 2 - 1 / c 2 ^ 2) := by
    intro u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hK_int : K u = ∫ v in c 1..c 2, (h0 s3 u * h1 s2 v - h1 s2 u * h0 s3 v) := by
      dsimp [K, A0, A1]
      rw [integral_sub (ih1_12.const_mul (h0 s3 u)) (ih0_12.const_mul (h1 s2 u)),
          integral_const_mul, integral_const_mul]
    rw [hK_int]
    have hK_ii := (ih1_12.const_mul (h0 s3 u)).sub (ih0_12.const_mul (h1 s2 u))
    have hpt : ∀ v ∈ Set.Icc (c 1) (c 2),
        δ1 ^ 2 * δR * (v - u) ≤ h0 s3 u * h1 s2 v - h1 s2 u * h0 s3 v ∧
        h0 s3 u * h1 s2 v - h1 s2 u * h0 s3 v ≤ (2 / u ^ 3) * (1 / v ^ 2) - (1 / u ^ 2) * (2 / v ^ 3) := by
      intro v hv
      have hv_pos : 0 < v := by linarith [hv.1]
      have huv : u ≤ v := le_trans hu.2 hv.1
      have hrew : h0 s3 u * h1 s2 v - h1 s2 u * h0 s3 v =
          h1 s2 u * h1 s2 v * (Rfun s2 s3 u - Rfun s2 s3 v) := by
        rw [h0_eq_R_mul_h1 s2 s3 u hs2 hs3 hu_pos, h0_eq_R_mul_h1 s2 s3 v hs2 hs3 hv_pos]; ring
      rw [hrew]
      have hRb := Rfun_sub_bounds s2 s3 u v (c 0) (c 2) hs2 hs23 hs3_le hc0 hu.1 huv hv.2
      have hh1_u_lo := h1_lower s2 u (c 0) (c 2) hs2 (le_trans hs23 hs3_le) hc0 hu.1 (le_trans hu.2 (le_of_lt hc12))
      have hh1_v_lo := h1_lower s2 v (c 0) (c 2) hs2 (le_trans hs23 hs3_le) hc0 (le_trans (le_of_lt hc01) hv.1) hv.2
      have hh1_u_hi := h1_le_inv_sq s2 u hs2 hu_pos
      have hh1_v_hi := h1_le_inv_sq s2 v hs2 hv_pos
      have hδ1_nn : 0 ≤ δ1 := by dsimp [δ1]; positivity
      have hδR_nn : 0 ≤ δR := by dsimp [δR]; positivity
      have hh1_u_nn : 0 ≤ h1 s2 u := le_trans hδ1_nn hh1_u_lo
      have hh1_v_nn : 0 ≤ h1 s2 v := le_trans hδ1_nn hh1_v_lo
      constructor
      · have hprod_lo : δ1 ^ 2 ≤ h1 s2 u * h1 s2 v := by
          rw [sq]; exact mul_le_mul hh1_u_lo hh1_v_lo hδ1_nn hh1_u_nn
        have hR_lo : 0 ≤ δR * (v - u) := mul_nonneg hδR_nn (sub_nonneg.mpr huv)
        calc
          δ1 ^ 2 * δR * (v - u) = δ1 ^ 2 * (δR * (v - u)) := by ring
          _ ≤ (h1 s2 u * h1 s2 v) * (Rfun s2 s3 u - Rfun s2 s3 v) :=
              mul_le_mul hprod_lo hRb.1 hR_lo (mul_nonneg hh1_u_nn hh1_v_nn)
      · have hprod_hi : h1 s2 u * h1 s2 v ≤ (1 / u ^ 2) * (1 / v ^ 2) :=
          mul_le_mul hh1_u_hi hh1_v_hi hh1_v_nn (by positivity)
        have hR_nn : 0 ≤ Rfun s2 s3 u - Rfun s2 s3 v :=
          le_trans (mul_nonneg hδR_nn (sub_nonneg.mpr huv)) hRb.1
        calc
          h1 s2 u * h1 s2 v * (Rfun s2 s3 u - Rfun s2 s3 v)
              ≤ ((1 / u ^ 2) * (1 / v ^ 2)) * (2 / u - 2 / v) :=
              mul_le_mul hprod_hi hRb.2 hR_nn (by positivity)
          _ = (2 / u ^ 3) * (1 / v ^ 2) - (1 / u ^ 2) * (2 / v ^ 3) := by
              field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
    constructor
    · have hlo_int : ∫ v in c 1..c 2, (δ1 ^ 2 * δR * (v - u)) =
          δ1 ^ 2 * δR * ((c 2 ^ 2 - c 1 ^ 2) / 2 - u * (c 2 - c 1)) := by
        rw [integral_const_mul, integral_linear_sub]
      rw [← hlo_int]
      have hci : IntervalIntegrable (fun v => δ1 ^ 2 * δR * (v - u)) volume (c 1) (c 2) :=
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).intervalIntegrable
      exact integral_mono_on (le_of_lt hc12) hci hK_ii (fun v hv => (hpt v hv).1)
    · have hi12 := integral_inv_pow (c 1) (c 2) (le_of_lt hc12) hc1
      have hpos12 : ∀ v ∈ Set.uIcc (c 1) (c 2), 0 < v := by
        intro v hv; rw [Set.uIcc_of_le (le_of_lt hc12)] at hv; linarith [hv.1]
      have hc2' : IntervalIntegrable (fun v : ℝ => 1 / v ^ 2) volume (c 1) (c 2) :=
        (ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
          (fun v hv => pow_ne_zero 2 (ne_of_gt (hpos12 v hv)))).intervalIntegrable
      have hc3' : IntervalIntegrable (fun v : ℝ => 2 / v ^ 3) volume (c 1) (c 2) :=
        (ContinuousOn.div continuousOn_const (continuousOn_id.pow 3)
          (fun v hv => pow_ne_zero 3 (ne_of_gt (hpos12 v hv)))).intervalIntegrable
      have hhi_int : ∫ v in c 1..c 2, ((2 / u ^ 3) * (1 / v ^ 2) - (1 / u ^ 2) * (2 / v ^ 3)) =
          (2 / u ^ 3) * (1 / c 1 - 1 / c 2) - (1 / u ^ 2) * (1 / c 1 ^ 2 - 1 / c 2 ^ 2) := by
        rw [integral_sub (hc2'.const_mul _) (hc3'.const_mul _),
            integral_const_mul, integral_const_mul, hi12.1, hi12.2]
      rw [← hhi_int]
      exact integral_mono_on (le_of_lt hc12) hK_ii
        ((hc2'.const_mul _).sub (hc3'.const_mul _)) (fun v hv => (hpt v hv).2)
  rw [hdet_eq]
  have hK_ii01 : IntervalIntegrable K volume (c 0) (c 1) :=
    (ih0_01.mul_const A1).sub (ih1_01.mul_const A0)
  constructor
  · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have hlo_int : ∫ u in c 0..c 1, (δ1 ^ 2 * δR * ((c 2 ^ 2 - c 1 ^ 2) / 2 - u * (c 2 - c 1))) =
        δ1 ^ 2 * δR * (Δc / 2) := by
      rw [integral_const_mul, integral_sub_linear]
      dsimp [Δc]; ring
    rw [← hlo_int]
    have hci : IntervalIntegrable
        (fun u => δ1 ^ 2 * δR * ((c 2 ^ 2 - c 1 ^ 2) / 2 - u * (c 2 - c 1))) volume (c 0) (c 1) :=
      (continuousOn_const.mul
        (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))).intervalIntegrable
    exact integral_mono_on (le_of_lt hc01) hci hK_ii01 (fun u hu => (hK_bounds u hu).1)
  · have hi01 := integral_inv_pow (c 0) (c 1) (le_of_lt hc01) hc0
    have hpos01 : ∀ u ∈ Set.uIcc (c 0) (c 1), 0 < u := by
      intro u hu; rw [Set.uIcc_of_le (le_of_lt hc01)] at hu; linarith [hu.1]
    have hc2' : IntervalIntegrable (fun u : ℝ => 1 / u ^ 2) volume (c 0) (c 1) :=
      (ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
        (fun u hu => pow_ne_zero 2 (ne_of_gt (hpos01 u hu)))).intervalIntegrable
    have hc3' : IntervalIntegrable (fun u : ℝ => 2 / u ^ 3) volume (c 0) (c 1) :=
      (ContinuousOn.div continuousOn_const (continuousOn_id.pow 3)
        (fun u hu => pow_ne_zero 3 (ne_of_gt (hpos01 u hu)))).intervalIntegrable
    have hhi_int : ∫ u in c 0..c 1,
        ((2 / u ^ 3) * (1 / c 1 - 1 / c 2) - (1 / u ^ 2) * (1 / c 1 ^ 2 - 1 / c 2 ^ 2)) =
        Δc / Pc ^ 2 := by
      rw [integral_sub (hc3'.mul_const _) (hc2'.mul_const _),
          integral_mul_const, integral_mul_const, hi01.1, hi01.2]
      dsimp [Δc, Pc]
      field_simp [ne_of_gt hc0, ne_of_gt hc1, ne_of_gt hc2]
      ring
    have hle : ∫ u in c 0..c 1, K u ≤ Δc / Pc ^ 2 := by
      rw [← hhi_int]
      exact integral_mono_on (le_of_lt hc01) hK_ii01
        ((hc3'.mul_const _).sub (hc2'.mul_const _)) (fun u hu => (hK_bounds u hu).2)
    calc
      Real.sqrt Pc * ∫ u in c 0..c 1, K u ≤ Real.sqrt Pc * (Δc / Pc ^ 2) :=
        mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
      _ = Δc / (Pc * Real.sqrt Pc) := by
        have hsq : Real.sqrt Pc ^ 2 = Pc := Real.sq_sqrt (le_of_lt hPc)
        have hsqne : Real.sqrt Pc ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hPc)
        field_simp [ne_of_gt hPc, hsqne]
        rw [hsq]
        ring

private lemma det3_sqrt_bounds (y0 y1 : ℝ) (c : Fin 3 → ℝ)
    (hc0 : 0 < c 0) (hc01 : c 0 < c 1) (hc12 : c 1 < c 2)
    (hy1 : 0 < y1) (hy01 : y1 < y0) (hy0 : y0 ≤ c 0 / 2) :
    let Δc := (c 1 - c 0) * (c 2 - c 0) * (c 2 - c 1)
    let Pc := c 0 * c 1 * c 2
    0 < -(det3 (fun j => Real.sqrt (y0 + c j)) (fun j => Real.sqrt (y1 + c j))
        (fun j => Real.sqrt (c j))) ∧
      -(det3 (fun j => Real.sqrt (y0 + c j)) (fun j => Real.sqrt (y1 + c j))
        (fun j => Real.sqrt (c j))) ≤
        (y0 * y1 * (y0 - y1) / 16) * (Δc / (Pc * Real.sqrt Pc)) := by
  intro Δc Pc
  have hc1 : 0 < c 1 := by linarith
  have hc2 : 0 < c 2 := by linarith
  have hcj_pos : ∀ j : Fin 3, 0 < c j := by intro j; fin_cases j <;> dsimp <;> linarith
  set δ1 := c 0 / (4 * c 2 ^ 3)
  set δR := (15 / 2) * c 0 ^ 3 * Real.sqrt (c 0) /
    (2 * (3 * c 2) ^ 2 * (2 * c 2) ^ 3 * Real.sqrt (2 * c 2))
  set δE := Real.sqrt Pc * (δ1 ^ 2 * δR * (Δc / 2))
  set Uc := Δc / (Pc * Real.sqrt Pc)
  have hδE_pos : 0 < δE := by
    have hΔc : 0 < Δc := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hPc : 0 < Pc := by dsimp [Pc]; positivity
    dsimp [δE, δ1, δR]; positivity
  set D1 : ℝ → ℝ → ℝ := fun s1 s2 =>
    det3 (fun j => 1 / Real.sqrt (s1 + c j)) (fun j => 1 / Real.sqrt (s2 + c j))
      (fun j => Real.sqrt (c j))
  have hD1_bounds : ∀ s1 ∈ Set.Icc y1 y0, ∀ s2 ∈ Set.Icc 0 y1,
      (1 / 2) * δE * (s1 - s2) ≤ -D1 s1 s2 ∧ -D1 s1 s2 ≤ (1 / 2) * Uc * (s1 - s2) := by
    intro s1 hs1 s2 hs2
    have hs21 : s2 ≤ s1 := le_trans hs2.2 hs1.1
    have hD1_eq : -D1 s1 s2 = (1 / 2) * ∫ s3 in s2..s1, Efun s3 s2 c := by
      dsimp [D1]
      rw [det3_sub_row0]
      have hrow : (fun j => 1 / Real.sqrt (s1 + c j) - 1 / Real.sqrt (s2 + c j)) =
          fun j => -(1 / 2) * ∫ s3 in s2..s1, 1 / ((s3 + c j) * Real.sqrt (s3 + c j)) := by
        ext j
        exact integral_inv_mul_sqrt_add (c j) s2 s1 hs21 (by linarith [hs2.1, hcj_pos j])
      rw [hrow]
      have hpull : det3 (fun j => -(1 / 2) * ∫ s3 in s2..s1, 1 / ((s3 + c j) * Real.sqrt (s3 + c j)))
          (fun j => 1 / Real.sqrt (s2 + c j)) (fun j => Real.sqrt (c j)) =
          -(1 / 2) * det3 (fun j => ∫ s3 in s2..s1, 1 / ((s3 + c j) * Real.sqrt (s3 + c j)))
            (fun j => 1 / Real.sqrt (s2 + c j)) (fun j => Real.sqrt (c j)) := by
        simpa using det3_row_mul (-(1 / 2)) 1 1
          (fun j => ∫ s3 in s2..s1, 1 / ((s3 + c j) * Real.sqrt (s3 + c j)))
          (fun j => 1 / Real.sqrt (s2 + c j)) (fun j => Real.sqrt (c j))
      rw [hpull]
      have hii : ∀ j : Fin 3,
          IntervalIntegrable (fun s3 => 1 / ((s3 + c j) * Real.sqrt (s3 + c j))) volume s2 s1 := by
        intro j
        refine (ContinuousOn.div continuousOn_const
          ((continuousOn_id.add continuousOn_const).mul
            ((continuousOn_id.add continuousOn_const).sqrt)) ?_).intervalIntegrable
        intro s3 hs3
        rw [Set.uIcc_of_le hs21] at hs3
        have hp : 0 < s3 + c j := by linarith [hs3.1, hs2.1, hcj_pos j]
        dsimp
        exact mul_ne_zero (ne_of_gt hp) (ne_of_gt (Real.sqrt_pos.mpr hp))
      rw [det3_integral_row0 _ _ _ hii]
      dsimp [Efun]; ring
    rw [hD1_eq]
    have hE_ii : IntervalIntegrable (fun s3 => Efun s3 s2 c) volume s2 s1 := by
      have hii : ∀ j : Fin 3,
          IntervalIntegrable (fun s3 => 1 / ((s3 + c j) * Real.sqrt (s3 + c j))) volume s2 s1 := by
        intro j
        refine (ContinuousOn.div continuousOn_const
          ((continuousOn_id.add continuousOn_const).mul
            ((continuousOn_id.add continuousOn_const).sqrt)) ?_).intervalIntegrable
        intro s3 hs3
        rw [Set.uIcc_of_le hs21] at hs3
        have hp : 0 < s3 + c j := by linarith [hs3.1, hs2.1, hcj_pos j]
        dsimp
        exact mul_ne_zero (ne_of_gt hp) (ne_of_gt (Real.sqrt_pos.mpr hp))
      dsimp [Efun, det3]
      exact (((((hii 0).mul_const _).mul_const _).sub (((hii 0).mul_const _).mul_const _)).sub
        (((hii 1).mul_const _).mul_const _)).add
        (((hii 1).mul_const _).mul_const _) |>.add
        (((hii 2).mul_const _).mul_const _) |>.sub
        (((hii 2).mul_const _).mul_const _)
    have hpt : ∀ s3 ∈ Set.Icc s2 s1, δE ≤ Efun s3 s2 c ∧ Efun s3 s2 c ≤ Uc := by
      intro s3 hs3
      exact Efun_bounds s2 s3 c hc0 hc01 hc12 hs2.1 hs3.1 (le_trans (le_trans hs3.2 hs1.2) hy0)
    constructor
    · have h1 : δE * (s1 - s2) ≤ ∫ s3 in s2..s1, Efun s3 s2 c := by
        have hc : ∫ _s3 in s2..s1, δE = δE * (s1 - s2) := by
          rw [integral_const, smul_eq_mul]; ring
        rw [← hc]
        exact integral_mono_on hs21 intervalIntegrable_const hE_ii (fun s3 hs3 => (hpt s3 hs3).1)
      linarith
    · have h2 : ∫ s3 in s2..s1, Efun s3 s2 c ≤ Uc * (s1 - s2) := by
        have hc : ∫ _s3 in s2..s1, Uc = Uc * (s1 - s2) := by
          rw [integral_const, smul_eq_mul]; ring
        rw [← hc]
        exact integral_mono_on hs21 hE_ii intervalIntegrable_const (fun s3 hs3 => (hpt s3 hs3).2)
      linarith
  set D0 : ℝ → ℝ := fun s1 =>
    det3 (fun j => 1 / Real.sqrt (s1 + c j))
      (fun j => Real.sqrt (y1 + c j) - Real.sqrt (c j))
      (fun j => Real.sqrt (c j))
  have hD0_bounds : ∀ s1 ∈ Set.Icc y1 y0,
      (1 / 4) * δE * (s1 * y1 - y1 ^ 2 / 2) ≤ -D0 s1 ∧
      -D0 s1 ≤ (1 / 4) * Uc * (s1 * y1 - y1 ^ 2 / 2) := by
    intro s1 hs1
    have hD0_eq : -D0 s1 = (1 / 2) * ∫ s2 in (0 : ℝ)..y1, (-D1 s1 s2) := by
      dsimp [D0]
      have hrow : (fun j => Real.sqrt (y1 + c j) - Real.sqrt (c j)) =
          fun j => (1 / 2) * ∫ s2 in (0 : ℝ)..y1, 1 / Real.sqrt (s2 + c j) := by
        ext j
        have h := integral_inv_sqrt_add (c j) 0 y1 (le_of_lt hy1) (by linarith [hcj_pos j])
        simpa using h
      rw [hrow]
      have hpull : det3 (fun j => 1 / Real.sqrt (s1 + c j))
          (fun j => (1 / 2) * ∫ s2 in (0 : ℝ)..y1, 1 / Real.sqrt (s2 + c j))
          (fun j => Real.sqrt (c j)) =
          (1 / 2) * det3 (fun j => 1 / Real.sqrt (s1 + c j))
            (fun j => ∫ s2 in (0 : ℝ)..y1, 1 / Real.sqrt (s2 + c j))
            (fun j => Real.sqrt (c j)) := by
        simpa using det3_row_mul 1 (1 / 2) 1
          (fun j => 1 / Real.sqrt (s1 + c j))
          (fun j => ∫ s2 in (0 : ℝ)..y1, 1 / Real.sqrt (s2 + c j))
          (fun j => Real.sqrt (c j))
      rw [hpull]
      have hii : ∀ j : Fin 3,
          IntervalIntegrable (fun s2 => 1 / Real.sqrt (s2 + c j)) volume 0 y1 := by
        intro j
        refine (ContinuousOn.div continuousOn_const
          ((continuousOn_id.add continuousOn_const).sqrt) ?_).intervalIntegrable
        intro s2 hs2
        rw [Set.uIcc_of_le (le_of_lt hy1)] at hs2
        dsimp
        exact ne_of_gt (Real.sqrt_pos.mpr (by linarith [hs2.1, hcj_pos j]))
      rw [det3_integral_row1 _ _ _ hii, integral_neg]
      dsimp [D1]; ring
    rw [hD0_eq]
    have hD1_ii : IntervalIntegrable (fun s2 => -D1 s1 s2) volume 0 y1 := by
      have hii : ∀ j : Fin 3,
          IntervalIntegrable (fun s2 => 1 / Real.sqrt (s2 + c j)) volume 0 y1 := by
        intro j
        refine (ContinuousOn.div continuousOn_const
          ((continuousOn_id.add continuousOn_const).sqrt) ?_).intervalIntegrable
        intro s2 hs2
        rw [Set.uIcc_of_le (le_of_lt hy1)] at hs2
        dsimp
        exact ne_of_gt (Real.sqrt_pos.mpr (by linarith [hs2.1, hcj_pos j]))
      dsimp [D1, det3]
      exact (((((((hii 1).const_mul _).mul_const _).sub (((hii 2).const_mul _).mul_const _)).sub
        (((hii 0).const_mul _).mul_const _)).add
        (((hii 2).const_mul _).mul_const _)).add
        (((hii 0).const_mul _).mul_const _)).sub
        (((hii 1).const_mul _).mul_const _) |>.neg
    have hlin : ∫ s2 in (0 : ℝ)..y1, (s1 - s2) = s1 * y1 - y1 ^ 2 / 2 := by
      have h := integral_linear_sub 0 y1 s1
      have hneg : (fun s2 : ℝ => s1 - s2) = fun s2 => -(s2 - s1) := by ext s2; ring
      rw [hneg, integral_neg, h]; ring
    have hlin_ii : IntervalIntegrable (fun s2 => s1 - s2) volume 0 y1 :=
      (continuousOn_const.sub continuousOn_id).intervalIntegrable
    constructor
    · have h1 := integral_mono_on (le_of_lt hy1) (hlin_ii.const_mul ((1 / 2) * δE)) hD1_ii
        (fun s2 hs2 => (hD1_bounds s1 hs1 s2 hs2).1)
      rw [integral_const_mul, hlin] at h1
      linarith
    · have h2 := integral_mono_on (le_of_lt hy1) hD1_ii (hlin_ii.const_mul ((1 / 2) * Uc))
        (fun s2 hs2 => (hD1_bounds s1 hs1 s2 hs2).2)
      rw [integral_const_mul, hlin] at h2
      linarith
  have hdet_eq : -(det3 (fun j => Real.sqrt (y0 + c j)) (fun j => Real.sqrt (y1 + c j))
      (fun j => Real.sqrt (c j))) = (1 / 2) * ∫ s1 in y1..y0, (-D0 s1) := by
    rw [det3_sub_rows]
    have hrow : (fun j => Real.sqrt (y0 + c j) - Real.sqrt (y1 + c j)) =
        fun j => (1 / 2) * ∫ s1 in y1..y0, 1 / Real.sqrt (s1 + c j) := by
      ext j
      exact integral_inv_sqrt_add (c j) y1 y0 (le_of_lt hy01) (by linarith [hcj_pos j])
    rw [hrow]
    have hpull : det3 (fun j => (1 / 2) * ∫ s1 in y1..y0, 1 / Real.sqrt (s1 + c j))
        (fun j => Real.sqrt (y1 + c j) - Real.sqrt (c j)) (fun j => Real.sqrt (c j)) =
        (1 / 2) * det3 (fun j => ∫ s1 in y1..y0, 1 / Real.sqrt (s1 + c j))
          (fun j => Real.sqrt (y1 + c j) - Real.sqrt (c j)) (fun j => Real.sqrt (c j)) := by
      simpa using det3_row_mul (1 / 2) 1 1
        (fun j => ∫ s1 in y1..y0, 1 / Real.sqrt (s1 + c j))
        (fun j => Real.sqrt (y1 + c j) - Real.sqrt (c j)) (fun j => Real.sqrt (c j))
    rw [hpull]
    have hii : ∀ j : Fin 3,
        IntervalIntegrable (fun s1 => 1 / Real.sqrt (s1 + c j)) volume y1 y0 := by
      intro j
      refine (ContinuousOn.div continuousOn_const
        ((continuousOn_id.add continuousOn_const).sqrt) ?_).intervalIntegrable
      intro s1 hs1
      rw [Set.uIcc_of_le (le_of_lt hy01)] at hs1
      dsimp
      exact ne_of_gt (Real.sqrt_pos.mpr (by linarith [hs1.1, hcj_pos j]))
    rw [det3_integral_row0 _ _ _ hii, integral_neg]
    dsimp [D0]; ring
  rw [hdet_eq]
  have hD0_ii : IntervalIntegrable (fun s1 => -D0 s1) volume y1 y0 := by
    have hii : ∀ j : Fin 3,
        IntervalIntegrable (fun s1 => 1 / Real.sqrt (s1 + c j)) volume y1 y0 := by
      intro j
      refine (ContinuousOn.div continuousOn_const
        ((continuousOn_id.add continuousOn_const).sqrt) ?_).intervalIntegrable
      intro s1 hs1
      rw [Set.uIcc_of_le (le_of_lt hy01)] at hs1
      dsimp
      exact ne_of_gt (Real.sqrt_pos.mpr (by linarith [hs1.1, hcj_pos j]))
    dsimp [D0, det3]
    exact ((((((hii 0).mul_const _).mul_const _).sub (((hii 0).mul_const _).mul_const _)).sub
      (((hii 1).mul_const _).mul_const _)).add
      (((hii 1).mul_const _).mul_const _)).add
      (((hii 2).mul_const _).mul_const _) |>.sub
      (((hii 2).mul_const _).mul_const _) |>.neg
  have hvol : ∫ s1 in y1..y0, (s1 * y1 - y1 ^ 2 / 2) = y0 * y1 * (y0 - y1) / 2 := by
    have hd : ∀ s1 ∈ Set.uIcc y1 y0,
        HasDerivAt (fun x => (x ^ 2 / 2) * y1 - (y1 ^ 2 / 2) * x) (s1 * y1 - y1 ^ 2 / 2) s1 := by
      intro s1 _
      have h1 := (((hasDerivAt_id s1).pow 2).div_const 2).mul_const y1
      have h2 := (hasDerivAt_id s1).const_mul (y1 ^ 2 / 2)
      exact (h1.sub h2).congr_deriv (by norm_num)
    have hc : ContinuousOn (fun s1 => s1 * y1 - y1 ^ 2 / 2) (Set.uIcc y1 y0) :=
      (continuousOn_id.mul continuousOn_const).sub continuousOn_const
    rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]; ring
  have hvol_ii : IntervalIntegrable (fun s1 => s1 * y1 - y1 ^ 2 / 2) volume y1 y0 :=
    ((continuousOn_id.mul continuousOn_const).sub continuousOn_const).intervalIntegrable
  constructor
  · have h1 := integral_mono_on (le_of_lt hy01) (hvol_ii.const_mul ((1 / 4) * δE)) hD0_ii
      (fun s1 hs1 => (hD0_bounds s1 hs1).1)
    rw [integral_const_mul, hvol] at h1
    have hpos_v : 0 < y0 * y1 * (y0 - y1) / 2 :=
      div_pos (mul_pos (mul_pos (by linarith) hy1) (by linarith)) (by norm_num)
    have hpos_l : 0 < (1 / 2) * ((1 / 4) * δE * (y0 * y1 * (y0 - y1) / 2)) := by positivity
    linarith
  · have h2 := integral_mono_on (le_of_lt hy01) hD0_ii (hvol_ii.const_mul ((1 / 4) * Uc))
      (fun s1 hs1 => (hD0_bounds s1 hs1).2)
    rw [integral_const_mul, hvol] at h2
    linarith

private lemma proof_H1 : OMA.R_mo_450685_R1.H1 := by
  intro a b ha hb ha0 hb0 hsq
  choose m hm using fun i j => hsq i j
  have hm_sq : ∀ i j, m i j ^ 2 = a i * b j + 1 := by
    intro i j; have h := hm i j; nlinarith
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => (m i j : ℤ)
  have heven : (2 : ℤ) ∣ M.det := det_M_even a b m hm_sq
  have h3 : 3 ≤ a 0 * b 0 := by
    have h00 := hm_sq 0 0
    have hge2 : 2 ≤ m 0 0 := by nlinarith
    nlinarith
  let A : Fin 3 → ℝ := fun i => (a i : ℝ)
  let B : Fin 3 → ℝ := fun j => (b j : ℝ)
  have hA0 : 0 < A 0 := Nat.cast_pos.mpr ha0
  have hB0 : 0 < B 0 := Nat.cast_pos.mpr hb0
  have hA01 : A 0 < A 1 := Nat.cast_lt.mpr (ha (by decide : (0 : Fin 3) < 1))
  have hA12 : A 1 < A 2 := Nat.cast_lt.mpr (ha (by decide : (1 : Fin 3) < 2))
  have hB01 : B 0 < B 1 := Nat.cast_lt.mpr (hb (by decide : (0 : Fin 3) < 1))
  have hB12 : B 1 < B 2 := Nat.cast_lt.mpr (hb (by decide : (1 : Fin 3) < 2))
  have hA1 : 0 < A 1 := by linarith
  have hA2 : 0 < A 2 := by linarith
  have hB1 : 0 < B 1 := by linarith
  have hB2 : 0 < B 2 := by linarith
  have h3R : (3 : ℝ) ≤ A 0 * B 0 := by dsimp [A, B]; exact_mod_cast h3
  let x : Fin 3 → ℝ := fun i => 1 / A i
  let y0 : ℝ := x 0 - x 2
  let y1 : ℝ := x 1 - x 2
  let c : Fin 3 → ℝ := fun j => B j + x 2
  have hx2 : 0 < x 2 := one_div_pos.mpr hA2
  have hc0 : 0 < c 0 := by dsimp [c]; linarith
  have hc01 : c 0 < c 1 := by dsimp [c]; linarith
  have hc12 : c 1 < c 2 := by dsimp [c]; linarith
  have hy1 : 0 < y1 := by
    dsimp [y1, x]
    rw [sub_pos, one_div_lt_one_div hA2 hA1]
    exact hA12
  have hy01 : y1 < y0 := by
    dsimp [y0, y1, x]
    linarith [one_div_lt_one_div hA1 hA0 |>.mpr hA01]
  have hy0 : y0 ≤ c 0 / 2 := by
    have h1 : 1 / A 0 ≤ B 0 / 3 := by
      rw [div_le_div_iff₀ hA0 (by norm_num : (0 : ℝ) < 3)]
      linarith
    dsimp [y0, c, x]
    linarith
  have hM_real : ((M.det : ℤ) : ℝ) =
      Real.sqrt (A 0 * A 1 * A 2) *
        det3 (fun j => Real.sqrt (y0 + c j)) (fun j => Real.sqrt (y1 + c j))
          (fun j => Real.sqrt (c j)) := by
    have hcast : ((M.det : ℤ) : ℝ) = (Matrix.of fun i j => (m i j : ℝ)).det := by
      simp [M, Matrix.det_fin_three]
    rw [hcast, det3_eq_matrix_det]
    have hm_eq : ∀ i j, (m i j : ℝ) = Real.sqrt (A i) * Real.sqrt (B j + x i) := by
      intro i j
      have hAi : 0 < A i := by fin_cases i <;> dsimp <;> linarith
      have h1 : (m i j : ℝ) = Real.sqrt (A i * B j + 1) := by
        have hsq' : (m i j : ℝ) ^ 2 = A i * B j + 1 := by dsimp [A, B]; exact_mod_cast hm_sq i j
        rw [← hsq', Real.sqrt_sq (Nat.cast_nonneg _)]
      rw [h1, ← Real.sqrt_mul (le_of_lt hAi)]
      congr 1
      dsimp [x]
      field_simp [ne_of_gt hAi]
    have hrow0 : (fun j => (m 0 j : ℝ)) = fun j => Real.sqrt (A 0) * Real.sqrt (y0 + c j) := by
      ext j; rw [hm_eq 0 j]; congr 2; dsimp [y0, c]; ring
    have hrow1 : (fun j => (m 1 j : ℝ)) = fun j => Real.sqrt (A 1) * Real.sqrt (y1 + c j) := by
      ext j; rw [hm_eq 1 j]; congr 2; dsimp [y1, c]; ring
    have hrow2 : (fun j => (m 2 j : ℝ)) = fun j => Real.sqrt (A 2) * Real.sqrt (c j) := by
      ext j; exact hm_eq 2 j
    rw [hrow0, hrow1, hrow2, det3_row_mul]
    have hsqA : Real.sqrt (A 0 * A 1 * A 2) =
        Real.sqrt (A 0) * Real.sqrt (A 1) * Real.sqrt (A 2) := by
      rw [Real.sqrt_mul (mul_nonneg (le_of_lt hA0) (le_of_lt hA1)),
          Real.sqrt_mul (le_of_lt hA0)]
    rw [hsqA]
  have hbd := det3_sqrt_bounds y0 y1 c hc0 hc01 hc12 hy1 hy01 hy0
  have hsqA_pos : 0 < Real.sqrt (A 0 * A 1 * A 2) := Real.sqrt_pos.mpr (by positivity)
  have hM_neg : 0 < -((M.det : ℤ) : ℝ) := by
    rw [hM_real]
    have : -(Real.sqrt (A 0 * A 1 * A 2) *
        det3 (fun j => Real.sqrt (y0 + c j)) (fun j => Real.sqrt (y1 + c j))
          (fun j => Real.sqrt (c j))) =
        Real.sqrt (A 0 * A 1 * A 2) *
          -(det3 (fun j => Real.sqrt (y0 + c j)) (fun j => Real.sqrt (y1 + c j))
            (fun j => Real.sqrt (c j))) := by ring
    rw [this]
    exact mul_pos hsqA_pos hbd.1
  have hM_le_neg2 : M.det ≤ -2 := by
    obtain ⟨k, hk⟩ := heven
    have hMlt : M.det < 0 := by
      have : (M.det : ℝ) < 0 := by linarith
      exact_mod_cast this
    omega
  have htwo_le : (2 : ℝ) ≤ -((M.det : ℤ) : ℝ) := by
    have : (2 : ℤ) ≤ -M.det := by omega
    exact_mod_cast this
  set PA := A 0 * A 1 * A 2
  set PB := B 0 * B 1 * B 2
  set Pc := c 0 * c 1 * c 2
  set ΔA := (A 1 - A 0) * (A 2 - A 0) * (A 2 - A 1)
  set ΔB := (B 1 - B 0) * (B 2 - B 0) * (B 2 - B 1)
  have hΔc_eq : (c 1 - c 0) * (c 2 - c 0) * (c 2 - c 1) = ΔB := by
    dsimp [c, ΔB]; ring
  have hΔA_pos : 0 < ΔA := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hΔB_pos : 0 < ΔB := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hPA_pos : 0 < PA := by dsimp [PA]; positivity
  have hPB_pos : 0 < PB := by dsimp [PB]; positivity
  have hPB_lt_Pc : PB < Pc := by
    have h0 : B 0 < c 0 := by dsimp [c]; linarith
    have h1 : B 1 < c 1 := by dsimp [c]; linarith
    have h2 : B 2 < c 2 := by dsimp [c]; linarith
    have h01 : B 0 * B 1 < c 0 * c 1 := mul_lt_mul'' h0 h1 (le_of_lt hB0) (le_of_lt hB1)
    exact mul_lt_mul'' h01 h2 (mul_nonneg (le_of_lt hB0) (le_of_lt hB1)) (le_of_lt hB2)
  have hP_strict : PB * Real.sqrt PB < Pc * Real.sqrt Pc :=
    mul_lt_mul'' hPB_lt_Pc (Real.sqrt_lt_sqrt (le_of_lt hPB_pos) hPB_lt_Pc)
      (le_of_lt hPB_pos) (Real.sqrt_nonneg _)
  have hvol_eq : y0 * y1 * (y0 - y1) = ΔA / PA ^ 2 := by
    dsimp [y0, y1, x, ΔA, PA]
    field_simp [ne_of_gt hA0, ne_of_gt hA1, ne_of_gt hA2]
    ring
  have hM_lt : -((M.det : ℤ) : ℝ) < (ΔA * ΔB) / (16 * (PA * PB) * Real.sqrt (PA * PB)) := by
    have hle1 : -((M.det : ℤ) : ℝ) ≤
        (Real.sqrt PA * (y0 * y1 * (y0 - y1) / 16)) * (ΔB / (Pc * Real.sqrt Pc)) := by
      have hrew : -((M.det : ℤ) : ℝ) =
          Real.sqrt PA * -(det3 (fun j => Real.sqrt (y0 + c j))
            (fun j => Real.sqrt (y1 + c j)) (fun j => Real.sqrt (c j))) := by
        rw [hM_real]; ring
      rw [mul_assoc, hrew, ← hΔc_eq]
      exact mul_le_mul_of_nonneg_left hbd.2 (Real.sqrt_nonneg _)
    have hlt2 : ΔB / (Pc * Real.sqrt Pc) < ΔB / (PB * Real.sqrt PB) :=
      div_lt_div_of_pos_left hΔB_pos (mul_pos hPB_pos (Real.sqrt_pos.mpr hPB_pos)) hP_strict
    have hcoef_pos : 0 < Real.sqrt PA * (y0 * y1 * (y0 - y1) / 16) := by
      have hyprod : 0 < y0 * y1 * (y0 - y1) :=
        mul_pos (mul_pos (by linarith) hy1) (by linarith)
      positivity
    have hlt3 := lt_of_le_of_lt hle1 (mul_lt_mul_of_pos_left hlt2 hcoef_pos)
    have hrhs_eq : Real.sqrt PA * (y0 * y1 * (y0 - y1) / 16) * (ΔB / (PB * Real.sqrt PB)) =
        (ΔA * ΔB) / (16 * (PA * PB) * Real.sqrt (PA * PB)) := by
      rw [hvol_eq, Real.sqrt_mul (le_of_lt hPA_pos)]
      have hsqA : Real.sqrt PA ^ 2 = PA := Real.sq_sqrt (le_of_lt hPA_pos)
      field_simp [ne_of_gt hPA_pos, ne_of_gt hPB_pos,
        ne_of_gt (Real.sqrt_pos.mpr hPA_pos), ne_of_gt (Real.sqrt_pos.mpr hPB_pos)]
      rw [hsqA]
    exact hrhs_eq ▸ hlt3
  have hineq1 : 32 * (PA * PB) * Real.sqrt (PA * PB) < ΔA * ΔB := by
    have hden : 0 < 16 * (PA * PB) * Real.sqrt (PA * PB) := by positivity
    have h2 : (2 : ℝ) < (ΔA * ΔB) / (16 * (PA * PB) * Real.sqrt (PA * PB)) :=
      lt_of_le_of_lt htwo_le hM_lt
    rw [lt_div_iff₀ hden] at h2
    linarith only [h2]
  have hreal : (1024 : ℝ) * (PA * PB) ^ 3 < (ΔA * ΔB) ^ 2 := by
    have hpos1 : 0 < 32 * (PA * PB) * Real.sqrt (PA * PB) := by positivity
    have hsq : (32 * (PA * PB) * Real.sqrt (PA * PB)) ^ 2 < (ΔA * ΔB) ^ 2 := by
      simpa only [sq] using mul_self_lt_mul_self (le_of_lt hpos1) hineq1
    have hlhs : (32 * (PA * PB) * Real.sqrt (PA * PB)) ^ 2 = 1024 * (PA * PB) ^ 3 := by
      have hr : Real.sqrt (PA * PB) ^ 2 = PA * PB := Real.sq_sqrt (by positivity)
      calc
        (32 * (PA * PB) * Real.sqrt (PA * PB)) ^ 2
            = 1024 * (PA * PB) ^ 2 * Real.sqrt (PA * PB) ^ 2 := by ring
        _ = 1024 * (PA * PB) ^ 2 * (PA * PB) := by rw [hr]
        _ = 1024 * (PA * PB) ^ 3 := by ring
    rw [← hlhs]
    exact hsq
  have hcast_lhs : (((1024 : ℤ) * ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) *
      (b 0 : ℤ) * (b 1 : ℤ) * (b 2 : ℤ)) ^ 3 : ℤ) : ℝ) = (1024 : ℝ) * (PA * PB) ^ 3 := by
    dsimp [PA, PB, A, B]; push_cast; ring
  have hcast_rhs : (((((a 1 : ℤ) - (a 0 : ℤ)) * ((a 2 : ℤ) - (a 0 : ℤ)) * ((a 2 : ℤ) - (a 1 : ℤ)) *
      (((b 1 : ℤ) - (b 0 : ℤ)) * ((b 2 : ℤ) - (b 0 : ℤ)) * ((b 2 : ℤ) - (b 1 : ℤ)))) ^ 2 : ℤ) : ℝ) =
      (ΔA * ΔB) ^ 2 := by
    dsimp [ΔA, ΔB, A, B]; push_cast; ring
  rw [← hcast_lhs, ← hcast_rhs] at hreal
  exact_mod_cast hreal

end

end OMA.P_mo_450685_R1_H1

theorem OMA.solution : OMA.R_mo_450685_R1.H1 :=
  OMA.P_mo_450685_R1_H1.proof_H1
