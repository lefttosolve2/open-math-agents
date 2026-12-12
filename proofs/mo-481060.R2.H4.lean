import OMAReductions.R_mo_481060_R2
import Mathlib

/-!
# An analytic certificate for the directional error in MO 481060

This proves H4 of the central-cell reduction. Two angular substitutions
turn the square integral into a mean modulus square on the unit circle.
An explicit series, orthogonality and a geometric tail majorize the
excess by a rational function. A nonnegative polynomial certificate
reduces it to the integral of a degree-ten polynomial, exactly 19/7392.
This proof uses no floating point quadrature or external data.
-/

namespace MO481060.AngularCoefficients

theorem coefficient_bound {a c : ℕ → ℝ} {t : ℝ}
    (ht : 1 / 2 ≤ t) (ht' : t ≤ 1)
    (hc : Antitone c) (hn : ∀ n, 0 ≤ c n)
    (h0 : a 0 = 1) (h1 : c 1 = 1 / 2) (h2 : c 2 = 3 / 8)
    (rec : ∀ n, a (n + 1) = c (n + 1) - t * a n) :
    ∀ n, 2 ≤ n → |a n| ≤ 3 / 8 + t * (t - 1 / 2) := by
  let A : ℝ := 3 / 8 + t * (t - 1 / 2)
  have ht0 : 0 ≤ t := by linarith
  have hA : 3 / 8 ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_right (mul_nonneg ht0 (sub_nonneg.mpr ht))
  have hA0 : 0 ≤ A := by linarith
  have ha2 : a 2 = A := by
    rw [rec 1, rec 0, h0, h1, h2]
    dsimp [A]
    ring
  have hupper : ∀ n, a (n + 2) ≤ A ∧ a (n + 3) ≤ A := by
    intro n
    induction n with
    | zero =>
      constructor
      · simpa using ha2.le
      · have h32 : c 3 ≤ c 2 := hc (by omega)
        have hstep := rec 2
        rw [ha2] at hstep
        norm_num at hstep
        nlinarith [mul_nonneg ht0 hA0]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hca : c (n + 3) ≤ A := (hc (show 2 ≤ n + 3 by omega)).trans (h2.le.trans hA)
      have hcc : c (n + 4) ≤ c (n + 3) := hc (by omega)
      have hstep : a (n + 4) = c (n + 4) - t * c (n + 3) + t ^ 2 * a (n + 2) := by
        rw [rec (n + 3), rec (n + 2)]
        ring
      change a (n + 4) ≤ A
      rw [hstep]
      nlinarith only [hcc, mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hca),
        mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ih.1),
        mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht')) hA0]
  intro n h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  change |a (m + 2)| ≤ A
  apply abs_le.mpr
  refine ⟨?_, (hupper m).1⟩
  cases m with
  | zero => simpa [ha2] using (neg_le_self hA0)
  | succ m =>
    change -A ≤ a (m + 3)
    rw [rec (m + 2)]
    nlinarith only [hn (m + 3), mul_nonneg ht0 (sub_nonneg.mpr (hupper m).1),
      mul_nonneg (sub_nonneg.mpr ht') hA0]

theorem tail_bound {a : ℕ → ℝ} {v A : ℝ} (hv : 0 ≤ v) (hv' : v < 1)
    (h : ∀ n, 4 ≤ n → |a n| ≤ A) :
    Summable (fun n : ℕ => (v ^ (n + 4) * a (n + 4)) ^ 2) ∧
    (∑' n : ℕ, (v ^ (n + 4) * a (n + 4)) ^ 2) ≤ v ^ 8 * A ^ 2 / (1 - v ^ 2) := by
  let C : ℝ := v ^ 8 * A ^ 2
  have hr : v ^ 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hv') (add_pos_of_nonneg_of_pos hv zero_lt_one)]
  have hs := (hasSum_geometric_of_lt_one (sq_nonneg v) hr).mul_left C
  have hle (n : ℕ) : (v ^ (n + 4) * a (n + 4)) ^ 2 ≤ C * (v ^ 2) ^ n := by
    have hb := h (n + 4) (by omega)
    have hsq : a (n + 4) ^ 2 ≤ A ^ 2 := by
      have hb' := abs_le.mp hb
      nlinarith [mul_nonneg (sub_nonneg.mpr hb'.2) (show 0 ≤ A + a (n + 4) by linarith [hb'.1])]
    calc
      _ = (v ^ (n + 4)) ^ 2 * a (n + 4) ^ 2 := by ring
      _ ≤ (v ^ (n + 4)) ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = _ := by rw [pow_add, ← pow_mul v 2 n, Nat.mul_comm 2 n, pow_mul]; dsimp [C]; ring
  have hs' := Summable.of_nonneg_of_le (fun n => sq_nonneg _) hle hs.summable
  refine ⟨hs', ?_⟩
  calc
    _ ≤ ∑' n : ℕ, C * (v ^ 2) ^ n := hs'.tsum_le_tsum hle hs.summable
    _ = _ := by rw [hs.tsum_eq]; rfl

theorem central_recurrence (n : ℕ) :
    (2 * (n : ℝ) + 2) * ((Nat.centralBinom (n + 1) : ℝ) / 4 ^ (n + 1)) =
      (2 * (n : ℝ) + 1) * ((Nat.centralBinom n : ℝ) / 4 ^ n) := by
  have h : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [pow_succ]
  field_simp
  nlinarith only [h]

theorem central_coeff_bound {a : ℕ → ℝ} {t : ℝ} (ht : 1 / 2 ≤ t) (ht' : t ≤ 1)
    (h0 : a 0 = 1) (rec : ∀ n, a (n + 1) =
      (Nat.centralBinom (n + 1) : ℝ) / 4 ^ (n + 1) - t * a n) :
    ∀ n, 2 ≤ n → |a n| ≤ 3 / 8 + t * (t - 1 / 2) := by
  let c : ℕ → ℝ := fun n => (Nat.centralBinom n : ℝ) / 4 ^ n
  have hc0 (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
  have hc : Antitone c := by
    apply antitone_nat_of_succ_le
    intro n
    have h := central_recurrence n
    change (2 * (n : ℝ) + 2) * c (n + 1) = (2 * (n : ℝ) + 1) * c n at h
    apply le_of_mul_le_mul_left (a := 2 * (n : ℝ) + 2) _ (by positivity)
    nlinarith only [h, hc0 n]
  apply coefficient_bound (c := c) ht ht' hc hc0 h0 _ _ rec <;>
    norm_num [c, Nat.centralBinom, Nat.choose]

theorem series_bound {a : ℕ → ℝ} {v A : ℝ} (hv : 0 ≤ v) (hv' : v < 1)
    (h : ∀ n, 4 ≤ n → |a n| ≤ A) (h0 : a 0 = 1) :
    (∑' n : ℕ, (v ^ n * a n) ^ 2) - 1 ≤
      v ^ 2 * a 1 ^ 2 + v ^ 4 * a 2 ^ 2 + v ^ 6 * a 3 ^ 2 +
        v ^ 8 * A ^ 2 / (1 - v ^ 2) := by
  let f := fun n : ℕ => (v ^ n * a n) ^ 2
  obtain ⟨hs, bound⟩ := tail_bound hv hv' h
  have hs' : Summable f := (summable_nat_add_iff 4).mp hs
  rw [← hs'.sum_add_tsum_nat_add 4]
  simp [Finset.sum_range_succ, f, h0] at *
  linarith

end MO481060.AngularCoefficients

namespace MO481060.AngularSeries

open PowerSeries

theorem formal_square {c : ℕ → ℂ} (h0 : c 0 = 1)
    (rec : ∀ n : ℕ, (2 * (n : ℂ) + 2) * c (n + 1) = (2 * (n : ℂ) + 1) * c n) :
    (1 - X) * (PowerSeries.mk c) ^ 2 = 1 := by
  let F := PowerSeries.mk c
  let D := derivative ℂ F
  have hdiff : (D - X * D) + (D - X * D) = F := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
      simp only [map_add, map_sub, coeff_zero_X_mul, sub_zero, F, D, coeff_mk,
        coeff_derivative]
      simpa [h0, two_mul] using rec 0
    | succ n =>
      simp only [map_add, map_sub, coeff_succ_X_mul, F, D, coeff_derivative,
        coeff_mk, Nat.cast_add_one]
      have hh := rec (n + 1)
      push_cast at hh
      linear_combination hh
  change (1 - X) * F ^ 2 = 1
  apply derivative.ext
  · rw [Derivation.leibniz, map_sub, derivative_one, derivative_X, derivative_pow]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub, smul_eq_mul]
    change (1 - X) * (2 * F * D) + F ^ 2 * -1 = 0
    linear_combination F * hdiff
  · simp [F, h0]

theorem convolution_one {c : ℕ → ℂ} (h0 : c 0 = 1)
    (rec : ∀ n : ℕ, (2 * (n : ℂ) + 2) * c (n + 1) = (2 * (n : ℂ) + 1) * c n)
    (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, c p.1 * c p.2 = 1 := by
  let F := PowerSeries.mk c
  have H := formal_square h0 rec
  change (1 - X) * F ^ 2 = 1 at H
  rw [sub_mul, one_mul] at H
  have hh (m : ℕ) : PowerSeries.coeff m (F ^ 2) = 1 := by
    induction m with
    | zero => simp [F, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
    | succ k ih =>
      have hk := congrArg (PowerSeries.coeff (k+1)) H
      apply sub_eq_zero.mp
      simpa [map_sub, coeff_succ_X_mul, coeff_one, ih] using hk
  simpa [F, pow_two, PowerSeries.coeff_mul] using hh n

theorem sum_square {c : ℕ → ℂ} {z : ℂ} (h0 : c 0 = 1)
    (rec : ∀ n : ℕ, (2 * (n : ℂ) + 2) * c (n + 1) = (2 * (n : ℂ) + 1) * c n)
    (hb : ∀ n, ‖c n‖ ≤ 1) (hz : ‖z‖ < 1) :
    ∃ C : ℂ, HasSum (fun n : ℕ => c n * z ^ n) C ∧ (1 - z) * C ^ 2 = 1 := by
  let f := fun n : ℕ => c n * z ^ n
  have hle (n : ℕ) : ‖f n‖ ≤ ‖z‖ ^ n := by
    dsimp [f]
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right (hb n) (by positivity)).trans_eq (one_mul _)
  have hs : Summable (fun n : ℕ => ‖f n‖) := Summable.of_nonneg_of_le
    (fun n => norm_nonneg _) hle (hasSum_geometric_of_lt_one (norm_nonneg z) hz).summable
  refine ⟨∑' n, f n,hs.of_norm.hasSum, ?_⟩
  rw [pow_two, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
  have he (n : ℕ) : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * f p.2 = z ^ n := by
    calc
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (c p.1 * c p.2) * z ^ n := by
        apply Finset.sum_congr rfl
        intro p hp
        have h : p.1 + p.2 = n := by simpa using hp
        dsimp [f]
        rw [← h, pow_add]
        ring
      _ = _ := by rw [← Finset.sum_mul, convolution_one h0 rec n, one_mul]
  simp_rw [he]
  rw [(hasSum_geometric_of_norm_lt_one hz).tsum_eq]
  apply mul_inv_cancel₀
  intro H
  have H' := sub_eq_zero.mp H
  rw [← H'] at hz
  simp at hz

theorem central_sum_square {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ C : ℂ, HasSum (fun n : ℕ => ((Nat.centralBinom n : ℂ) / 4 ^ n) * z ^ n) C ∧
      (1 - z) * C ^ 2 = 1 := by
  apply sum_square (by simp) _ _ hz
  · intro n
    have h : ((n : ℂ) + 1) * (Nat.centralBinom (n + 1) : ℂ) =
        2 * (2 * (n : ℂ) + 1) * (Nat.centralBinom n : ℂ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [pow_succ]
    field_simp
    linear_combination 2 * h
  · intro n
    rw [norm_div, norm_natCast, norm_pow]
    norm_num
    apply (div_le_one (by positivity)).2
    exact_mod_cast Nat.centralBinom_le_four_pow n

end MO481060.AngularSeries

namespace MO481060.AngularSeries

set_option maxHeartbeats 1000000 in
theorem angular_series_certificate {v t : ℝ} (hv : 0 ≤ v) (hv' : v < 1)
    (ht : 1 / 2 ≤ t) (ht' : t ≤ 1) :
    let A := 3 / 8 + t * (t - 1 / 2)
    ∃ a : ℕ → ℝ, a 0 = 1 ∧ a 1 = 1 / 2 - t ∧ a 2 = A ∧ a 3 = 5 / 16 - t * A ∧
      Summable (fun n : ℕ => ‖v ^ n * a n‖) ∧
      (∑' n : ℕ, (v ^ n * a n) ^ 2) - 1 ≤
        v ^ 2 * (1 / 2 - t) ^ 2 + v ^ 4 * A ^ 2 +
        v ^ 6 * (5 / 16 - t * A) ^ 2 + v ^ 8 * A ^ 2 / (1 - v ^ 2) ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        (1 - (v : ℂ) * z) *
          ((1 + ((t * v : ℝ) : ℂ) * z) *
            ∑' n : ℕ, ((v ^ n * a n : ℝ) : ℂ) * z ^ n) ^ 2 = 1 := by
  let A : ℝ := 3 / 8 + t * (t - 1 / 2)
  let a : ℕ → ℝ := Nat.rec 1 fun n prev => (n+1).centralBinom / (4:ℝ)^(n+1) - t*prev
  have ha0 : a 0 = 1 := rfl
  have har (n : ℕ) : a (n + 1) = (Nat.centralBinom (n+1) : ℝ) / 4 ^ (n + 1) - t * a n := rfl
  have ha1 : a 1 = 1 / 2 - t := by norm_num [a, Nat.centralBinom, Nat.choose]
  have ha2 : a 2 = A := by
    have hh := har 1
    rw [ha1] at hh
    norm_num [Nat.centralBinom, Nat.choose] at hh
    dsimp [A]
    linarith only [hh]
  have ha3 : a 3 = 5 / 16 - t * A := by
    have hh := har 2
    rw [ha2] at hh
    norm_num [Nat.centralBinom, Nat.choose] at hh
    exact hh
  have hb := MO481060.AngularCoefficients.central_coeff_bound (a := a) ht ht' ha0 har
  have hA : 0 ≤ A := by
    dsimp [A]
    have := mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr ht)
    linarith
  have hb' (n : ℕ) : |a n| ≤ 1 + A := by
    match n with
    | 0 => rw [ha0]; norm_num; linarith
    | 1 => rw [ha1, abs_of_nonpos (by linarith)]; linarith
    | n+2 => exact (hb (n+2) (by omega)).trans (by change A ≤ 1 + A; linarith)
  have hs : Summable (fun n : ℕ => ‖v ^ n * a n‖) := by
    have he (n : ℕ) : ‖v ^ n * a n‖ ≤ v ^ n * (1 + A) := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hv n), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb' _) (pow_nonneg hv _)
    exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) he ((hasSum_geometric_of_lt_one hv hv').summable.mul_right _)
  refine ⟨a, ha0, ha1, ha2, ha3, hs, ?_, ?_⟩
  · simpa [ha1, ha2, ha3, A] using MO481060.AngularCoefficients.series_bound hv hv'
      (A := A) (fun n hn => hb n (by omega)) ha0
  intro z hz
  let w := (v : ℂ) * z
  have hw : ‖w‖ < 1 := by simpa [w, norm_mul, hz, Real.norm_eq_abs, abs_of_nonneg hv] using hv'
  obtain ⟨C, hc, hsq⟩ := central_sum_square hw
  let f := fun n : ℕ => ((v ^ n * a n : ℝ) : ℂ) * z ^ n
  let g := fun n : ℕ => ((Nat.centralBinom n : ℂ) / 4 ^ n) * w ^ n
  have hf : Summable f := by
    apply Summable.of_norm
    simpa [f, norm_mul, norm_pow, hz] using hs
  have fg (n : ℕ) : f (n + 1) + ((t : ℂ) * w) * f n = g (n + 1) := by
    have he := congrArg Complex.ofReal (har n)
    push_cast at he
    dsimp [f,g,w]
    push_cast
    rw [he, mul_pow, pow_succ, pow_succ]
    ring
  have hc' : HasSum g C := hc
  have hc0 : g 0 = 1 := by simp [g]
  have hf0 : f 0 = 1 := by simp [f, ha0]
  have hstep := ((hasSum_nat_add_iff' 1).mpr hf.hasSum).add (hf.hasSum.mul_left ((t : ℂ) * w))
  simp only [fg, Finset.sum_range_one, hf0] at hstep
  have hstep' := (hasSum_nat_add_iff' 1).mpr hc'
  simp only [Finset.sum_range_one, hc0] at hstep'
  have hid := hstep.unique hstep'
  have H : (1 + ((t * v : ℝ) : ℂ) * z) * (∑' n, f n) = C := by
    push_cast
    dsimp [w] at hid
    linear_combination hid
  change (1 - w) * ((1 + ((t * v : ℝ) : ℂ) * z) * (∑' n, f n)) ^ 2 = 1
  rw [H]
  exact hsq

end MO481060.AngularSeries

/-!
An exact polynomial majorant for the angular correction of MO 481060.
All constants are rational. The nonnegative certificate uses 22 monomials.
-/

namespace StainedGlass

set_option maxHeartbeats 2400000 in
theorem rational_majorant {b : ℝ} (h : 0 < b) (h' : b ≤ 1) :
    let t := (1+b^2)/(1+b)^2
    let v := (1-b^2)/(1+b^2)
    let a := 1/2 - t
    let A := 3/8 - t*a
    let c := 5/16 - t*A
    6*b^5*(v^2*a^2 + v^4*A^2 + v^6*c^2 + v^8*A^2/(1-v^2)) ≤
      b^3*(1-b)^4*(5*(1-b)^3 + b*(1-b)^2 +12*b^2*(1-b)+4*b^3)/4 := by
  intro t v a A c
  have diff : 1 - v^2 = 4*b^2/(1+b^2)^2 := by
    dsimp [v]
    field_simp
    ring
  have le : 0 ≤ 1-b := sub_nonneg.mpr h'
  let W : ℝ :=
      13*(1-b)^21 +
      323*b*(1-b)^20 +
      3144*b^2*(1-b)^19 +
      17674*b^3*(1-b)^18 +
      68170*b^4*(1-b)^17 +
      211254*b^5*(1-b)^16 +
      632069*b^6*(1-b)^15 +
      1975745*b^7*(1-b)^14 +
      5841552*b^8*(1-b)^13 +
      14580688*b^9*(1-b)^12 +
      29292688*b^10*(1-b)^11 +
      47030256*b^11*(1-b)^10 +
      61036032*b^12*(1-b)^9 +
      65708608*b^13*(1-b)^8 +
      61155072*b^14*(1-b)^7 +
      51365632*b^15*(1-b)^6 +
      39174144*b^16*(1-b)^5 +
      25675776*b^17*(1-b)^4 +
      13152256*b^18*(1-b)^3 +
      4689920*b^19*(1-b)^2 +
      983040*b^20*(1-b) +
      81920*b^21
  have hw : 0 ≤ W := by unfold W; positivity
  let L : ℝ := 128 * (1+b)^6 * (1+b^2)^6
  have hL : 0 < L := by dsimp [L]; positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hL
  rw [diff]
  refine le_of_le_of_eq (show 0 ≤ b^3*(1-b)^4*W by positivity) ?_
  dsimp [t, v, a, A, c, W, L]
  field_simp
  ring

end StainedGlass

namespace StainedGlass
open MeasureTheory Set Complex
open scoped ENNReal Topology Real ComplexConjugate

private lemma orthogonal (m n : ℕ) :
    (∫ x : ℝ in (0:ℝ)..2*π, cexp (x*I)^m * conj (cexp (x*I)^n)) =
      if m = n then ((2*π:ℝ):ℂ) else 0 := by
  have h (x : ℝ) :
      cexp (x*I)^m * conj (cexp (x*I)^n) = cexp (((m:ℂ)-n)*I*x) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj,
      ← Complex.exp_add]
    simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    ring
  simp_rw [h]
  split_ifs with he
  · subst n
    simp [intervalIntegral.integral_const,Complex.real_smul]
  · have hn : ((m:ℂ)-n)*I ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he)) I_ne_zero
    rw [integral_exp_mul_complex hn]
    have hE : cexp (((m:ℂ)-n)*I*((2*π:ℝ):ℂ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I ((m:ℤ)-n) using 2
      push_cast
      ring
    rw [hE]
    simp

set_option maxHeartbeats 800000 in
theorem angular_parseval (a : ℕ → ℝ) (ha : Summable (fun n => ‖a n‖)) :
    (∫ x : ℝ in (0:ℝ)..2*π, ‖∑' n : ℕ, (a n:ℂ) * cexp (x*I)^n‖^2) =
      2*π * ∑' n, a n^2 := by
  let f (i : ℕ) (x : ℝ) := (a i:ℂ) * cexp (x*I)^i
  let F (p : ℕ × ℕ) (x : ℝ) := f p.1 x * conj (f p.2 x)
  have hp : (0:ℝ) ≤ 2*π := by positivity
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2*π))
  have hf (p) : Integrable (F p) μ := by
    have hc : Continuous (F p) := by unfold F f; fun_prop
    exact hc.integrableOn_Ioc
  have hn (p x) : ‖F p x‖ = ‖a p.1‖ * ‖a p.2‖ := by
    simp [F, f, norm_pow, Complex.norm_exp_ofReal_mul_I]
  have hw : Summable (fun p : ℕ × ℕ => ‖a p.1‖ * ‖a p.2‖) :=
    ha.mul_of_nonneg ha (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hs : Summable (fun p => ∫ x, ‖F p x‖ ∂μ) := by
    simp_rw [hn, integral_const, smul_eq_mul]
    exact hw.mul_left _
  have hInt : Summable (fun p => ∫ x, F p x ∂μ) := by
    exact hs.of_norm_bounded (fun p => norm_integral_le_integral_norm (F p))
  have point (x : ℝ) : (↑(‖∑' i, f i x‖^2) : ℂ) = ∑' p, F p x := by
    have hS : Summable fun p => F p x := Summable.of_norm (by simp_rw [hn]; exact hw)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.conj_tsum, hS.tsum_prod]
    simp only [F, tsum_mul_left, tsum_mul_right]
  have orth (i j : ℕ) : (∫ x, F (i,j) x ∂μ) =
      if i=j then ((2*π:ℝ):ℂ) * ↑(a i ^ 2) else 0 := by
    change (∫ x in Ioc 0 (2*π), F (i,j) x) = _
    rw [← intervalIntegral.integral_of_le hp]
    have h (x : ℝ) : F (i,j) x =
        ((a i:ℂ)*a j) * (cexp (x*I)^i * conj (cexp (x*I)^j)) := by
      simp only [F,f,map_mul,Complex.conj_ofReal]
      ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, orthogonal]
    split_ifs with e
    · subst j
      push_cast
      ring
    · ring
  apply Complex.ofReal_injective
  rw [intervalIntegral.integral_of_le hp, ← integral_complex_ofReal]
  change (∫ x, (↑(‖∑' i, f i x‖^2) : ℂ) ∂μ) = _
  simp_rw [point]
  rw [← integral_tsum_of_summable_integral_norm hf hs, hInt.tsum_prod]
  simp [orth, tsum_mul_left, Complex.ofReal_tsum]
end StainedGlass

namespace StainedGlass
open Complex
open scoped Real ComplexConjugate

private lemma lin_norm (t x : ℝ) :
    ‖1 + (t:ℂ) * cexp (x * I)‖^2 = 1 + 2*t*Real.cos x + t^2 := by
  have hn : Complex.normSq (cexp (x * I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul,
    Complex.normSq_one, Complex.normSq_ofReal, hn, one_mul, Complex.conj_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  ring

lemma angular_norm {u v x : ℝ} {w : ℂ}
    (hw : (1 - (v:ℂ) * cexp (x * I)) *
      ((1 + (u:ℂ) * cexp (x * I)) * w)^2 = 1) :
    ‖w‖^2 = 1 / ((1 + 2*u*Real.cos x + u^2) *
      Real.sqrt (1 - 2*v*Real.cos x + v^2)) := by
  have hv : Real.sqrt (1 - 2*v*Real.cos x + v^2) = ‖1 - (v:ℂ) * cexp (x * I)‖ := by
    have e := lin_norm (-v) x
    rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at e
    rw [show 1 - 2*v*Real.cos x + v^2 = ‖1 - (v:ℂ)*cexp (x*I)‖^2 by rw [e]; ring,
        Real.sqrt_sq (norm_nonneg _)]
  have hr := congrArg (fun z : ℂ => ‖z‖) hw
  simp only [norm_mul, norm_pow, norm_one, mul_pow, lin_norm] at hr
  rw [hv]
  have hh : ‖w‖^2 * ((1 + 2*u*Real.cos x + u^2) * ‖1 - (v:ℂ) * cexp (x * I)‖) = 1 := by
    convert hr using 1
    ring
  apply eq_div_of_mul_eq _ hh
  intro he
  rw [he, mul_zero] at hh
  exact zero_ne_one hh

end StainedGlass

open MeasureTheory

namespace MO481060.H4

/-- Polynomial majorant for the one-dimensional integral in H4. -/
noncomputable def B (b : ℝ) : ℝ :=
  b^3 * (1-b)^4 *
    (5*(1-b)^3 + b*(1-b)^2 + 12*b^2*(1-b) + 4*b^3) / 4

private noncomputable def primitive (b : ℝ) : ℝ :=
  5/16 * b^4 - 34/20 * b^5 + 111/24 * b^6 - 216/28 * b^7 +
  259/32 * b^8 - 186/36 * b^9 + 73/40 * b^10 - 12/44 * b^11

private theorem continuous_B : Continuous B := by
  unfold B
  fun_prop

private theorem primitive_hasDerivAt (b : ℝ) : HasDerivAt primitive (B b) b := by
  let term (n : ℕ) (c : ℝ) := (hasDerivAt_pow n b).const_mul c
  have hd := (((((((term 4 (5/16)).sub (term 5 (34/20))).add (term 6 (111/24))).sub
    (term 7 (216/28))).add (term 8 (259/32))).sub (term 9 (186/36))).add
    (term 10 (73/40))).sub (term 11 (12/44))
  convert hd using 1 <;> first | rfl | unfold B; norm_num; ring

theorem integral_B_exact :
    (∫ b in (0 : ℝ)..1, B b) = 19/7392 ∧ (19 : ℝ)/7392 < 2583/1000000 := by
  constructor
  · calc
      _ = primitive 1 - primitive 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun b _ => primitive_hasDerivAt b) (continuous_B.intervalIntegrable _ _)
      _ = _ := by norm_num [primitive]
  · norm_num

/-- An integrable minorant on (0,1] inherits the exact upper bound. -/
theorem integral_le_exact {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (h : ∀ b ∈ Set.Ioc (0 : ℝ) 1, f b ≤ B b) :
    (∫ b in (0 : ℝ)..1, f b) ≤ 19/7392 := by
  calc
    _ ≤ ∫ b in (0 : ℝ)..1, B b :=
      intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hf
        (continuous_B.intervalIntegrable _ _) (fun b hb => h b ⟨hb.1, hb.2.le⟩)
    _ = _ := integral_B_exact.1

theorem integral_lt_threshold {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (h : ∀ b ∈ Set.Ioc (0 : ℝ) 1, f b ≤ B b) :
    (∫ b in (0 : ℝ)..1, f b) < 2583/1000000 :=
  lt_of_le_of_lt (integral_le_exact hf h) integral_B_exact.2

theorem continuous_integral_le_threshold {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ b ∈ Set.Ioc (0 : ℝ) 1, f b ≤ B b) :
    (∫ b in (0 : ℝ)..1, f b) ≤ 2583/1000000 :=
  (integral_lt_threshold (hf.intervalIntegrable 0 1) h).le

noncomputable section

private def u (b : ℝ) := (1-b)/(1+b)
private def v (b : ℝ) := (1-b^2)/(1+b^2)

def angularWeight (b θ : ℝ) : ℝ :=
  1 / ((1 + 2*u b*Real.cos θ + (u b)^2) *
    Real.sqrt (1 - 2*v b*Real.cos θ + (v b)^2))

def originalIntegrand (b t : ℝ) : ℝ :=
  b^5 * (1+b)^2 * (1+b^2) * Real.sqrt (1+t^2) / 8 *
    (1 / ((1+b^2*t^2) * Real.sqrt (b^4+t^2)) +
     1 / ((b^2+t^2) * Real.sqrt (1+b^4*t^2)))

private theorem rational_angle (t : ℝ) :
    Real.cos (2 * Real.arctan t) = (1-t^2)/(1+t^2) := by
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

private theorem weight_branch {b θ t X Y : ℝ} (hb : 0 < b) (hX : 0 < X) (hY : 0 < Y)
    (hA : 1+2*u b*Real.cos θ+(u b)^2 = 4*X / ((1+b)^2*(1+t^2)))
    (hR : 1-2*v b*Real.cos θ+(v b)^2 = 4*Y / ((1+b^2)^2*(1+t^2))) :
    angularWeight b θ / (1+t^2) =
      (1+b)^2*(1+b^2)*Real.sqrt (1+t^2) / (8*X*Real.sqrt Y) := by
  unfold angularWeight
  rw [hA, hR, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    Real.sqrt_mul (sq_nonneg (1+b^2)), Real.sqrt_sq_eq_abs,
    abs_of_pos (by positivity : 0 < 1+b^2)]
  norm_num
  have hS : Real.sqrt (1+t^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hY' : Real.sqrt Y ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hY)
  field_simp [hS, hY'.symm, hX.ne', hY', show (1+t^2) ≠ 0 by positivity,
    show (1+b) ≠ 0 by positivity, show (1+b^2) ≠ 0 by positivity]
  ring

theorem originalIntegrand_pullback {b : ℝ} (hb : 0 < b) (t : ℝ) :
    originalIntegrand b t = b^5/2 *
      (angularWeight b (2*Real.arctan t) + angularWeight b (Real.pi - 2*Real.arctan t)) *
      (2 / (1+t^2)) := by
  have hplus : (1+b) ≠ 0 := by positivity
  have hs : (1+b^2) ≠ 0 := by positivity
  have ht : (1+t^2) ≠ 0 := by positivity
  have h₁ := weight_branch (θ := 2*Real.arctan t) (t := t) hb
    (X := 1+b^2*t^2) (Y := b^4+t^2) (by positivity) (by positivity)
    (by rw [rational_angle]; unfold u; field_simp; ring)
    (by rw [rational_angle]; unfold v; field_simp; ring)
  have h₂ := weight_branch (θ := Real.pi-2*Real.arctan t) (t := t) hb
    (X := b^2+t^2) (Y := 1+b^4*t^2) (by positivity) (by positivity)
    (by rw [Real.cos_pi_sub,rational_angle]; unfold u; field_simp; ring)
    (by rw [Real.cos_pi_sub,rational_angle]; unfold v; field_simp; ring)
  calc
    originalIntegrand b t = b^5 *
        (angularWeight b (2*Real.arctan t)/(1+t^2) +
         angularWeight b (Real.pi-2*Real.arctan t)/(1+t^2)) := by
          rw [h₁,h₂]; unfold originalIntegrand; simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ = _ := by ring

private theorem continuous_weight {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    Continuous (angularWeight b) := by
  have hu₀ : 0 ≤ u b := div_nonneg (by linarith) (by positivity)
  have hv₀ : 0 ≤ v b := div_nonneg (by nlinarith [mul_nonneg hb.le (sub_nonneg.2 hb₁)]) (by positivity)
  have hu : u b < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hv : v b < 1 := (div_lt_one (by positivity)).2 (by nlinarith [sq_pos_of_pos hb])
  have hA (θ : ℝ) : 0 < 1+2*u b*Real.cos θ+(u b)^2 := by
    nlinarith [sq_pos_of_pos (sub_pos.2 hu), mul_nonneg hu₀ (show 0 ≤ 1+Real.cos θ by linarith [Real.neg_one_le_cos θ])]
  have hR (θ : ℝ) : 0 < 1-2*v b*Real.cos θ+(v b)^2 := by
    nlinarith [sq_pos_of_pos (sub_pos.2 hv), mul_nonneg hv₀ (sub_nonneg.2 (Real.cos_le_one θ))]
  unfold angularWeight
  apply Continuous.div continuous_const
  · fun_prop
  · intro θ
    exact mul_ne_zero (hA θ).ne' (Real.sqrt_pos.2 (hR θ)).ne'

private theorem fold_circle {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ x, g (2*Real.pi - x) = g x) :
    (∫ x in (0 : ℝ)..Real.pi/2, g x + g (Real.pi - x)) =
      (∫ x in (0 : ℝ)..2*Real.pi, g x)/2 := by
  have href (a b d : ℝ) := intervalIntegral.integral_comp_sub_left (f := g) (a := a) (b := b) d
  have h₁ : (∫ x in (0:ℝ)..Real.pi/2, g (Real.pi - x)) =
      ∫ x in Real.pi/2..Real.pi, g x := by
    convert href 0 (Real.pi/2) Real.pi using 2 <;> ring
  have h₂ : (∫ x in (0:ℝ)..Real.pi, g x) = ∫ x in Real.pi..2*Real.pi, g x := by
    have hh := href 0 Real.pi (2*Real.pi)
    simp_rw [h] at hh
    convert hh using 2 <;> ring
  have h₃ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 (Real.pi/2)) (hg.intervalIntegrable (Real.pi/2) Real.pi)
  have h₄ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable 0 Real.pi) (hg.intervalIntegrable Real.pi (2*Real.pi))
  have hgc : Continuous (fun x : ℝ => g (Real.pi - x)) := hg.comp (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_add (hg.intervalIntegrable (μ := volume) 0 (Real.pi/2))
    (hgc.intervalIntegrable _ _), h₁, h₃]
  linarith

/-- Exact angular representation of the integrand from mo-481060.R2, H4. -/
theorem angular_identity {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    12 / Real.pi * (∫ t in (0:ℝ)..1, originalIntegrand b t) =
    6 * b^5 * (1/(2*Real.pi) * (∫ θ in (0:ℝ)..2*Real.pi, angularWeight b θ)) := by
  let g := angularWeight b
  let a (t : ℝ) := 2*Real.arctan t
  let s (θ : ℝ) := g θ + g (Real.pi-θ)
  have hg : Continuous g := continuous_weight hb hb₁
  have hs : Continuous s := hg.add (hg.comp (continuous_const.sub continuous_id))
  have ha (t : ℝ) : HasDerivAt a (2/(1+t^2)) t := by
    simpa only [a, div_eq_mul_inv, one_mul] using (Real.hasDerivAt_arctan t).const_mul 2
  have hac : Continuous (fun t : ℝ => 2/(1+t^2)) :=
    continuous_const.div (by fun_prop) (fun _ => by positivity)
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (fun t _ => ha t) hac.continuousOn hs
  have a₀ : a 0 = 0 := by simp [a]
  have a₁ : a 1 = Real.pi/2 := by dsimp [a]; rw [Real.arctan_one]; ring
  rw [a₀, a₁] at hsub
  have hcircle := fold_circle hg (fun θ => by dsimp [g,angularWeight]; rw [Real.cos_two_pi_sub])
  have hi : (∫ t in (0:ℝ)..1, originalIntegrand b t) =
      b^5/2 * ((∫ θ in (0:ℝ)..2*Real.pi, angularWeight b θ)/2) := by
    calc
      _ = ∫ t in (0:ℝ)..1, b^5/2 * ((s ∘ a) t * (2/(1+t^2))) := by
        apply intervalIntegral.integral_congr
        intro t _
        rw [originalIntegrand_pullback hb t]
        change _ = b^5/2 * ((angularWeight b _ + angularWeight b _) * _)
        ring
      _ = b^5/2 * (∫ θ in (0:ℝ)..Real.pi/2, s θ) := by
        rw [intervalIntegral.integral_const_mul, hsub]
      _ = _ := congrArg (fun y => b^5/2 * y) hcircle
  rw [hi]
  ring

end

end MO481060.H4

namespace MO481060.H4
open StainedGlass Complex MeasureTheory
open scoped Real

theorem point_bound_of_series {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    (hs : ∀ t v : ℝ, 1/2 ≤ t → t ≤ 1 → 0 ≤ v → v < 1 →
      ∃ a : ℕ → ℝ, Summable (fun n => ‖v^n*a n‖) ∧
        ((∑' n, (v^n * a n)^2) - 1 ≤
          v^2*(1/2-t)^2 + v^4*(3/8-t*(1/2-t))^2 +
          v^6*(5/16-t*(3/8-t*(1/2-t)))^2 + v^8*(3/8-t*(1/2-t))^2/(1-v^2)) ∧
        ∀ z : ℂ, ‖z‖=1 → (1-(v:ℂ)*z)*
          ((1+((t*v:ℝ):ℂ)*z)*(∑' n : ℕ, ((v^n*a n:ℝ):ℂ)*z^n))^2=1) :
    (12/π)*(∫ t in (0:ℝ)..1, originalIntegrand b t) - 6*b^5 ≤ B b := by
  let t := (1+b^2)/(1+b)^2
  have ht : 1/2 ≤ t := by
    dsimp [t]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1-b)]
  have ht' : t ≤ 1 := by
    dsimp [t]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hv : 0 ≤ v b := by
    exact div_nonneg (by nlinarith) (by positivity)
  have hv' : v b < 1 := by
    unfold v
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have huv : t * v b = u b := by
    dsimp [t, u, v]
    field_simp
    ring
  obtain ⟨a, has, hab, point⟩ := hs t (v b) ht ht' hv hv'
  simp only [huv] at point
  have hpath (x : ℝ) :
      ‖∑' n : ℕ, ((v b ^ n * a n : ℝ) : ℂ) * cexp (x * I)^n‖^2 = angularWeight b x :=
    angular_norm (u := u b) (v := v b) (x := x) (point _ (Complex.norm_exp_ofReal_mul_I x))
  have hparse := angular_parseval (fun n : ℕ => v b ^ n * a n) has
  simp_rw [hpath] at hparse
  rw [angular_identity hb hb₁, hparse, ← mul_assoc (1/(2*π)) (2*π),
    one_div, inv_mul_cancel₀ (by positivity), one_mul]
  rw [← mul_sub_one]
  exact (mul_le_mul_of_nonneg_left hab (show 0 ≤ 6*b^5 by positivity)).trans
    (rational_majorant hb hb₁)
end MO481060.H4

open MeasureTheory

namespace MO481060.H4

/-- Integrate the pointwise angular error estimate to obtain the exact H4 target. -/
theorem h4_of_pointwise_majorant
    (h : ∀ b : ℝ, 0 < b → b ≤ 1 →
      12 / Real.pi * (∫ t in (0:ℝ)..1, originalIntegrand b t) - 6 * b^5 ≤ B b) :
    12 / Real.pi * (∫ b in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
      b^5 * (1+b)^2 * (1+b^2) * Real.sqrt (1+t^2) / 8 *
        (1 / ((1+b^2*t^2) * Real.sqrt (b^4+t^2)) +
         1 / ((b^2+t^2) * Real.sqrt (1+b^4*t^2)))) - 1 ≤ 2583/1000000 := by
  let F (b : ℝ) := ∫ t in (0:ℝ)..1, originalIntegrand b t
  change 12 / Real.pi * (∫ b in (0:ℝ)..1, F b) - 1 ≤ _
  by_cases hf : IntervalIntegrable F volume 0 1
  · have hp : Continuous (fun b : ℝ => 6 * b^5) := by fun_prop
    have hfi : IntervalIntegrable (fun b => 12 / Real.pi * F b) volume 0 1 :=
      hf.const_mul _
    have hpi := hp.intervalIntegrable (μ := volume) 0 1
    have he := integral_le_exact (hfi.sub hpi)
      (fun b hb => h b hb.1 hb.2)
    change (∫ b in (0:ℝ)..1, 12 / Real.pi * F b - 6*b^5) ≤ _ at he
    rw [intervalIntegral.integral_sub hfi hpi, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow] at he
    norm_num at he
    linarith
  · rw [intervalIntegral.integral_undef hf]
    norm_num

end MO481060.H4

theorem OMA.solution : OMA.R_mo_481060_R2.H4 := by
  apply MO481060.H4.h4_of_pointwise_majorant
  intro b hb hb'
  apply MO481060.H4.point_bound_of_series hb hb'
  intro t v ht ht' hv hv'
  obtain ⟨a, _, _, _, _, hs, hsum, hf⟩ :=
    MO481060.AngularSeries.angular_series_certificate hv hv' ht ht'
  refine ⟨a, hs, ?_, hf⟩
  rw [show (3:ℝ)/8 - t*(1/2-t) = 3/8 + t*(t-1/2) by ring]
  exact hsum
