import OMAReductions.R_Green93_green_93_variants_bskk_large_R2
import Mathlib

/-!
Proof of Green93.green_93.variants.bskk_large.R2.H1 via an N-independent bound for Q < 210
and block-splitting from N in [35, 69] for Q = 210, verified by integer Taylor certificates.
-/

namespace OMA.P_Green93_green_93_variants_bskk_large_R2_H1

noncomputable def ζ : ℂ := Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ))

noncomputable def term (N m : ℕ) : ℝ :=
  ‖(∑ j ∈ Finset.range N, (ζ ^ m) ^ j) / (N : ℂ)‖

noncomputable def sumTerm (N Q R l : ℕ) : ℝ :=
  ∑ k ∈ Finset.range Q, term N (k * R + l * Q)

def fold (x : ℕ) : ℕ :=
  let r := x % 210
  if r ≤ 105 then r else 210 - r

private lemma fold_le_105 (x : ℕ) : fold x ≤ 105 := by
  unfold fold
  dsimp
  split_ifs <;> omega

private lemma fold_pos (x : ℕ) (hx : x % 210 ≠ 0) : 1 ≤ fold x := by
  unfold fold
  dsimp
  split_ifs <;> omega

private lemma norm_ζ : ‖ζ‖ = 1 := by
  unfold ζ
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.I_re, Complex.I_im]

private lemma norm_ζ_pow (k : ℕ) : ‖ζ ^ k‖ = 1 := by
  rw [norm_pow, norm_ζ, one_pow]

private lemma term_le_one (N m : ℕ) (hN : 0 < N) : term N m ≤ 1 := by
  unfold term
  rw [norm_div, Complex.norm_natCast]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_le_one hNpos]
  calc
    ‖∑ j ∈ Finset.range N, (ζ ^ m) ^ j‖
      ≤ ∑ j ∈ Finset.range N, ‖(ζ ^ m) ^ j‖ := norm_sum_le _ _
    _ = ∑ _j ∈ Finset.range N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_pow, norm_ζ_pow, one_pow]
    _ = (N : ℝ) := by simp

private lemma term_add_le (A B m : ℕ) (hA : 0 < A) (hB : 0 < B) :
    ((A + B : ℕ) : ℝ) * term (A + B) m ≤ (A : ℝ) * term A m + (B : ℝ) * term B m := by
  have hterm : ∀ n : ℕ, 0 < n → (n : ℝ) * term n m = ‖∑ j ∈ Finset.range n, (ζ ^ m) ^ j‖ := by
    intro n hn
    unfold term
    rw [norm_div, Complex.norm_natCast]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0]
  rw [hterm (A + B) (Nat.add_pos_left hA B), hterm A hA, hterm B hB]
  rw [Finset.sum_range_add]
  have hshift :
      ∑ j ∈ Finset.range B, (ζ ^ m) ^ (A + j) =
        (ζ ^ m) ^ A * ∑ j ∈ Finset.range B, (ζ ^ m) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
  rw [hshift]
  calc
    ‖(∑ j ∈ Finset.range A, (ζ ^ m) ^ j) +
        (ζ ^ m) ^ A * ∑ j ∈ Finset.range B, (ζ ^ m) ^ j‖
      ≤ ‖∑ j ∈ Finset.range A, (ζ ^ m) ^ j‖ +
          ‖(ζ ^ m) ^ A * ∑ j ∈ Finset.range B, (ζ ^ m) ^ j‖ := norm_add_le _ _
    _ = ‖∑ j ∈ Finset.range A, (ζ ^ m) ^ j‖ +
          ‖∑ j ∈ Finset.range B, (ζ ^ m) ^ j‖ := by
        rw [norm_mul, norm_pow, norm_ζ_pow, one_pow, one_mul]

private lemma sumTerm_of_block_split (Q R l : ℕ) (hQ : 0 < Q) (C : ℝ)
    (hbase : ∀ N, 35 ≤ N → N ≤ 69 → sumTerm N Q R l / Real.sqrt Q ≤ C) :
    ∀ N, 35 ≤ N → sumTerm N Q R l / Real.sqrt Q ≤ C := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN35
    by_cases hN69 : N ≤ 69
    · exact hbase N hN35 hN69
    · have hN70 : 70 ≤ N := by omega
      set B := N - 35
      have hB35 : 35 ≤ B := by omega
      have hBN : B < N := by omega
      have hAB : 35 + B = N := by omega
      have hihB : sumTerm B Q R l / Real.sqrt Q ≤ C := ih B hBN hB35
      have hbase35 : sumTerm 35 Q R l / Real.sqrt Q ≤ C := hbase 35 (by omega) (by omega)
      have hsum :
          ((35 + B : ℕ) : ℝ) * sumTerm (35 + B) Q R l ≤
            (35 : ℝ) * sumTerm 35 Q R l + (B : ℝ) * sumTerm B Q R l := by
        unfold sumTerm
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        exact term_add_le 35 B (k * R + l * Q) (by omega) (by omega)
      have hsqrt : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hQ)
      have hdiv :
          ((35 + B : ℕ) : ℝ) * (sumTerm (35 + B) Q R l / Real.sqrt Q) ≤
            (35 : ℝ) * (sumTerm 35 Q R l / Real.sqrt Q) +
              (B : ℝ) * (sumTerm B Q R l / Real.sqrt Q) := by
        have h1 := div_le_div_of_nonneg_right hsum hsqrt.le
        simpa [mul_div_assoc, add_div] using h1
      have hbound :
          (35 : ℝ) * (sumTerm 35 Q R l / Real.sqrt Q) +
              (B : ℝ) * (sumTerm B Q R l / Real.sqrt Q) ≤
            (35 : ℝ) * C + (B : ℝ) * C := by
        have h1 : (35 : ℝ) * (sumTerm 35 Q R l / Real.sqrt Q) ≤ (35 : ℝ) * C :=
          mul_le_mul_of_nonneg_left hbase35 (by positivity)
        have h2 : (B : ℝ) * (sumTerm B Q R l / Real.sqrt Q) ≤ (B : ℝ) * C :=
          mul_le_mul_of_nonneg_left hihB (by positivity)
        linarith
      have hNpos : (0 : ℝ) < ((35 + B : ℕ) : ℝ) := by positivity
      have hcomb :
          ((35 + B : ℕ) : ℝ) * (sumTerm (35 + B) Q R l / Real.sqrt Q) ≤
            ((35 + B : ℕ) : ℝ) * C := by
        calc
          ((35 + B : ℕ) : ℝ) * (sumTerm (35 + B) Q R l / Real.sqrt Q)
            ≤ (35 : ℝ) * C + (B : ℝ) * C := le_trans hdiv hbound
          _ = ((35 + B : ℕ) : ℝ) * C := by push_cast; ring
      have hres := le_of_mul_le_mul_left hcomb hNpos
      simpa [hAB] using hres

private lemma norm_exp_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hmul : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  rw [hmul, Complex.exp_mul_I]
  have hre : ((Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have him : ((Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) - 1).im = Real.sin θ := by
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hsq : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [hcos] at hsc ⊢
    nlinarith [sq_abs (Real.sin (θ / 2))]
  rw [hsq, Real.sqrt_sq (by positivity)]

private lemma abs_sin_add_nat_mul_pi (y : ℝ) (n : ℕ) :
    |Real.sin (y + (n : ℝ) * Real.pi)| = |Real.sin y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : y + ((n + 1 : ℕ) : ℝ) * Real.pi = (y + (n : ℝ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [h, Real.sin_add_pi, abs_neg, ih]

private lemma abs_sin_pi_mul_div_210 (x : ℕ) :
    |Real.sin (Real.pi * (x : ℝ) / 210)| = Real.sin (Real.pi * (fold x : ℝ) / 210) := by
  have hx : x = x % 210 + 210 * (x / 210) := by omega
  have harg :
      Real.pi * (x : ℝ) / 210 =
        Real.pi * ((x % 210 : ℕ) : ℝ) / 210 + ((x / 210 : ℕ) : ℝ) * Real.pi := by
    conv_lhs => rw [hx]
    push_cast
    ring
  rw [harg, abs_sin_add_nat_mul_pi]
  unfold fold
  dsimp
  split_ifs with hle
  · have h0 : 0 ≤ Real.pi * ((x % 210 : ℕ) : ℝ) / 210 := by positivity
    have hpi : Real.pi * ((x % 210 : ℕ) : ℝ) / 210 ≤ Real.pi := by
      have hr : ((x % 210 : ℕ) : ℝ) ≤ 105 := by exact_mod_cast hle
      nlinarith [Real.pi_pos]
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi)
  · have hlt : x % 210 ≤ 210 := (Nat.mod_lt x (by omega)).le
    have hsub :
        Real.pi * ((x % 210 : ℕ) : ℝ) / 210 =
          Real.pi - Real.pi * ((210 - x % 210 : ℕ) : ℝ) / 210 := by
      have hcast : ((210 - x % 210 : ℕ) : ℝ) = 210 - ((x % 210 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hlt]
        norm_num
      rw [hcast]
      ring
    rw [hsub, Real.sin_pi_sub]
    have h0 : 0 ≤ Real.pi * ((210 - x % 210 : ℕ) : ℝ) / 210 := by positivity
    have hpi : Real.pi * ((210 - x % 210 : ℕ) : ℝ) / 210 ≤ Real.pi := by
      have hr : ((210 - x % 210 : ℕ) : ℝ) ≤ 210 := by exact_mod_cast (by omega : 210 - x % 210 ≤ 210)
      nlinarith [Real.pi_pos]
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi)

private lemma ζ_pow (k : ℕ) :
    ζ ^ k = Complex.exp (Complex.I * ((Real.pi * (k : ℝ) / 105 : ℝ) : ℂ)) := by
  unfold ζ
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma norm_ζ_pow_sub_one (k : ℕ) :
    ‖ζ ^ k - 1‖ = 2 * Real.sin (Real.pi * (fold k : ℝ) / 210) := by
  rw [ζ_pow k, norm_exp_I_mul_sub_one]
  have hdiv : Real.pi * (k : ℝ) / 105 / 2 = Real.pi * (k : ℝ) / 210 := by ring
  rw [hdiv, abs_sin_pi_mul_div_210]

private lemma sin_pi_fold_pos (m : ℕ) (hm : m % 210 ≠ 0) :
    0 < Real.sin (Real.pi * (fold m : ℝ) / 210) := by
  have h1 : 1 ≤ fold m := fold_pos m hm
  have h2 : fold m ≤ 105 := fold_le_105 m
  have hpos : 0 < Real.pi * (fold m : ℝ) / 210 := by
    have hf : (0 : ℝ) < fold m := by exact_mod_cast h1
    positivity
  have hlt : Real.pi * (fold m : ℝ) / 210 < Real.pi := by
    have hf : (fold m : ℝ) ≤ 105 := by exact_mod_cast h2
    nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi hpos hlt

private lemma term_eq_sin_div (N m : ℕ) (hN : 0 < N) (hm : m % 210 ≠ 0) :
    term N m =
      Real.sin (Real.pi * (fold (m * N) : ℝ) / 210) /
        ((N : ℝ) * Real.sin (Real.pi * (fold m : ℝ) / 210)) := by
  have hsin : 0 < Real.sin (Real.pi * (fold m : ℝ) / 210) := sin_pi_fold_pos m hm
  have hne : ζ ^ m ≠ 1 := by
    intro heq
    have hnorm : ‖ζ ^ m - 1‖ = 0 := by rw [heq, sub_self, norm_zero]
    rw [norm_ζ_pow_sub_one] at hnorm
    linarith
  unfold term
  rw [geom_sum_eq hne N, ← pow_mul]
  rw [norm_div, norm_div, Complex.norm_natCast, norm_ζ_pow_sub_one (m * N), norm_ζ_pow_sub_one m]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsin0 : Real.sin (Real.pi * (fold m : ℝ) / 210) ≠ 0 := hsin.ne'
  field_simp [hN0, hsin0]

private lemma term_le_inv_sin (N m : ℕ) (hN : 35 ≤ N) (hm : m % 210 ≠ 0) :
    term N m ≤ 1 / (35 * Real.sin (Real.pi * (fold m : ℝ) / 210)) := by
  rw [term_eq_sin_div N m (by omega) hm]
  have hsin : 0 < Real.sin (Real.pi * (fold m : ℝ) / 210) := sin_pi_fold_pos m hm
  have hnum : Real.sin (Real.pi * (fold (m * N) : ℝ) / 210) ≤ 1 := Real.sin_le_one _
  have hden1 : 0 < 35 * Real.sin (Real.pi * (fold m : ℝ) / 210) := by positivity
  have hden2 : 35 * Real.sin (Real.pi * (fold m : ℝ) / 210) ≤
      (N : ℝ) * Real.sin (Real.pi * (fold m : ℝ) / 210) := by
    have hNreal : (35 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact mul_le_mul_of_nonneg_right hNreal hsin.le
  calc
    Real.sin (Real.pi * (fold (m * N) : ℝ) / 210) /
        ((N : ℝ) * Real.sin (Real.pi * (fold m : ℝ) / 210))
      ≤ 1 / ((N : ℝ) * Real.sin (Real.pi * (fold m : ℝ) / 210)) := by
        exact div_le_div_of_nonneg_right hnum (le_trans hden1.le hden2)
    _ ≤ 1 / (35 * Real.sin (Real.pi * (fold m : ℝ) / 210)) := by
        exact div_le_div_of_nonneg_left (by norm_num) hden1 hden2

private lemma div_sqrt_le_of_sq {S : ℝ} {Q M : ℕ} (hS : 0 ≤ S) (hQ : 0 < Q) (hM : 0 < M)
    (hsq : (200 * S) ^ 2 ≤ (199 : ℝ) ^ 2 * Q * (M : ℝ) ^ 2) :
    (S / (M : ℝ)) / Real.sqrt Q ≤ 199 / 200 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hQpos : (0 : ℝ) < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hQ)
  have hden : 0 < (M : ℝ) * Real.sqrt (Q : ℝ) := mul_pos hMpos hQpos
  rw [div_div, div_le_div_iff₀ hden (by norm_num)]
  have hbound : 200 * S ≤ 199 * ((M : ℝ) * Real.sqrt (Q : ℝ)) := by
    have hsq' : (200 * S) ^ 2 ≤ (199 * ((M : ℝ) * Real.sqrt (Q : ℝ))) ^ 2 := by
      have hqsq : Real.sqrt (Q : ℝ) ^ 2 = (Q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg Q)
      calc
        (200 * S) ^ 2 ≤ (199 : ℝ) ^ 2 * (Q : ℝ) * (M : ℝ) ^ 2 := hsq
        _ = (199 : ℝ) ^ 2 * (M : ℝ) ^ 2 * Real.sqrt (Q : ℝ) ^ 2 := by rw [hqsq]; ring
        _ = (199 * ((M : ℝ) * Real.sqrt (Q : ℝ))) ^ 2 := by ring
    by_contra hlt
    have hlt' : 199 * ((M : ℝ) * Real.sqrt (Q : ℝ)) < 200 * S := lt_of_not_ge hlt
    have h1 : 0 ≤ 199 * ((M : ℝ) * Real.sqrt (Q : ℝ)) := by positivity
    nlinarith
  linarith

private lemma nonneg_of_deriv_nonneg {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf0 : 0 ≤ f 0) (hf' : ∀ x : ℝ, 0 ≤ x → 0 ≤ deriv f x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact hf.continuous.continuousOn
    · exact hf.differentiableOn
    · intro y hy
      exact hf' y (interior_subset hy)
  have hle : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  linarith

private lemma cos_ge_poly2 (x : ℝ) (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hf : Differentiable ℝ f := by fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt f (-Real.sin t + t) t := by
    intro t
    have h1 := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (0 - (↑(2 : ℕ) * t ^ (2 - 1)) / 2) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
    have h3 : HasDerivAt f (-Real.sin t - (0 - (↑(2 : ℕ) * t ^ (2 - 1)) / 2)) t := h1.sub h2
    rwa [show (-Real.sin t + t : ℝ) = -Real.sin t - (0 - (↑(2 : ℕ) * t ^ (2 - 1)) / 2) by
      norm_num]
  have hpos : 0 ≤ f x := by
    apply nonneg_of_deriv_nonneg hf
    · simp [f]
    · intro t ht
      rw [(hderiv t).deriv]
      linarith [Real.sin_le ht]
    · exact hx
  dsimp [f] at hpos
  linarith

private lemma sin_ge_poly3 (x : ℝ) (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hf : Differentiable ℝ f := by fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := by
    intro t
    have h1 := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - (↑(3 : ℕ) * t ^ (3 - 1)) / 6) t :=
      (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)
    have h3 : HasDerivAt f (Real.cos t - (1 - (↑(3 : ℕ) * t ^ (3 - 1)) / 6)) t := h1.sub h2
    rwa [show Real.cos t - (1 - t ^ 2 / 2) = Real.cos t - (1 - (↑(3 : ℕ) * t ^ (3 - 1)) / 6) by
      norm_num; ring]
  have hpos : 0 ≤ f x := by
    apply nonneg_of_deriv_nonneg hf
    · simp [f]
    · intro t ht
      rw [(hderiv t).deriv]
      linarith [cos_ge_poly2 t ht]
    · exact hx
  dsimp [f] at hpos
  linarith

private lemma cos_le_poly4 (x : ℝ) (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hf : Differentiable ℝ f := by fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
    intro t
    have h1 := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24)
        (0 - (↑(2 : ℕ) * t ^ (2 - 1)) / 2 + (↑(4 : ℕ) * t ^ (4 - 1)) / 24) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)
    have h3 : HasDerivAt f
        ((0 - (↑(2 : ℕ) * t ^ (2 - 1)) / 2 + (↑(4 : ℕ) * t ^ (4 - 1)) / 24) - -Real.sin t) t :=
      h2.sub h1
    rwa [show Real.sin t - (t - t ^ 3 / 6) =
        (0 - (↑(2 : ℕ) * t ^ (2 - 1)) / 2 + (↑(4 : ℕ) * t ^ (4 - 1)) / 24) - -Real.sin t by
      norm_num; ring]
  have hpos : 0 ≤ f x := by
    apply nonneg_of_deriv_nonneg hf
    · simp [f]
    · intro t ht
      rw [(hderiv t).deriv]
      linarith [sin_ge_poly3 t ht]
    · exact hx
  dsimp [f] at hpos
  linarith

private lemma sin_le_poly5 (x : ℝ) (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hf : Differentiable ℝ f := by fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt f ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
    intro t
    have h1 := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120)
        (1 - (↑(3 : ℕ) * t ^ (3 - 1)) / 6 + (↑(5 : ℕ) * t ^ (5 - 1)) / 120) t :=
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)
    have h3 : HasDerivAt f
        ((1 - (↑(3 : ℕ) * t ^ (3 - 1)) / 6 + (↑(5 : ℕ) * t ^ (5 - 1)) / 120) - Real.cos t) t :=
      h2.sub h1
    rwa [show (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t =
        (1 - (↑(3 : ℕ) * t ^ (3 - 1)) / 6 + (↑(5 : ℕ) * t ^ (5 - 1)) / 120) - Real.cos t by
      norm_num; ring]
  have hpos : 0 ≤ f x := by
    apply nonneg_of_deriv_nonneg hf
    · simp [f]
    · intro t ht
      rw [(hderiv t).deriv]
      linarith [cos_le_poly4 t ht]
    · exact hx
  dsimp [f] at hpos
  linarith

private lemma cos_ge_poly6 (x : ℝ) (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hf : Differentiable ℝ f := by fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt f ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := by
    intro t
    have h1 := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720)
        (0 - (↑(2 : ℕ) * t ^ (2 - 1)) / 2 + (↑(4 : ℕ) * t ^ (4 - 1)) / 24 -
          (↑(6 : ℕ) * t ^ (6 - 1)) / 720) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)
    have h3 : HasDerivAt f
        (-Real.sin t - (0 - (↑(2 : ℕ) * t ^ (2 - 1)) / 2 + (↑(4 : ℕ) * t ^ (4 - 1)) / 24 -
          (↑(6 : ℕ) * t ^ (6 - 1)) / 720)) t :=
      h1.sub h2
    rwa [show (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t =
        -Real.sin t - (0 - (↑(2 : ℕ) * t ^ (2 - 1)) / 2 + (↑(4 : ℕ) * t ^ (4 - 1)) / 24 -
          (↑(6 : ℕ) * t ^ (6 - 1)) / 720) by
      norm_num; ring]
  have hpos : 0 ≤ f x := by
    apply nonneg_of_deriv_nonneg hf
    · simp [f]
    · intro t ht
      rw [(hderiv t).deriv]
      linarith [sin_le_poly5 t ht]
    · exact hx
  dsimp [f] at hpos
  linarith

private lemma sin_ge_poly7 (x : ℝ) (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
  have hf : Differentiable ℝ f := by fun_prop
  have hderiv : ∀ t : ℝ,
      HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t := by
    intro t
    have h1 := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040)
        (1 - (↑(3 : ℕ) * t ^ (3 - 1)) / 6 + (↑(5 : ℕ) * t ^ (5 - 1)) / 120 -
          (↑(7 : ℕ) * t ^ (7 - 1)) / 5040) t :=
      (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)
    have h3 : HasDerivAt f
        (Real.cos t - (1 - (↑(3 : ℕ) * t ^ (3 - 1)) / 6 + (↑(5 : ℕ) * t ^ (5 - 1)) / 120 -
          (↑(7 : ℕ) * t ^ (7 - 1)) / 5040)) t :=
      h1.sub h2
    rwa [show Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) =
        Real.cos t - (1 - (↑(3 : ℕ) * t ^ (3 - 1)) / 6 + (↑(5 : ℕ) * t ^ (5 - 1)) / 120 -
          (↑(7 : ℕ) * t ^ (7 - 1)) / 5040) by
      norm_num; ring]
  have hpos : 0 ≤ f x := by
    apply nonneg_of_deriv_nonneg hf
    · simp [f]
    · intro t ht
      rw [(hderiv t).deriv]
      linarith [cos_ge_poly6 t ht]
    · exact hx
  dsimp [f] at hpos
  linarith

private lemma pi_gt_314159 : (314159 : ℝ) / 100000 < Real.pi := by
  linarith [Real.pi_gt_d6]

private lemma pi_lt_314160 : Real.pi < (314160 : ℝ) / 100000 := by
  linarith [Real.pi_lt_d6]

def sinLo (t : ℕ) : ℕ :=
  if t < 64 then (if t < 32 then (if t < 16 then (if t < 8 then (if t < 4 then (if t < 2 then (if t < 1 then 0 else 149) else (if t < 3 then 299 else 448)) else (if t < 6 then (if t < 5 then 598 else 747) else (if t < 7 then 896 else 1045))) else (if t < 12 then (if t < 10 then (if t < 9 then 1193 else 1342) else (if t < 11 then 1490 else 1638)) else (if t < 14 then (if t < 13 then 1785 else 1932) else (if t < 15 then 2079 else 2225)))) else (if t < 24 then (if t < 20 then (if t < 18 then (if t < 17 then 2370 else 2515) else (if t < 19 then 2660 else 2804)) else (if t < 22 then (if t < 21 then 2947 else 3090) else (if t < 23 then 3232 else 3373))) else (if t < 28 then (if t < 26 then (if t < 25 then 3513 else 3653) else (if t < 27 then 3792 else 3930)) else (if t < 30 then (if t < 29 then 4067 else 4203) else (if t < 31 then 4338 else 4473))))) else (if t < 48 then (if t < 40 then (if t < 36 then (if t < 34 then (if t < 33 then 4606 else 4738) else (if t < 35 then 4869 else 4999)) else (if t < 38 then (if t < 37 then 5128 else 5256) else (if t < 39 then 5383 else 5508))) else (if t < 44 then (if t < 42 then (if t < 41 then 5633 else 5756) else (if t < 43 then 5877 else 5998)) else (if t < 46 then (if t < 45 then 6117 else 6234) else (if t < 47 then 6351 else 6465)))) else (if t < 56 then (if t < 52 then (if t < 50 then (if t < 49 then 6579 else 6691) else (if t < 51 then 6801 else 6910)) else (if t < 54 then (if t < 53 then 7017 else 7123) else (if t < 55 then 7227 else 7330))) else (if t < 60 then (if t < 58 then (if t < 57 then 7431 else 7530) else (if t < 59 then 7628 else 7724)) else (if t < 62 then (if t < 61 then 7818 else 7910) else (if t < 63 then 8001 else 8090)))))) else (if t < 96 then (if t < 80 then (if t < 72 then (if t < 68 then (if t < 66 then (if t < 65 then 8177 else 8262) else (if t < 67 then 8345 else 8427)) else (if t < 70 then (if t < 69 then 8506 else 8584) else (if t < 71 then 8660 else 8734))) else (if t < 76 then (if t < 74 then (if t < 73 then 8805 else 8875) else (if t < 75 then 8943 else 9009)) else (if t < 78 then (if t < 77 then 9073 else 9135) else (if t < 79 then 9195 else 9252)))) else (if t < 88 then (if t < 84 then (if t < 82 then (if t < 81 then 9308 else 9362) else (if t < 83 then 9413 else 9463)) else (if t < 86 then (if t < 85 then 9510 else 9555) else (if t < 87 then 9598 else 9639))) else (if t < 92 then (if t < 90 then (if t < 89 then 9678 else 9714) else (if t < 91 then 9748 else 9781)) else (if t < 94 then (if t < 93 then 9811 else 9838) else (if t < 95 then 9864 else 9887))))) else (if t < 112 then (if t < 104 then (if t < 100 then (if t < 98 then (if t < 97 then 9908 else 9927) else (if t < 99 then 9944 else 9958)) else (if t < 102 then (if t < 101 then 9971 else 9980) else (if t < 103 then 9988 else 9994))) else (if t < 108 then (if t < 106 then (if t < 105 then 9997 else 10000) else 0) else 0)) else 0))

def sinHi (t : ℕ) : ℕ :=
  if t < 64 then (if t < 32 then (if t < 16 then (if t < 8 then (if t < 4 then (if t < 2 then (if t < 1 then 0 else 150) else (if t < 3 then 300 else 449)) else (if t < 6 then (if t < 5 then 599 else 748) else (if t < 7 then 897 else 1046))) else (if t < 12 then (if t < 10 then (if t < 9 then 1194 else 1343) else (if t < 11 then 1491 else 1639)) else (if t < 14 then (if t < 13 then 1786 else 1933) else (if t < 15 then 2080 else 2226)))) else (if t < 24 then (if t < 20 then (if t < 18 then (if t < 17 then 2371 else 2516) else (if t < 19 then 2661 else 2805)) else (if t < 22 then (if t < 21 then 2948 else 3091) else (if t < 23 then 3233 else 3374))) else (if t < 28 then (if t < 26 then (if t < 25 then 3514 else 3654) else (if t < 27 then 3793 else 3931)) else (if t < 30 then (if t < 29 then 4068 else 4204) else (if t < 31 then 4339 else 4474))))) else (if t < 48 then (if t < 40 then (if t < 36 then (if t < 34 then (if t < 33 then 4607 else 4739) else (if t < 35 then 4870 else 5001)) else (if t < 38 then (if t < 37 then 5130 else 5257) else (if t < 39 then 5384 else 5510))) else (if t < 44 then (if t < 42 then (if t < 41 then 5634 else 5757) else (if t < 43 then 5878 else 5999)) else (if t < 46 then (if t < 45 then 6118 else 6236) else (if t < 47 then 6352 else 6467)))) else (if t < 56 then (if t < 52 then (if t < 50 then (if t < 49 then 6580 else 6692) else (if t < 51 then 6802 else 6911)) else (if t < 54 then (if t < 53 then 7019 else 7125) else (if t < 55 then 7229 else 7332))) else (if t < 60 then (if t < 58 then (if t < 57 then 7433 else 7532) else (if t < 59 then 7630 else 7726)) else (if t < 62 then (if t < 61 then 7820 else 7912) else (if t < 63 then 8003 else 8092)))))) else (if t < 96 then (if t < 80 then (if t < 72 then (if t < 68 then (if t < 66 then (if t < 65 then 8179 else 8265) else (if t < 67 then 8348 else 8430)) else (if t < 70 then (if t < 69 then 8510 else 8587) else (if t < 71 then 8663 else 8738))) else (if t < 76 then (if t < 74 then (if t < 73 then 8810 else 8880) else (if t < 75 then 8948 else 9015)) else (if t < 78 then (if t < 77 then 9079 else 9141) else (if t < 79 then 9202 else 9260)))) else (if t < 88 then (if t < 84 then (if t < 82 then (if t < 81 then 9316 else 9370) else (if t < 83 then 9422 else 9473)) else (if t < 86 then (if t < 85 then 9521 else 9567) else (if t < 87 then 9611 else 9652))) else (if t < 92 then (if t < 90 then (if t < 89 then 9692 else 9730) else (if t < 91 then 9765 else 9799)) else (if t < 94 then (if t < 93 then 9830 else 9859) else (if t < 95 then 9886 else 9911))))) else (if t < 104 then (if t < 100 then (if t < 98 then (if t < 97 then 9934 else 9955) else (if t < 99 then 9974 else 9990)) else (if t < 102 then (if t < 101 then 10000 else 10000) else (if t < 103 then 10000 else 10000))) else (if t < 105 then 10000 else 10000)))

def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

def coarseTerm (r : ℕ) : ℕ :=
  if r % 210 = 0 then 10000 else min 10000 (cdiv 100000000 (35 * sinLo (fold r)))

def exactTerm (N r : ℕ) : ℕ :=
  if r % 210 = 0 then 10000 else min 10000 (cdiv (10000 * sinHi (fold (r * N))) (N * sinLo (fold r)))

def coarseSum (Q R l : ℕ) : ℕ :=
  ((List.range Q).map (fun k => coarseTerm (k * R + l * Q))).sum

def exact210Sum (N : ℕ) : ℕ :=
  ((List.range 210).map (fun k => exactTerm N k)).sum

private lemma list_map_range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.range_succ, Finset.sum_range_succ, ih]

private lemma div_le_cdiv (a b : ℕ) (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  norm_cast
  unfold cdiv
  have h1 : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 := Nat.div_add_mod (a + b - 1) b
  have h2 : (a + b - 1) % b < b := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at h1
  omega

private def allPow2 (P : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => P lo
  | d + 1 => allPow2 P lo d && allPow2 P (lo + 2 ^ d) d

private lemma allPow2_spec (P : ℕ → Bool) :
    ∀ d lo, allPow2 P lo d = true → ∀ i < 2 ^ d, P (lo + i) = true
  | 0, lo, h, i, hi => by
    have : i = 0 := by omega
    subst this
    simpa [allPow2] using h
  | d + 1, lo, h, i, hi => by
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hlt : i < 2 ^ d
    · exact allPow2_spec P d lo h.1 i hlt
    · have hge : 2 ^ d ≤ i := Nat.le_of_not_lt hlt
      have hsub : i - 2 ^ d < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega
      have heq : lo + i = (lo + 2 ^ d) + (i - 2 ^ d) := by omega
      rw [heq]
      exact allPow2_spec P d (lo + 2 ^ d) h.2 (i - 2 ^ d) hsub

private def sumPow2 (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => f lo
  | d + 1 => sumPow2 f lo d + sumPow2 f (lo + 2 ^ d) d

private lemma sumPow2_eq_sum (f : ℕ → ℕ) :
    ∀ d lo, sumPow2 f lo d = ∑ i ∈ Finset.range (2 ^ d), f (lo + i)
  | 0, lo => by simp [sumPow2]
  | d + 1, lo => by
    have ih1 := sumPow2_eq_sum f d lo
    have ih2 := sumPow2_eq_sum f d (lo + 2 ^ d)
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [sumPow2, ih1, ih2, hpow, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring_nf

private lemma sum_range_eq_sumPow2 (f : ℕ → ℕ) (n d : ℕ) (hn : n ≤ 2 ^ d) :
    ∑ k ∈ Finset.range n, f k = sumPow2 (fun k => if k < n then f k else 0) 0 d := by
  rw [sumPow2_eq_sum]
  symm
  simp only [Nat.zero_add]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (2 ^ d)).filter (fun k => k < n) = Finset.range n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]

private lemma sinLo_pos_all : ∀ t : Fin 105, 0 < sinLo (t.val + 1) := by
  have h : allPow2 (fun t => decide (t ≥ 105 ∨ 0 < sinLo (t + 1))) 0 7 = true := by decide
  intro t
  have ht := allPow2_spec _ 7 0 h t.val (by omega)
  simp only [Nat.zero_add, decide_eq_true_eq] at ht
  omega

private lemma sinLo_poly_all :
    ∀ t : Fin 104,
      let x := 314159 * (t.val + 1)
      let B : ℕ := 21000000
      sinLo (t.val + 1) * (5040 * B ^ 7) + 10000 * (840 * x ^ 3 * B ^ 4 + x ^ 7) ≤
        10000 * (5040 * x * B ^ 6 + 42 * x ^ 5 * B ^ 2) := by
  have h : allPow2 (fun t => decide (t ≥ 104 ∨
      let x := 314159 * (t + 1)
      let B : ℕ := 21000000
      sinLo (t + 1) * (5040 * B ^ 7) + 10000 * (840 * x ^ 3 * B ^ 4 + x ^ 7) ≤
        10000 * (5040 * x * B ^ 6 + 42 * x ^ 5 * B ^ 2))) 0 7 = true := by decide
  intro t
  have ht := allPow2_spec _ 7 0 h t.val (by omega)
  simp only [Nat.zero_add, decide_eq_true_eq] at ht
  rcases ht with hge | hle
  · omega
  · exact hle

private lemma sinHi_poly_all :
    ∀ t : Fin 104,
      let x := 314160 * (t.val + 1)
      let B : ℕ := 21000000
      sinHi (t.val + 1) = 10000 ∨
        10000 * (120 * x * B ^ 4 + x ^ 5) ≤
          sinHi (t.val + 1) * (120 * B ^ 5) + 10000 * (20 * x ^ 3 * B ^ 2) := by
  have h : allPow2 (fun t => decide (t ≥ 104 ∨
      let x := 314160 * (t + 1)
      let B : ℕ := 21000000
      sinHi (t + 1) = 10000 ∨
        10000 * (120 * x * B ^ 4 + x ^ 5) ≤
          sinHi (t + 1) * (120 * B ^ 5) + 10000 * (20 * x ^ 3 * B ^ 2))) 0 7 = true := by decide
  intro t
  have ht := allPow2_spec _ 7 0 h t.val (by omega)
  simp only [Nat.zero_add, decide_eq_true_eq] at ht
  rcases ht with hge | hok
  · omega
  · exact hok

private lemma coarse_check_Q (Q : ℕ) (hQ : Q ≤ 128) (hR : 210 / Q ≤ 128)
    (h : allPow2 (fun l => decide (l ≥ 210 / Q ∨
      (200 * sumPow2 (fun k => if k < Q then coarseTerm (k * (210 / Q) + l * Q) else 0) 0 7) ^ 2 ≤
        199 ^ 2 * Q * 10000 ^ 2)) 0 7 = true) :
    ∀ l ∈ List.range (210 / Q), (200 * coarseSum Q (210 / Q) l) ^ 2 ≤ 199 ^ 2 * Q * 10000 ^ 2 := by
  intro l hl
  rw [List.mem_range] at hl
  have hsum : coarseSum Q (210 / Q) l =
      sumPow2 (fun k => if k < Q then coarseTerm (k * (210 / Q) + l * Q) else 0) 0 7 := by
    unfold coarseSum
    rw [list_map_range_sum]
    exact sum_range_eq_sumPow2 _ Q 7 hQ
  rw [hsum]
  have ht := allPow2_spec _ 7 0 h l (by omega)
  simp only [Nat.zero_add, decide_eq_true_eq] at ht
  rcases ht with hge | hle
  · omega
  · exact hle

private lemma coarse_check_all :
    ∀ Q ∈ ([2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105] : List ℕ),
      ∀ l ∈ List.range (210 / Q),
        (200 * coarseSum Q (210 / Q) l) ^ 2 ≤ 199 ^ 2 * Q * 10000 ^ 2 := by
  intro Q hQ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact coarse_check_Q 2 (by omega) (by omega) (by decide)
  · exact coarse_check_Q 3 (by omega) (by omega) (by decide)
  · exact coarse_check_Q 5 (by omega) (by omega) (by decide)
  · exact coarse_check_Q 6 (by omega) (by omega) (by decide)
  · exact coarse_check_Q 7 (by omega) (by omega) (by decide)
  · exact coarse_check_Q 10 (by omega) (by omega) (by decide)
  · exact coarse_check_Q 14 (by omega) (by omega) (by decide)
  · exact coarse_check_Q 15 (by omega) (by omega) (by decide)
  · exact coarse_check_Q 21 (by omega) (by omega) (by decide)
  · exact coarse_check_Q 30 (by omega) (by omega) (by decide)
  · exact coarse_check_Q 35 (by omega) (by omega) (by decide)
  · exact coarse_check_Q 42 (by omega) (by omega) (by decide)
  · exact coarse_check_Q 70 (by omega) (by omega) (by decide)
  · exact coarse_check_Q 105 (by omega) (by omega) (by decide)

private lemma exact210_check_all :
    ∀ d ∈ List.range 35,
      (200 * exact210Sum (d + 35)) ^ 2 ≤ 199 ^ 2 * 210 * 10000 ^ 2 := by
  have h : allPow2 (fun d => decide (d ≥ 35 ∨
      (200 * sumPow2 (fun k => if k < 210 then exactTerm (d + 35) k else 0) 0 8) ^ 2 ≤
        199 ^ 2 * 210 * 10000 ^ 2)) 0 6 = true := by decide
  intro d hd
  rw [List.mem_range] at hd
  have hsum : exact210Sum (d + 35) =
      sumPow2 (fun k => if k < 210 then exactTerm (d + 35) k else 0) 0 8 := by
    unfold exact210Sum
    rw [list_map_range_sum]
    exact sum_range_eq_sumPow2 _ 210 8 (by omega)
  rw [hsum]
  have ht := allPow2_spec _ 6 0 h d (by omega)
  simp only [Nat.zero_add, decide_eq_true_eq] at ht
  rcases ht with hge | hle
  · omega
  · exact hle

private lemma sinLo_pos_of_range (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ 105) : 0 < sinLo t := by
  have h := sinLo_pos_all ⟨t - 1, by omega⟩
  have heq : t - 1 + 1 = t := by omega
  simpa [heq] using h

private lemma sinLo_le_sin (t : ℕ) (ht : t ≤ 105) :
    (sinLo t : ℝ) / 10000 ≤ Real.sin (Real.pi * (t : ℝ) / 210) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [sinLo]
  · by_cases ht105 : t = 105
    · subst ht105
      have harg : Real.pi * ((105 : ℕ) : ℝ) / 210 = Real.pi / 2 := by push_cast; ring
      rw [harg, Real.sin_pi_div_two]
      norm_num [sinLo]
    · have ht1 : 1 ≤ t := by omega
      have ht104 : t ≤ 104 := by omega
      have hnat := sinLo_poly_all ⟨t - 1, by omega⟩
      have heq : t - 1 + 1 = t := by omega
      dsimp only at hnat
      rw [heq] at hnat
      have hreal :
          (sinLo t : ℝ) * (5040 * (21000000 : ℝ) ^ 7) +
              10000 * (840 * ((314159 : ℝ) * (t : ℝ)) ^ 3 * (21000000 : ℝ) ^ 4 +
                ((314159 : ℝ) * (t : ℝ)) ^ 7) ≤
            10000 * (5040 * ((314159 : ℝ) * (t : ℝ)) * (21000000 : ℝ) ^ 6 +
              42 * ((314159 : ℝ) * (t : ℝ)) ^ 5 * (21000000 : ℝ) ^ 2) := by
        exact_mod_cast hnat
      set xl : ℝ := (314159 : ℝ) * (t : ℝ) / 21000000
      have hpoly : (sinLo t : ℝ) / 10000 ≤ xl - xl ^ 3 / 6 + xl ^ 5 / 120 - xl ^ 7 / 5040 := by
        have hden : (0 : ℝ) < 10000 * (5040 * (21000000 : ℝ) ^ 7) := by positivity
        have hdiff :
            ((xl - xl ^ 3 / 6 + xl ^ 5 / 120 - xl ^ 7 / 5040) - (sinLo t : ℝ) / 10000) *
                (10000 * (5040 * (21000000 : ℝ) ^ 7)) =
              10000 * (5040 * ((314159 : ℝ) * (t : ℝ)) * (21000000 : ℝ) ^ 6 +
                42 * ((314159 : ℝ) * (t : ℝ)) ^ 5 * (21000000 : ℝ) ^ 2) -
              ((sinLo t : ℝ) * (5040 * (21000000 : ℝ) ^ 7) +
                10000 * (840 * ((314159 : ℝ) * (t : ℝ)) ^ 3 * (21000000 : ℝ) ^ 4 +
                  ((314159 : ℝ) * (t : ℝ)) ^ 7)) := by
          dsimp [xl]
          ring
        nlinarith
      have hxl_nonneg : 0 ≤ xl := by positivity
      have hxl_le : xl ≤ Real.pi * (t : ℝ) / 210 := by
        have hpi := pi_gt_314159
        have htpos : (0 : ℝ) ≤ (t : ℝ) := by positivity
        dsimp [xl]
        nlinarith
      have harg_le : Real.pi * (t : ℝ) / 210 ≤ Real.pi / 2 := by
        have htr : (t : ℝ) ≤ 105 := by exact_mod_cast ht
        nlinarith [Real.pi_pos]
      calc
        (sinLo t : ℝ) / 10000 ≤ xl - xl ^ 3 / 6 + xl ^ 5 / 120 - xl ^ 7 / 5040 := hpoly
        _ ≤ Real.sin xl := sin_ge_poly7 xl hxl_nonneg
        _ ≤ Real.sin (Real.pi * (t : ℝ) / 210) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_pos]) harg_le hxl_le

private lemma sin_le_sinHi (t : ℕ) (ht : t ≤ 105) :
    Real.sin (Real.pi * (t : ℝ) / 210) ≤ (sinHi t : ℝ) / 10000 := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [sinHi]
  · by_cases ht105 : t = 105
    · subst ht105
      have h1 : (sinHi 105 : ℝ) / 10000 = 1 := by norm_num [sinHi]
      rw [h1]
      exact Real.sin_le_one _
    · have ht1 : 1 ≤ t := by omega
      have ht104 : t ≤ 104 := by omega
      have hnat := sinHi_poly_all ⟨t - 1, by omega⟩
      have heq : t - 1 + 1 = t := by omega
      dsimp only at hnat
      rw [heq] at hnat
      rcases hnat with hcap | hnat
      · rw [hcap]
        norm_num
        exact Real.sin_le_one _
      · have hreal :
            10000 * (120 * ((314160 : ℝ) * (t : ℝ)) * (21000000 : ℝ) ^ 4 +
                ((314160 : ℝ) * (t : ℝ)) ^ 5) ≤
              (sinHi t : ℝ) * (120 * (21000000 : ℝ) ^ 5) +
                10000 * (20 * ((314160 : ℝ) * (t : ℝ)) ^ 3 * (21000000 : ℝ) ^ 2) := by
          exact_mod_cast hnat
        set xh : ℝ := (314160 : ℝ) * (t : ℝ) / 21000000
        have hpoly : xh - xh ^ 3 / 6 + xh ^ 5 / 120 ≤ (sinHi t : ℝ) / 10000 := by
          have hden : (0 : ℝ) < 10000 * (120 * (21000000 : ℝ) ^ 5) := by positivity
          have hdiff :
              ((sinHi t : ℝ) / 10000 - (xh - xh ^ 3 / 6 + xh ^ 5 / 120)) *
                  (10000 * (120 * (21000000 : ℝ) ^ 5)) =
                ((sinHi t : ℝ) * (120 * (21000000 : ℝ) ^ 5) +
                  10000 * (20 * ((314160 : ℝ) * (t : ℝ)) ^ 3 * (21000000 : ℝ) ^ 2)) -
                10000 * (120 * ((314160 : ℝ) * (t : ℝ)) * (21000000 : ℝ) ^ 4 +
                  ((314160 : ℝ) * (t : ℝ)) ^ 5) := by
            dsimp [xh]
            ring
          nlinarith
        have hxh_nonneg : 0 ≤ xh := by positivity
        have hle_xh : Real.pi * (t : ℝ) / 210 ≤ xh := by
          have hpi := pi_lt_314160
          have htpos : (0 : ℝ) ≤ (t : ℝ) := by positivity
          dsimp [xh]
          nlinarith
        have hxh_le : xh ≤ Real.pi / 2 := by
          have hpi := pi_gt_314159
          have htr : (t : ℝ) ≤ 104 := by exact_mod_cast ht104
          dsimp [xh]
          nlinarith
        have harg_nonneg : 0 ≤ Real.pi * (t : ℝ) / 210 := by positivity
        calc
          Real.sin (Real.pi * (t : ℝ) / 210) ≤ Real.sin xh :=
            Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [Real.pi_pos]) hxh_le hle_xh
          _ ≤ xh - xh ^ 3 / 6 + xh ^ 5 / 120 := sin_le_poly5 xh hxh_nonneg
          _ ≤ (sinHi t : ℝ) / 10000 := hpoly

private lemma term_le_coarseTerm (N r : ℕ) (hN : 35 ≤ N) :
    term N r ≤ (coarseTerm r : ℝ) / 10000 := by
  unfold coarseTerm
  split_ifs with hr
  · norm_num
    exact term_le_one N r (by omega)
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10000), Nat.cast_min]
    refine le_min ?_ ?_
    · have h1 := term_le_one N r (by omega)
      norm_num
      linarith
    · rw [← le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
      have hfp : 1 ≤ fold r := fold_pos r hr
      have hfl : fold r ≤ 105 := fold_le_105 r
      have hslo_pos : 0 < sinLo (fold r) := sinLo_pos_of_range (fold r) hfp hfl
      have hslo : (sinLo (fold r) : ℝ) / 10000 ≤ Real.sin (Real.pi * (fold r : ℝ) / 210) :=
        sinLo_le_sin (fold r) hfl
      have hden_pos : (0 : ℝ) < 35 * ((sinLo (fold r) : ℝ) / 10000) := by positivity
      have h1 := term_le_inv_sin N r hN hr
      have h2 :
          1 / (35 * Real.sin (Real.pi * (fold r : ℝ) / 210)) ≤
            1 / (35 * ((sinLo (fold r) : ℝ) / 10000)) :=
        div_le_div_of_nonneg_left (by norm_num) hden_pos
          (mul_le_mul_of_nonneg_left hslo (by norm_num))
      have h3 :
          1 / (35 * ((sinLo (fold r) : ℝ) / 10000)) =
            ((100000000 : ℕ) : ℝ) / ((35 * sinLo (fold r) : ℕ) : ℝ) / 10000 := by
        push_cast
        have hne : (sinLo (fold r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hslo_pos.ne'
        field_simp [hne]
        norm_num
      have h4 :
          ((100000000 : ℕ) : ℝ) / ((35 * sinLo (fold r) : ℕ) : ℝ) ≤
            (cdiv 100000000 (35 * sinLo (fold r)) : ℝ) :=
        div_le_cdiv 100000000 (35 * sinLo (fold r)) (by omega)
      calc
        term N r ≤ 1 / (35 * Real.sin (Real.pi * (fold r : ℝ) / 210)) := h1
        _ ≤ 1 / (35 * ((sinLo (fold r) : ℝ) / 10000)) := h2
        _ = ((100000000 : ℕ) : ℝ) / ((35 * sinLo (fold r) : ℕ) : ℝ) / 10000 := h3
        _ ≤ (cdiv 100000000 (35 * sinLo (fold r)) : ℝ) / 10000 :=
            div_le_div_of_nonneg_right h4 (by norm_num)

private lemma term_le_exactTerm (N r : ℕ) (hN : 0 < N) :
    term N r ≤ (exactTerm N r : ℝ) / 10000 := by
  unfold exactTerm
  split_ifs with hr
  · norm_num
    exact term_le_one N r hN
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10000), Nat.cast_min]
    refine le_min ?_ ?_
    · have h1 := term_le_one N r hN
      norm_num
      linarith
    · rw [← le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
      have hfp : 1 ≤ fold r := fold_pos r hr
      have hfl : fold r ≤ 105 := fold_le_105 r
      have hflN : fold (r * N) ≤ 105 := fold_le_105 (r * N)
      have hslo_pos : 0 < sinLo (fold r) := sinLo_pos_of_range (fold r) hfp hfl
      have hslo : (sinLo (fold r) : ℝ) / 10000 ≤ Real.sin (Real.pi * (fold r : ℝ) / 210) :=
        sinLo_le_sin (fold r) hfl
      have hshi : Real.sin (Real.pi * (fold (r * N) : ℝ) / 210) ≤ (sinHi (fold (r * N)) : ℝ) / 10000 :=
        sin_le_sinHi (fold (r * N)) hflN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hden_pos : (0 : ℝ) < (N : ℝ) * ((sinLo (fold r) : ℝ) / 10000) := by positivity
      have hsin_pos : 0 < Real.sin (Real.pi * (fold r : ℝ) / 210) := sin_pi_fold_pos r hr
      have h1 := term_eq_sin_div N r hN hr
      have h2 :
          Real.sin (Real.pi * (fold (r * N) : ℝ) / 210) /
              ((N : ℝ) * Real.sin (Real.pi * (fold r : ℝ) / 210)) ≤
            ((sinHi (fold (r * N)) : ℝ) / 10000) /
              ((N : ℝ) * ((sinLo (fold r) : ℝ) / 10000)) := by
        calc
          Real.sin (Real.pi * (fold (r * N) : ℝ) / 210) /
              ((N : ℝ) * Real.sin (Real.pi * (fold r : ℝ) / 210))
            ≤ ((sinHi (fold (r * N)) : ℝ) / 10000) /
                ((N : ℝ) * Real.sin (Real.pi * (fold r : ℝ) / 210)) :=
              div_le_div_of_nonneg_right hshi (by positivity)
          _ ≤ ((sinHi (fold (r * N)) : ℝ) / 10000) /
                ((N : ℝ) * ((sinLo (fold r) : ℝ) / 10000)) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos
                (mul_le_mul_of_nonneg_left hslo hNpos.le)
      have h3 :
          ((sinHi (fold (r * N)) : ℝ) / 10000) / ((N : ℝ) * ((sinLo (fold r) : ℝ) / 10000)) =
            ((10000 * sinHi (fold (r * N)) : ℕ) : ℝ) / ((N * sinLo (fold r) : ℕ) : ℝ) / 10000 := by
        push_cast
        have hne1 : (N : ℝ) ≠ 0 := hNpos.ne'
        have hne2 : (sinLo (fold r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hslo_pos.ne'
        field_simp [hne1, hne2]
      have h4 :
          ((10000 * sinHi (fold (r * N)) : ℕ) : ℝ) / ((N * sinLo (fold r) : ℕ) : ℝ) ≤
            (cdiv (10000 * sinHi (fold (r * N))) (N * sinLo (fold r)) : ℝ) :=
        div_le_cdiv (10000 * sinHi (fold (r * N))) (N * sinLo (fold r)) (Nat.mul_pos hN hslo_pos)
      calc
        term N r = Real.sin (Real.pi * (fold (r * N) : ℝ) / 210) /
            ((N : ℝ) * Real.sin (Real.pi * (fold r : ℝ) / 210)) := h1
        _ ≤ ((sinHi (fold (r * N)) : ℝ) / 10000) /
              ((N : ℝ) * ((sinLo (fold r) : ℝ) / 10000)) := h2
        _ = ((10000 * sinHi (fold (r * N)) : ℕ) : ℝ) /
              ((N * sinLo (fold r) : ℕ) : ℝ) / 10000 := h3
        _ ≤ (cdiv (10000 * sinHi (fold (r * N))) (N * sinLo (fold r)) : ℝ) / 10000 :=
            div_le_div_of_nonneg_right h4 (by norm_num)

private lemma divisors_210 (Q R : ℕ) (hQR : Q * R = 210) (hQ : 1 < Q) :
    Q = 210 ∨ Q ∈ ([2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105] : List ℕ) := by
  have hRpos : 1 ≤ R := by
    by_contra h
    have hR0 : R = 0 := by omega
    rw [hR0, Nat.mul_zero] at hQR
    omega
  have hQle : Q ≤ 210 := by nlinarith
  have hcheck :
      allPow2 (fun q => decide (q > 210 ∨ q ≤ 1 ∨ 210 % q ≠ 0 ∨ q = 210 ∨
        q ∈ ([2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105] : List ℕ))) 0 8 = true := by
    decide
  have hmod : 210 % Q = 0 := by
    rw [← hQR, Nat.mul_mod_right]
  have hq := allPow2_spec _ 8 0 hcheck Q (by omega)
  simp only [Nat.zero_add, decide_eq_true_eq] at hq
  rcases hq with h1 | h2 | h3 | h4 | h5
  · omega
  · omega
  · exact absurd hmod h3
  · exact Or.inl h4
  · exact Or.inr h5

theorem main : OMA.R_Green93_green_93_variants_bskk_large_R2.H1 := by
  intro N Q R l hN hQR hQ hl
  change sumTerm N Q R l / Real.sqrt Q ≤ 199 / 200
  have hdiv := divisors_210 Q R hQR hQ
  rcases hdiv with rfl | hQmem
  · have hR : R = 1 := by omega
    have hl0 : l = 0 := by omega
    subst hR hl0
    refine sumTerm_of_block_split 210 1 0 (by omega) (199 / 200) ?_ N hN
    intro n hn35 hn69
    have hsum_le : sumTerm n 210 1 0 ≤ (exact210Sum n : ℝ) / 10000 := by
      unfold sumTerm exact210Sum
      rw [list_map_range_sum, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      simpa using term_le_exactTerm n k (by omega)
    have hcheck := exact210_check_all (n - 35) (List.mem_range.mpr (by omega))
    have hneq : n - 35 + 35 = n := by omega
    rw [hneq] at hcheck
    have hsq : (200 * (exact210Sum n : ℝ)) ^ 2 ≤ (199 : ℝ) ^ 2 * (210 : ℕ) * (10000 : ℕ) ^ 2 := by
      exact_mod_cast hcheck
    have hdiv_le := div_sqrt_le_of_sq (Nat.cast_nonneg _) (by omega : 0 < 210) (by omega : 0 < 10000) hsq
    calc
      sumTerm n 210 1 0 / Real.sqrt (210 : ℕ)
        ≤ ((exact210Sum n : ℝ) / 10000) / Real.sqrt (210 : ℕ) :=
          div_le_div_of_nonneg_right hsum_le (Real.sqrt_nonneg _)
      _ ≤ 199 / 200 := hdiv_le
  · have hR : R = 210 / Q := by
      rw [← hQR, Nat.mul_div_cancel_left R (by omega)]
    subst hR
    have hsum_le : sumTerm N Q (210 / Q) l ≤ (coarseSum Q (210 / Q) l : ℝ) / 10000 := by
      unfold sumTerm coarseSum
      rw [list_map_range_sum, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun k _ => ?_
      exact term_le_coarseTerm N (k * (210 / Q) + l * Q) hN
    have hcheck := coarse_check_all Q hQmem l (List.mem_range.mpr hl)
    have hsq :
        (200 * (coarseSum Q (210 / Q) l : ℝ)) ^ 2 ≤ (199 : ℝ) ^ 2 * Q * (10000 : ℕ) ^ 2 := by
      exact_mod_cast hcheck
    have hdiv_le := div_sqrt_le_of_sq (Nat.cast_nonneg _) (by omega : 0 < Q) (by omega : 0 < 10000) hsq
    calc
      sumTerm N Q (210 / Q) l / Real.sqrt Q
        ≤ ((coarseSum Q (210 / Q) l : ℝ) / 10000) / Real.sqrt Q :=
          div_le_div_of_nonneg_right hsum_le (Real.sqrt_nonneg _)
      _ ≤ 199 / 200 := hdiv_le

end OMA.P_Green93_green_93_variants_bskk_large_R2_H1

theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_large_R2.H1 :=
  OMA.P_Green93_green_93_variants_bskk_large_R2_H1.main
