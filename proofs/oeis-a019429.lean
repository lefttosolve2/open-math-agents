import OMAStatements.S_oeis_a019429
import Mathlib

/-!
# OEIS A019429: Continued Fraction of tan(1/6)

We prove that the simple continued fraction of `Real.tan (1 / 6)` is
`[0; 5, 1, 16, 1, 28, 1, 40, ...]`, together with the closed-form parity
formula for `n ≥ 2` and the linear recurrence for `n ≥ 6`.

## Proof outline
1. Define the normalized spherical Bessel series `A n` and identify
   `A 0 = Real.cos (1 / 6)` and `(1 / 6) * A 1 = Real.sin (1 / 6)`.
2. Prove the three-term Bessel recurrence
   `A n - A (n + 1) = -(1 / (36 * (2 * n + 1) * (2 * n + 3))) * A (n + 2)`.
3. Pair consecutive terms of the alternating series to prove `71 / 72 ≤ A n ≤ 1`.
4. Define `r n = (1 / (6 * (2 * n + 1))) * (A (n + 1) / A n)` and deduce
   `r 0 = Real.tan (1 / 6)`, `0 < r n < 1 / 2`, and
   `(r n)⁻¹ = 6 * (2 * n + 1) - r (n + 1)`.
5. Convert Lambert's continued fraction into the regular continued fraction
   remainders `cfRem` and partial quotients `cfCoeff` by induction.
-/

namespace OMA.A019429Proof

open OMA.S_oeis_a019429

private noncomputable def denom (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((2 * j + 2 : ℝ) * (2 * n + 2 * j + 1 : ℝ))

private noncomputable def term (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ((1 / 36 : ℝ) ^ k) / denom n k

private noncomputable def A (n : ℕ) : ℝ :=
  ∑' k : ℕ, term n k

private noncomputable def r (n : ℕ) : ℝ :=
  (1 / (6 * (2 * n + 1 : ℝ))) * (A (n + 1) / A n)

private lemma denom_pos (n k : ℕ) : 0 < denom n k := by
  unfold denom
  apply Finset.prod_pos
  intro j _
  positivity

private lemma denom_ne_zero (n k : ℕ) : denom n k ≠ 0 :=
  (denom_pos n k).ne'

private lemma denom_succ (n k : ℕ) :
    denom n (k + 1) = denom n k * ((2 * k + 2 : ℝ) * (2 * n + 2 * k + 1 : ℝ)) := by
  unfold denom
  rw [Finset.prod_range_succ]

private lemma denom_ge_two_pow (n k : ℕ) : (2 : ℝ) ^ k ≤ denom n k := by
  induction k with
  | zero => simp [denom]
  | succ k ih =>
    rw [denom_succ, pow_succ]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hfac : (2 : ℝ) ≤ (2 * k + 2 : ℝ) * (2 * n + 2 * k + 1 : ℝ) := by
      nlinarith
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    nlinarith [denom_pos n k]

private lemma summable_term (n : ℕ) : Summable (term n) := by
  have hgeom : Summable (fun k : ℕ => (1 / 72 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / 72 : ℝ) ^ k) hgeom ?_
  intro k
  rw [Real.norm_eq_abs]
  unfold term
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (1 / 36 : ℝ) ^ k),
    abs_of_pos (denom_pos n k)]
  have hle : (2 : ℝ) ^ k ≤ denom n k := denom_ge_two_pow n k
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  calc
    (1 / 36 : ℝ) ^ k / denom n k ≤ (1 / 36 : ℝ) ^ k / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_left (by positivity) hpos2 hle
    _ = (1 / 72 : ℝ) ^ k := by
      rw [← div_pow]
      norm_num

private lemma denom_zero_eq_factorial (k : ℕ) :
    denom 0 k = ((2 * k).factorial : ℝ) := by
  induction k with
  | zero => simp [denom]
  | succ k ih =>
    rw [denom_succ, ih]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring

private lemma denom_one_eq_factorial (k : ℕ) :
    denom 1 k = ((2 * k + 1).factorial : ℝ) := by
  induction k with
  | zero => simp [denom]
  | succ k ih =>
    have hfac : (2 * (k + 1) + 1).factorial =
        (2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
    rw [denom_succ, ih, hfac]
    push_cast
    ring

private lemma hasSum_exp_one_sixth_I :
    HasSum (fun m : ℕ => ((1 / 6 : ℂ) * Complex.I) ^ m / (m.factorial : ℂ))
      (Complex.exp ((1 / 6 : ℂ) * Complex.I)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp ((1 / 6 : ℂ) * Complex.I)
  simpa [Complex.exp_eq_exp_ℂ] using h

private lemma exp_one_sixth_I_re :
    (Complex.exp ((1 / 6 : ℂ) * Complex.I)).re = Real.cos (1 / 6) := by
  have h : ((1 / 6 : ℂ) * Complex.I) = ((1 / 6 : ℝ) : ℂ) * Complex.I := by norm_num
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma exp_one_sixth_I_im :
    (Complex.exp ((1 / 6 : ℂ) * Complex.I)).im = Real.sin (1 / 6) := by
  have h : ((1 / 6 : ℂ) * Complex.I) = ((1 / 6 : ℝ) : ℂ) * Complex.I := by norm_num
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma complex_term_even (k : ℕ) :
    ((1 / 6 : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ) =
      Complex.ofReal ((-1 : ℝ) ^ k * (1 / 6 : ℝ) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
  rw [mul_pow, show Complex.I ^ (2 * k) = (-1 : ℂ) ^ k by rw [pow_mul, Complex.I_sq]]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  ring

private lemma complex_term_odd (k : ℕ) :
    ((1 / 6 : ℂ) * Complex.I) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ) =
      Complex.ofReal ((-1 : ℝ) ^ k * (1 / 6 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
        Complex.I := by
  rw [mul_pow, show Complex.I ^ (2 * k + 1) = (-1 : ℂ) ^ k * Complex.I by
    rw [pow_succ, pow_mul, Complex.I_sq]]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  ring

private lemma A_zero_eq_cos : A 0 = Real.cos (1 / 6) := by
  let f : ℕ → ℝ := fun m => (((1 / 6 : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re
  have hre : HasSum f (Real.cos (1 / 6)) := by
    rw [← exp_one_sixth_I_re]
    exact Complex.reCLM.hasSum hasSum_exp_one_sixth_I
  have h1 : Summable (fun k : ℕ => f (2 * k)) :=
    hre.summable.comp_injective (fun a b h => by omega)
  have h2 : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hre.summable.comp_injective (fun a b h => by omega)
  have heven : ∀ k : ℕ, f (2 * k) = term 0 k := by
    intro k
    dsimp [f]
    rw [complex_term_even, Complex.ofReal_re]
    unfold term
    rw [denom_zero_eq_factorial, pow_mul]
    norm_num
  have hodd : ∀ k : ℕ, f (2 * k + 1) = 0 := by
    intro k
    dsimp [f]
    rw [complex_term_odd, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [← hre.tsum_eq, ← tsum_even_add_odd h1 h2]
  simp_rw [heven, hodd]
  rw [tsum_zero, add_zero]
  rfl

private lemma one_sixth_mul_A_one_eq_sin : (1 / 6 : ℝ) * A 1 = Real.sin (1 / 6) := by
  let f : ℕ → ℝ := fun m => (((1 / 6 : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im
  have him : HasSum f (Real.sin (1 / 6)) := by
    rw [← exp_one_sixth_I_im]
    exact Complex.imCLM.hasSum hasSum_exp_one_sixth_I
  have h1 : Summable (fun k : ℕ => f (2 * k)) :=
    him.summable.comp_injective (fun a b h => by omega)
  have h2 : Summable (fun k : ℕ => f (2 * k + 1)) :=
    him.summable.comp_injective (fun a b h => by omega)
  have heven : ∀ k : ℕ, f (2 * k) = 0 := by
    intro k
    dsimp [f]
    rw [complex_term_even, Complex.ofReal_im]
  have hodd : ∀ k : ℕ, f (2 * k + 1) = (1 / 6 : ℝ) * term 1 k := by
    intro k
    dsimp [f]
    rw [complex_term_odd, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    unfold term
    rw [denom_one_eq_factorial, pow_succ, pow_mul]
    norm_num
    ring
  rw [← him.tsum_eq, ← tsum_even_add_odd h1 h2]
  simp_rw [heven, hodd]
  rw [tsum_zero, zero_add, tsum_mul_left]
  rfl

private lemma denom_split (n k : ℕ) :
    denom n k =
      (∏ j ∈ Finset.range k, (2 * j + 2 : ℝ)) *
      (∏ j ∈ Finset.range k, (2 * n + 2 * j + 1 : ℝ)) := by
  unfold denom
  rw [Finset.prod_mul_distrib]

private lemma odd_prod_shift (n m : ℕ) :
    (2 * n + 3 : ℝ) * (∏ j ∈ Finset.range m, (2 * n + 2 * j + 5 : ℝ)) =
      (2 * n + 2 * m + 3 : ℝ) * (∏ j ∈ Finset.range m, (2 * n + 2 * j + 3 : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hstep :
        (2 * n + 3 : ℝ) *
          ((∏ j ∈ Finset.range m, (2 * n + 2 * j + 5 : ℝ)) * (2 * n + 2 * m + 5 : ℝ)) =
        ((2 * n + 3 : ℝ) * (∏ j ∈ Finset.range m, (2 * n + 2 * j + 5 : ℝ))) *
          (2 * n + 2 * m + 5 : ℝ) := by ring
    rw [hstep, ih]
    push_cast
    ring

private lemma odd_prod_succ_zero (n m : ℕ) :
    ∏ j ∈ Finset.range (m + 1), (2 * n + 2 * j + 1 : ℝ) =
      (2 * n + 1 : ℝ) * ∏ j ∈ Finset.range m, (2 * n + 2 * j + 3 : ℝ) := by
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · ring
  · apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring

private lemma denom_diff_inv (n m : ℕ) :
    1 / denom n (m + 1) - 1 / denom (n + 1) (m + 1) =
      1 / ((2 * n + 1 : ℝ) * (2 * n + 3 : ℝ) * denom (n + 2) m) := by
  set E : ℝ := ∏ j ∈ Finset.range m, (2 * j + 2 : ℝ)
  set O : ℝ := ∏ j ∈ Finset.range m, (2 * n + 2 * j + 3 : ℝ)
  have hE : 0 < E := Finset.prod_pos (fun j _ => by positivity)
  have hO : 0 < O := Finset.prod_pos (fun j _ => by positivity)
  have hd1 : denom n (m + 1) = (2 * n + 1 : ℝ) * (2 * m + 2 : ℝ) * E * O := by
    rw [denom_split, Finset.prod_range_succ, odd_prod_succ_zero]
    dsimp [E, O]
    ring
  have hd2 : denom (n + 1) (m + 1) = (2 * n + 2 * m + 3 : ℝ) * (2 * m + 2 : ℝ) * E * O := by
    rw [denom_split, Finset.prod_range_succ, Finset.prod_range_succ]
    have hOeq : ∏ j ∈ Finset.range m, (2 * ((n + 1 : ℕ) : ℝ) + 2 * j + 1) = O := by
      dsimp [O]
      apply Finset.prod_congr rfl
      intro j _
      push_cast
      ring
    rw [hOeq]
    dsimp [E]
    push_cast
    ring
  have hd3 : (2 * n + 3 : ℝ) * denom (n + 2) m = (2 * n + 2 * m + 3 : ℝ) * E * O := by
    have hO5 : ∏ j ∈ Finset.range m, (2 * ((n + 2 : ℕ) : ℝ) + 2 * j + 1) =
        ∏ j ∈ Finset.range m, (2 * n + 2 * j + 5 : ℝ) := by
      apply Finset.prod_congr rfl
      intro j _
      push_cast
      ring
    calc
      (2 * n + 3 : ℝ) * denom (n + 2) m
        = E * ((2 * n + 3 : ℝ) * ∏ j ∈ Finset.range m, (2 * n + 2 * j + 5 : ℝ)) := by
            rw [denom_split, hO5]
            dsimp [E]
            ring
      _ = E * ((2 * n + 2 * m + 3 : ℝ) * O) := by
            rw [odd_prod_shift]
      _ = (2 * n + 2 * m + 3 : ℝ) * E * O := by ring
  have hne1 : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  have hne2 : (2 * n + 2 * m + 3 : ℝ) ≠ 0 := by positivity
  have hne3 : (2 * m + 2 : ℝ) ≠ 0 := by positivity
  have hne4 : (2 * n + 3 : ℝ) ≠ 0 := by positivity
  have hneE : E ≠ 0 := hE.ne'
  have hneO : O ≠ 0 := hO.ne'
  rw [hd1, hd2]
  have hd3' : denom (n + 2) m = (2 * n + 2 * m + 3 : ℝ) * E * O / (2 * n + 3 : ℝ) := by
    rw [eq_div_iff hne4]
    linarith
  rw [hd3']
  field_simp
  ring

private lemma A_recurrence (n : ℕ) :
    A n - A (n + 1) = -(1 / (36 * (2 * n + 1 : ℝ) * (2 * n + 3 : ℝ))) * A (n + 2) := by
  unfold A
  rw [← (summable_term n).tsum_sub (summable_term (n + 1))]
  have hsub : Summable (fun k : ℕ => term n k - term (n + 1) k) :=
    (summable_term n).sub (summable_term (n + 1))
  rw [hsub.tsum_eq_zero_add]
  have h0 : term n 0 - term (n + 1) 0 = 0 := by
    simp [term, denom]
  rw [h0, zero_add]
  have hshift : ∀ m : ℕ,
      term n (m + 1) - term (n + 1) (m + 1) =
        -(1 / (36 * (2 * n + 1 : ℝ) * (2 * n + 3 : ℝ))) * term (n + 2) m := by
    intro m
    unfold term
    have hdiff := denom_diff_inv n m
    have hpow : (-1 : ℝ) ^ (m + 1) * (1 / 36 : ℝ) ^ (m + 1) =
        -(1 / 36 : ℝ) * ((-1 : ℝ) ^ m * (1 / 36 : ℝ) ^ m) := by
      rw [pow_succ, pow_succ]
      ring
    have hne1 : (2 * n + 1 : ℝ) ≠ 0 := by positivity
    have hne2 : (2 * n + 3 : ℝ) ≠ 0 := by positivity
    have hneD : denom (n + 2) m ≠ 0 := denom_ne_zero (n + 2) m
    calc
      (-1 : ℝ) ^ (m + 1) * (1 / 36 : ℝ) ^ (m + 1) / denom n (m + 1) -
          (-1 : ℝ) ^ (m + 1) * (1 / 36 : ℝ) ^ (m + 1) / denom (n + 1) (m + 1)
        = ((-1 : ℝ) ^ (m + 1) * (1 / 36 : ℝ) ^ (m + 1)) *
            (1 / denom n (m + 1) - 1 / denom (n + 1) (m + 1)) := by ring
      _ = (-(1 / 36 : ℝ) * ((-1 : ℝ) ^ m * (1 / 36 : ℝ) ^ m)) *
            (1 / ((2 * n + 1 : ℝ) * (2 * n + 3 : ℝ) * denom (n + 2) m)) := by
            rw [hpow, hdiff]
      _ = -(1 / (36 * (2 * n + 1 : ℝ) * (2 * n + 3 : ℝ))) *
            ((-1 : ℝ) ^ m * (1 / 36 : ℝ) ^ m / denom (n + 2) m) := by
            field_simp
  simp_rw [hshift]
  rw [tsum_mul_left]

private lemma term_pair_nonneg (n m : ℕ) :
    0 ≤ term n (2 * m) + term n (2 * m + 1) := by
  unfold term
  have heven : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
  rw [heven, hodd, one_mul, neg_one_mul, neg_div, ← sub_eq_add_neg, sub_nonneg]
  rw [pow_succ, denom_succ]
  push_cast
  have hdpos : 0 < denom n (2 * m) := denom_pos n (2 * m)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hfac : (1 / 36 : ℝ) ≤ (2 * (2 * m) + 2 : ℝ) * (2 * n + 2 * (2 * m) + 1 : ℝ) := by
    nlinarith
  have hnum : (0 : ℝ) ≤ (1 / 36 : ℝ) ^ (2 * m) * denom n (2 * m) := by positivity
  have hden1 : (0 : ℝ) <
      denom n (2 * m) * ((2 * (2 * m) + 2 : ℝ) * (2 * n + 2 * (2 * m) + 1 : ℝ)) := by
    positivity
  rw [div_le_div_iff₀ hden1 hdpos]
  calc
    (1 / 36 : ℝ) ^ (2 * m) * (1 / 36) * denom n (2 * m)
      = ((1 / 36 : ℝ) ^ (2 * m) * denom n (2 * m)) * (1 / 36) := by ring
    _ ≤ ((1 / 36 : ℝ) ^ (2 * m) * denom n (2 * m)) *
          ((2 * (2 * m) + 2 : ℝ) * (2 * n + 2 * (2 * m) + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac hnum
    _ = (1 / 36 : ℝ) ^ (2 * m) *
          (denom n (2 * m) * ((2 * (2 * m) + 2 : ℝ) * (2 * n + 2 * (2 * m) + 1 : ℝ))) := by ring

private lemma term_odd_pair_nonpos (n m : ℕ) :
    term n (2 * m + 1) + term n (2 * m + 2) ≤ 0 := by
  unfold term
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
  have heven : (-1 : ℝ) ^ (2 * m + 2) = 1 := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega]
    simp [pow_mul]
  rw [hodd, heven, neg_one_mul, one_mul, neg_div, add_comm, ← sub_eq_add_neg, sub_nonpos]
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ, denom_succ]
  push_cast
  have hdpos : 0 < denom n (2 * m + 1) := denom_pos n (2 * m + 1)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hfac : (1 / 36 : ℝ) ≤
      (2 * (2 * m + 1) + 2 : ℝ) * (2 * n + 2 * (2 * m + 1) + 1 : ℝ) := by
    nlinarith
  have hnum : (0 : ℝ) ≤ (1 / 36 : ℝ) ^ (2 * m + 1) * denom n (2 * m + 1) := by positivity
  have hden1 : (0 : ℝ) < denom n (2 * m + 1) *
      ((2 * (2 * m + 1) + 2 : ℝ) * (2 * n + 2 * (2 * m + 1) + 1 : ℝ)) := by
    positivity
  rw [div_le_div_iff₀ hden1 hdpos]
  calc
    (1 / 36 : ℝ) ^ (2 * m + 1) * (1 / 36) * denom n (2 * m + 1)
      = ((1 / 36 : ℝ) ^ (2 * m + 1) * denom n (2 * m + 1)) * (1 / 36) := by ring
    _ ≤ ((1 / 36 : ℝ) ^ (2 * m + 1) * denom n (2 * m + 1)) *
          ((2 * (2 * m + 1) + 2 : ℝ) * (2 * n + 2 * (2 * m + 1) + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac hnum
    _ = (1 / 36 : ℝ) ^ (2 * m + 1) *
          (denom n (2 * m + 1) *
            ((2 * (2 * m + 1) + 2 : ℝ) * (2 * n + 2 * (2 * m + 1) + 1 : ℝ))) := by ring

private lemma A_ge_lower (n : ℕ) : (71 / 72 : ℝ) ≤ A n := by
  have hsum := summable_term n
  have h1 : Summable (fun m : ℕ => term n (2 * m)) :=
    hsum.comp_injective (fun a b h => by omega)
  have h2 : Summable (fun m : ℕ => term n (2 * m + 1)) :=
    hsum.comp_injective (fun a b h => by omega)
  have hpair : Summable (fun m : ℕ => term n (2 * m) + term n (2 * m + 1)) :=
    h1.add h2
  have hA : A n = ∑' m : ℕ, (term n (2 * m) + term n (2 * m + 1)) := by
    unfold A
    rw [← tsum_even_add_odd h1 h2, ← h1.tsum_add h2]
  rw [hA, hpair.tsum_eq_zero_add]
  have htail : 0 ≤ ∑' m : ℕ, (term n (2 * (m + 1)) + term n (2 * (m + 1) + 1)) :=
    tsum_nonneg (fun m => term_pair_nonneg n (m + 1))
  have hhead : (71 / 72 : ℝ) ≤ term n (2 * 0) + term n (2 * 0 + 1) := by
    simp only [mul_zero, zero_add]
    unfold term denom
    simp only [pow_zero, one_mul, Finset.prod_range_zero, div_one, pow_one, neg_one_mul,
      Finset.prod_range_one, Nat.cast_zero, mul_zero, zero_add, add_zero]
    rw [neg_div]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hden : (72 : ℝ) ≤ 36 * (2 * (2 * n + 1 : ℝ)) := by linarith
    have hle : (1 / 36 : ℝ) / (2 * (2 * n + 1 : ℝ)) ≤ 1 / 72 := by
      rw [div_div]
      exact one_div_le_one_div_of_le (by norm_num) hden
    linarith
  linarith

private lemma A_le_one (n : ℕ) : A n ≤ 1 := by
  have hsum := summable_term n
  let g : ℕ → ℝ := fun k => term n (k + 1)
  have hshift : Summable g :=
    hsum.comp_injective (fun a b h => by omega)
  have hA : A n = 1 + ∑' k : ℕ, g k := by
    unfold A
    rw [hsum.tsum_eq_zero_add]
    simp [g, term, denom]
  have h1 : Summable (fun m : ℕ => g (2 * m)) :=
    hshift.comp_injective (fun a b h => by omega)
  have h2 : Summable (fun m : ℕ => g (2 * m + 1)) :=
    hshift.comp_injective (fun a b h => by omega)
  have hpair : ∑' k : ℕ, g k = ∑' m : ℕ, (g (2 * m) + g (2 * m + 1)) := by
    rw [← tsum_even_add_odd h1 h2, ← h1.tsum_add h2]
  rw [hA, hpair]
  have hnonpos : ∑' m : ℕ, (g (2 * m) + g (2 * m + 1)) ≤ 0 := by
    apply tsum_nonpos
    intro m
    exact term_odd_pair_nonpos n m
  linarith

private lemma A_pos (n : ℕ) : 0 < A n := by
  linarith [A_ge_lower n]

private lemma r_zero : r 0 = Real.tan (1 / 6) := by
  unfold r
  rw [Real.tan_eq_sin_div_cos, ← A_zero_eq_cos, ← one_sixth_mul_A_one_eq_sin]
  norm_num
  ring

private lemma r_pos (n : ℕ) : 0 < r n := by
  unfold r
  have h1 : 0 < A n := A_pos n
  have h2 : 0 < A (n + 1) := A_pos (n + 1)
  positivity

private lemma r_lt_half (n : ℕ) : r n < 1 / 2 := by
  unfold r
  have h1 : (71 / 72 : ℝ) ≤ A n := A_ge_lower n
  have h2 : A (n + 1) ≤ 1 := A_le_one (n + 1)
  have hpos : 0 < A n := A_pos n
  have hdiv : A (n + 1) / A n ≤ 72 / 71 := by
    rw [div_le_iff₀ hpos]
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hden : (6 : ℝ) ≤ 6 * (2 * n + 1 : ℝ) := by linarith
  have hinv : 1 / (6 * (2 * n + 1 : ℝ)) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) hden
  have hdiv_pos : 0 ≤ A (n + 1) / A n := div_nonneg (A_pos (n + 1)).le hpos.le
  nlinarith

private lemma inv_r (n : ℕ) : (r n)⁻¹ = 6 * (2 * n + 1 : ℝ) - r (n + 1) := by
  have hrec := A_recurrence n
  have hA0 : A n ≠ 0 := (A_pos n).ne'
  have hA1 : A (n + 1) ≠ 0 := (A_pos (n + 1)).ne'
  have h1 : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (2 * n + 3 : ℝ) ≠ 0 := by positivity
  unfold r
  push_cast
  have hA : A n = A (n + 1) - (1 / (36 * (2 * n + 1 : ℝ) * (2 * n + 3 : ℝ))) * A (n + 2) := by
    linarith
  rw [hA]
  field_simp
  ring

private lemma floor_add_unit {k : ℤ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ⌊(k : ℝ) + u⌋ = k := by
  rw [Int.floor_eq_iff]
  constructor <;> linarith

private lemma cfCoeff_zero_eq : cfCoeff (Real.tan (1 / 6)) 0 = 0 := by
  unfold cfCoeff cfRem
  rw [← r_zero]
  have h := floor_add_unit (k := 0) (u := r 0) (r_pos 0).le (by linarith [r_lt_half 0])
  simpa using h

private lemma cfRem_one_eq : cfRem (Real.tan (1 / 6)) 1 = 5 + (1 - r 1) := by
  have h0 : cfRem (Real.tan (1 / 6)) 0 = r 0 := r_zero.symm
  have hc0 : ⌊cfRem (Real.tan (1 / 6)) 0⌋ = 0 := cfCoeff_zero_eq
  change (cfRem (Real.tan (1 / 6)) 0 - (⌊cfRem (Real.tan (1 / 6)) 0⌋ : ℝ))⁻¹ = _
  rw [hc0, h0]
  simp only [Int.cast_zero, sub_zero]
  rw [inv_r 0]
  norm_num
  ring

private lemma cfCoeff_one_eq : cfCoeff (Real.tan (1 / 6)) 1 = 5 := by
  unfold cfCoeff
  rw [cfRem_one_eq]
  have h := floor_add_unit (k := 5) (u := 1 - r 1)
    (by linarith [r_lt_half 1]) (by linarith [r_pos 1])
  simpa using h

private lemma cfRem_even_and_odd (n : ℕ) (hn : 1 ≤ n) :
    cfRem (Real.tan (1 / 6)) (2 * n) = 1 + r n / (1 - r n) ∧
    cfRem (Real.tan (1 / 6)) (2 * n + 1) = (12 * n + 4 : ℝ) + (1 - r (n + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : cfRem (Real.tan (1 / 6)) 2 = 1 + r 1 / (1 - r 1) := by
      have hc1 : ⌊cfRem (Real.tan (1 / 6)) 1⌋ = 5 := cfCoeff_one_eq
      change (cfRem (Real.tan (1 / 6)) 1 - (⌊cfRem (Real.tan (1 / 6)) 1⌋ : ℝ))⁻¹ = _
      rw [hc1, cfRem_one_eq]
      rw [show (5 : ℝ) + (1 - r 1) - (5 : ℤ) = 1 - r 1 by norm_num]
      have hne : (1 - r 1 : ℝ) ≠ 0 := by linarith [r_lt_half 1]
      field_simp
      ring
    refine ⟨by simpa using h2, ?_⟩
    have hu0 : 0 ≤ r 1 / (1 - r 1) :=
      div_nonneg (r_pos 1).le (by linarith [r_lt_half 1])
    have hu1 : r 1 / (1 - r 1) < 1 := by
      rw [div_lt_one (by linarith [r_lt_half 1])]
      linarith [r_lt_half 1]
    have hc2 : ⌊cfRem (Real.tan (1 / 6)) 2⌋ = 1 := by
      rw [h2]
      simpa using floor_add_unit (k := 1) (u := r 1 / (1 - r 1)) hu0 hu1
    change (cfRem (Real.tan (1 / 6)) 2 - (⌊cfRem (Real.tan (1 / 6)) 2⌋ : ℝ))⁻¹ = _
    rw [hc2, h2]
    have hne1 : r 1 ≠ 0 := (r_pos 1).ne'
    have hne2 : (1 - r 1 : ℝ) ≠ 0 := by linarith [r_lt_half 1]
    have hinv : (r 1 / (1 - r 1))⁻¹ = (r 1)⁻¹ - 1 := by
      field_simp
    rw [show (1 : ℝ) + r 1 / (1 - r 1) - (1 : ℤ) = r 1 / (1 - r 1) by norm_num, hinv, inv_r 1]
    norm_num
    ring
  | succ k hk ih =>
    have hodd_k := ih.2
    have hc_odd : ⌊cfRem (Real.tan (1 / 6)) (2 * k + 1)⌋ = 12 * (k : ℤ) + 4 := by
      rw [hodd_k]
      have h := floor_add_unit (k := 12 * (k : ℤ) + 4) (u := 1 - r (k + 1))
        (by linarith [r_lt_half (k + 1)]) (by linarith [r_pos (k + 1)])
      simpa [Int.cast_add, Int.cast_mul] using h
    have heven : cfRem (Real.tan (1 / 6)) (2 * (k + 1)) = 1 + r (k + 1) / (1 - r (k + 1)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      change (cfRem (Real.tan (1 / 6)) (2 * k + 1) -
        (⌊cfRem (Real.tan (1 / 6)) (2 * k + 1)⌋ : ℝ))⁻¹ = _
      rw [hc_odd, hodd_k]
      rw [show (12 * (k : ℝ) + 4) + (1 - r (k + 1)) - ((12 * (k : ℤ) + 4 : ℤ) : ℝ) =
        1 - r (k + 1) by push_cast; ring]
      have hne : (1 - r (k + 1) : ℝ) ≠ 0 := by linarith [r_lt_half (k + 1)]
      field_simp
      ring
    refine ⟨heven, ?_⟩
    have hu0 : 0 ≤ r (k + 1) / (1 - r (k + 1)) :=
      div_nonneg (r_pos (k + 1)).le (by linarith [r_lt_half (k + 1)])
    have hu1 : r (k + 1) / (1 - r (k + 1)) < 1 := by
      rw [div_lt_one (by linarith [r_lt_half (k + 1)])]
      linarith [r_lt_half (k + 1)]
    have hc_even : ⌊cfRem (Real.tan (1 / 6)) (2 * (k + 1))⌋ = 1 := by
      rw [heven]
      simpa using floor_add_unit (k := 1) (u := r (k + 1) / (1 - r (k + 1))) hu0 hu1
    change (cfRem (Real.tan (1 / 6)) (2 * (k + 1)) -
      (⌊cfRem (Real.tan (1 / 6)) (2 * (k + 1))⌋ : ℝ))⁻¹ = _
    rw [hc_even, heven]
    have hne1 : r (k + 1) ≠ 0 := (r_pos (k + 1)).ne'
    have hne2 : (1 - r (k + 1) : ℝ) ≠ 0 := by linarith [r_lt_half (k + 1)]
    have hinv : (r (k + 1) / (1 - r (k + 1)))⁻¹ = (r (k + 1))⁻¹ - 1 := by
      field_simp
    rw [show (1 : ℝ) + r (k + 1) / (1 - r (k + 1)) - (1 : ℤ) = r (k + 1) / (1 - r (k + 1)) by
      norm_num, hinv, inv_r (k + 1)]
    push_cast
    ring

private lemma cfCoeff_even_eq (n : ℕ) (hn : 1 ≤ n) :
    cfCoeff (Real.tan (1 / 6)) (2 * n) = 1 := by
  unfold cfCoeff
  rw [(cfRem_even_and_odd n hn).1]
  have hu0 : 0 ≤ r n / (1 - r n) :=
    div_nonneg (r_pos n).le (by linarith [r_lt_half n])
  have hu1 : r n / (1 - r n) < 1 := by
    rw [div_lt_one (by linarith [r_lt_half n])]
    linarith [r_lt_half n]
  simpa using floor_add_unit (k := 1) (u := r n / (1 - r n)) hu0 hu1

private lemma cfCoeff_odd_eq (n : ℕ) (hn : 1 ≤ n) :
    cfCoeff (Real.tan (1 / 6)) (2 * n + 1) = 12 * (n : ℤ) + 4 := by
  unfold cfCoeff
  rw [(cfRem_even_and_odd n hn).2]
  have h := floor_add_unit (k := 12 * (n : ℤ) + 4) (u := 1 - r (n + 1))
    (by linarith [r_lt_half (n + 1)]) (by linarith [r_pos (n + 1)])
  simpa [Int.cast_add, Int.cast_mul] using h

private lemma cfCoeff_parity_formula (n : ℕ) (hn : 2 ≤ n) :
    2 * cfCoeff (Real.tan (1 / 6)) n =
      -1 + 3 * (-1 : ℤ) ^ n - 6 * (-1 + (-1 : ℤ) ^ n) * (n : ℤ) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    rw [show k + k = 2 * k by omega, cfCoeff_even_eq k hk]
    have hpow : (-1 : ℤ) ^ (2 * k) = 1 := by simp [pow_mul]
    rw [hpow]
    ring
  · have hk : 1 ≤ k := by omega
    rw [cfCoeff_odd_eq k hk]
    have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
    rw [hpow]
    push_cast
    ring

private lemma cfCoeff_recurrence (n : ℕ) (hn : 6 ≤ n) :
    cfCoeff (Real.tan (1 / 6)) n =
      2 * cfCoeff (Real.tan (1 / 6)) (n - 2) - cfCoeff (Real.tan (1 / 6)) (n - 4) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 3 ≤ k := by omega
    rw [show k + k = 2 * k by omega,
      show 2 * k - 2 = 2 * (k - 1) by omega,
      show 2 * k - 4 = 2 * (k - 2) by omega,
      cfCoeff_even_eq k (by omega),
      cfCoeff_even_eq (k - 1) (by omega),
      cfCoeff_even_eq (k - 2) (by omega)]
    ring
  · have hk : 3 ≤ k := by omega
    rw [show 2 * k + 1 - 2 = 2 * (k - 1) + 1 by omega,
      show 2 * k + 1 - 4 = 2 * (k - 2) + 1 by omega,
      cfCoeff_odd_eq k (by omega),
      cfCoeff_odd_eq (k - 1) (by omega),
      cfCoeff_odd_eq (k - 2) (by omega)]
    have h1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have h2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
    rw [h1, h2]
    ring

end OMA.A019429Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a019429.main := by
  exact ⟨OMA.A019429Proof.cfCoeff_zero_eq,
    OMA.A019429Proof.cfCoeff_one_eq,
    OMA.A019429Proof.cfCoeff_even_eq,
    OMA.A019429Proof.cfCoeff_odd_eq,
    OMA.A019429Proof.cfCoeff_parity_formula,
    OMA.A019429Proof.cfCoeff_recurrence⟩
