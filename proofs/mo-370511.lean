import Mathlib
import OMAStatements.S_mo_370511



/-!
# A signed combinatorial interpretation for Möbius-poly-Bernoulli numbers

Source: https://mathoverflow.net/questions/370511
Credit: @Venkat-RJ

The question asks for a combinatorial interpretation of the displayed coefficients.
This translation proposes one explicit weighted interpretation, for every integer
polylogarithm index, positive modulus and nonnegative degree. A label set is
split into a distinguished block and two ordered lists of nonempty blocks.
The split operator chooses actual subsets by their binomial multiplicities.
A signed rational interpretation is necessary for general n: the constant
coefficient is Euler's totient divided by n. All quantifiers and both sides
of the coefficient identity are visible below.
-/
open Finset PowerSeries
open scoped ArithmeticFunction.Moebius

namespace OMA.S_mo_370511

private lemma labels_mul (f g : Series) : labels (f*g) = split (labels f) (labels g) := by
  funext k
  unfold labels split
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have h : ((k.choose j : ℕ) : ℚ) * j.factorial * (k-j).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
  rw [← h]
  ring

private lemma labels_pow (f : Series) (j : ℕ) :
    labels (f^j) = lists (labels f) j := by
  induction j with
  | zero =>
    funext k
    cases k with
    | zero => simp [labels, lists, coeff_one]
    | succ k => simp [labels, lists, coeff_one]
  | succ j ih =>
    rw [pow_succ, labels_mul, ih]
    rfl

private lemma labels_gap (e : ℚ) : labels (gap e) = firstBlock e := by
  funext k
  cases k with
  | zero => simp [labels, gap, firstBlock]
  | succ k =>
    simp only [labels, gap, firstBlock, map_sub, coeff_one, coeff_mk, Nat.succ_ne_zero,
      if_false, zero_sub]
    have h : (↑(k+1).factorial : ℚ) ≠ 0 := by positivity
    field_simp

private lemma labels_removeT_gap (e : ℚ) :
    labels (removeT (gap e)) = distinguished e := by
  funext k
  simp only [labels, removeT, gap, distinguished, coeff_mk, map_sub, coeff_one,
    Nat.succ_ne_zero, if_false, zero_sub, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h : (↑k.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma gap_zero (e : ℚ) : constantCoeff (gap e) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [gap]

private lemma removeT_gap_const (d : ℚ) : constantCoeff (removeT (gap d)) = d := by
  simpa [labels, distinguished, coeff_zero_eq_constantCoeff_apply] using
    congrFun (labels_removeT_gap d) 0

private noncomputable def correction (d : ℚ) : Series := 1 - C d⁻¹ * removeT (gap d)

private lemma correction_const {d : ℚ} (hd : d ≠ 0) :
    constantCoeff (correction d) = 0 := by simp [correction, removeT_gap_const, hd]

private lemma labels_correction {d : ℚ} (hd : d ≠ 0) :
    labels (correction d) = correctionBlock d := by
  funext k
  have he := congrFun (labels_removeT_gap d) k
  cases k with
  | zero => simp [correctionBlock, labels, coeff_zero_eq_constantCoeff_apply, correction_const hd]
  | succ k =>
    simp only [correction, labels, map_sub, coeff_one, coeff_C_mul, Nat.succ_ne_zero,
      if_false, zero_sub, correctionBlock] at *
    calc
      _ = -d⁻¹ * ((↑(k+1).factorial : ℚ) * coeff (k+1) (removeT (gap d))) := by ring
      _ = _ := by rw [he]; unfold distinguished; field_simp

private lemma coeff_mul_pow_vanish (g q : Series) (hq : constantCoeff q = 0)
    {r j : ℕ} (hr : r < j) : coeff r (g * q^j) = 0 := by
  obtain ⟨v, hv⟩ := X_dvd_iff.mpr hq
  rw [hv, mul_pow, show g * ((X : Series)^j * v^j) = X^j * (g*v^j) by rw [← mul_assoc, mul_comm g, mul_assoc],
    coeff_X_pow_mul', if_neg (Nat.not_le.mpr hr)]

private lemma coeff_pow_vanish (q : Series) (hq : constantCoeff q = 0)
    {r j : ℕ} (hr : r < j) : coeff r (q^j) = 0 := by
  simpa only [one_mul] using coeff_mul_pow_vanish 1 q hq hr

private lemma polylog_labels (m : ℤ) (e : ℚ) {k r : ℕ} (hr : r ≤ k) :
    labels (polylogFactor m (gap e)) r =
      ∑ j ∈ range (k+1), lists (firstBlock e) j r / ((j+1 : ℕ) : ℚ)^m := by
  rw [labels, polylogFactor, coeff_mk, mul_sum]
  calc
    _ = ∑ j ∈ range (k+1), (↑r.factorial : ℚ) *
      (coeff r (gap e ^ j) / ((j + 1 : ℕ) : ℚ)^m) := by
        refine sum_subset (range_mono (Nat.succ_le_succ hr)) ?_
        intro j _ hj
        have hj' : r < j := by simp only [mem_range] at hj; omega
        rw [coeff_pow_vanish _ (gap_zero e) hj', zero_div, mul_zero]
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [← mul_div_assoc, ← labels, labels_pow, labels_gap]

private lemma coeff_inverse (d : ℚ) (hd : d ≠ 0) {k r : ℕ} (hr : r ≤ k) :
    coeff r (removeT (gap d))⁻¹ =
      (∑ j ∈ range (k+1), coeff r (correction d ^ j)) / d := by
  let A := removeT (gap d)
  let Q := correction d
  let S : Series := ∑ j ∈ range (k+1), Q^j
  have hcc : constantCoeff A ≠ 0 := by simpa [A, removeT_gap_const] using hd
  have hgeom : (S * C d⁻¹) * A = 1 - Q^(k+1) := by
    rw [mul_assoc, show C d⁻¹ * A = 1-Q by simp [Q, correction, A]]
    exact geom_sum_mul_neg Q (k+1)
  have he : S * C d⁻¹ = A⁻¹ - A⁻¹ * Q^(k+1) := by
    calc
      _ = ((S * C d⁻¹) * A) * A⁻¹ := by rw [mul_assoc, PowerSeries.mul_inv_cancel _ hcc, mul_one]
      _ = _ := by rw [hgeom, sub_mul, one_mul, mul_comm (Q^(k+1))]
  have h := congrArg (coeff r) he
  rw [map_sub, coeff_mul_pow_vanish _ _ (correction_const hd) (Nat.lt_succ_of_le hr),
    sub_zero, coeff_mul_C] at h
  simpa [S, Q, A, div_eq_mul_inv, map_sum] using h.symm

private lemma inverse_labels (d : ℚ) (hd : d ≠ 0) {k r : ℕ} (hr : r ≤ k) :
    labels (removeT (gap d))⁻¹ r =
      (∑ h ∈ range (k+1), lists (correctionBlock d) h r) / d := by
  rw [labels, coeff_inverse d hd hr, ← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← labels, labels_pow, labels_correction hd]

private lemma split_congr_to (f g f' g' : ℕ → ℚ) {k : ℕ}
    (hf : ∀ r ≤ k, f r = f' r) (hg : ∀ r ≤ k, g r = g' r) :
    split f g k = split f' g' k := by
  unfold split
  apply sum_congr rfl
  intro j hj
  rw [hf _ (Nat.lt_succ_iff.mp (mem_range.mp hj)), hg _ (Nat.sub_le _ _)]

private lemma divisor_labels (m : ℤ) (e d : ℚ) (hd : d ≠ 0) (k : ℕ) :
    labels (divisorSeries m e d) k = countOne m e d k := by
  rw [divisorSeries, labels_mul, labels_mul, labels_removeT_gap, countOne]
  apply split_congr_to
  · intro r hr
    apply split_congr_to
    · intro s _; rfl
    · intro s hs
      exact polylog_labels m e (hs.trans hr)
  · intro r hr
    exact inverse_labels d hd hr

theorem solution_proof : ∀ (m : ℤ) (n k : ℕ), 0 < n →
    labels (generatingSeries m n) k = ∑ d ∈ n.divisors, countOne m (μ d) d k := by
  intro m n k hn
  simp only [labels, generatingSeries, map_sum, mul_sum]
  apply sum_congr rfl
  intro d hd
  exact divisor_labels m (μ d) d (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne') k

end OMA.S_mo_370511

open OMA.S_mo_370511 in
theorem OMA.solution : type_of% @OMA.S_mo_370511.main := by
  exact solution_proof
