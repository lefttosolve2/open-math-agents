import OMAStatements.S_oeis_a368235
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

-- Credit: @tczyzycki

/-! The vertical-line zero conjecture for OEIS A171128, proved using
Gauss–Lucas on a power of the auxiliary quadratic. -/

namespace OMA.A171128

open Polynomial Set

private noncomputable def quadratic (b : ℂ) : ℂ[X] := X ^ 2 + (C b * X + 1)

/-- Evaluation of the row polynomial `R(n,z)` in OEIS A171128. -/
noncomputable def rowEval (n : ℕ) (z : ℂ) : ℂ := ((quadratic (1 + z)) ^ n).coeff n

private def halfPlane (b : ℂ) : Set ℂ := {w | b.re * w.re < 0}

private theorem halfPlane_convex (b : ℂ) : Convex ℝ (halfPlane b) := by
  change Convex ℝ ((b.re • Complex.reLm) ⁻¹' Iio 0)
  exact (convex_Iio (𝕜 := ℝ) (0 : ℝ)).linear_preimage (b.re • Complex.reLm)

private theorem quadratic_root_in_halfPlane {b w : ℂ} (hb : b.re ≠ 0)
    (hw : (quadratic b).eval w = 0) : w ∈ halfPlane b := by
  simp only [quadratic, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one] at hw
  have hw0 : w ≠ 0 := by
    intro h
    simp [h] at hw
  have hsum : w + b + w⁻¹ = 0 := by
    field_simp [hw0]
    linear_combination hw
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.inv_re, Complex.zero_re] at hre
  have hfactor : w.re * (1 + 1 / Complex.normSq w) = -b.re := by
    rw [mul_add, mul_one, mul_one_div]
    linarith
  have hsign : b.re * w.re * (1 + 1 / Complex.normSq w) = -(b.re ^ 2) := by
    rw [mul_assoc, hfactor]
    ring
  change b.re * w.re < 0
  by_contra! h
  have hdiv := div_nonneg zero_le_one (Complex.normSq_nonneg w)
  have hn := mul_nonneg h (add_nonneg zero_le_one hdiv)
  linarith [sq_pos_of_ne_zero hb]

private theorem iterate_roots_subset {s : Set ℂ} (hs : Convex ℝ s) {p : ℂ[X]}
    (hp : p.rootSet ℂ ⊆ s) (k : ℕ) : (derivative^[k] p).rootSet ℂ ⊆ s := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro w hw
    have hdeg : 0 < (derivative^[k] p).degree := by
      by_contra! hle
      have hzero : (derivative^[k] p).derivative = 0 :=
        derivative_eq_zero.mpr (natDegree_eq_zero_iff_degree_le_zero.mpr hle)
      exact (mem_rootSet.mp hw).1 hzero
    exact convexHull_min ih hs (rootSet_derivative_subset_convexHull_rootSet hdeg hw)

private theorem lower_degree (b : ℂ) : (C b * X + 1 : ℂ[X]).degree < 2 := by
  calc
    _ ≤ 1 := degree_add_le_of_degree_le (degree_C_mul_X_le b) (by simp)
    _ < 2 := by norm_num

private theorem quad_monic (b : ℂ) : (quadratic b).Monic := monic_X_pow_add (lower_degree b)

private theorem quad_degree (b : ℂ) : (quadratic b).natDegree = 2 := by
  unfold quadratic
  have h : (C b * X + 1 : ℂ[X]).degree < (X ^ 2 : ℂ[X]).degree := by
    simpa using lower_degree b
  rw [natDegree_add_eq_left_of_degree_lt h]
  simp

private theorem iterate_quad_pow_ne_zero (n : ℕ) (b : ℂ) :
    derivative^[n] (quadratic b ^ n) ≠ 0 := by
  have hm : (quadratic b ^ n).Monic := (quad_monic b).pow n
  have hdeg : (quadratic b ^ n).natDegree = n + n := by
    rw [(quad_monic b).natDegree_pow, quad_degree]
    omega
  have hcoeff : (quadratic b ^ n).coeff (n + n) = 1 := by
    rw [← hdeg]
    exact hm
  have hn : 0 < (n + n).descFactorial n := Nat.descFactorial_pos.mpr (by omega)
  intro h
  have hc := congrArg (fun p : ℂ[X] => p.coeff n) h
  rw [coeff_iterate_derivative, hcoeff, coeff_zero, nsmul_eq_mul, mul_one] at hc
  exact hn.ne' (by exact_mod_cast hc)

/-- The zeros of every row polynomial of A171128 lie on `Re z = -1`. -/
theorem zeros_re_eq_neg_one (n : ℕ) (z : ℂ) (hz : rowEval n z = 0) : z.re = -1 := by
  let b := 1 + z
  suffices hb : b.re = 0 by
    change (1 + z).re = 0 at hb
    simp only [Complex.add_re, Complex.one_re] at hb
    linarith
  by_contra hb
  have hroots : (quadratic b ^ n).rootSet ℂ ⊆ halfPlane b := by
    intro w hw
    rw [mem_rootSet, coe_aeval_eq_eval, eval_pow] at hw
    apply quadratic_root_in_halfPlane hb
    by_contra hne
    exact pow_ne_zero n hne hw.2
  have heval : (derivative^[n] (quadratic b ^ n)).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add]
    change ((n.descFactorial n) • rowEval n z) = 0
    rw [hz, smul_zero]
  have hzero : (0 : ℂ) ∈ (derivative^[n] (quadratic b ^ n)).rootSet ℂ :=
    mem_rootSet.mpr ⟨iterate_quad_pow_ne_zero n b, by simpa [coe_aeval_eq_eval] using heval⟩
  have h := iterate_roots_subset (halfPlane_convex b) hroots n hzero
  change b.re * (0 : ℂ).re < 0 at h
  simp at h

end OMA.A171128

/-! The row polynomials in OEIS A368235 are an affine rescaling of the row
polynomials in A171128. -/

namespace OMA.A368235

open Finset Polynomial

/-- Evaluation using the coefficient formula in OEIS A368235. -/
noncomputable def rowEval (n : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ range (n + 1), (n.factorial : ℂ) * (2 : ℂ) ^ ((2 : ℤ) * k - n) *
    (n.choose k : ℂ) * ((2 * (n - k)).choose (n - k) : ℂ) * x ^ k

private theorem central_trinomial_expand (n : ℕ) (t : ℂ) :
    A171128.rowEval n (1 + t) =
      ∑ k ∈ range (n + 1), (n.choose k : ℂ) * ((2 * (n - k)).choose (n - k) : ℂ) * t ^ k := by
  change ((X ^ 2 + (C (1 + (1 + t)) * X + 1)) ^ n : ℂ[X]).coeff n = _
  have hbase : (X ^ 2 + (C (1 + (1 + t)) * X + 1) : ℂ[X]) = C t * X + (1 + X) ^ 2 := by
    simp only [C_add, C_1]
    ring
  rw [hbase, add_pow, finsetSum_coeff]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hterm : ((C t * X) ^ k * ((1 + X) ^ 2) ^ (n - k) * (n.choose k : ℂ[X])) =
      C ((n.choose k : ℂ) * t^k) * (((1 + X) ^ (2 * (n - k))) * X ^ k) := by
    rw [← C_eq_natCast, mul_pow, ← C_pow, ← pow_mul, C_mul]
    ring
  rw [hterm, coeff_C_mul, coeff_mul_X_pow', if_pos hkn, coeff_one_add_X_pow]
  ring

private theorem two_pow_scale (n k : ℕ) :
    (2 : ℂ) ^ ((2 : ℤ) * k - n) = (4 : ℂ) ^ k / (2 : ℂ) ^ n := by
  rw [zpow_sub₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_mul, zpow_natCast, zpow_natCast]
  norm_num

/-- The OEIS coefficient formula agrees with an affine rescaling of A171128. -/
theorem row_eval_eq (n : ℕ) (x : ℂ) :
    rowEval n x = ((n.factorial : ℂ) / (2 : ℂ)^n) * A171128.rowEval n (1 + 4*x) := by
  rw [rowEval, central_trinomial_expand, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [two_pow_scale, mul_pow]
  simp only [div_eq_mul_inv]
  ring

/-- Peter Bala's zero-location conjecture for all rows of A368235. -/
theorem zeros_re_eq_half (n : ℕ) (z : ℂ) (hz : rowEval n (-z) = 0) : z.re = 1 / 2 := by
  rw [row_eval_eq] at hz
  have hfact : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hscale : (n.factorial : ℂ) / (2 : ℂ)^n ≠ 0 :=
    div_ne_zero hfact (pow_ne_zero _ (by norm_num))
  have hw := A171128.zeros_re_eq_neg_one n _ ((mul_eq_zero.mp hz).resolve_left hscale)
  simp [Complex.add_re, Complex.mul_re] at hw
  linarith


private theorem official_eval (n : ℕ) (z : ℂ) :
    aeval z (S_oeis_a368235.R n) = rowEval n z := by
  unfold S_oeis_a368235.R rowEval
  simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X]
  apply sum_congr rfl
  intro k hk
  unfold S_oeis_a368235.T
  rw [show 2 * n - 2 * k = 2 * (n - k) by omega, two_pow_scale]
  push_cast
  norm_num <;> ring_nf <;> simp

end OMA.A368235

theorem OMA.solution : type_of% @OMA.S_oeis_a368235.main := by
  intro n z hz
  rw [OMA.A368235.official_eval] at hz
  exact OMA.A368235.zeros_re_eq_half n z hz
