import OMAReductions.R_wpc_zeta_5_irrational_R2

-- Step H3 of reductions/wpc-zeta-5-irrational.R2.lean: (2.9) and Proposition 6.3 of A. Fauzan,
-- zeta(5) is irrational (Zenodo, 17 September 2026), given Lemma 6.1.
-- Lean code adapted from mo271/Zeta5 by Moritz Firsching (Apache-2.0), the formalization of Fauzan's proof.
-- Changes: merged into one file, ported to Lean 4.33.1 and Mathlib 0df444a3, Lemma 6.1 taken as the
-- hypothesis of the step, attributes and options the checker refuses removed. Licensed under the Apache License 2.0.


-- ===== module Apery.Constants
section

/-!
# Numerical constants of the paper

`U` of (6.4), `A*` of (5.19), `A_M` of (5.20), the displayed value `A₂₀₀` of Appendix B.3,
the identity (5.20) at `M = 200` and the margin (7.2), both checked by `norm_num`.
-/

namespace Apery

/-- The constant `U` of Lemma 6.1 / (6.4). -/
def U : ℚ := -2733991 / 2000000

/-- The constant `A*` of (5.19). -/
def Astar : ℚ := 9928298118277006344769 / 7535670527041937280000

/-- `A_M` of (5.20), with `λ = 37/40`. -/
def A (M : ℚ) : ℚ := Astar + 7 * (37 / 40) / M - (2923 / 240 - 1 / 4) / M ^ 2 + 32 / M ^ 3

/-- The value `A₂₀₀` displayed in Appendix B.3. -/
def A200 : ℚ := 127125602969131786927559 / 94195881588024216000000

lemma A_200_eq : A 200 = A200 := by
  unfold A Astar A200; norm_num

/-- The rational margin (7.2): `-1600 (A₂₀₀ + U) > 139 / 5`. -/
lemma margin : (139 : ℚ) / 5 < -1600 * (A200 + U) := by
  unfold A200 U; norm_num

/-- The normalisation constant proved here (`Apery.Growth`): `limsup K⁻² log m_K ≤ A_eff`.
It is weaker than the paper's `A₂₀₀`, but still below `-U`. -/
def Aeff : ℚ := 136 / 100

/-- The margin used for irrationality: `A_eff + U < 0`. -/
lemma Aeff_margin : Aeff + U < 0 := by
  unfold Aeff U; norm_num

/-- `K = 40 n` as a real number. -/
noncomputable abbrev Kr (n : ℕ) : ℝ := 40 * (n : ℝ)

end Apery

end

-- ===== module Apery.Construction
section

/-!
# The Hankel determinant construction of the paper "ζ(5) is irrational"

This file *defines* (in Lean) the objects of Section 2.1 of the paper
"ζ(5) is irrational" (A. Fauzan, 17 September 2026):

* the polynomials `D_m(t) = ∏_{j=1}^m (t + j²)`;
* the `ℚ`-linear functional `μ_X`, given on monomials by (2.2) and on the simple poles
  `1/(t + j²)` by (2.3), extended to `P / D_K` by polynomial division and partial fractions;
* the Hankel matrix `G_K(X)` of (2.4), its determinant `Δ_K(X)`, the scalar `S_K` of (2.5)
  and `F_K = S_K Δ_K`.

Throughout, `K = 40 n`, `N = 3 n`, `h = 37 n` as in (2.1).

**Convention.** Two polynomial rings `ℚ[X]` occur: the paper's variable `t` (the argument of the
rational functions the functional is applied to) and the paper's indeterminate `X` (the
value of the functional is affine in `X`). Both are represented by `Polynomial ℚ`; the
docstrings say which is which.

Nothing is proved about these objects here; see `Apery.MainEstimate` for the main estimate.
-/

open Polynomial Finset

namespace Apery

/-- `D_m(t) = ∏_{j=1}^m (t + j²)`, a monic polynomial in `t`. -/
noncomputable def D (m : ℕ) : ℚ[X] := ∏ j ∈ Icc 1 m, (X + C ((j : ℚ) ^ 2))

/-- The polynomial moments (2.2): `μ(t^e) = (-1)^e B_{2e+2} (2e+3)(2e+4)(2e+5) / 24`.
Mathlib's `bernoulli` uses the convention `B₁ = -1/2`, as does the paper. -/
def μmono (e : ℕ) : ℚ :=
  (-1) ^ e * _root_.bernoulli (2 * e + 2) * ((2 * e + 3) * (2 * e + 4) * (2 * e + 5)) / 24

/-- `μ` on polynomials in `t`, extended `ℚ`-linearly from the monomials. -/
noncomputable def μpoly (P : ℚ[X]) : ℚ := P.sum fun e c => c * μmono e

/-- The generalized harmonic number `H_j^{(5)} = ∑_{v=1}^j v⁻⁵`. -/
def H5 (j : ℕ) : ℚ := ∑ v ∈ Icc 1 j, 1 / (v : ℚ) ^ 5

/-- The pole values (2.3), as polynomials in the indeterminate `X`:
`μ_X(1/(t + j²)) = j⁴ (X - H_j^{(5)}) - 1/4 + 1/(2j)`. -/
noncomputable def poleValue (j : ℕ) : ℚ[X] :=
  C ((j : ℚ) ^ 4) * (X - C (H5 j)) - C (1 / 4) + C (1 / (2 * (j : ℚ)))

/-- `μ_X(P(t) / D_K(t))` for a polynomial `P` in `t`, as a polynomial in `X`.
Since `D_K` is monic with the simple roots `t = -j²` (`1 ≤ j ≤ K`),
`P / D_K = (P /ₘ D_K) + ∑_j (P(-j²) / D_K'(-j²)) / (t + j²)`, and `μ_X` is applied termwise. -/
noncomputable def μX (K : ℕ) (P : ℚ[X]) : ℚ[X] :=
  C (μpoly (P /ₘ D K)) +
    ∑ j ∈ Icc 1 K,
      C (P.eval (-(j : ℚ) ^ 2) / (derivative (D K)).eval (-(j : ℚ) ^ 2)) * poleValue j

/-- The `h × h` Hankel matrix `G_K(X)` of (2.4), whose `(i, j)` entry is
`μ_X (D_N(t)^6 t^(i+j) / D_K(t))`, with `K = 40 n`, `N = 3 n`, `h = 37 n`. -/
noncomputable def G (n : ℕ) : Matrix (Fin (37 * n)) (Fin (37 * n)) ℚ[X] :=
  fun i j => μX (40 * n) (D (3 * n) ^ 6 * X ^ ((i : ℕ) + (j : ℕ)))

/-- `Δ_K(X) = det G_K(X)`, a polynomial in `X` (of degree `h`, by (2.9)). -/
noncomputable def Δ (n : ℕ) : ℚ[X] := (G n).det

/-- The scalar `S_K` of (2.5). -/
noncomputable def S (n : ℕ) : ℚ :=
  ((40 * n).factorial : ℚ) ^ (2 * (37 * n)) * 4 ^ (37 * n - 1) /
    (((3 * n).factorial : ℚ) ^ (12 * (37 * n)) *
      ∏ i ∈ Icc 1 (37 * n - 1), ((2 * i).factorial : ℚ) ^ 2)

/-- `F_K = S_K Δ_K` of (2.5). -/
noncomputable def F (n : ℕ) : ℚ[X] := C (S n) * Δ n

end Apery

end

-- ===== module Apery.Degree
section

/-!
# The degree of `Δ_K` and `F_K` — formula (2.9) of the paper

The entries of `G_K(X)` are affine in `X`; the coefficient of `X^h` in `Δ_K = det G_K` is the
determinant of the matrix of `X`-coefficients, which is `Vᵀ diag(w) V` for the Vandermonde
matrix `V` of the nodes `-j²`, `N < j ≤ K`, with nonzero weights `w`. Hence `deg Δ_K = h`.
-/

open Polynomial Matrix Finset

namespace Apery

lemma coeff_det_of_natDegree_le_one {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R[X]) (hM : ∀ i j, (M i j).natDegree ≤ 1) :
    (M.det).coeff n = (Matrix.of fun i j => (M i j).coeff 1).det ∧ M.det.natDegree ≤ n := by
  constructor
  · rw [det_apply', det_apply', finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hc := coeff_prod_of_natDegree_le (s := Finset.univ) (f := fun i => M (σ i) i) (n := 1)
      (fun i _ => hM _ _)
    simp only [Finset.card_univ, Fintype.card_fin, mul_one] at hc
    rw [← C_eq_intCast, coeff_C_mul, hc]
    simp
  · rw [det_apply']
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_intCast, zero_add]
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ i : Fin n, (M (σ i) i).natDegree ≤ ∑ i : Fin n, 1 := Finset.sum_le_sum fun i _ => hM _ _
      _ = n := by simp


noncomputable def res (K : ℕ) (P : ℚ[X]) (j : ℕ) : ℚ :=
  P.eval (-(j : ℚ) ^ 2) / (derivative (D K)).eval (-(j : ℚ) ^ 2)

lemma poleValue_eq (j : ℕ) : poleValue j =
    C ((j : ℚ) ^ 4) * X + C (-(j : ℚ) ^ 4 * H5 j - 1 / 4 + 1 / (2 * (j : ℚ))) := by
  simp only [poleValue, C_add, C_sub, C_mul, C_neg, C_pow]
  ring

lemma μX_eq (K : ℕ) (P : ℚ[X]) : μX K P =
    C (∑ j ∈ Icc 1 K, res K P j * (j : ℚ) ^ 4) * X +
    C (μpoly (P /ₘ D K) +
      ∑ j ∈ Icc 1 K, res K P j * (-(j : ℚ) ^ 4 * H5 j - 1 / 4 + 1 / (2 * (j : ℚ)))) := by
  simp only [μX, res, poleValue_eq, mul_add, ← mul_assoc, ← C_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← map_sum, C_add]
  ring

lemma natDegree_μX_le (K : ℕ) (P : ℚ[X]) : (μX K P).natDegree ≤ 1 := by
  rw [μX_eq]
  compute_degree!

lemma coeff_μX_one (K : ℕ) (P : ℚ[X]) :
    (μX K P).coeff 1 = ∑ j ∈ Icc 1 K, res K P j * (j : ℚ) ^ 4 := by
  rw [μX_eq]
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, mul_one, one_ne_zero, ite_false, add_zero]

lemma eval_D (m : ℕ) (x : ℚ) : (D m).eval x = ∏ j ∈ Icc 1 m, (x + (j : ℚ) ^ 2) := by
  simp [D, eval_prod]

lemma eval_D_eq_zero {m j : ℕ} (hj : j ∈ Icc 1 m) : (D m).eval (-(j : ℚ) ^ 2) = 0 := by
  rw [eval_D]
  exact Finset.prod_eq_zero hj (by ring)

lemma eval_D_ne_zero {m j : ℕ} (hj : m < j) : (D m).eval (-(j : ℚ) ^ 2) ≠ 0 := by
  rw [eval_D]
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  have h1 : (i : ℚ) < j := by exact_mod_cast (by omega : i < j)
  have h2 : (0 : ℚ) ≤ i := by positivity
  nlinarith

lemma eval_derivative_D {K j : ℕ} (hj : j ∈ Icc 1 K) :
    (derivative (D K)).eval (-(j : ℚ) ^ 2) = ∏ i ∈ (Icc 1 K).erase j, ((i : ℚ) ^ 2 - (j : ℚ) ^ 2) := by
  rw [D, derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single j]
  · simp only [derivative_add, derivative_X, derivative_C, add_zero, eval_mul, eval_one, mul_one,
      eval_prod, eval_add, eval_X, eval_C]
    exact Finset.prod_congr rfl fun i _ => by ring
  · intro b _ hb
    rw [eval_mul, eval_prod]
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb.symm, hj⟩) (by simp)) _
  · intro h; exact absurd hj h

lemma eval_derivative_D_ne_zero {K j : ℕ} (hj : j ∈ Icc 1 K) :
    (derivative (D K)).eval (-(j : ℚ) ^ 2) ≠ 0 := by
  rw [eval_derivative_D hj]
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hi).1
  have : (i : ℚ) ≠ j := by exact_mod_cast hij
  have h0i : (0 : ℚ) ≤ i := by positivity
  have h0j : (0 : ℚ) ≤ j := by positivity
  intro h
  have hfac : ((i : ℚ) - j) * ((i : ℚ) + j) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h' | h'
  · exact this (by linarith)
  · have hj1 : (1 : ℚ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    linarith

/-- Reindexing: a sum over `Icc 1 K` whose terms vanish on `Icc 1 N` is a sum over
`k : Fin (K - N)` of the terms at `N + 1 + k`. -/
lemma sum_Icc_eq_sum_fin (N K : ℕ) (hNK : N ≤ K) (f : ℕ → ℚ) (hf : ∀ j ∈ Icc 1 N, f j = 0) :
    ∑ j ∈ Icc 1 K, f j = ∑ k : Fin (K - N), f (N + 1 + k) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (N + 1 + k)) (K - N)]
  have h1 := Finset.sum_Ico_eq_sum_range f (N + 1) (K + 1)
  rw [show K + 1 - (N + 1) = K - N by omega] at h1
  rw [← h1]
  have h2 : Icc 1 K = Ico 1 (K + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h2, ← Finset.sum_Ico_consecutive f (show 1 ≤ N + 1 by omega) (show N + 1 ≤ K + 1 by omega)]
  rw [Finset.sum_eq_zero (fun j hj => hf j ?_), zero_add]
  rw [Finset.mem_Ico] at hj
  rw [Finset.mem_Icc]; omega

/-- The nodes `x_k = -(N + 1 + k)²`, `k < h`. -/
noncomputable def node (n : ℕ) (k : Fin (37 * n)) : ℚ := -((3 * n + 1 + (k : ℕ) : ℕ) : ℚ) ^ 2

/-- The weights `w_k = D_N(x_k)^6 (N + 1 + k)^4 / D_K'(x_k)`. -/
noncomputable def weight (n : ℕ) (k : Fin (37 * n)) : ℚ :=
  (D (3 * n)).eval (node n k) ^ 6 * ((3 * n + 1 + (k : ℕ) : ℕ) : ℚ) ^ 4 /
    (derivative (D (40 * n))).eval (node n k)

lemma natDegree_G_le (n : ℕ) (i j : Fin (37 * n)) : (G n i j).natDegree ≤ 1 :=
  natDegree_μX_le _ _

/-- The matrix of `X`-coefficients of `G_K(X)` is `Vᵀ diag(w) V` with `V` the Vandermonde
matrix of the nodes. -/
lemma coeff_G_one (n : ℕ) : (Matrix.of fun i j : Fin (37 * n) => (G n i j).coeff 1) =
    (vandermonde (node n))ᵀ * diagonal (weight n) * vandermonde (node n) := by
  ext i j
  simp only [Matrix.of_apply, G, coeff_μX_one, res]
  rw [sum_Icc_eq_sum_fin (3 * n) (40 * n) (by omega)
    (fun j' => eval (-(j' : ℚ) ^ 2) (D (3 * n) ^ 6 * X ^ ((i : ℕ) + (j : ℕ))) /
      eval (-(j' : ℚ) ^ 2) (derivative (D (40 * n))) * (j' : ℚ) ^ 4)
    (fun j' hj' => by rw [eval_mul, eval_pow, eval_D_eq_zero hj']; simp)]
  rw [show 40 * n - 3 * n = 37 * n by omega]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, vandermonde_apply, weight, node,
    eval_mul, eval_pow, eval_X]
  rw [pow_add]
  ring

lemma node_injective (n : ℕ) : Function.Injective (node n) := by
  intro k₁ k₂ h
  simp only [node, neg_inj] at h
  have h' : (3 * n + 1 + (k₁ : ℕ)) ^ 2 = (3 * n + 1 + (k₂ : ℕ)) ^ 2 := by exact_mod_cast h
  have := Nat.pow_left_injective (by norm_num : 2 ≠ 0) h'
  exact Fin.ext (by omega)

lemma weight_ne_zero (n : ℕ) (k : Fin (37 * n)) : weight n k ≠ 0 := by
  have hk := k.isLt
  have h1 : (D (3 * n)).eval (node n k) ≠ 0 := eval_D_ne_zero (by omega)
  have h2 : (derivative (D (40 * n))).eval (node n k) ≠ 0 :=
    eval_derivative_D_ne_zero (by rw [Finset.mem_Icc]; omega)
  have h3 : ((3 * n + 1 + (k : ℕ) : ℕ) : ℚ) ≠ 0 := by positivity
  unfold weight
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h3)) h2

lemma det_coeff_G_one_ne_zero (n : ℕ) :
    (Matrix.of fun i j : Fin (37 * n) => (G n i j).coeff 1).det ≠ 0 := by
  rw [coeff_G_one, det_mul, det_mul, det_transpose, det_diagonal]
  have hV : (vandermonde (node n)).det ≠ 0 := det_vandermonde_ne_zero_iff.mpr (node_injective n)
  exact mul_ne_zero (mul_ne_zero hV (Finset.prod_ne_zero_iff.mpr fun k _ => weight_ne_zero n k)) hV

/-- **(2.9)**: `Δ_K` has degree exactly `h = 37 n`. -/
theorem natDegree_Δ (n : ℕ) : (Δ n).natDegree = 37 * n := by
  obtain ⟨hc, hd⟩ := coeff_det_of_natDegree_le_one (G n) (natDegree_G_le n)
  exact natDegree_eq_of_le_of_coeff_ne_zero hd (hc ▸ det_coeff_G_one_ne_zero n)

lemma S_pos (n : ℕ) : 0 < S n := by
  unfold S
  positivity

/-- **(2.9)**: `F_K` has degree exactly `h = 37 n`. -/
theorem natDegree_F (n : ℕ) : (F n).natDegree = 37 * n := by
  rw [F, natDegree_C_mul (S_pos n).ne', natDegree_Δ]

end Apery

end

-- ===== module Apery.Stirling
section

/-!
# Stirling-type bounds used in Section 6 of the paper

* `log_factorial_le` : `log m! ≤ m log m - m + (log m)/2 + 1` for `m ≥ 1`;
* `log_factorial_ge` : `m log m - m ≤ log m!`;
* `sum_log_factorial_two_mul_ge` : `∑_{i=1}^{h-1} log (2i)! ≥ h² log 2h - (3/2) h² - 2h log 2h`,
  the bound displayed before (6.15) in the paper.
-/

open Real Finset

namespace Apery

lemma log_factorial_le {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m.factorial) ≤ m * Real.log m - m + Real.log m / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h1
  have hm0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
  have hs : (0 : ℝ) < √(2 * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) / exp 1) ^ (k + 1) := by
    positivity
  unfold Stirling.stirlingSeq at h1
  rw [Real.log_div hfac.ne' hs.ne', Real.log_mul (by positivity) (by positivity), Real.log_sqrt
    (by positivity), Real.log_pow, Real.log_div hm0.ne' (exp_pos 1).ne', Real.log_exp,
    Real.log_mul (by norm_num) hm0.ne', Real.log_div (exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)] at h1
  push_cast at h1 ⊢
  linarith

lemma log_factorial_ge (m : ℕ) : m * Real.log m - m ≤ Real.log (m.factorial) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h := Stirling.le_log_factorial_stirling (n := m) hm.ne'
  have h1 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  linarith

/-- An antiderivative of `x log (2x)`. -/
noncomputable def Gaux (x : ℝ) : ℝ := x ^ 2 / 2 * Real.log (2 * x) - x ^ 2 / 4

lemma hasDerivAt_Gaux {x : ℝ} (hx : 0 < x) :
    HasDerivAt Gaux (x * Real.log (2 * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have h2 : HasDerivAt (fun x : ℝ => Real.log (2 * x)) (2 / (2 * x)) x :=
    h1.log (by positivity)
  have h3 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * x / 2) x := by
    simpa using (hasDerivAt_pow 2 x).div_const 2
  have h4 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (2 * x / 4) x := by
    simpa using (hasDerivAt_pow 2 x).div_const 4
  have key : HasDerivAt (fun x : ℝ => x ^ 2 / 2 * Real.log (2 * x) - x ^ 2 / 4)
      (2 * x / 2 * Real.log (2 * x) + x ^ 2 / 2 * (2 / (2 * x)) - 2 * x / 4) x :=
    (h3.mul h2).sub h4
  have e : 2 * x / 2 * Real.log (2 * x) + x ^ 2 / 2 * (2 / (2 * x)) - 2 * x / 4 =
      x * Real.log (2 * x) := by
    field_simp; ring
  rw [e] at key
  exact key

lemma integral_x_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, x * Real.log (2 * x) = Gaux b - Gaux a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_Gaux ?_) ?_
  · rw [Set.uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    refine continuousOn_id.mul (ContinuousOn.log (continuousOn_const.mul continuousOn_id) ?_)
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    positivity

lemma monotoneOn_x_log : MonotoneOn (fun x : ℝ => x * Real.log (2 * x)) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : (1 : ℝ) ≤ x := hx
  have hlog : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  exact mul_le_mul hxy (Real.log_le_log (by linarith) (by linarith)) hlog (by linarith)

lemma sum_range_cast (m : ℕ) : ∑ k ∈ range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- `∑_{i=1}^{h-1} log (2i)! ≥ h² log (2h) - (3/2) h² - 2 h log (2h)`. -/
lemma sum_log_factorial_two_mul_ge {h : ℕ} (hh : 2 ≤ h) :
    (h : ℝ) ^ 2 * Real.log (2 * h) - 3 / 2 * (h : ℝ) ^ 2 - 2 * h * Real.log (2 * h) ≤
      ∑ i ∈ Icc 1 (h - 1), Real.log ((2 * i).factorial) := by
  have e1 : Icc 1 (h - 1) = Ico 1 h := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  -- Step 1: `log (2i)! ≥ 2i log (2i) - 2i`
  have hstep1 : ∑ i ∈ Icc 1 (h - 1), (2 * (i : ℝ) * Real.log (2 * i) - 2 * i) ≤
      ∑ i ∈ Icc 1 (h - 1), Real.log ((2 * i).factorial) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := log_factorial_ge (2 * i)
    push_cast at this
    linarith
  have hsplit : ∑ i ∈ Icc 1 (h - 1), (2 * (i : ℝ) * Real.log (2 * i) - 2 * i) =
      2 * ∑ i ∈ Icc 1 (h - 1), ((i : ℝ) * Real.log (2 * i)) -
        ∑ i ∈ Icc 1 (h - 1), (2 * (i : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  -- Step 2: sum vs integral for `i log (2i)`
  have hmono : MonotoneOn (fun x : ℝ => x * Real.log (2 * x))
      (Set.Icc 1 (1 + ((h - 2 : ℕ) : ℝ))) :=
    monotoneOn_x_log.mono fun x hx => hx.1
  have hcmp := hmono.integral_le_sum
  have hnn : (0 : ℝ) ≤ ((h - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [integral_x_log one_pos (by linarith)] at hcmp
  have hsum : ∑ i ∈ Icc 1 (h - 1), ((i : ℝ) * Real.log (2 * i)) =
      (1 : ℝ) * Real.log (2 * 1) + ∑ i ∈ range (h - 2), (1 + ((i + 1 : ℕ) : ℝ)) *
        Real.log (2 * (1 + ((i + 1 : ℕ) : ℝ))) := by
    rw [e1, Finset.sum_Ico_eq_sum_range, show h - 1 = (h - 2) + 1 by omega,
      Finset.sum_range_succ', add_comm]
    congr 1
    · push_cast; ring_nf
    · refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring_nf
  have hcast : (1 : ℝ) + ((h - 2 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hcmp
  -- Step 3: bounds for `Gaux (h - 1)` and `Gaux 1`
  have hh1 : (1 : ℝ) ≤ (h : ℝ) - 1 := by
    have : (2 : ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have hhpos : (0 : ℝ) < h := by positivity
  have hlog2h : 0 ≤ Real.log (2 * h) := Real.log_nonneg (by linarith)
  have hlogratio : Real.log (2 * ((h : ℝ) - 1)) ≥ Real.log (2 * h) - 1 / ((h : ℝ) - 1) := by
    have h1 : Real.log (2 * ((h : ℝ) - 1)) =
        Real.log (2 * h) + Real.log (((h : ℝ) - 1) / h) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have h2 : Real.log (((h : ℝ) - 1) / h) = - Real.log ((h : ℝ) / (h - 1)) := by
      rw [← Real.log_inv]; congr 1; rw [inv_div]
    have h3 : Real.log ((h : ℝ) / (h - 1)) ≤ (h : ℝ) / (h - 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h4 : (h : ℝ) / (h - 1) - 1 = 1 / ((h : ℝ) - 1) := by
      field_simp; ring
    linarith
  have hG1 : Gaux 1 ≤ 1 / 4 := by
    unfold Gaux
    have := Real.log_two_lt_d9
    norm_num; linarith
  have hGh : Gaux ((h : ℝ) - 1) ≥ (h : ℝ) ^ 2 / 2 * Real.log (2 * h) - h * Real.log (2 * h)
      - ((h : ℝ) - 1) / 2 - ((h : ℝ) - 1) ^ 2 / 4 := by
    unfold Gaux
    have hpos : (0 : ℝ) < (h : ℝ) - 1 := by linarith
    have e2 : ((h : ℝ) - 1) ^ 2 * (1 / ((h : ℝ) - 1)) = (h : ℝ) - 1 := by
      field_simp
    have e3 : ((h : ℝ) - 1) ^ 2 * Real.log (2 * h) ≥ (h : ℝ) ^ 2 * Real.log (2 * h)
        - 2 * h * Real.log (2 * h) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hlogratio.le (sq_nonneg ((h : ℝ) - 1))]
  -- Step 4: assemble
  have hsum_i : ∑ i ∈ Icc 1 (h - 1), (2 * (i : ℝ)) = (h : ℝ) * (h - 1) := by
    rw [e1, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.cast_add, Nat.cast_one, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_range_cast, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hf1 : (0 : ℝ) ≤ 1 * Real.log (2 * 1) := by
    norm_num; exact Real.log_nonneg (by norm_num)
  nlinarith

end Apery

end

-- ===== module Apery.Zeta5
section

/-!
# `ζ(5)` as a real number
-/

namespace Apery

/-- `ζ(5)` as a real number. -/
noncomputable def zeta5 : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 5

/-- Mathlib's `riemannZeta 5` is the real number `zeta5`. -/
theorem riemannZeta_five : riemannZeta 5 = (zeta5 : ℂ) := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 5) (by norm_num)
  rw [Nat.cast_ofNat] at h
  rw [h, zeta5, Complex.ofReal_tsum]
  push_cast
  rfl

end Apery

end

-- ===== module Apery.Measure
section

/-!
# The comparison measure of Appendix A and the constants of Section 6

`λ`, `α`, `C*` (6.3), `M₀` (6.2), Table 1 (the sixteen arcsine components of `ρ`), the partial
sums `S_j`, and the energy `I(ρ)` by formula (A.2).
-/

open Finset

namespace Apery

/-- `λ = 37/40`. -/
noncomputable abbrev lam : ℝ := 37 / 40
/-- `α = 3/40`. -/
noncomputable abbrev alph : ℝ := 3 / 40

/-- The constant `C*` of (6.3). -/
noncomputable def Cstar : ℝ :=
  -2 * lam + 12 * alph * lam * (1 - Real.log alph) + 3 * lam ^ 2 - 2 * lam ^ 2 * Real.log (2 * lam)

/-- `M₀ = -1329/200` of (6.2). -/
noncomputable abbrev M0 : ℝ := -1329 / 200

/-- Table 1: `10¹² a_j`, `10¹² b_j`, `10¹² c_j`. -/
def table1 : List (ℕ × ℕ × ℕ) :=
  [(3906748086, 8992695531, 10515596180),
   (2312248264, 15340997855, 29471737793),
   (1402286665, 25730180724, 42934365099),
   (881725356, 41909578246, 58204231966),
   (578197906, 65851089563, 69037621310),
   (396324613, 99481037884, 78873099189),
   (283911191, 144325727458, 84856120711),
   (212206188, 201105762729, 88396082127),
   (165097686, 269345996903, 88303382125),
   (133347132, 347089554156, 85472321255),
   (111522114, 430806704415, 78899184238),
   (96349355, 515561896511, 70353471918),
   (85815639, 595448778546, 58838976615),
   (78667711, 664241383483, 44421321106),
   (74129565, 716160577112, 30462865791),
   (71741310, 746637295669, 5959622577)]

/-- `a_j`, `b_j`, `c_j` (1-indexed; `0` outside the table). -/
noncomputable def aρ (j : ℕ) : ℝ := ((table1.getD (j - 1) (0, 0, 0)).1 : ℝ) / 10 ^ 12
noncomputable def bρ (j : ℕ) : ℝ := ((table1.getD (j - 1) (0, 0, 0)).2.1 : ℝ) / 10 ^ 12
noncomputable def cρ (j : ℕ) : ℝ := ((table1.getD (j - 1) (0, 0, 0)).2.2 : ℝ) / 10 ^ 12

/-- Partial sums `S_j = ∑_{i ≤ j} c_i`. -/
noncomputable def Sρ (j : ℕ) : ℝ := ∑ i ∈ Icc 1 j, cρ i

/-- The logarithmic energy `I(ρ)` of the measure `ρ`, formula (A.2). -/
noncomputable def Irho : ℝ :=
  ∑ j ∈ Icc 1 16, (Sρ j ^ 2 - Sρ (j - 1) ^ 2) * Real.log ((bρ j - aρ j) / 4)

/-- The total mass of `ρ` is `λ` (Appendix A.1). -/
lemma Sρ_sixteen : Sρ 16 = lam := by
  simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]
  norm_num

end Apery

end

-- ===== module Apery.EnergyConst
section

/-!
# The numerical inequality (6.4): `λ M₀ - I(ρ) + C* ≤ U`

Only *lower* bounds for logarithms are needed. They come from the series
`log ((1+x)/(1-x)) = 2 ∑ x^(2k+1)/(2k+1)`, whose terms are nonnegative for `0 ≤ x < 1`, so that
partial sums are lower bounds, together with Mathlib's `Real.log_two_lt_d9` for the range
reduction `log y = log (2^k y) - k log 2`. The certificates (`k`, partial sums with 10 terms,
rounded down) were generated by exact rational arithmetic; `norm_num` checks each one.
-/

open Finset

namespace Apery

/-- Lower bound for `log r`, `r ≥ 1`, by a partial sum of the artanh series. -/
lemma log_ge_artanh {r : ℝ} (hr : 1 ≤ r) (m : ℕ) :
    2 * ∑ k ∈ range m, (1 / (2 * (k : ℝ) + 1)) * ((r - 1) / (r + 1)) ^ (2 * k + 1) ≤
      Real.log r := by
  set x : ℝ := (r - 1) / (r + 1) with hx
  have hr0 : 0 < r + 1 := by linarith
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hr0.le
  have hx1 : x < 1 := by rw [hx, div_lt_one hr0]; linarith
  have habs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hsum := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have hr' : (1 + x) / (1 - x) = r := by
    rw [hx]; field_simp; ring
  have hlog : Real.log (1 + x) - Real.log (1 - x) = Real.log r := by
    rw [← Real.log_div (by linarith) (by linarith), hr']
  rw [hlog] at hsum
  have key := sum_le_hasSum (range m) (fun k _ => by
    have : 0 ≤ x ^ (2 * k + 1) := pow_nonneg hx0 _
    positivity) hsum
  rw [Finset.mul_sum]
  refine le_trans (le_of_eq ?_) key
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Lower bound for `log y`, `y > 0`, after the range reduction by `2^k`. -/
lemma log_ge_of_pow_two {y : ℝ} (hy : 0 < y) (k m : ℕ) (hk : 1 ≤ 2 ^ k * y) :
    2 * ∑ j ∈ range m, (1 / (2 * (j : ℝ) + 1)) *
        ((2 ^ k * y - 1) / (2 ^ k * y + 1)) ^ (2 * j + 1) - k * 0.6931471808 ≤ Real.log y := by
  have h1 := log_ge_artanh hk m
  have h2 : Real.log (2 ^ k * y) = k * Real.log 2 + Real.log y := by
    rw [Real.log_mul (by positivity) hy.ne', Real.log_pow]
  have h3 := Real.log_two_lt_d9
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_left h3.le hk0]

/-- **(6.4)**: `λ M₀ - I(ρ) + C* ≤ U`. -/
theorem energy_const : lam * M0 - Irho + Cstar ≤ (U : ℝ) := by
  have h1 : (-66675683088239 / 10000000000000 : ℝ) ≤ Real.log ((bρ 1 - aρ 1) / 4) := by
    have e : ((bρ 1 - aρ 1) / 4) = (1017189489 / 800000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 10 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h2 : (-57268912195833 / 10000000000000 : ℝ) ≤ Real.log ((bρ 2 - aρ 2) / 4) := by
    have e : ((bρ 2 - aρ 2) / 4) = (13028749591 / 4000000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 9 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h3 : (-51024260463511 / 10000000000000 : ℝ) ≤ Real.log ((bρ 3 - aρ 3) / 4) := by
    have e : ((bρ 3 - aρ 3) / 4) = (24327894059 / 4000000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 8 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h4 : (-22898992334719 / 5000000000000 : ℝ) ≤ Real.log ((bρ 4 - aρ 4) / 4) := by
    have e : ((bρ 4 - aρ 4) / 4) = (4102785289 / 400000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 7 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h5 : (-41154728268737 / 10000000000000 : ℝ) ≤ Real.log ((bρ 5 - aρ 5) / 4) := by
    have e : ((bρ 5 - aρ 5) / 4) = (65272891657 / 4000000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 6 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h6 : (-18490372338477 / 5000000000000 : ℝ) ≤ Real.log ((bρ 6 - aρ 6) / 4) := by
    have e : ((bρ 6 - aρ 6) / 4) = (99084713271 / 4000000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 6 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h7 : (-6647891986277 / 2000000000000 : ℝ) ≤ Real.log ((bρ 7 - aρ 7) / 4) := by
    have e : ((bρ 7 - aρ 7) / 4) = (144041816267 / 4000000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 5 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h8 : (-239301955437 / 80000000000 : ℝ) ≤ Real.log ((bρ 8 - aρ 8) / 4) := by
    have e : ((bρ 8 - aρ 8) / 4) = (200893556541 / 4000000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 5 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h9 : (-5397331999367 / 2000000000000 : ℝ) ≤ Real.log ((bρ 9 - aρ 9) / 4) := by
    have e : ((bρ 9 - aρ 9) / 4) = (269180899217 / 4000000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 4 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h10 : (-24448510736217 / 10000000000000 : ℝ) ≤ Real.log ((bρ 10 - aρ 10) / 4) := by
    have e : ((bρ 10 - aρ 10) / 4) = (21684762939 / 250000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 4 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h11 : (-22286490348067 / 10000000000000 : ℝ) ≤ Real.log ((bρ 11 - aρ 11) / 4) := by
    have e : ((bρ 11 - aρ 11) / 4) = (430695182301 / 4000000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 4 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h12 : (-20489791734377 / 10000000000000 : ℝ) ≤ Real.log ((bρ 12 - aρ 12) / 4) := by
    have e : ((bρ 12 - aρ 12) / 4) = (128866386789 / 1000000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 3 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h13 : (-9524391997859 / 5000000000000 : ℝ) ≤ Real.log ((bρ 13 - aρ 13) / 4) := by
    have e : ((bρ 13 - aρ 13) / 4) = (595362962907 / 4000000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 3 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h14 : (-17955224674931 / 10000000000000 : ℝ) ≤ Real.log ((bρ 14 - aρ 14) / 4) := by
    have e : ((bρ 14 - aρ 14) / 4) = (166040678943 / 1000000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 3 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h15 : (-8601243721761 / 5000000000000 : ℝ) ≤ Real.log ((bρ 15 - aρ 15) / 4) := by
    have e : ((bρ 15 - aρ 15) / 4) = (716086447547 / 4000000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 3 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h16 : (-16785662120803 / 10000000000000 : ℝ) ≤ Real.log ((bρ 16 - aρ 16) / 4) := by
    have e : ((bρ 16 - aρ 16) / 4) = (746565554359 / 4000000000000 : ℝ) := by
      simp [aρ, bρ, table1]; norm_num
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 3 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hα : (-25902671664061 / 10000000000000 : ℝ) ≤ Real.log alph := by
    have e : alph = (3 / 40 : ℝ) := by
      norm_num [alph]
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 4 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hl : (1537964097723 / 2500000000000 : ℝ) ≤ Real.log (2 * lam) := by
    have e : (2 * lam) = (37 / 20 : ℝ) := by
      norm_num [lam]
    rw [e]
    refine le_trans ?_ (log_ge_of_pow_two (by norm_num) 0 10 (by norm_num))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hS0 : Sρ 0 = (0 : ℝ) := by
    simp [Sρ]
  have hS1 : Sρ 1 = (525779809 / 50000000000 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hS2 : Sρ 2 = (39987333973 / 1000000000000 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hS3 : Sρ 3 = (323912887 / 3906250000 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hS4 : Sρ 4 = (70562965519 / 500000000000 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hS5 : Sρ 5 = (52540888087 / 250000000000 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hS6 : Sρ 6 = (289036651537 / 1000000000000 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hS7 : Sρ 7 = (46736596531 / 125000000000 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hS8 : Sρ 8 = (739662167 / 1600000000 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hS9 : Sρ 9 = (1101184473 / 2000000000 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hS10 : Sρ 10 = (127212911551 / 200000000000 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hS11 : Sρ 11 = (714963741993 / 1000000000000 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hS12 : Sρ 12 = (785317213911 / 1000000000000 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hS13 : Sρ 13 = (422078095263 / 500000000000 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hS14 : Sρ 14 = (55536094477 / 62500000000 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hS15 : Sρ 15 = (919040377423 / 1000000000000 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hS16 : Sρ 16 = (37 / 40 : ℝ) := by
    simp [Sρ, cρ, table1, Finset.sum_Icc_succ_top]; norm_num
  have hI : Irho = ((276444407552076481 / 2500000000000000000000 : ℝ)) * Real.log ((bρ 1 - aρ 1) / 4) + ((1488409115247409372329 / 1000000000000000000000000 : ℝ)) * Real.log ((bρ 2 - aρ 2) / 4) + ((1055404259743817139291 / 200000000000000000000000 : ℝ)) * Real.log ((bρ 3 - aρ 3) / 4) + ((652026011717750304813 / 50000000000000000000000 : ℝ)) * Real.log ((bρ 4 - aρ 4) / 4) + ((1212609516209410227783 / 50000000000000000000000 : ℝ)) * Real.log ((bρ 5 - aρ 5) / 4) + ((7874693439238125629853 / 200000000000000000000000 : ℝ)) * Real.log ((bρ 6 - aρ 6) / 4) + ((11250723841514726902227 / 200000000000000000000000 : ℝ)) * Real.log ((bρ 7 - aρ 7) / 4) + ((73915179740055157667121 / 1000000000000000000000000 : ℝ)) * Real.log ((bρ 8 - aρ 8) / 4) + ((5724212864942206439 / 64000000000000000000 : ℝ)) * Real.log ((bρ 9 - aρ 9) / 4) + ((4057052429519671935601 / 40000000000000000000000 : ℝ)) * Real.log ((bρ 10 - aρ 10) / 4) + ((13324378841571167621503 / 125000000000000000000000 : ℝ)) * Real.log ((bρ 11 - aρ 11) / 4) + ((51538073291163213039 / 488281250000000000000 : ℝ)) * Real.log ((bρ 12 - aρ 12) / 4) + ((19175309507686616048151 / 200000000000000000000000 : ℝ)) * Real.log ((bρ 13 - aρ 13) / 4) + ((19242580043687170786687 / 250000000000000000000000 : ℝ)) * Real.log ((bρ 14 - aρ 14) / 4) + ((11013044231138638563501 / 200000000000000000000000 : ℝ)) * Real.log ((bρ 15 - aρ 15) / 4) + ((10989784666189711879071 / 1000000000000000000000000 : ℝ)) * Real.log ((bρ 16 - aρ 16) / 4) := by
    simp only [Irho, Finset.sum_Icc_succ_top (show 1 ≤ 16 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 15 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 14 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 13 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 12 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 11 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 10 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 9 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 8 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 7 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 6 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 5 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 4 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 3 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 2 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 1 by norm_num), Finset.Icc_self, Finset.sum_singleton]
    simp only [hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10, hS11, hS12, hS13, hS14, hS15, hS16]
    norm_num
  rw [hI]
  unfold Cstar
  norm_num [U, M0, lam, alph] at *
  linarith

end Apery

end

-- ===== module Apery.Weight
section

/-!
# The weight `w` of (2.10)

`w(y) = (2π)⁴ y⁵ / 12 · ∑_{ℓ ≥ 1} ℓ⁴ e^{-2πℓy}`, its positivity, the bound
`w(y) ≤ (32 y + 11) e^{-π y}` for `y > 0` (a crude form of (6.11)), and measurability on `(0, ∞)`.
-/

open MeasureTheory Set Filter Topology

namespace Apery

/-- The series `∑_{ℓ ≥ 1} ℓ⁴ e^{-2πℓy}`. -/
noncomputable def wS (y : ℝ) : ℝ :=
  ∑' ℓ : ℕ, ((ℓ : ℝ) + 1) ^ 4 * Real.exp (-(2 * Real.pi * ((ℓ : ℝ) + 1) * y))

/-- The weight `w(y) = (2π)⁴ y⁵ / 12 · ∑_{ℓ ≥ 1} ℓ⁴ e^{-2πℓy}` of (2.10). -/
noncomputable def w (y : ℝ) : ℝ := (2 * Real.pi) ^ 4 * y ^ 5 / 12 * wS y

lemma summable_w_term {y : ℝ} (hy : 0 < y) :
    Summable fun ℓ : ℕ => ((ℓ : ℝ) + 1) ^ 4 * Real.exp (-(2 * Real.pi * ((ℓ : ℝ) + 1) * y)) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul 4 (r := 2 * Real.pi * y) (by positivity)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr fun ℓ => ?_
  push_cast
  ring_nf

lemma wS_pos {y : ℝ} (hy : 0 < y) : 0 < wS y :=
  (summable_w_term hy).tsum_pos (fun ℓ => by positivity) 0 (by positivity)

lemma w_pos {y : ℝ} (hy : 0 < y) : 0 < w y := by
  unfold w; have := wS_pos hy; positivity

/-- `1 / (1 - e^{-x}) ≤ 1 + 1 / x` for `x > 0`. -/
lemma one_div_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    1 / (1 - Real.exp (-x)) ≤ 1 + 1 / x := by
  have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have h2 : Real.exp (-x) = 1 / Real.exp x := by rw [Real.exp_neg, one_div]
  have h3 : 0 < Real.exp x := Real.exp_pos x
  have h4 : Real.exp (-x) < 1 := by rw [h2, div_lt_one h3]; linarith
  rw [div_le_iff₀ (by linarith), h2]
  have hid : (1 + 1 / x) * (1 - 1 / Real.exp x) =
      1 + (Real.exp x - x - 1) / (x * Real.exp x) := by
    field_simp
    ring
  rw [hid]
  have : 0 ≤ (Real.exp x - x - 1) / (x * Real.exp x) := div_nonneg (by linarith) (by positivity)
  linarith

/-- The bound `wS y ≤ 24 (1 + 1/(πy)) e^{-πy} / (πy)⁴`. -/
lemma wS_le {y : ℝ} (hy : 0 < y) :
    wS y ≤ 24 / (Real.pi * y) ^ 4 * (1 + 1 / (Real.pi * y)) * Real.exp (-(Real.pi * y)) := by
  have hpy : 0 < Real.pi * y := by positivity
  set q : ℝ := Real.exp (-(Real.pi * y)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  -- termwise bound
  have hterm : ∀ ℓ : ℕ, ((ℓ : ℝ) + 1) ^ 4 * Real.exp (-(2 * Real.pi * ((ℓ : ℝ) + 1) * y)) ≤
      24 / (Real.pi * y) ^ 4 * (q * q ^ ℓ) := by
    intro ℓ
    have hl : (0 : ℝ) ≤ (ℓ : ℝ) + 1 := by positivity
    have hpow := Real.pow_div_factorial_le_exp (x := Real.pi * y * ((ℓ : ℝ) + 1)) (by positivity) 4
    have hexp : Real.exp (-(2 * Real.pi * ((ℓ : ℝ) + 1) * y)) =
        Real.exp (-(Real.pi * y * ((ℓ : ℝ) + 1))) * (q * q ^ ℓ) := by
      rw [hq, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp]
    have hE : Real.exp (-(Real.pi * y * ((ℓ : ℝ) + 1))) = 1 / Real.exp (Real.pi * y * ((ℓ : ℝ) + 1)) := by
      rw [Real.exp_neg, one_div]
    rw [hE]
    have hEpos : 0 < Real.exp (Real.pi * y * ((ℓ : ℝ) + 1)) := Real.exp_pos _
    have hqq : 0 ≤ q * q ^ ℓ := by positivity
    have key : ((ℓ : ℝ) + 1) ^ 4 * (1 / Real.exp (Real.pi * y * ((ℓ : ℝ) + 1))) ≤
        24 / (Real.pi * y) ^ 4 := by
      rw [mul_one_div, div_le_div_iff₀ hEpos (by positivity)]
      have : (Real.pi * y * ((ℓ : ℝ) + 1)) ^ 4 / (4 : ℕ).factorial =
          (Real.pi * y) ^ 4 * ((ℓ : ℝ) + 1) ^ 4 / 24 := by
        rw [Nat.factorial]; norm_num; ring
      rw [this] at hpow
      nlinarith [pow_pos hpy 4]
    calc ((ℓ : ℝ) + 1) ^ 4 * (1 / Real.exp (Real.pi * y * ((ℓ : ℝ) + 1)) * (q * q ^ ℓ))
        = (((ℓ : ℝ) + 1) ^ 4 * (1 / Real.exp (Real.pi * y * ((ℓ : ℝ) + 1)))) * (q * q ^ ℓ) := by
          ring
      _ ≤ 24 / (Real.pi * y) ^ 4 * (q * q ^ ℓ) := mul_le_mul_of_nonneg_right key hqq
  have hgeom : Summable fun ℓ : ℕ => 24 / (Real.pi * y) ^ 4 * (q * q ^ ℓ) :=
    ((summable_geometric_of_lt_one hq0 hq1).mul_left q).mul_left _
  calc wS y ≤ ∑' ℓ : ℕ, 24 / (Real.pi * y) ^ 4 * (q * q ^ ℓ) :=
        (summable_w_term hy).tsum_le_tsum hterm hgeom
    _ = 24 / (Real.pi * y) ^ 4 * (q * (1 / (1 - q))) := by
        rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, one_div]
    _ ≤ 24 / (Real.pi * y) ^ 4 * (1 + 1 / (Real.pi * y)) * q := by
        have h := one_div_one_sub_exp_neg_le hpy
        rw [← hq] at h
        have h24 : 0 ≤ 24 / (Real.pi * y) ^ 4 := by positivity
        calc 24 / (Real.pi * y) ^ 4 * (q * (1 / (1 - q)))
            ≤ 24 / (Real.pi * y) ^ 4 * (q * (1 + 1 / (Real.pi * y))) := by gcongr
          _ = 24 / (Real.pi * y) ^ 4 * (1 + 1 / (Real.pi * y)) * q := by ring

/-- The bound `w(y) ≤ (32 y + 11) e^{-πy}` for `y > 0`. -/
lemma w_le {y : ℝ} (hy : 0 < y) : w y ≤ (32 * y + 11) * Real.exp (-(Real.pi * y)) := by
  unfold w
  have h := wS_le hy
  have hpi := Real.pi_gt_three
  have hpy : 0 < Real.pi * y := by positivity
  have hc : 0 ≤ (2 * Real.pi) ^ 4 * y ^ 5 / 12 := by positivity
  calc (2 * Real.pi) ^ 4 * y ^ 5 / 12 * wS y
      ≤ (2 * Real.pi) ^ 4 * y ^ 5 / 12 *
          (24 / (Real.pi * y) ^ 4 * (1 + 1 / (Real.pi * y)) * Real.exp (-(Real.pi * y))) :=
        mul_le_mul_of_nonneg_left h hc
    _ = (32 * y + 32 / Real.pi) * Real.exp (-(Real.pi * y)) := by
        field_simp
        ring
    _ ≤ (32 * y + 11) * Real.exp (-(Real.pi * y)) := by
        have : 32 / Real.pi ≤ 11 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have he : 0 ≤ Real.exp (-(Real.pi * y)) := (Real.exp_pos _).le
        nlinarith

/-- `wS` is a.e.-measurable on `(0, ∞)`, as the pointwise limit of continuous partial sums. -/
lemma aemeasurable_wS : AEMeasurable wS (volume.restrict (Ioi 0)) := by
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n y =>
    ∑ ℓ ∈ Finset.range n, ((ℓ : ℝ) + 1) ^ 4 * Real.exp (-(2 * Real.pi * ((ℓ : ℝ) + 1) * y))) ?_ ?_
  · intro n
    refine (Continuous.measurable ?_).aemeasurable
    exact continuous_finsetSum _ fun ℓ _ => continuous_const.mul (Real.continuous_exp.comp (by fun_prop))
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
    exact (summable_w_term hy).hasSum.tendsto_sum_nat

lemma aemeasurable_w : AEMeasurable w (volume.restrict (Ioi 0)) := by
  unfold w
  exact (aemeasurable_const.mul (measurable_id.pow_const 5).aemeasurable |>.div_const 12).mul
    aemeasurable_wS

end Apery

end

-- ===== module Apery.Moments
section

/-!
# The polynomial moments of the weight `w` (first half of Proposition 2.2)

`∫₀^∞ y^{2e} w(y) dy = μ(t^e) = (-1)^e B_{2e+2} (2e+3)(2e+4)(2e+5) / 24`, from the Gamma
integral, term-wise integration of the series defining `w`, and Euler's formula
`ζ(2k) = (-1)^{k+1} 2^{2k-1} π^{2k} B_{2k} / (2k)!` (`hasSum_zeta_nat` in Mathlib).
-/

open MeasureTheory Set Filter Topology Finset

namespace Apery

/-- `∫₀^∞ y^m e^{-ry} dy = m! / r^(m+1)`. -/
lemma integral_pow_mul_exp_neg_mul (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ y in Ioi 0, y ^ m * Real.exp (-(r * y)) = (m.factorial : ℝ) / r ^ (m + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (by positivity) hr
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h
  have hL : ∫ y in Ioi 0, y ^ m * Real.exp (-(r * y)) =
      ∫ t in Ioi 0, t ^ (m : ℝ) * Real.exp (-(r * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [Real.rpow_natCast]
  rw [hL, h]
  have : (1 / r) ^ ((m : ℝ) + 1) = (1 / r) ^ (m + 1) := by
    rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [this, one_div_pow, div_mul_eq_mul_div, one_mul]

lemma integrableOn_pow_mul_exp_neg_mul (m : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y : ℝ => y ^ m * Real.exp (-(r * y))) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
  rw [add_sub_cancel_right] at h
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-(r * x)) * (r * x) ^ (m : ℝ)) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ => Real.exp (-x) * x ^ (m : ℝ)) 0 hr).mpr
      (by simpa using h)
    simpa using this
  have h3 : IntegrableOn (fun x : ℝ => (1 / r ^ m) * (Real.exp (-(r * x)) * (r * x) ^ (m : ℝ)))
      (Ioi 0) := h2.const_mul _
  refine h3.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx : 0 < x := hx
  simp only
  rw [Real.rpow_natCast, mul_pow]
  field_simp

/-- The summand `y^{2e} · (2π)⁴ y⁵ / 12 · (ℓ+1)⁴ e^{-2π(ℓ+1)y}`. -/
noncomputable def momTerm (e ℓ : ℕ) (y : ℝ) : ℝ :=
  (2 * Real.pi) ^ 4 / 12 * ((ℓ : ℝ) + 1) ^ 4 *
    (y ^ (2 * e + 5) * Real.exp (-(2 * Real.pi * ((ℓ : ℝ) + 1) * y)))

lemma momTerm_eq (e ℓ : ℕ) (y : ℝ) : momTerm e ℓ y =
    y ^ (2 * e) * ((2 * Real.pi) ^ 4 * y ^ 5 / 12) *
      (((ℓ : ℝ) + 1) ^ 4 * Real.exp (-(2 * Real.pi * ((ℓ : ℝ) + 1) * y))) := by
  unfold momTerm; ring

lemma integrableOn_momTerm (e ℓ : ℕ) : IntegrableOn (momTerm e ℓ) (Ioi 0) := by
  unfold momTerm
  exact (integrableOn_pow_mul_exp_neg_mul (2 * e + 5) (r := 2 * Real.pi * ((ℓ : ℝ) + 1))
    (by positivity)).const_mul _

lemma integral_momTerm (e ℓ : ℕ) :
    ∫ y in Ioi 0, momTerm e ℓ y =
      (2 * Real.pi) ^ 4 / 12 * ((2 * e + 5).factorial : ℝ) / (2 * Real.pi) ^ (2 * e + 6) *
        (1 / ((ℓ : ℝ) + 1) ^ (2 * e + 2)) := by
  unfold momTerm
  rw [integral_const_mul, integral_pow_mul_exp_neg_mul _ (by positivity)]
  have hl : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [mul_pow (2 * Real.pi) ((ℓ : ℝ) + 1)]
  have hsplit : ((ℓ : ℝ) + 1) ^ (2 * e + 5 + 1) =
      ((ℓ : ℝ) + 1) ^ 4 * ((ℓ : ℝ) + 1) ^ (2 * e + 2) := by ring
  rw [hsplit]
  field_simp

lemma momTerm_nonneg (e ℓ : ℕ) {y : ℝ} (hy : 0 < y) : 0 ≤ momTerm e ℓ y := by
  unfold momTerm; positivity

/-- **The polynomial moments**: `∫₀^∞ y^{2e} w(y) dy = μ(t^e)`, with integrability. -/
theorem mono_moment (e : ℕ) :
    IntegrableOn (fun y => y ^ (2 * e) * w y) (Ioi 0) ∧
      ∫ y in Ioi 0, y ^ (2 * e) * w y = ((μmono e : ℚ) : ℝ) := by
  have hpt : ∀ y, y ^ (2 * e) * w y = ∑' ℓ, momTerm e ℓ y := by
    intro y
    simp_rw [momTerm_eq]
    rw [tsum_mul_left]
    unfold w wS; ring
  have hnorm : ∀ ℓ, ∫ y in Ioi 0, ‖momTerm e ℓ y‖ = ∫ y in Ioi 0, momTerm e ℓ y := by
    intro ℓ
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    exact Real.norm_of_nonneg (momTerm_nonneg e ℓ hy)
  have hsum : Summable fun ℓ => ∫ y in Ioi 0, ‖momTerm e ℓ y‖ := by
    simp_rw [hnorm, integral_momTerm]
    refine Summable.mul_left _ ?_
    have := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * e + 2))
    refine this.congr fun ℓ => ?_
    push_cast; ring
  have hint := integral_tsum_of_summable_integral_norm (fun ℓ => integrableOn_momTerm e ℓ) hsum
  constructor
  · -- integrability by domination
    have hg : IntegrableOn (fun y : ℝ => 32 * (y ^ (2 * e + 1) * Real.exp (-(Real.pi * y))) +
        11 * (y ^ (2 * e) * Real.exp (-(Real.pi * y)))) (Ioi 0) :=
      ((integrableOn_pow_mul_exp_neg_mul (2 * e + 1) Real.pi_pos).const_mul 32).add
        ((integrableOn_pow_mul_exp_neg_mul (2 * e) Real.pi_pos).const_mul 11)
    refine hg.mono' ((measurable_id.pow_const _).aemeasurable.mul aemeasurable_w).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
    have hy : 0 < y := hy
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (w_pos hy).le)]
    have := mul_le_mul_of_nonneg_left (w_le hy) (by positivity : (0 : ℝ) ≤ y ^ (2 * e))
    calc y ^ (2 * e) * w y ≤ y ^ (2 * e) * ((32 * y + 11) * Real.exp (-(Real.pi * y))) := this
      _ = _ := by ring
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ => hpt y), ← hint]
    simp_rw [integral_momTerm]
    rw [tsum_mul_left]
    -- Euler's formula
    have hz := hasSum_zeta_nat (k := e + 1) (by omega)
    have hz1 := (hasSum_nat_add_iff' 1).mpr hz
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq,
      Nat.mul_eq_zero, OfNat.ofNat_ne_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self,
      not_false_eq_true, zero_pow, div_zero, sub_zero] at hz1
    have hS : ∑' ℓ : ℕ, 1 / ((ℓ : ℝ) + 1) ^ (2 * e + 2) =
        (-1 : ℝ) ^ (e + 1 + 1) * (2 : ℝ) ^ (2 * (e + 1) - 1) * Real.pi ^ (2 * (e + 1)) *
          (bernoulli (2 * (e + 1)) : ℝ) / (2 * (e + 1)).factorial := by
      rw [← hz1.tsum_eq]
      refine tsum_congr fun ℓ => ?_
      push_cast
      ring_nf
    rw [hS]
    have hfac : ((2 * e + 5).factorial : ℝ) =
        ((2 * e + 5) * (2 * e + 4) * (2 * e + 3) : ℕ) * ((2 * e + 2).factorial : ℝ) := by
      rw [show 2 * e + 5 = (2 * e + 4) + 1 from rfl, Nat.factorial_succ,
        show 2 * e + 4 = (2 * e + 3) + 1 from rfl, Nat.factorial_succ,
        show 2 * e + 3 = (2 * e + 2) + 1 from rfl, Nat.factorial_succ]
      push_cast; ring
    rw [show 2 * (e + 1) = 2 * e + 2 by ring, show 2 * e + 2 - 1 = 2 * e + 1 by omega, hfac]
    unfold μmono
    push_cast
    have hfac2 : (0 : ℝ) < ((2 * e + 2).factorial : ℝ) := by positivity
    have hpi : 0 < Real.pi := Real.pi_pos
    field_simp
    ring

end Apery

end

-- ===== module Apery.PartialFractions
section

/-!
# Partial fractions for `P / D_K`

For a polynomial `P` and `t ≥ 0`, `P(t) / D_K(t) = (P /ₘ D_K)(t) + ∑_j res_j / (t + j²)` with
`res_j = P(-j²) / D_K'(-j²)`, the residues used in the definition of `μ_X` (`Apery.res`).
-/

open Polynomial Finset

namespace Apery

lemma D_monic (K : ℕ) : (D K).Monic := by
  unfold D; exact monic_prod_of_monic _ _ fun j _ => monic_X_add_C _

lemma natDegree_D (K : ℕ) : (D K).natDegree = K := by
  unfold D; rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_add_C _]
  simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
  omega

/-- The polynomial identity behind the partial fractions: the remainder `P %ₘ D_K` equals
`∑_j res_j ∏_{i ≠ j} (X + i²)`. -/
lemma modByMonic_eq_sum_res (K : ℕ) (P : ℚ[X]) :
    P %ₘ D K = ∑ j ∈ Icc 1 K, C (res K P j) * ∏ i ∈ (Icc 1 K).erase j, (X + C ((i : ℚ) ^ 2)) := by
  have hnodes : Set.InjOn (fun j : ℕ => -(j : ℚ) ^ 2) (Icc 1 K : Set ℕ) := by
    intro a _ b _ hab
    have h1 : (a : ℚ) ^ 2 = (b : ℚ) ^ 2 := by simpa using hab
    have h2 : a ^ 2 = b ^ 2 := by exact_mod_cast h1
    exact Nat.pow_left_injective two_ne_zero h2
  set s : Finset ℚ := (Icc 1 K).image (fun j : ℕ => -(j : ℚ) ^ 2) with hs
  have hcard : s.card = K := by
    rw [hs, Finset.card_image_of_injOn hnodes]; simp
  -- degree of each summand
  have hterm : ∀ j ∈ Icc 1 K,
      (C (res K P j) * ∏ i ∈ (Icc 1 K).erase j, (X + C ((i : ℚ) ^ 2))).degree < K := by
    intro j hj
    have hK : 1 ≤ K := (Finset.mem_Icc.mp hj).2.trans' (Finset.mem_Icc.mp hj).1
    have hprod : (∏ i ∈ (Icc 1 K).erase j, (X + C ((i : ℚ) ^ 2))).natDegree = K - 1 := by
      rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]
      simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem hj, Nat.card_Icc]
      omega
    calc (C (res K P j) * ∏ i ∈ (Icc 1 K).erase j, (X + C ((i : ℚ) ^ 2))).degree
        ≤ (C (res K P j)).degree + (∏ i ∈ (Icc 1 K).erase j, (X + C ((i : ℚ) ^ 2))).degree :=
          degree_mul_le _ _
      _ ≤ 0 + ((K - 1 : ℕ) : WithBot ℕ) := by
          gcongr
          · exact degree_C_le
          · rw [← hprod]; exact degree_le_natDegree
      _ < K := by
          rw [zero_add]; exact_mod_cast (by omega : K - 1 < K)
  refine eq_of_degree_sub_lt_of_eval_finset_eq s ?_ ?_
  · rw [hcard]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · rcases eq_or_ne (P %ₘ D K) 0 with h | h
      · rw [h, degree_zero]; exact WithBot.bot_lt_coe _
      · have := degree_modByMonic_lt P (D_monic K)
        rwa [degree_eq_natDegree (D_monic K).ne_zero, natDegree_D] at this
    · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr hterm
  · intro x hx
    rw [hs, Finset.mem_image] at hx
    obtain ⟨j₀, hj₀, rfl⟩ := hx
    -- LHS: `(P %ₘ D_K)(-j₀²) = P(-j₀²)`
    have hL : (P %ₘ D K).eval (-(j₀ : ℚ) ^ 2) = P.eval (-(j₀ : ℚ) ^ 2) := by
      conv_rhs => rw [← modByMonic_add_div P (D K)]
      rw [eval_add, eval_mul, eval_D_eq_zero hj₀, zero_mul, add_zero]
    rw [hL, eval_finsetSum, Finset.sum_eq_single j₀]
    · rw [eval_mul, eval_C, eval_prod, res, eval_derivative_D hj₀]
      have hne := eval_derivative_D_ne_zero hj₀
      rw [eval_derivative_D hj₀] at hne
      have : ∏ i ∈ (Icc 1 K).erase j₀, eval (-(j₀ : ℚ) ^ 2) (X + C ((i : ℚ) ^ 2)) =
          ∏ i ∈ (Icc 1 K).erase j₀, ((i : ℚ) ^ 2 - (j₀ : ℚ) ^ 2) :=
        Finset.prod_congr rfl fun i _ => by simp; ring
      rw [this, div_mul_cancel₀ _ hne]
    · intro j hj hjne
      rw [eval_mul, eval_prod]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := j₀) ?_ ?_)
      · exact Finset.mem_erase.mpr ⟨fun h => hjne h.symm, hj₀⟩
      · simp
    · intro h; exact absurd hj₀ h

lemma aeval_D_pos (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < aeval t (D m) := by
  simp only [D, map_prod, map_add, aeval_X, aeval_C, eq_ratCast, Rat.cast_pow, Rat.cast_natCast]
  refine Finset.prod_pos fun j hj => ?_
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  positivity

/-- **Partial fractions** as real functions, for `t ≥ 0`. -/
theorem partial_fractions (K : ℕ) (P : ℚ[X]) {t : ℝ} (ht : 0 ≤ t) :
    aeval t P / aeval t (D K) =
      aeval t (P /ₘ D K) + ∑ j ∈ Icc 1 K, (res K P j : ℝ) / (t + (j : ℝ) ^ 2) := by
  have hD : 0 < aeval t (D K) := aeval_D_pos K ht
  have hsplit : aeval t P = aeval t (P %ₘ D K) + aeval t (D K) * aeval t (P /ₘ D K) := by
    conv_lhs => rw [← modByMonic_add_div P (D K)]
    rw [map_add, map_mul]
  rw [hsplit, add_div, mul_div_cancel_left₀ _ hD.ne', add_comm]
  congr 1
  rw [modByMonic_eq_sum_res, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_mul, aeval_C, map_prod]
  simp only [map_add, aeval_X, aeval_C, eq_ratCast, Rat.cast_pow, Rat.cast_natCast]
  have hj2 : 0 < t + (j : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    positivity
  have hDt : aeval t (D K) = (t + (j : ℝ) ^ 2) * ∏ i ∈ (Icc 1 K).erase j, (t + (i : ℝ) ^ 2) := by
    simp only [D, map_prod, map_add, aeval_X, aeval_C, eq_ratCast, Rat.cast_pow, Rat.cast_natCast]
    rw [← Finset.mul_prod_erase _ _ hj]
  rw [hDt]
  have hprod : 0 < ∏ i ∈ (Icc 1 K).erase j, (t + (i : ℝ) ^ 2) :=
    Finset.prod_pos fun i hi => by
      have : (1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).1
      positivity
  field_simp

end Apery

end

-- ===== module Apery.Hermite
section

/-!
# Towards Hermite's formula at `s = 5`: the calculus ingredients

* the closed form `∑_{ℓ ≥ 1} ℓ⁴ x^ℓ = x (1 + 11x + 11x² + x³) / (1 - x)⁵` for `0 ≤ x < 1`;
* `F(y) = 1 / (e^{2πy} - 1)` and its derivatives `F₁, …, F₄` (explicit rational functions of
  `q = e^{2πy}`), with `w(y) = y⁵ F₄(y) / 12`;
* `g(y) = y⁵ / (12 (y² + a²))` and its derivatives `g₁, …, g₄`.
-/

open Filter Topology Finset

namespace Apery

/-! ### The series `∑ ℓ⁴ x^ℓ` -/

/-- The telescoping polynomial: `(1 - x)⁵ ∑_{ℓ < N} (ℓ+1)⁴ x^{ℓ+1} = x(1+11x+11x²+x³) - x^{N+1} P(N, x)`. -/
noncomputable def Ptel (N x : ℝ) : ℝ :=
  N ^ 4 * x ^ 4 - 4 * N ^ 4 * x ^ 3 + 6 * N ^ 4 * x ^ 2 - 4 * N ^ 4 * x + N ^ 4 - 4 * N ^ 3 * x ^ 3 +
    12 * N ^ 3 * x ^ 2 - 12 * N ^ 3 * x + 4 * N ^ 3 + 6 * N ^ 2 * x ^ 3 - 6 * N ^ 2 * x ^ 2 -
    6 * N ^ 2 * x + 6 * N ^ 2 - 4 * N * x ^ 3 - 12 * N * x ^ 2 + 12 * N * x + 4 * N + x ^ 3 +
    11 * x ^ 2 + 11 * x + 1

lemma telescope (x : ℝ) (N : ℕ) :
    (1 - x) ^ 5 * ∑ ℓ ∈ range N, ((ℓ : ℝ) + 1) ^ 4 * x ^ (ℓ + 1) =
      x * (1 + 11 * x + 11 * x ^ 2 + x ^ 3) - x ^ (N + 1) * Ptel N x := by
  induction N with
  | zero => simp [Ptel]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    unfold Ptel
    ring

lemma tendsto_pow_mul_Ptel {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun N : ℕ => x ^ (N + 1) * Ptel N x) atTop (𝓝 0) := by
  have habs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have h : ∀ k : ℕ, Tendsto (fun N : ℕ => (N : ℝ) ^ k * x ^ N) atTop (𝓝 0) :=
    fun k => tendsto_pow_const_mul_const_pow_of_abs_lt_one k habs
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have : (fun N : ℕ => x ^ (N + 1) * Ptel N x) = fun N : ℕ =>
      ((N : ℝ) ^ 4 * x ^ N) * (x ^ 5 - 4 * x ^ 4 + 6 * x ^ 3 - 4 * x ^ 2 + x) +
      ((N : ℝ) ^ 3 * x ^ N) * (-4 * x ^ 4 + 12 * x ^ 3 - 12 * x ^ 2 + 4 * x) +
      ((N : ℝ) ^ 2 * x ^ N) * (6 * x ^ 4 - 6 * x ^ 3 - 6 * x ^ 2 + 6 * x) +
      ((N : ℝ) ^ 1 * x ^ N) * (-4 * x ^ 4 - 12 * x ^ 3 + 12 * x ^ 2 + 4 * x) +
      ((N : ℝ) ^ 0 * x ^ N) * (x ^ 4 + 11 * x ^ 3 + 11 * x ^ 2 + x) := by
    funext N; unfold Ptel; ring
  rw [this]
  simpa using ((((h4.mul_const _).add (h3.mul_const _)).add (h2.mul_const _)).add
    (h1.mul_const _)).add (h0.mul_const _)

/-- `∑_{ℓ ≥ 1} ℓ⁴ x^ℓ = x (1 + 11x + 11x² + x³) / (1 - x)⁵`. -/
lemma hasSum_pow_four_mul_geometric {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun ℓ : ℕ => ((ℓ : ℝ) + 1) ^ 4 * x ^ (ℓ + 1))
      (x * (1 + 11 * x + 11 * x ^ 2 + x ^ 3) / (1 - x) ^ 5) := by
  have h1x : (0 : ℝ) < (1 - x) ^ 5 := pow_pos (by linarith) 5
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun ℓ => by positivity) _).mpr ?_
  have hS : ∀ N : ℕ, ∑ ℓ ∈ range N, ((ℓ : ℝ) + 1) ^ 4 * x ^ (ℓ + 1) =
      (x * (1 + 11 * x + 11 * x ^ 2 + x ^ 3) - x ^ (N + 1) * Ptel N x) / (1 - x) ^ 5 := by
    intro N; rw [← telescope, mul_div_cancel_left₀ _ h1x.ne']
  simp_rw [hS]
  have := ((tendsto_const_nhds (x := x * (1 + 11 * x + 11 * x ^ 2 + x ^ 3))).sub
    (tendsto_pow_mul_Ptel hx0 hx1)).div_const ((1 - x) ^ 5)
  rw [sub_zero] at this
  exact this

/-! ### `F(y) = 1 / (e^{2πy} - 1)` and its derivatives -/

/-- `q(y) = e^{2πy}`. -/
noncomputable def qe (y : ℝ) : ℝ := Real.exp (2 * Real.pi * y)

lemma qe_pos (y : ℝ) : 0 < qe y := Real.exp_pos _
lemma qe_gt_one {y : ℝ} (hy : 0 < y) : 1 < qe y := by
  unfold qe; rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)
lemma hasDerivAt_qe (y : ℝ) : HasDerivAt qe (2 * Real.pi * qe y) y := by
  have h := ((hasDerivAt_id (𝕜 := ℝ) y).const_mul (2 * Real.pi)).exp
  simp only [id, mul_one] at h
  unfold qe
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq h
    (Filter.Eventually.of_forall fun _ => rfl)) ?_
  ring

/-- `F(y) = 1 / (e^{2πy} - 1)` and its first four derivatives. -/
noncomputable def F0 (y : ℝ) : ℝ := 1 / (qe y - 1)
noncomputable def F1 (y : ℝ) : ℝ := -(2 * Real.pi) * qe y / (qe y - 1) ^ 2
noncomputable def F2 (y : ℝ) : ℝ := (2 * Real.pi) ^ 2 * qe y * (qe y + 1) / (qe y - 1) ^ 3
noncomputable def F3 (y : ℝ) : ℝ :=
  -(2 * Real.pi) ^ 3 * qe y * (qe y ^ 2 + 4 * qe y + 1) / (qe y - 1) ^ 4
noncomputable def F4 (y : ℝ) : ℝ :=
  (2 * Real.pi) ^ 4 * qe y * (qe y ^ 3 + 11 * qe y ^ 2 + 11 * qe y + 1) / (qe y - 1) ^ 5

lemma hasDerivAt_F0 {y : ℝ} (hy : 0 < y) : HasDerivAt F0 (F1 y) y := by
  have hq : qe y - 1 ≠ 0 := by have := qe_gt_one hy; linarith
  have := ((hasDerivAt_qe y).sub_const 1).inv hq
  unfold F0 F1
  simp only [one_div]
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq this
    (Filter.Eventually.of_forall fun _ => rfl)) ?_
  try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply]
  field_simp

lemma hasDerivAt_F1 {y : ℝ} (hy : 0 < y) : HasDerivAt F1 (F2 y) y := by
  have hq : qe y - 1 ≠ 0 := by have := qe_gt_one hy; linarith
  have hd := ((hasDerivAt_qe y).const_mul (-(2 * Real.pi))).div
    (((hasDerivAt_qe y).sub_const 1).pow 2) (pow_ne_zero 2 hq)
  unfold F1 F2
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq hd
    (Filter.Eventually.of_forall fun _ => rfl)) ?_
  try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply]
  field_simp
  ring

lemma hasDerivAt_F2 {y : ℝ} (hy : 0 < y) : HasDerivAt F2 (F3 y) y := by
  have hq : qe y - 1 ≠ 0 := by have := qe_gt_one hy; linarith
  have hd := (((hasDerivAt_qe y).const_mul ((2 * Real.pi) ^ 2)).mul
    ((hasDerivAt_qe y).add_const 1)).div (((hasDerivAt_qe y).sub_const 1).pow 3) (pow_ne_zero 3 hq)
  unfold F2 F3
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq hd
    (Filter.Eventually.of_forall fun _ => rfl)) ?_
  try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply]
  field_simp
  ring

lemma hasDerivAt_F3 {y : ℝ} (hy : 0 < y) : HasDerivAt F3 (F4 y) y := by
  have hq : qe y - 1 ≠ 0 := by have := qe_gt_one hy; linarith
  have hd := (((hasDerivAt_qe y).const_mul (-(2 * Real.pi) ^ 3)).mul
    ((((hasDerivAt_qe y).pow 2).add ((hasDerivAt_qe y).const_mul 4)).add_const 1)).div
    (((hasDerivAt_qe y).sub_const 1).pow 4) (pow_ne_zero 4 hq)
  unfold F3 F4
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq hd
    (Filter.Eventually.of_forall fun _ => rfl)) ?_
  try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply]
  field_simp
  ring

/-- The series `wS` in closed form: `wS(y) = q (q³ + 11q² + 11q + 1) / (q - 1)⁵`. -/
lemma wS_eq {y : ℝ} (hy : 0 < y) :
    wS y = qe y * (qe y ^ 3 + 11 * qe y ^ 2 + 11 * qe y + 1) / (qe y - 1) ^ 5 := by
  set x : ℝ := Real.exp (-(2 * Real.pi * y)) with hx
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := by rw [hx, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  have hterm : ∀ ℓ : ℕ, ((ℓ : ℝ) + 1) ^ 4 * Real.exp (-(2 * Real.pi * ((ℓ : ℝ) + 1) * y)) =
      ((ℓ : ℝ) + 1) ^ 4 * x ^ (ℓ + 1) := by
    intro ℓ
    rw [hx, ← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  unfold wS
  simp_rw [hterm]
  rw [(hasSum_pow_four_mul_geometric hx0 hx1).tsum_eq]
  have hq : qe y = 1 / x := by
    rw [hx, qe, one_div, ← Real.exp_neg, neg_neg]
  rw [hq]
  have hxne : x ≠ 0 := (Real.exp_pos _).ne'
  have h1x : 1 - x ≠ 0 := by linarith
  field_simp
  try ring

/-- `w(y) = y⁵ F₄(y) / 12` for `y > 0`. -/
lemma w_eq_F4 {y : ℝ} (hy : 0 < y) : w y = y ^ 5 * F4 y / 12 := by
  unfold w F4
  rw [wS_eq hy]
  ring

/-! ### `g(y) = y⁵ / (12 (y² + a²))` and its derivatives -/

noncomputable def g0 (a y : ℝ) : ℝ := y ^ 5 / (12 * (y ^ 2 + a ^ 2))
noncomputable def g1 (a y : ℝ) : ℝ := y ^ 4 * (5 * a ^ 2 + 3 * y ^ 2) / (12 * (y ^ 2 + a ^ 2) ^ 2)
noncomputable def g2 (a y : ℝ) : ℝ :=
  y ^ 3 * (10 * a ^ 4 + 9 * a ^ 2 * y ^ 2 + 3 * y ^ 4) / (6 * (y ^ 2 + a ^ 2) ^ 3)
noncomputable def g3 (a y : ℝ) : ℝ :=
  y ^ 2 * (10 * a ^ 6 + 5 * a ^ 4 * y ^ 2 + 4 * a ^ 2 * y ^ 4 + y ^ 6) / (2 * (y ^ 2 + a ^ 2) ^ 4)
noncomputable def g4 (a y : ℝ) : ℝ :=
  2 * a ^ 4 * y * (5 * a ^ 4 - 10 * a ^ 2 * y ^ 2 + y ^ 4) / (y ^ 2 + a ^ 2) ^ 5

lemma hasDerivAt_g0 {a : ℝ} (ha : 0 < a) (y : ℝ) : HasDerivAt (g0 a) (g1 a y) y := by
  have hne : 12 * (y ^ 2 + a ^ 2) ≠ 0 := by positivity
  have hd := (hasDerivAt_pow 5 y).div (((hasDerivAt_pow 2 y).add_const (a ^ 2)).const_mul 12) hne
  unfold g0 g1
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq hd
    (Filter.Eventually.of_forall fun _ => rfl)) ?_
  try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply]
  field_simp
  ring

lemma hasDerivAt_g1 {a : ℝ} (ha : 0 < a) (y : ℝ) : HasDerivAt (g1 a) (g2 a y) y := by
  have hne : 12 * (y ^ 2 + a ^ 2) ^ 2 ≠ 0 := by positivity
  have hd := ((hasDerivAt_pow 4 y).mul (((hasDerivAt_pow 2 y).const_mul 3).const_add (5 * a ^ 2))).div
    ((((hasDerivAt_pow 2 y).add_const (a ^ 2)).pow 2).const_mul 12) hne
  unfold g1 g2
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq hd
    (Filter.Eventually.of_forall fun _ => rfl)) ?_
  try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply]
  field_simp
  ring

lemma hasDerivAt_g2 {a : ℝ} (ha : 0 < a) (y : ℝ) : HasDerivAt (g2 a) (g3 a y) y := by
  have hne : 6 * (y ^ 2 + a ^ 2) ^ 3 ≠ 0 := by positivity
  have hd := ((hasDerivAt_pow 3 y).mul
      ((((hasDerivAt_pow 2 y).const_mul (9 * a ^ 2)).const_add (10 * a ^ 4)).add
        ((hasDerivAt_pow 4 y).const_mul 3))).div
    ((((hasDerivAt_pow 2 y).add_const (a ^ 2)).pow 3).const_mul 6) hne
  unfold g2 g3
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq hd
    (Filter.Eventually.of_forall fun _ => rfl)) ?_
  try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply]
  field_simp
  ring

lemma hasDerivAt_g3 {a : ℝ} (ha : 0 < a) (y : ℝ) : HasDerivAt (g3 a) (g4 a y) y := by
  have hne : 2 * (y ^ 2 + a ^ 2) ^ 4 ≠ 0 := by positivity
  have hd := ((hasDerivAt_pow 2 y).mul
      (((((hasDerivAt_pow 2 y).const_mul (5 * a ^ 4)).const_add (10 * a ^ 6)).add
        ((hasDerivAt_pow 4 y).const_mul (4 * a ^ 2))).add (hasDerivAt_pow 6 y))).div
    ((((hasDerivAt_pow 2 y).add_const (a ^ 2)).pow 4).const_mul 2) hne
  unfold g3 g4
  refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq hd
    (Filter.Eventually.of_forall fun _ => rfl)) ?_
  try simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply]
  field_simp
  ring

end Apery

namespace Apery

open MeasureTheory Set

/-! ### Bounds, integrability and the first integral `∫₀^∞ g₄ = 1/2` -/

lemma abs_g4_le {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 ≤ y) :
    |g4 a y| ≤ 10 * a ^ 3 / (y ^ 2 + a ^ 2) ^ 2 := by
  unfold g4
  have hden : 0 < y ^ 2 + a ^ 2 := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (y ^ 2 + a ^ 2) ^ 5),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : |2 * a ^ 4 * y * (5 * a ^ 4 - 10 * a ^ 2 * y ^ 2 + y ^ 4)| ≤
      2 * a ^ 4 * y * (10 * (y ^ 2 + a ^ 2) ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * a ^ 4 * y)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a ^ 2 - y ^ 2), sq_nonneg y, sq_nonneg a,
      mul_nonneg (sq_nonneg a) (sq_nonneg y)]
  have h2 : y ≤ (y ^ 2 + a ^ 2) / (2 * a) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (y - a)]
  calc |2 * a ^ 4 * y * (5 * a ^ 4 - 10 * a ^ 2 * y ^ 2 + y ^ 4)| * (y ^ 2 + a ^ 2) ^ 2
      ≤ 2 * a ^ 4 * y * (10 * (y ^ 2 + a ^ 2) ^ 2) * (y ^ 2 + a ^ 2) ^ 2 := by gcongr
    _ ≤ 2 * a ^ 4 * ((y ^ 2 + a ^ 2) / (2 * a)) * (10 * (y ^ 2 + a ^ 2) ^ 2) *
          (y ^ 2 + a ^ 2) ^ 2 := by gcongr
    _ = 10 * a ^ 3 * (y ^ 2 + a ^ 2) ^ 5 := by
          field_simp

lemma inv_sq_add_le {a : ℝ} (ha : 0 < a) (y : ℝ) :
    1 / (y ^ 2 + a ^ 2) ≤ (1 + 1 / a ^ 2) * (1 / (1 + y ^ 2)) := by
  rw [div_le_iff₀ (by positivity)]
  have : (1 + 1 / a ^ 2) * (1 / (1 + y ^ 2)) * (y ^ 2 + a ^ 2) =
      (y ^ 2 + a ^ 2 + y ^ 2 / a ^ 2 + 1) / (1 + y ^ 2) := by field_simp; ring
  rw [this, le_div_iff₀ (by positivity)]
  have : 0 ≤ y ^ 2 / a ^ 2 := by positivity
  nlinarith

/-- `g₄ · h` is integrable on `(0, ∞)` whenever `h` is measurable and bounded by `1/(y²+a²)`
-type control: we only need the three cases below. -/
lemma integrableOn_g4 {a : ℝ} (ha : 0 < a) : IntegrableOn (g4 a) (Ioi 0) := by
  have hg : IntegrableOn (fun y : ℝ => (10 * a ^ 3 / a ^ 2 * (1 + 1 / a ^ 2)) * (1 + y ^ 2)⁻¹)
      (Ioi 0) := (integrable_inv_one_add_sq.const_mul _).integrableOn
  have hcont : Continuous (g4 a) := by
    unfold g4
    exact (by fun_prop : Continuous fun y : ℝ => 2 * a ^ 4 * y * (5 * a ^ 4 - 10 * a ^ 2 * y ^ 2 + y ^ 4)).div
      (by fun_prop) (fun y => by positivity)
  refine hg.mono' hcont.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
  have hy : 0 < y := hy
  rw [Real.norm_eq_abs]
  calc |g4 a y| ≤ 10 * a ^ 3 / (y ^ 2 + a ^ 2) ^ 2 := abs_g4_le ha hy.le
    _ ≤ 10 * a ^ 3 / (a ^ 2 * (y ^ 2 + a ^ 2)) := by
        gcongr
        nlinarith [sq_nonneg y]
    _ = 10 * a ^ 3 / a ^ 2 * (1 / (y ^ 2 + a ^ 2)) := by field_simp
    _ ≤ 10 * a ^ 3 / a ^ 2 * ((1 + 1 / a ^ 2) * (1 / (1 + y ^ 2))) := by
        gcongr; exact inv_sq_add_le ha y
    _ = _ := by ring

lemma tendsto_g3_atTop {a : ℝ} (ha : 0 < a) : Tendsto (g3 a) atTop (𝓝 (1 / 2)) := by
  have hφ : Tendsto (fun u : ℝ => (10 * a ^ 6 * u ^ 6 + 5 * a ^ 4 * u ^ 4 + 4 * a ^ 2 * u ^ 2 + 1) /
      (2 * (1 + a ^ 2 * u ^ 2) ^ 4)) (𝓝 0) (𝓝 (1 / 2)) := by
    have : ContinuousAt (fun u : ℝ => (10 * a ^ 6 * u ^ 6 + 5 * a ^ 4 * u ^ 4 + 4 * a ^ 2 * u ^ 2 + 1) /
        (2 * (1 + a ^ 2 * u ^ 2) ^ 4)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h0 := this.tendsto
    simpa using h0
  have := hφ.comp tendsto_inv_atTop_zero
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  simp only [Function.comp, g3]
  field_simp

/-- `∫₀^∞ g₄(y) dy = 1/2`. -/
lemma integral_g4 {a : ℝ} (ha : 0 < a) : ∫ y in Ioi 0, g4 a y = 1 / 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (f := g3 a) (f' := g4 a)
    (fun y _ => hasDerivAt_g3 ha y) (integrableOn_g4 ha) (tendsto_g3_atTop ha)
  rw [h]; simp [g3]

end Apery

namespace Apery

open Complex in
/-- The Mittag-Leffler expansion of `F(y) = 1/(e^{2πy} - 1)`:
`F(y) = -1/2 + 1/(2πy) + (1/π) ∑_{n ≥ 1} y/(y² + n²)`, from Mathlib's `cot_series_rep`. -/
lemma F0_series {y : ℝ} (hy : 0 < y) :
    F0 y = -1 / 2 + 1 / (2 * Real.pi * y) +
      (1 / Real.pi) * ∑' n : ℕ, y / (y ^ 2 + ((n : ℝ) + 1) ^ 2) := by
  have hx : (I * (y : ℂ)) ∈ integerComplement := by
    rw [integerComplement_eq]
    rintro ⟨n, hn⟩
    have h := congrArg Complex.im hn
    simp at h
    linarith
  have h := cot_series_rep hx
  -- the left-hand side
  have hs : Real.sinh (Real.pi * y) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have hL : (Real.pi : ℂ) * cot (Real.pi * (I * y)) =
      -I * ((Real.pi * (Real.cosh (Real.pi * y) / Real.sinh (Real.pi * y)) : ℝ) : ℂ) := by
    rw [cot_eq_cos_div_sin, show (Real.pi : ℂ) * (I * y) = ((Real.pi * y : ℝ) : ℂ) * I by
      push_cast; ring, cos_mul_I, sin_mul_I, ← ofReal_cosh, ← ofReal_sinh]
    have hs' : (Real.sinh (Real.pi * y) : ℂ) ≠ 0 := by exact_mod_cast hs
    push_cast
    field_simp
    ring_nf
    simp [I_sq]
  -- the right-hand side
  have hR : (1 / (I * (y : ℂ)) + ∑' n : ℕ+, (1 / (I * y - n) + 1 / (I * y + n))) =
      -I * ((1 / y + ∑' n : ℕ, 2 * y / (y ^ 2 + ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
    have hterm : ∀ n : ℕ+, (1 / (I * (y : ℂ) - n) + 1 / (I * y + n)) =
        -I * ((2 * y / (y ^ 2 + ((n : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) := by
      intro n
      have h1 : I * (y : ℂ) - n ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      have h2 : I * (y : ℂ) + n ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      have h3 : ((y : ℂ) ^ 2 + ((n : ℕ) : ℂ) ^ 2) ≠ 0 := by
        have : (0 : ℝ) < y ^ 2 + ((n : ℕ) : ℝ) ^ 2 := by positivity
        exact_mod_cast this.ne'
      push_cast
      rw [div_add_div _ _ h1 h2, div_eq_iff (mul_ne_zero h1 h2)]
      have hIy : (I * (y : ℂ) - n) * (I * y + n) = -((y : ℂ) ^ 2 + ((n : ℕ) : ℂ) ^ 2) := by
        ring_nf; rw [I_sq]; ring
      rw [hIy]
      field_simp
      ring
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_pnat_eq_tsum_succ (f := fun m : ℕ => ((2 * y / (y ^ 2 + (m : ℝ) ^ 2) : ℝ) : ℂ))]
    push_cast
    rw [one_div, mul_inv, Complex.inv_I]
    ring
  rw [hL, hR] at h
  have hI : (-I : ℂ) ≠ 0 := by simp
  have h' := mul_left_cancel₀ hI h
  have hreal : Real.pi * (Real.cosh (Real.pi * y) / Real.sinh (Real.pi * y)) =
      1 / y + ∑' n : ℕ, 2 * y / (y ^ 2 + ((n : ℝ) + 1) ^ 2) := by exact_mod_cast h'
  -- `cosh/sinh = 1 + 2 F₀`
  have hcoth : Real.cosh (Real.pi * y) / Real.sinh (Real.pi * y) = 1 + 2 * F0 y := by
    rw [Real.cosh_eq, Real.sinh_eq, F0, qe]
    have hq : Real.exp (2 * Real.pi * y) = Real.exp (Real.pi * y) ^ 2 := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have hq1 : Real.exp (2 * Real.pi * y) - 1 ≠ 0 := by
      have := qe_gt_one hy; unfold qe at this; linarith
    have he : Real.exp (-(Real.pi * y)) = 1 / Real.exp (Real.pi * y) := by
      rw [Real.exp_neg, one_div]
    rw [he]
    have hpos : Real.exp (Real.pi * y) ≠ 0 := (Real.exp_pos _).ne'
    rw [hq] at hq1 ⊢
    field_simp
    ring
  rw [hcoth] at hreal
  have hsum : ∑' n : ℕ, 2 * y / (y ^ 2 + ((n : ℝ) + 1) ^ 2) =
      2 * ∑' n : ℕ, y / (y ^ 2 + ((n : ℝ) + 1) ^ 2) := by
    rw [← tsum_mul_left]; congr 1; funext n; ring
  rw [hsum] at hreal
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  set S := ∑' n : ℕ, y / (y ^ 2 + ((n : ℝ) + 1) ^ 2) with hS
  have h2 : F0 y = (1 / y + 2 * S) / (2 * Real.pi) - 1 / 2 := by
    field_simp at hreal ⊢
    linear_combination hreal
  rw [h2]
  field_simp
  ring

end Apery

end

-- ===== module Apery.HermiteIntegrals
section

/-!
# The rational integrals in Hermite's formula

* `∫₀^∞ g₄(y)/y dy = π/a`;
* `∫₀^∞ g₄(y) y/(y² + n²) dy = π a⁴/(a + n)⁵` for `n > 0` (separate closed forms for `n ≠ a` and
  `n = a`).
The antiderivatives (a rational function plus arctan terms) are verified by differentiation.
-/

open Filter Topology Set MeasureTheory

namespace Apery

/-- `g₄(y) / y` as a rational function (continuous at `0`). -/
noncomputable def h4 (a y : ℝ) : ℝ := 2 * a ^ 4 * (5 * a ^ 4 - 10 * a ^ 2 * y ^ 2 + y ^ 4) / (y ^ 2 + a ^ 2) ^ 5

lemma g4_div_eq_h4 (a : ℝ) {y : ℝ} (hy : y ≠ 0) : g4 a y / y = h4 a y := by
  unfold g4 h4; field_simp

lemma abs_h4_le {a : ℝ} (ha : 0 < a) (y : ℝ) : |h4 a y| ≤ 20 / (y ^ 2 + a ^ 2) := by
  unfold h4
  have hden : 0 < y ^ 2 + a ^ 2 := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (y ^ 2 + a ^ 2) ^ 5),
    div_le_div_iff₀ (by positivity) hden]
  have h1 : |2 * a ^ 4 * (5 * a ^ 4 - 10 * a ^ 2 * y ^ 2 + y ^ 4)| ≤ 2 * a ^ 4 * (10 * (y ^ 2 + a ^ 2) ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * a ^ 4)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a ^ 2 - y ^ 2), sq_nonneg y, sq_nonneg a,
      mul_nonneg (sq_nonneg a) (sq_nonneg y)]
  have h2 : a ^ 4 ≤ (y ^ 2 + a ^ 2) ^ 2 := by nlinarith [sq_nonneg y, sq_nonneg a, mul_nonneg (sq_nonneg y) (sq_nonneg a)]
  calc |2 * a ^ 4 * (5 * a ^ 4 - 10 * a ^ 2 * y ^ 2 + y ^ 4)| * (y ^ 2 + a ^ 2)
      ≤ 2 * a ^ 4 * (10 * (y ^ 2 + a ^ 2) ^ 2) * (y ^ 2 + a ^ 2) := by gcongr
    _ ≤ 2 * (y ^ 2 + a ^ 2) ^ 2 * (10 * (y ^ 2 + a ^ 2) ^ 2) * (y ^ 2 + a ^ 2) := by gcongr
    _ = 20 * (y ^ 2 + a ^ 2) ^ 5 := by ring

lemma integrableOn_of_le_inv_sq {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    {C : ℝ} (hC : ∀ y, 0 < y → |f y| ≤ C / (y ^ 2 + a ^ 2)) : IntegrableOn f (Ioi 0) := by
  have hg : IntegrableOn (fun y : ℝ => (C * (1 + 1 / a ^ 2)) * (1 + y ^ 2)⁻¹) (Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul _).integrableOn
  refine hg.mono' hf ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
  have hy : 0 < y := hy
  rw [Real.norm_eq_abs]
  have hC0 : 0 ≤ C := by
    by_contra hneg
    push Not at hneg
    have h1 := hC y hy
    have h2 : C / (y ^ 2 + a ^ 2) < 0 := div_neg_of_neg_of_pos hneg (by positivity)
    linarith [abs_nonneg (f y)]
  calc |f y| ≤ C / (y ^ 2 + a ^ 2) := hC y hy
    _ = C * (1 / (y ^ 2 + a ^ 2)) := by ring
    _ ≤ C * ((1 + 1 / a ^ 2) * (1 / (1 + y ^ 2))) := by gcongr; exact inv_sq_add_le ha y
    _ = _ := by ring

/-- The limit `arctan (y / c) → π/2` as `y → ∞`, for `c > 0`. -/
lemma tendsto_arctan_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun y : ℝ => Real.arctan (y / c)) atTop (𝓝 (Real.pi / 2)) :=
  (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hc)

/-! ### `∫₀^∞ g₄(y)/y dy = π / a` -/

/-- Antiderivative of `h₄`. -/
noncomputable def A1 (a y : ℝ) : ℝ :=
  2 / a * Real.arctan (y / a) +
    2 * y * (12 * a ^ 6 + 14 * a ^ 4 * y ^ 2 + 11 * a ^ 2 * y ^ 4 + 3 * y ^ 6) / (3 * (a ^ 2 + y ^ 2) ^ 4)

lemma hasDerivAt_A1 {a : ℝ} (ha : 0 < a) (y : ℝ) : HasDerivAt (A1 a) (h4 a y) y := by
  have h1 := ((hasDerivAt_id y).div_const a).arctan.const_mul (2 / a)
  have hne : 3 * (a ^ 2 + y ^ 2) ^ 4 ≠ 0 := by positivity
  have hnum := ((hasDerivAt_id y).const_mul 2).mul
    (((((hasDerivAt_pow 2 y).const_mul (14 * a ^ 4)).const_add (12 * a ^ 6)).add
      ((hasDerivAt_pow 4 y).const_mul (11 * a ^ 2))).add ((hasDerivAt_pow 6 y).const_mul 3))
  have h2 := hnum.div ((((hasDerivAt_pow 2 y).const_add (a ^ 2)).pow 4).const_mul 3) hne
  have h := h1.add h2
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [A1, id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  · simp only [h4, id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    field_simp
    ring

lemma tendsto_A1_atTop {a : ℝ} (ha : 0 < a) : Tendsto (A1 a) atTop (𝓝 (Real.pi / a)) := by
  have h1 : Tendsto (fun y : ℝ => 2 / a * Real.arctan (y / a)) atTop (𝓝 (2 / a * (Real.pi / 2))) :=
    (tendsto_arctan_div_atTop ha).const_mul _
  have hφ : Tendsto (fun u : ℝ => 2 * u * (12 * a ^ 6 * u ^ 6 + 14 * a ^ 4 * u ^ 4 + 11 * a ^ 2 * u ^ 2 + 3) /
      (3 * (a ^ 2 * u ^ 2 + 1) ^ 4)) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun u : ℝ => 2 * u * (12 * a ^ 6 * u ^ 6 + 14 * a ^ 4 * u ^ 4 + 11 * a ^ 2 * u ^ 2 + 3) /
        (3 * (a ^ 2 * u ^ 2 + 1) ^ 4)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa using this.tendsto
  have h2 : Tendsto (fun y : ℝ => 2 * y * (12 * a ^ 6 + 14 * a ^ 4 * y ^ 2 + 11 * a ^ 2 * y ^ 4 + 3 * y ^ 6) /
      (3 * (a ^ 2 + y ^ 2) ^ 4)) atTop (𝓝 0) := by
    refine (hφ.comp tendsto_inv_atTop_zero).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp]
    field_simp
  have := h1.add h2
  unfold A1
  convert this using 2
  field_simp
  ring

lemma continuous_g4 (a : ℝ) (ha : 0 < a) : Continuous (g4 a) := by
  unfold g4
  exact (by fun_prop : Continuous fun y : ℝ => 2 * a ^ 4 * y * (5 * a ^ 4 - 10 * a ^ 2 * y ^ 2 + y ^ 4)).div
    (by fun_prop) (fun y => by positivity)

lemma integrableOn_h4 {a : ℝ} (ha : 0 < a) : IntegrableOn (h4 a) (Ioi 0) := by
  have hcont : Continuous (h4 a) := by
    unfold h4
    exact (by fun_prop : Continuous fun y : ℝ => 2 * a ^ 4 * (5 * a ^ 4 - 10 * a ^ 2 * y ^ 2 + y ^ 4)).div
      (by fun_prop) (fun y => by positivity)
  exact integrableOn_of_le_inv_sq ha hcont.aestronglyMeasurable (fun y _ => abs_h4_le ha y)

/-- `∫₀^∞ g₄(y)/y dy = π/a`. -/
lemma integral_h4 {a : ℝ} (ha : 0 < a) : ∫ y in Ioi 0, h4 a y = Real.pi / a := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (f := A1 a) (f' := h4 a)
    (fun y _ => hasDerivAt_A1 ha y) (integrableOn_h4 ha) (tendsto_A1_atTop ha)
  rw [h]; simp [A1]


/-! ### `∫₀^∞ g₄(y) y/(y² + n²) dy = π a⁴/(a + n)⁵` -/

/-- The integrand `g₄(y) · y/(y² + n²)`. -/
noncomputable def k4 (a n y : ℝ) : ℝ := g4 a y * (y / (y ^ 2 + n ^ 2))

lemma abs_k4_le {a n : ℝ} (ha : 0 < a) (hn : 0 < n) {y : ℝ} (hy : 0 < y) :
    |k4 a n y| ≤ 5 * a / n / (y ^ 2 + a ^ 2) := by
  unfold k4
  have h1 := abs_g4_le ha hy.le
  have h2 : y / (y ^ 2 + n ^ 2) ≤ 1 / (2 * n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (y - n)]
  have h3 : 0 ≤ y / (y ^ 2 + n ^ 2) := by positivity
  rw [abs_mul, abs_of_nonneg h3]
  calc |g4 a y| * (y / (y ^ 2 + n ^ 2)) ≤ 10 * a ^ 3 / (y ^ 2 + a ^ 2) ^ 2 * (1 / (2 * n)) := by gcongr
    _ ≤ 10 * a ^ 3 / (a ^ 2 * (y ^ 2 + a ^ 2)) * (1 / (2 * n)) := by
        gcongr; nlinarith [sq_nonneg y]
    _ = 5 * a / n / (y ^ 2 + a ^ 2) := by field_simp; ring

lemma integrableOn_k4 {a n : ℝ} (ha : 0 < a) (hn : 0 < n) : IntegrableOn (k4 a n) (Ioi 0) := by
  have hcont : Continuous (k4 a n) := by
    unfold k4
    exact (continuous_g4 a ha).mul ((by fun_prop : Continuous fun y : ℝ => y).div (by fun_prop)
      (fun y => by positivity))
  exact integrableOn_of_le_inv_sq ha hcont.aestronglyMeasurable (fun y hy => abs_k4_le ha hn hy)

/-- Antiderivative of `k4 a n` for `n ≠ a`; `D = a² - n²`. -/
noncomputable def A2 (a n y : ℝ) : ℝ :=
  (2 * a ^ 9 + 20 * a ^ 7 * n ^ 2 + 10 * a ^ 5 * n ^ 4) / (a ^ 2 - n ^ 2) ^ 5 * Real.arctan (y / a) -
    (10 * a ^ 8 * n + 20 * a ^ 6 * n ^ 3 + 2 * a ^ 4 * n ^ 5) / (a ^ 2 - n ^ 2) ^ 5 * Real.arctan (y / n) +
    (y ^ 7 * (3 * (2 * a ^ 8 + 12 * a ^ 6 * n ^ 2 + 2 * a ^ 4 * n ^ 4)) +
      y ^ 5 * (22 * a ^ 10 + 122 * a ^ 8 * n ^ 2 + 2 * a ^ 6 * n ^ 4 - 2 * a ^ 4 * n ^ 6) +
      y ^ 3 * (28 * a ^ 12 + 146 * a ^ 10 * n ^ 2 - 40 * a ^ 8 * n ^ 4 + 10 * a ^ 6 * n ^ 6) +
      y * (3 * (8 * a ^ 14 + 8 * a ^ 12 * n ^ 2))) / (3 * (a ^ 2 - n ^ 2) ^ 4 * (a ^ 2 + y ^ 2) ^ 4)

lemma hasDerivAt_A2 {a n : ℝ} (ha : 0 < a) (hn : 0 < n) (hne : n ≠ a) (y : ℝ) :
    HasDerivAt (A2 a n) (k4 a n y) y := by
  have hD : a ^ 2 - n ^ 2 ≠ 0 := by
    intro h
    have : (a - n) * (a + n) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact hne (by linarith)
    · linarith
  have h1 := ((hasDerivAt_id y).div_const a).arctan.const_mul
    ((2 * a ^ 9 + 20 * a ^ 7 * n ^ 2 + 10 * a ^ 5 * n ^ 4) / (a ^ 2 - n ^ 2) ^ 5)
  have h2 := ((hasDerivAt_id y).div_const n).arctan.const_mul
    ((10 * a ^ 8 * n + 20 * a ^ 6 * n ^ 3 + 2 * a ^ 4 * n ^ 5) / (a ^ 2 - n ^ 2) ^ 5)
  have hne3 : 3 * (a ^ 2 - n ^ 2) ^ 4 * (a ^ 2 + y ^ 2) ^ 4 ≠ 0 := by positivity
  have hnum := ((((hasDerivAt_pow 7 y).mul_const (3 * (2 * a ^ 8 + 12 * a ^ 6 * n ^ 2 + 2 * a ^ 4 * n ^ 4))).add
      ((hasDerivAt_pow 5 y).mul_const (22 * a ^ 10 + 122 * a ^ 8 * n ^ 2 + 2 * a ^ 6 * n ^ 4 - 2 * a ^ 4 * n ^ 6))).add
      ((hasDerivAt_pow 3 y).mul_const (28 * a ^ 12 + 146 * a ^ 10 * n ^ 2 - 40 * a ^ 8 * n ^ 4 + 10 * a ^ 6 * n ^ 6))).add
      ((hasDerivAt_id y).mul_const (3 * (8 * a ^ 14 + 8 * a ^ 12 * n ^ 2)))
  have h3 := hnum.div ((((hasDerivAt_pow 2 y).const_add (a ^ 2)).pow 4).const_mul
    (3 * (a ^ 2 - n ^ 2) ^ 4)) hne3
  have h := (h1.sub h2).add h3
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [A2, id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  · simp only [k4, g4, id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    have hyn : y ^ 2 + n ^ 2 ≠ 0 := by positivity
    have hya : a ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp
    ring

lemma tendsto_A2_atTop {a n : ℝ} (ha : 0 < a) (hn : 0 < n) (hne : n ≠ a) :
    Tendsto (A2 a n) atTop (𝓝 (Real.pi * a ^ 4 / (a + n) ^ 5)) := by
  have hD : a ^ 2 - n ^ 2 ≠ 0 := by
    intro h
    have : (a - n) * (a + n) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact hne (by linarith)
    · linarith
  have h1 := (tendsto_arctan_div_atTop ha).const_mul
    ((2 * a ^ 9 + 20 * a ^ 7 * n ^ 2 + 10 * a ^ 5 * n ^ 4) / (a ^ 2 - n ^ 2) ^ 5)
  have h2 := (tendsto_arctan_div_atTop hn).const_mul
    ((10 * a ^ 8 * n + 20 * a ^ 6 * n ^ 3 + 2 * a ^ 4 * n ^ 5) / (a ^ 2 - n ^ 2) ^ 5)
  have hφ : Tendsto (fun u : ℝ => u * (3 * (2 * a ^ 8 + 12 * a ^ 6 * n ^ 2 + 2 * a ^ 4 * n ^ 4) +
      u ^ 2 * (22 * a ^ 10 + 122 * a ^ 8 * n ^ 2 + 2 * a ^ 6 * n ^ 4 - 2 * a ^ 4 * n ^ 6) +
      u ^ 4 * (28 * a ^ 12 + 146 * a ^ 10 * n ^ 2 - 40 * a ^ 8 * n ^ 4 + 10 * a ^ 6 * n ^ 6) +
      u ^ 6 * (3 * (8 * a ^ 14 + 8 * a ^ 12 * n ^ 2))) / (3 * (a ^ 2 - n ^ 2) ^ 4 * (a ^ 2 * u ^ 2 + 1) ^ 4))
      (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun u : ℝ => u * (3 * (2 * a ^ 8 + 12 * a ^ 6 * n ^ 2 + 2 * a ^ 4 * n ^ 4) +
        u ^ 2 * (22 * a ^ 10 + 122 * a ^ 8 * n ^ 2 + 2 * a ^ 6 * n ^ 4 - 2 * a ^ 4 * n ^ 6) +
        u ^ 4 * (28 * a ^ 12 + 146 * a ^ 10 * n ^ 2 - 40 * a ^ 8 * n ^ 4 + 10 * a ^ 6 * n ^ 6) +
        u ^ 6 * (3 * (8 * a ^ 14 + 8 * a ^ 12 * n ^ 2))) / (3 * (a ^ 2 - n ^ 2) ^ 4 * (a ^ 2 * u ^ 2 + 1) ^ 4)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp; positivity)
    simpa using this.tendsto
  have h3 : Tendsto (fun y : ℝ => (y ^ 7 * (3 * (2 * a ^ 8 + 12 * a ^ 6 * n ^ 2 + 2 * a ^ 4 * n ^ 4)) +
      y ^ 5 * (22 * a ^ 10 + 122 * a ^ 8 * n ^ 2 + 2 * a ^ 6 * n ^ 4 - 2 * a ^ 4 * n ^ 6) +
      y ^ 3 * (28 * a ^ 12 + 146 * a ^ 10 * n ^ 2 - 40 * a ^ 8 * n ^ 4 + 10 * a ^ 6 * n ^ 6) +
      y * (3 * (8 * a ^ 14 + 8 * a ^ 12 * n ^ 2))) / (3 * (a ^ 2 - n ^ 2) ^ 4 * (a ^ 2 + y ^ 2) ^ 4))
      atTop (𝓝 0) := by
    refine (hφ.comp tendsto_inv_atTop_zero).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp]
    field_simp
  have := (h1.sub h2).add h3
  unfold A2
  convert this using 2
  have hsum : a + n ≠ 0 := by positivity
  have hdiff : a - n ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hDf : a ^ 2 - n ^ 2 = (a - n) * (a + n) := by ring
  rw [hDf]
  field_simp
  ring

/-- `∫₀^∞ g₄(y) y/(y² + n²) dy = π a⁴/(a + n)⁵` for `n ≠ a`. -/
lemma integral_k4_ne {a n : ℝ} (ha : 0 < a) (hn : 0 < n) (hne : n ≠ a) :
    ∫ y in Ioi 0, k4 a n y = Real.pi * a ^ 4 / (a + n) ^ 5 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (f := A2 a n) (f' := k4 a n)
    (fun y _ => hasDerivAt_A2 ha hn hne y) (integrableOn_k4 ha hn) (tendsto_A2_atTop ha hn hne)
  rw [h]; simp [A2]

/-- Antiderivative of `k4 a a`. -/
noncomputable def A2e (a y : ℝ) : ℝ :=
  Real.arctan (y / a) / (16 * a) +
    y * (-15 * a ^ 8 + 730 * a ^ 6 * y ^ 2 + 32 * a ^ 4 * y ^ 4 + 70 * a ^ 2 * y ^ 6 + 15 * y ^ 8) /
      (240 * (a ^ 2 + y ^ 2) ^ 5)

lemma hasDerivAt_A2e {a : ℝ} (ha : 0 < a) (y : ℝ) : HasDerivAt (A2e a) (k4 a a y) y := by
  have h1 := ((hasDerivAt_id y).div_const a).arctan.div_const (16 * a)
  have hne : 240 * (a ^ 2 + y ^ 2) ^ 5 ≠ 0 := by positivity
  have hnum := (hasDerivAt_id y).mul
    (((((((hasDerivAt_pow 2 y).const_mul (730 * a ^ 6)).const_add (-15 * a ^ 8)).add
      ((hasDerivAt_pow 4 y).const_mul (32 * a ^ 4))).add ((hasDerivAt_pow 6 y).const_mul (70 * a ^ 2))).add
      ((hasDerivAt_pow 8 y).const_mul 15)))
  have h2 := hnum.div ((((hasDerivAt_pow 2 y).const_add (a ^ 2)).pow 5).const_mul 240) hne
  have h := h1.add h2
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [A2e, id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  · simp only [k4, g4, id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    have hya : a ^ 2 + y ^ 2 ≠ 0 := by positivity
    have hya' : y ^ 2 + a ^ 2 ≠ 0 := by positivity
    field_simp
    ring

lemma tendsto_A2e_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (A2e a) atTop (𝓝 (Real.pi * a ^ 4 / (a + a) ^ 5)) := by
  have h1 := (tendsto_arctan_div_atTop ha).div_const (16 * a)
  have hφ : Tendsto (fun u : ℝ => u * (-15 * a ^ 8 * u ^ 8 + 730 * a ^ 6 * u ^ 6 + 32 * a ^ 4 * u ^ 4 +
      70 * a ^ 2 * u ^ 2 + 15) / (240 * (a ^ 2 * u ^ 2 + 1) ^ 5)) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun u : ℝ => u * (-15 * a ^ 8 * u ^ 8 + 730 * a ^ 6 * u ^ 6 + 32 * a ^ 4 * u ^ 4 +
        70 * a ^ 2 * u ^ 2 + 15) / (240 * (a ^ 2 * u ^ 2 + 1) ^ 5)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa using this.tendsto
  have h2 : Tendsto (fun y : ℝ => y * (-15 * a ^ 8 + 730 * a ^ 6 * y ^ 2 + 32 * a ^ 4 * y ^ 4 +
      70 * a ^ 2 * y ^ 6 + 15 * y ^ 8) / (240 * (a ^ 2 + y ^ 2) ^ 5)) atTop (𝓝 0) := by
    refine (hφ.comp tendsto_inv_atTop_zero).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp]
    field_simp
  have := h1.add h2
  unfold A2e
  convert this using 2
  field_simp
  ring

/-- `∫₀^∞ g₄(y) y/(y² + a²) dy = π a⁴/(2a)⁵`. -/
lemma integral_k4_eq {a : ℝ} (ha : 0 < a) :
    ∫ y in Ioi 0, k4 a a y = Real.pi * a ^ 4 / (a + a) ^ 5 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (f := A2e a) (f' := k4 a a)
    (fun y _ => hasDerivAt_A2e ha y) (integrableOn_k4 ha ha) (tendsto_A2e_atTop ha)
  rw [h]; simp [A2e]

/-- `∫₀^∞ g₄(y) y/(y² + n²) dy = π a⁴/(a + n)⁵` for all `n > 0`. -/
lemma integral_k4 {a n : ℝ} (ha : 0 < a) (hn : 0 < n) :
    ∫ y in Ioi 0, k4 a n y = Real.pi * a ^ 4 / (a + n) ^ 5 := by
  rcases eq_or_ne n a with rfl | hne
  · exact integral_k4_eq ha
  · exact integral_k4_ne ha hn hne

end Apery

end

-- ===== module Apery.HermiteIBP
section

/-!
# Four integrations by parts: `∫₀^∞ g F₄ = ∫₀^∞ g₄ F₀`

Uniform bounds `|F_m(y)| ≤ c_m (1+2πy)^{m+1} / (2π y^{m+1} e^{2πy})` and `|g_j(y)| ≤ c_j y^{5-j}/a²`
give integrability of the products and vanishing boundary terms at `0⁺` and `∞`.
-/

open Filter Topology Set MeasureTheory

namespace Apery

/-! ### Bounds for `F_m` -/

lemma qe_sub_one_ge {y : ℝ} : 2 * Real.pi * y ≤ qe y - 1 := by
  unfold qe; linarith [Real.add_one_le_exp (2 * Real.pi * y)]

lemma one_div_qe_sub_one_le {y : ℝ} (hy : 0 < y) :
    1 / (qe y - 1) ≤ (1 + 2 * Real.pi * y) / (2 * Real.pi * y * qe y) := by
  have hq := qe_gt_one hy
  have h := qe_sub_one_ge (y := y)
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [qe_pos y]

/-- Generic estimate `N / (q-1)^(m+1) ≤ c (1+2πy)^(m+1) / (2π y^(m+1) q)` when
`N ≤ (2π)^m c q^m`. -/
lemma F_bound_aux {y : ℝ} (hy : 0 < y) (m : ℕ) {N c : ℝ} (hN : 0 ≤ N)
    (hNc : N ≤ (2 * Real.pi) ^ m * c * qe y ^ m) :
    N / (qe y - 1) ^ (m + 1) ≤ c * (1 + 2 * Real.pi * y) ^ (m + 1) / (2 * Real.pi * y ^ (m + 1) * qe y) := by
  have hq := qe_gt_one hy
  have hq0 := qe_pos y
  have h1 : 1 / (qe y - 1) ^ (m + 1) ≤ ((1 + 2 * Real.pi * y) / (2 * Real.pi * y * qe y)) ^ (m + 1) := by
    rw [one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) (one_div_qe_sub_one_le hy) _
  calc N / (qe y - 1) ^ (m + 1) = N * (1 / (qe y - 1) ^ (m + 1)) := by ring
    _ ≤ ((2 * Real.pi) ^ m * c * qe y ^ m) * ((1 + 2 * Real.pi * y) / (2 * Real.pi * y * qe y)) ^ (m + 1) :=
        mul_le_mul hNc h1 (by positivity) (by
          have : 0 ≤ N := hN
          exact le_trans this hNc)
    _ = c * (1 + 2 * Real.pi * y) ^ (m + 1) / (2 * Real.pi * y ^ (m + 1) * qe y) := by
        have h2pi : (2 * Real.pi) ≠ 0 := by positivity
        have hqne : qe y ≠ 0 := hq0.ne'
        rw [div_pow, mul_pow (2 * Real.pi * y) (qe y), mul_pow (2 * Real.pi) y, pow_succ (2 * Real.pi),
          pow_succ (qe y), pow_succ y]
        field_simp
        try ring

lemma abs_F0_le {y : ℝ} (hy : 0 < y) :
    |F0 y| ≤ 1 * (1 + 2 * Real.pi * y) ^ (0 + 1) / (2 * Real.pi * y ^ (0 + 1) * qe y) := by
  have hq := qe_gt_one hy
  rw [F0, abs_of_pos (by positivity)]
  have := F_bound_aux hy 0 (N := 1) (c := 1) (by norm_num) (by simp)
  simpa using this

lemma abs_F1_le {y : ℝ} (hy : 0 < y) :
    |F1 y| ≤ 1 * (1 + 2 * Real.pi * y) ^ (1 + 1) / (2 * Real.pi * y ^ (1 + 1) * qe y) := by
  have hq := qe_gt_one hy
  have hq0 := qe_pos y
  have : F1 y = -((2 * Real.pi) * qe y / (qe y - 1) ^ 2) := by unfold F1; ring
  rw [this, abs_neg, abs_of_pos (by positivity)]
  exact F_bound_aux hy 1 (by positivity) (by ring_nf; rfl)

lemma abs_F2_le {y : ℝ} (hy : 0 < y) :
    |F2 y| ≤ 2 * (1 + 2 * Real.pi * y) ^ (2 + 1) / (2 * Real.pi * y ^ (2 + 1) * qe y) := by
  have hq := qe_gt_one hy
  have hq0 := qe_pos y
  rw [F2, abs_of_pos (by positivity)]
  refine F_bound_aux hy 2 (by positivity) ?_
  have h1 : qe y + 1 ≤ 2 * qe y := by linarith
  calc (2 * Real.pi) ^ 2 * qe y * (qe y + 1) ≤ (2 * Real.pi) ^ 2 * qe y * (2 * qe y) := by gcongr
    _ = (2 * Real.pi) ^ 2 * 2 * qe y ^ 2 := by ring

lemma abs_F3_le {y : ℝ} (hy : 0 < y) :
    |F3 y| ≤ 6 * (1 + 2 * Real.pi * y) ^ (3 + 1) / (2 * Real.pi * y ^ (3 + 1) * qe y) := by
  have hq := qe_gt_one hy
  have hq0 := qe_pos y
  have : F3 y = -((2 * Real.pi) ^ 3 * qe y * (qe y ^ 2 + 4 * qe y + 1) / (qe y - 1) ^ 4) := by
    unfold F3; ring
  rw [this, abs_neg, abs_of_pos (by positivity)]
  refine F_bound_aux hy 3 (by positivity) ?_
  have h1 : qe y ^ 2 + 4 * qe y + 1 ≤ 6 * qe y ^ 2 := by nlinarith
  calc (2 * Real.pi) ^ 3 * qe y * (qe y ^ 2 + 4 * qe y + 1)
      ≤ (2 * Real.pi) ^ 3 * qe y * (6 * qe y ^ 2) := by gcongr
    _ = (2 * Real.pi) ^ 3 * 6 * qe y ^ 3 := by ring

lemma abs_F4_le {y : ℝ} (hy : 0 < y) :
    |F4 y| ≤ 24 * (1 + 2 * Real.pi * y) ^ (4 + 1) / (2 * Real.pi * y ^ (4 + 1) * qe y) := by
  have hq := qe_gt_one hy
  have hq0 := qe_pos y
  rw [F4, abs_of_pos (by positivity)]
  refine F_bound_aux hy 4 (by positivity) ?_
  have h1 : qe y ^ 3 + 11 * qe y ^ 2 + 11 * qe y + 1 ≤ 24 * qe y ^ 3 := by
    nlinarith [sq_nonneg (qe y), mul_pos hq0 hq0]
  calc (2 * Real.pi) ^ 4 * qe y * (qe y ^ 3 + 11 * qe y ^ 2 + 11 * qe y + 1)
      ≤ (2 * Real.pi) ^ 4 * qe y * (24 * qe y ^ 3) := by gcongr
    _ = (2 * Real.pi) ^ 4 * 24 * qe y ^ 4 := by ring

/-! ### Bounds for `g_j` -/

lemma abs_g0_le {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 ≤ y) : |g0 a y| ≤ 1 / 12 * y ^ 5 / a ^ 2 := by
  unfold g0
  rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_nonneg hy 5, sq_nonneg y, mul_nonneg (pow_nonneg hy 5) (sq_nonneg y)]

lemma abs_g1_le {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 ≤ y) : |g1 a y| ≤ 5 / 12 * y ^ 4 / a ^ 2 := by
  unfold g1
  rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : 0 ≤ y ^ 4 := by positivity
  nlinarith [mul_nonneg h4 (sq_nonneg y), mul_nonneg (mul_nonneg h4 (sq_nonneg y)) (sq_nonneg y),
    mul_nonneg (mul_nonneg h4 (sq_nonneg y)) (sq_nonneg a), mul_nonneg h4 (sq_nonneg a),
    mul_nonneg (mul_nonneg h4 (sq_nonneg a)) (sq_nonneg a)]

lemma abs_g2_le {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 ≤ y) : |g2 a y| ≤ 10 / 6 * y ^ 3 / a ^ 2 := by
  unfold g2
  rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : 0 ≤ y ^ 3 := by positivity
  have hs : 0 ≤ (y ^ 2 + a ^ 2) := by positivity
  have key : 10 * a ^ 4 + 9 * a ^ 2 * y ^ 2 + 3 * y ^ 4 ≤ 10 * (y ^ 2 + a ^ 2) ^ 2 := by
    nlinarith [sq_nonneg y, sq_nonneg a, mul_nonneg (sq_nonneg y) (sq_nonneg a)]
  calc y ^ 3 * (10 * a ^ 4 + 9 * a ^ 2 * y ^ 2 + 3 * y ^ 4) * a ^ 2
      ≤ y ^ 3 * (10 * (y ^ 2 + a ^ 2) ^ 2) * a ^ 2 := by gcongr
    _ ≤ y ^ 3 * (10 * (y ^ 2 + a ^ 2) ^ 2) * (y ^ 2 + a ^ 2) := by gcongr; nlinarith [sq_nonneg y]
    _ = 10 / 6 * y ^ 3 * (6 * (y ^ 2 + a ^ 2) ^ 3) := by ring

lemma abs_g3_le {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 ≤ y) : |g3 a y| ≤ 5 * y ^ 2 / a ^ 2 := by
  unfold g3
  rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have hs : 0 ≤ (y ^ 2 + a ^ 2) := by positivity
  have key : 10 * a ^ 6 + 5 * a ^ 4 * y ^ 2 + 4 * a ^ 2 * y ^ 4 + y ^ 6 ≤ 10 * (y ^ 2 + a ^ 2) ^ 3 := by
    nlinarith [sq_nonneg y, sq_nonneg a, mul_nonneg (sq_nonneg y) (sq_nonneg a),
      mul_nonneg (mul_nonneg (sq_nonneg y) (sq_nonneg a)) (sq_nonneg y),
      mul_nonneg (mul_nonneg (sq_nonneg y) (sq_nonneg a)) (sq_nonneg a),
      pow_nonneg (sq_nonneg y) 3, pow_nonneg (sq_nonneg a) 3]
  calc y ^ 2 * (10 * a ^ 6 + 5 * a ^ 4 * y ^ 2 + 4 * a ^ 2 * y ^ 4 + y ^ 6) * a ^ 2
      ≤ y ^ 2 * (10 * (y ^ 2 + a ^ 2) ^ 3) * a ^ 2 := by gcongr
    _ ≤ y ^ 2 * (10 * (y ^ 2 + a ^ 2) ^ 3) * (y ^ 2 + a ^ 2) := by gcongr; nlinarith [sq_nonneg y]
    _ = 5 * y ^ 2 * (2 * (y ^ 2 + a ^ 2) ^ 4) := by ring

lemma g4_eq_mul_h4 (a y : ℝ) : g4 a y = y * h4 a y := by
  unfold g4 h4; ring

lemma abs_g4_le' {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 ≤ y) : |g4 a y| ≤ 20 * y / a ^ 2 := by
  rw [g4_eq_mul_h4, abs_mul, abs_of_nonneg hy]
  have h := abs_h4_le ha y
  have h2 : 20 / (y ^ 2 + a ^ 2) ≤ 20 / a ^ 2 := by
    gcongr; nlinarith [sq_nonneg y]
  calc y * |h4 a y| ≤ y * (20 / a ^ 2) := by gcongr; exact h.trans h2
    _ = 20 * y / a ^ 2 := by ring

/-! ### Product bounds -/

/-- `|G F| ≤ 4 y^e (1+2πy)^5 / (a² q)` from `|G| ≤ c y^(m+1+e)/a²`, `|F| ≤ d (1+2πy)^(m+1)/(2π y^(m+1) q)`,
`c d ≤ 8π`, `m + 1 ≤ 5`. -/
lemma prod_bound_aux {a y : ℝ} (ha : 0 < a) (hy : 0 < y) {G Fv c d : ℝ} {m e : ℕ}
    (hG : |G| ≤ c * y ^ (m + 1 + e) / a ^ 2)
    (hF : |Fv| ≤ d * (1 + 2 * Real.pi * y) ^ (m + 1) / (2 * Real.pi * y ^ (m + 1) * qe y))
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c * d ≤ 8 * Real.pi) (hm : m + 1 ≤ 5) :
    |G * Fv| ≤ 4 * y ^ e * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y) := by
  have hq := qe_pos y
  have hpi := Real.pi_pos
  have hb : 1 ≤ 1 + 2 * Real.pi * y := by nlinarith
  have hpow : (1 + 2 * Real.pi * y) ^ (m + 1) ≤ (1 + 2 * Real.pi * y) ^ 5 :=
    pow_le_pow_right₀ hb hm
  rw [abs_mul]
  calc |G| * |Fv| ≤ (c * y ^ (m + 1 + e) / a ^ 2) *
        (d * (1 + 2 * Real.pi * y) ^ (m + 1) / (2 * Real.pi * y ^ (m + 1) * qe y)) :=
        mul_le_mul hG hF (abs_nonneg _) (by positivity)
    _ = (c * d / (2 * Real.pi)) * (y ^ e * (1 + 2 * Real.pi * y) ^ (m + 1) / (a ^ 2 * qe y)) := by
        rw [pow_add, pow_add]
        field_simp
        try ring
    _ ≤ (8 * Real.pi / (2 * Real.pi)) * (y ^ e * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y)) := by
        gcongr
    _ = 4 * y ^ e * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y) := by
        field_simp
        try ring

lemma abs_g0F4_le {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 < y) :
    |g0 a y * F4 y| ≤ 4 * y ^ 0 * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y) :=
  prod_bound_aux ha hy (m := 4) (e := 0) (abs_g0_le ha hy.le) (abs_F4_le hy) (by norm_num) (by norm_num)
    (by nlinarith [Real.pi_gt_three]) (by norm_num)
lemma abs_g1F3_le {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 < y) :
    |g1 a y * F3 y| ≤ 4 * y ^ 0 * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y) :=
  prod_bound_aux ha hy (m := 3) (e := 0) (abs_g1_le ha hy.le) (abs_F3_le hy) (by norm_num) (by norm_num)
    (by nlinarith [Real.pi_gt_three]) (by norm_num)
lemma abs_g2F2_le {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 < y) :
    |g2 a y * F2 y| ≤ 4 * y ^ 0 * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y) :=
  prod_bound_aux ha hy (m := 2) (e := 0) (abs_g2_le ha hy.le) (abs_F2_le hy) (by norm_num) (by norm_num)
    (by nlinarith [Real.pi_gt_three]) (by norm_num)
lemma abs_g3F1_le {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 < y) :
    |g3 a y * F1 y| ≤ 4 * y ^ 0 * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y) :=
  prod_bound_aux ha hy (m := 1) (e := 0) (abs_g3_le ha hy.le) (abs_F1_le hy) (by norm_num) (by norm_num)
    (by nlinarith [Real.pi_gt_three]) (by norm_num)
lemma abs_g4F0_le {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 < y) :
    |g4 a y * F0 y| ≤ 4 * y ^ 0 * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y) :=
  prod_bound_aux ha hy (m := 0) (e := 0) (by simpa using abs_g4_le' ha hy.le) (abs_F0_le hy) (by norm_num)
    (by norm_num) (by nlinarith [Real.pi_gt_three]) (by norm_num)
lemma abs_g0F3_le {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 < y) :
    |g0 a y * F3 y| ≤ 4 * y ^ 1 * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y) :=
  prod_bound_aux ha hy (m := 3) (e := 1) (abs_g0_le ha hy.le) (abs_F3_le hy) (by norm_num) (by norm_num)
    (by nlinarith [Real.pi_gt_three]) (by norm_num)
lemma abs_g1F2_le {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 < y) :
    |g1 a y * F2 y| ≤ 4 * y ^ 1 * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y) :=
  prod_bound_aux ha hy (m := 2) (e := 1) (abs_g1_le ha hy.le) (abs_F2_le hy) (by norm_num) (by norm_num)
    (by nlinarith [Real.pi_gt_three]) (by norm_num)
lemma abs_g2F1_le {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 < y) :
    |g2 a y * F1 y| ≤ 4 * y ^ 1 * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y) :=
  prod_bound_aux ha hy (m := 1) (e := 1) (abs_g2_le ha hy.le) (abs_F1_le hy) (by norm_num) (by norm_num)
    (by nlinarith [Real.pi_gt_three]) (by norm_num)
lemma abs_g3F0_le {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 < y) :
    |g3 a y * F0 y| ≤ 4 * y ^ 1 * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y) :=
  prod_bound_aux ha hy (m := 0) (e := 1) (abs_g3_le ha hy.le) (abs_F0_le hy) (by norm_num) (by norm_num)
    (by nlinarith [Real.pi_gt_three]) (by norm_num)

/-! ### `(1 + x)^5 e^{-x} ≤ C e^{-x/2}` -/

lemma poly_exp_bound {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ 5 * Real.exp (-x) ≤ 122912 * Real.exp (-(x / 2)) := by
  have h1 : (1 + x) ^ 5 ≤ 32 * (1 + x ^ 5) := by
    rcases le_or_gt x 1 with h | h
    · have : (1 + x) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have : 0 ≤ x ^ 5 := by positivity
      nlinarith
    · have : (1 + x) ^ 5 ≤ (2 * x) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have : 0 ≤ x ^ 5 := by positivity
      nlinarith
  have h2 := Real.pow_div_factorial_le_exp (x := x / 2) (by positivity) 5
  have h3 : x ^ 5 ≤ 3840 * Real.exp (x / 2) := by
    rw [Nat.factorial] at h2; norm_num at h2
    have : (x / 2) ^ 5 = x ^ 5 / 32 := by ring
    rw [this] at h2
    linarith
  have h4 : (1 : ℝ) ≤ Real.exp (x / 2) := Real.one_le_exp (by positivity)
  have h5 : (1 + x) ^ 5 ≤ 122912 * Real.exp (x / 2) := by nlinarith
  have he : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have he2 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
  calc (1 + x) ^ 5 * Real.exp (-x) ≤ 122912 * Real.exp (x / 2) * Real.exp (-x) := by
        gcongr
    _ = 122912 * Real.exp (-(x / 2)) * (Real.exp (x / 2) * Real.exp (-(x / 2))) := by rw [he]; ring
    _ = 122912 * Real.exp (-(x / 2)) := by rw [he2, mul_one]

lemma bound_exp {a y : ℝ} (ha : 0 < a) (hy : 0 < y) (e : ℕ) :
    4 * y ^ e * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y) ≤
      4 * 122912 / a ^ 2 * (y ^ e * Real.exp (-(Real.pi * y))) := by
  have h := poly_exp_bound (x := 2 * Real.pi * y) (by positivity)
  have hq : qe y = Real.exp (2 * Real.pi * y) := rfl
  have hinv : 1 / qe y = Real.exp (-(2 * Real.pi * y)) := by rw [hq, Real.exp_neg, one_div]
  have hx2 : -(2 * Real.pi * y / 2) = -(Real.pi * y) := by ring
  rw [hx2] at h
  calc 4 * y ^ e * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y)
      = 4 / a ^ 2 * y ^ e * ((1 + 2 * Real.pi * y) ^ 5 * (1 / qe y)) := by field_simp
    _ = 4 / a ^ 2 * y ^ e * ((1 + 2 * Real.pi * y) ^ 5 * Real.exp (-(2 * Real.pi * y))) := by rw [hinv]
    _ ≤ 4 / a ^ 2 * y ^ e * (122912 * Real.exp (-(Real.pi * y))) := by gcongr
    _ = _ := by ring

/-! ### Continuity, integrability, limits -/

lemma continuous_qe : Continuous qe := by unfold qe; fun_prop

lemma qe_sub_one_ne {y : ℝ} (hy : y ∈ Ioi (0 : ℝ)) : qe y - 1 ≠ 0 := by
  have := qe_gt_one (show (0 : ℝ) < y from hy); linarith

lemma continuousOn_F0 : ContinuousOn F0 (Ioi 0) := by
  unfold F0; exact ContinuousOn.div continuousOn_const (by (try unfold qe); fun_prop) fun y hy => qe_sub_one_ne hy
lemma continuousOn_F1 : ContinuousOn F1 (Ioi 0) := by
  unfold F1; exact ContinuousOn.div (by (try unfold qe); fun_prop) (by (try unfold qe); fun_prop) fun y hy => pow_ne_zero _ (qe_sub_one_ne hy)
lemma continuousOn_F2 : ContinuousOn F2 (Ioi 0) := by
  unfold F2; exact ContinuousOn.div (by (try unfold qe); fun_prop) (by (try unfold qe); fun_prop) fun y hy => pow_ne_zero _ (qe_sub_one_ne hy)
lemma continuousOn_F3 : ContinuousOn F3 (Ioi 0) := by
  unfold F3; exact ContinuousOn.div (by (try unfold qe); fun_prop) (by (try unfold qe); fun_prop) fun y hy => pow_ne_zero _ (qe_sub_one_ne hy)
lemma continuousOn_F4 : ContinuousOn F4 (Ioi 0) := by
  unfold F4; exact ContinuousOn.div (by (try unfold qe); fun_prop) (by (try unfold qe); fun_prop) fun y hy => pow_ne_zero _ (qe_sub_one_ne hy)

lemma continuous_g0 {a : ℝ} (ha : 0 < a) : Continuous (g0 a) := by
  unfold g0; exact (by fun_prop : Continuous fun y : ℝ => y ^ 5).div (by fun_prop) (fun y => by positivity)
lemma continuous_g1 {a : ℝ} (ha : 0 < a) : Continuous (g1 a) := by
  unfold g1; exact (by fun_prop : Continuous fun y : ℝ => y ^ 4 * (5 * a ^ 2 + 3 * y ^ 2)).div (by fun_prop) (fun y => by positivity)
lemma continuous_g2 {a : ℝ} (ha : 0 < a) : Continuous (g2 a) := by
  unfold g2; exact (by fun_prop : Continuous fun y : ℝ => y ^ 3 * (10 * a ^ 4 + 9 * a ^ 2 * y ^ 2 + 3 * y ^ 4)).div (by fun_prop) (fun y => by positivity)
lemma continuous_g3 {a : ℝ} (ha : 0 < a) : Continuous (g3 a) := by
  unfold g3; exact (by fun_prop : Continuous fun y : ℝ => y ^ 2 * (10 * a ^ 6 + 5 * a ^ 4 * y ^ 2 + 4 * a ^ 2 * y ^ 4 + y ^ 6)).div (by fun_prop) (fun y => by positivity)

/-- Integrability on `(0, ∞)` of a product bounded by `4 y^0 (1+2πy)^5/(a² q)`. -/
lemma integrableOn_of_prod_bound {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hb : ∀ y, 0 < y → |f y| ≤ 4 * y ^ 0 * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y)) :
    IntegrableOn f (Ioi 0) := by
  have hg : IntegrableOn (fun y : ℝ => 4 * 122912 / a ^ 2 * (y ^ 0 * Real.exp (-(Real.pi * y)))) (Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul 0 Real.pi_pos).const_mul _
  refine hg.mono' (hf.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
  have hy : 0 < y := hy
  rw [Real.norm_eq_abs]
  exact (hb y hy).trans (bound_exp ha hy 0)

/-- Vanishing at `0⁺` and `∞` of a product bounded by `4 y (1+2πy)^5/(a² q)`. -/
lemma tendsto_of_prod_bound {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hb : ∀ y, 0 < y → |f y| ≤ 4 * y ^ 1 * (1 + 2 * Real.pi * y) ^ 5 / (a ^ 2 * qe y)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := by
  have hb' : ∀ y, 0 < y → |f y| ≤ 4 * 122912 / a ^ 2 * (y ^ 1 * Real.exp (-(Real.pi * y))) :=
    fun y hy => (hb y hy).trans (bound_exp ha hy 1)
  constructor
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun y => abs_nonneg _)
      (eventually_nhdsWithin_of_forall fun y hy => hb' y hy) ?_
    have hc : Continuous fun y : ℝ => 4 * 122912 / a ^ 2 * (y ^ 1 * Real.exp (-(Real.pi * y))) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    convert this using 2
    simp
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun y => abs_nonneg _)
      ((eventually_gt_atTop 0).mono fun y hy => hb' y hy) ?_
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop Real.pi_pos)
    have h2 : Tendsto (fun y : ℝ => y ^ 1 * Real.exp (-(Real.pi * y))) atTop (𝓝 0) := by
      have := h1.const_mul (1 / Real.pi)
      rw [mul_zero] at this
      refine this.congr' (Filter.Eventually.of_forall fun y => ?_)
      simp only [Function.comp, id, pow_one]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    simpa using h2.const_mul (4 * 122912 / a ^ 2)

/-! ### The integrations by parts -/

lemma ibp_step {u u' v v' : ℝ → ℝ} (hu : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt u (u' y) y)
    (hv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt v (v' y) y)
    (h1 : IntegrableOn (fun y => u y * v' y) (Ioi 0)) (h2 : IntegrableOn (fun y => u' y * v y) (Ioi 0))
    (h0 : Tendsto (fun y => u y * v y) (𝓝[>] 0) (𝓝 0)) (hinf : Tendsto (fun y => u y * v y) atTop (𝓝 0)) :
    ∫ y in Ioi 0, u y * v' y = -∫ y in Ioi 0, u' y * v y := by
  have := integral_Ioi_mul_deriv_eq_deriv_mul hu hv h1 h2 h0 hinf
  rw [this]; ring

/-- **Four integrations by parts**: `∫₀^∞ g F₄ = ∫₀^∞ g₄ F₀`. -/
theorem integral_g0F4_eq {a : ℝ} (ha : 0 < a) :
    ∫ y in Ioi 0, g0 a y * F4 y = ∫ y in Ioi 0, g4 a y * F0 y := by
  have hg0 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (g0 a) (g1 a y) y := fun y _ => hasDerivAt_g0 ha y
  have hg1 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (g1 a) (g2 a y) y := fun y _ => hasDerivAt_g1 ha y
  have hg2 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (g2 a) (g3 a y) y := fun y _ => hasDerivAt_g2 ha y
  have hg3 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (g3 a) (g4 a y) y := fun y _ => hasDerivAt_g3 ha y
  have hF0 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt F0 (F1 y) y := fun y hy => hasDerivAt_F0 hy
  have hF1 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt F1 (F2 y) y := fun y hy => hasDerivAt_F1 hy
  have hF2 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt F2 (F3 y) y := fun y hy => hasDerivAt_F2 hy
  have hF3 : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt F3 (F4 y) y := fun y hy => hasDerivAt_F3 hy
  have i04 := integrableOn_of_prod_bound ha ((continuous_g0 ha).continuousOn.mul continuousOn_F4)
    (fun y hy => abs_g0F4_le ha hy)
  have i13 := integrableOn_of_prod_bound ha ((continuous_g1 ha).continuousOn.mul continuousOn_F3)
    (fun y hy => abs_g1F3_le ha hy)
  have i22 := integrableOn_of_prod_bound ha ((continuous_g2 ha).continuousOn.mul continuousOn_F2)
    (fun y hy => abs_g2F2_le ha hy)
  have i31 := integrableOn_of_prod_bound ha ((continuous_g3 ha).continuousOn.mul continuousOn_F1)
    (fun y hy => abs_g3F1_le ha hy)
  have i40 := integrableOn_of_prod_bound ha ((continuous_g4 a ha).continuousOn.mul continuousOn_F0)
    (fun y hy => abs_g4F0_le ha hy)
  obtain ⟨z03, t03⟩ := tendsto_of_prod_bound ha (f := fun y => g0 a y * F3 y) (fun y hy => abs_g0F3_le ha hy)
  obtain ⟨z12, t12⟩ := tendsto_of_prod_bound ha (f := fun y => g1 a y * F2 y) (fun y hy => abs_g1F2_le ha hy)
  obtain ⟨z21, t21⟩ := tendsto_of_prod_bound ha (f := fun y => g2 a y * F1 y) (fun y hy => abs_g2F1_le ha hy)
  obtain ⟨z30, t30⟩ := tendsto_of_prod_bound ha (f := fun y => g3 a y * F0 y) (fun y hy => abs_g3F0_le ha hy)
  have s0 := ibp_step hg0 hF3 i04 i13 z03 t03
  have s1 := ibp_step hg1 hF2 i13 i22 z12 t12
  have s2 := ibp_step hg2 hF1 i22 i31 z21 t21
  have s3 := ibp_step hg3 hF0 i31 i40 z30 t30
  rw [s0, s1, s2, s3]; ring

end Apery

end

-- ===== module Apery.HermiteFormula
section

/-!
# Hermite's formula at `s = 5` for integer arguments

`∫₀^∞ w(y) / (y² + j²) dy = j⁴ (ζ(5) - H_j^{(5)}) - 1/4 + 1/(2j)` for `j ≥ 1`,
i.e. the pole moments (2.3) of the paper (Proposition 2.2).
-/

open Filter Topology Set MeasureTheory Finset

namespace Apery

/-- `∫₀^∞ y/(y² + a²)² dy = 1/(2a²)`. -/
lemma integral_y_div_sq_sq {a : ℝ} (ha : 0 < a) :
    ∫ y in Ioi 0, y / (y ^ 2 + a ^ 2) ^ 2 = 1 / (2 * a ^ 2) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => -1 / (2 * (y ^ 2 + a ^ 2))) (y / (y ^ 2 + a ^ 2) ^ 2) y := by
    intro y
    have hne : 2 * (y ^ 2 + a ^ 2) ≠ 0 := by positivity
    have := (hasDerivAt_const y (-1 : ℝ)).div (((hasDerivAt_pow 2 y).add_const (a ^ 2)).const_mul 2) hne
    refine this.congr_deriv ?_
    field_simp
    ring
  have hint : IntegrableOn (fun y : ℝ => y / (y ^ 2 + a ^ 2) ^ 2) (Ioi 0) := by
    refine integrableOn_of_le_inv_sq ha (C := 1 / (2 * a)) ((by fun_prop : Continuous fun y : ℝ => y).div
      (by fun_prop) (fun y => by positivity)).aestronglyMeasurable (fun y hy => ?_)
    rw [abs_of_nonneg (by positivity)]
    have h2 : y / (y ^ 2 + a ^ 2) ≤ 1 / (2 * a) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (y - a)]
    calc y / (y ^ 2 + a ^ 2) ^ 2 = (y / (y ^ 2 + a ^ 2)) * (1 / (y ^ 2 + a ^ 2)) := by
          field_simp
      _ ≤ (1 / (2 * a)) * (1 / (y ^ 2 + a ^ 2)) := by gcongr
      _ = 1 / (2 * a) / (y ^ 2 + a ^ 2) := by ring
  have hlim : Tendsto (fun y : ℝ => -1 / (2 * (y ^ 2 + a ^ 2))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact ((tendsto_pow_atTop two_ne_zero).atTop_add tendsto_const_nhds).const_mul_atTop two_pos
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun y _ => hd y) hint hlim
  rw [this]
  field_simp
  ring

/-- `∫₀^∞ |k4 a n| ≤ 5a / n²`. -/
lemma integral_abs_k4_le {a n : ℝ} (ha : 0 < a) (hn : 0 < n) :
    ∫ y in Ioi 0, |k4 a n y| ≤ 5 * a / n ^ 2 := by
  have hint1 : IntegrableOn (fun y => |k4 a n y|) (Ioi 0) := (integrableOn_k4 ha hn).abs
  have hbase : IntegrableOn (fun y : ℝ => y / (y ^ 2 + a ^ 2) ^ 2) (Ioi 0) := by
    refine integrableOn_of_le_inv_sq ha (C := 1 / (2 * a)) ((by fun_prop : Continuous fun y : ℝ => y).div
      (by fun_prop) (fun y => by positivity)).aestronglyMeasurable (fun y hy => ?_)
    rw [abs_of_nonneg (by positivity)]
    have h2 : y / (y ^ 2 + a ^ 2) ≤ 1 / (2 * a) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (y - a)]
    calc y / (y ^ 2 + a ^ 2) ^ 2 = (y / (y ^ 2 + a ^ 2)) * (1 / (y ^ 2 + a ^ 2)) := by
          field_simp
      _ ≤ (1 / (2 * a)) * (1 / (y ^ 2 + a ^ 2)) := by gcongr
      _ = 1 / (2 * a) / (y ^ 2 + a ^ 2) := by ring
  have hint2 : IntegrableOn (fun y : ℝ => 10 * a ^ 3 / n ^ 2 * (y / (y ^ 2 + a ^ 2) ^ 2)) (Ioi 0) :=
    hbase.const_mul _
  calc ∫ y in Ioi 0, |k4 a n y| ≤ ∫ y in Ioi 0, 10 * a ^ 3 / n ^ 2 * (y / (y ^ 2 + a ^ 2) ^ 2) := by
        refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun y hy => ?_
        have hy : 0 < y := hy
        unfold k4
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ y / (y ^ 2 + n ^ 2))]
        have h1 := abs_g4_le ha hy.le
        have h2 : y / (y ^ 2 + n ^ 2) ≤ y / n ^ 2 := by
          gcongr; nlinarith [sq_nonneg y]
        calc |g4 a y| * (y / (y ^ 2 + n ^ 2)) ≤ 10 * a ^ 3 / (y ^ 2 + a ^ 2) ^ 2 * (y / n ^ 2) := by gcongr
          _ = 10 * a ^ 3 / n ^ 2 * (y / (y ^ 2 + a ^ 2) ^ 2) := by ring
    _ = 10 * a ^ 3 / n ^ 2 * (1 / (2 * a ^ 2)) := by rw [integral_const_mul, integral_y_div_sq_sq ha]
    _ = 5 * a / n ^ 2 := by field_simp; ring

/-- `∑_{n ≥ 0} 1/(n + j + 1)⁵ = ζ(5) - H_j^{(5)}`. -/
lemma tsum_tail_eq (j : ℕ) :
    ∑' n : ℕ, 1 / ((j : ℝ) + ((n : ℝ) + 1)) ^ 5 = zeta5 - (H5 j : ℝ) := by
  have hz : Summable (fun m : ℕ => 1 / (m : ℝ) ^ 5) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h := hz.sum_add_tsum_nat_add (j + 1)
  have hH : ∑ i ∈ range (j + 1), 1 / ((i : ℝ)) ^ 5 = (H5 j : ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, add_zero]
    unfold H5
    push_cast
    have e1 : Finset.Icc 1 j = Finset.Ico 1 (j + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [e1, Finset.sum_Ico_eq_sum_range, show j + 1 - 1 = j by omega]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring_nf
  have htail : ∑' n : ℕ, 1 / ((j : ℝ) + ((n : ℝ) + 1)) ^ 5 = ∑' n : ℕ, 1 / ((n + (j + 1) : ℕ) : ℝ) ^ 5 := by
    refine tsum_congr fun n => ?_
    push_cast; ring_nf
  rw [htail, ← hH]
  unfold zeta5
  linarith

/-- **Hermite's formula at `s = 5`** (the pole moments (2.3) of the paper). -/
theorem hermite_pole (j : ℕ) (hj : 1 ≤ j) :
    ∫ y in Ioi 0, w y / (y ^ 2 + (j : ℝ) ^ 2) =
      (j : ℝ) ^ 4 * (zeta5 - (H5 j : ℝ)) - 1 / 4 + 1 / (2 * (j : ℝ)) := by
  set a : ℝ := (j : ℝ) with ha_def
  have ha : 0 < a := by rw [ha_def]; exact_mod_cast hj
  -- Step 1: `w / (y² + a²) = g₀ · F₄`
  have h1 : ∫ y in Ioi 0, w y / (y ^ 2 + a ^ 2) = ∫ y in Ioi 0, g0 a y * F4 y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy : 0 < y := hy
    have hne : y ^ 2 + a ^ 2 ≠ 0 := by positivity
    rw [w_eq_F4 hy]; unfold g0; field_simp; try ring
  -- Step 2: integrate by parts four times
  rw [h1, integral_g0F4_eq ha]
  -- Step 3: the pointwise decomposition of `g₄ F₀`
  have hdec : ∀ y, 0 < y → g4 a y * F0 y =
      -(1 / 2) * g4 a y + 1 / (2 * Real.pi) * h4 a y + 1 / Real.pi * ∑' n : ℕ, k4 a ((n : ℝ) + 1) y := by
    intro y hy
    rw [F0_series hy, ← g4_div_eq_h4 a hy.ne']
    simp only [k4]
    rw [tsum_mul_left]
    have hy' : y ≠ 0 := hy.ne'
    field_simp
    try ring
  -- Step 4: integrability of the pieces
  have hA : IntegrableOn (fun y => -(1 / 2) * g4 a y) (Ioi 0) := (integrableOn_g4 ha).const_mul _
  have hB : IntegrableOn (fun y => 1 / (2 * Real.pi) * h4 a y) (Ioi 0) := (integrableOn_h4 ha).const_mul _
  have hprod : IntegrableOn (fun y => g4 a y * F0 y) (Ioi 0) :=
    integrableOn_of_prod_bound ha ((continuous_g4 a ha).continuousOn.mul continuousOn_F0)
      (fun y hy => abs_g4F0_le ha hy)
  have hC : IntegrableOn (fun y => 1 / Real.pi * ∑' n : ℕ, k4 a ((n : ℝ) + 1) y) (Ioi 0) := by
    have := (hprod.sub hA).sub hB
    refine this.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy : 0 < y := hy
    simp only [Pi.sub_apply]
    rw [hdec y hy]; ring
  -- Step 5: the series of integrals
  have hnorm : Summable fun n : ℕ => ∫ y in Ioi 0, ‖k4 a ((n : ℝ) + 1) y‖ := by
    have hs : Summable fun n : ℕ => 5 * a / ((n : ℝ) + 1) ^ 2 := by
      have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
      refine (this.mul_left (5 * a)).congr fun n => ?_
      push_cast; ring
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) (fun n => ?_) hs
    simp only [Real.norm_eq_abs]
    exact integral_abs_k4_le ha (by positivity)
  have hsum : ∫ y in Ioi 0, ∑' n : ℕ, k4 a ((n : ℝ) + 1) y =
      ∑' n : ℕ, ∫ y in Ioi 0, k4 a ((n : ℝ) + 1) y :=
    (integral_tsum_of_summable_integral_norm (fun n => integrableOn_k4 ha (by positivity)) hnorm).symm
  have hval : ∀ n : ℕ, ∫ y in Ioi 0, k4 a ((n : ℝ) + 1) y = Real.pi * a ^ 4 / (a + ((n : ℝ) + 1)) ^ 5 :=
    fun n => integral_k4 ha (by positivity)
  -- Step 6: assemble
  have hAB : IntegrableOn (fun y => -(1 / 2) * g4 a y + 1 / (2 * Real.pi) * h4 a y) (Ioi 0) := hA.add hB
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => hdec y hy), integral_add hAB hC,
    integral_add hA hB, integral_const_mul, integral_const_mul, integral_const_mul, integral_g4 ha,
    integral_h4 ha, hsum, tsum_congr hval]
  have htail : ∑' n : ℕ, Real.pi * a ^ 4 / (a + ((n : ℝ) + 1)) ^ 5 =
      Real.pi * a ^ 4 * (zeta5 - (H5 j : ℝ)) := by
    rw [← tsum_tail_eq j, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [ha_def]; ring
  rw [htail]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

end Apery

end

-- ===== module Apery.Positivity
section

/-!
# Proposition 2.2: the moment representation, and positivity of `Δ_K(ζ(5))`

* `pole_moment` : Hermite's formula at `s = 5`,
  `∫₀^∞ w(y) / (y² + j²) dy = j⁴ (ζ(5) - H_j^{(5)}) - 1/4 + 1/(2j)` — proved in
  `Apery.HermiteFormula` (four integrations by parts and the Mittag-Leffler expansion);
* `moment_rep` : `μ_{ζ(5)}(P / D_K) = ∫₀^∞ (P / D_K)(y²) w(y) dy` with integrability, proved from
  the polynomial moments (`mono_moment`), the pole moments and the partial fractions
  (**Proposition 2.2 is now fully proved**);
* `Δ_pos` : `Δ_K(ζ(5)) > 0`, since `G_K(ζ(5))` is the Gram matrix of a positive weight.
-/

open Polynomial MeasureTheory Set Finset
open scoped Matrix

namespace Apery

/-- **Hermite's formula at `s = 5`** (the pole moments of Proposition 2.2), proved in
`Apery.HermiteFormula`. -/
theorem pole_moment (j : ℕ) (hj : 1 ≤ j) :
    ∫ y in Ioi 0, w y / (y ^ 2 + (j : ℝ) ^ 2) =
      (j : ℝ) ^ 4 * (zeta5 - (H5 j : ℝ)) - 1 / 4 + 1 / (2 * (j : ℝ)) :=
  hermite_pole j hj

lemma integrableOn_pole (j : ℕ) (hj : 1 ≤ j) :
    IntegrableOn (fun y => w y / (y ^ 2 + (j : ℝ) ^ 2)) (Ioi 0) := by
  have hg : IntegrableOn (fun y : ℝ => 32 * (y ^ 1 * Real.exp (-(Real.pi * y))) +
      11 * (y ^ 0 * Real.exp (-(Real.pi * y)))) (Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg_mul 1 Real.pi_pos).const_mul 32).add
      ((integrableOn_pow_mul_exp_neg_mul 0 Real.pi_pos).const_mul 11)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  refine hg.mono' (aemeasurable_w.div (by fun_prop : Measurable fun y : ℝ => y ^ 2 + (j : ℝ) ^ 2).aemeasurable).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
  have hy : 0 < y := hy
  have hw := w_pos hy
  have hden : (1 : ℝ) ≤ y ^ 2 + (j : ℝ) ^ 2 := by nlinarith
  rw [Real.norm_of_nonneg (div_nonneg hw.le (by positivity))]
  calc w y / (y ^ 2 + (j : ℝ) ^ 2) ≤ w y := div_le_self hw.le hden
    _ ≤ (32 * y + 11) * Real.exp (-(Real.pi * y)) := w_le hy
    _ = _ := by ring

/-- `P(y²) / D_K(y²) · w(y)`. -/
noncomputable def integrand (K : ℕ) (P : ℚ[X]) (y : ℝ) : ℝ :=
  aeval (y ^ 2) P / aeval (y ^ 2) (D K) * w y

/-- The pointwise decomposition of the integrand, for `y > 0`. -/
lemma integrand_eq_sum (K : ℕ) (P : ℚ[X]) {y : ℝ} (hy : 0 < y) :
    integrand K P y =
      (∑ e ∈ range ((P /ₘ D K).natDegree + 1),
          ((P /ₘ D K).coeff e : ℝ) * (y ^ (2 * e) * w y)) +
        ∑ j ∈ Icc 1 K, (res K P j : ℝ) * (w y / (y ^ 2 + (j : ℝ) ^ 2)) := by
  unfold integrand
  rw [partial_fractions K P (t := y ^ 2) (by positivity), aeval_eq_sum_range, add_mul,
    Finset.sum_mul, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    try simp only [Rat.smul_def, eq_ratCast, ← pow_mul]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The value `μ_{ζ(5)}(P / D_K)` in terms of the coefficients of the quotient and residues. -/
lemma aeval_μX (K : ℕ) (P : ℚ[X]) :
    aeval zeta5 (μX K P) =
      (∑ e ∈ range ((P /ₘ D K).natDegree + 1), ((P /ₘ D K).coeff e : ℝ) * (μmono e : ℝ)) +
        ∑ j ∈ Icc 1 K, (res K P j : ℝ) *
          ((j : ℝ) ^ 4 * (zeta5 - (H5 j : ℝ)) - 1 / 4 + 1 / (2 * (j : ℝ))) := by
  simp only [μX, map_add, aeval_C, map_sum, map_mul, poleValue, map_sub, aeval_X, eq_ratCast]
  congr 1
  · unfold μpoly
    rw [Polynomial.sum_over_range' _ (fun n => by simp) _ (Nat.lt_succ_self _)]
    push_cast
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [res]
    push_cast
    ring

/-- **Proposition 2.2** (the moment representation): for every polynomial `P`, the function
`(P / D_K)(y²) w(y)` is integrable on `(0, ∞)` and its integral is `μ_{ζ(5)}(P / D_K)`. -/
theorem moment_rep (K : ℕ) (P : ℚ[X]) :
    IntegrableOn (integrand K P) (Ioi 0) ∧
      aeval zeta5 (μX K P) = ∫ y in Ioi 0, integrand K P y := by
  set Q := P /ₘ D K with hQ
  have hint1 : ∀ e ∈ range (Q.natDegree + 1),
      IntegrableOn (fun y => (Q.coeff e : ℝ) * (y ^ (2 * e) * w y)) (Ioi 0) :=
    fun e _ => (mono_moment e).1.const_mul _
  have hint2 : ∀ j ∈ Finset.Icc 1 K,
      IntegrableOn (fun y => (res K P j : ℝ) * (w y / (y ^ 2 + (j : ℝ) ^ 2))) (Ioi 0) :=
    fun j hj => (integrableOn_pole j (Finset.mem_Icc.mp hj).1).const_mul _
  have hsumint : IntegrableOn (fun y =>
      (∑ e ∈ range (Q.natDegree + 1), (Q.coeff e : ℝ) * (y ^ (2 * e) * w y)) +
        ∑ j ∈ Icc 1 K, (res K P j : ℝ) * (w y / (y ^ 2 + (j : ℝ) ^ 2))) (Ioi 0) :=
    (integrable_finsetSum _ hint1).add (integrable_finsetSum _ hint2)
  have hEq : EqOn (fun y =>
      (∑ e ∈ range (Q.natDegree + 1), (Q.coeff e : ℝ) * (y ^ (2 * e) * w y)) +
        ∑ j ∈ Icc 1 K, (res K P j : ℝ) * (w y / (y ^ 2 + (j : ℝ) ^ 2))) (integrand K P) (Ioi 0) :=
    fun y hy => (integrand_eq_sum K P hy).symm
  refine ⟨hsumint.congr_fun hEq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hEq, integral_add (integrable_finsetSum _ hint1)
    (integrable_finsetSum _ hint2), integral_finsetSum _ hint1, integral_finsetSum _ hint2,
    aeval_μX]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [integral_const_mul, (mono_moment e).2]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_const_mul, pole_moment j (Finset.mem_Icc.mp hj).1]

/-- The positive weight `ν(y) = D_N(y²)^6 / D_K(y²) · w(y)`. -/
noncomputable def ν (n : ℕ) (y : ℝ) : ℝ :=
  aeval (y ^ 2) (D (3 * n)) ^ 6 / aeval (y ^ 2) (D (40 * n)) * w y

lemma ν_pos (n : ℕ) {y : ℝ} (hy : 0 < y) : 0 < ν n y := by
  unfold ν
  have h1 := aeval_D_pos (3 * n) (t := y ^ 2) (by positivity)
  have h2 := aeval_D_pos (40 * n) (t := y ^ 2) (by positivity)
  have h3 := w_pos hy
  positivity

lemma integrand_eq (n : ℕ) (i j : ℕ) (y : ℝ) :
    integrand (40 * n) (D (3 * n) ^ 6 * X ^ (i + j)) y =
      (y ^ 2) ^ i * (y ^ 2) ^ j * ν n y := by
  simp only [integrand, ν, map_mul, map_pow, aeval_X]
  rw [pow_add]; ring

/-- **Positivity**: `Δ_K(ζ(5)) > 0`, from the moment representation. -/
theorem Δ_pos (n : ℕ) (_hn : 0 < n) : 0 < aeval zeta5 (Δ n) := by
  have hdet : aeval zeta5 (Δ n) = ((G n).map (aeval zeta5)).det := by
    have := RingHom.map_det (aeval zeta5 : ℚ[X] →ₐ[ℚ] ℝ).toRingHom (G n)
    simpa [Δ, RingHom.mapMatrix_apply] using this
  rw [hdet]
  set M : Matrix (Fin (37 * n)) (Fin (37 * n)) ℝ := (G n).map (aeval zeta5) with hM
  have hentry : ∀ i j : Fin (37 * n), M i j =
      ∫ y in Ioi 0, integrand (40 * n) (D (3 * n) ^ 6 * X ^ ((i : ℕ) + (j : ℕ))) y :=
    fun i j => (moment_rep _ _).2
  have hint : ∀ i j : Fin (37 * n),
      IntegrableOn (integrand (40 * n) (D (3 * n) ^ 6 * X ^ ((i : ℕ) + (j : ℕ)))) (Ioi 0) :=
    fun i j => (moment_rep _ _).1
  apply Matrix.PosDef.det_pos
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [star_trivial, hM, Matrix.map_apply, G]
    rw [Nat.add_comm (j : ℕ) i]
  · intro x hx
    set f : Fin (37 * n) → Fin (37 * n) → ℝ → ℝ := fun i j y =>
      x i * x j * integrand (40 * n) (D (3 * n) ^ 6 * X ^ ((i : ℕ) + (j : ℕ))) y with hf
    have hfint : ∀ i j, IntegrableOn (f i j) (Ioi 0) := fun i j => (hint i j).const_mul _
    have hpt : ∀ y, ∑ i, ∑ j, f i j y = (∑ i, x i * (y ^ 2) ^ (i : ℕ)) ^ 2 * ν n y := by
      intro y
      simp only [hf, integrand_eq]
      rw [sq (∑ i, x i * (y ^ 2) ^ (i : ℕ)), Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hq : star x ⬝ᵥ (M *ᵥ x) = ∫ y in Ioi 0, (∑ i, x i * (y ^ 2) ^ (i : ℕ)) ^ 2 * ν n y := by
      have h1 : star x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, ∫ y in Set.Ioi 0, f i j y := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, hentry, hf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]; ring
      rw [h1]
      have h2 : ∀ i, ∑ j, ∫ y in Set.Ioi 0, f i j y = ∫ y in Set.Ioi 0, ∑ j, f i j y :=
        fun i => (integral_finsetSum _ (fun j _ => hfint i j)).symm
      simp_rw [h2]
      rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hfint i j))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => hpt y)
    rw [hq]
    have hsq : IntegrableOn (fun y => (∑ i, x i * (y ^ 2) ^ (i : ℕ)) ^ 2 * ν n y) (Ioi 0) := by
      have : (fun y => (∑ i, x i * (y ^ 2) ^ (i : ℕ)) ^ 2 * ν n y) = fun y => ∑ i, ∑ j, f i j y :=
        funext fun y => (hpt y).symm
      rw [this]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hfint i j
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
        fun y => (∑ i, x i * (y ^ 2) ^ (i : ℕ)) ^ 2 * ν n y := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
      exact mul_nonneg (sq_nonneg _) (ν_pos n hy).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hsq]
    set q : ℝ[X] := ∑ i : Fin (37 * n), C (x i) * X ^ (i : ℕ) with hqdef
    have hqeval : ∀ y : ℝ, q.eval (y ^ 2) = ∑ i, x i * (y ^ 2) ^ (i : ℕ) := by
      intro y; simp [hqdef, eval_finsetSum]
    have hq0 : q ≠ 0 := by
      intro h0
      apply hx
      funext i
      have hc : q.coeff (i : ℕ) = x i := by
        simp only [hqdef, finsetSum_coeff, coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; rw [if_neg]; exact fun h => hb (Fin.ext h.symm)
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [← hc, h0, coeff_zero]; rfl
    have hroots : Set.Finite {t : ℝ | IsRoot q t} := Polynomial.finite_setOfPred_isRoot hq0
    have hB : Set.Finite {y : ℝ | IsRoot q (y ^ 2)} := by
      refine (hroots.image Real.sqrt |>.union (hroots.image fun t => -Real.sqrt t)).subset ?_
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      rcases le_or_gt 0 y with h | h
      · exact Or.inl ⟨y ^ 2, hy, Real.sqrt_sq h⟩
      · exact Or.inr ⟨y ^ 2, hy, by
          show -Real.sqrt (y ^ 2) = y
          rw [Real.sqrt_sq_eq_abs, abs_of_neg h, neg_neg]⟩
    have hsub : Set.Ioi 0 \ {y : ℝ | IsRoot q (y ^ 2)} ⊆
        Function.support (fun y => (∑ i, x i * (y ^ 2) ^ (i : ℕ)) ^ 2 * ν n y) ∩ Set.Ioi 0 := by
      intro y hy
      obtain ⟨hy0, hyB⟩ := hy
      refine ⟨?_, hy0⟩
      simp only [Function.mem_support]
      have hqy : q.eval (y ^ 2) ≠ 0 := fun h => hyB h
      rw [hqeval] at hqy
      exact mul_ne_zero (pow_ne_zero _ hqy) (ν_pos n hy0).ne'
    calc (0 : ENNReal) < ⊤ := ENNReal.zero_lt_top
      _ = volume (Set.Ioi (0 : ℝ) \ {y : ℝ | IsRoot q (y ^ 2)}) := by
        rw [measure_sdiff_null (hB.measure_zero volume), Real.volume_Ioi]
      _ ≤ _ := measure_mono hsub

end Apery

end

-- ===== module Apery.Andreief
section

/-!
# Andréief's identity

For functions `f i, g j : ℝ → ℝ` with `f i * g j` integrable,
`det (∫ f i g j dμ) = (1/n!) ∫ det (f i (x j)) det (g i (x j)) dμⁿ(x)`.
This is (6.10) of the paper in the form used for the Hankel determinant.
-/

open MeasureTheory Finset Equiv

namespace Apery

variable {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ]

/-- The coordinate permutation `x ↦ (i ↦ x (τ i))` as a measurable equivalence. -/
noncomputable def permEquiv (τ : Perm (Fin n)) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  MeasurableEquiv.arrowCongr' τ.symm (MeasurableEquiv.refl ℝ)

lemma permEquiv_apply (τ : Perm (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    permEquiv τ x i = x (τ i) := by
  simp [permEquiv, MeasurableEquiv.arrowCongr', Equiv.arrowCongr']

lemma measurePreserving_permEquiv (τ : Perm (Fin n)) :
    MeasurePreserving (permEquiv τ) (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => μ) :=
  measurePreserving_arrowCongr' (fun _ : Fin n => μ) (fun _ : Fin n => μ) τ.symm (MeasurableEquiv.refl ℝ)
    (fun _ => ⟨(MeasurableEquiv.refl ℝ).measurable, Measure.map_id⟩)

/-- The basic integral `I(ρ) = ∫ ∏ᵢ f (ρ i) (xᵢ) g i (xᵢ)`. -/
noncomputable def andreiefI (f g : Fin n → ℝ → ℝ) (ρ : Perm (Fin n)) : ℝ :=
  ∫ x : Fin n → ℝ, ∏ i, f (ρ i) (x i) * g i (x i) ∂(Measure.pi fun _ : Fin n => μ)

lemma integral_prod_prod_eq (f g : Fin n → ℝ → ℝ) (σ τ : Perm (Fin n)) :
    ∫ x : Fin n → ℝ, (∏ i, f (σ i) (x i)) * (∏ i, g (τ i) (x i)) ∂(Measure.pi fun _ : Fin n => μ) =
      andreiefI (μ := μ) f g (σ * τ⁻¹) := by
  unfold andreiefI
  have hpt : ∀ x : Fin n → ℝ, (∏ i, f (σ i) (x i)) * (∏ i, g (τ i) (x i)) =
      (fun y : Fin n → ℝ => ∏ k, f ((σ * τ⁻¹) k) (y k) * g k (y k)) (permEquiv τ⁻¹ x) := by
    intro x
    simp only [permEquiv_apply, ← Finset.prod_mul_distrib]
    rw [← Equiv.prod_comp τ (fun k => f ((σ * τ⁻¹) k) (x (τ⁻¹ k)) * g k (x (τ⁻¹ k)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Perm.mul_apply]
  simp_rw [hpt]
  exact (measurePreserving_permEquiv (μ := μ) τ⁻¹).integral_comp (permEquiv τ⁻¹).measurableEmbedding
    (fun y : Fin n → ℝ => ∏ k, f ((σ * τ⁻¹) k) (y k) * g k (y k))

/-- **Andréief's identity**. -/
theorem andreief (f g : Fin n → ℝ → ℝ) (hfg : ∀ i j, Integrable (fun x => f i x * g j x) μ) :
    (Matrix.of fun i j => ∫ x, f i x * g j x ∂μ).det =
      (1 / (n.factorial : ℝ)) * ∫ x : Fin n → ℝ,
        (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det
          ∂(Measure.pi fun _ : Fin n => μ) := by
  -- the left-hand side as a sum over permutations of basic integrals
  have hL : (Matrix.of fun i j => ∫ x, f i x * g j x ∂μ).det =
      ∑ ρ : Perm (Fin n), (Perm.sign ρ : ℝ) * andreiefI (μ := μ) f g ρ := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [Matrix.of_apply, andreiefI]
    rw [integral_fintype_prod_eq_prod (fun i x => f (ρ i) x * g i x)]
  -- the right-hand side
  have hint : ∀ σ τ : Perm (Fin n), Integrable
      (fun x : Fin n → ℝ => (Perm.sign σ : ℝ) * (Perm.sign τ : ℝ) *
        ((∏ i, f (σ i) (x i)) * (∏ i, g (τ i) (x i)))) (Measure.pi fun _ : Fin n => μ) := by
    intro σ τ
    have : (fun x : Fin n → ℝ => (∏ i, f (σ i) (x i)) * (∏ i, g (τ i) (x i))) =
        fun x => ∏ i, (fun i y => f (σ i) y * g (τ i) y) i (x i) := by
      funext x; simp only [← Finset.prod_mul_distrib]
    refine Integrable.const_mul ?_ _
    rw [this]
    exact Integrable.fintype_prod fun i => hfg (σ i) (τ i)
  have hR : ∫ x : Fin n → ℝ,
      (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det
        ∂(Measure.pi fun _ : Fin n => μ) =
      ∑ τ : Perm (Fin n), ∑ σ : Perm (Fin n), (Perm.sign σ : ℝ) * (Perm.sign τ : ℝ) *
        andreiefI (μ := μ) f g (σ * τ⁻¹) := by
    have hpt : ∀ x : Fin n → ℝ,
        (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det =
        ∑ τ : Perm (Fin n), ∑ σ : Perm (Fin n), (Perm.sign σ : ℝ) * (Perm.sign τ : ℝ) *
          ((∏ i, f (σ i) (x i)) * (∏ i, g (τ i) (x i))) := by
      intro x
      rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
      simp only [Matrix.of_apply]
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun τ _ => integrable_finsetSum _ (fun σ _ => hint σ τ))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_finsetSum _ (fun σ _ => hint σ τ)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul, integral_prod_prod_eq]
  -- each inner sum is the left-hand side
  have hsign : ∀ σ τ : Perm (Fin n),
      (Perm.sign (σ * τ⁻¹) : ℝ) = (Perm.sign σ : ℝ) * (Perm.sign τ : ℝ) := by
    intro σ τ
    rw [Perm.sign_mul, Perm.sign_inv]
    push_cast
    ring
  have hinner : ∀ τ : Perm (Fin n), ∑ σ : Perm (Fin n), (Perm.sign σ : ℝ) * (Perm.sign τ : ℝ) *
      andreiefI (μ := μ) f g (σ * τ⁻¹) =
      ∑ ρ : Perm (Fin n), (Perm.sign ρ : ℝ) * andreiefI (μ := μ) f g ρ := by
    intro τ
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight τ⁻¹)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.coe_mulRight]
    rw [hsign]
  rw [hR]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, hL]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  try ring

end Apery

end

-- ===== module Apery.DetIntegral
section

/-!
# The Hankel determinant as a multiple integral, (6.10)

`Δ_K(ζ(5)) = (1/h!) ∫_{(0,∞)^h} det(V(y))² ∏ᵢ ν(yᵢ) dy`, where `V(y)` is the Vandermonde matrix
of `y₁², …, y_h²` and `ν(y) = D_N(y²)^6 / D_K(y²) · w(y)`.
-/

open MeasureTheory Set Finset Polynomial

namespace Apery

/-- The measure `dy` on `(0, ∞)`. -/
noncomputable abbrev μpos : Measure ℝ := volume.restrict (Ioi 0)

/-- **(6.10)**: the Hankel determinant as a multiple integral. -/
theorem Δ_eq_integral (n : ℕ) :
    aeval zeta5 (Δ n) = (1 / ((37 * n).factorial : ℝ)) *
      ∫ x : Fin (37 * n) → ℝ, (Matrix.vandermonde fun j => x j ^ 2).det ^ 2 * ∏ j, ν n (x j)
        ∂(Measure.pi fun _ : Fin (37 * n) => μpos) := by
  -- the matrix `G_K(ζ(5))` has entries `∫ (y²)^i · ((y²)^j ν(y)) dy`
  have hdet : aeval zeta5 (Δ n) = ((G n).map (aeval zeta5)).det := by
    have := RingHom.map_det (aeval zeta5 : ℚ[X] →ₐ[ℚ] ℝ).toRingHom (G n)
    simpa [Δ, RingHom.mapMatrix_apply] using this
  set f : Fin (37 * n) → ℝ → ℝ := fun i y => (y ^ 2) ^ (i : ℕ) with hf
  set g : Fin (37 * n) → ℝ → ℝ := fun j y => (y ^ 2) ^ (j : ℕ) * ν n y with hg
  have hentry : (G n).map (aeval zeta5) = Matrix.of fun i j => ∫ y, f i y * g j y ∂μpos := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, G, hf, hg]
    rw [(moment_rep _ _).2]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    rw [integrand_eq]; ring
  have hfg : ∀ i j, Integrable (fun y => f i y * g j y) μpos := by
    intro i j
    have := (moment_rep (40 * n) (D (3 * n) ^ 6 * X ^ ((i : ℕ) + (j : ℕ)))).1
    refine this.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simp only [hf, hg]; rw [integrand_eq]; ring
  rw [hdet, hentry, andreief f g hfg]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  -- `det (f i (x j)) = det Vᵀ` and `det (g i (x j)) = (∏ ν) det Vᵀ`
  have h1 : (Matrix.of fun i j => f i (x j)).det = (Matrix.vandermonde fun j => x j ^ 2).det := by
    rw [← Matrix.det_transpose (Matrix.vandermonde _)]
    refine congrArg Matrix.det ?_
    ext i j; simp [hf, Matrix.vandermonde, Matrix.transpose_apply]
  have h2 : (Matrix.of fun i j => g i (x j)).det =
      (∏ j, ν n (x j)) * (Matrix.vandermonde fun j => x j ^ 2).det := by
    have : (Matrix.of fun i j => g i (x j)) =
        Matrix.of fun i j => ν n (x j) * (Matrix.of fun i j => f i (x j)) i j := by
      ext i j; simp [hf, hg]; ring
    rw [this, Matrix.det_mul_row, h1]
  show (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det =
    (Matrix.vandermonde fun j => x j ^ 2).det ^ 2 * ∏ j, ν n (x j)
  rw [h1, h2]; ring

end Apery

end

-- ===== module Apery.Energy
section

/-!
# Towards the energy bound (6.14): elementary ingredients

* the external field `V(t) = 2π√t + ∫₀¹ log(t+u²) du - 6 ∫₀^α log(t+u²) du` of (6.1);
* the bound `w(y) ≤ (1/π) (1 + 2πy)^5 e^{-2πy}` (a form of (6.11));
* the sum–integral comparison (6.12) for `u ↦ log (t + u²)`.
-/

open Filter Topology Set MeasureTheory Finset

namespace Apery

/-- The external field of (6.1). -/
noncomputable def Vfield (t : ℝ) : ℝ :=
  2 * Real.pi * Real.sqrt t + (∫ u in (0 : ℝ)..1, Real.log (t + u ^ 2)) -
    6 * ∫ u in (0 : ℝ)..(3 / 40), Real.log (t + u ^ 2)

/-- `w(y) ≤ (1/π) (1 + 2πy)^5 e^{-2πy}` for `y > 0`. -/
lemma w_le' {y : ℝ} (hy : 0 < y) :
    w y ≤ 1 / Real.pi * (1 + 2 * Real.pi * y) ^ 5 * Real.exp (-(2 * Real.pi * y)) := by
  rw [w_eq_F4 hy]
  have h := abs_F4_le hy
  have hF : F4 y ≤ 24 * (1 + 2 * Real.pi * y) ^ (4 + 1) / (2 * Real.pi * y ^ (4 + 1) * qe y) :=
    (le_abs_self _).trans h
  have hq : qe y = Real.exp (2 * Real.pi * y) := rfl
  have hqinv : 1 / qe y = Real.exp (-(2 * Real.pi * y)) := by rw [hq, Real.exp_neg, one_div]
  have hqpos := qe_pos y
  calc y ^ 5 * F4 y / 12 ≤ y ^ 5 * (24 * (1 + 2 * Real.pi * y) ^ (4 + 1) / (2 * Real.pi * y ^ (4 + 1) * qe y)) / 12 := by
        gcongr
    _ = 1 / Real.pi * (1 + 2 * Real.pi * y) ^ 5 * (1 / qe y) := by
        field_simp
        ring
    _ = _ := by rw [hqinv]

/-- The monotone comparison (6.12): for `t > 0` and `1 ≤ m`,
`K ∫₀^{m/K} log(t+u²) du ≤ ∑_{j=1}^m log(t + (j/K)²)`. -/
lemma integral_le_sum_log {t : ℝ} (ht : 0 < t) {K : ℝ} (hK : 0 < K) (m : ℕ) :
    K * ∫ u in (0 : ℝ)..((m : ℝ) / K), Real.log (t + u ^ 2) ≤
      ∑ j ∈ range m, Real.log (t + (((j : ℝ) + 1) / K) ^ 2) := by
  -- substitution `u = v / K` and the monotone comparison on `[0, m]`
  have hmono : MonotoneOn (fun v : ℝ => Real.log (t + (v / K) ^ 2)) (Icc 0 (0 + (m : ℝ))) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx.1
    refine Real.log_le_log (by positivity) ?_
    gcongr
  have hcmp := hmono.integral_le_sum
  simp only [zero_add] at hcmp
  -- change of variables in the integral
  have hsub : ∫ u in (0 : ℝ)..((m : ℝ) / K), Real.log (t + u ^ 2) =
      (1 / K) * ∫ v in (0 : ℝ)..(m : ℝ), Real.log (t + (v / K) ^ 2) := by
    have := intervalIntegral.integral_comp_div (fun u => Real.log (t + u ^ 2)) (a := 0) (b := (m : ℝ)) hK.ne'
    simp only [zero_div] at this
    rw [this, smul_eq_mul]; field_simp
  rw [hsub]
  have h1 : K * (1 / K * ∫ v in (0 : ℝ)..(m : ℝ), Real.log (t + (v / K) ^ 2)) =
      ∫ v in (0 : ℝ)..(m : ℝ), Real.log (t + (v / K) ^ 2) := by field_simp
  rw [h1]
  refine hcmp.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring_nf


/-- The reverse comparison (6.12): for `t > 0`, `1 ≤ m ≤ K`,
`∑_{j=1}^m log(t + (j/K)²) ≤ K ∫₀^{m/K} log(t+u²) du + 2 log(2K) + 2`. -/
lemma sum_log_le_integral {t : ℝ} (ht : 0 < t) {K : ℝ} (hK : 1 ≤ K) {m : ℕ} (hm : 1 ≤ m)
    (hmK : (m : ℝ) ≤ K) :
    ∑ j ∈ range m, Real.log (t + (((j : ℝ) + 1) / K) ^ 2) ≤
      K * (∫ u in (0 : ℝ)..((m : ℝ) / K), Real.log (t + u ^ 2)) + 2 * Real.log (2 * K) + 2 := by
  have hK0 : 0 < K := by linarith
  set f : ℝ → ℝ := fun u => Real.log (t + u ^ 2) with hf
  have hfcont : Continuous f := by
    rw [hf]; exact Continuous.log (by fun_prop) (fun u => by positivity)
  have hfint : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hfcont.intervalIntegrable a b
  set c : ℝ := (m : ℝ) / K with hc
  have hc0 : 0 ≤ c := by positivity
  -- (L1) right-endpoint sums vs the shifted integral
  have hmono : MonotoneOn (fun v : ℝ => f ((v + 1) / K)) (Icc 0 (0 + (m : ℝ))) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx.1
    simp only [hf]
    refine Real.log_le_log (by positivity) ?_
    gcongr
  have hcmp := hmono.sum_le_integral
  simp only [zero_add] at hcmp
  have hshift : ∫ v in (0 : ℝ)..(m : ℝ), f ((v + 1) / K) =
      K * ∫ u in (1 / K : ℝ)..(((m : ℝ) + 1) / K), f u := by
    have h1 := intervalIntegral.integral_comp_add_right (fun v => f (v / K)) (a := 0) (b := (m : ℝ)) 1
    have h2 := intervalIntegral.integral_comp_div f (a := 1) (b := (m : ℝ) + 1) hK0.ne'
    simp only [zero_add] at h1
    rw [h1, h2, smul_eq_mul]
  -- (L2) splitting
  have hfint' : IntervalIntegrable (fun u => f (u + c)) volume 0 (1 / K) :=
    (hfcont.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have hsplit : ∫ u in (1 / K : ℝ)..(((m : ℝ) + 1) / K), f u =
      (∫ u in (0 : ℝ)..c, f u) + ∫ u in (0 : ℝ)..(1 / K : ℝ), (f (u + c) - f u) := by
    rw [intervalIntegral.integral_sub hfint' (hfint _ _), intervalIntegral.integral_comp_add_right f c]
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hfint 0 (1 / K))
      (hfint (1 / K) (((m : ℝ) + 1) / K))
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hfint 0 c) (hfint c (((m : ℝ) + 1) / K))
    have e3 : (0 : ℝ) + c = c := by ring
    have e4 : 1 / K + c = ((m : ℝ) + 1) / K := by rw [hc]; field_simp; ring
    rw [e3, e4]
    linarith
  -- (L3) pointwise bound on `(0, 1/K)`
  have hpt : ∀ u ∈ Ioo (0 : ℝ) (1 / K), f (u + c) - f u ≤ 2 * (Real.log (u + c) - Real.log u) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    simp only [hf]
    rw [← Real.log_div (by positivity) (by positivity), ← Real.log_div (by positivity) hu0.ne',
      show (2 : ℝ) * Real.log ((u + c) / u) = Real.log (((u + c) / u) ^ 2) by
        rw [Real.log_pow]; push_cast; ring]
    refine Real.log_le_log (by positivity) ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg u, mul_nonneg ht.le (mul_nonneg hc0 (by positivity : (0:ℝ) ≤ 2 * u + c))]
  -- (L4) the two logarithmic integrals
  have hI1 : ∫ u in (0 : ℝ)..(1 / K : ℝ), Real.log u = 1 / K * Real.log (1 / K) - 1 / K := by
    rw [integral_log]; simp
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcpos : 0 < c := by rw [hc]; exact div_pos (by linarith) hK0
  have hcont2 : IntervalIntegrable (fun u => Real.log (u + c)) volume 0 (1 / K) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.log (by fun_prop) (fun u hu => ?_))
    rw [Set.uIcc_of_le (by positivity)] at hu
    have := hu.1
    exact (by linarith : (0 : ℝ) < u + c).ne'
  have hI2 : ∫ u in (0 : ℝ)..(1 / K : ℝ), Real.log (u + c) ≤ 1 / K * Real.log (((m : ℝ) + 1) / K) := by
    have hle : ∀ u ∈ Icc (0 : ℝ) (1 / K), Real.log (u + c) ≤ Real.log (((m : ℝ) + 1) / K) := by
      intro u hu
      refine Real.log_le_log (by linarith [hu.1]) ?_
      have e : ((m : ℝ) + 1) / K = 1 / K + c := by rw [hc]; field_simp; ring
      rw [e]; linarith [hu.2]
    have := intervalIntegral.integral_mono_on (by positivity) hcont2 intervalIntegrable_const hle
    simpa [intervalIntegral.integral_const] using this
  have hlogint : IntervalIntegrable Real.log volume 0 (1 / K) := intervalIntegral.intervalIntegrable_log'
  have hdiff : ∫ u in (0 : ℝ)..(1 / K : ℝ), (f (u + c) - f u) ≤
      2 * ((∫ u in (0 : ℝ)..(1 / K : ℝ), Real.log (u + c)) - ∫ u in (0 : ℝ)..(1 / K : ℝ), Real.log u) := by
    rw [← intervalIntegral.integral_sub hcont2 hlogint, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo (by positivity) (hfint'.sub (hfint _ _))
      ((hcont2.sub hlogint).const_mul 2) hpt
  -- combine
  have hlog2 : Real.log (((m : ℝ) + 1) / K) - Real.log (1 / K) ≤ Real.log (2 * K) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have e : ((m : ℝ) + 1) / K / (1 / K) = (m : ℝ) + 1 := by field_simp
    rw [e]; linarith
  calc ∑ x ∈ range m, f ((↑x + 1) / K) ≤ ∫ v in (0 : ℝ)..(m : ℝ), f ((v + 1) / K) := hcmp
    _ = K * ((∫ u in (0 : ℝ)..c, f u) + ∫ u in (0 : ℝ)..(1 / K : ℝ), (f (u + c) - f u)) := by
        rw [hshift, hsplit]
    _ ≤ K * ((∫ u in (0 : ℝ)..c, f u) + 2 * ((1 / K * Real.log (((m : ℝ) + 1) / K)) -
          (1 / K * Real.log (1 / K) - 1 / K))) := by
        gcongr
        rw [← hI1]
        exact hdiff.trans (by gcongr)
    _ = K * (∫ u in (0 : ℝ)..c, f u) + 2 * (Real.log (((m : ℝ) + 1) / K) - Real.log (1 / K)) + 2 := by
        field_simp
        ring
    _ ≤ K * (∫ u in (0 : ℝ)..c, f u) + 2 * Real.log (2 * K) + 2 := by
        gcongr


/-- `∫₀^∞ (1 + 2πy)^5 e^{-y/K} dy ≤ (2π)^5 · 32 · 121 · K^6` for `K ≥ 1`. -/
lemma integral_one_add_pow_mul_exp {K : ℝ} (hK : 1 ≤ K) :
    ∫ y in Ioi 0, (1 + 2 * Real.pi * y) ^ 5 * Real.exp (-(1 / K * y)) ≤
      (2 * Real.pi) ^ 5 * 32 * 121 * K ^ 6 := by
  have hK0 : 0 < K := by linarith
  have hr : 0 < 1 / K := by positivity
  have hpi := Real.pi_gt_three
  -- the dominating function
  have hg : IntegrableOn (fun y : ℝ => (2 * Real.pi) ^ 5 * 32 * (y ^ 0 * Real.exp (-(1 / K * y))) +
      (2 * Real.pi) ^ 5 * 32 * (y ^ 5 * Real.exp (-(1 / K * y)))) (Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg_mul 0 hr).const_mul _).add ((integrableOn_pow_mul_exp_neg_mul 5 hr).const_mul _)
  have hle : ∀ y : ℝ, 0 < y → (1 + 2 * Real.pi * y) ^ 5 * Real.exp (-(1 / K * y)) ≤
      (2 * Real.pi) ^ 5 * 32 * (y ^ 0 * Real.exp (-(1 / K * y))) +
        (2 * Real.pi) ^ 5 * 32 * (y ^ 5 * Real.exp (-(1 / K * y))) := by
    intro y hy
    have h1 : (1 + 2 * Real.pi * y) ^ 5 ≤ (2 * Real.pi) ^ 5 * (1 + y) ^ 5 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) 5
    have h2 : (1 + y) ^ 5 ≤ 32 * (1 + y ^ 5) := by
      rcases le_or_gt y 1 with h | h
      · have : (1 + y) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
        have : 0 ≤ y ^ 5 := by positivity
        nlinarith
      · have : (1 + y) ^ 5 ≤ (2 * y) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
        have : 0 ≤ y ^ 5 := by positivity
        nlinarith
    have he : 0 ≤ Real.exp (-(1 / K * y)) := (Real.exp_pos _).le
    calc (1 + 2 * Real.pi * y) ^ 5 * Real.exp (-(1 / K * y))
        ≤ (2 * Real.pi) ^ 5 * (32 * (1 + y ^ 5)) * Real.exp (-(1 / K * y)) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = _ := by simp only [pow_zero, one_mul]; ring
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      fun y : ℝ => (1 + 2 * Real.pi * y) ^ 5 * Real.exp (-(1 / K * y)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => by
      have : (0 : ℝ) < y := hy
      positivity)
  have hmono : ∀ᵐ y ∂(volume.restrict (Ioi 0)), (1 + 2 * Real.pi * y) ^ 5 * Real.exp (-(1 / K * y)) ≤
      (2 * Real.pi) ^ 5 * 32 * (y ^ 0 * Real.exp (-(1 / K * y))) +
        (2 * Real.pi) ^ 5 * 32 * (y ^ 5 * Real.exp (-(1 / K * y))) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => hle y hy)
  calc ∫ y in Ioi 0, (1 + 2 * Real.pi * y) ^ 5 * Real.exp (-(1 / K * y))
      ≤ ∫ y in Ioi 0, ((2 * Real.pi) ^ 5 * 32 * (y ^ 0 * Real.exp (-(1 / K * y))) +
          (2 * Real.pi) ^ 5 * 32 * (y ^ 5 * Real.exp (-(1 / K * y)))) :=
        integral_mono_of_nonneg hnn hg hmono
    _ = (2 * Real.pi) ^ 5 * 32 * ((0 : ℕ).factorial / (1 / K) ^ (0 + 1)) +
          (2 * Real.pi) ^ 5 * 32 * ((5 : ℕ).factorial / (1 / K) ^ (5 + 1)) := by
        rw [integral_add ((integrableOn_pow_mul_exp_neg_mul 0 hr).const_mul _)
          ((integrableOn_pow_mul_exp_neg_mul 5 hr).const_mul _), integral_const_mul, integral_const_mul,
          integral_pow_mul_exp_neg_mul 0 hr, integral_pow_mul_exp_neg_mul 5 hr]
    _ = (2 * Real.pi) ^ 5 * 32 * (K + 120 * K ^ 6) := by
        simp only [Nat.factorial]; norm_num
        all_goals field_simp
        all_goals ring
    _ ≤ (2 * Real.pi) ^ 5 * 32 * 121 * K ^ 6 := by
        have : K ≤ K ^ 6 := by
          calc K = K ^ 1 := (pow_one K).symm
            _ ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
        nlinarith [pow_pos (by positivity : (0:ℝ) < 2 * Real.pi) 5]


/-! ### Almost every configuration has positive, pairwise distinct coordinates -/

/-- The hyperplane `{x | x i = x j}` is null for Lebesgue measure on `Fin h → ℝ`. -/
lemma volume_eq_coord_null {h : ℕ} {i j : Fin h} (hij : i ≠ j) :
    (volume : Measure (Fin h → ℝ)) {x | x i = x j} = 0 := by
  set L : (Fin h → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin h => ℝ) i - LinearMap.proj (R := ℝ) (φ := fun _ : Fin h => ℝ) j with hL
  have hset : {x : Fin h → ℝ | x i = x j} = (LinearMap.ker L : Set (Fin h → ℝ)) := by
    ext x
    simp [hL, LinearMap.mem_ker, sub_eq_zero]
  rw [hset]
  refine Measure.addHaar_submodule volume _ ?_
  intro htop
  have hmem : (Pi.single i (1 : ℝ) : Fin h → ℝ) ∈ LinearMap.ker L := by
    rw [htop]; exact Submodule.mem_top
  rw [LinearMap.mem_ker] at hmem
  simp [hL, Pi.single_apply, hij.symm] at hmem

/-- Almost every `x` (for `dy` on `(0,∞)^h`) has positive, pairwise distinct coordinates. -/
lemma ae_pos_injective (h : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin h => μpos), (∀ i, 0 < x i) ∧ Function.Injective x := by
  have hpi : (Measure.pi fun _ : Fin h => μpos) =
      (volume : Measure (Fin h → ℝ)).restrict (Set.pi univ fun _ => Ioi 0) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hpi]
  have h1 : ∀ᵐ x ∂((volume : Measure (Fin h → ℝ)).restrict (Set.pi univ fun _ => Ioi 0)),
      ∀ i, 0 < x i := by
    have := ae_restrict_mem (μ := (volume : Measure (Fin h → ℝ)))
      (s := Set.pi univ fun _ : Fin h => Ioi (0 : ℝ)) (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)
    filter_upwards [this] with x hx
    intro i
    exact hx i (Set.mem_univ i)
  have hac : (volume : Measure (Fin h → ℝ)).restrict (Set.pi univ fun _ => Ioi 0) ≪ volume :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have h2 : ∀ᵐ x ∂((volume : Measure (Fin h → ℝ)).restrict (Set.pi univ fun _ => Ioi 0)),
      Function.Injective x := by
    have hall : ∀ᵐ x ∂((volume : Measure (Fin h → ℝ)).restrict (Set.pi univ fun _ => Ioi 0)),
        ∀ i j, i ≠ j → x i ≠ x j := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun x h => absurd hij h
      · have h0 : (volume : Measure (Fin h → ℝ)) {x | x i = x j} = 0 := volume_eq_coord_null hij
        have h1 := hac h0
        rw [ae_iff]
        convert h1 using 2
        ext x; simp [hij]
    filter_upwards [hall] with x hx
    intro i j hxy
    by_contra hij
    exact hx i j hij hxy
  exact h1.and h2

end Apery

end

-- ===== module Apery.Gaussian
section

/-!
# Gaussian identity and Fubini helpers for the logarithmic energy

* `integral_gaussian_sub` : `∫ x, exp (-b (x - c)²) = √(π/b)`;
* `gaussian_conv` : the completing-the-square identity
  `∫ u : ℂ, exp (-2s‖z-u‖²) exp (-2s‖w-u‖²) = π/(4s) exp (-s‖z-w‖²)`;
* `intervalIntegral_swap_of_continuous` : Fubini for interval integrals of continuous functions.
-/

open MeasureTheory Set Real

namespace Apery

lemma integral_gaussian_sub {b : ℝ} (c : ℝ) :
    ∫ x : ℝ, Real.exp (-b * (x - c) ^ 2) = Real.sqrt (π / b) := by
  rw [integral_sub_right_eq_self (fun x => Real.exp (-b * x ^ 2)) c]
  exact integral_gaussian b

lemma integrable_gaussian_sub {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-b * (x - c) ^ 2)) := by
  have := (integrable_exp_neg_mul_sq hb).comp_sub_right c
  simpa using this

/-- Completing the square in one variable. -/
lemma sq_add_sq_eq (a b x : ℝ) :
    (a - x) ^ 2 + (b - x) ^ 2 = 2 * (x - (a + b) / 2) ^ 2 + (a - b) ^ 2 / 2 := by ring

lemma gaussian_conv_one (s a b : ℝ) :
    ∫ x : ℝ, Real.exp (-(2 * s) * (a - x) ^ 2) * Real.exp (-(2 * s) * (b - x) ^ 2) =
      Real.sqrt (π / (4 * s)) * Real.exp (-s * (a - b) ^ 2) := by
  have : ∀ x : ℝ, Real.exp (-(2 * s) * (a - x) ^ 2) * Real.exp (-(2 * s) * (b - x) ^ 2) =
      Real.exp (-(4 * s) * (x - (a + b) / 2) ^ 2) * Real.exp (-s * (a - b) ^ 2) := by
    intro x
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp_rw [this]
  rw [integral_mul_const, integral_gaussian_sub]

/-- The norm squared on `ℂ` in terms of real and imaginary parts. -/
lemma normSq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The completing-the-square identity on `ℂ`. -/
lemma gaussian_conv {s : ℝ} (hs : 0 < s) (z w : ℂ) :
    ∫ u : ℂ, Real.exp (-(2 * s) * ‖z - u‖ ^ 2) * Real.exp (-(2 * s) * ‖w - u‖ ^ 2) =
      π / (4 * s) * Real.exp (-s * ‖z - w‖ ^ 2) := by
  have h := Complex.volume_preserving_equiv_real_prod
  have key : ∀ u : ℂ, Real.exp (-(2 * s) * ‖z - u‖ ^ 2) * Real.exp (-(2 * s) * ‖w - u‖ ^ 2) =
      (Real.exp (-(2 * s) * (z.re - u.re) ^ 2) * Real.exp (-(2 * s) * (w.re - u.re) ^ 2)) *
      (Real.exp (-(2 * s) * (z.im - u.im) ^ 2) * Real.exp (-(2 * s) * (w.im - u.im) ^ 2)) := by
    intro u
    rw [normSq_eq, normSq_eq]
    simp only [Complex.sub_re, Complex.sub_im]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  simp_rw [key]
  have e := h.integral_comp' (fun p : ℝ × ℝ =>
      (Real.exp (-(2 * s) * (z.re - p.1) ^ 2) * Real.exp (-(2 * s) * (w.re - p.1) ^ 2)) *
      (Real.exp (-(2 * s) * (z.im - p.2) ^ 2) * Real.exp (-(2 * s) * (w.im - p.2) ^ 2)))
  simp only [Complex.measurableEquivRealProd_apply] at e
  rw [e, Measure.volume_eq_prod]
  rw [integral_prod_mul (fun x : ℝ => Real.exp (-(2 * s) * (z.re - x) ^ 2) * Real.exp (-(2 * s) * (w.re - x) ^ 2))
    (fun y : ℝ => Real.exp (-(2 * s) * (z.im - y) ^ 2) * Real.exp (-(2 * s) * (w.im - y) ^ 2)),
    gaussian_conv_one s _ _, gaussian_conv_one s _ _, normSq_eq]
  simp only [Complex.sub_re, Complex.sub_im]
  rw [mul_mul_mul_comm, ← Real.sqrt_mul (by positivity), ← Real.exp_add, ← sq,
    Real.sqrt_sq (by positivity)]
  congr 2
  ring

/-- Fubini for interval integrals of a continuous function of two variables. -/
lemma intervalIntegral_swap_of_continuous {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  refine IntegrableOn.mono_set ?_ (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hf.continuousOn

end Apery

end

-- ===== module Apery.ZeroMass
section

/-!
# Lemma 6.2 (zero-mass logarithmic energy) for the truncated kernel

We work with explicit "atoms": a finite family of continuous curves `γ k : ℝ → ℂ`
(parametrised over `[0, 2π]`) with real weights `s k`.  The double integral of a kernel `f`
against the atoms `k, l` is `pairInt γ f k l`, and the energy is
`energy s γ f = ∑ k l, s k * s l * pairInt γ f k l`.

For the truncated kernel `Ltr a b r = (1/2) ∫_a^b (e^{-s} - e^{-s r²})/s ds` and zero total mass
`∑ s k = 0`, the energy is nonpositive (`energy_Ltr_nonpos`): this is the Gaussian
positivity argument of the paper.
-/

open MeasureTheory Set Real intervalIntegral

namespace Apery

/-- The truncated logarithmic kernel `L_{a,b}(r)`. -/
noncomputable def Ltr (a b r : ℝ) : ℝ :=
  (1 / 2) * ∫ s in a..b, (Real.exp (-s) - Real.exp (-s * r ^ 2)) / s

variable {ι : Type*}

/-- Double integral of a kernel against two atoms. -/
noncomputable def pairInt (γ : ι → ℝ → ℂ) (f : ℂ → ℂ → ℝ) (k l : ι) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π, f (γ k θ) (γ l φ)

/-- The energy of the signed combination of atoms. -/
noncomputable def energy [Fintype ι] (s : ι → ℝ) (γ : ι → ℝ → ℂ) (f : ℂ → ℂ → ℝ) : ℝ :=
  ∑ k, ∑ l, s k * s l * pairInt γ f k l

/-- Gaussian pair integral. -/
noncomputable def Gk (γ : ι → ℝ → ℂ) (t : ℝ) (k l : ι) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π, Real.exp (-t * ‖γ k θ - γ l φ‖ ^ 2)

/-- Gaussian smoothing of one atom. -/
noncomputable def gk (γ : ι → ℝ → ℂ) (t : ℝ) (k : ι) (u : ℂ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, Real.exp (-(2 * t) * ‖γ k θ - u‖ ^ 2)

lemma sq_sub_comm' (a b : ℝ) : (a - b) ^ 2 = (b - a) ^ 2 := by ring

/-- Integrability of a Gaussian on `ℂ`. -/
lemma integrable_gaussC {c : ℝ} (hc : 0 < c) (z : ℂ) :
    Integrable (fun u : ℂ => Real.exp (-c * ‖z - u‖ ^ 2)) := by
  have e : (fun u : ℂ => Real.exp (-c * ‖z - u‖ ^ 2)) =
      (fun p : ℝ × ℝ => Real.exp (-c * (p.1 - z.re) ^ 2) * Real.exp (-c * (p.2 - z.im) ^ 2)) ∘
        Complex.measurableEquivRealProd := by
    funext u
    simp only [Function.comp_apply, Complex.measurableEquivRealProd_apply, normSq_eq,
      Complex.sub_re, Complex.sub_im, ← Real.exp_add]
    congr 1; ring
  rw [e, Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding, Measure.volume_eq_prod]
  exact (integrable_gaussian_sub hc z.re).mul_prod (integrable_gaussian_sub hc z.im)

/-- `‖γ - u‖² ≥ ‖u‖²/2 - ‖γ‖²`, in exponential form. -/
lemma exp_gauss_le {t R : ℝ} (ht : 0 ≤ t) {γ u : ℂ} (hγ : ‖γ‖ ≤ R) :
    Real.exp (-(2 * t) * ‖γ - u‖ ^ 2) ≤ Real.exp (2 * t * R ^ 2) * Real.exp (-t * ‖u‖ ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : ‖u‖ ≤ ‖γ - u‖ + ‖γ‖ := by
    calc ‖u‖ = ‖γ - (γ - u)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖γ‖ + ‖γ - u‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have h2 : ‖u‖ ^ 2 ≤ 2 * ‖γ - u‖ ^ 2 + 2 * ‖γ‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg u) h1
    nlinarith [sq_nonneg (‖γ - u‖ - ‖γ‖)]
  have h3 : ‖γ‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg γ]
  nlinarith

/-- Fubini between an interval integral and an integral over `ℂ`, for a continuous integrand
with a Gaussian bound in the complex variable. -/
lemma swap_interval_complex {F : ℝ → ℂ → ℝ} (hF : Continuous (Function.uncurry F))
    {c C : ℝ} (hc : 0 < c) {a b : ℝ} (hab : a ≤ b)
    (hbound : ∀ θ ∈ Icc a b, ∀ u, |F θ u| ≤ C * Real.exp (-c * ‖u‖ ^ 2)) :
    ∫ θ in a..b, ∫ u : ℂ, F θ u = ∫ u : ℂ, ∫ θ in a..b, F θ u := by
  rw [intervalIntegral.integral_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hab]
  apply integral_integral_swap
  have hg : Integrable (fun p : ℝ × ℂ => C * Real.exp (-c * ‖(0 : ℂ) - p.2‖ ^ 2))
      ((volume.restrict (Ioc a b)).prod volume) :=
    (integrable_const C).mul_prod (integrable_gaussC hc 0)
  refine hg.mono' hF.aestronglyMeasurable ?_
  rw [Measure.restrict_prod_eq_prod_univ]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
  simp only [Real.norm_eq_abs, zero_sub, norm_neg]
  exact hbound p.1 (Ioc_subset_Icc_self hp.1) p.2

lemma gk_nonneg (γ : ι → ℝ → ℂ) (t : ℝ) (k : ι) (u : ℂ) : 0 ≤ gk γ t k u :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ => (Real.exp_pos _).le

lemma continuous_gk {γ : ι → ℝ → ℂ} (hγ : ∀ k, Continuous (γ k)) (t : ℝ) (k : ι) :
    Continuous (gk γ t k) := by
  unfold gk
  apply continuous_parametric_intervalIntegral_of_continuous'
  fun_prop

lemma gk_le_two_pi {γ : ι → ℝ → ℂ} (hγ : ∀ k, Continuous (γ k)) {t : ℝ} (ht : 0 ≤ t) (k : ι)
    (u : ℂ) : gk γ t k u ≤ 2 * π := by
  unfold gk
  have := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 2 * π)
    (f := fun θ => Real.exp (-(2 * t) * ‖γ k θ - u‖ ^ 2)) (g := fun _ => (1 : ℝ)) (by positivity)
    (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const
    (fun θ _ => by
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ ‖γ k θ - u‖ ^ 2 := by positivity
      nlinarith)
  simpa using this

lemma gk_le {γ : ι → ℝ → ℂ} (hγ : ∀ k, Continuous (γ k)) {R : ℝ} (hR : ∀ k θ, ‖γ k θ‖ ≤ R)
    {t : ℝ} (ht : 0 ≤ t) (k : ι) (u : ℂ) :
    gk γ t k u ≤ 2 * π * Real.exp (2 * t * R ^ 2) * Real.exp (-t * ‖u‖ ^ 2) := by
  unfold gk
  have := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 2 * π)
    (f := fun θ => Real.exp (-(2 * t) * ‖γ k θ - u‖ ^ 2))
    (g := fun _ => Real.exp (2 * t * R ^ 2) * Real.exp (-t * ‖u‖ ^ 2)) (by positivity)
    (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const
    (fun θ _ => exp_gauss_le ht (hR k θ))
  rw [intervalIntegral.integral_const] at this
  simp only [sub_zero, smul_eq_mul] at this
  linarith

/-- The Gaussian pair integral as an integral over `ℂ` of a product of smoothed atoms. -/
lemma Gk_eq {γ : ι → ℝ → ℂ} (hγ : ∀ k, Continuous (γ k)) {R : ℝ} (hR : ∀ k θ, ‖γ k θ‖ ≤ R)
    {t : ℝ} (ht : 0 < t) (k l : ι) :
    Gk γ t k l = 4 * t / π * ∫ u : ℂ, gk γ t k u * gk γ t l u := by
  have hconv : ∀ z w : ℂ, Real.exp (-t * ‖z - w‖ ^ 2) =
      4 * t / π * ∫ u : ℂ, Real.exp (-(2 * t) * ‖z - u‖ ^ 2) * Real.exp (-(2 * t) * ‖w - u‖ ^ 2) := by
    intro z w
    rw [gaussian_conv ht]
    field_simp
  unfold Gk
  simp_rw [hconv]
  simp_rw [intervalIntegral.integral_const_mul]
  congr 1
  -- inner swap
  have hinner : ∀ θ, ∫ φ in (0:ℝ)..2 * π, ∫ u : ℂ,
      Real.exp (-(2 * t) * ‖γ k θ - u‖ ^ 2) * Real.exp (-(2 * t) * ‖γ l φ - u‖ ^ 2) =
      ∫ u : ℂ, Real.exp (-(2 * t) * ‖γ k θ - u‖ ^ 2) * gk γ t l u := by
    intro θ
    rw [swap_interval_complex (c := t) (C := Real.exp (2 * t * R ^ 2)) (by fun_prop) ht (by positivity)]
    · unfold gk
      congr 1; funext u
      rw [intervalIntegral.integral_const_mul]
    · intro φ _ u
      rw [abs_of_nonneg (by positivity)]
      calc Real.exp (-(2 * t) * ‖γ k θ - u‖ ^ 2) * Real.exp (-(2 * t) * ‖γ l φ - u‖ ^ 2)
          ≤ 1 * (Real.exp (2 * t * R ^ 2) * Real.exp (-t * ‖u‖ ^ 2)) := by
            apply mul_le_mul _ (exp_gauss_le ht.le (hR l φ)) (Real.exp_pos _).le zero_le_one
            apply Real.exp_le_one_iff.mpr
            have : 0 ≤ ‖γ k θ - u‖ ^ 2 := by positivity
            nlinarith
        _ = _ := by ring
  simp_rw [hinner]
  rw [swap_interval_complex (c := t) (C := Real.exp (2 * t * R ^ 2) * (2 * π)) (by
      have := continuous_gk hγ t l
      fun_prop) ht (by positivity)]
  · unfold gk
    congr 1; funext u
    rw [intervalIntegral.integral_mul_const]
  · intro θ _ u
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (gk_nonneg γ t l u))]
    calc Real.exp (-(2 * t) * ‖γ k θ - u‖ ^ 2) * gk γ t l u
        ≤ (Real.exp (2 * t * R ^ 2) * Real.exp (-t * ‖u‖ ^ 2)) * (2 * π) :=
          mul_le_mul (exp_gauss_le ht.le (hR k θ)) (gk_le_two_pi hγ ht.le l u) (gk_nonneg γ t l u)
            (by positivity)
      _ = _ := by ring

/-- The Gaussian energy is nonnegative. -/
lemma gaussian_energy_nonneg [Fintype ι] {s : ι → ℝ} {γ : ι → ℝ → ℂ} (hγ : ∀ k, Continuous (γ k)) {R : ℝ}
    (hR : ∀ k θ, ‖γ k θ‖ ≤ R) {t : ℝ} (ht : 0 < t) :
    0 ≤ ∑ k, ∑ l, s k * s l * Gk γ t k l := by
  simp_rw [Gk_eq hγ hR ht]
  have hint : ∀ k l : ι, Integrable (fun u : ℂ => gk γ t k u * gk γ t l u) := by
    intro k l
    have hg : Integrable (fun u : ℂ => (2 * π * Real.exp (2 * t * R ^ 2) * (2 * π)) *
        Real.exp (-t * ‖(0 : ℂ) - u‖ ^ 2)) := (integrable_gaussC ht 0).const_mul _
    refine hg.mono' ((continuous_gk hγ t k).mul (continuous_gk hγ t l)).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gk_nonneg _ _ _ _) (gk_nonneg _ _ _ _))]
    simp only [zero_sub, norm_neg]
    calc gk γ t k u * gk γ t l u
        ≤ (2 * π * Real.exp (2 * t * R ^ 2) * Real.exp (-t * ‖u‖ ^ 2)) * (2 * π) :=
          mul_le_mul (gk_le hγ hR ht.le k u) (gk_le_two_pi hγ ht.le l u) (gk_nonneg _ _ _ _)
            (by positivity)
      _ = _ := by ring
  have e : ∑ k, ∑ l, s k * s l * (4 * t / π * ∫ u : ℂ, gk γ t k u * gk γ t l u) =
      4 * t / π * ∫ u : ℂ, (∑ k, s k * gk γ t k u) ^ 2 := by
    have : ∀ u : ℂ, (∑ k, s k * gk γ t k u) ^ 2 = ∑ k, ∑ l, s k * s l * (gk γ t k u * gk γ t l u) := by
      intro u
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    simp_rw [this]
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => (hint k l).const_mul _))]
    simp_rw [integral_finsetSum _ (fun l _ => (hint _ l).const_mul _),
      MeasureTheory.integral_const_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  exact mul_nonneg (by positivity) (integral_nonneg fun u => sq_nonneg _)


/-! ### The truncated kernel -/

lemma continuous_inv_max {a : ℝ} (ha : 0 < a) : Continuous fun s : ℝ => (max s a)⁻¹ :=
  (continuous_id.max continuous_const).inv₀ fun s => (lt_max_of_lt_right ha).ne'

lemma Ltr_eq_max {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (r : ℝ) :
    Ltr a b r = (1 / 2) * ∫ s in a..b, (Real.exp (-s) - Real.exp (-s * r ^ 2)) * (max s a)⁻¹ := by
  unfold Ltr
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hab] at hs
  simp only [max_eq_left hs.1, div_eq_mul_inv]

/-- Continuity of the Gaussian pair integral in the parameter. -/
lemma continuous_Gk {γ : ι → ℝ → ℂ} (hγ : ∀ k, Continuous (γ k)) (k l : ι) :
    Continuous fun t => Gk γ t k l := by
  unfold Gk
  apply continuous_parametric_intervalIntegral_of_continuous'
  apply continuous_parametric_intervalIntegral_of_continuous'
  fun_prop

/-- The truncated-kernel pair integral in terms of Gaussian pair integrals. -/
lemma pairInt_Ltr {γ : ι → ℝ → ℂ} (hγ : ∀ k, Continuous (γ k)) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (k l : ι) :
    pairInt γ (fun z w => Ltr a b ‖z - w‖) k l =
      (1 / 2) * ∫ s in a..b, (Real.exp (-s) * (2 * π) ^ 2 - Gk γ s k l) / s := by
  unfold pairInt
  simp_rw [Ltr_eq_max ha hab, intervalIntegral.integral_const_mul]
  congr 1
  have hinv := continuous_inv_max ha
  have hH : ∀ θ, Continuous (Function.uncurry fun φ s =>
      (Real.exp (-s) - Real.exp (-s * ‖γ k θ - γ l φ‖ ^ 2)) * (max s a)⁻¹) := by
    intro θ
    have h1 : Continuous fun p : ℝ × ℝ =>
        Real.exp (-p.2) - Real.exp (-p.2 * ‖γ k θ - γ l p.1‖ ^ 2) := by fun_prop
    exact h1.mul (hinv.comp continuous_snd)
  have h1 : ∀ θ, (∫ φ in (0:ℝ)..2 * π, ∫ s in a..b,
      (Real.exp (-s) - Real.exp (-s * ‖γ k θ - γ l φ‖ ^ 2)) * (max s a)⁻¹) =
      ∫ s in a..b, ∫ φ in (0:ℝ)..2 * π,
      (Real.exp (-s) - Real.exp (-s * ‖γ k θ - γ l φ‖ ^ 2)) * (max s a)⁻¹ := by
    intro θ
    exact intervalIntegral_swap_of_continuous
      (f := fun φ s => (Real.exp (-s) - Real.exp (-s * ‖γ k θ - γ l φ‖ ^ 2)) * (max s a)⁻¹)
      (hH θ) (by positivity) hab
  simp_rw [h1]
  have hH2 : Continuous (Function.uncurry fun (p : ℝ × ℝ) φ =>
      (Real.exp (-p.2) - Real.exp (-p.2 * ‖γ k p.1 - γ l φ‖ ^ 2)) * (max p.2 a)⁻¹) := by
    have h1 : Continuous fun q : (ℝ × ℝ) × ℝ =>
        Real.exp (-q.1.2) - Real.exp (-q.1.2 * ‖γ k q.1.1 - γ l q.2‖ ^ 2) := by fun_prop
    exact h1.mul (hinv.comp (continuous_snd.comp continuous_fst))
  rw [intervalIntegral_swap_of_continuous
      (f := fun θ s => ∫ φ in (0:ℝ)..2 * π,
        (Real.exp (-s) - Real.exp (-s * ‖γ k θ - γ l φ‖ ^ 2)) * (max s a)⁻¹)
      (by exact continuous_parametric_intervalIntegral_of_continuous' hH2 0 (2 * π))
      (by positivity) hab]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hab] at hs
  simp only
  simp_rw [intervalIntegral.integral_mul_const]
  rw [max_eq_left hs.1, div_eq_mul_inv]
  congr 1
  unfold Gk
  have hi : ∀ θ, IntervalIntegrable (fun φ => Real.exp (-s * ‖γ k θ - γ l φ‖ ^ 2)) volume 0 (2 * π) :=
    fun θ => by apply Continuous.intervalIntegrable; fun_prop
  simp_rw [intervalIntegral.integral_sub intervalIntegrable_const (hi _),
    intervalIntegral.integral_const]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (by apply Continuous.intervalIntegrable
        apply continuous_parametric_intervalIntegral_of_continuous'
        fun_prop),
    intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- **Lemma 6.2 for the truncated kernel**: the energy of a zero-mass combination of atoms
with respect to `L_{a,b}` is nonpositive. -/
theorem energy_Ltr_nonpos [Fintype ι] {s : ι → ℝ} {γ : ι → ℝ → ℂ} (hγ : ∀ k, Continuous (γ k))
    {R : ℝ} (hR : ∀ k θ, ‖γ k θ‖ ≤ R) (hmass : ∑ k, s k = 0) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    energy s γ (fun z w => Ltr a b ‖z - w‖) ≤ 0 := by
  unfold energy
  simp_rw [pairInt_Ltr hγ ha hab]
  have hc : ∀ k l : ι, ContinuousOn
      (fun t => (Real.exp (-t) * (2 * π) ^ 2 - Gk γ t k l) / t) (uIcc a b) := by
    intro k l
    rw [uIcc_of_le hab]
    apply ContinuousOn.div (Continuous.continuousOn (by have := continuous_Gk hγ k l; fun_prop))
      continuousOn_id
    intro t ht; exact (ha.trans_le ht.1).ne'
  have e : ∑ k, ∑ l, s k * s l * ((1 / 2) * ∫ t in a..b,
      (Real.exp (-t) * (2 * π) ^ 2 - Gk γ t k l) / t) =
      (1 / 2) * ∫ t in a..b, ∑ k, ∑ l, s k * s l *
        ((Real.exp (-t) * (2 * π) ^ 2 - Gk γ t k l) / t) := by
    rw [intervalIntegral.integral_finsetSum
      (f := fun k t => ∑ l, s k * s l * ((Real.exp (-t) * (2 * π) ^ 2 - Gk γ t k l) / t))
      (fun k _ => (continuousOn_finsetSum _ fun l _ =>
        continuousOn_const.mul (hc k l)).intervalIntegrable), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_finsetSum
      (f := fun l t => s k * s l * ((Real.exp (-t) * (2 * π) ^ 2 - Gk γ t k l) / t))
      (fun l _ => (continuousOn_const.mul (hc k l)).intervalIntegrable), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [intervalIntegral.integral_const_mul]; ring
  rw [e]
  have hpt : ∀ t ∈ Icc a b, 0 ≤ -(∑ k, ∑ l, s k * s l *
      ((Real.exp (-t) * (2 * π) ^ 2 - Gk γ t k l) / t)) := by
    intro t ht
    have ht0 : 0 < t := ha.trans_le ht.1
    have hJ := gaussian_energy_nonneg (s := s) hγ hR ht0
    have hA : ∑ k, ∑ l, s k * s l * (Real.exp (-t) * (2 * π) ^ 2) = 0 := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hmass, zero_mul]
    have : ∑ k, ∑ l, s k * s l * ((Real.exp (-t) * (2 * π) ^ 2 - Gk γ t k l) / t) =
        (∑ k, ∑ l, s k * s l * (Real.exp (-t) * (2 * π) ^ 2) -
          ∑ k, ∑ l, s k * s l * Gk γ t k l) / t := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [this, hA, zero_sub, neg_nonneg]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hJ) ht0.le
  have := intervalIntegral.integral_nonneg (μ := volume) hab hpt
  rw [intervalIntegral.integral_neg] at this
  linarith

end Apery

end

-- ===== module Apery.Kernel
section

/-!
# The truncated logarithmic kernel `L_{a,b}` and its limit `log r`

* `Ltr_eq_v` : `L_{a,b}(r) = (1/2) ∫_1^{r²} (e^{-av} - e^{-bv})/v dv` for `r > 0`;
* `abs_Ltr_le` : `|L_{a,b}(r)| ≤ |log r|`;
* `continuous_Ltr` : continuity in `r`;
* `tendsto_Ltr` : `L_{1/(n+1), n+1}(r) → log r`.
-/

open MeasureTheory Set Real intervalIntegral Filter Topology

namespace Apery

lemma integral_exp_neg_mul' {k : ℝ} (hk : k ≠ 0) (c d : ℝ) :
    ∫ x in c..d, Real.exp (-k * x) = (Real.exp (-k * c) - Real.exp (-k * d)) / k := by
  have h : ∀ x ∈ uIcc c d, HasDerivAt (fun x => -Real.exp (-k * x) / k) (Real.exp (-k * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -k * x) (-k) x := by
      simpa using (hasDerivAt_id x).const_mul (-k)
    have h2 := (h1.exp.neg).div_const k
    refine HasDerivAt.congr_deriv (HasDerivAt.congr_of_eventuallyEq h2
      (Filter.Eventually.of_forall fun _ => rfl)) ?_
    field_simp
  rw [integral_eq_sub_of_hasDerivAt h (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

/-- Fubini for interval integrals of continuous functions, arbitrary orientation. -/
lemma intervalIntegral_swap_of_continuous' {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · exact intervalIntegral_swap_of_continuous hf hab hcd
  · rw [integral_symm d c]
    simp_rw [integral_symm d c, intervalIntegral.integral_neg]
    rw [intervalIntegral_swap_of_continuous hf hab hcd]
  · rw [integral_symm b a]
    simp_rw [integral_symm b a]
    rw [intervalIntegral.integral_neg, intervalIntegral_swap_of_continuous hf hab hcd]
  · rw [integral_symm b a, integral_symm d c]
    simp_rw [integral_symm b a, integral_symm d c, intervalIntegral.integral_neg]
    rw [intervalIntegral_swap_of_continuous hf hab hcd]

/-- The substituted form of the truncated kernel. -/
lemma Ltr_eq_v {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : 0 < r) :
    Ltr a b r = (1 / 2) * ∫ v in (1 : ℝ)..r ^ 2, (Real.exp (-a * v) - Real.exp (-b * v)) / v := by
  unfold Ltr
  congr 1
  have e1 : ∀ s ∈ uIcc a b, (Real.exp (-s) - Real.exp (-s * r ^ 2)) / s =
      ∫ v in (1 : ℝ)..r ^ 2, Real.exp (-s * v) := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    rw [integral_exp_neg_mul' (ha.trans_le hs.1).ne', mul_one]
  rw [integral_congr e1]
  rw [intervalIntegral_swap_of_continuous' (f := fun s v => Real.exp (-s * v)) (by fun_prop)]
  apply integral_congr
  intro v hv
  have hv0 : 0 < v := by
    rcases le_total 1 (r ^ 2) with h | h
    · rw [uIcc_of_le h] at hv; linarith [hv.1]
    · rw [uIcc_of_ge h] at hv; exact lt_of_lt_of_le (by positivity) hv.1
  simp only
  simp_rw [show ∀ s : ℝ, -s * v = -v * s from fun s => by ring]
  rw [integral_exp_neg_mul' hv0.ne']

lemma Ltr_integrand_bounds {a b v : ℝ} (ha : 0 < a) (hab : a ≤ b) (hv : 0 < v) :
    0 ≤ (Real.exp (-a * v) - Real.exp (-b * v)) / v ∧
      (Real.exp (-a * v) - Real.exp (-b * v)) / v ≤ 1 / v := by
  constructor
  · apply div_nonneg _ hv.le
    rw [sub_nonneg]
    apply Real.exp_le_exp.mpr
    nlinarith
  · apply div_le_div_of_nonneg_right _ hv.le
    have := Real.exp_pos (-b * v)
    have := Real.exp_le_one_iff.mpr (show -a * v ≤ 0 by nlinarith)
    linarith

lemma continuous_Ltr_integrand {a b : ℝ} (ha : 0 < a) :
    Continuous fun v => (Real.exp (-a * v) - Real.exp (-b * v)) * (max v 1)⁻¹ := by
  have : Continuous fun v : ℝ => (max v 1)⁻¹ :=
    (continuous_id.max continuous_const).inv₀ fun v => (lt_max_of_lt_right one_pos).ne'
  fun_prop

lemma intervalIntegrable_of_pos {F : ℝ → ℝ} (hF : Continuous F) {c d : ℝ} (hc : 0 < c)
    (hd : 0 < d) : IntervalIntegrable (fun v => F v / v) volume c d := by
  apply ContinuousOn.intervalIntegrable
  refine hF.continuousOn.div continuousOn_id fun v hv => ?_
  rcases le_total c d with h | h
  · rw [uIcc_of_le h] at hv; exact (hc.trans_le hv.1).ne'
  · rw [uIcc_of_ge h] at hv; exact (hd.trans_le hv.1).ne'

lemma log_eq_half_integral {r : ℝ} (hr : 0 < r) :
    Real.log r = (1 / 2) * ∫ v in (1 : ℝ)..r ^ 2, 1 / v := by
  rw [integral_one_div_of_pos one_pos (by positivity), div_one, Real.log_pow]
  push_cast; ring

/-- `|L_{a,b}(r)| ≤ |log r|` for `r > 0`. -/
lemma abs_Ltr_le {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : 0 < r) :
    |Ltr a b r| ≤ |Real.log r| := by
  rw [Ltr_eq_v ha hab hr]
  have hlog := log_eq_half_integral hr
  have hF : ∀ c d : ℝ, 0 < c → 0 < d → IntervalIntegrable
      (fun v => (Real.exp (-a * v) - Real.exp (-b * v)) / v) volume c d :=
    fun c d hc hd => intervalIntegrable_of_pos (by fun_prop) hc hd
  have hG : ∀ c d : ℝ, 0 < c → 0 < d → IntervalIntegrable (fun v : ℝ => 1 / v) volume c d :=
    fun c d hc hd => intervalIntegrable_of_pos continuous_const hc hd
  have hr2 : 0 < r ^ 2 := by positivity
  rcases le_total 1 (r ^ 2) with h | h
  · have h1 : 0 ≤ ∫ v in (1:ℝ)..r ^ 2, (Real.exp (-a * v) - Real.exp (-b * v)) / v :=
      integral_nonneg h fun v hv => (Ltr_integrand_bounds ha hab (by linarith [hv.1])).1
    have h2 : (∫ v in (1:ℝ)..r ^ 2, (Real.exp (-a * v) - Real.exp (-b * v)) / v) ≤
        ∫ v in (1:ℝ)..r ^ 2, 1 / v :=
      integral_mono_on h (hF _ _ one_pos hr2) (hG _ _ one_pos hr2)
        fun v hv => (Ltr_integrand_bounds ha hab (by linarith [hv.1])).2
    have hr1 : 0 ≤ Real.log r := Real.log_nonneg (by nlinarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hr1, hlog]
    linarith
  · rw [integral_symm (r ^ 2) 1]
    rw [integral_symm (r ^ 2) 1] at hlog
    have h1 : 0 ≤ ∫ v in r ^ 2..(1:ℝ), (Real.exp (-a * v) - Real.exp (-b * v)) / v :=
      integral_nonneg h fun v hv => (Ltr_integrand_bounds ha hab (by linarith [hv.1])).1
    have h2 : (∫ v in r ^ 2..(1:ℝ), (Real.exp (-a * v) - Real.exp (-b * v)) / v) ≤
        ∫ v in r ^ 2..(1:ℝ), 1 / v :=
      integral_mono_on h (hF _ _ hr2 one_pos) (hG _ _ hr2 one_pos)
        fun v hv => (Ltr_integrand_bounds ha hab (by linarith [hv.1])).2
    have hr1 : Real.log r ≤ 0 := Real.log_nonpos hr.le (by nlinarith)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hr1, hlog]
    linarith

/-- Continuity of the truncated kernel in `r`. -/
lemma continuous_Ltr {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : Continuous fun r => Ltr a b r := by
  simp_rw [Ltr_eq_max ha hab]
  have hinv := continuous_inv_max ha
  refine continuous_const.mul (continuous_parametric_intervalIntegral_of_continuous'
    (f := fun r s => (Real.exp (-s) - Real.exp (-s * r ^ 2)) * (max s a)⁻¹) ?_ a b)
  have h1 : Continuous fun p : ℝ × ℝ => Real.exp (-p.2) - Real.exp (-p.2 * p.1 ^ 2) := by fun_prop
  exact h1.mul (hinv.comp continuous_snd)

/-- The difference `log r - L_{a,b}(r)` as an integral. -/
lemma log_sub_Ltr {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : 0 < r) :
    Real.log r - Ltr a b r =
      (1 / 2) * ∫ v in (1 : ℝ)..r ^ 2, (1 - Real.exp (-a * v) + Real.exp (-b * v)) / v := by
  rw [Ltr_eq_v ha hab hr, log_eq_half_integral hr, ← mul_sub, ← integral_sub
    (intervalIntegrable_of_pos continuous_const one_pos (by positivity))
    (intervalIntegrable_of_pos (by fun_prop) one_pos (by positivity))]
  congr 1
  apply integral_congr
  intro v _
  simp only
  ring

lemma diff_integrand_bounds {a b m v : ℝ} (ha : 0 < a) (hab : a ≤ b) (hm : 0 < m) (hv : m ≤ v) :
    0 ≤ (1 - Real.exp (-a * v) + Real.exp (-b * v)) / v ∧
      (1 - Real.exp (-a * v) + Real.exp (-b * v)) / v ≤ a + Real.exp (-b * m) / m := by
  have hv0 : 0 < v := hm.trans_le hv
  have h1 : Real.exp (-a * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : 0 < Real.exp (-b * v) := Real.exp_pos _
  have h3 : 1 - a * v ≤ Real.exp (-a * v) := by
    have := Real.add_one_le_exp (-a * v); linarith
  have h4 : Real.exp (-b * v) ≤ Real.exp (-b * m) := Real.exp_le_exp.mpr (by nlinarith)
  constructor
  · apply div_nonneg _ hv0.le; linarith
  · rw [div_le_iff₀ hv0]
    have h5 : Real.exp (-b * m) / m * v ≥ Real.exp (-b * m) := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
    nlinarith

/-- `|log r - L_{a,b}(r)| ≤ (1/2) |r² - 1| (a + e^{-b m}/m)` with `m = min 1 r²`. -/
lemma abs_log_sub_Ltr_le {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : 0 < r) :
    |Real.log r - Ltr a b r| ≤
      (1 / 2) * ((a + Real.exp (-b * min 1 (r ^ 2)) / min 1 (r ^ 2)) * |r ^ 2 - 1|) := by
  rw [log_sub_Ltr ha hab hr, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hm : 0 < min 1 (r ^ 2) := lt_min one_pos (by positivity)
  have := norm_integral_le_of_norm_le_const (a := 1) (b := r ^ 2)
    (C := a + Real.exp (-b * min 1 (r ^ 2)) / min 1 (r ^ 2))
    (f := fun v => (1 - Real.exp (-a * v) + Real.exp (-b * v)) / v) (fun v hv => by
      have hv' : min 1 (r ^ 2) ≤ v := by
        rcases le_total 1 (r ^ 2) with h | h
        · rw [uIoc_of_le h] at hv; exact (min_le_left _ _).trans hv.1.le
        · rw [uIoc_of_ge h] at hv; exact (min_le_right _ _).trans hv.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (diff_integrand_bounds ha hab hm hv').1]
      exact (diff_integrand_bounds ha hab hm hv').2)
  rwa [Real.norm_eq_abs] at this

/-- Convergence of the truncated kernel to the logarithm. -/
lemma tendsto_Ltr {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => Ltr (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) r) atTop (𝓝 (Real.log r)) := by
  have hm : 0 < min 1 (r ^ 2) := lt_min one_pos (by positivity)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ n : ℕ, ‖Ltr (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) r - Real.log r‖ ≤
      (1 / 2) * ((1 / ((n : ℝ) + 1) + Real.exp (-((n : ℝ) + 1) * min 1 (r ^ 2)) / min 1 (r ^ 2)) *
        |r ^ 2 - 1|) := by
    intro n
    rw [Real.norm_eq_abs, abs_sub_comm]
    refine abs_log_sub_Ltr_le (by positivity) ?_ hr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1) * min 1 (r ^ 2)) / min 1 (r ^ 2))
      atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * min 1 (r ^ 2)) atTop atTop := by
      apply Tendsto.atTop_mul_const hm
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have := (tendsto_exp_neg_atTop_nhds_zero.comp h3).div_const (min 1 (r ^ 2))
    rw [zero_div] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    ring_nf
  have := ((h1.add h2).mul_const |r ^ 2 - 1|).const_mul (1 / 2)
  simpa using this

end Apery

end

-- ===== module Apery.EnergyLimit
section

/-!
# Lemma 6.2 for the logarithmic kernel

Passing to the limit `a → 0`, `b → ∞` in `energy_Ltr_nonpos` by dominated convergence.
The hypotheses are integrability of `log ‖γ k θ - γ l φ‖` on the torus and the a.e.
distinctness `γ k θ ≠ γ l φ`.
-/

open MeasureTheory Set Real intervalIntegral Filter Topology

namespace Apery

/-- The measure on `[0, 2π]`. -/
noncomputable abbrev μcirc : Measure ℝ := volume.restrict (Ioc 0 (2 * π))

variable {ι : Type*}

/-- `pairInt` as an integral over the product measure. -/
lemma pairInt_eq_prod (γ : ι → ℝ → ℂ) (f : ℂ → ℂ → ℝ) (k l : ι)
    (hf : Integrable (fun p : ℝ × ℝ => f (γ k p.1) (γ l p.2)) (μcirc.prod μcirc)) :
    pairInt γ f k l = ∫ p : ℝ × ℝ, f (γ k p.1) (γ l p.2) ∂(μcirc.prod μcirc) := by
  unfold pairInt
  rw [integral_prod _ hf, intervalIntegral.integral_of_le (by positivity)]
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2 * π)]

lemma integrable_of_continuous_torus {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Integrable F (μcirc.prod μcirc) := by
  rw [Measure.prod_restrict]
  refine IntegrableOn.mono_set ?_ (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hF.continuousOn

/-- Limit of the truncated pair integrals. -/
lemma tendsto_pairInt_Ltr {γ : ι → ℝ → ℂ} (hγ : ∀ k, Continuous (γ k)) (k l : ι)
    (hint : Integrable (fun p : ℝ × ℝ => Real.log ‖γ k p.1 - γ l p.2‖) (μcirc.prod μcirc))
    (hae : ∀ᵐ p ∂(μcirc.prod μcirc), γ k p.1 ≠ γ l p.2) :
    Tendsto (fun n : ℕ => pairInt γ (fun z w => Ltr (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ‖z - w‖) k l)
      atTop (𝓝 (pairInt γ (fun z w => Real.log ‖z - w‖) k l)) := by
  have hn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hn' : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := fun n => by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hcont : ∀ n : ℕ, Continuous fun p : ℝ × ℝ =>
      Ltr (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ‖γ k p.1 - γ l p.2‖ := fun n =>
    (continuous_Ltr (hn n) (hn' n)).comp (by fun_prop)
  rw [pairInt_eq_prod γ _ k l hint]
  have e : ∀ n : ℕ, pairInt γ (fun z w => Ltr (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ‖z - w‖) k l =
      ∫ p : ℝ × ℝ, Ltr (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ‖γ k p.1 - γ l p.2‖ ∂(μcirc.prod μcirc) :=
    fun n => pairInt_eq_prod γ (fun z w => Ltr (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ‖z - w‖) k l
      (integrable_of_continuous_torus (hcont n))
  simp_rw [e]
  refine tendsto_integral_of_dominated_convergence
    (fun p => |Real.log ‖γ k p.1 - γ l p.2‖|) (fun n => (hcont n).aestronglyMeasurable)
    hint.abs ?_ ?_
  · intro n
    filter_upwards [hae] with p hp
    rw [Real.norm_eq_abs]
    exact abs_Ltr_le (hn n) (hn' n) (norm_pos_iff.mpr (sub_ne_zero.mpr hp))
  · filter_upwards [hae] with p hp
    exact tendsto_Ltr (norm_pos_iff.mpr (sub_ne_zero.mpr hp))

/-- **Lemma 6.2** (zero-mass logarithmic energy) for explicit atoms. -/
theorem energy_log_nonpos [Fintype ι] {s : ι → ℝ} {γ : ι → ℝ → ℂ} (hγ : ∀ k, Continuous (γ k))
    {R : ℝ} (hR : ∀ k θ, ‖γ k θ‖ ≤ R) (hmass : ∑ k, s k = 0)
    (hint : ∀ k l, Integrable (fun p : ℝ × ℝ => Real.log ‖γ k p.1 - γ l p.2‖) (μcirc.prod μcirc))
    (hae : ∀ k l, ∀ᵐ p ∂(μcirc.prod μcirc), γ k p.1 ≠ γ l p.2) :
    energy s γ (fun z w => Real.log ‖z - w‖) ≤ 0 := by
  have hn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hn' : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := fun n => by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hle : ∀ n : ℕ, energy s γ (fun z w => Ltr (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ‖z - w‖) ≤ 0 :=
    fun n => energy_Ltr_nonpos hγ hR hmass (hn n) (hn' n)
  have hlim : Tendsto (fun n : ℕ => energy s γ (fun z w => Ltr (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) ‖z - w‖))
      atTop (𝓝 (energy s γ (fun z w => Real.log ‖z - w‖))) := by
    unfold energy
    refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => ?_
    exact (tendsto_pairInt_Ltr hγ k l (hint k l) (hae k l)).const_mul _
  exact le_of_tendsto' hlim hle

end Apery

end

-- ===== module Apery.CircleAtoms
section

/-!
# Circle integrals of `log ‖· - a‖`

Consequences of Mathlib's circle-average identities, in the normalisation used here
(integrals over `θ ∈ [0, 2π]` without the factor `(2π)⁻¹`), and countability of point
preimages under `circleMap` and `cos`.
-/

open MeasureTheory Set Real intervalIntegral Filter Topology

namespace Apery

lemma circle_log_integrable (c a : ℂ) (R : ℝ) :
    IntervalIntegrable (fun θ => Real.log ‖circleMap c R θ - a‖) volume 0 (2 * π) :=
  circleIntegrable_log_norm_sub_const R

/-- `∫₀^{2π} log ‖circleMap c R θ - a‖ = 2π (log R + log⁺ (R⁻¹ ‖c - a‖))`. -/
lemma circle_log_integral (c a : ℂ) {R : ℝ} (hR : R ≠ 0) :
    ∫ θ in (0:ℝ)..2 * π, Real.log ‖circleMap c R θ - a‖ =
      2 * π * (Real.log R + log⁺ (R⁻¹ * ‖c - a‖)) := by
  have h := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a := a) (c := c) hR
  rw [circleAverage_def, smul_eq_mul] at h
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  rw [← h, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]

lemma circle_log_integral_zero_one (a : ℂ) :
    ∫ θ in (0:ℝ)..2 * π, Real.log ‖circleMap 0 1 θ - a‖ = 2 * π * log⁺ ‖a‖ := by
  rw [circle_log_integral 0 a one_ne_zero]
  simp

lemma abs_log_eq (x : ℝ) : |Real.log x| = 2 * log⁺ x - Real.log x := by
  rw [posLog_apply]
  rcases le_total 0 (Real.log x) with h | h
  · rw [max_eq_right h, abs_of_nonneg h]; ring
  · rw [max_eq_left h, abs_of_nonpos h]; ring

lemma posLog_norm_sub_le (w q : ℂ) (hw : ‖w‖ ≤ 1) : log⁺ ‖w - q‖ ≤ Real.log (1 + ‖q‖) := by
  calc log⁺ ‖w - q‖ ≤ log⁺ (1 + ‖q‖) := by
        apply posLog_le_posLog (by linarith [norm_nonneg (w - q)])
        calc ‖w - q‖ ≤ ‖w‖ + ‖q‖ := norm_sub_le _ _
          _ ≤ 1 + ‖q‖ := by linarith
    _ = Real.log (1 + ‖q‖) := posLog_eq_log (by rw [abs_of_pos (by positivity)]; linarith [norm_nonneg q])

/-- Uniform bound `∫₀^{2π} |log ‖e^{iθ} - q‖| ≤ 4π log (1 + ‖q‖)`. -/
lemma abs_log_circle_integral_le (q : ℂ) :
    ∫ θ in (0:ℝ)..2 * π, |Real.log ‖circleMap 0 1 θ - q‖| ≤ 4 * π * Real.log (1 + ‖q‖) := by
  simp_rw [abs_log_eq]
  have hc : Continuous fun θ => log⁺ ‖circleMap 0 1 θ - q‖ := by
    have := continuous_circleMap 0 1
    fun_prop
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _ |>.const_mul 2)
    (circle_log_integrable 0 q 1), intervalIntegral.integral_const_mul,
    circle_log_integral_zero_one]
  have h1 : (∫ θ in (0:ℝ)..2 * π, log⁺ ‖circleMap 0 1 θ - q‖) ≤
      ∫ θ in (0:ℝ)..2 * π, Real.log (1 + ‖q‖) := by
    apply integral_mono_on (by positivity) (hc.intervalIntegrable _ _) intervalIntegrable_const
    intro θ _
    apply posLog_norm_sub_le
    simp [circleMap]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  have h2 := posLog_nonneg (x := ‖q‖)
  nlinarith [Real.pi_pos]

/-- Point preimages under `circleMap` are countable. -/
lemma circleMap_preimage_countable (c : ℂ) {R : ℝ} (hR : R ≠ 0) (z : ℂ) :
    (circleMap c R ⁻¹' {z}).Countable := by
  rcases (circleMap c R ⁻¹' {z}).eq_empty_or_nonempty with h | ⟨θ₀, hθ₀⟩
  · rw [h]; exact Set.countable_empty
  refine (Set.countable_range fun n : ℤ => θ₀ + n * (2 * π)).mono ?_
  intro θ hθ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, circleMap] at hθ hθ₀
  have he : Complex.exp (θ * Complex.I) = Complex.exp (θ₀ * Complex.I) := by
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
    have := hθ.trans hθ₀.symm
    have h2 : (R : ℂ) * Complex.exp (θ * Complex.I) = R * Complex.exp (θ₀ * Complex.I) := by
      linear_combination this
    exact mul_left_cancel₀ hR' h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  refine ⟨n, ?_⟩
  have : (θ : ℂ) = θ₀ + n * (2 * π) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h3 : (θ : ℂ) * Complex.I = (θ₀ + n * (2 * π)) * Complex.I := by
      rw [hn]; ring
    exact mul_right_cancel₀ hI h3
  exact_mod_cast this.symm

/-- Point preimages under `cos` are countable. -/
lemma cos_preimage_countable (c : ℝ) : (Real.cos ⁻¹' {c}).Countable := by
  rcases (Real.cos ⁻¹' {c}).eq_empty_or_nonempty with h | ⟨θ₀, hθ₀⟩
  · rw [h]; exact Set.countable_empty
  refine ((Set.countable_range fun k : ℤ => 2 * k * π + θ₀).union
    (Set.countable_range fun k : ℤ => 2 * k * π - θ₀)).mono ?_
  intro θ hθ
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hθ hθ₀
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp (hθ₀.trans hθ.symm)
  · exact Or.inl ⟨k, hk.symm⟩
  · exact Or.inr ⟨k, hk.symm⟩

lemma circleMap_zero_one_re (θ : ℝ) : (circleMap 0 1 θ).re = Real.cos θ := by
  simp [circleMap, Complex.exp_ofReal_mul_I_re]

/-- `cos θ = (w + w⁻¹)/2` for `w = e^{iθ}`. -/
lemma cos_eq_half_add_inv (θ : ℝ) :
    ((Real.cos θ : ℝ) : ℂ) = (circleMap 0 1 θ + (circleMap 0 1 θ)⁻¹) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, circleMap_zero]
  simp only [Complex.ofReal_one, one_mul]
  rw [← Complex.exp_neg]
  ring_nf

lemma norm_circleMap_zero_one (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by
  simp [circleMap]

end Apery

end

-- ===== module Apery.PotentialV
section

/-!
# The closed form (A.5) of the external field `V`

`∫₀^c log(t + u²) du = c log(t + c²) - 2c + 2√t arctan(c/√t)` for `t > 0`, hence
`V(t) = log(1+t) - 6α log(t+α²) - 2 + 12α + 2√t (π + arctan(1/√t) - 6 arctan(α/√t))`.
-/

open Filter Topology Set MeasureTheory

namespace Apery

/-- Antiderivative of `u ↦ log (t + u²)`. -/
noncomputable def GVpot (t u : ℝ) : ℝ :=
  u * Real.log (t + u ^ 2) - 2 * u + 2 * Real.sqrt t * Real.arctan (u / Real.sqrt t)

lemma hasDerivAt_GV {t : ℝ} (ht : 0 < t) (u : ℝ) : HasDerivAt (GVpot t) (Real.log (t + u ^ 2)) u := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h1 : HasDerivAt (fun u : ℝ => u * Real.log (t + u ^ 2))
      (1 * Real.log (t + u ^ 2) + u * ((2 * u) / (t + u ^ 2))) u := by
    have hlog : HasDerivAt (fun u : ℝ => Real.log (t + u ^ 2)) ((2 * u) / (t + u ^ 2)) u := by
      have := ((hasDerivAt_pow 2 u).const_add t).log (by positivity)
      simpa using this
    exact (hasDerivAt_id u).mul hlog
  have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
  have h3 : HasDerivAt (fun u : ℝ => 2 * Real.sqrt t * Real.arctan (u / Real.sqrt t))
      (2 * Real.sqrt t * ((1 / (1 + (u / Real.sqrt t) ^ 2)) * (1 / Real.sqrt t))) u := by
    have := ((hasDerivAt_id u).div_const (Real.sqrt t)).arctan
    simpa using this.const_mul (2 * Real.sqrt t)
  have h := (h1.sub h2).add h3
  refine h.congr_deriv ?_
  have hne : t + u ^ 2 ≠ 0 := by positivity
  field_simp
  rw [hs2]
  ring

/-- `∫₀^c log(t + u²) du = c log(t + c²) - 2c + 2√t arctan(c/√t)` for `t > 0`. -/
lemma integral_log_add_sq {t : ℝ} (ht : 0 < t) (c : ℝ) :
    ∫ u in (0 : ℝ)..c, Real.log (t + u ^ 2) =
      c * Real.log (t + c ^ 2) - 2 * c + 2 * Real.sqrt t * Real.arctan (c / Real.sqrt t) := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := c) (f := GVpot t)
    (f' := fun u => Real.log (t + u ^ 2)) (fun u _ => hasDerivAt_GV ht u)
    ((Continuous.log (by fun_prop) (fun u => by positivity)).intervalIntegrable _ _)
  rw [this]
  simp [GVpot]

/-- **(A.5)**: the closed form of `V`. -/
theorem Vfield_eq {t : ℝ} (ht : 0 < t) :
    Vfield t = Real.log (1 + t) - 6 * (3 / 40) * Real.log (t + (3 / 40) ^ 2) - 2 + 12 * (3 / 40) +
      2 * Real.sqrt t * (Real.pi + Real.arctan (1 / Real.sqrt t) - 6 * Real.arctan ((3 / 40) / Real.sqrt t)) := by
  unfold Vfield
  rw [integral_log_add_sq ht, integral_log_add_sq ht]
  ring_nf

end Apery

end

-- ===== module Apery.Certificates
section

/-!
# Certified rational bounds for `log`, `arctan` and `sqrt`

Tools for the numerical verification of the potential inequality (6.2) (Lemma 6.1):

* `log_le_artanh` : upper bound for `log r`, `r ≥ 1`, by a partial sum of the artanh series plus
  an explicit geometric tail (complementing `log_ge_artanh`);
* `arctan_ge_partial` / `arctan_le_partial` : two-sided bounds for `arctan x`, `0 ≤ x < 1`, by
  partial sums of the alternating series;
* `arctan_eq_two_mul_arctan` : the half-angle reduction `arctan x = 2 arctan (x / (1 + √(1+x²)))`;
* `sqrt_le_of_sq_le`, `le_sqrt_of_sq_le` : rational enclosures of square roots.
-/

open Finset Filter Topology

namespace Apery

/-- Upper bound for `log r`, `r ≥ 1`: partial sum plus the tail `2 z^(2m+1) / ((2m+1)(1 - z²))`. -/
lemma log_le_artanh {r : ℝ} (hr : 1 ≤ r) (m : ℕ) :
    Real.log r ≤ 2 * ∑ k ∈ range m, (1 / (2 * (k : ℝ) + 1)) * ((r - 1) / (r + 1)) ^ (2 * k + 1) +
      2 * ((r - 1) / (r + 1)) ^ (2 * m + 1) / ((2 * m + 1) * (1 - ((r - 1) / (r + 1)) ^ 2)) := by
  set x : ℝ := (r - 1) / (r + 1) with hx
  have hr0 : 0 < r + 1 := by linarith
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hr0.le
  have hx1 : x < 1 := by rw [hx, div_lt_one hr0]; linarith
  have habs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hsum := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have hr' : (1 + x) / (1 - x) = r := by rw [hx]; field_simp; ring
  have hlog : Real.log (1 + x) - Real.log (1 - x) = Real.log r := by
    rw [← Real.log_div (by linarith) (by linarith), hr']
  rw [hlog] at hsum
  -- split the series at `m`
  have hsplit := hsum.summable.sum_add_tsum_nat_add m
  rw [hsum.tsum_eq] at hsplit
  -- the tail is bounded by a geometric series
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hgeom : Summable fun k : ℕ => 2 * (1 / (2 * (m : ℝ) + 1)) * x ^ (2 * m + 1) * (x ^ 2) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hx2).mul_left _
  have htail : ∑' k : ℕ, 2 * (1 / (2 * ((k + m : ℕ) : ℝ) + 1)) * x ^ (2 * (k + m) + 1) ≤
      ∑' k : ℕ, 2 * (1 / (2 * (m : ℝ) + 1)) * x ^ (2 * m + 1) * (x ^ 2) ^ k := by
    refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff m).mpr hsum.summable) hgeom
    have hk : (1 / (2 * ((k + m : ℕ) : ℝ) + 1)) ≤ 1 / (2 * (m : ℝ) + 1) := by
      gcongr; push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have hp : x ^ (2 * (k + m) + 1) = x ^ (2 * m + 1) * (x ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [hp]
    have : 0 ≤ x ^ (2 * m + 1) * (x ^ 2) ^ k := by positivity
    calc 2 * (1 / (2 * ((k + m : ℕ) : ℝ) + 1)) * (x ^ (2 * m + 1) * (x ^ 2) ^ k)
        ≤ 2 * (1 / (2 * (m : ℝ) + 1)) * (x ^ (2 * m + 1) * (x ^ 2) ^ k) := by gcongr
      _ = _ := by ring
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hx2] at htail
  -- assemble
  have hsum_eq : ∑ k ∈ range m, 2 * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1) =
      2 * ∑ k ∈ range m, (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum_eq] at hsplit
  have h2 : 2 * (1 / (2 * (m : ℝ) + 1)) * x ^ (2 * m + 1) * (1 - x ^ 2)⁻¹ =
      2 * x ^ (2 * m + 1) / ((2 * m + 1) * (1 - x ^ 2)) := by
    have : (1 : ℝ) - x ^ 2 ≠ 0 := by linarith
    field_simp
  rw [h2] at htail
  linarith

/-- Lower bound `arctan x ≥ ∑_{i < 2k} (-1)^i x^(2i+1)/(2i+1)` for `0 ≤ x < 1`. -/
lemma arctan_ge_partial {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * (x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) ≤ Real.arctan x := by
  have hs := Real.hasSum_arctan (x := x) (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)
  have hanti : Antitone fun i : ℕ => x ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
    intro i j hij
    have h1 : x ^ (2 * j + 1) ≤ x ^ (2 * i + 1) := pow_le_pow_of_le_one hx0 hx1.le (by omega)
    have h2 : (2 * (i : ℝ) + 1) ≤ 2 * (j : ℝ) + 1 := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    exact div_le_div₀ (by positivity) h1 (by positivity) h2
  have htend := hs.tendsto_sum_nat
  have := Antitone.alternating_series_le_tendsto (f := fun i : ℕ => x ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
    (by
      refine htend.congr fun n => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring) hanti k
  exact this

/-- Upper bound `arctan x ≤ ∑_{i < 2k+1} (-1)^i x^(2i+1)/(2i+1)` for `0 ≤ x < 1`. -/
lemma arctan_le_partial {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    Real.arctan x ≤ ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * (x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) := by
  have hs := Real.hasSum_arctan (x := x) (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)
  have hanti : Antitone fun i : ℕ => x ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
    intro i j hij
    have h1 : x ^ (2 * j + 1) ≤ x ^ (2 * i + 1) := pow_le_pow_of_le_one hx0 hx1.le (by omega)
    have h2 : (2 * (i : ℝ) + 1) ≤ 2 * (j : ℝ) + 1 := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    exact div_le_div₀ (by positivity) h1 (by positivity) h2
  have htend := hs.tendsto_sum_nat
  exact Antitone.tendsto_le_alternating_series (f := fun i : ℕ => x ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
    (by
      refine htend.congr fun n => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring) hanti k

/-- The half-angle reduction `arctan x = 2 arctan (x / (1 + √(1 + x²)))` for `x ≥ 0`. -/
lemma arctan_eq_two_mul_arctan {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x = 2 * Real.arctan (x / (1 + Real.sqrt (1 + x ^ 2))) := by
  set s := Real.sqrt (1 + x ^ 2) with hs
  have hs2 : s ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by nlinarith : (1 : ℝ) ^ 2 ≤ 1 + x ^ 2)
  set y := x / (1 + s) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by
    rw [hy, div_lt_one (by positivity)]
    nlinarith [Real.sqrt_nonneg (1 + x ^ 2)]
  have hyy : y * y < 1 := by nlinarith
  have hadd := Real.arctan_add (x := y) (y := y) (by nlinarith)
  have hval : (y + y) / (1 - y * y) = x := by
    rw [div_eq_iff (by nlinarith : (1 : ℝ) - y * y ≠ 0), hy]
    have h1s : (1 + s) ≠ 0 := by positivity
    field_simp
    nlinarith [hs2, hs1]
  rw [hval] at hadd
  linarith

/-- Rational enclosure of a square root: `√q ≤ u` if `q ≤ u²`, `0 ≤ u`. -/
lemma sqrt_le_of_sq_le {q u : ℝ} (hu : 0 ≤ u) (h : q ≤ u ^ 2) : Real.sqrt q ≤ u :=
  Real.sqrt_le_iff.mpr ⟨hu, h⟩

/-- Rational enclosure of a square root: `l ≤ √q` if `l² ≤ q`, `0 ≤ l`. -/
lemma le_sqrt_of_sq_le {q l : ℝ} (hl : 0 ≤ l) (h : l ^ 2 ≤ q) : l ≤ Real.sqrt q :=
  Real.le_sqrt_of_sq_le h

end Apery

end

-- ===== module Apery.Potential
section

/-!
# The potential of the comparison measure `ρ` (closed form) and the field `V`

* `Uω a b t` : the closed form (A.1) of the logarithmic potential of the arcsine measure on
  `[a, b]`;
* `Uρ t = ∑ⱼ cⱼ Uω aⱼ bⱼ t` for the sixteen intervals of Table 1;
* monotonicity of `Uω` (nonincreasing left of `[a,b]`, constant on it, nondecreasing right of it);
* the derivative of `V`: `V'(t) = P(√t)/√t` with `P(y) = π + arctan(1/y) - 6 arctan(α/y)`.
-/

open Filter Topology Set Finset

namespace Apery

/-- The closed form (A.1) of the potential of the arcsine measure on `[a, b]`. -/
noncomputable def Uω (a b t : ℝ) : ℝ :=
  if a ≤ t ∧ t ≤ b then Real.log ((b - a) / 4)
  else Real.log ((|t - (a + b) / 2| + Real.sqrt ((t - a) * (t - b))) / 2)

/-- The potential of `ρ`. -/
noncomputable def Uρ (t : ℝ) : ℝ := ∑ j ∈ Icc 1 16, cρ j * Uω (aρ j) (bρ j) t

lemma Uω_of_mem {a b t : ℝ} (h1 : a ≤ t) (h2 : t ≤ b) : Uω a b t = Real.log ((b - a) / 4) := by
  simp [Uω, h1, h2]

lemma Uω_of_ge {a b t : ℝ} (hab : a < b) (h : b ≤ t) :
    Uω a b t = Real.log ((t - (a + b) / 2 + Real.sqrt ((t - a) * (t - b))) / 2) := by
  rcases eq_or_lt_of_le h with rfl | h'
  · rw [Uω_of_mem hab.le le_rfl]
    simp only [sub_self, mul_zero, Real.sqrt_zero, add_zero]
    congr 1; ring
  · have : ¬ (a ≤ t ∧ t ≤ b) := fun hh => absurd hh.2 (not_le.mpr h')
    simp only [Uω, this, if_false]
    rw [abs_of_nonneg (by linarith)]

lemma Uω_of_le {a b t : ℝ} (hab : a < b) (h : t ≤ a) :
    Uω a b t = Real.log (((a + b) / 2 - t + Real.sqrt ((t - a) * (t - b))) / 2) := by
  rcases eq_or_lt_of_le h with rfl | h'
  · rw [Uω_of_mem le_rfl hab.le]
    simp only [sub_self, zero_mul, Real.sqrt_zero, add_zero]
    congr 1; ring
  · have : ¬ (a ≤ t ∧ t ≤ b) := fun hh => absurd hh.1 (not_le.mpr h')
    simp only [Uω, this, if_false]
    rw [abs_of_nonpos (by linarith), neg_sub]

/-- `Uω a b` is nondecreasing on `[b, ∞)`. -/
lemma Uω_monotoneOn_Ici {a b : ℝ} (hab : a < b) : MonotoneOn (Uω a b) (Ici b) := by
  intro x hx y hy hxy
  have hx' : b ≤ x := hx
  have hy' : b ≤ y := hy
  rw [Uω_of_ge hab hx', Uω_of_ge hab hy']
  have h1 : Real.sqrt ((x - a) * (x - b)) ≤ Real.sqrt ((y - a) * (y - b)) :=
    Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
  have hpos : 0 < (x - (a + b) / 2 + Real.sqrt ((x - a) * (x - b))) / 2 := by
    have := Real.sqrt_nonneg ((x - a) * (x - b)); linarith
  refine Real.log_le_log hpos ?_
  linarith

/-- `Uω a b` is nonincreasing on `(-∞, a]`. -/
lemma Uω_antitoneOn_Iic {a b : ℝ} (hab : a < b) : AntitoneOn (Uω a b) (Iic a) := by
  intro x hx y hy hxy
  have hx' : x ≤ a := hx
  have hy' : y ≤ a := hy
  rw [Uω_of_le hab hx', Uω_of_le hab hy']
  have h1 : Real.sqrt ((y - a) * (y - b)) ≤ Real.sqrt ((x - a) * (x - b)) := by
    refine Real.sqrt_le_sqrt ?_
    have e1 : (y - a) * (y - b) = (a - y) * (b - y) := by ring
    have e2 : (x - a) * (x - b) = (a - x) * (b - x) := by ring
    rw [e1, e2]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hpos : 0 < ((a + b) / 2 - y + Real.sqrt ((y - a) * (y - b))) / 2 := by
    have := Real.sqrt_nonneg ((y - a) * (y - b)); linarith
  refine Real.log_le_log hpos ?_
  linarith

/-! ### The derivative of `V` -/

/-- `P(y) = π + arctan (1/y) - 6 arctan (α/y)`. -/
noncomputable def Pfun (y : ℝ) : ℝ :=
  Real.pi + Real.arctan (1 / y) - 6 * Real.arctan ((3 / 40) / y)

/-- The closed form of `V` as a function of `y = √t`: `Φ(y) = V(y²)`. -/
noncomputable def Φ (y : ℝ) : ℝ :=
  Real.log (1 + y ^ 2) - 6 * (3 / 40) * Real.log (y ^ 2 + (3 / 40) ^ 2) - 2 + 12 * (3 / 40) +
    2 * y * Pfun y

lemma Vfield_eq_Φ {t : ℝ} (ht : 0 < t) : Vfield t = Φ (Real.sqrt t) := by
  rw [Vfield_eq ht]
  unfold Φ Pfun
  rw [Real.sq_sqrt ht.le]

lemma hasDerivAt_Φ {y : ℝ} (hy : 0 < y) : HasDerivAt Φ (2 * Pfun y) y := by
  have h1 := ((hasDerivAt_pow 2 y).const_add (1 : ℝ)).log (by positivity : (1 : ℝ) + y ^ 2 ≠ 0)
  have h2 := (((hasDerivAt_pow 2 y).add_const ((3 / 40 : ℝ) ^ 2)).log (by positivity)).const_mul
    (6 * (3 / 40 : ℝ))
  have h3 := (hasDerivAt_inv hy.ne').arctan
  have h4 := ((hasDerivAt_inv hy.ne').const_mul (3 / 40 : ℝ)).arctan
  have hP0 := ((hasDerivAt_const y Real.pi).add h3).sub (h4.const_mul 6)
  have hP : HasDerivAt Pfun _ y :=
    hP0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp only [Pfun, Pi.add_apply, Pi.sub_apply, one_div, div_eq_mul_inv, one_mul])
  have h5 := ((hasDerivAt_id y).const_mul (2 : ℝ)).mul hP
  have h := (((h1.sub h2).sub_const (2 : ℝ)).add_const (12 * (3 / 40 : ℝ))).add h5
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [Φ, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id]
    try ring
  · unfold Pfun
    have hne1 : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
    have hne2 : y ^ 2 + (3 / 40 : ℝ) ^ 2 ≠ 0 := by positivity
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, id]
    field_simp
    ring


/-- `Uω a b` is nonincreasing on `(-∞, b]` (constant on `[a, b]`). -/
lemma Uω_antitoneOn_Iic' {a b : ℝ} (hab : a < b) : AntitoneOn (Uω a b) (Iic b) := by
  intro x hx y hy hxy
  have hx' : x ≤ b := hx
  have hy' : y ≤ b := hy
  by_cases hya : y ≤ a
  · exact Uω_antitoneOn_Iic hab (show x ∈ Iic a from (hxy.trans hya)) (show y ∈ Iic a from hya) hxy
  · push Not at hya
    rw [Uω_of_mem hya.le hy']
    by_cases hxa : x ≤ a
    · have := Uω_antitoneOn_Iic hab (show x ∈ Iic a from hxa) (Set.mem_Iic.mpr le_rfl) hxa
      rwa [Uω_of_mem le_rfl hab.le] at this
    · push Not at hxa
      rw [Uω_of_mem hxa.le hx']

/-- `Uω a b` is nondecreasing on `[a, ∞)` (constant on `[a, b]`). -/
lemma Uω_monotoneOn_Ici' {a b : ℝ} (hab : a < b) : MonotoneOn (Uω a b) (Ici a) := by
  intro x hx y hy hxy
  have hx' : a ≤ x := hx
  have hy' : a ≤ y := hy
  by_cases hxb : b ≤ x
  · exact Uω_monotoneOn_Ici hab (show x ∈ Ici b from hxb) (show y ∈ Ici b from hxb.trans hxy) hxy
  · push Not at hxb
    rw [Uω_of_mem hx' hxb.le]
    by_cases hyb : b ≤ y
    · have := Uω_monotoneOn_Ici hab (Set.mem_Ici.mpr le_rfl) (show y ∈ Ici b from hyb) hyb
      rwa [Uω_of_mem hab.le le_rfl] at this
    · push Not at hyb
      rw [Uω_of_mem hy' hyb.le]

/-! ### Facts about Table 1 -/

lemma aρ_lt_bρ : ∀ j ∈ Finset.Icc 1 16, aρ j < bρ j := by
  intro j hj
  rw [Finset.mem_Icc] at hj
  obtain ⟨hj1, hj2⟩ := hj
  interval_cases j <;> norm_num [aρ, bρ, table1]

lemma cρ_pos : ∀ j ∈ Finset.Icc 1 16, 0 < cρ j := by
  intro j hj
  rw [Finset.mem_Icc] at hj
  obtain ⟨hj1, hj2⟩ := hj
  interval_cases j <;> norm_num [cρ, table1]

lemma aρ_one_le_bρ : ∀ j ∈ Finset.Icc 1 16, aρ 1 ≤ bρ j := by
  intro j hj
  rw [Finset.mem_Icc] at hj
  obtain ⟨hj1, hj2⟩ := hj
  interval_cases j <;> norm_num [aρ, bρ, table1]

lemma aρ_le_bρ_one : ∀ j ∈ Finset.Icc 1 16, aρ j ≤ bρ 1 := by
  intro j hj
  rw [Finset.mem_Icc] at hj
  obtain ⟨hj1, hj2⟩ := hj
  interval_cases j <;> norm_num [aρ, bρ, table1]

lemma aρ_le_aρ_one : ∀ j ∈ Finset.Icc 1 16, aρ j ≤ aρ 1 := by
  intro j hj
  rw [Finset.mem_Icc] at hj
  obtain ⟨hj1, hj2⟩ := hj
  interval_cases j <;> norm_num [aρ, bρ, table1]

lemma bρ_one_le_bρ : ∀ j ∈ Finset.Icc 1 16, bρ 1 ≤ bρ j := by
  intro j hj
  rw [Finset.mem_Icc] at hj
  obtain ⟨hj1, hj2⟩ := hj
  interval_cases j <;> norm_num [aρ, bρ, table1]

/-- `Uρ` is nonincreasing on `(-∞, a₁]`. -/
lemma Uρ_antitoneOn : AntitoneOn Uρ (Iic (aρ 1)) := by
  intro x hx y hy hxy
  unfold Uρ
  refine Finset.sum_le_sum fun j hj => ?_
  refine mul_le_mul_of_nonneg_left ?_ (cρ_pos j hj).le
  exact Uω_antitoneOn_Iic' (aρ_lt_bρ j hj) (show x ∈ Iic (bρ j) from (show x ≤ aρ 1 from hx).trans (aρ_one_le_bρ j hj))
    (show y ∈ Iic (bρ j) from (show y ≤ aρ 1 from hy).trans (aρ_one_le_bρ j hj)) hxy

/-- `Uρ` is nondecreasing on `[b₁, ∞)`. -/
lemma Uρ_monotoneOn : MonotoneOn Uρ (Ici (bρ 1)) := by
  intro x hx y hy hxy
  unfold Uρ
  refine Finset.sum_le_sum fun j hj => ?_
  refine mul_le_mul_of_nonneg_left ?_ (cρ_pos j hj).le
  exact Uω_monotoneOn_Ici' (aρ_lt_bρ j hj) (show x ∈ Ici (aρ j) from (aρ_le_bρ_one j hj).trans hx)
    (show y ∈ Ici (aρ j) from (aρ_le_bρ_one j hj).trans hy) hxy

/-- `Uρ` is constant on `[a₁, b₁]`. -/
lemma Uρ_of_mem {t : ℝ} (h1 : aρ 1 ≤ t) (h2 : t ≤ bρ 1) :
    Uρ t = ∑ j ∈ Icc 1 16, cρ j * Real.log ((bρ j - aρ j) / 4) := by
  unfold Uρ
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Uω_of_mem ((aρ_le_aρ_one j hj).trans h1) (h2.trans (bρ_one_le_bρ j hj))]

/-! ### Monotonicity of `P` and unimodality of `Φ` -/

lemma hasDerivAt_Pfun {y : ℝ} (hy : 0 < y) :
    HasDerivAt Pfun (-1 / (y ^ 2 + 1) + 6 * (3 / 40) / (y ^ 2 + (3 / 40) ^ 2)) y := by
  have h3 := (hasDerivAt_inv hy.ne').arctan
  have h4 := ((hasDerivAt_inv hy.ne').const_mul (3 / 40 : ℝ)).arctan
  have hP0 := ((hasDerivAt_const y Real.pi).add h3).sub (h4.const_mul 6)
  refine (hP0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp only [Pfun, Pi.add_apply, Pi.sub_apply, one_div, div_eq_mul_inv, one_mul])).congr_deriv ?_
  have hne1 : y ^ 2 + (1 : ℝ) ≠ 0 := by positivity
  have hne2 : y ^ 2 + (3 / 40 : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The turning point `y₀² = 711/880` of `P`. -/
noncomputable abbrev y0 : ℝ := Real.sqrt (711 / 880)

lemma deriv_Pfun_nonneg {y : ℝ} (hy : 0 < y) (hy0 : y ≤ y0) :
    0 ≤ -1 / (y ^ 2 + 1) + 6 * (3 / 40) / (y ^ 2 + (3 / 40) ^ 2) := by
  have hy2 : y ^ 2 ≤ 711 / 880 := by
    have := Real.sqrt_le_sqrt (le_of_eq (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 711 / 880)).symm)
    calc y ^ 2 ≤ y0 ^ 2 := pow_le_pow_left₀ hy.le hy0 2
      _ = 711 / 880 := Real.sq_sqrt (by norm_num)
  rw [div_add_div _ _ (by positivity) (by positivity)]
  refine div_nonneg ?_ (by positivity)
  nlinarith

lemma deriv_Pfun_nonpos {y : ℝ} (hy0 : y0 ≤ y) :
    -1 / (y ^ 2 + 1) + 6 * (3 / 40) / (y ^ 2 + (3 / 40) ^ 2) ≤ 0 := by
  have hy2 : 711 / 880 ≤ y ^ 2 := by
    calc (711 / 880 : ℝ) = y0 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ ≤ y ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy0 2
  rw [div_add_div _ _ (by positivity) (by positivity)]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  nlinarith

lemma Pfun_monotoneOn : MonotoneOn Pfun (Ioc 0 y0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 y0) ?_ ?_ ?_
  · intro y hy; exact (hasDerivAt_Pfun hy.1).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioc] at hy
    exact (hasDerivAt_Pfun hy.1).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ioc] at hy
    rw [(hasDerivAt_Pfun hy.1).deriv]
    exact deriv_Pfun_nonneg hy.1 hy.2.le

lemma Pfun_antitoneOn : AntitoneOn Pfun (Ici y0) := by
  have hy0 : 0 < y0 := Real.sqrt_pos.mpr (by norm_num)
  refine antitoneOn_of_deriv_nonpos (convex_Ici y0) ?_ ?_ ?_
  · intro y hy; exact (hasDerivAt_Pfun (hy0.trans_le hy)).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    exact (hasDerivAt_Pfun (hy0.trans hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    rw [(hasDerivAt_Pfun (hy0.trans hy)).deriv]
    exact deriv_Pfun_nonpos (le_of_lt hy)

lemma arctan_le_self' {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  rcases hx.lt_or_eq with h | h
  · have ht : 0 < Real.arctan x := Real.arctan_pos.mpr h
    have := Real.lt_tan ht (Real.arctan_lt_pi_div_two x)
    rw [Real.tan_arctan] at this
    exact this.le
  · rw [← h, Real.arctan_zero]

lemma Pfun_pos_of_one_le {y : ℝ} (hy : 1 ≤ y) : 0 < Pfun y := by
  unfold Pfun
  have h1 : 0 ≤ Real.arctan (1 / y) := Real.arctan_nonneg.mpr (by positivity)
  have h2 : Real.arctan ((3 / 40) / y) ≤ (3 / 40) / y := arctan_le_self' (by positivity)
  have h3 : (3 / 40 : ℝ) / y ≤ 3 / 40 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith [Real.pi_gt_three]

lemma Pfun_one_pos : 0 < Pfun 1 := Pfun_pos_of_one_le le_rfl

/-- The bracket `[q₋, q₊]` of the paper (Appendix A.3). -/
noncomputable abbrev qm : ℝ := 59205077 / 10 ^ 10
noncomputable abbrev qp : ℝ := 59205079 / 10 ^ 10

lemma sqrt_qm_le_y0 : Real.sqrt qm ≤ y0 := Real.sqrt_le_sqrt (by norm_num)
lemma sqrt_qp_le_y0 : Real.sqrt qp ≤ y0 := Real.sqrt_le_sqrt (by norm_num)
lemma sqrt_qm_pos : 0 < Real.sqrt qm := Real.sqrt_pos.mpr (by norm_num)
lemma sqrt_qp_pos : 0 < Real.sqrt qp := Real.sqrt_pos.mpr (by norm_num)

/-- Numerical fact: `P(√q₋) < 0` (certified). -/
lemma Pfun_sqrt_qm_neg : Pfun (Real.sqrt qm) < 0 := by
  set s := Real.sqrt qm with hs
  have hs_pos : 0 < s := sqrt_qm_pos
  have hs_lo : (7694483543421 / 100000000000000 : ℝ) ≤ s := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hs_hi : s ≤ (60113152683 / 781250000000 : ℝ) := sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have h1 : Real.arctan (1 / s) = Real.pi / 2 - Real.arctan s := by
    rw [one_div, Real.arctan_inv_of_pos hs_pos]
  have hS2 : (76793521753675120919939711999 / 1000000000000000000000000000000 : ℝ) ≤ ∑ i ∈ Finset.range (2 * 8), (-1 : ℝ) ^ i * ((7694483543421 / 100000000000000 : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have h2 : (76793521753675120919939711999 / 1000000000000000000000000000000 : ℝ) ≤ Real.arctan s :=
    hS2.trans ((arctan_ge_partial (by norm_num) (by norm_num) 8).trans (Real.arctan_strictMono.monotone hs_lo))
  have h3 : Real.arctan ((3 / 40) / (60113152683 / 781250000000 : ℝ)) ≤ Real.arctan ((3 / 40) / s) :=
    Real.arctan_strictMono.monotone (div_le_div_of_nonneg_left (by norm_num) hs_pos hs_hi)
  have h4 : Real.arctan ((3 / 40) / (60113152683 / 781250000000 : ℝ)) =
      2 * Real.arctan (((3 / 40) / (60113152683 / 781250000000 : ℝ)) / (1 + Real.sqrt (1 + ((3 / 40) / (60113152683 / 781250000000 : ℝ)) ^ 2))) :=
    arctan_eq_two_mul_arctan (by norm_num)
  have h5 : (1953125000000000000000000 / 4801949469571619658211011 : ℝ) ≤ ((3 / 40) / (60113152683 / 781250000000 : ℝ)) / (1 + Real.sqrt (1 + ((3 / 40) / (60113152683 / 781250000000 : ℝ)) ^ 2)) := by
    have hsq : Real.sqrt (1 + ((3 / 40) / (60113152683 / 781250000000 : ℝ)) ^ 2) ≤ (139645531231451 / 100000000000000 : ℝ) := sqrt_le_of_sq_le (by norm_num) (by norm_num)
    rw [show (1953125000000000000000000 / 4801949469571619658211011 : ℝ) = ((3 / 40) / (60113152683 / 781250000000 : ℝ)) / (1 + (139645531231451 / 100000000000000 : ℝ)) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hS6 : (77259924705678505221464494407 / 200000000000000000000000000000 : ℝ) ≤ ∑ i ∈ Finset.range (2 * 14), (-1 : ℝ) ^ i * ((1953125000000000000000000 / 4801949469571619658211011 : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have h6 : (77259924705678505221464494407 / 200000000000000000000000000000 : ℝ) ≤ Real.arctan (((3 / 40) / (60113152683 / 781250000000 : ℝ)) / (1 + Real.sqrt (1 + ((3 / 40) / (60113152683 / 781250000000 : ℝ)) ^ 2))) :=
    hS6.trans ((arctan_ge_partial (by norm_num) (by norm_num) 14).trans (Real.arctan_strictMono.monotone h5))
  have hpi := Real.pi_lt_d20
  unfold Pfun
  rw [h1]
  linarith

/-- Numerical fact: `0 < P(√q₊)` (certified). -/
lemma Pfun_sqrt_qp_pos : 0 < Pfun (Real.sqrt qp) := by
  set s := Real.sqrt qp with hs
  have hs_pos : 0 < s := sqrt_qp_pos
  have hs_lo : (961810459173 / 12500000000000 : ℝ) ≤ s := le_sqrt_of_sq_le (by norm_num) (by norm_num)
  have hs_hi : s ≤ (7694483673387 / 100000000000000 : ℝ) := sqrt_le_of_sq_le (by norm_num) (by norm_num)
  have h1 : Real.arctan (1 / s) = Real.pi / 2 - Real.arctan s := by
    rw [one_div, Real.arctan_inv_of_pos hs_pos]
  have hS2 : ∑ i ∈ Finset.range (2 * 8 + 1), (-1 : ℝ) ^ i * ((7694483673387 / 100000000000000 : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) ≤ (76793523045685761842673943627 / 1000000000000000000000000000000 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have h2 : Real.arctan s ≤ (76793523045685761842673943627 / 1000000000000000000000000000000 : ℝ) :=
    ((Real.arctan_strictMono.monotone hs_hi).trans (arctan_le_partial (by norm_num) (by norm_num) 8)).trans hS2
  have h3 : Real.arctan ((3 / 40) / s) ≤ Real.arctan ((3 / 40) / (961810459173 / 12500000000000 : ℝ)) :=
    Real.arctan_strictMono.monotone (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_lo)
  have h4 : Real.arctan ((3 / 40) / (961810459173 / 12500000000000 : ℝ)) =
      2 * Real.arctan (((3 / 40) / (961810459173 / 12500000000000 : ℝ)) / (1 + Real.sqrt (1 + ((3 / 40) / (961810459173 / 12500000000000 : ℝ)) ^ 2))) :=
    arctan_eq_two_mul_arctan (by norm_num)
  have h5 : ((3 / 40) / (961810459173 / 12500000000000 : ℝ)) / (1 + Real.sqrt (1 + ((3 / 40) / (961810459173 / 12500000000000 : ℝ)) ^ 2)) ≤ (7812500000000000000000000 / 19207798110603085910913171 : ℝ) := by
    have hsq : (34911382520581 / 25000000000000 : ℝ) ≤ Real.sqrt (1 + ((3 / 40) / (961810459173 / 12500000000000 : ℝ)) ^ 2) := le_sqrt_of_sq_le (by norm_num) (by norm_num)
    rw [show (7812500000000000000000000 / 19207798110603085910913171 : ℝ) = ((3 / 40) / (961810459173 / 12500000000000 : ℝ)) / (1 + (34911382520581 / 25000000000000 : ℝ)) by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hS6 : ∑ i ∈ Finset.range (2 * 14 + 1), (-1 : ℝ) ^ i * ((7812500000000000000000000 / 19207798110603085910913171 : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) ≤ (193149809653637591795814749669 / 500000000000000000000000000000 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have h6 : Real.arctan (((3 / 40) / (961810459173 / 12500000000000 : ℝ)) / (1 + Real.sqrt (1 + ((3 / 40) / (961810459173 / 12500000000000 : ℝ)) ^ 2))) ≤ (193149809653637591795814749669 / 500000000000000000000000000000 : ℝ) :=
    ((Real.arctan_strictMono.monotone h5).trans (arctan_le_partial (by norm_num) (by norm_num) 14)).trans hS6
  have hpi := Real.pi_gt_d20
  unfold Pfun
  rw [h1]
  linarith

/-- `P ≤ 0` on `(0, √q₋]`. -/
lemma Pfun_nonpos {y : ℝ} (hy : 0 < y) (hy' : y ≤ Real.sqrt qm) : Pfun y ≤ 0 :=
  (Pfun_monotoneOn ⟨hy, hy'.trans sqrt_qm_le_y0⟩ ⟨sqrt_qm_pos, sqrt_qm_le_y0⟩ hy').trans
    Pfun_sqrt_qm_neg.le

/-- `0 ≤ P` on `[√q₊, ∞)`. -/
lemma Pfun_nonneg {y : ℝ} (hy : Real.sqrt qp ≤ y) : 0 ≤ Pfun y := by
  rcases le_or_gt y y0 with h | h
  · exact Pfun_sqrt_qp_pos.le.trans (Pfun_monotoneOn ⟨sqrt_qp_pos, sqrt_qp_le_y0⟩ ⟨sqrt_qp_pos.trans_le hy, h⟩ hy)
  · rcases le_or_gt y 1 with h1 | h1
    · have hy0 : y0 ≤ 1 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
      exact Pfun_one_pos.le.trans (Pfun_antitoneOn (show y ∈ Ici y0 from h.le) (show (1:ℝ) ∈ Ici y0 from hy0) h1)
    · exact (Pfun_pos_of_one_le h1.le).le

/-- `Φ` is nonincreasing on `(0, √q₋]`. -/
lemma Φ_antitoneOn : AntitoneOn Φ (Ioc 0 (Real.sqrt qm)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _) ?_ ?_ ?_
  · intro y hy; exact (hasDerivAt_Φ hy.1).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioc] at hy
    exact (hasDerivAt_Φ hy.1).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ioc] at hy
    rw [(hasDerivAt_Φ hy.1).deriv]
    linarith [Pfun_nonpos hy.1 hy.2.le]

/-- `Φ` is nondecreasing on `[√q₊, ∞)`. -/
lemma Φ_monotoneOn : MonotoneOn Φ (Ici (Real.sqrt qp)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
  · intro y hy; exact (hasDerivAt_Φ (sqrt_qp_pos.trans_le hy)).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    exact (hasDerivAt_Φ (sqrt_qp_pos.trans hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    rw [(hasDerivAt_Φ (sqrt_qp_pos.trans hy)).deriv]
    linarith [Pfun_nonneg hy.le]

/-- `V` is nonincreasing on `(0, q₋]`. -/
lemma Vfield_antitoneOn : AntitoneOn Vfield (Ioc 0 qm) := by
  intro x hx y hy hxy
  rw [Vfield_eq_Φ hx.1, Vfield_eq_Φ hy.1]
  exact Φ_antitoneOn ⟨Real.sqrt_pos.mpr hx.1, Real.sqrt_le_sqrt hx.2⟩
    ⟨Real.sqrt_pos.mpr hy.1, Real.sqrt_le_sqrt hy.2⟩ (Real.sqrt_le_sqrt hxy)

/-- `V` is nondecreasing on `[q₊, ∞)`. -/
lemma Vfield_monotoneOn : MonotoneOn Vfield (Ici qp) := by
  intro x hx y hy hxy
  have hqp : (0 : ℝ) < qp := by norm_num
  rw [Vfield_eq_Φ (hqp.trans_le hx), Vfield_eq_Φ (hqp.trans_le hy)]
  exact Φ_monotoneOn (Real.sqrt_le_sqrt hx) (Real.sqrt_le_sqrt hy) (Real.sqrt_le_sqrt hxy)

end Apery

end

-- ===== module Apery.ArcsineAtoms
section

/-!
# The arcsine atoms: factorisation and the potential formula (A.1)

For `w = e^{iθ}` and `y(θ) = m + r cos θ`, one has
`z - y(θ) = -(r/(2w)) (w - q₁)(w - q₂)` where `q₁ + q₂ = 2ζ`, `q₁ q₂ = 1`, `ζ = (z - m)/r`.
Hence `∫₀^{2π} log ‖z - y(θ)‖ dθ = 2π (log (r/2) + log⁺ ‖q₁‖ + log⁺ ‖q₂‖)` by Mathlib's
circle-average identity, which gives the closed form `Uω` of (A.1) for real `z`.
-/

open MeasureTheory Set Real intervalIntegral Filter Topology

namespace Apery

/-- The arcsine curve `θ ↦ m + r cos θ` (as a complex number). -/
noncomputable def arcCurve (m r : ℝ) (θ : ℝ) : ℂ := ((m + r * Real.cos θ : ℝ) : ℂ)

lemma continuous_arcCurve (m r : ℝ) : Continuous (arcCurve m r) := by
  unfold arcCurve; fun_prop

lemma norm_arcCurve_le (m r θ : ℝ) : ‖arcCurve m r θ‖ ≤ |m| + |r| := by
  unfold arcCurve
  rw [Complex.norm_real, Real.norm_eq_abs]
  calc |m + r * Real.cos θ| ≤ |m| + |r * Real.cos θ| := abs_add_le _ _
    _ ≤ |m| + |r| := by
      rw [abs_mul]
      have := Real.abs_cos_le_one θ
      nlinarith [abs_nonneg r]

/-- The factorisation of `z - y(θ)`. -/
lemma sub_arcCurve_eq {z : ℂ} {m r : ℝ} (hr : r ≠ 0) (θ : ℝ) {sq : ℂ}
    (hsq : sq ^ 2 = ((z - m) / r) ^ 2 - 1) :
    z - arcCurve m r θ = -(r / (2 * circleMap 0 1 θ)) *
      ((circleMap 0 1 θ - ((z - m) / r + sq)) * (circleMap 0 1 θ - ((z - m) / r - sq))) := by
  have hw : circleMap 0 1 θ ≠ 0 := by
    intro h; have := norm_circleMap_zero_one θ; rw [h] at this; simp at this
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have e1 : (circleMap 0 1 θ - ((z - m) / r + sq)) * (circleMap 0 1 θ - ((z - m) / r - sq)) =
      circleMap 0 1 θ ^ 2 - 2 * ((z - m) / r) * circleMap 0 1 θ + 1 := by
    linear_combination (-1 : ℂ) * hsq
  rw [e1]
  simp only [arcCurve, Complex.ofReal_add, Complex.ofReal_mul]
  rw [cos_eq_half_add_inv]
  field_simp
  ring

lemma norm_sub_arcCurve {z : ℂ} {m r : ℝ} (hr : 0 < r) (θ : ℝ) {sq : ℂ}
    (hsq : sq ^ 2 = ((z - m) / r) ^ 2 - 1) :
    ‖z - arcCurve m r θ‖ = r / 2 * (‖circleMap 0 1 θ - ((z - m) / r + sq)‖ *
      ‖circleMap 0 1 θ - ((z - m) / r - sq)‖) := by
  rw [sub_arcCurve_eq hr.ne' θ hsq, norm_mul, norm_neg, norm_div, norm_mul, norm_mul,
    norm_circleMap_zero_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  simp

/-- The exceptional set is countable. -/
lemma arc_exceptional_countable (q₁ q₂ : ℂ) :
    ({θ : ℝ | circleMap 0 1 θ = q₁ ∨ circleMap 0 1 θ = q₂}).Countable := by
  have : {θ : ℝ | circleMap 0 1 θ = q₁ ∨ circleMap 0 1 θ = q₂} =
      circleMap 0 1 ⁻¹' {q₁} ∪ circleMap 0 1 ⁻¹' {q₂} := by
    ext θ; simp
  rw [this]
  exact (circleMap_preimage_countable 0 one_ne_zero q₁).union
    (circleMap_preimage_countable 0 one_ne_zero q₂)

lemma arc_log_ae {z : ℂ} {m r : ℝ} (hr : 0 < r) {sq : ℂ}
    (hsq : sq ^ 2 = ((z - m) / r) ^ 2 - 1) :
    ∀ᵐ θ ∂(volume : Measure ℝ), Real.log ‖z - arcCurve m r θ‖ =
      Real.log (r / 2) + Real.log ‖circleMap 0 1 θ - ((z - m) / r + sq)‖ +
        Real.log ‖circleMap 0 1 θ - ((z - m) / r - sq)‖ := by
  have h0 := (arc_exceptional_countable ((z - m) / r + sq) ((z - m) / r - sq)).measure_zero
    (volume : Measure ℝ)
  filter_upwards [compl_mem_ae_iff.mpr h0] with θ hθ
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hθ
  rw [norm_sub_arcCurve hr θ hsq, Real.log_mul (by positivity) (by
      apply mul_ne_zero <;> exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by tauto))),
    Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hθ.1))
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hθ.2)), add_assoc]

lemma arc_log_integrable {z : ℂ} {m r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun θ => Real.log ‖z - arcCurve m r θ‖) volume 0 (2 * π) := by
  set sq : ℂ := (((z - m) / r) ^ 2 - 1) ^ ((2 : ℕ) : ℂ)⁻¹ with hsq_def
  have hsq : sq ^ 2 = ((z - m) / r) ^ 2 - 1 := Complex.cpow_nat_inv_pow _ two_ne_zero
  have hg : IntervalIntegrable (fun θ => Real.log (r / 2) +
      Real.log ‖circleMap 0 1 θ - ((z - m) / r + sq)‖ +
        Real.log ‖circleMap 0 1 θ - ((z - m) / r - sq)‖) volume 0 (2 * π) :=
    (intervalIntegrable_const.add (circle_log_integrable 0 _ 1)).add (circle_log_integrable 0 _ 1)
  refine hg.congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [arc_log_ae hr hsq] with θ hθ
  exact hθ.symm

/-- The arcsine potential at a complex point: `∫₀^{2π} log ‖z - y(θ)‖ dθ`. -/
lemma arc_log_integral {z : ℂ} {m r : ℝ} (hr : 0 < r) {sq : ℂ}
    (hsq : sq ^ 2 = ((z - m) / r) ^ 2 - 1) :
    ∫ θ in (0:ℝ)..2 * π, Real.log ‖z - arcCurve m r θ‖ =
      2 * π * (Real.log (r / 2) + log⁺ ‖(z - m) / r + sq‖ + log⁺ ‖(z - m) / r - sq‖) := by
  rw [intervalIntegral.integral_congr_ae (g := fun θ => Real.log (r / 2) +
      Real.log ‖circleMap 0 1 θ - ((z - m) / r + sq)‖ +
        Real.log ‖circleMap 0 1 θ - ((z - m) / r - sq)‖) (by
      filter_upwards [arc_log_ae hr hsq] with θ hθ _
      exact hθ)]
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add (circle_log_integrable 0 _ 1))
    (circle_log_integrable 0 _ 1), intervalIntegral.integral_add intervalIntegrable_const
    (circle_log_integrable 0 _ 1), intervalIntegral.integral_const, circle_log_integral_zero_one,
    circle_log_integral_zero_one]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- A uniform bound for `∫₀^{2π} |log ‖z - y(θ)‖| dθ`. -/
lemma arc_abs_log_integral_le {z : ℂ} {m r : ℝ} (hr : 0 < r) {sq : ℂ}
    (hsq : sq ^ 2 = ((z - m) / r) ^ 2 - 1) :
    ∫ θ in (0:ℝ)..2 * π, |Real.log ‖z - arcCurve m r θ‖| ≤
      2 * π * |Real.log (r / 2)| + 4 * π * Real.log (1 + ‖(z - m) / r + sq‖) +
        4 * π * Real.log (1 + ‖(z - m) / r - sq‖) := by
  rw [intervalIntegral.integral_congr_ae (g := fun θ => |Real.log (r / 2) +
      Real.log ‖circleMap 0 1 θ - ((z - m) / r + sq)‖ +
        Real.log ‖circleMap 0 1 θ - ((z - m) / r - sq)‖|) (by
      filter_upwards [arc_log_ae hr hsq] with θ hθ _
      rw [hθ])]
  have h1 := abs_log_circle_integral_le ((z - m) / r + sq)
  have h2 := abs_log_circle_integral_le ((z - m) / r - sq)
  have hi1 := (circle_log_integrable 0 ((z - m) / r + sq) 1).abs
  have hi2 := (circle_log_integrable 0 ((z - m) / r - sq) 1).abs
  have hmono : (∫ θ in (0:ℝ)..2 * π, |Real.log (r / 2) +
      Real.log ‖circleMap 0 1 θ - ((z - m) / r + sq)‖ +
        Real.log ‖circleMap 0 1 θ - ((z - m) / r - sq)‖|) ≤
      ∫ θ in (0:ℝ)..2 * π, (|Real.log (r / 2)| +
        |Real.log ‖circleMap 0 1 θ - ((z - m) / r + sq)‖| +
        |Real.log ‖circleMap 0 1 θ - ((z - m) / r - sq)‖|) := by
    apply integral_mono_on (by positivity)
    · exact ((intervalIntegrable_const.add (circle_log_integrable 0 _ 1)).add
        (circle_log_integrable 0 _ 1)).abs
    · exact (intervalIntegrable_const.add hi1).add hi2
    intro θ _
    exact abs_add_three _ _ _
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add hi1) hi2,
    intervalIntegral.integral_add intervalIntegrable_const hi1, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hmono
  linarith

end Apery

end

-- ===== module Apery.ArcsinePotential
section

/-!
# The arcsine potential (A.1) and its modulus of continuity

* `arc_potential_real` : for real `t`, `∫₀^{2π} log ‖t - y(θ)‖ dθ = 2π Uω a b t`;
* `Gpot_sub_le` : the Hölder-`1/2` estimate for `log⁺ ‖ζ + s‖ + log⁺ ‖ζ - s‖` used for the circle
  regularisation error.
-/

open MeasureTheory Set Real intervalIntegral Filter Topology

namespace Apery

/-- A square root of `ζ² - 1` for real `ζ`. -/
noncomputable def sqR (ζ : ℝ) : ℂ :=
  if 1 ≤ ζ ^ 2 then ((Real.sqrt (ζ ^ 2 - 1) : ℝ) : ℂ) else ((Real.sqrt (1 - ζ ^ 2) : ℝ) : ℂ) * Complex.I

lemma sqR_sq (ζ : ℝ) : sqR ζ ^ 2 = (ζ : ℂ) ^ 2 - 1 := by
  unfold sqR
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring

/-- The value `log⁺ ‖ζ + s‖ + log⁺ ‖ζ - s‖` for real `ζ`. -/
lemma posLog_sum_real (ζ : ℝ) :
    log⁺ ‖(ζ : ℂ) + sqR ζ‖ + log⁺ ‖(ζ : ℂ) - sqR ζ‖ =
      if 1 ≤ |ζ| then Real.log (|ζ| + Real.sqrt (ζ ^ 2 - 1)) else 0 := by
  unfold sqR
  by_cases h : 1 ≤ ζ ^ 2
  · rw [if_pos h]
    have h1 : 1 ≤ |ζ| := by nlinarith [abs_nonneg ζ, sq_abs ζ]
    rw [if_pos h1]
    have hs0 : 0 ≤ Real.sqrt (ζ ^ 2 - 1) := Real.sqrt_nonneg _
    have hs2 : Real.sqrt (ζ ^ 2 - 1) ^ 2 = ζ ^ 2 - 1 := Real.sq_sqrt (by linarith)
    rw [← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_or_gt 0 ζ with hζ | hζ
    · rw [abs_of_nonneg hζ] at h1 ⊢
      set s := Real.sqrt (ζ ^ 2 - 1) with hs
      have h2 : s ≤ ζ := Real.sqrt_le_iff.mpr ⟨hζ, by nlinarith⟩
      have h3 : 0 < ζ - s := by
        refine sub_pos.mpr (lt_of_le_of_ne h2 fun h => ?_)
        rw [h] at hs2; linarith
      have h4 : ζ - 1 ≤ s := (Real.le_sqrt (by linarith) (by nlinarith)).mpr (by nlinarith)
      have hA : 0 < ζ + s := by linarith
      rw [abs_of_pos hA, abs_of_pos h3, posLog_eq_log (by rw [abs_of_pos hA]; linarith),
        (posLog_eq_zero_iff _).mpr (by rw [abs_of_pos h3]; linarith), add_zero]
    · rw [abs_of_neg hζ] at h1 ⊢
      set s := Real.sqrt (ζ ^ 2 - 1) with hs
      have h2 : s ≤ -ζ := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      have hA' : -1 - ζ ≤ s := (Real.le_sqrt (by linarith) (by nlinarith)).mpr (by nlinarith)
      have hA : ζ + s ≤ 0 := by linarith
      have hB : ζ - s < 0 := by linarith
      have hB1 : 1 ≤ -(ζ - s) := by linarith
      rw [abs_of_nonpos hA, abs_of_neg hB,
        (posLog_eq_zero_iff _).mpr (by rw [abs_of_nonneg (by linarith)]; linarith),
        posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hB1), zero_add]
      ring_nf
  · rw [if_neg h]
    have h1 : ¬ 1 ≤ |ζ| := by
      intro h1; apply h; nlinarith [abs_nonneg ζ, sq_abs ζ]
    rw [if_neg h1]
    have hs2 : Real.sqrt (1 - ζ ^ 2) ^ 2 = 1 - ζ ^ 2 := Real.sq_sqrt (by linarith)
    have e1 : (ζ : ℂ) + ((Real.sqrt (1 - ζ ^ 2) : ℝ) : ℂ) * Complex.I =
        (ζ : ℝ) + ((Real.sqrt (1 - ζ ^ 2) : ℝ) : ℂ) * Complex.I := rfl
    have e2 : (ζ : ℂ) - ((Real.sqrt (1 - ζ ^ 2) : ℝ) : ℂ) * Complex.I =
        (ζ : ℝ) + ((-Real.sqrt (1 - ζ ^ 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e1, e2, Complex.norm_add_mul_I, Complex.norm_add_mul_I, neg_sq, hs2,
      show ζ ^ 2 + (1 - ζ ^ 2) = 1 by ring, Real.sqrt_one]
    simp

/-- The closed form `Uω` in terms of `ζ = (t - m)/r`. -/
lemma Uω_eq_log_add {a b t : ℝ} (hab : a < b) :
    Uω a b t = Real.log ((b - a) / 4) +
      (if 1 ≤ |(t - (a + b) / 2) / ((b - a) / 2)| then
        Real.log (|(t - (a + b) / 2) / ((b - a) / 2)| +
          Real.sqrt (((t - (a + b) / 2) / ((b - a) / 2)) ^ 2 - 1)) else 0) := by
  set r := (b - a) / 2 with hr
  set m := (a + b) / 2 with hm
  have hr0 : 0 < r := by rw [hr]; linarith
  have hζ : |(t - m) / r| = |t - m| / r := by rw [abs_div, abs_of_pos hr0]
  by_cases h : a ≤ t ∧ t ≤ b
  · rw [Uω_of_mem h.1 h.2]
    have h1 : |t - m| ≤ r := by rw [abs_le]; constructor <;> linarith
    have h2 : |(t - m) / r| ≤ 1 := by rw [hζ, div_le_one hr0]; exact h1
    split_ifs with h3
    · have h4 : |(t - m) / r| = 1 := le_antisymm h2 h3
      rw [← sq_abs ((t - m) / r), h4, one_pow, sub_self, Real.sqrt_zero, add_zero, Real.log_one,
        add_zero]
    · ring
  · have h1 : 1 < |(t - m) / r| := by
      rw [hζ, one_lt_div hr0, lt_abs]
      rcases not_and_or.mp h with h | h
      · right; linarith [not_le.mp h]
      · left; linarith [not_le.mp h]
    rw [if_pos h1.le]
    unfold Uω
    rw [if_neg h]
    have hpos : 0 < |t - m| / r + Real.sqrt (((t - m) / r) ^ 2 - 1) := by
      have := Real.sqrt_nonneg (((t - m) / r) ^ 2 - 1)
      rw [hζ] at h1; linarith
    rw [hζ, ← Real.log_mul (by positivity) hpos.ne']
    congr 1
    have e : (t - a) * (t - b) = r ^ 2 * (((t - m) / r) ^ 2 - 1) := by
      have hba : b - a ≠ 0 := by linarith
      rw [hr, hm]; field_simp; ring
    rw [e, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le]
    rw [show (b - a) / 4 = r / 2 by rw [hr]; ring, ← hm]
    field_simp

/-- **(A.1)**: the arcsine potential at a real point. -/
lemma arc_potential_real {a b : ℝ} (hab : a < b) (t : ℝ) :
    ∫ θ in (0:ℝ)..2 * π, Real.log ‖(t : ℂ) - arcCurve ((a + b) / 2) ((b - a) / 2) θ‖ =
      2 * π * Uω a b t := by
  have hr0 : 0 < (b - a) / 2 := by linarith
  have hsq : sqR ((t - (a + b) / 2) / ((b - a) / 2)) ^ 2 =
      (((t : ℂ) - ((a + b) / 2 : ℝ)) / ((b - a) / 2 : ℝ)) ^ 2 - 1 := by
    rw [sqR_sq]; push_cast; ring
  rw [arc_log_integral hr0 hsq, Uω_eq_log_add hab]
  congr 1
  have e : ((t : ℂ) - ((a + b) / 2 : ℝ)) / ((b - a) / 2 : ℝ) =
      (((t - (a + b) / 2) / ((b - a) / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [e, add_assoc, posLog_sum_real, show (b - a) / 2 / 2 = (b - a) / 4 by ring]

/-! ### Hölder continuity of the potential -/

lemma norm_mul_roots {ζ sq : ℂ} (hsq : sq ^ 2 = ζ ^ 2 - 1) : ‖ζ + sq‖ * ‖ζ - sq‖ = 1 := by
  rw [← norm_mul, show (ζ + sq) * (ζ - sq) = ζ ^ 2 - sq ^ 2 by ring, hsq]; simp

/-- `log⁺ ‖ζ + s‖ + log⁺ ‖ζ - s‖ = log (max ‖ζ + s‖ ‖ζ - s‖)`. -/
lemma posLog_sum_eq_log_max {ζ sq : ℂ} (hsq : sq ^ 2 = ζ ^ 2 - 1) :
    log⁺ ‖ζ + sq‖ + log⁺ ‖ζ - sq‖ = Real.log (max ‖ζ + sq‖ ‖ζ - sq‖) := by
  have h := norm_mul_roots hsq
  have h1 := norm_nonneg (ζ + sq)
  have h2 := norm_nonneg (ζ - sq)
  rcases le_total 1 ‖ζ + sq‖ with hle | hle
  · have h3 : ‖ζ - sq‖ ≤ 1 := by nlinarith
    rw [max_eq_left (h3.trans hle), posLog_eq_log (x := ‖ζ + sq‖) (by rw [abs_of_nonneg h1]; exact hle),
      (posLog_eq_zero_iff ‖ζ - sq‖).mpr (by rw [abs_of_nonneg h2]; exact h3), add_zero]
  · have h3 : 1 ≤ ‖ζ - sq‖ := by
      by_contra hc; rw [not_le] at hc; nlinarith
    rw [max_eq_right (hle.trans h3), posLog_eq_log (x := ‖ζ - sq‖) (by rw [abs_of_nonneg h2]; exact h3),
      (posLog_eq_zero_iff ‖ζ + sq‖).mpr (by rw [abs_of_nonneg h1]; exact hle), zero_add]

lemma one_le_max_roots {ζ sq : ℂ} (hsq : sq ^ 2 = ζ ^ 2 - 1) : 1 ≤ max ‖ζ + sq‖ ‖ζ - sq‖ := by
  have h := norm_mul_roots hsq
  have h1 := norm_nonneg (ζ + sq)
  have h2 := norm_nonneg (ζ - sq)
  by_contra hc
  rw [not_le, max_lt_iff] at hc
  nlinarith

lemma log_sub_log_le_of_one_le {M M' : ℝ} (hM : 1 ≤ M) (hM' : 1 ≤ M') :
    Real.log M - Real.log M' ≤ |M - M'| := by
  rcases le_total M' M with h | h
  · rw [abs_of_nonneg (by linarith), ← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show 0 < M / M' by positivity)
    have h2 : M / M' - 1 = (M - M') / M' := by field_simp
    have h3 : (M - M') / M' ≤ M - M' := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  · have := Real.log_le_log (by linarith) h
    linarith [abs_nonneg (M - M')]

lemma abs_log_max_sub_le {M M' : ℝ} (hM : 1 ≤ M) (hM' : 1 ≤ M') :
    |Real.log M - Real.log M'| ≤ |M - M'| := by
  rw [abs_le]
  constructor
  · have := log_sub_log_le_of_one_le hM' hM; rw [abs_sub_comm] at this; linarith
  · exact log_sub_log_le_of_one_le hM hM'

lemma max_roots_sub_le_aux (ζ ζ' s s' : ℂ) :
    |max ‖ζ + s‖ ‖ζ - s‖ - max ‖ζ' + s'‖ ‖ζ' - s'‖| ≤ ‖ζ - ζ'‖ + ‖s - s'‖ := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · calc |‖ζ + s‖ - ‖ζ' + s'‖| ≤ ‖(ζ + s) - (ζ' + s')‖ := abs_norm_sub_norm_le _ _
      _ = ‖(ζ - ζ') + (s - s')‖ := by ring_nf
      _ ≤ ‖ζ - ζ'‖ + ‖s - s'‖ := norm_add_le _ _
  · calc |‖ζ - s‖ - ‖ζ' - s'‖| ≤ ‖(ζ - s) - (ζ' - s')‖ := abs_norm_sub_norm_le _ _
      _ = ‖(ζ - ζ') - (s - s')‖ := by ring_nf
      _ ≤ ‖ζ - ζ'‖ + ‖s - s'‖ := norm_sub_le _ _

lemma max_roots_sub_le (ζ ζ' s s' : ℂ) :
    |max ‖ζ + s‖ ‖ζ - s‖ - max ‖ζ' + s'‖ ‖ζ' - s'‖| ≤ ‖ζ - ζ'‖ + min ‖s - s'‖ ‖s + s'‖ := by
  rcases le_total ‖s - s'‖ ‖s + s'‖ with h | h
  · rw [min_eq_left h]; exact max_roots_sub_le_aux ζ ζ' s s'
  · rw [min_eq_right h]
    have := max_roots_sub_le_aux ζ ζ' s (-s')
    rw [sub_neg_eq_add, sub_neg_eq_add, max_comm ‖ζ' + -s'‖, show ζ' + -s' = ζ' - s' by ring] at this
    exact this

lemma min_roots_le_sqrt (s s' : ℂ) : min ‖s - s'‖ ‖s + s'‖ ≤ Real.sqrt ‖s ^ 2 - s' ^ 2‖ := by
  rw [Real.le_sqrt (le_min (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)]
  have e : s ^ 2 - s' ^ 2 = (s - s') * (s + s') := by ring
  rw [e, norm_mul, sq]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg _)

/-- The Hölder-`1/2` estimate for `G(ζ) = log⁺ ‖ζ + s‖ + log⁺ ‖ζ - s‖`. -/
lemma Gpot_sub_le {ζ ζ' s s' : ℂ} (hs : s ^ 2 = ζ ^ 2 - 1) (hs' : s' ^ 2 = ζ' ^ 2 - 1) :
    (log⁺ ‖ζ + s‖ + log⁺ ‖ζ - s‖) - (log⁺ ‖ζ' + s'‖ + log⁺ ‖ζ' - s'‖) ≤
      ‖ζ - ζ'‖ + Real.sqrt (‖ζ - ζ'‖ * ‖ζ + ζ'‖) := by
  rw [posLog_sum_eq_log_max hs, posLog_sum_eq_log_max hs']
  have h1 := abs_log_max_sub_le (one_le_max_roots hs) (one_le_max_roots hs')
  have h2 := max_roots_sub_le ζ ζ' s s'
  have h3 := min_roots_le_sqrt s s'
  rw [hs, hs', show ζ ^ 2 - 1 - (ζ' ^ 2 - 1) = (ζ - ζ') * (ζ + ζ') by ring, norm_mul] at h3
  linarith [le_abs_self (Real.log (max ‖ζ + s‖ ‖ζ - s‖) - Real.log (max ‖ζ' + s'‖ ‖ζ' - s'‖))]

end Apery

end

-- ===== module Apery.EnergyAtoms
section

/-!
# The atoms of the configuration energy

For a configuration `t : Fin h → ℝ` and a radius `ε > 0`, the atoms are the circles of radius
`ε` around the `t i` (weights `1/K`) and the sixteen arcsine curves (weights `-c_j`).
This file verifies the hypotheses of `energy_log_nonpos` for these atoms.
-/

open MeasureTheory Set Real intervalIntegral Filter Topology

namespace Apery

/-- Reindexing `∑_{j ∈ Icc 1 m} f j = ∑_{j < m} f (j + 1)`. -/
lemma sum_Icc_eq_sum_range' (m : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ j ∈ Finset.range m, f (j + 1) := by
  have e1 : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [e1, Finset.sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm]

/-- Midpoints and half-lengths of the intervals of Table 1. -/
noncomputable def mρ (j : ℕ) : ℝ := (aρ j + bρ j) / 2
noncomputable def rρ (j : ℕ) : ℝ := (bρ j - aρ j) / 2

lemma rρ_pos (j : Fin 16) : 0 < rρ (j + 1) := by
  have := aρ_lt_bρ (j + 1) (by simp only [Finset.mem_Icc]; omega)
  unfold rρ; linarith

lemma rρ_ge (j : Fin 16) : 1 / 450 ≤ rρ (j + 1) := by
  unfold rρ; fin_cases j <;> norm_num [aρ, bρ, table1]

lemma mρ_bounds (j : Fin 16) : 0 < mρ (j + 1) ∧ mρ (j + 1) < 2 := by
  unfold mρ; fin_cases j <;> norm_num [aρ, bρ, table1]

lemma rρ_le (j : Fin 16) : rρ (j + 1) ≤ 1 := by
  unfold rρ; fin_cases j <;> norm_num [aρ, bρ, table1]

/-- The index type of the atoms. -/
abbrev Idx (h : ℕ) := Fin h ⊕ Fin 16

/-- The weights. -/
noncomputable def atomS (h : ℕ) (K : ℝ) : Idx h → ℝ
  | Sum.inl _ => 1 / K
  | Sum.inr j => -cρ (j + 1)

/-- The curves. -/
noncomputable def atomγ {h : ℕ} (t : Fin h → ℝ) (ε : ℝ) : Idx h → ℝ → ℂ
  | Sum.inl i => circleMap (t i) ε
  | Sum.inr j => arcCurve (mρ (j + 1)) (rρ (j + 1))

lemma continuous_atomγ {h : ℕ} (t : Fin h → ℝ) (ε : ℝ) (k : Idx h) : Continuous (atomγ t ε k) := by
  cases k with
  | inl i => exact continuous_circleMap _ _
  | inr j => exact continuous_arcCurve _ _

lemma norm_atomγ_le {h : ℕ} (t : Fin h → ℝ) (ε : ℝ) (k : Idx h) (θ : ℝ) :
    ‖atomγ t ε k θ‖ ≤ (∑ i, |t i|) + |ε| + 3 := by
  cases k with
  | inl i =>
    simp only [atomγ, circleMap]
    calc ‖(t i : ℂ) + ε * Complex.exp (θ * Complex.I)‖
        ≤ ‖(t i : ℂ)‖ + ‖(ε : ℂ) * Complex.exp (θ * Complex.I)‖ := norm_add_le _ _
      _ = |t i| + |ε| := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (∑ i, |t i|) + |ε| + 3 := by
          have : |t i| ≤ ∑ i, |t i| := Finset.single_le_sum (fun i _ => abs_nonneg (t i))
            (Finset.mem_univ i)
          linarith
  | inr j =>
    simp only [atomγ]
    refine (norm_arcCurve_le _ _ _).trans ?_
    have h1 := mρ_bounds j
    have h2 := rρ_pos j
    have h3 := rρ_le j
    rw [abs_of_pos h1.1, abs_of_pos h2]
    have : 0 ≤ ∑ i, |t i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith [abs_nonneg ε]

/-- Zero total mass when `h = 37 n` and `K = 40 n`. -/
lemma atomS_mass (n : ℕ) (hn : 0 < n) : ∑ k, atomS (37 * n) (Kr n) k = 0 := by
  rw [Fintype.sum_sum_type]
  simp only [atomS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_neg_distrib]
  have h1 : ∑ j : Fin 16, cρ (j + 1) = lam := by
    rw [← Sρ_sixteen, Sρ, sum_Icc_eq_sum_range', Fin.sum_univ_eq_sum_range (fun j => cρ (j + 1))]
  rw [h1]
  simp only [Kr, lam]
  push_cast
  field_simp
  ring

/-! ### Pointwise integrability and bounds for the atoms -/

/-- `∫₀^{2π} |log ‖z - circleMap c ε φ‖| ≤ 2π |log ε| + 4π log (1 + ‖(z - c)/ε‖)`. -/
lemma circle_point_abs_log_le (z c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∫ φ in (0:ℝ)..2 * π, |Real.log ‖z - circleMap c ε φ‖| ≤
      2 * π * |Real.log ε| + 4 * π * Real.log (1 + ‖(z - c) / ε‖) := by
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hfac : ∀ φ, ‖z - circleMap c ε φ‖ = ε * ‖circleMap 0 1 φ - (z - c) / ε‖ := by
    intro φ
    have e : z - circleMap c ε φ = -((ε : ℂ) * (circleMap 0 1 φ - (z - c) / ε)) := by
      simp only [circleMap, Complex.ofReal_one, one_mul, zero_add]; field_simp; ring
    rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  have hpt : ∀ φ, |Real.log ‖z - circleMap c ε φ‖| ≤
      |Real.log ε| + |Real.log ‖circleMap 0 1 φ - (z - c) / ε‖| := by
    intro φ
    rw [hfac]
    by_cases h0 : ‖circleMap 0 1 φ - (z - c) / ε‖ = 0
    · rw [h0, mul_zero, Real.log_zero, abs_zero]; positivity
    · rw [Real.log_mul hε.ne' h0]; exact abs_add_le _ _
  have hi : IntervalIntegrable (fun φ => |Real.log ‖z - circleMap c ε φ‖|) volume 0 (2 * π) := by
    have := (circle_log_integrable c z ε).abs
    refine this.congr ?_
    intro φ _; simp only [norm_sub_rev]
  calc ∫ φ in (0:ℝ)..2 * π, |Real.log ‖z - circleMap c ε φ‖|
      ≤ ∫ φ in (0:ℝ)..2 * π, (|Real.log ε| + |Real.log ‖circleMap 0 1 φ - (z - c) / ε‖|) :=
        integral_mono_on (by positivity) hi
          (intervalIntegrable_const.add (circle_log_integrable 0 _ 1).abs) (fun φ _ => hpt φ)
    _ = 2 * π * |Real.log ε| + ∫ φ in (0:ℝ)..2 * π, |Real.log ‖circleMap 0 1 φ - (z - c) / ε‖| := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (circle_log_integrable 0 _ 1).abs,
          intervalIntegral.integral_const]
        simp
    _ ≤ _ := by linarith [abs_log_circle_integral_le ((z - c) / ε)]

/-- Integrability of `φ ↦ log ‖z - atomγ k φ‖`. -/
lemma atom_point_integrable {h : ℕ} (t : Fin h → ℝ) {ε : ℝ} (hε : 0 < ε) (k : Idx h) (z : ℂ) :
    IntervalIntegrable (fun φ => Real.log ‖z - atomγ t ε k φ‖) volume 0 (2 * π) := by
  cases k with
  | inl i =>
    have := circle_log_integrable (t i) z ε
    refine this.congr ?_
    intro φ _; simp only [atomγ, norm_sub_rev]
  | inr j => exact arc_log_integrable (rρ_pos j)

lemma norm_root_le {ζ sq : ℂ} (hsq : sq ^ 2 = ζ ^ 2 - 1) : ‖sq‖ ≤ ‖ζ‖ + 1 := by
  have h1 : ‖sq‖ ^ 2 = ‖ζ ^ 2 - 1‖ := by rw [← norm_pow, hsq]
  have h2 : ‖ζ ^ 2 - 1‖ ≤ ‖ζ‖ ^ 2 + 1 := by
    calc ‖ζ ^ 2 - 1‖ ≤ ‖ζ ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖ζ‖ ^ 2 + 1 := by rw [norm_pow, norm_one]
  nlinarith [norm_nonneg sq, norm_nonneg ζ]

/-- A uniform bound for `∫₀^{2π} |log ‖z - atomγ k φ‖| dφ` over `‖z‖ ≤ R`. -/
lemma atom_point_abs_log_le {h : ℕ} (t : Fin h → ℝ) {ε : ℝ} (hε : 0 < ε) (k : Idx h) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ C, ∀ z : ℂ, ‖z‖ ≤ R → ∫ φ in (0:ℝ)..2 * π, |Real.log ‖z - atomγ t ε k φ‖| ≤ C := by
  cases k with
  | inl i =>
    refine ⟨2 * π * |Real.log ε| + 4 * π * ((R + |t i|) / ε), fun z hz => ?_⟩
    refine (circle_point_abs_log_le z (t i) hε).trans ?_
    have h1 : Real.log (1 + ‖(z - t i) / ε‖) ≤ ‖(z - t i) / ε‖ := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖(z - t i) / ε‖ by positivity)
      linarith
    have h2 : ‖(z - t i) / ε‖ ≤ (R + |t i|) / ε := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      apply div_le_div_of_nonneg_right _ hε.le
      calc ‖z - t i‖ ≤ ‖z‖ + ‖(t i : ℂ)‖ := norm_sub_le _ _
        _ ≤ R + |t i| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    nlinarith [Real.pi_pos]
  | inr j =>
    set m := mρ (j + 1)
    set r := rρ (j + 1)
    have hr := rρ_pos j
    refine ⟨2 * π * |Real.log (r / 2)| + 8 * π * (2 * ((R + |m|) / r) + 1), fun z hz => ?_⟩
    set sq : ℂ := (((z - m) / r) ^ 2 - 1) ^ ((2 : ℕ) : ℂ)⁻¹ with hsq_def
    have hsq : sq ^ 2 = ((z - m) / r) ^ 2 - 1 := Complex.cpow_nat_inv_pow _ two_ne_zero
    refine (arc_abs_log_integral_le hr hsq).trans ?_
    have hζ : ‖(z - m) / r‖ ≤ (R + |m|) / r := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      apply div_le_div_of_nonneg_right _ hr.le
      calc ‖z - m‖ ≤ ‖z‖ + ‖(m : ℂ)‖ := norm_sub_le _ _
        _ ≤ R + |m| := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    have hs := norm_root_le hsq
    have hq1 : Real.log (1 + ‖(z - m) / r + sq‖) ≤ 2 * ((R + |m|) / r) + 1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖(z - m) / r + sq‖ by positivity)
      have := norm_add_le ((z - m) / r) sq
      linarith
    have hq2 : Real.log (1 + ‖(z - m) / r - sq‖) ≤ 2 * ((R + |m|) / r) + 1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖(z - m) / r - sq‖ by positivity)
      have := norm_sub_le ((z - m) / r) sq
      linarith
    nlinarith [Real.pi_pos]

/-! ### The hypotheses of `energy_log_nonpos` -/

lemma measurable_atom_kernel {h : ℕ} (t : Fin h → ℝ) (ε : ℝ) (k l : Idx h) :
    Measurable fun p : ℝ × ℝ => Real.log ‖atomγ t ε k p.1 - atomγ t ε l p.2‖ := by
  apply Real.measurable_log.comp
  exact (continuous_norm.comp (((continuous_atomγ t ε k).comp continuous_fst).sub
    ((continuous_atomγ t ε l).comp continuous_snd))).measurable

/-- Torus integrability of the logarithmic kernel for each pair of atoms. -/
lemma atom_pair_integrable {h : ℕ} (t : Fin h → ℝ) {ε : ℝ} (hε : 0 < ε) (k l : Idx h) :
    Integrable (fun p : ℝ × ℝ => Real.log ‖atomγ t ε k p.1 - atomγ t ε l p.2‖)
      (μcirc.prod μcirc) := by
  have hR0 : 0 ≤ (∑ i, |t i|) + |ε| + 3 := by
    have : 0 ≤ ∑ i, |t i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith [abs_nonneg ε]
  obtain ⟨C, hC⟩ := atom_point_abs_log_le t hε l hR0
  have hmeas := (measurable_atom_kernel t ε k l).aestronglyMeasurable (μ := μcirc.prod μcirc)
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards with θ
    have := atom_point_integrable t hε l (atomγ t ε k θ)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp this
  · refine Integrable.mono' (integrable_const C) hmeas.norm.integral_prod_right' ?_
    filter_upwards with θ
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have := hC (atomγ t ε k θ) (norm_atomγ_le t ε k θ)
    rw [intervalIntegral.integral_of_le (by positivity)] at this
    simpa [Real.norm_eq_abs] using this

/-- Point preimages under the atoms are countable. -/
lemma atom_preimage_countable {h : ℕ} (t : Fin h → ℝ) {ε : ℝ} (hε : 0 < ε) (l : Idx h) (c : ℂ) :
    {φ : ℝ | c = atomγ t ε l φ}.Countable := by
  cases l with
  | inl i =>
    refine (circleMap_preimage_countable (t i) hε.ne' c).mono ?_
    intro φ hφ
    simp only [Set.mem_ofPred_eq, atomγ] at hφ
    simp [hφ]
  | inr j =>
    refine (cos_preimage_countable ((c.re - mρ (j + 1)) / rρ (j + 1))).mono ?_
    intro φ hφ
    simp only [Set.mem_ofPred_eq, atomγ, arcCurve] at hφ
    have hr := rρ_pos j
    have : c.re = mρ (j + 1) + rρ (j + 1) * Real.cos φ := by
      rw [hφ, Complex.ofReal_re]
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [this]; field_simp; ring

/-- Almost every pair of parameters gives distinct points. -/
lemma atom_pair_ae_ne {h : ℕ} (t : Fin h → ℝ) {ε : ℝ} (hε : 0 < ε) (k l : Idx h) :
    ∀ᵐ p ∂(μcirc.prod μcirc), atomγ t ε k p.1 ≠ atomγ t ε l p.2 := by
  rw [ae_iff]
  simp only [not_not]
  have hS : MeasurableSet {p : ℝ × ℝ | atomγ t ε k p.1 = atomγ t ε l p.2} :=
    (isClosed_eq ((continuous_atomγ t ε k).comp continuous_fst)
      ((continuous_atomγ t ε l).comp continuous_snd)).measurableSet
  rw [Measure.prod_apply hS]
  have : ∀ θ, μcirc (Prod.mk θ ⁻¹' {p : ℝ × ℝ | atomγ t ε k p.1 = atomγ t ε l p.2}) = 0 := by
    intro θ
    have hc := (atom_preimage_countable t hε l (atomγ t ε k θ)).measure_zero (volume : Measure ℝ)
    refine le_antisymm ?_ bot_le
    calc μcirc (Prod.mk θ ⁻¹' {p : ℝ × ℝ | atomγ t ε k p.1 = atomγ t ε l p.2})
        ≤ volume (Prod.mk θ ⁻¹' {p : ℝ × ℝ | atomγ t ε k p.1 = atomγ t ε l p.2}) :=
          (Measure.le_iff'.mp Measure.restrict_le_self) _
      _ = volume {φ : ℝ | atomγ t ε k θ = atomγ t ε l φ} := rfl
      _ = 0 := hc
  simp only [this, lintegral_zero]

/-- Symmetry of the pair integrals of the logarithmic kernel. -/
lemma pairInt_log_symm {h : ℕ} (t : Fin h → ℝ) {ε : ℝ} (hε : 0 < ε) (k l : Idx h) :
    pairInt (atomγ t ε) (fun z w => Real.log ‖z - w‖) k l =
      pairInt (atomγ t ε) (fun z w => Real.log ‖z - w‖) l k := by
  rw [pairInt_eq_prod _ _ _ _ (atom_pair_integrable t hε k l),
    pairInt_eq_prod _ _ _ _ (atom_pair_integrable t hε l k), ← integral_prod_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]

/-- **Lemma 6.2 for the configuration atoms.** -/
theorem atom_energy_nonpos (n : ℕ) (hn : 0 < n) (t : Fin (37 * n) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    energy (atomS (37 * n) (Kr n)) (atomγ t ε) (fun z w => Real.log ‖z - w‖) ≤ 0 :=
  energy_log_nonpos (continuous_atomγ t ε) (norm_atomγ_le t ε) (atomS_mass n hn)
    (atom_pair_integrable t hε) (atom_pair_ae_ne t hε)

end Apery

end

-- ===== module Apery.EnergyBlocks
section

/-!
# The four blocks of the configuration energy

With `P k l = pairInt (atomγ t ε) (log ‖· - ·‖) k l`:

* (A) `P (inl i) (inl i) = (2π)² log ε`;
* (B) `(2π)² log |tᵢ - tᵢ'| ≤ P (inl i) (inl i')` for `tᵢ ≠ tᵢ'`;
* (C) `P (inl i) (inr j) ≤ (2π)² (Uω aⱼ bⱼ tᵢ + errⱼ(tᵢ))` (circle regularisation error);
* (D) `(2π)² log ((bⱼ' - aⱼ')/4) ≤ P (inr j) (inr j')`.
-/

open MeasureTheory Set Real intervalIntegral Filter Topology

namespace Apery

/-- The pair integrals of the logarithmic kernel for the configuration atoms. -/
noncomputable def Plog {h : ℕ} (t : Fin h → ℝ) (ε : ℝ) (k l : Idx h) : ℝ :=
  pairInt (atomγ t ε) (fun z w => Real.log ‖z - w‖) k l

lemma log_le_log_add_posLog {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    Real.log x ≤ Real.log ε + log⁺ (ε⁻¹ * x) := by
  have h1 : Real.log (ε⁻¹ * x) ≤ log⁺ (ε⁻¹ * x) := le_max_right _ _
  rw [Real.log_mul (inv_ne_zero hε.ne') hx.ne', Real.log_inv] at h1
  linarith

/-- The inner integrals are interval integrable in the outer variable. -/
lemma inner_intervalIntegrable {h : ℕ} (t : Fin h → ℝ) {ε : ℝ} (hε : 0 < ε) (k l : Idx h) :
    IntervalIntegrable (fun θ => ∫ φ in (0:ℝ)..2 * π, Real.log ‖atomγ t ε k θ - atomγ t ε l φ‖)
      volume 0 (2 * π) := by
  have := (atom_pair_integrable t hε k l).integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2 * π)]
  exact this

lemma norm_circleMap_sub_center' (c : ℝ) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    ‖(c : ℂ) - circleMap c ε θ‖ = ε := by
  rw [norm_sub_rev, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hε]

lemma circle_log_integral' (c a : ℂ) {R : ℝ} (hR : R ≠ 0) :
    ∫ θ in (0:ℝ)..2 * π, Real.log ‖a - circleMap c R θ‖ =
      2 * π * (Real.log R + log⁺ (R⁻¹ * ‖c - a‖)) := by
  rw [← circle_log_integral c a hR]
  apply integral_congr
  intro θ _
  simp only
  rw [norm_sub_rev]

/-- (A): the self-energy of a circle. -/
lemma block_A {h : ℕ} (t : Fin h → ℝ) {ε : ℝ} (hε : 0 < ε) (i : Fin h) :
    Plog t ε (Sum.inl i) (Sum.inl i) = (2 * π) ^ 2 * Real.log ε := by
  unfold Plog pairInt
  have hin : ∀ θ, (∫ φ in (0:ℝ)..2 * π,
      Real.log ‖atomγ t ε (Sum.inl i) θ - atomγ t ε (Sum.inl i) φ‖) = 2 * π * Real.log ε := by
    intro θ
    simp only [atomγ]
    rw [circle_log_integral' _ _ hε.ne', norm_circleMap_sub_center' _ hε, inv_mul_cancel₀ hε.ne',
      (posLog_eq_zero_iff _).mpr (by simp), add_zero]
  simp_rw [hin]
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- (B): the mutual energy of two circles dominates `log |tᵢ - tᵢ'|`. -/
lemma block_B {h : ℕ} (t : Fin h → ℝ) {ε : ℝ} (hε : 0 < ε) (i i' : Fin h) (hne : t i ≠ t i') :
    (2 * π) ^ 2 * Real.log |t i - t i'| ≤ Plog t ε (Sum.inl i) (Sum.inl i') := by
  unfold Plog pairInt
  have hin : ∀ θ, circleMap (t i) ε θ ≠ (t i' : ℂ) →
      2 * π * Real.log ‖circleMap (t i) ε θ - t i'‖ ≤
        ∫ φ in (0:ℝ)..2 * π, Real.log ‖atomγ t ε (Sum.inl i) θ - atomγ t ε (Sum.inl i') φ‖ := by
    intro θ hθ
    simp only [atomγ]
    rw [circle_log_integral' _ _ hε.ne', norm_sub_rev (t i' : ℂ)]
    have := log_le_log_add_posLog hε (norm_pos_iff.mpr (sub_ne_zero.mpr hθ))
    nlinarith [Real.pi_pos]
  have h1 : (∫ θ in (0:ℝ)..2 * π, 2 * π * Real.log ‖circleMap (t i) ε θ - t i'‖) ≤
      ∫ θ in (0:ℝ)..2 * π, ∫ φ in (0:ℝ)..2 * π,
        Real.log ‖atomγ t ε (Sum.inl i) θ - atomγ t ε (Sum.inl i') φ‖ := by
    refine intervalIntegral.integral_mono_ae (by positivity)
      ((circle_log_integrable _ _ _).const_mul _) (inner_intervalIntegrable t hε _ _) ?_
    have hc := (circleMap_preimage_countable (t i) hε.ne' (t i')).measure_zero (volume : Measure ℝ)
    filter_upwards [compl_mem_ae_iff.mpr hc] with θ hθ
    exact hin θ hθ
  have h2 : (∫ θ in (0:ℝ)..2 * π, 2 * π * Real.log ‖circleMap (t i) ε θ - t i'‖) =
      2 * π * (2 * π * (Real.log ε + log⁺ (ε⁻¹ * ‖(t i : ℂ) - t i'‖))) := by
    rw [intervalIntegral.integral_const_mul, circle_log_integral _ _ hε.ne']
  have h3 : Real.log |t i - t i'| ≤ Real.log ε + log⁺ (ε⁻¹ * ‖(t i : ℂ) - t i'‖) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact log_le_log_add_posLog hε (abs_pos.mpr (sub_ne_zero.mpr hne))
  nlinarith [Real.pi_pos]

/-- The regularisation error of the arcsine potential at a real point `t`. -/
noncomputable def errj (ε t m r : ℝ) : ℝ :=
  ε / r + Real.sqrt (ε / r * ((ε + 2 * |t - m|) / r))

lemma errj_nonneg {ε t m r : ℝ} (hε : 0 < ε) (hr : 0 < r) : 0 ≤ errj ε t m r := by
  unfold errj; positivity

/-- (C): circle–arcsine energy. -/
lemma block_C {h : ℕ} (t : Fin h → ℝ) {ε : ℝ} (hε : 0 < ε) (i : Fin h) (j : Fin 16) :
    Plog t ε (Sum.inl i) (Sum.inr j) ≤ (2 * π) ^ 2 *
      (Uω (aρ (j + 1)) (bρ (j + 1)) (t i) + errj ε (t i) (mρ (j + 1)) (rρ (j + 1))) := by
  unfold Plog pairInt
  have hr := rρ_pos j
  have hab : aρ (j + 1) < bρ (j + 1) := aρ_lt_bρ (j + 1) (by simp only [Finset.mem_Icc]; omega)
  have hm' : mρ (j + 1) = (aρ (j + 1) + bρ (j + 1)) / 2 := rfl
  have hr' : rρ (j + 1) = (bρ (j + 1) - aρ (j + 1)) / 2 := rfl
  set sq' : ℂ := ((((t i : ℂ) - mρ (j + 1)) / rρ (j + 1)) ^ 2 - 1) ^ ((2 : ℕ) : ℂ)⁻¹ with hsq'_def
  have hsq' : sq' ^ 2 = (((t i : ℂ) - mρ (j + 1)) / rρ (j + 1)) ^ 2 - 1 := Complex.cpow_nat_inv_pow _ two_ne_zero
  have hU : 2 * π * (Real.log (rρ (j + 1) / 2) + log⁺ ‖((t i : ℂ) - mρ (j + 1)) / rρ (j + 1) + sq'‖ +
      log⁺ ‖((t i : ℂ) - mρ (j + 1)) / rρ (j + 1) - sq'‖) = 2 * π * Uω (aρ (j + 1)) (bρ (j + 1)) (t i) := by
    rw [← arc_log_integral hr hsq', hm', hr', arc_potential_real hab (t i)]
  have hin : ∀ θ, (∫ φ in (0:ℝ)..2 * π,
      Real.log ‖atomγ t ε (Sum.inl i) θ - atomγ t ε (Sum.inr j) φ‖) ≤
      2 * π * (Uω (aρ (j + 1)) (bρ (j + 1)) (t i) + errj ε (t i) (mρ (j + 1)) (rρ (j + 1))) := by
    intro θ
    simp only [atomγ]
    set z := circleMap (t i) ε θ with hz
    set sq : ℂ := (((z - mρ (j + 1)) / rρ (j + 1)) ^ 2 - 1) ^ ((2 : ℕ) : ℂ)⁻¹ with hsq_def
    have hsq : sq ^ 2 = ((z - mρ (j + 1)) / rρ (j + 1)) ^ 2 - 1 := Complex.cpow_nat_inv_pow _ two_ne_zero
    rw [arc_log_integral hr hsq]
    have hG := Gpot_sub_le hsq hsq'
    have hzc : ‖z - (t i)‖ = ε := by
      rw [hz, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hε]
    have hd : ‖(z - mρ (j + 1)) / rρ (j + 1) - ((t i : ℂ) - mρ (j + 1)) / rρ (j + 1)‖ = ε / rρ (j + 1) := by
      rw [← sub_div, show z - mρ (j + 1) - ((t i : ℂ) - mρ (j + 1)) = z - (t i) by ring, norm_div, hzc,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have hs : ‖(z - mρ (j + 1)) / rρ (j + 1) + ((t i : ℂ) - mρ (j + 1)) / rρ (j + 1)‖ ≤ (ε + 2 * |(t i) - mρ (j + 1)|) / rρ (j + 1) := by
      rw [← add_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      apply div_le_div_of_nonneg_right _ hr.le
      calc ‖z - mρ (j + 1) + ((t i : ℂ) - mρ (j + 1))‖ = ‖(z - t i) + 2 * ((t i : ℂ) - mρ (j + 1))‖ := by ring_nf
        _ ≤ ‖z - (t i)‖ + ‖(2 : ℂ) * ((t i : ℂ) - mρ (j + 1))‖ := norm_add_le _ _
        _ = ε + 2 * |(t i) - mρ (j + 1)| := by
          rw [hzc, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          simp
    have hsqrt : Real.sqrt (‖(z - mρ (j + 1)) / rρ (j + 1) - ((t i : ℂ) - mρ (j + 1)) / rρ (j + 1)‖ * ‖(z - mρ (j + 1)) / rρ (j + 1) + ((t i : ℂ) - mρ (j + 1)) / rρ (j + 1)‖)
        ≤ Real.sqrt (ε / rρ (j + 1) * ((ε + 2 * |(t i) - mρ (j + 1)|) / rρ (j + 1))) := by
      apply Real.sqrt_le_sqrt
      rw [hd]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    rw [hd] at hG hsqrt
    unfold errj
    nlinarith [Real.pi_pos]
  calc (∫ θ in (0:ℝ)..2 * π, ∫ φ in (0:ℝ)..2 * π,
        Real.log ‖atomγ t ε (Sum.inl i) θ - atomγ t ε (Sum.inr j) φ‖)
      ≤ ∫ θ in (0:ℝ)..2 * π, 2 * π * (Uω (aρ (j + 1)) (bρ (j + 1)) (t i) + errj ε (t i) (mρ (j + 1)) (rρ (j + 1))) :=
        integral_mono_on (by positivity) (inner_intervalIntegrable t hε _ _)
          intervalIntegrable_const (fun θ _ => hin θ)
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [sub_zero, smul_eq_mul]; ring

/-- `Uω a b t ≥ log ((b - a)/4)` for all `t`. -/
lemma log_le_Uω {a b : ℝ} (hab : a < b) (t : ℝ) : Real.log ((b - a) / 4) ≤ Uω a b t := by
  by_cases h : a ≤ t ∧ t ≤ b
  · rw [Uω_of_mem h.1 h.2]
  · unfold Uω
    rw [if_neg h]
    have hs := Real.sqrt_nonneg ((t - a) * (t - b))
    have h1 : (b - a) / 2 ≤ |t - (a + b) / 2| := by
      rw [le_abs]
      rcases not_and_or.mp h with h | h
      · right; linarith [not_le.mp h]
      · left; linarith [not_le.mp h]
    apply Real.log_le_log (by linarith)
    linarith

/-- (D): arcsine–arcsine energy is at least `log ((bⱼ' - aⱼ')/4)`. -/
lemma block_D {h : ℕ} (t : Fin h → ℝ) {ε : ℝ} (hε : 0 < ε) (j j' : Fin 16) :
    (2 * π) ^ 2 * Real.log ((bρ (j' + 1) - aρ (j' + 1)) / 4) ≤
      Plog t ε (Sum.inr j) (Sum.inr j') := by
  unfold Plog pairInt
  have hab : aρ (j' + 1) < bρ (j' + 1) := aρ_lt_bρ (j' + 1) (by simp only [Finset.mem_Icc]; omega)
  have hin : ∀ θ, 2 * π * Real.log ((bρ (j' + 1) - aρ (j' + 1)) / 4) ≤
      ∫ φ in (0:ℝ)..2 * π, Real.log ‖atomγ t ε (Sum.inr j) θ - atomγ t ε (Sum.inr j') φ‖ := by
    intro θ
    show 2 * π * Real.log ((bρ (j' + 1) - aρ (j' + 1)) / 4) ≤
      ∫ φ in (0:ℝ)..2 * π, Real.log ‖((mρ (j + 1) + rρ (j + 1) * Real.cos θ : ℝ) : ℂ) -
        arcCurve ((aρ (j' + 1) + bρ (j' + 1)) / 2) ((bρ (j' + 1) - aρ (j' + 1)) / 2) φ‖
    rw [arc_potential_real hab]
    exact mul_le_mul_of_nonneg_left (log_le_Uω hab _) (by positivity)
  calc (2 * π) ^ 2 * Real.log ((bρ (j' + 1) - aρ (j' + 1)) / 4)
      = ∫ θ in (0:ℝ)..2 * π, 2 * π * Real.log ((bρ (j' + 1) - aρ (j' + 1)) / 4) := by
        rw [intervalIntegral.integral_const]; simp only [sub_zero, smul_eq_mul]; ring
    _ ≤ _ := integral_mono_on (by positivity) intervalIntegrable_const
        (inner_intervalIntegrable t hε _ _) (fun θ _ => hin θ)

end Apery

end

-- ===== module Apery.EnergyRaw
section

/-!
# The raw configuration inequality

Combining `atom_energy_nonpos` with the four block estimates gives, for every configuration
`t : Fin (37 n) → ℝ` of pairwise distinct points and every `ε > 0`:

`∑ᵢ ∑ᵢ' log |tᵢ - tᵢ'| ≤ -h log ε + 2K ∑ᵢ (Uρ(tᵢ) + Err ε (tᵢ)) - K² I(ρ)`

(`energy_raw`), where the diagonal terms are `log 0 = 0`.
-/

open MeasureTheory Set Real intervalIntegral Filter Topology Finset

namespace Apery

/-- The total regularisation error at a point. -/
noncomputable def Err (ε t : ℝ) : ℝ :=
  ∑ j : Fin 16, cρ (j + 1) * errj ε t (mρ (j + 1)) (rρ (j + 1))

/-- `∑_{j,j' < N} c_j c_j' f (max j j') = ∑_{j < N} (S_{j+1}² - S_j²) f_j` with `S_k = ∑_{i<k} c_i`. -/
lemma sum_sum_max_eq (c f : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ range N, ∑ j' ∈ range N, c j * c j' * f (max j j') =
      ∑ j ∈ range N, ((∑ i ∈ range (j + 1), c i) ^ 2 - (∑ i ∈ range j, c i) ^ 2) * f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ] at ih ⊢
    rw [Finset.sum_add_distrib, ih]
    have h1 : ∀ j ∈ range N, c j * c N * f (max j N) = c j * c N * f N := by
      intro j hj
      rw [max_eq_right (Finset.mem_range.mp hj).le]
    have h2 : ∀ j' ∈ range N, c N * c j' * f (max N j') = c N * c j' * f N := by
      intro j' hj'
      rw [max_eq_left (Finset.mem_range.mp hj').le]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, max_self]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring

/-- `I(ρ)` as a double sum over the sixteen intervals. -/
lemma Irho_eq_double_sum :
    Irho = ∑ j : Fin 16, ∑ j' : Fin 16, cρ (j + 1) * cρ (j' + 1) *
      Real.log ((bρ (max (j : ℕ) j' + 1) - aρ (max (j : ℕ) j' + 1)) / 4) := by
  have hS : ∀ k, Sρ k = ∑ i ∈ range k, cρ (i + 1) := fun k => by
    rw [Sρ, sum_Icc_eq_sum_range']
  unfold Irho
  rw [sum_Icc_eq_sum_range']
  simp only [Nat.add_sub_cancel, hS]
  rw [← sum_sum_max_eq (fun i => cρ (i + 1)) (fun j => Real.log ((bρ (j + 1) - aρ (j + 1)) / 4)) 16,
    ← Fin.sum_univ_eq_sum_range (fun j => ∑ j' ∈ range 16, cρ (j + 1) * cρ (j' + 1) *
      Real.log ((bρ (max j j' + 1) - aρ (max j j' + 1)) / 4)) 16]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j' => cρ ((j : ℕ) + 1) * cρ (j' + 1) *
      Real.log ((bρ (max (j : ℕ) j' + 1) - aρ (max (j : ℕ) j' + 1)) / 4)) 16]

/-- The arcsine–arcsine block dominates `(2π)² I(ρ)`. -/
lemma block_D_sum {h : ℕ} (t : Fin h → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (2 * π) ^ 2 * Irho ≤
      ∑ j : Fin 16, ∑ j' : Fin 16, cρ (j + 1) * cρ (j' + 1) * Plog t ε (Sum.inr j) (Sum.inr j') := by
  rw [Irho_eq_double_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j' _ => ?_
  have hc : 0 ≤ cρ (j + 1) * cρ (j' + 1) :=
    mul_nonneg (cρ_pos _ (by simp only [Finset.mem_Icc]; omega)).le
      (cρ_pos _ (by simp only [Finset.mem_Icc]; omega)).le
  have hP : (2 * π) ^ 2 * Real.log ((bρ (max (j : ℕ) j' + 1) - aρ (max (j : ℕ) j' + 1)) / 4) ≤
      Plog t ε (Sum.inr j) (Sum.inr j') := by
    rcases le_total (j : ℕ) j' with hjj | hjj
    · rw [max_eq_right hjj]; exact block_D t hε j j'
    · rw [max_eq_left hjj, Plog, pairInt_log_symm t hε]; exact block_D t hε j' j
  calc (2 * π) ^ 2 * (cρ (j + 1) * cρ (j' + 1) *
        Real.log ((bρ (max (j : ℕ) j' + 1) - aρ (max (j : ℕ) j' + 1)) / 4))
      = cρ (j + 1) * cρ (j' + 1) *
        ((2 * π) ^ 2 * Real.log ((bρ (max (j : ℕ) j' + 1) - aρ (max (j : ℕ) j' + 1)) / 4)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hP hc

/-- The circle–circle block. -/
lemma block_AB_sum {h : ℕ} (t : Fin h → ℝ) (hinj : Function.Injective t) {ε : ℝ} (hε : 0 < ε) :
    (2 * π) ^ 2 * ((h : ℝ) * Real.log ε + ∑ i, ∑ i', Real.log |t i - t i'|) ≤
      ∑ i, ∑ i', Plog t ε (Sum.inl i) (Sum.inl i') := by
  have hi : ∀ i, (2 * π) ^ 2 * (Real.log ε + ∑ i', Real.log |t i - t i'|) ≤
      ∑ i', Plog t ε (Sum.inl i) (Sum.inl i') := by
    intro i
    rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun i' => Plog t ε (Sum.inl i) (Sum.inl i'))
      (Finset.mem_univ i), block_A t hε i,
      ← Finset.sum_erase (s := Finset.univ) (a := i) (f := fun i' => Real.log |t i - t i'|)
        (by simp), mul_add, Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i' hi' => ?_)
    exact block_B t hε i i' (fun h => Finset.ne_of_mem_erase hi' (hinj h).symm)
  calc (2 * π) ^ 2 * ((h : ℝ) * Real.log ε + ∑ i, ∑ i', Real.log |t i - t i'|)
      = ∑ i : Fin h, (2 * π) ^ 2 * (Real.log ε + ∑ i', Real.log |t i - t i'|) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
        ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => hi i

/-- The circle–arcsine block. -/
lemma block_C_sum {h : ℕ} (t : Fin h → ℝ) {ε : ℝ} (hε : 0 < ε) (i : Fin h) :
    ∑ j : Fin 16, cρ (j + 1) * Plog t ε (Sum.inl i) (Sum.inr j) ≤
      (2 * π) ^ 2 * (Uρ (t i) + Err ε (t i)) := by
  have hU : Uρ (t i) = ∑ j : Fin 16, cρ (j + 1) * Uω (aρ (j + 1)) (bρ (j + 1)) (t i) := by
    rw [Uρ, sum_Icc_eq_sum_range', Fin.sum_univ_eq_sum_range
      (fun j => cρ (j + 1) * Uω (aρ (j + 1)) (bρ (j + 1)) (t i)) 16]
  rw [hU, Err, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hc : 0 ≤ cρ (j + 1) := (cρ_pos _ (by simp only [Finset.mem_Icc]; omega)).le
  calc cρ (j + 1) * Plog t ε (Sum.inl i) (Sum.inr j)
      ≤ cρ (j + 1) * ((2 * π) ^ 2 * (Uω (aρ (j + 1)) (bρ (j + 1)) (t i) +
          errj ε (t i) (mρ (j + 1)) (rρ (j + 1)))) :=
        mul_le_mul_of_nonneg_left (block_C t hε i j) hc
    _ = _ := by ring

/-- **The raw configuration inequality.** -/
theorem energy_raw (n : ℕ) (hn : 0 < n) (t : Fin (37 * n) → ℝ) (hinj : Function.Injective t)
    {ε : ℝ} (hε : 0 < ε) :
    ∑ i, ∑ i', Real.log |t i - t i'| ≤
      -(37 * n : ℝ) * Real.log ε + 2 * Kr n * ∑ i, (Uρ (t i) + Err ε (t i)) - Kr n ^ 2 * Irho := by
  have hK : 0 < Kr n := by simp only [Kr]; positivity
  set AB := ∑ i, ∑ i', Plog t ε (Sum.inl i) (Sum.inl i') with hAB
  set C := ∑ i, ∑ j : Fin 16, cρ (j + 1) * Plog t ε (Sum.inl i) (Sum.inr j) with hC
  set D := ∑ j : Fin 16, ∑ j' : Fin 16, cρ (j + 1) * cρ (j' + 1) * Plog t ε (Sum.inr j) (Sum.inr j')
    with hD
  have hE : ∑ i, (∑ i', 1 / Kr n * (1 / Kr n) * Plog t ε (Sum.inl i) (Sum.inl i') +
      ∑ j : Fin 16, 1 / Kr n * -cρ (j + 1) * Plog t ε (Sum.inl i) (Sum.inr j)) +
      ∑ j : Fin 16, (∑ i, -cρ (j + 1) * (1 / Kr n) * Plog t ε (Sum.inr j) (Sum.inl i) +
        ∑ j' : Fin 16, -cρ (j + 1) * -cρ (j' + 1) * Plog t ε (Sum.inr j) (Sum.inr j')) ≤ 0 := by
    have := atom_energy_nonpos n hn t hε
    unfold energy at this
    simpa only [Fintype.sum_sum_type, atomS, Plog] using this
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hE
  have hL1 : ∑ i, ∑ i', 1 / Kr n * (1 / Kr n) * Plog t ε (Sum.inl i) (Sum.inl i') =
      (1 / Kr n) ^ 2 * AB := by
    rw [hAB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ => by ring
  have hL2 : ∑ i, ∑ j : Fin 16, 1 / Kr n * -cρ (j + 1) * Plog t ε (Sum.inl i) (Sum.inr j) =
      -(1 / Kr n) * C := by
    rw [hC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hL3 : ∑ j : Fin 16, ∑ i, -cρ (j + 1) * (1 / Kr n) * Plog t ε (Sum.inr j) (Sum.inl i) =
      -(1 / Kr n) * C := by
    rw [hC, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Plog]
    rw [pairInt_log_symm t hε]
    ring
  have hL4 : ∑ j : Fin 16, ∑ j' : Fin 16, -cρ (j + 1) * -cρ (j' + 1) *
      Plog t ε (Sum.inr j) (Sum.inr j') = D := by
    rw [hD]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  rw [hL1, hL2, hL3, hL4] at hE
  have hE' : (1 / Kr n) ^ 2 * AB - 2 * (1 / Kr n) * C + D ≤ 0 := by linarith
  have h1 := block_AB_sum t hinj hε
  have h2 : C ≤ (2 * π) ^ 2 * ∑ i, (Uρ (t i) + Err ε (t i)) := by
    rw [hC, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => block_C_sum t hε i
  have h3 := block_D_sum t hε
  rw [← hAB] at h1
  rw [← hD] at h3
  -- combine: (1/K)² AB ≤ 2 (1/K) C - D
  have hpi : 0 < (2 * π) ^ 2 := by positivity
  have hK2 : 0 < (1 / Kr n) ^ 2 := by positivity
  have key : (1 / Kr n) ^ 2 * ((2 * π) ^ 2 * ((37 * n : ℝ) * Real.log ε +
      ∑ i, ∑ i', Real.log |t i - t i'|)) ≤
      2 * (1 / Kr n) * ((2 * π) ^ 2 * ∑ i, (Uρ (t i) + Err ε (t i))) - (2 * π) ^ 2 * Irho := by
    have := mul_le_mul_of_nonneg_left h1 hK2.le
    push_cast at this
    have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2 * (1 / Kr n))
    linarith
  have key2 : (1 / Kr n) ^ 2 * ((37 * n : ℝ) * Real.log ε + ∑ i, ∑ i', Real.log |t i - t i'|) ≤
      2 * (1 / Kr n) * ∑ i, (Uρ (t i) + Err ε (t i)) - Irho := by
    have := key
    have e : (1 / Kr n) ^ 2 * ((2 * π) ^ 2 * ((37 * n : ℝ) * Real.log ε +
        ∑ i, ∑ i', Real.log |t i - t i'|)) = (2 * π) ^ 2 *
        ((1 / Kr n) ^ 2 * ((37 * n : ℝ) * Real.log ε + ∑ i, ∑ i', Real.log |t i - t i'|)) := by ring
    have e2 : 2 * (1 / Kr n) * ((2 * π) ^ 2 * ∑ i, (Uρ (t i) + Err ε (t i))) - (2 * π) ^ 2 * Irho =
        (2 * π) ^ 2 * (2 * (1 / Kr n) * ∑ i, (Uρ (t i) + Err ε (t i)) - Irho) := by ring
    rw [e, e2] at this
    exact le_of_mul_le_mul_left this hpi
  have this := mul_le_mul_of_nonneg_left key2 (sq_nonneg (Kr n))
  have e1 : Kr n ^ 2 * ((1 / Kr n) ^ 2 * ((37 * n : ℝ) * Real.log ε +
      ∑ i, ∑ i', Real.log |t i - t i'|)) =
      (37 * n : ℝ) * Real.log ε + ∑ i, ∑ i', Real.log |t i - t i'| := by
    field_simp
  have e2 : Kr n ^ 2 * (2 * (1 / Kr n) * ∑ i, (Uρ (t i) + Err ε (t i)) - Irho) =
      2 * Kr n * ∑ i, (Uρ (t i) + Err ε (t i)) - Kr n ^ 2 * Irho := by
    field_simp
  rw [e1, e2] at this
  linarith

end Apery

end

-- ===== module Apery.TableCheck
section

/-!
# Reduction of the potential inequality (6.2) to a finite check (Table 2)

For each interval `[l, r]` of the partition of `(0, 2]`, the inequality `2Uρ(t) - V(t) ≤ M₀` on
`[l, r]` follows from monotonicity of `Uρ` and `V` and one numerical inequality at the endpoints.
The tail `t ≥ 2` is handled by the elementary bound (6.8).
-/

open Filter Topology Set Finset

namespace Apery

lemma aρ_one_lt_qm : aρ 1 < qm := by norm_num [aρ, table1]
lemma qp_lt_bρ_one : qp < bρ 1 := by norm_num [bρ, table1]
lemma aρ_one_pos : 0 < aρ 1 := by norm_num [aρ, table1]

/-- Intervals to the left of `a₁`: `Uρ` nonincreasing, `V` nonincreasing. -/
lemma check_left {l r U V : ℝ} (hlr : l ≤ r) (hr : r ≤ aρ 1)
    (hU : Uρ l ≤ U) (hV : V ≤ Vfield r) (hnum : 2 * U - V ≤ M0) :
    ∀ t, l ≤ t → t ≤ r → 0 < t → 2 * Uρ t - Vfield t ≤ M0 := by
  intro t ht1 ht2 ht0
  have h1 : Uρ t ≤ Uρ l := Uρ_antitoneOn (show l ∈ Iic (aρ 1) from hlr.trans hr)
    (show t ∈ Iic (aρ 1) from ht2.trans hr) ht1
  have h2 : Vfield r ≤ Vfield t := Vfield_antitoneOn ⟨ht0, ht2.trans (hr.trans aρ_one_lt_qm.le)⟩
    ⟨ht0.trans_le ht2, hr.trans aρ_one_lt_qm.le⟩ ht2
  linarith

/-- Intervals to the right of `b₁`: `Uρ` nondecreasing, `V` nondecreasing. -/
lemma check_right {l r U V : ℝ} (hl : bρ 1 ≤ l) (hlr : l ≤ r)
    (hU : Uρ r ≤ U) (hV : V ≤ Vfield l) (hnum : 2 * U - V ≤ M0) :
    ∀ t, l ≤ t → t ≤ r → 0 < t → 2 * Uρ t - Vfield t ≤ M0 := by
  intro t ht1 ht2 _
  have h1 : Uρ t ≤ Uρ r := Uρ_monotoneOn (show t ∈ Ici (bρ 1) from hl.trans ht1)
    (show r ∈ Ici (bρ 1) from hl.trans hlr) ht2
  have h2 : Vfield l ≤ Vfield t := Vfield_monotoneOn (show l ∈ Ici qp from qp_lt_bρ_one.le.trans hl)
    (show t ∈ Ici qp from qp_lt_bρ_one.le.trans (hl.trans ht1)) ht1
  linarith

/-- The constant value of `Uρ` on `[a₁, b₁]`. -/
noncomputable def Uρmid : ℝ := ∑ j ∈ Icc 1 16, cρ j * Real.log ((bρ j - aρ j) / 4)

/-- The interval `[a₁, q₋]`. -/
lemma check_mid_left {U V : ℝ} (hU : Uρmid ≤ U) (hV : V ≤ Vfield qm) (hnum : 2 * U - V ≤ M0) :
    ∀ t, aρ 1 ≤ t → t ≤ qm → 0 < t → 2 * Uρ t - Vfield t ≤ M0 := by
  intro t ht1 ht2 _
  have ht : t ∈ Icc (aρ 1) qm := ⟨ht1, ht2⟩
  have hqmb : qm ≤ bρ 1 := by norm_num [bρ, table1]
  rw [Uρ_of_mem ht.1 (ht.2.trans hqmb)]
  have h2 : Vfield qm ≤ Vfield t := Vfield_antitoneOn ⟨aρ_one_pos.trans_le ht.1, ht.2⟩
    ⟨by norm_num, le_rfl⟩ ht.2
  change 2 * Uρmid - Vfield t ≤ M0
  linarith

/-- The interval `[q₊, b₁]`. -/
lemma check_mid_right {U V : ℝ} (hU : Uρmid ≤ U) (hV : V ≤ Vfield qp) (hnum : 2 * U - V ≤ M0) :
    ∀ t, qp ≤ t → t ≤ bρ 1 → 0 < t → 2 * Uρ t - Vfield t ≤ M0 := by
  intro t ht1 ht2 _
  have ht : t ∈ Icc qp (bρ 1) := ⟨ht1, ht2⟩
  rw [Uρ_of_mem ((aρ_one_lt_qm.le.trans (by norm_num)).trans ht.1) ht.2]
  have h2 : Vfield qp ≤ Vfield t := Vfield_monotoneOn (Set.mem_Ici.mpr le_rfl) (show t ∈ Ici qp from ht.1) ht.1
  change 2 * Uρmid - Vfield t ≤ M0
  linarith

/-- The mixed lower bound for `V` on `[q₋, q₊]` (A.6):
`V(t) ≥ log(1+q₋) - 6α log(q₊ + α²) - 2 + 12α + 2√q₊ · P(√q₋)`. -/
lemma Vfield_ge_on_bracket {t : ℝ} (h1 : qm ≤ t) (h2 : t ≤ qp) :
    Real.log (1 + qm) - 6 * (3 / 40) * Real.log (qp + (3 / 40) ^ 2) - 2 + 12 * (3 / 40) +
      2 * Real.sqrt qp * Pfun (Real.sqrt qm) ≤ Vfield t := by
  have ht : 0 < t := by have : (0:ℝ) < qm := by norm_num
                        linarith
  rw [Vfield_eq_Φ ht]
  unfold Φ
  have hs1 : Real.sqrt qm ≤ Real.sqrt t := Real.sqrt_le_sqrt h1
  have hs2 : Real.sqrt t ≤ Real.sqrt qp := Real.sqrt_le_sqrt h2
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hP : Pfun (Real.sqrt qm) ≤ Pfun (Real.sqrt t) :=
    Pfun_monotoneOn ⟨sqrt_qm_pos, sqrt_qm_le_y0⟩ ⟨hst, hs2.trans sqrt_qp_le_y0⟩ hs1
  have hPneg : Pfun (Real.sqrt qm) < 0 := Pfun_sqrt_qm_neg
  have hA : Real.log (1 + qm) ≤ Real.log (1 + Real.sqrt t ^ 2) := by
    rw [hsq]; exact Real.log_le_log (by norm_num) (by linarith)
  have hB : Real.log (Real.sqrt t ^ 2 + (3 / 40) ^ 2) ≤ Real.log (qp + (3 / 40) ^ 2) := by
    rw [hsq]; exact Real.log_le_log (by positivity) (add_le_add h2 le_rfl)
  have hC1 : Real.sqrt qp * Pfun (Real.sqrt qm) ≤ Real.sqrt t * Pfun (Real.sqrt qm) :=
    mul_le_mul_of_nonpos_right hs2 hPneg.le
  have hC2 : Real.sqrt t * Pfun (Real.sqrt qm) ≤ Real.sqrt t * Pfun (Real.sqrt t) :=
    mul_le_mul_of_nonneg_left hP hst.le
  have hB' : -(6 * (3 / 40)) * Real.log (qp + (3 / 40) ^ 2) ≤
      -(6 * (3 / 40)) * Real.log (Real.sqrt t ^ 2 + (3 / 40) ^ 2) :=
    mul_le_mul_of_nonpos_left hB (by norm_num)
  have key := add_le_add (add_le_add hA hB')
    (mul_le_mul_of_nonneg_left (hC1.trans hC2) (by norm_num : (0 : ℝ) ≤ 2))
  have e1 : Real.log (1 + qm) - 6 * (3 / 40) * Real.log (qp + (3 / 40) ^ 2) - 2 + 12 * (3 / 40) +
      2 * Real.sqrt qp * Pfun (Real.sqrt qm) =
      (Real.log (1 + qm) + -(6 * (3 / 40)) * Real.log (qp + (3 / 40) ^ 2) +
        2 * (Real.sqrt qp * Pfun (Real.sqrt qm))) + (-2 + 12 * (3 / 40)) := by ring
  have e2 : Real.log (1 + Real.sqrt t ^ 2) - 6 * (3 / 40) * Real.log (Real.sqrt t ^ 2 + (3 / 40) ^ 2) - 2 +
      12 * (3 / 40) + 2 * Real.sqrt t * Pfun (Real.sqrt t) =
      (Real.log (1 + Real.sqrt t ^ 2) + -(6 * (3 / 40)) * Real.log (Real.sqrt t ^ 2 + (3 / 40) ^ 2) +
        2 * (Real.sqrt t * Pfun (Real.sqrt t))) + (-2 + 12 * (3 / 40)) := by ring
  rw [e1, e2]
  exact add_le_add key le_rfl

/-- The interval `[q₋, q₊]`. -/
lemma check_mid {U V : ℝ} (hU : Uρmid ≤ U)
    (hV : V ≤ Real.log (1 + qm) - 6 * (3 / 40) * Real.log (qp + (3 / 40) ^ 2) - 2 + 12 * (3 / 40) +
      2 * Real.sqrt qp * Pfun (Real.sqrt qm))
    (hnum : 2 * U - V ≤ M0) :
    ∀ t, qm ≤ t → t ≤ qp → 0 < t → 2 * Uρ t - Vfield t ≤ M0 := by
  intro t ht1 ht2 _
  have ht : t ∈ Icc qm qp := ⟨ht1, ht2⟩
  rw [Uρ_of_mem (aρ_one_lt_qm.le.trans ht.1) (ht.2.trans qp_lt_bρ_one.le)]
  have := Vfield_ge_on_bracket ht.1 ht.2
  change 2 * Uρmid - Vfield t ≤ M0
  linarith


/-! ### Wrappers for certified bounds -/

/-- Upper bound for `log r`, `r ≥ 1`, from a numerical bound on the truncated series. -/
lemma log_le_of_ge_one {r U : ℝ} (hr : 1 ≤ r) (m : ℕ)
    (hU : 2 * ∑ k ∈ range m, (1 / (2 * (k : ℝ) + 1)) * ((r - 1) / (r + 1)) ^ (2 * k + 1) +
      2 * ((r - 1) / (r + 1)) ^ (2 * m + 1) / ((2 * m + 1) * (1 - ((r - 1) / (r + 1)) ^ 2)) ≤ U) :
    Real.log r ≤ U := (log_le_artanh hr m).trans hU

/-- Lower bound for `log r`, `r ≥ 1`. -/
lemma log_ge_of_ge_one {r L : ℝ} (hr : 1 ≤ r) (m : ℕ)
    (hL : L ≤ 2 * ∑ k ∈ range m, (1 / (2 * (k : ℝ) + 1)) * ((r - 1) / (r + 1)) ^ (2 * k + 1)) :
    L ≤ Real.log r := hL.trans (log_ge_artanh hr m)

/-- Upper bound for `log w`, `0 < w ≤ 1`, via `log w = - log w⁻¹`. -/
lemma log_le_of_le_one {w L : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (m : ℕ)
    (hL : L ≤ 2 * ∑ k ∈ range m, (1 / (2 * (k : ℝ) + 1)) * ((w⁻¹ - 1) / (w⁻¹ + 1)) ^ (2 * k + 1)) :
    Real.log w ≤ -L := by
  have h1 : 1 ≤ w⁻¹ := one_le_inv_iff₀.mpr ⟨hw, hw1⟩
  have := log_ge_of_ge_one h1 m hL
  rw [Real.log_inv] at this
  linarith

/-- Lower bound for `log w`, `0 < w ≤ 1`. -/
lemma log_ge_of_le_one {w U : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (m : ℕ)
    (hU : 2 * ∑ k ∈ range m, (1 / (2 * (k : ℝ) + 1)) * ((w⁻¹ - 1) / (w⁻¹ + 1)) ^ (2 * k + 1) +
      2 * ((w⁻¹ - 1) / (w⁻¹ + 1)) ^ (2 * m + 1) / ((2 * m + 1) * (1 - ((w⁻¹ - 1) / (w⁻¹ + 1)) ^ 2)) ≤ U) :
    -U ≤ Real.log w := by
  have h1 : 1 ≤ w⁻¹ := one_le_inv_iff₀.mpr ⟨hw, hw1⟩
  have := log_le_of_ge_one h1 m hU
  rw [Real.log_inv] at this
  linarith

/-- `arctan z ≥ L` from a truncated alternating series, `0 ≤ z < 1`. -/
lemma arctan_ge_of_series {z L : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ)
    (hL : L ≤ ∑ i ∈ range (2 * k), (-1 : ℝ) ^ i * (z ^ (2 * i + 1) / (2 * (i : ℝ) + 1))) :
    L ≤ Real.arctan z := hL.trans (arctan_ge_partial hz0 hz1 k)

/-- `arctan z ≤ U` from a truncated alternating series, `0 ≤ z < 1`. -/
lemma arctan_le_of_series {z U : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) (k : ℕ)
    (hU : ∑ i ∈ range (2 * k + 1), (-1 : ℝ) ^ i * (z ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) ≤ U) :
    Real.arctan z ≤ U := (arctan_le_partial hz0 hz1 k).trans hU

/-- Half-angle, lower bound: `2 L ≤ arctan z` if `L ≤ arctan (z / (1 + hi))` with `√(1+z²) ≤ hi`. -/
lemma arctan_ge_half {z hi L : ℝ} (hz : 0 ≤ z) (hhi : Real.sqrt (1 + z ^ 2) ≤ hi)
    (hL : L ≤ Real.arctan (z / (1 + hi))) : 2 * L ≤ Real.arctan z := by
  rw [arctan_eq_two_mul_arctan hz]
  have h : z / (1 + hi) ≤ z / (1 + Real.sqrt (1 + z ^ 2)) :=
    div_le_div_of_nonneg_left hz (by positivity) (by linarith)
  linarith [Real.arctan_strictMono.monotone h]

/-- Half-angle, upper bound: `arctan z ≤ 2 U` if `arctan (z / (1 + lo)) ≤ U` with `0 ≤ lo ≤ √(1+z²)`. -/
lemma arctan_le_half {z lo U : ℝ} (hz : 0 ≤ z) (hlo0 : 0 ≤ lo) (hlo : lo ≤ Real.sqrt (1 + z ^ 2))
    (hU : Real.arctan (z / (1 + lo)) ≤ U) : Real.arctan z ≤ 2 * U := by
  rw [arctan_eq_two_mul_arctan hz]
  have h : z / (1 + Real.sqrt (1 + z ^ 2)) ≤ z / (1 + lo) :=
    div_le_div_of_nonneg_left hz (by linarith) (by linarith)
  linarith [Real.arctan_strictMono.monotone h]

/-- Inversion, lower bound: `π/2 - U ≤ arctan z` if `arctan (1/z) ≤ U`, `z > 0`. -/
lemma arctan_ge_inv {z U : ℝ} (hz : 0 < z) (hU : Real.arctan (1 / z) ≤ U) :
    Real.pi / 2 - U ≤ Real.arctan z := by
  rw [one_div, Real.arctan_inv_of_pos hz] at hU
  linarith

/-- Inversion, upper bound: `arctan z ≤ π/2 - L` if `L ≤ arctan (1/z)`, `z > 0`. -/
lemma arctan_le_inv {z L : ℝ} (hz : 0 < z) (hL : L ≤ Real.arctan (1 / z)) :
    Real.arctan z ≤ Real.pi / 2 - L := by
  rw [one_div, Real.arctan_inv_of_pos hz] at hL
  linarith

/-- Monotonicity transfer for arctan with a rational enclosure of the argument. -/
lemma arctan_ge_of_le {x z L : ℝ} (hzx : z ≤ x) (hL : L ≤ Real.arctan z) : L ≤ Real.arctan x :=
  hL.trans (Real.arctan_strictMono.monotone hzx)
lemma arctan_le_of_ge {x z U : ℝ} (hxz : x ≤ z) (hU : Real.arctan z ≤ U) : Real.arctan x ≤ U :=
  (Real.arctan_strictMono.monotone hxz).trans hU

/-- The expanded form of `Uρ`. -/
lemma Uρ_expand (x : ℝ) : Uρ x =
    cρ 1 * Uω (aρ 1) (bρ 1) x + cρ 2 * Uω (aρ 2) (bρ 2) x + cρ 3 * Uω (aρ 3) (bρ 3) x +
    cρ 4 * Uω (aρ 4) (bρ 4) x + cρ 5 * Uω (aρ 5) (bρ 5) x + cρ 6 * Uω (aρ 6) (bρ 6) x +
    cρ 7 * Uω (aρ 7) (bρ 7) x + cρ 8 * Uω (aρ 8) (bρ 8) x + cρ 9 * Uω (aρ 9) (bρ 9) x +
    cρ 10 * Uω (aρ 10) (bρ 10) x + cρ 11 * Uω (aρ 11) (bρ 11) x + cρ 12 * Uω (aρ 12) (bρ 12) x +
    cρ 13 * Uω (aρ 13) (bρ 13) x + cρ 14 * Uω (aρ 14) (bρ 14) x + cρ 15 * Uω (aρ 15) (bρ 15) x +
    cρ 16 * Uω (aρ 16) (bρ 16) x := by
  unfold Uρ
  simp only [Finset.sum_Icc_succ_top (show 1 ≤ 16 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 15 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 14 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 13 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 12 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 11 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 10 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 9 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 8 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 7 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 6 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 5 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 4 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 3 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 2 by norm_num), Finset.Icc_self, Finset.sum_singleton]

/-- The same expansion of `Uρmid`. -/
lemma Uρmid_expand : Uρmid =
    cρ 1 * Real.log ((bρ 1 - aρ 1) / 4) + cρ 2 * Real.log ((bρ 2 - aρ 2) / 4) +
    cρ 3 * Real.log ((bρ 3 - aρ 3) / 4) + cρ 4 * Real.log ((bρ 4 - aρ 4) / 4) +
    cρ 5 * Real.log ((bρ 5 - aρ 5) / 4) + cρ 6 * Real.log ((bρ 6 - aρ 6) / 4) +
    cρ 7 * Real.log ((bρ 7 - aρ 7) / 4) + cρ 8 * Real.log ((bρ 8 - aρ 8) / 4) +
    cρ 9 * Real.log ((bρ 9 - aρ 9) / 4) + cρ 10 * Real.log ((bρ 10 - aρ 10) / 4) +
    cρ 11 * Real.log ((bρ 11 - aρ 11) / 4) + cρ 12 * Real.log ((bρ 12 - aρ 12) / 4) +
    cρ 13 * Real.log ((bρ 13 - aρ 13) / 4) + cρ 14 * Real.log ((bρ 14 - aρ 14) / 4) +
    cρ 15 * Real.log ((bρ 15 - aρ 15) / 4) + cρ 16 * Real.log ((bρ 16 - aρ 16) / 4) := by
  unfold Uρmid
  simp only [Finset.sum_Icc_succ_top (show 1 ≤ 16 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 15 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 14 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 13 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 12 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 11 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 10 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 9 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 8 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 7 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 6 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 5 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 4 by norm_num), Finset.sum_Icc_succ_top (show 1 ≤ 3 by norm_num),
    Finset.sum_Icc_succ_top (show 1 ≤ 2 by norm_num), Finset.Icc_self, Finset.sum_singleton]


/-! ### Binary range reduction for logarithms -/

lemma log_le_of_split_pos {r r' U : ℝ} (k : ℕ) (hr : r = 2 ^ k * r') (hr' : 0 < r')
    (hU : Real.log r' ≤ U) : Real.log r ≤ k * Real.log 2 + U := by
  rw [hr, Real.log_mul (by positivity) hr'.ne', Real.log_pow]
  linarith

lemma log_ge_of_split_pos {r r' L : ℝ} (k : ℕ) (hr : r = 2 ^ k * r') (hr' : 0 < r')
    (hL : L ≤ Real.log r') : k * Real.log 2 + L ≤ Real.log r := by
  rw [hr, Real.log_mul (by positivity) hr'.ne', Real.log_pow]
  linarith

lemma log_le_of_split_neg {r r' U : ℝ} (k : ℕ) (hr : r = r' / 2 ^ k) (hr' : 0 < r')
    (hU : Real.log r' ≤ U) : Real.log r ≤ U - k * Real.log 2 := by
  rw [hr, Real.log_div hr'.ne' (by positivity), Real.log_pow]
  linarith

lemma log_ge_of_split_neg {r r' L : ℝ} (k : ℕ) (hr : r = r' / 2 ^ k) (hr' : 0 < r')
    (hL : L ≤ Real.log r') : L - k * Real.log 2 ≤ Real.log r := by
  rw [hr, Real.log_div hr'.ne' (by positivity), Real.log_pow]
  linarith

end Apery

end

-- ===== module Apery.Table.Tail
section

/-!
# The tail `t ≥ 2` of the potential inequality (6.2): the bound (6.8)
-/

open Finset Set

namespace Apery

/-- For `t ≥ b`, `Uω a b t ≤ log t`. -/
lemma Uω_le_log {a b t : ℝ} (ha : 0 < a) (hab : a < b) (h : b ≤ t) : Uω a b t ≤ Real.log t := by
  rw [Uω_of_ge hab h]
  have hm : 0 < t - (a + b) / 2 := by linarith
  have hsq : Real.sqrt ((t - a) * (t - b)) ≤ t - (a + b) / 2 :=
    sqrt_le_of_sq_le hm.le (by nlinarith)
  have hs0 := Real.sqrt_nonneg ((t - a) * (t - b))
  exact Real.log_le_log (by linarith) (by linarith)

/-- For `t ≥ 2`, `Uρ t ≤ (37/40) log t` (total mass of `ρ` is `37/40`). -/
lemma Uρ_le_log {t : ℝ} (ht : 2 ≤ t) : Uρ t ≤ 37 / 40 * Real.log t := by
  rw [Uρ_expand]
  have h1 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 1) (b := bρ 1) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 1 ≤ 2).trans ht)) (cρ_pos 1 (by norm_num)).le
  have h2 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 2) (b := bρ 2) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 2 ≤ 2).trans ht)) (cρ_pos 2 (by norm_num)).le
  have h3 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 3) (b := bρ 3) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 3 ≤ 2).trans ht)) (cρ_pos 3 (by norm_num)).le
  have h4 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 4) (b := bρ 4) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 4 ≤ 2).trans ht)) (cρ_pos 4 (by norm_num)).le
  have h5 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 5) (b := bρ 5) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 5 ≤ 2).trans ht)) (cρ_pos 5 (by norm_num)).le
  have h6 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 6) (b := bρ 6) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 6 ≤ 2).trans ht)) (cρ_pos 6 (by norm_num)).le
  have h7 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 7) (b := bρ 7) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 7 ≤ 2).trans ht)) (cρ_pos 7 (by norm_num)).le
  have h8 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 8) (b := bρ 8) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 8 ≤ 2).trans ht)) (cρ_pos 8 (by norm_num)).le
  have h9 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 9) (b := bρ 9) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 9 ≤ 2).trans ht)) (cρ_pos 9 (by norm_num)).le
  have h10 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 10) (b := bρ 10) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 10 ≤ 2).trans ht)) (cρ_pos 10 (by norm_num)).le
  have h11 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 11) (b := bρ 11) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 11 ≤ 2).trans ht)) (cρ_pos 11 (by norm_num)).le
  have h12 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 12) (b := bρ 12) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 12 ≤ 2).trans ht)) (cρ_pos 12 (by norm_num)).le
  have h13 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 13) (b := bρ 13) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 13 ≤ 2).trans ht)) (cρ_pos 13 (by norm_num)).le
  have h14 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 14) (b := bρ 14) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 14 ≤ 2).trans ht)) (cρ_pos 14 (by norm_num)).le
  have h15 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 15) (b := bρ 15) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 15 ≤ 2).trans ht)) (cρ_pos 15 (by norm_num)).le
  have h16 := mul_le_mul_of_nonneg_left (Uω_le_log (a := aρ 16) (b := bρ 16) (by norm_num [aρ, table1]) (by norm_num [aρ, bρ, table1]) ((by norm_num [bρ, table1] : bρ 16 ≤ 2).trans ht)) (cρ_pos 16 (by norm_num)).le
  norm_num [cρ, table1] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⊢
  linarith

/-- The lower bound for `V` used in (6.8): `V(t) ≥ 2π√t + log t - 6α (log t + α²/t)`. -/
lemma Vfield_ge_tail {t : ℝ} (ht : 2 ≤ t) :
    2 * Real.pi * Real.sqrt t + Real.log t - 6 * (3 / 40) * (Real.log t + (3 / 40) ^ 2 / t) ≤
      Vfield t := by
  unfold Vfield
  have ht0 : 0 < t := by linarith
  have hcont : Continuous fun u : ℝ => Real.log (t + u ^ 2) :=
    (continuous_const.add (continuous_pow 2)).log (fun u => by simp only [Pi.add_apply]; nlinarith [sq_nonneg u])
  have h1 : Real.log t ≤ ∫ u in (0 : ℝ)..1, Real.log (t + u ^ 2) := by
    have e : ∫ u in (0 : ℝ)..1, Real.log t = Real.log t := by simp
    rw [← e]
    refine intervalIntegral.integral_mono_on zero_le_one (by simp) (hcont.intervalIntegrable _ _) ?_
    intro u _
    exact Real.log_le_log ht0 (by nlinarith)
  have h2 : ∫ u in (0 : ℝ)..(3 / 40), Real.log (t + u ^ 2) ≤
      3 / 40 * (Real.log t + (3 / 40) ^ 2 / t) := by
    have e : ∫ u in (0 : ℝ)..(3 / 40), Real.log (t + (3 / 40) ^ 2) =
        3 / 40 * Real.log (t + (3 / 40) ^ 2) := by simp
    have hle : ∫ u in (0 : ℝ)..(3 / 40), Real.log (t + u ^ 2) ≤
        ∫ u in (0 : ℝ)..(3 / 40), Real.log (t + (3 / 40) ^ 2) := by
      refine intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
        (by simp) ?_
      intro u hu
      exact Real.log_le_log (by positivity) (by nlinarith [hu.1, hu.2])
    have hlog : Real.log (t + (3 / 40) ^ 2) ≤ Real.log t + (3 / 40) ^ 2 / t := by
      have e2 : Real.log (t + (3 / 40) ^ 2) = Real.log t + Real.log (1 + (3 / 40) ^ 2 / t) := by
        rw [← Real.log_mul ht0.ne' (by positivity)]
        congr 1; field_simp
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + (3 / 40) ^ 2 / t by positivity)
      linarith
    linarith
  linarith

/-- The tail `t ≥ 2` of the potential inequality (6.2), via (6.8). -/
lemma potential_ineq_tail {t : ℝ} (ht : 2 ≤ t) : 2 * Uρ t - Vfield t ≤ M0 := by
  have ht0 : 0 < t := by linarith
  have h1 := Uρ_le_log ht
  have h2 := Vfield_ge_tail ht
  have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hs2 : (141 / 100 : ℝ) ≤ Real.sqrt t := le_sqrt_of_sq_le (by norm_num) (by norm_num; linarith)
  have hlog : Real.log t ≤ 2 * (Real.sqrt t - 1) := by
    have e : Real.log (Real.sqrt t ^ 2) = 2 * Real.log (Real.sqrt t) := by
      rw [Real.log_pow]; norm_num
    rw [hs] at e
    rw [e]
    linarith [Real.log_le_sub_one_of_pos hs0]
  have hq : (3 / 40 : ℝ) ^ 2 / t ≤ (3 / 40) ^ 2 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
  have hpi := Real.pi_gt_d2
  have hprod : 314 / 100 * Real.sqrt t ≤ Real.pi * Real.sqrt t :=
    mul_le_mul_of_nonneg_right (by norm_num at hpi; linarith) hs0.le
  unfold M0
  linarith

end Apery

end

-- ===== module Apery.EnergyFinal
section

/-!
# The configuration inequality (6.9)

From the raw inequality `energy_raw` with `ε = K⁻⁶`, the potential inequality `potential_ineq`
(Lemma 6.1), the tail bound (6.8) and the bound for the regularisation error we obtain
`energy_ineq_final`: for every configuration of `h = 37 n` positive, pairwise distinct points,

`2∑_{i<j} log|tᵢ - tⱼ| - K∑V(tᵢ) + ∑√tᵢ ≤ (λM₀ - I(ρ))K² + 5h + 6h log K`.
-/

open MeasureTheory Set Real Filter Topology Finset

namespace Apery
variable [hL61 : Fact (∀ t : ℝ, 0 < t → 2 * Uρ t - Vfield t ≤ M0)]
include hL61

lemma sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- The regularisation error at one interval. -/
lemma errj_le {ε t m r : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 < t) (hm : 0 < m ∧ m < 2)
    (hr : 1 / 450 ≤ r) :
    errj ε t m r ≤ Real.sqrt ε * (637 * Real.sqrt t + 1457) := by
  unfold errj
  have hr0 : 0 < r := by linarith
  have hse : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hεs : ε ≤ Real.sqrt ε := by
    rw [Real.le_sqrt hε.le hε.le]; nlinarith
  have h1 : ε / r ≤ 450 * ε := by rw [div_le_iff₀ hr0]; nlinarith
  have habs : |t - m| ≤ t + 2 := by rw [abs_le]; constructor <;> linarith
  have h2 : ε / r * ((ε + 2 * |t - m|) / r) ≤ 450 ^ 2 * ε * (2 * t + 5) := by
    have : (ε + 2 * |t - m|) / r ≤ 450 * (2 * t + 5) := by
      rw [div_le_iff₀ hr0]; nlinarith
    calc ε / r * ((ε + 2 * |t - m|) / r) ≤ (450 * ε) * (450 * (2 * t + 5)) :=
          mul_le_mul h1 this (by positivity) (by positivity)
      _ = 450 ^ 2 * ε * (2 * t + 5) := by ring
  have hs2 : Real.sqrt 2 ≤ 14143 / 10000 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hs5 : Real.sqrt 5 ≤ 22361 / 10000 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have h3 : Real.sqrt (ε / r * ((ε + 2 * |t - m|) / r)) ≤
      450 * Real.sqrt ε * (14143 / 10000 * Real.sqrt t + 22361 / 10000) := by
    calc Real.sqrt (ε / r * ((ε + 2 * |t - m|) / r))
        ≤ Real.sqrt (450 ^ 2 * ε * (2 * t + 5)) := Real.sqrt_le_sqrt h2
      _ = 450 * Real.sqrt ε * Real.sqrt (2 * t + 5) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by norm_num)]
      _ ≤ 450 * Real.sqrt ε * (Real.sqrt (2 * t) + Real.sqrt 5) := by
          apply mul_le_mul_of_nonneg_left (sqrt_add_le' (by positivity) (by norm_num))
          positivity
      _ ≤ 450 * Real.sqrt ε * (14143 / 10000 * Real.sqrt t + 22361 / 10000) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [Real.sqrt_mul (by norm_num)]
          have := mul_le_mul_of_nonneg_right hs2 hst
          linarith
  nlinarith

/-- The total mass of the sixteen weights. -/
lemma sum_cρ_fin : ∑ j : Fin 16, cρ (j + 1) = lam := by
  rw [← Sρ_sixteen, Sρ, sum_Icc_eq_sum_range', Fin.sum_univ_eq_sum_range (fun j => cρ (j + 1))]

/-- The total regularisation error. -/
lemma Err_le {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : 0 < t) :
    Err ε t ≤ Real.sqrt ε * (590 * Real.sqrt t + 1348) := by
  unfold Err
  have hse : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  calc ∑ j : Fin 16, cρ (j + 1) * errj ε t (mρ (j + 1)) (rρ (j + 1))
      ≤ ∑ j : Fin 16, cρ (j + 1) * (Real.sqrt ε * (637 * Real.sqrt t + 1457)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (errj_le hε hε1 ht (mρ_bounds j) (rρ_ge j))
          (cρ_pos _ (by simp only [Finset.mem_Icc]; omega)).le
    _ = lam * (Real.sqrt ε * (637 * Real.sqrt t + 1457)) := by
        rw [← Finset.sum_mul, sum_cρ_fin]
    _ ≤ _ := by
        simp only [lam]
        nlinarith

/-- The tail bound with an extra `c √t`, `0 ≤ c ≤ 1/20`. -/
lemma potential_ineq_tail' {t c : ℝ} (ht : 2 ≤ t) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 20) :
    2 * Uρ t - Vfield t + c * Real.sqrt t ≤ M0 := by
  have ht0 : 0 < t := by linarith
  have h1 := Uρ_le_log ht
  have h2 := Vfield_ge_tail ht
  have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hs2 : (141 / 100 : ℝ) ≤ Real.sqrt t := le_sqrt_of_sq_le (by norm_num) (by norm_num; linarith)
  have hlog : Real.log t ≤ 2 * (Real.sqrt t - 1) := by
    have e : Real.log (Real.sqrt t ^ 2) = 2 * Real.log (Real.sqrt t) := by
      rw [Real.log_pow]; norm_num
    rw [hs] at e
    rw [e]
    linarith [Real.log_le_sub_one_of_pos hs0]
  have hq : (3 / 40 : ℝ) ^ 2 / t ≤ (3 / 40) ^ 2 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
  have hpi := Real.pi_gt_d2
  have hprod : 314 / 100 * Real.sqrt t ≤ Real.pi * Real.sqrt t :=
    mul_le_mul_of_nonneg_right (by norm_num at hpi; linarith) hs0.le
  have hcs : c * Real.sqrt t ≤ 1 / 20 * Real.sqrt t := mul_le_mul_of_nonneg_right hc hs0.le
  unfold M0
  linarith

/-- The pointwise inequality (6.7): `2Uρ(t) - V(t) + (2/K)√t ≤ M₀ + 3/K` for `K ≥ 40`. -/
lemma pointwise_bound {K t : ℝ} (hK : 40 ≤ K) (ht : 0 < t) :
    2 * Uρ t - Vfield t + 2 / K * Real.sqrt t ≤ M0 + 3 / K := by
  have hK0 : 0 < K := by linarith
  rcases le_or_gt t 2 with h | h
  · have h1 := hL61.out t ht
    have hs : Real.sqrt t ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]; constructor <;> [norm_num; nlinarith]
    have : 2 / K * Real.sqrt t ≤ 3 / K := by
      rw [show 3 / K = 2 / K * (3 / 2) by ring]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    exact add_le_add h1 this
  · have h1 := potential_ineq_tail' (c := 2 / K) h.le (by positivity)
      (by rw [div_le_iff₀ hK0]; linarith)
    have : (0 : ℝ) ≤ 3 / K := by positivity
    linarith

/-- The double sum over all ordered pairs equals twice the sum over `i < j`. -/
lemma sum_pairs_eq {h : ℕ} (t : Fin h → ℝ) :
    ∑ i, ∑ i', Real.log |t i - t i'| = ∑ i, ∑ j ∈ Finset.Ioi i, 2 * Real.log |t j - t i| := by
  have hsplit : ∀ i : Fin h, ∑ i', Real.log |t i - t i'| =
      ∑ i' ∈ Finset.Iio i, Real.log |t i - t i'| + ∑ i' ∈ Finset.Ioi i, Real.log |t i - t i'| := by
    intro i
    have e1 : (Finset.univ : Finset (Fin h)).filter (fun x => x < i) = Finset.Iio i := by
      ext x; simp
    have e2 : (Finset.univ : Finset (Fin h)).filter (fun x => ¬ x < i) = Finset.Ici i := by
      ext x; simp [not_lt]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x < i), e1, e2,
      ← Finset.add_sum_Ioi_eq_sum_Ici, sub_self, abs_zero, Real.log_zero, zero_add]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hcomm : ∑ i, ∑ i' ∈ Finset.Iio i, Real.log |t i - t i'| =
      ∑ i, ∑ i' ∈ Finset.Ioi i, Real.log |t i - t i'| := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun i' => Finset.Ioi i')]
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
      rw [abs_sub_comm]
    · intro x y
      simp only [Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and, and_true]
  rw [hcomm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [abs_sub_comm]; ring

/-- **(6.9)**, with the constants obtained here. -/
theorem energy_ineq_final (n : ℕ) (hn : 0 < n) (t : Fin (37 * n) → ℝ) (ht : ∀ i, 0 < t i)
    (hinj : Function.Injective t) :
    (∑ i, ∑ j ∈ Finset.Ioi i, 2 * Real.log |t j - t i|) - Kr n * ∑ i, Vfield (t i) +
        ∑ i, Real.sqrt (t i) ≤
      (lam * M0 - Irho) * Kr n ^ 2 + 5 * (37 * n) + 6 * (37 * n) * Real.log (Kr n) := by
  have hK : 40 ≤ Kr n := by
    simp only [Kr]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hK0 : 0 < Kr n := by linarith
  set K := Kr n with hKdef
  set ε : ℝ := K ^ (-6 : ℤ) with hε_def
  have hε : 0 < ε := by rw [hε_def]; positivity
  have hε1 : ε ≤ 1 := by
    rw [hε_def, zpow_neg, inv_le_one_iff₀]
    right; exact one_le_zpow₀ (by linarith) (by norm_num)
  have hsqrtε : Real.sqrt ε = K ^ (-3 : ℤ) := by
    have e : (K ^ (-3 : ℤ)) ^ 2 = ε := by
      rw [hε_def, ← zpow_natCast, ← zpow_mul]; norm_num
    rw [← e, Real.sqrt_sq (by positivity)]
  have hlogε : Real.log ε = -6 * Real.log K := by
    rw [hε_def, Real.log_zpow]; push_cast; ring
  have hraw := energy_raw n hn t hinj hε
  rw [← hKdef, sum_pairs_eq, hlogε] at hraw
  -- bound the error terms
  have hErr : ∀ i, Err ε (t i) ≤ 1 / K ^ 3 * (590 * Real.sqrt (t i) + 1348) := fun i => by
    have := Err_le hε hε1 (ht i)
    rw [hsqrtε, zpow_neg, zpow_ofNat] at this
    rw [one_div]; exact this
  have hK2 : 1 / K ^ 2 ≤ 1 / 1600 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  -- pointwise
  have hpt : ∀ i, 2 * K * (Uρ (t i) + Err ε (t i)) - K * Vfield (t i) + Real.sqrt (t i) ≤
      K * M0 + 5 := by
    intro i
    have h1 := pointwise_bound hK (ht i)
    have h2 := hErr i
    have hs := Real.sqrt_nonneg (t i)
    have e1 : 2 * K * (1 / K ^ 3 * (590 * Real.sqrt (t i) + 1348)) =
        1 / K ^ 2 * (1180 * Real.sqrt (t i) + 2696) := by field_simp; ring
    have e2 : 1 / K ^ 2 * (1180 * Real.sqrt (t i) + 2696) ≤
        1 / 1600 * (1180 * Real.sqrt (t i) + 2696) :=
      mul_le_mul_of_nonneg_right hK2 (by positivity)
    have e3 : K * (2 / K * Real.sqrt (t i)) = 2 * Real.sqrt (t i) := by field_simp
    have e4 : K * (3 / K) = 3 := by field_simp
    have h1' := mul_le_mul_of_nonneg_left h1 hK0.le
    rw [mul_add, mul_add, mul_sub, e3, e4] at h1'
    have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2 * K)
    rw [e1] at h2'
    nlinarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_add_distrib] at hraw
  have hlam : ((37 * n : ℕ) : ℝ) * (K * M0) = lam * M0 * K ^ 2 := by
    rw [hKdef]; simp only [Kr, lam]; push_cast; ring
  rw [hlam] at hsum
  push_cast at hraw hsum ⊢
  linarith [hraw, hsum]

end Apery

end

-- ===== module Apery.EnergyBound
section

/-!
# The energy bound (6.14) from the configuration inequality (6.9)

* `energy_ineq` : the inequality (6.9) of the paper for every configuration of `h` positive,
  pairwise distinct points, from `energy_ineq_final` (Lemma 6.1, Lemma 6.2, circle regularisation).
* everything else: the pointwise bound for the integrand of (6.10) and its integration.
-/

open Filter Topology Set MeasureTheory Finset Polynomial

namespace Apery
variable [hL61 : Fact (∀ t : ℝ, 0 < t → 2 * Uρ t - Vfield t ≤ M0)]
include hL61

/-- **(6.9)**: the logarithmic-energy inequality for configurations, with the constants of
`energy_ineq_final`. -/
theorem energy_ineq (n : ℕ) (hn : 0 < n) (t : Fin (37 * n) → ℝ) (ht : ∀ i, 0 < t i)
    (hinj : Function.Injective t) :
    (∑ i, ∑ j ∈ Finset.Ioi i, 2 * Real.log |t j - t i|) - Kr n * ∑ i, Vfield (t i) +
        ∑ i, Real.sqrt (t i) ≤
      (lam * M0 - Irho) * Kr n ^ 2 + 5 * (37 * n) + 6 * (37 * n) * Real.log (Kr n) :=
  energy_ineq_final n hn t ht hinj

lemma aeval_D_eq (m : ℕ) (s : ℝ) : aeval s (D m) = ∏ j ∈ Icc 1 m, (s + (j : ℝ) ^ 2) := by
  simp only [D, map_prod, map_add, aeval_X, aeval_C, eq_ratCast, Rat.cast_pow, Rat.cast_natCast]

lemma sum_Ioi_card_mul_two (h : ℕ) : (∑ i : Fin h, (Finset.Ioi i).card) * 2 = h * (h - 1) := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => h - 1 - i) h, Finset.sum_range_reflect (fun i => i) h,
    Finset.sum_range_id_mul_two]

lemma sum_Ioi_const (h : ℕ) (c : ℝ) :
    ∑ i : Fin h, ∑ _j ∈ Finset.Ioi i, c = (h : ℝ) * ((h : ℝ) - 1) / 2 * c := by
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
  have := sum_Ioi_card_mul_two h
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  have hcast : ((∑ i : Fin h, (Finset.Ioi i).card : ℕ) : ℝ) = (h : ℝ) * ((h : ℝ) - 1) / 2 := by
    have h2 : (((∑ i : Fin h, (Finset.Ioi i).card) * 2 : ℕ) : ℝ) = ((h * (h - 1) : ℕ) : ℝ) := by
      rw [this]
    push_cast [Nat.cast_sub (by omega : 1 ≤ h)] at h2 ⊢
    linarith
  rw [← hcast]
  push_cast
  ring

/-- `log D_m(y²) = 2m log K + ∑_{j<m} log(t + ((j+1)/K)²)` with `t = (y/K)²`. -/
lemma log_aeval_D (m : ℕ) {K y : ℝ} (hK : 0 < K) (hy : 0 < y) :
    Real.log (aeval (y ^ 2) (D m)) =
      2 * m * Real.log K + ∑ j ∈ range m, Real.log ((y / K) ^ 2 + (((j : ℝ) + 1) / K) ^ 2) := by
  rw [aeval_D_eq, Real.log_prod (fun j _ => by positivity), sum_Icc_eq_sum_range']
  have : ∀ j : ℕ, Real.log (y ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2) =
      2 * Real.log K + Real.log ((y / K) ^ 2 + (((j : ℝ) + 1) / K) ^ 2) := by
    intro j
    have e : y ^ 2 + ((j + 1 : ℕ) : ℝ) ^ 2 = K ^ 2 * ((y / K) ^ 2 + (((j : ℝ) + 1) / K) ^ 2) := by
      push_cast; field_simp
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The constant `A_n` in the pointwise bound. -/
noncomputable def Aconst (n : ℕ) : ℝ :=
  2 * (37 * n) * (37 * n + 6 * (3 * n) - 40 * n : ℝ) * Real.log (Kr n) + (lam * M0 - Irho) * Kr n ^ 2 +
    16 * (37 * n) * Real.log (Kr n) + (12 * Real.log 2 + 17) * (37 * n)

/-- The one-dimensional factor `(1 + 2πy)^5 e^{-y/K}`. -/
noncomputable def gK (n : ℕ) (y : ℝ) : ℝ := (1 + 2 * Real.pi * y) ^ 5 * Real.exp (-(1 / Kr n * y))

/-- **Pointwise bound** for the integrand of (6.10), for positive pairwise distinct `y`. -/
theorem integrand_le (n : ℕ) (hn : 0 < n) (y : Fin (37 * n) → ℝ) (hy : ∀ i, 0 < y i)
    (hinj : Function.Injective y) :
    (Matrix.vandermonde fun j => y j ^ 2).det ^ 2 * ∏ j, ν n (y j) ≤
      Real.exp (Aconst n) * ∏ i, gK n (y i) := by
  set K : ℝ := Kr n with hKdef
  have hK : 0 < K := by simp only [hKdef, Kr]; positivity
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK1 : 1 ≤ K := by
    simp only [hKdef, Kr]
    linarith
  set t : Fin (37 * n) → ℝ := fun i => (y i / K) ^ 2 with htdef
  have ht : ∀ i, 0 < t i := fun i => by
    simp only [htdef]; have := hy i; positivity
  have htinj : Function.Injective t := by
    intro i j hij
    simp only [htdef] at hij
    have := (pow_left_inj₀ (div_pos (hy i) hK).le (div_pos (hy j) hK).le two_ne_zero).mp hij
    exact hinj ((div_left_inj' hK.ne').mp this)
  -- positivity of both sides
  have hdet : (Matrix.vandermonde fun j => y j ^ 2).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    exact hinj ((pow_left_inj₀ (hy i).le (hy j).le two_ne_zero).mp hij)
  have hν : ∀ j, 0 < ν n (y j) := fun j => ν_pos n (hy j)
  have hL : 0 < (Matrix.vandermonde fun j => y j ^ 2).det ^ 2 * ∏ j, ν n (y j) :=
    mul_pos (by positivity) (Finset.prod_pos fun j _ => hν j)
  have hg : ∀ i, 0 < gK n (y i) := fun i => by unfold gK; have := hy i; positivity
  have hR : 0 < Real.exp (Aconst n) * ∏ i, gK n (y i) :=
    mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ => hg i)
  rw [← Real.log_le_log_iff hL hR]
  -- log of the left-hand side
  have hne : ∀ i j : Fin (37 * n), j ∈ Finset.Ioi i → y j ^ 2 - y i ^ 2 ≠ 0 := by
    intro i j hj h0
    have : y j ^ 2 = y i ^ 2 := by linarith
    exact (Finset.mem_Ioi.mp hj).ne' (hinj ((pow_left_inj₀ (hy j).le (hy i).le two_ne_zero).mp this))
  have hdet2 : Real.log ((Matrix.vandermonde fun j => y j ^ 2).det ^ 2) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (4 * Real.log K + 2 * Real.log |t j - t i|) := by
    rw [Matrix.det_vandermonde]
    simp only [← Finset.prod_pow]
    rw [Real.log_prod (fun i _ =>
      (Finset.prod_pos fun j hj => lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hne i j hj)))).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_prod (fun j hj => pow_ne_zero 2 (hne i j hj))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have e : y j ^ 2 - y i ^ 2 = K ^ 2 * (t j - t i) := by
      simp only [htdef]; field_simp
    have hne' : t j - t i ≠ 0 := by
      intro h0; apply hne i j hj; rw [e, h0, mul_zero]
    rw [Real.log_pow, e, ← Real.log_abs, abs_mul, Real.log_mul (by positivity)
      (abs_pos.mpr hne').ne', abs_of_pos (by positivity : (0:ℝ) < K ^ 2), Real.log_pow]
    push_cast; ring
  -- log of each weight
  have hν_le : ∀ i, Real.log (ν n (y i)) ≤
      (12 * (3 * n) - 2 * (40 * n)) * Real.log K - K * Vfield (t i) + 12 * Real.log (2 * K) + 12 +
        5 * Real.log (1 + 2 * Real.pi * y i) := by
    intro i
    have hyi := hy i
    have hDN := aeval_D_pos (3 * n) (t := y i ^ 2) (by positivity)
    have hDK := aeval_D_pos (40 * n) (t := y i ^ 2) (by positivity)
    have hw := w_pos hyi
    unfold ν
    rw [Real.log_mul (by positivity) hw.ne', Real.log_div (by positivity) hDK.ne', Real.log_pow,
      log_aeval_D _ hK hyi, log_aeval_D _ hK hyi]
    -- comparison lemmas
    have hN : ((3 * n : ℕ) : ℝ) / K = 3 / 40 := by
      simp only [hKdef, Kr]; push_cast; field_simp
    have hKK : ((40 * n : ℕ) : ℝ) / K = 1 := by
      simp only [hKdef, Kr]; push_cast; field_simp
    have h1 := sum_log_le_integral (ht i) hK1 (m := 3 * n) (by omega)
      (by simp only [hKdef, Kr]; push_cast; linarith [(by exact_mod_cast hn : (1:ℝ) ≤ n)])
    have h2 := integral_le_sum_log (ht i) hK (40 * n)
    rw [hN] at h1
    rw [hKK] at h2
    -- the weight
    have hw' : Real.log (w (y i)) ≤ 5 * Real.log (1 + 2 * Real.pi * y i) - 2 * Real.pi * y i := by
      calc Real.log (w (y i)) ≤ Real.log (1 / Real.pi * (1 + 2 * Real.pi * y i) ^ 5 *
            Real.exp (-(2 * Real.pi * y i))) := Real.log_le_log hw (w_le' hyi)
        _ = Real.log (1 / Real.pi) + 5 * Real.log (1 + 2 * Real.pi * y i) - 2 * Real.pi * y i := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
              Real.log_exp, Real.log_pow]
            push_cast; ring
        _ ≤ 5 * Real.log (1 + 2 * Real.pi * y i) - 2 * Real.pi * y i := by
            have : Real.log (1 / Real.pi) ≤ 0 := by
              rw [one_div, Real.log_inv]; linarith [Real.log_nonneg (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ Real.pi)]
            linarith
    -- `√t = y/K`
    have hsqrt : Real.sqrt (t i) = y i / K := by
      simp only [htdef]; exact Real.sqrt_sq (by positivity)
    have hV : K * Vfield (t i) = 2 * Real.pi * y i + K * (∫ u in (0:ℝ)..1, Real.log (t i + u ^ 2)) -
        6 * (K * ∫ u in (0:ℝ)..(3 / 40), Real.log (t i + u ^ 2)) := by
      unfold Vfield; rw [hsqrt]; field_simp
    push_cast at h1 h2 ⊢
    rw [hV]
    nlinarith [h1, h2, hw']
  -- assemble
  rw [Real.log_mul (by positivity) (Finset.prod_pos fun j _ => hν j).ne', hdet2,
    Real.log_prod (fun j _ => (hν j).ne'), Real.log_mul (Real.exp_pos _).ne'
    (Finset.prod_pos fun i _ => hg i).ne', Real.log_exp, Real.log_prod (fun i _ => (hg i).ne')]
  have hE := energy_ineq n hn t ht htinj
  have hsqrt : ∀ i, Real.sqrt (t i) = y i / K := fun i => by
    simp only [htdef]; exact Real.sqrt_sq (div_pos (hy i) hK).le
  simp_rw [hsqrt] at hE
  have hgi : ∀ i, Real.log (gK n (y i)) = 5 * Real.log (1 + 2 * Real.pi * y i) - y i / K := by
    intro i
    unfold gK
    rw [Real.log_mul (by have := hy i; positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
    push_cast; ring
  simp_rw [hgi]
  simp only [Finset.sum_add_distrib, sum_Ioi_const]
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hν_le i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum_le
  have hlog2K : Real.log (2 * K) = Real.log 2 + Real.log K := Real.log_mul two_ne_zero hK.ne'
  rw [hlog2K] at hsum_le
  unfold Aconst
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [← Finset.mul_sum] at hE
  rw [← hKdef] at *
  push_cast at *
  linarith [hE, hsum_le]



lemma integrableOn_gK (n : ℕ) (hn : 0 < n) : IntegrableOn (gK n) (Ioi 0) := by
  have hK : 0 < Kr n := by simp only [Kr]; positivity
  have hr : 0 < 1 / Kr n := by positivity
  have hg : IntegrableOn (fun y : ℝ => (2 * Real.pi) ^ 5 * 32 * (y ^ 0 * Real.exp (-(1 / Kr n * y))) +
      (2 * Real.pi) ^ 5 * 32 * (y ^ 5 * Real.exp (-(1 / Kr n * y)))) (Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg_mul 0 hr).const_mul _).add ((integrableOn_pow_mul_exp_neg_mul 5 hr).const_mul _)
  have hcont : Continuous (gK n) := by unfold gK; fun_prop
  refine hg.mono' hcont.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
  have hy : 0 < y := hy
  rw [Real.norm_of_nonneg (by unfold gK; positivity)]
  unfold gK
  have h1 : (1 + 2 * Real.pi * y) ^ 5 ≤ (2 * Real.pi) ^ 5 * (1 + y) ^ 5 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_gt_three]) 5
  have h2 : (1 + y) ^ 5 ≤ 32 * (1 + y ^ 5) := by
    rcases le_or_gt y 1 with h | h
    · have : (1 + y) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have : 0 ≤ y ^ 5 := by positivity
      nlinarith
    · have : (1 + y) ^ 5 ≤ (2 * y) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have : 0 ≤ y ^ 5 := by positivity
      nlinarith
  have he : 0 ≤ Real.exp (-(1 / Kr n * y)) := (Real.exp_pos _).le
  calc (1 + 2 * Real.pi * y) ^ 5 * Real.exp (-(1 / Kr n * y))
      ≤ (2 * Real.pi) ^ 5 * (32 * (1 + y ^ 5)) * Real.exp (-(1 / Kr n * y)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by simp only [pow_zero, one_mul]; ring

/-- `log ((2π)^5 · 32 · 121) ≤ 18`. -/
lemma log_C_le : Real.log ((2 * Real.pi) ^ 5 * 32 * 121) ≤ 18 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h18 : Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h18]
  have hpow : (2.7182818283 : ℝ) ^ 18 ≤ Real.exp 1 ^ 18 := pow_le_pow_left₀ (by norm_num) he.le 18
  have h2pi : (2 * Real.pi) ^ 5 ≤ 6.3 ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
  calc (2 * Real.pi) ^ 5 * 32 * 121 ≤ 6.3 ^ 5 * 32 * 121 := by gcongr
    _ ≤ (2.7182818283 : ℝ) ^ 18 := by norm_num
    _ ≤ Real.exp 1 ^ 18 := hpow

/-- **(6.14)** (with the linear term `165 h`): the energy bound for `Δ_K(ζ(5))`, from the
configuration inequality `energy_ineq`. -/
theorem log_Δ_le' (n : ℕ) (hn : 0 < n) :
    Real.log (aeval zeta5 (Δ n)) ≤
      2 * (37 * n) * (37 * n + 6 * (3 * n) - 40 * n : ℝ) * Real.log (Kr n) +
        (lam * M0 - Irho) * Kr n ^ 2 + 22 * (37 * n) * Real.log (Kr n) + 50 * (37 * n) := by
  have hK : 0 < Kr n := by simp only [Kr]; positivity
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK1 : 1 ≤ Kr n := by simp only [Kr]; linarith
  have hlogK : 0 ≤ Real.log (Kr n) := Real.log_nonneg hK1
  have hΔ := Δ_pos n hn
  rw [Δ_eq_integral] at hΔ ⊢
  set I := ∫ x : Fin (37 * n) → ℝ, (Matrix.vandermonde fun j => x j ^ 2).det ^ 2 * ∏ j, ν n (x j)
    ∂(Measure.pi fun _ : Fin (37 * n) => μpos) with hI
  have hfac : (0 : ℝ) < ((37 * n).factorial : ℝ) := by positivity
  have hIpos : 0 < I := by
    by_contra hneg
    push Not at hneg
    have : (1 / ((37 * n).factorial : ℝ)) * I ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    linarith
  have hgint := integrableOn_gK n hn
  have hg0 : 0 ≤ ∫ y in Ioi 0, gK n y :=
    setIntegral_nonneg measurableSet_Ioi fun y hy => by
      have : (0 : ℝ) < y := hy
      unfold gK; positivity
  have hg1 : ∫ y in Ioi 0, gK n y ≤ (2 * Real.pi) ^ 5 * 32 * 121 * Kr n ^ 6 :=
    integral_one_add_pow_mul_exp hK1
  -- the integral bound
  have hbound : I ≤ Real.exp (Aconst n) * (∫ y in Ioi 0, gK n y) ^ (37 * n) := by
    calc I ≤ ∫ x : Fin (37 * n) → ℝ, Real.exp (Aconst n) * ∏ i, gK n (x i)
          ∂(Measure.pi fun _ : Fin (37 * n) => μpos) := by
          refine integral_mono_of_nonneg ?_ ((Integrable.fintype_prod fun _ => hgint).const_mul _) ?_
          · filter_upwards [ae_pos_injective (37 * n)] with x hx
            exact mul_nonneg (sq_nonneg _) (Finset.prod_pos fun j _ => ν_pos n (hx.1 j)).le
          · filter_upwards [ae_pos_injective (37 * n)] with x hx
            exact integrand_le n hn x hx.1 hx.2
      _ = Real.exp (Aconst n) * (∫ y in Ioi 0, gK n y) ^ (37 * n) := by
          rw [integral_const_mul, integral_fintype_prod_eq_prod (fun _ => gK n), Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
  have hlog1 : Real.log (1 / ((37 * n).factorial : ℝ) * I) ≤ Real.log I := by
    rw [Real.log_mul (by positivity) hIpos.ne']
    have : Real.log (1 / ((37 * n).factorial : ℝ)) ≤ 0 := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _) :
        (1 : ℝ) ≤ ((37 * n).factorial : ℝ))]
    linarith
  have hlog2 : Real.log 2 ≤ 0.7 := by have := Real.log_two_lt_d9; linarith
  have hsqrt2 : Real.sqrt 2 ≤ 1.5 := by
    rw [show (1.5 : ℝ) = Real.sqrt (1.5 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hC := log_C_le
  have hCpos : (0 : ℝ) < (2 * Real.pi) ^ 5 * 32 * 121 := by positivity
  calc Real.log (1 / ((37 * n).factorial : ℝ) * I) ≤ Real.log I := hlog1
    _ ≤ Real.log (Real.exp (Aconst n) * ((2 * Real.pi) ^ 5 * 32 * 121 * Kr n ^ 6) ^ (37 * n)) := by
        refine Real.log_le_log hIpos (hbound.trans ?_)
        gcongr
    _ = Aconst n + (37 * n) * (Real.log ((2 * Real.pi) ^ 5 * 32 * 121) + 6 * Real.log (Kr n)) := by
        rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
          Real.log_mul hCpos.ne' (by positivity), Real.log_pow]
        push_cast; ring
    _ ≤ _ := by
        unfold Aconst
        nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 37 * n) hlogK]

end Apery

end

-- ===== module Apery.RealBound
section

/-!
# Section 6 of the paper: the real determinant, decomposed

Proposition 6.3 (`real_bound`) is derived from
* `Δ_pos` : `Δ_K(ζ(5)) > 0` — proved in `Apery.Positivity` from the moment representation
  `moment_rep` (Proposition 2.2);
* `log_Δ_le` : the bound (6.14) — proved in `Apery.EnergyBound` from Andréief's identity (6.10),
  the elementary bounds (6.11)–(6.12) and the configuration inequality (6.9) `energy_ineq`
  (proved in `Apery.EnergyFinal` from Lemmas 6.1 and 6.2);
* `energy_const` : the numerical inequality (6.4), `λ M₀ - I(ρ) + C* ≤ U` — Appendix A.4 —
  proved in `Apery.EnergyConst`;
* `log_S_le` : the Stirling bound (6.15) — proved.
-/

open Polynomial Filter Topology Finset

namespace Apery
variable [hL61 : Fact (∀ t : ℝ, 0 < t → 2 * Uρ t - Vfield t ≤ M0)]
include hL61

/-- **(6.14)** (proved in `Apery.EnergyBound` from the configuration inequality `energy_ineq`). -/
theorem log_Δ_le (n : ℕ) (hn : 0 < n) :
    Real.log (aeval zeta5 (Δ n)) ≤
      2 * (37 * n) * (37 * n + 6 * (3 * n) - 40 * n : ℝ) * Real.log (Kr n) +
        (lam * M0 - Irho) * Kr n ^ 2 + 22 * (37 * n) * Real.log (Kr n) + 50 * (37 * n) :=
  log_Δ_le' n hn

/-- **(6.15)**: the Stirling bound for `log S_K`. -/
theorem log_S_le (n : ℕ) (hn : 0 < n) :
    Real.log (S n) ≤ (2 * lam - 12 * alph * lam - 2 * lam ^ 2) * Kr n ^ 2 * Real.log (Kr n) +
      Cstar * Kr n ^ 2 + 6 * (37 * n) * Real.log (Kr n) + 6 * (37 * n) := by
  have hS : ((S n : ℚ) : ℝ) = ((40 * n).factorial : ℝ) ^ (2 * (37 * n)) * 4 ^ (37 * n - 1) /
      (((3 * n).factorial : ℝ) ^ (12 * (37 * n)) *
        ∏ i ∈ Icc 1 (37 * n - 1), ((2 * i).factorial : ℝ) ^ 2) := by
    simp only [S]; push_cast; rfl
  have hprod : (0 : ℝ) < ∏ i ∈ Icc 1 (37 * n - 1), ((2 * i).factorial : ℝ) ^ 2 :=
    Finset.prod_pos fun i _ => by positivity
  rw [hS, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_prod (fun i _ => by positivity)]
  simp only [Real.log_pow, ← Finset.mul_sum]
  have h1 := log_factorial_le (m := 40 * n) (by omega)
  have h2 := log_factorial_ge (3 * n)
  have h3 := sum_log_factorial_two_mul_ge (h := 37 * n) (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN : Real.log (3 * (n : ℝ)) = Real.log (3 / 40) + Real.log (40 * n) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
  have h2h : Real.log (2 * (37 * (n : ℝ))) = Real.log (37 / 20) + Real.log (40 * n) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
  have hlog4 : Real.log 4 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  have hlog37 : Real.log (37 / 20) ≤ 0.85 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 37 / 20); linarith
  have hlog40 : 3 ≤ Real.log (40 * (n : ℝ)) := by
    have hexp : Real.exp 3 < 40 := by
      have h := Real.exp_one_lt_d9
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      calc Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := by gcongr
        _ < 40 := by norm_num
    calc (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
      _ ≤ Real.log (40 * n) := Real.log_le_log (Real.exp_pos 3) (by linarith)
  have hh1 : ((37 * n - 1 : ℕ) : ℝ) = 37 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hC : Cstar = -2 * (37 / 40) + 12 * (3 / 40) * (37 / 40) * (1 - Real.log (3 / 40)) +
      3 * (37 / 40) ^ 2 - 2 * (37 / 40) ^ 2 * Real.log (37 / 20) := by
    unfold Cstar; norm_num
  rw [hC, hh1]
  push_cast at h1 h2 h3 ⊢
  rw [hN] at h2
  rw [h2h] at h3
  simp only [Kr, lam, alph]
  have hA : 0 ≤ 37 * (n : ℝ) - 1 := by linarith
  have hB : 0 ≤ 4 * (37 * (n : ℝ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlog4 hA, mul_le_mul_of_nonneg_left hlog37 hB,
    mul_le_mul_of_nonneg_left hlog40 (by positivity : (0 : ℝ) ≤ 37 * n)]

/-- **Proposition 6.3**, from the four statements above. -/
theorem real_bound' (n : ℕ) (hn : 0 < n) :
    0 < aeval zeta5 (F n) ∧
      Real.log (aeval zeta5 (F n)) ≤
        (U : ℝ) * Kr n ^ 2 + 27 * Kr n * Real.log (Kr n) + 200 * Kr n := by
  have hS : (0 : ℝ) < S n := by exact_mod_cast S_pos n
  have hΔ := Δ_pos n hn
  have hF : aeval zeta5 (F n) = (S n : ℝ) * aeval zeta5 (Δ n) := by
    simp [F, aeval_C]
  refine ⟨by rw [hF]; positivity, ?_⟩
  rw [hF, Real.log_mul hS.ne' hΔ.ne']
  have h1 := log_Δ_le n hn
  have h2 := log_S_le n hn
  have h3 := energy_const
  have hK : 0 < Kr n := by simp only [Kr]; positivity
  have hlogK : 0 ≤ Real.log (Kr n) := Real.log_nonneg (by simp only [Kr]; norm_cast; omega)
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3' : (lam * M0 - Irho + Cstar) * Kr n ^ 2 ≤ (U : ℝ) * Kr n ^ 2 :=
    mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have hlow : 0 ≤ (n : ℝ) * Real.log (Kr n) := mul_nonneg hn' hlogK
  simp only [Kr] at *
  norm_num [lam, alph] at h1 h2 h3' hlow ⊢
  nlinarith

end Apery

end

namespace Apery

theorem zeta5_shift : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 5) = zeta5 := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 5) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  rw [zeta5, hs.tsum_eq_zero_add]
  simp

open Finset in
lemma Uρ_eq_vec (t : ℝ) : Uρ t = ∑ j : Fin 16,
    (let a : ℝ := ![3906748086,2312248264,1402286665,881725356,578197906,396324613,283911191,212206188,165097686,133347132,111522114,96349355,85815639,78667711,74129565,71741310] j / 10 ^ 12
     let b : ℝ := ![8992695531,15340997855,25730180724,41909578246,65851089563,99481037884,144325727458,201105762729,269345996903,347089554156,430806704415,515561896511,595448778546,664241383483,716160577112,746637295669] j / 10 ^ 12
     ![10515596180,29471737793,42934365099,58204231966,69037621310,78873099189,84856120711,88396082127,88303382125,85472321255,78899184238,70353471918,58838976615,44421321106,30462865791,5959622577] j / 10 ^ 12 *
      if a ≤ t ∧ t ≤ b then Real.log ((b - a) / 4)
      else Real.log ((|t - (a + b) / 2| + √((t - a) * (t - b))) / 2)) := by
  have hI : (Icc 1 16 : Finset ℕ) = Ico 1 17 := by ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [Uρ, hI, Finset.sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ha : aρ (1 + (j : ℕ)) = ![3906748086,2312248264,1402286665,881725356,578197906,396324613,283911191,212206188,165097686,133347132,111522114,96349355,85815639,78667711,74129565,71741310] j / 10 ^ 12 := by
    fin_cases j <;> simp [aρ, table1]
  have hb : bρ (1 + (j : ℕ)) = ![8992695531,15340997855,25730180724,41909578246,65851089563,99481037884,144325727458,201105762729,269345996903,347089554156,430806704415,515561896511,595448778546,664241383483,716160577112,746637295669] j / 10 ^ 12 := by
    fin_cases j <;> simp [bρ, table1]
  have hc : cρ (1 + (j : ℕ)) = ![10515596180,29471737793,42934365099,58204231966,69037621310,78873099189,84856120711,88396082127,88303382125,85472321255,78899184238,70353471918,58838976615,44421321106,30462865791,5959622577] j / 10 ^ 12 := by
    fin_cases j <;> simp [cρ, table1]
  rw [ha, hb, hc]
  unfold Uω
  congr 1

end Apery

theorem OMA.solution : OMA.R_wpc_zeta_5_irrational_R2.H3 := by
  intro hL n hn
  haveI : Fact (∀ t : ℝ, 0 < t → 2 * Apery.Uρ t - Apery.Vfield t ≤ Apery.M0) :=
    ⟨fun t ht => by rw [Apery.Uρ_eq_vec]; simpa [Apery.Vfield, Apery.M0] using hL t ht⟩
  show (Apery.F n).natDegree = 37 * n ∧
    0 < Polynomial.aeval (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 5) (Apery.F n) ∧
    Real.log (Polynomial.aeval (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 5) (Apery.F n)) ≤
      -2733991 / 2000000 * (40 * n : ℝ) ^ 2 + 27 * (40 * n : ℝ) * Real.log (40 * n : ℝ) + 200 * (40 * n : ℝ)
  obtain ⟨h1, h2⟩ := Apery.real_bound' n hn
  rw [Apery.zeta5_shift]
  refine ⟨Apery.natDegree_F n, h1, ?_⟩
  simpa [Apery.U, Apery.Kr] using h2
