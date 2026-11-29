import OMAStatements.S_oeis_a010815
import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Proof of OEIS A010815

We prove that for `a k = (-1)^m` if `k = m(3m-1)/2` (`m ∈ ℤ`) and `0` otherwise,
  `∑' k : ℕ, a k / exp (k * π) = (1 / 2) * exp (π / 24) * π ^ (1 / 4) * 2 ^ (5 / 8) / Gamma (3 / 4)`.

The proof proceeds in four steps:
1. Prove the Jacobi triple product identity for `0 < r < 1` and `z ≠ 0` via the finite
   q-binomial polynomial functional equation and dominated convergence.
2. Specialize Jacobi's triple product to obtain Euler's pentagonal number theorem
   (identifying the LHS with `φ(q) = lim_{N → ∞} ∏_{m < N} (1 - q^(m+1))` at `q = exp(-π)`),
   the product formulas for `θ₂, θ₃, θ₄`, `φ(q)^2 = θ₄(q) * φ(q^2)`, and Jacobi's identity
   `θ₂(q) * θ₃(q) * θ₄(q) = 2 * q^(1/4) * φ(q^2)^3`.
3. Derive the Landen/AGM identities `θ₃(r)^2 + θ₄(r)^2 = 2 * θ₃(r^2)^2`,
   `θ₃(r)^2 - θ₄(r)^2 = 2 * θ₂(r^2)^2`, and `θ₃(r) * θ₄(r) = θ₄(r^2)^2`. Combined with
   Poisson summation (`Real.tsum_exp_neg_mul_int_sq`), this gives `θ₂(q) = θ₄(q) = 2^(-1/4) * θ₃(q)`
   and `NNReal.agm (θ₄(q)^2) (θ₃(q)^2) = 1`.
4. Evaluate `NNReal.agm 1 (NNReal.sqrt 2)` via Gauss's elliptic integral and the Beta/Gamma
   function, together with Euler's reflection formula, to obtain `θ₃(q) = π^(1/4) / Gamma(3/4)`,
   and combine everything to yield the closed form for `φ(q)`.
-/

namespace OMA.P_oeis_a010815

open Filter Topology MeasureTheory Set Real Polynomial
open scoped Nat NNReal

/-! ### Step 1: Finite q-binomial identity and Jacobi triple product -/

private noncomputable def jtpPoly (r : ℝ) (M : ℕ) : ℝ[X] :=
  ∏ k ∈ Finset.range M,
    (1 + C (r ^ (2 * k + 1)) * X) * (X + C (r ^ (2 * k + 1)))

private lemma coeff_comp_C_mul_X (p : ℝ[X]) (a : ℝ) (k : ℕ) :
    (p.comp (C a * X)).coeff k = p.coeff k * a ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.add_comp, hp, hq, add_mul]
  | monomial n c =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← C_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp

private lemma natDegree_jtpPoly_le (r : ℝ) (M : ℕ) :
    (jtpPoly r M).natDegree ≤ 2 * M := by
  unfold jtpPoly
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h1 : ∀ k ∈ Finset.range M,
      ((1 + C (r ^ (2 * k + 1)) * X) * (X + C (r ^ (2 * k + 1)))).natDegree ≤ 2 := by
    intro k _
    have ha : (1 + C (r ^ (2 * k + 1)) * X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      have hmul : (C (r ^ (2 * k + 1)) * X).natDegree ≤ 1 :=
        (Polynomial.natDegree_mul_le).trans (by simp)
      simpa using hmul
    have hb : (X + C (r ^ (2 * k + 1))).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  exact (Finset.sum_le_sum h1).trans (by simp [mul_comm])

private lemma jtpPoly_coeff_zero (r : ℝ) (M : ℕ) :
    (jtpPoly r M).coeff 0 = r ^ (M ^ 2) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, jtpPoly, Polynomial.eval_prod]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero, zero_add, one_mul]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ, ih, ← pow_add]
    congr 1
    ring

private lemma jtpPoly_func_eq (r : ℝ) (N : ℕ) :
    (X + C (r ^ (2 * N + 1))) * (jtpPoly r (N + 1)).comp (C (r ^ 2) * X) =
      C (r ^ (2 * N + 1)) * (1 + C (r ^ (2 * N + 3)) * X) * jtpPoly r (N + 1) := by
  unfold jtpPoly
  rw [Finset.prod_mul_distrib, Polynomial.mul_comp, Polynomial.prod_comp, Polynomial.prod_comp]
  set P1 := ∏ k ∈ Finset.range (N + 1), (1 + C (r ^ (2 * k + 1)) * X).comp (C (r ^ 2) * X)
  set P2 := ∏ k ∈ Finset.range (N + 1), (X + C (r ^ (2 * k + 1))).comp (C (r ^ 2) * X)
  set Q1 := ∏ k ∈ Finset.range (N + 1), (1 + C (r ^ (2 * k + 1)) * X)
  set Q2 := ∏ k ∈ Finset.range (N + 1), (X + C (r ^ (2 * k + 1)))
  have hA : (1 + C (r ^ 1) * X) * P1 = (1 + C (r ^ (2 * N + 3)) * X) * Q1 := by
    change (1 + C (r ^ 1) * X) *
        ∏ k ∈ Finset.range (N + 1), (1 + C (r ^ (2 * k + 1)) * X).comp (C (r ^ 2) * X) =
        (1 + C (r ^ (2 * N + 3)) * X) *
        ∏ k ∈ Finset.range (N + 1), (1 + C (r ^ (2 * k + 1)) * X)
    have hcomp : ∀ k, (1 + C (r ^ (2 * k + 1)) * X).comp (C (r ^ 2) * X) =
        1 + C (r ^ (2 * (k + 1) + 1)) * X := by
      intro k
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← C_mul, ← pow_add]
      congr 3
    simp_rw [hcomp]
    rw [Finset.prod_range_succ, Finset.prod_range_succ']
    simp only [Nat.mul_zero, zero_add, show 2 * (N + 1) + 1 = 2 * N + 3 by omega]
    set S := ∏ x ∈ Finset.range N, (1 + C (r ^ (2 * (x + 1) + 1)) * X)
    ring
  have hB : (X + C (r ^ (2 * N + 1))) * P2 = C (r ^ (2 * N + 1)) * (1 + C (r ^ 1) * X) * Q2 := by
    change (X + C (r ^ (2 * N + 1))) *
        ∏ k ∈ Finset.range (N + 1), (X + C (r ^ (2 * k + 1))).comp (C (r ^ 2) * X) =
        C (r ^ (2 * N + 1)) * (1 + C (r ^ 1) * X) *
        ∏ k ∈ Finset.range (N + 1), (X + C (r ^ (2 * k + 1)))
    have hcomp : ∀ k, (X + C (r ^ (2 * k + 1))).comp (C (r ^ 2) * X) =
        C (r ^ 2) * X + C (r ^ (2 * k + 1)) := by
      intro k
      simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    simp_rw [hcomp]
    rw [Finset.prod_range_succ']
    have h0 : C (r ^ 2) * X + C (r ^ (2 * 0 + 1)) = C r * (1 + C (r ^ 1) * X) := by
      simp only [Nat.mul_zero, zero_add, pow_one, mul_add, mul_one, ← mul_assoc, ← C_mul, sq]
      ring
    have hk : ∀ k ∈ Finset.range N,
        C (r ^ 2) * X + C (r ^ (2 * (k + 1) + 1)) = C (r ^ 2) * (X + C (r ^ (2 * k + 1))) := by
      intro k _
      rw [mul_add (C (r ^ 2)), ← C_mul, ← pow_add]
      congr 3
      omega
    rw [Finset.prod_congr rfl hk, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      h0, ← map_pow, ← pow_mul]
    rw [Finset.prod_range_succ (fun k => X + C (r ^ (2 * k + 1))) N]
    have hpow : C (r ^ (2 * N)) * C r = C (r ^ (2 * N + 1)) := by
      rw [← C_mul, pow_succ]
    set S := ∏ x ∈ Finset.range N, (X + C (r ^ (2 * x + 1)))
    calc
      (X + C (r ^ (2 * N + 1))) * (C (r ^ (2 * N)) * S * (C r * (1 + C (r ^ 1) * X)))
        = (C (r ^ (2 * N)) * C r) * (1 + C (r ^ 1) * X) * (S * (X + C (r ^ (2 * N + 1)))) := by
          ring
      _ = C (r ^ (2 * N + 1)) * (1 + C (r ^ 1) * X) * (S * (X + C (r ^ (2 * N + 1)))) := by
          rw [hpow]
  have hprod : (1 + C (r ^ 1) * X) * ((X + C (r ^ (2 * N + 1))) * (P1 * P2)) =
      (1 + C (r ^ 1) * X) * (C (r ^ (2 * N + 1)) * (1 + C (r ^ (2 * N + 3)) * X) * (Q1 * Q2)) := by
    calc
      (1 + C (r ^ 1) * X) * ((X + C (r ^ (2 * N + 1))) * (P1 * P2))
        = ((1 + C (r ^ 1) * X) * P1) * ((X + C (r ^ (2 * N + 1))) * P2) := by ring
      _ = ((1 + C (r ^ (2 * N + 3)) * X) * Q1) *
            (C (r ^ (2 * N + 1)) * (1 + C (r ^ 1) * X) * Q2) := by rw [hA, hB]
      _ = (1 + C (r ^ 1) * X) *
            (C (r ^ (2 * N + 1)) * (1 + C (r ^ (2 * N + 3)) * X) * (Q1 * Q2)) := by ring
  have hne : (1 + C (r ^ 1) * X : ℝ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : ℝ[X] => p.eval 0) h
    simp at this
  exact mul_left_cancel₀ hne hprod

private lemma jtpPoly_coeff_rec (r : ℝ) (N j : ℕ) :
    r ^ (2 * N + 1) * (1 - r ^ (2 * (j + 1))) * (jtpPoly r (N + 1)).coeff (j + 1) =
      (r ^ (2 * j) - r ^ (4 * (N + 1))) * (jtpPoly r (N + 1)).coeff j := by
  have h := congrArg (fun p : ℝ[X] => p.coeff (j + 1)) (jtpPoly_func_eq r N)
  set P := jtpPoly r (N + 1)
  have hlhs : ((X + C (r ^ (2 * N + 1))) * P.comp (C (r ^ 2) * X)).coeff (j + 1) =
      P.coeff j * r ^ (2 * j) + r ^ (2 * N + 1) * (P.coeff (j + 1) * r ^ (2 * (j + 1))) := by
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      coeff_comp_C_mul_X, coeff_comp_C_mul_X, ← pow_mul, ← pow_mul]
  have hrhs : (C (r ^ (2 * N + 1)) * (1 + C (r ^ (2 * N + 3)) * X) * P).coeff (j + 1) =
      r ^ (2 * N + 1) * P.coeff (j + 1) + r ^ (4 * (N + 1)) * P.coeff j := by
    rw [mul_assoc, Polynomial.coeff_C_mul, add_mul, one_mul, Polynomial.coeff_add,
      mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, mul_add, ← mul_assoc, ← pow_add]
    have hexp : 2 * N + 1 + (2 * N + 3) = 4 * (N + 1) := by omega
    rw [hexp]
  rw [hlhs, hrhs] at h
  linarith

private lemma jtpPoly_coeff_formula {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∀ j ≤ 2 * (N + 1),
      (jtpPoly r (N + 1)).coeff j * (∏ i ∈ Finset.range j, (1 - r ^ (2 * (i + 1)))) =
        r ^ (((j : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs ^ 2) *
          (∏ i ∈ Finset.range j, (1 - r ^ (2 * (2 * (N + 1) - i)))) := by
  intro j hj
  induction j with
  | zero =>
    have hnat : ((0 : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs = N + 1 := by omega
    simpa [jtpPoly_coeff_zero] using congrArg (fun n => r ^ (n ^ 2)) hnat.symm
  | succ j ih =>
    have hjlt : j < 2 * (N + 1) := by omega
    have hrec := jtpPoly_coeff_rec r N j
    have hih := ih (by omega)
    have hpow_diff : r ^ (2 * j) - r ^ (4 * (N + 1)) =
        r ^ (2 * j) * (1 - r ^ (2 * (2 * (N + 1) - j))) := by
      rw [mul_sub, mul_one, ← pow_add]
      congr 2
      omega
    rw [hpow_diff] at hrec
    have hstep : r ^ (2 * N + 1) *
        ((jtpPoly r (N + 1)).coeff (j + 1) *
          ∏ i ∈ Finset.range (j + 1), (1 - r ^ (2 * (i + 1)))) =
        r ^ (2 * N + 1) *
        (r ^ (((j + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs ^ 2 *
          ∏ i ∈ Finset.range (j + 1), (1 - r ^ (2 * (2 * (N + 1) - i)))) := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hexp : 2 * N + 1 + (((j + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs ^ 2 =
          2 * j + ((j : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs ^ 2 := by
        zify
        rw [sq_abs, sq_abs]
        ring
      set A := ∏ i ∈ Finset.range j, (1 - r ^ (2 * (i + 1)))
      set B := ∏ i ∈ Finset.range j, (1 - r ^ (2 * (2 * (N + 1) - i)))
      calc
        r ^ (2 * N + 1) *
            ((jtpPoly r (N + 1)).coeff (j + 1) * (A * (1 - r ^ (2 * (j + 1)))))
          = (r ^ (2 * N + 1) * (1 - r ^ (2 * (j + 1))) * (jtpPoly r (N + 1)).coeff (j + 1)) * A := by
            ring
        _ = (r ^ (2 * j) * (1 - r ^ (2 * (2 * (N + 1) - j))) * (jtpPoly r (N + 1)).coeff j) * A := by
            rw [hrec]
        _ = r ^ (2 * j) * (1 - r ^ (2 * (2 * (N + 1) - j))) * ((jtpPoly r (N + 1)).coeff j * A) := by
            ring
        _ = r ^ (2 * j) * (1 - r ^ (2 * (2 * (N + 1) - j))) *
              (r ^ (((j : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs ^ 2) * B) := by
            rw [hih]
        _ = r ^ (2 * j + ((j : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs ^ 2) *
              (B * (1 - r ^ (2 * (2 * (N + 1) - j)))) := by
            rw [pow_add]; ring
        _ = r ^ (2 * N + 1 + (((j + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs ^ 2) *
              (B * (1 - r ^ (2 * (2 * (N + 1) - j)))) := by
            rw [hexp]
        _ = r ^ (2 * N + 1) *
              (r ^ (((j + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs ^ 2 *
                (B * (1 - r ^ (2 * (2 * (N + 1) - j))))) := by
            rw [pow_add]; ring
    exact mul_left_cancel₀ (pow_pos hr _).ne' hstep

private def dCoeff (r : ℝ) (M : ℕ) (m : ℤ) : ℝ :=
  if m.natAbs ≤ M then
    (∏ t ∈ Finset.Ico (M - m.natAbs) M, (1 - r ^ (2 * (t + 1)))) *
    (∏ t ∈ Finset.Ico (M + m.natAbs) (2 * M), (1 - r ^ (2 * (t + 1))))
  else 0

private lemma jtpPoly_coeff_mul_prod {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ)
    {j : ℕ} (hj : j ≤ 2 * (N + 1)) :
    (∏ t ∈ Finset.range (N + 1), (1 - r ^ (2 * (t + 1)))) * (jtpPoly r (N + 1)).coeff j =
      dCoeff r (N + 1) ((j : ℤ) - ((N + 1 : ℕ) : ℤ)) *
        r ^ (((j : ℤ) - ((N + 1 : ℕ) : ℤ)).natAbs ^ 2) := by
  set M := N + 1
  set f : ℕ → ℝ := fun t => 1 - r ^ (2 * (t + 1))
  set k := ((j : ℤ) - (M : ℤ)).natAbs
  have hkM : k ≤ M := by omega
  have hfpos : ∀ t, 0 < f t := fun t => by
    have : r ^ (2 * (t + 1)) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
    linarith
  have hprod_ne : (∏ t ∈ Finset.range j, f t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ => (hfpos t).ne'
  have hreindex : ∏ i ∈ Finset.range j, (1 - r ^ (2 * (2 * M - i))) =
      ∏ t ∈ Finset.Ico (2 * M - j) (2 * M), f t := by
    refine Finset.prod_bij (fun i _ => 2 * M - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Ico]
      omega
    · intro i1 hi1 i2 hi2 heq
      simp only [Finset.mem_range] at hi1 hi2
      omega
    · intro t ht
      simp only [Finset.mem_Ico] at ht
      refine ⟨2 * M - 1 - t, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      simp only [Finset.mem_range] at hi
      dsimp only [f]
      congr 3
      omega
  have hident : (∏ t ∈ Finset.range M, f t) * (∏ t ∈ Finset.Ico (2 * M - j) (2 * M), f t) =
      (∏ t ∈ Finset.range j, f t) *
        ((∏ t ∈ Finset.Ico (M - k) M, f t) * (∏ t ∈ Finset.Ico (M + k) (2 * M), f t)) := by
    by_cases hle : j ≤ M
    · have hk1 : M - k = j := by omega
      have hk2 : M + k = 2 * M - j := by omega
      rw [hk1, hk2, ← mul_assoc, Finset.prod_range_mul_prod_Ico f hle]
    · push Not at hle
      have hk1 : M - k = 2 * M - j := by omega
      have hk2 : M + k = j := by omega
      rw [hk1, hk2]
      have h1 : (∏ t ∈ Finset.Ico (2 * M - j) M, f t) * (∏ t ∈ Finset.Ico M (2 * M), f t) =
          ∏ t ∈ Finset.Ico (2 * M - j) (2 * M), f t :=
        Finset.prod_Ico_consecutive f (by omega) (by omega)
      have h2 : (∏ t ∈ Finset.Ico M j, f t) * (∏ t ∈ Finset.Ico j (2 * M), f t) =
          ∏ t ∈ Finset.Ico M (2 * M), f t :=
        Finset.prod_Ico_consecutive f (by omega) (by omega)
      have h3 : (∏ t ∈ Finset.range M, f t) * (∏ t ∈ Finset.Ico M j, f t) =
          ∏ t ∈ Finset.range j, f t :=
        Finset.prod_range_mul_prod_Ico f (by omega)
      rw [← h1, ← h2, ← h3]
      ring
  have hcoeff := jtpPoly_coeff_formula hr0 N j hj
  rw [hreindex] at hcoeff
  have hmul : (∏ t ∈ Finset.range j, f t) *
      ((∏ t ∈ Finset.range M, f t) * (jtpPoly r M).coeff j) =
      (∏ t ∈ Finset.range j, f t) *
      (dCoeff r M ((j : ℤ) - (M : ℤ)) * r ^ (k ^ 2)) := by
    rw [dCoeff, if_pos hkM]
    calc
      (∏ t ∈ Finset.range j, f t) * ((∏ t ∈ Finset.range M, f t) * (jtpPoly r M).coeff j)
        = (∏ t ∈ Finset.range M, f t) * ((jtpPoly r M).coeff j * ∏ t ∈ Finset.range j, f t) := by
          ring
      _ = (∏ t ∈ Finset.range M, f t) *
            (r ^ (k ^ 2) * ∏ t ∈ Finset.Ico (2 * M - j) (2 * M), f t) := by
          rw [hcoeff]
      _ = r ^ (k ^ 2) *
            ((∏ t ∈ Finset.range M, f t) * ∏ t ∈ Finset.Ico (2 * M - j) (2 * M), f t) := by
          ring
      _ = r ^ (k ^ 2) *
            ((∏ t ∈ Finset.range j, f t) *
              ((∏ t ∈ Finset.Ico (M - k) M, f t) * (∏ t ∈ Finset.Ico (M + k) (2 * M), f t))) := by
          rw [hident]
      _ = (∏ t ∈ Finset.range j, f t) *
            (((∏ t ∈ Finset.Ico (M - k) M, f t) * (∏ t ∈ Finset.Ico (M + k) (2 * M), f t)) *
              r ^ (k ^ 2)) := by
          ring
  exact mul_left_cancel₀ hprod_ne hmul

private lemma jtp_finite_eq {r z : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hz : z ≠ 0) (N : ℕ) :
    (∏ n ∈ Finset.range (N + 1),
      (1 - r ^ (2 * (n + 1))) * (1 + z * r ^ (2 * n + 1)) * (1 + z⁻¹ * r ^ (2 * n + 1))) =
      ∑' m : ℤ, dCoeff r (N + 1) m * z ^ m * r ^ (m.natAbs ^ 2) := by
  set M := N + 1
  have heval_prod : (jtpPoly r M).eval z =
      z ^ M * ∏ k ∈ Finset.range M, (1 + z * r ^ (2 * k + 1)) * (1 + z⁻¹ * r ^ (2 * k + 1)) := by
    rw [jtpPoly, Polynomial.eval_prod]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X]
    have hfactor : ∀ k ∈ Finset.range M,
        (1 + r ^ (2 * k + 1) * z) * (z + r ^ (2 * k + 1)) =
          z * ((1 + z * r ^ (2 * k + 1)) * (1 + z⁻¹ * r ^ (2 * k + 1))) := by
      intro k _
      field_simp [hz]
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have heval_sum : (jtpPoly r M).eval z =
      ∑ j ∈ Finset.range (2 * M + 1), (jtpPoly r M).coeff j * z ^ j := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (natDegree_jtpPoly_le r M) (Nat.lt_succ_self _))]
  have hprod_split :
      (∏ n ∈ Finset.range M,
        (1 - r ^ (2 * (n + 1))) * (1 + z * r ^ (2 * n + 1)) * (1 + z⁻¹ * r ^ (2 * n + 1))) =
      (∏ n ∈ Finset.range M, (1 - r ^ (2 * (n + 1)))) *
      (∏ k ∈ Finset.range M, (1 + z * r ^ (2 * k + 1)) * (1 + z⁻¹ * r ^ (2 * k + 1))) := by
    simp_rw [mul_assoc, Finset.prod_mul_distrib]
  have hfin :
      (∏ n ∈ Finset.range M,
        (1 - r ^ (2 * (n + 1))) * (1 + z * r ^ (2 * n + 1)) * (1 + z⁻¹ * r ^ (2 * n + 1))) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, dCoeff r M m * z ^ m * r ^ (m.natAbs ^ 2) := by
    have h1 : z ^ M *
        (∏ n ∈ Finset.range M,
          (1 - r ^ (2 * (n + 1))) * (1 + z * r ^ (2 * n + 1)) * (1 + z⁻¹ * r ^ (2 * n + 1))) =
        ∑ j ∈ Finset.range (2 * M + 1),
          ((∏ t ∈ Finset.range M, (1 - r ^ (2 * (t + 1)))) * (jtpPoly r M).coeff j) * z ^ j := by
      rw [hprod_split, ← mul_assoc, mul_comm (z ^ M), mul_assoc, ← heval_prod, heval_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j ∈ Finset.range (2 * M + 1),
          ((∏ t ∈ Finset.range M, (1 - r ^ (2 * (t + 1)))) * (jtpPoly r M).coeff j) * z ^ j =
        z ^ M * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, dCoeff r M m * z ^ m * r ^ (m.natAbs ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => (j : ℤ) - (M : ℤ)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_range] at hj
        simp only [Finset.mem_Icc]
        omega
      · intro j1 _ j2 _ h
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        refine ⟨(m + M).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        simp only [Finset.mem_range] at hj
        rw [jtpPoly_coeff_mul_prod hr0 hr1 N (by omega)]
        have hzpow : z ^ (M : ℤ) * z ^ ((j : ℤ) - (M : ℤ)) = z ^ (j : ℤ) := by
          rw [← zpow_add₀ hz, add_sub_cancel]
        rw [zpow_natCast, zpow_natCast] at hzpow
        calc
          dCoeff r M ((j : ℤ) - (M : ℤ)) * r ^ (((j : ℤ) - (M : ℤ)).natAbs ^ 2) * z ^ j
            = dCoeff r M ((j : ℤ) - (M : ℤ)) * r ^ (((j : ℤ) - (M : ℤ)).natAbs ^ 2) *
                (z ^ M * z ^ ((j : ℤ) - (M : ℤ))) := by rw [← hzpow]
          _ = z ^ M * (dCoeff r M ((j : ℤ) - (M : ℤ)) * z ^ ((j : ℤ) - (M : ℤ)) *
                r ^ (((j : ℤ) - (M : ℤ)).natAbs ^ 2)) := by ring
    exact mul_left_cancel₀ (pow_ne_zero M hz) (h1.trans h2)
  rw [hfin]
  symm
  refine tsum_eq_sum fun m hm => ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at hm
  have hgt : ¬ m.natAbs ≤ M := by omega
  simp [dCoeff, hgt]

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi =>
      ha0 i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma dCoeff_nonneg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (M : ℕ) (m : ℤ) :
    0 ≤ dCoeff r M m := by
  unfold dCoeff
  split_ifs
  · refine mul_nonneg (Finset.prod_nonneg fun t _ => ?_) (Finset.prod_nonneg fun t _ => ?_)
    · have : r ^ (2 * (t + 1)) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
      linarith
    · have : r ^ (2 * (t + 1)) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
      linarith
  · exact le_rfl

private lemma dCoeff_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (M : ℕ) (m : ℤ) :
    dCoeff r M m ≤ 1 := by
  unfold dCoeff
  split_ifs
  · refine mul_le_one₀ (Finset.prod_le_one (fun t _ => ?_) (fun t _ => ?_))
      (Finset.prod_nonneg fun t _ => ?_) (Finset.prod_le_one (fun t _ => ?_) (fun t _ => ?_))
    · linarith [pow_lt_one₀ hr0.le hr1 (show 2 * (t + 1) ≠ 0 by omega)]
    · linarith [pow_nonneg hr0.le (2 * (t + 1))]
    · linarith [pow_lt_one₀ hr0.le hr1 (show 2 * (t + 1) ≠ 0 by omega)]
    · linarith [pow_lt_one₀ hr0.le hr1 (show 2 * (t + 1) ≠ 0 by omega)]
    · linarith [pow_nonneg hr0.le (2 * (t + 1))]
  · exact zero_le_one

private lemma tendsto_dCoeff_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℤ) :
    Tendsto (fun N : ℕ => dCoeff r (N + 1) m) atTop (𝓝 1) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have h1r2 : 0 < 1 - r ^ 2 := by linarith
  have hgeom : ∀ a b : ℕ, ∑ t ∈ Finset.Ico a b, r ^ (2 * (t + 1)) ≤ (r ^ 2) ^ a / (1 - r ^ 2) := by
    intro a b
    by_cases hab : a ≤ b
    · have hsum : ∑ t ∈ Finset.Ico a b, r ^ (2 * (t + 1)) =
          (r ^ 2) ^ (a + 1) * ∑ j ∈ Finset.range (b - a), (r ^ 2) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun t _ => t - a) ?_ ?_ ?_ ?_
        · intro t ht; simp only [Finset.mem_Ico] at ht; exact Finset.mem_range.mpr (by omega)
        · intro t1 ht1 t2 ht2 h; simp only [Finset.mem_Ico] at ht1 ht2; omega
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨a + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro t ht
          simp only [Finset.mem_Ico] at ht
          rw [← pow_add, ← pow_mul]
          congr 1
          omega
      rw [hsum, geom_sum_eq hr2_lt.ne]
      have hnum : (1 - (r ^ 2) ^ (b - a)) / (1 - r ^ 2) ≤ 1 / (1 - r ^ 2) := by
        have hpos : 0 ≤ (r ^ 2) ^ (b - a) := pow_nonneg hr2.le _
        exact div_le_div_of_nonneg_right (by linarith) h1r2.le
      have hpow_le : (r ^ 2) ^ (a + 1) ≤ (r ^ 2) ^ a := by
        rw [pow_succ]; nlinarith [pow_nonneg hr2.le a]
      calc
        (r ^ 2) ^ (a + 1) * (((r ^ 2) ^ (b - a) - 1) / (r ^ 2 - 1))
          = (r ^ 2) ^ (a + 1) * ((1 - (r ^ 2) ^ (b - a)) / (1 - r ^ 2)) := by
            congr 1; field_simp [h1r2.ne', (show r ^ 2 - 1 ≠ 0 by linarith)]; ring
        _ ≤ (r ^ 2) ^ (a + 1) * (1 / (1 - r ^ 2)) :=
            mul_le_mul_of_nonneg_left hnum (pow_nonneg hr2.le _)
        _ ≤ (r ^ 2) ^ a * (1 / (1 - r ^ 2)) :=
            mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = (r ^ 2) ^ a / (1 - r ^ 2) := by ring
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      positivity
  have ht0 : Tendsto (fun k : ℕ => (r ^ 2) ^ k / (1 - r ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr2.le hr2_lt).div_const (1 - r ^ 2)
  have ht1 : Tendsto (fun N : ℕ => 1 - (r ^ 2) ^ (N + 1 - m.natAbs) / (1 - r ^ 2)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun N : ℕ => N + 1 - m.natAbs) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b + m.natAbs, fun n hn => by omega⟩
    simpa using tendsto_const_nhds.sub (ht0.comp hsub)
  have ht2 : Tendsto (fun N : ℕ => 1 - (r ^ 2) ^ (N + 1 + m.natAbs) / (1 - r ^ 2)) atTop (𝓝 1) := by
    have hadd : Tendsto (fun N : ℕ => N + 1 + m.natAbs) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    simpa using tendsto_const_nhds.sub (ht0.comp hadd)
  have hprod_t : Tendsto (fun N : ℕ =>
      (1 - (r ^ 2) ^ (N + 1 - m.natAbs) / (1 - r ^ 2)) *
      (1 - (r ^ 2) ^ (N + 1 + m.natAbs) / (1 - r ^ 2))) atTop (𝓝 1) := by
    simpa using ht1.mul ht2
  have hlow' : ∀ᶠ N : ℕ in atTop,
      (1 - (r ^ 2) ^ (N + 1 - m.natAbs) / (1 - r ^ 2)) *
      (1 - (r ^ 2) ^ (N + 1 + m.natAbs) / (1 - r ^ 2)) ≤ dCoeff r (N + 1) m := by
    have hpos1 : ∀ᶠ N : ℕ in atTop, 0 ≤ 1 - (r ^ 2) ^ (N + 1 - m.natAbs) / (1 - r ^ 2) :=
      ht1.eventually (Ici_mem_nhds zero_lt_one)
    have hpos2 : ∀ᶠ N : ℕ in atTop, 0 ≤ 1 - (r ^ 2) ^ (N + 1 + m.natAbs) / (1 - r ^ 2) :=
      ht2.eventually (Ici_mem_nhds zero_lt_one)
    filter_upwards [eventually_ge_atTop m.natAbs, hpos1, hpos2] with N hN h1 h2
    have hm : m.natAbs ≤ N + 1 := by omega
    simp only [dCoeff, if_pos hm]
    have hp1 : 1 - (r ^ 2) ^ (N + 1 - m.natAbs) / (1 - r ^ 2) ≤
        ∏ t ∈ Finset.Ico (N + 1 - m.natAbs) (N + 1), (1 - r ^ (2 * (t + 1))) := by
      refine le_trans ?_ (one_sub_sum_le_prod_one_sub _ _
        (fun t _ => pow_nonneg hr0.le _)
        (fun t _ => (pow_lt_one₀ hr0.le hr1 (by omega)).le))
      linarith [hgeom (N + 1 - m.natAbs) (N + 1)]
    have hp2 : 1 - (r ^ 2) ^ (N + 1 + m.natAbs) / (1 - r ^ 2) ≤
        ∏ t ∈ Finset.Ico (N + 1 + m.natAbs) (2 * (N + 1)), (1 - r ^ (2 * (t + 1))) := by
      refine le_trans ?_ (one_sub_sum_le_prod_one_sub _ _
        (fun t _ => pow_nonneg hr0.le _)
        (fun t _ => (pow_lt_one₀ hr0.le hr1 (by omega)).le))
      linarith [hgeom (N + 1 + m.natAbs) (2 * (N + 1))]
    exact mul_le_mul hp1 hp2 h2 (le_trans h1 hp1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod_t tendsto_const_nhds hlow'
    (Eventually.of_forall fun N => dCoeff_le_one hr0 hr1 (N + 1) m)

private lemma summable_zpow_mul_rpow_sq {r z : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hz : z ≠ 0) :
    Summable (fun m : ℤ => |z ^ m * r ^ (m.natAbs ^ 2)|) := by
  have hnat : ∀ w : ℝ, 0 < w → Summable (fun n : ℕ => w ^ n * r ^ (n ^ 2)) := by
    intro w hw
    have hlim : Tendsto (fun n : ℕ => w * r ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul w
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (1 / 2) (by norm_num))
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_geometric_two).comp_injective (add_left_injective N))
    have hle : w * r ^ (n + N) ≤ 1 / 2 := (hN (n + N) (by omega)).le
    have hpow : (w * r ^ (n + N)) ^ (n + N) ≤ (1 / 2 : ℝ) ^ (n + N) :=
      pow_le_pow_left₀ (by positivity) hle _
    rw [mul_pow, ← pow_mul, ← sq] at hpow
    exact hpow
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · refine (hnat |z| (abs_pos.mpr hz)).congr fun n => ?_
    simp [abs_mul, abs_pow, abs_of_pos hr0]
  · refine (hnat |z|⁻¹ (inv_pos.mpr (abs_pos.mpr hz))).congr fun n => ?_
    simp [abs_mul, abs_of_pos hr0, zpow_neg, zpow_natCast, inv_pow]

private theorem jacobi_triple_product {r z : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hz : z ≠ 0) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N,
      (1 - r ^ (2 * (n + 1))) * (1 + z * r ^ (2 * n + 1)) * (1 + z⁻¹ * r ^ (2 * n + 1)))
      atTop (𝓝 (∑' m : ℤ, z ^ m * r ^ (m.natAbs ^ 2))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hdom : Tendsto (fun N : ℕ => ∑' m : ℤ, dCoeff r (N + 1) m * z ^ m * r ^ (m.natAbs ^ 2))
      atTop (𝓝 (∑' m : ℤ, z ^ m * r ^ (m.natAbs ^ 2))) := by
    refine tendsto_tsum_of_dominated_convergence (summable_zpow_mul_rpow_sq hr0 hr1 hz) ?_ ?_
    · intro m
      have h := (tendsto_dCoeff_one hr0 hr1 m).mul_const (z ^ m * r ^ (m.natAbs ^ 2))
      simpa [mul_assoc] using h
    · refine Eventually.of_forall fun N m => ?_
      rw [Real.norm_eq_abs, mul_assoc, abs_mul,
        abs_of_nonneg (dCoeff_nonneg hr0 hr1 (N + 1) m)]
      exact mul_le_of_le_one_left (abs_nonneg _) (dCoeff_le_one hr0 hr1 (N + 1) m)
  exact hdom.congr fun N => (jtp_finite_eq hr0 hr1 hz N).symm

/-! ### Step 2: Euler's pentagonal number theorem and Jacobi product identities -/

private noncomputable def eulerPhi (r : ℝ) : ℝ :=
  limUnder atTop (fun N : ℕ => ∏ m ∈ Finset.range N, (1 - r ^ (m + 1)))

private noncomputable def theta3 (r : ℝ) : ℝ :=
  ∑' n : ℤ, r ^ (n.natAbs ^ 2)

private noncomputable def theta4 (r : ℝ) : ℝ :=
  ∑' n : ℤ, (-1 : ℝ) ^ n.natAbs * r ^ (n.natAbs ^ 2)

private noncomputable def theta2 (r : ℝ) : ℝ :=
  2 * r ^ (1 / 4 : ℝ) * ∑' n : ℕ, r ^ (n * (n + 1))

private lemma tendsto_eulerPhi_and_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => ∏ m ∈ Finset.range N, (1 - r ^ (m + 1))) atTop (𝓝 (eulerPhi r)) ∧
      0 < eulerPhi r := by
  let P : ℕ → ℝ := fun N => ∏ m ∈ Finset.range N, (1 - r ^ (m + 1))
  have hPpos : ∀ N, 0 < P N := fun N =>
    Finset.prod_pos fun m _ => by
      have : r ^ (m + 1) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
      linarith
  have hPanti : Antitone P := by
    refine antitone_nat_of_succ_le fun N => ?_
    change P (N + 1) ≤ P N
    rw [show P (N + 1) = P N * (1 - r ^ (N + 1)) from Finset.prod_range_succ _ N]
    exact mul_le_of_le_one_right (hPpos N).le (by linarith [pow_nonneg hr0.le (N + 1)])
  have h1r : 0 < 1 - r := by linarith
  have hlim0 : Tendsto (fun K : ℕ => r ^ (K + 1) / (1 - r)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (tendsto_add_atTop_nat 1)
    simpa using h.div_const (1 - r)
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp hlim0).2 (1 / 2) (by norm_num))
  have hK' : r ^ (K + 1) / (1 - r) ≤ 1 / 2 := (hK K le_rfl).le
  have hbound : ∀ N, P K / 2 ≤ P N := by
    intro N
    by_cases hle : N ≤ K
    · linarith [hPanti hle, hPpos K]
    · push Not at hle
      have hsplit : P N = P K * ∏ m ∈ Finset.Ico K N, (1 - r ^ (m + 1)) :=
        (Finset.prod_range_mul_prod_Ico (fun m => 1 - r ^ (m + 1)) hle.le).symm
      have hsum : ∑ m ∈ Finset.Ico K N, r ^ (m + 1) ≤ r ^ (K + 1) / (1 - r) := by
        have hrew : ∑ m ∈ Finset.Ico K N, r ^ (m + 1) =
            r ^ (K + 1) * ∑ j ∈ Finset.range (N - K), r ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun m _ => m - K) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr (by omega)
          · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_Ico] at hm1 hm2; omega
          · intro j hj; simp only [Finset.mem_range] at hj
            exact ⟨K + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm
            simp only [Finset.mem_Ico] at hm
            rw [← pow_add]
            congr 1
            omega
        rw [hrew, geom_sum_eq hr1.ne]
        have hpos : 0 ≤ r ^ (N - K) := pow_nonneg hr0.le _
        have hdiv : (r ^ (N - K) - 1) / (r - 1) = (1 - r ^ (N - K)) / (1 - r) := by
          field_simp [h1r.ne', (show r - 1 ≠ 0 by linarith)]; ring
        rw [hdiv]
        have hle1 : (1 - r ^ (N - K)) / (1 - r) ≤ 1 / (1 - r) :=
          div_le_div_of_nonneg_right (by linarith) h1r.le
        calc
          r ^ (K + 1) * ((1 - r ^ (N - K)) / (1 - r))
            ≤ r ^ (K + 1) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hle1 (pow_nonneg hr0.le _)
          _ = r ^ (K + 1) / (1 - r) := by ring
      have htail : 1 / 2 ≤ ∏ m ∈ Finset.Ico K N, (1 - r ^ (m + 1)) := by
        have h1 := one_sub_sum_le_prod_one_sub (Finset.Ico K N) (fun m => r ^ (m + 1))
          (fun m _ => pow_nonneg hr0.le _) (fun m _ => (pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero m)).le)
        linarith
      rw [hsplit]
      nlinarith [hPpos K]
  have hbdd : BddBelow (Set.range P) := ⟨P K / 2, by rintro _ ⟨N, rfl⟩; exact hbound N⟩
  have ht : Tendsto P atTop (𝓝 (⨅ N, P N)) := tendsto_atTop_ciInf hPanti hbdd
  have hlim_eq : eulerPhi r = ⨅ N, P N := ht.limUnder_eq
  refine ⟨hlim_eq ▸ ht, ?_⟩
  rw [hlim_eq]
  have hle_inf : P K / 2 ≤ ⨅ N, P N := le_ciInf hbound
  linarith [hPpos K]

private lemma tendsto_eulerPhi {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => ∏ m ∈ Finset.range N, (1 - r ^ (m + 1))) atTop (𝓝 (eulerPhi r)) :=
  (tendsto_eulerPhi_and_pos hr0 hr1).1

private lemma eulerPhi_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < eulerPhi r :=
  (tendsto_eulerPhi_and_pos hr0 hr1).2

private lemma neg_one_zpow_eq_natAbs (m : ℤ) : (-1 : ℝ) ^ m = (-1 : ℝ) ^ m.natAbs := by
  rcases Int.natAbs_eq m with h | h
  · conv_lhs => rw [h]
    rw [zpow_natCast]
  · conv_lhs => rw [h]
    rw [zpow_neg, zpow_natCast]
    rcases Nat.even_or_odd m.natAbs with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, pow_mul]; norm_num
    · rw [hk, pow_succ, pow_mul]; norm_num

private lemma pent_mul_even (m : ℤ) : 2 ∣ m * (3 * m - 1) := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) - 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 1), by ring⟩

private lemma pent_mul_nonneg (m : ℤ) : 0 ≤ m * (3 * m - 1) := by
  by_cases h : m ≤ 0
  · have : 3 * m - 1 ≤ 0 := by omega
    exact mul_nonneg_of_nonpos_of_nonpos h this
  · have : 1 ≤ m := by omega
    have : 0 ≤ 3 * m - 1 := by omega
    exact mul_nonneg (by omega) this

private def pent (m : ℤ) : ℕ := (m * (3 * m - 1) / 2).toNat

private lemma two_mul_pent (m : ℤ) : 2 * (pent m : ℤ) = m * (3 * m - 1) := by
  unfold pent
  have h0 : 0 ≤ m * (3 * m - 1) / 2 := Int.ediv_nonneg (pent_mul_nonneg m) (by norm_num)
  rw [Int.toNat_of_nonneg h0]
  exact Int.mul_ediv_cancel' (pent_mul_even m)

private lemma pent_injective : Function.Injective pent := by
  intro m1 m2 h
  have h2 : m1 * (3 * m1 - 1) = m2 * (3 * m2 - 1) := by
    rw [← two_mul_pent m1, ← two_mul_pent m2, h]
  have hfac : (m1 - m2) * (3 * (m1 + m2) - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h3
  · omega
  · omega

private lemma natAbs_sq_cast_int (m : ℤ) : ((m.natAbs ^ 2 : ℕ) : ℤ) = m ^ 2 := by
  push_cast
  exact sq_abs m

private lemma natAbs_sq_cast_real (m : ℤ) : ((m.natAbs ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by
  rw [← Int.cast_natCast, natAbs_sq_cast_int]
  push_cast
  rfl

private lemma euler_pentagonal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    eulerPhi q = ∑' m : ℤ, (-1 : ℝ) ^ m.natAbs * q ^ (pent m) := by
  set r : ℝ := q ^ (3 / 2 : ℝ)
  set z : ℝ := -(q ^ (-1 / 2 : ℝ))
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr1 : r < 1 := Real.rpow_lt_one hq0.le hq1 (by norm_num)
  have hz : z ≠ 0 := neg_ne_zero.mpr (Real.rpow_pos_of_pos hq0 _).ne'
  have hjtp := jacobi_triple_product hr0 hr1 hz
  have hterm_lhs : ∀ n : ℕ,
      (1 - r ^ (2 * (n + 1))) * (1 + z * r ^ (2 * n + 1)) * (1 + z⁻¹ * r ^ (2 * n + 1)) =
        (1 - q ^ (3 * n + 1)) * (1 - q ^ (3 * n + 2)) * (1 - q ^ (3 * n + 3)) := by
    intro n
    have h1 : r ^ (2 * (n + 1)) = q ^ (3 * n + 3) := by
      rw [← Real.rpow_natCast r, ← Real.rpow_mul hq0.le, ← Real.rpow_natCast q]
      congr 1; push_cast; ring
    have h2 : z * r ^ (2 * n + 1) = -(q ^ (3 * n + 1)) := by
      simp only [z, r, neg_mul]
      congr 1
      rw [← Real.rpow_natCast (q ^ (3 / 2 : ℝ)), ← Real.rpow_mul hq0.le,
        ← Real.rpow_add hq0, ← Real.rpow_natCast q]
      congr 1; push_cast; ring
    have h3 : z⁻¹ * r ^ (2 * n + 1) = -(q ^ (3 * n + 2)) := by
      have hzinv : z⁻¹ = -(q ^ (1 / 2 : ℝ)) := by
        simp only [z, inv_neg, ← Real.rpow_neg hq0.le]
        norm_num
      rw [hzinv, neg_mul]
      congr 1
      rw [← Real.rpow_natCast (q ^ (3 / 2 : ℝ)), ← Real.rpow_mul hq0.le,
        ← Real.rpow_add hq0, ← Real.rpow_natCast q]
      congr 1; push_cast; ring
    rw [h1, h2, h3]
    ring
  have hprod3 : ∀ N : ℕ,
      ∏ n ∈ Finset.range N,
        (1 - r ^ (2 * (n + 1))) * (1 + z * r ^ (2 * n + 1)) * (1 + z⁻¹ * r ^ (2 * n + 1)) =
      ∏ m ∈ Finset.range (3 * N), (1 - q ^ (m + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, ih, hterm_lhs,
        show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by omega,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
      ring
  have hterm_rhs : ∀ m : ℤ,
      z ^ m * r ^ (m.natAbs ^ 2) = (-1 : ℝ) ^ m.natAbs * q ^ (pent m) := by
    intro m
    have hzpow : z ^ m = (-1 : ℝ) ^ m * (q ^ (-1 / 2 : ℝ)) ^ m := by
      rw [show z = (-1 : ℝ) * q ^ (-1 / 2 : ℝ) by simp [z], mul_zpow]
    rw [hzpow, neg_one_zpow_eq_natAbs, mul_assoc]
    congr 1
    rw [← Real.rpow_intCast (q ^ (-1 / 2 : ℝ)), ← Real.rpow_mul hq0.le,
      ← Real.rpow_natCast r, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0, ← Real.rpow_natCast q]
    congr 1
    have h2p : (2 : ℝ) * (pent m : ℝ) = (m : ℝ) * (3 * (m : ℝ) - 1) := by
      exact_mod_cast two_mul_pent m
    have hsq : ((m.natAbs ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := natAbs_sq_cast_real m
    rw [hsq]
    linarith
  have hlhs_lim : Tendsto (fun N : ℕ => ∏ m ∈ Finset.range (3 * N), (1 - q ^ (m + 1)))
      atTop (𝓝 (eulerPhi q)) :=
    (tendsto_eulerPhi hq0 hq1).comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  have hjtp' := hjtp.congr hprod3
  simp_rw [hterm_rhs] at hjtp'
  exact tendsto_nhds_unique hlhs_lim hjtp'

private lemma lhs_eq_eulerPhi :
    ∑' k : ℕ, OMA.S_oeis_a010815.a k / Real.exp (k * Real.pi) =
      eulerPhi (Real.exp (-Real.pi)) := by
  set q : ℝ := Real.exp (-Real.pi)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  rw [euler_pentagonal hq0 hq1]
  refine tsum_eq_tsum_of_ne_zero_bij (fun m => pent m.1) ?_ ?_ ?_
  · intro m1 m2 h
    exact Subtype.ext (pent_injective h)
  · intro k hk
    simp only [Function.mem_support, ne_eq] at hk
    unfold OMA.S_oeis_a010815.a at hk
    split_ifs at hk with hex
    · obtain ⟨m, hm⟩ := hex
      have hkm : pent m = k := by
        have h2 := two_mul_pent m
        omega
      refine ⟨⟨m, ?_⟩, hkm⟩
      simp only [Function.mem_support, ne_eq]
      exact mul_ne_zero (by rcases Nat.even_or_odd m.natAbs with ⟨t, ht⟩ | ⟨t, ht⟩ <;> simp [ht])
        (pow_pos hq0 _).ne'
    · exact absurd (by simp) hk
  · intro m
    have hex : ∃ n : ℤ, 2 * ((pent m.1 : ℕ) : ℤ) = n * (3 * n - 1) := ⟨m.1, two_mul_pent m.1⟩
    have ha : OMA.S_oeis_a010815.a (pent m.1) = (-1 : ℝ) ^ m.1.natAbs := by
      unfold OMA.S_oeis_a010815.a
      rw [dif_pos hex]
      have hch : Classical.choose hex = m.1 := by
        have h1 := Classical.choose_spec hex
        have h2 := two_mul_pent m.1
        have h3 : pent (Classical.choose hex) = pent m.1 := by
          have h4 := two_mul_pent (Classical.choose hex)
          omega
        exact pent_injective h3
      rw [hch]
    rw [ha, div_eq_mul_inv, ← Real.exp_neg]
    congr 1
    rw [← Real.exp_nat_mul]
    congr 1
    ring

private lemma tendsto_theta4 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N,
      (1 - r ^ (2 * (n + 1))) * (1 - r ^ (2 * n + 1)) ^ 2)
      atTop (𝓝 (theta4 r)) := by
  have hjtp := jacobi_triple_product hr0 hr1 (by norm_num : (-1 : ℝ) ≠ 0)
  have h1 : ∀ N, ∏ n ∈ Finset.range N,
      (1 - r ^ (2 * (n + 1))) * (1 + (-1 : ℝ) * r ^ (2 * n + 1)) *
        (1 + (-1 : ℝ)⁻¹ * r ^ (2 * n + 1)) =
      ∏ n ∈ Finset.range N, (1 - r ^ (2 * (n + 1))) * (1 - r ^ (2 * n + 1)) ^ 2 := by
    intro N
    refine Finset.prod_congr rfl fun n _ => by ring
  have h2 : (∑' m : ℤ, (-1 : ℝ) ^ m * r ^ (m.natAbs ^ 2)) = theta4 r := by
    unfold theta4
    congr 1; funext m
    rw [neg_one_zpow_eq_natAbs]
  rw [h2] at hjtp
  exact hjtp.congr h1

private lemma tendsto_theta3 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N,
      (1 - r ^ (2 * (n + 1))) * (1 + r ^ (2 * n + 1)) ^ 2)
      atTop (𝓝 (theta3 r)) := by
  have hjtp := jacobi_triple_product hr0 hr1 (by norm_num : (1 : ℝ) ≠ 0)
  have h1 : ∀ N, ∏ n ∈ Finset.range N,
      (1 - r ^ (2 * (n + 1))) * (1 + (1 : ℝ) * r ^ (2 * n + 1)) *
        (1 + (1 : ℝ)⁻¹ * r ^ (2 * n + 1)) =
      ∏ n ∈ Finset.range N, (1 - r ^ (2 * (n + 1))) * (1 + r ^ (2 * n + 1)) ^ 2 := by
    intro N
    refine Finset.prod_congr rfl fun n _ => by ring
  have h2 : (∑' m : ℤ, (1 : ℝ) ^ m * r ^ (m.natAbs ^ 2)) = theta3 r := by
    unfold theta3
    simp
  rw [h2] at hjtp
  exact hjtp.congr h1

private def natSumNatEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl n => (n : ℤ)
    | Sum.inr n => -((n : ℤ) + 1)
  invFun m := if 0 ≤ m then Sum.inl m.toNat else Sum.inr ((-m - 1).toNat)
  left_inv
    | Sum.inl n => by simp
    | Sum.inr n => by
      simp
      omega
  right_inv m := by
    by_cases h : 0 ≤ m
    · simp [h, Int.toNat_of_nonneg h]
    · simp only [h, ↓reduceIte]
      have h1 : 0 ≤ -m - 1 := by omega
      rw [Int.toNat_of_nonneg h1]
      omega

private lemma tsum_equiv_sum {α β γ : Type*} (e : α ⊕ β ≃ γ) {f : γ → ℝ} (hf : Summable f) :
    ∑' c : γ, f c = (∑' a : α, f (e (Sum.inl a))) + ∑' b : β, f (e (Sum.inr b)) := by
  rw [← e.tsum_eq]
  have hf' := (e.summable_iff).mpr hf
  exact (hf'.comp_injective Sum.inl_injective).tsum_sum (hf'.comp_injective Sum.inr_injective)

private lemma tsum_int_eq_nat_add_neg_succ {f : ℤ → ℝ} (hf : Summable f) :
    ∑' m : ℤ, f m = (∑' n : ℕ, f n) + ∑' n : ℕ, f (-((n : ℤ) + 1)) :=
  tsum_equiv_sum natSumNatEquivInt hf

private lemma tendsto_theta2 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => 2 * r ^ (1 / 4 : ℝ) * ∏ n ∈ Finset.range N,
      (1 - r ^ (2 * (n + 1))) * (1 + r ^ (2 * (n + 1))) ^ 2)
      atTop (𝓝 (theta2 r)) := by
  have hjtp := jacobi_triple_product hr0 hr1 hr0.ne'
  have hrhs : (∑' m : ℤ, r ^ m * r ^ (m.natAbs ^ 2)) = 2 * ∑' n : ℕ, r ^ (n * (n + 1)) := by
    have hsum : Summable (fun m : ℤ => r ^ m * r ^ (m.natAbs ^ 2)) :=
      (summable_zpow_mul_rpow_sq hr0 hr1 hr0.ne').of_abs
    rw [tsum_int_eq_nat_add_neg_succ hsum]
    have h1 : ∀ n : ℕ, r ^ (n : ℤ) * r ^ ((n : ℤ).natAbs ^ 2) = r ^ (n * (n + 1)) := by
      intro n
      rw [zpow_natCast, Int.natAbs_natCast, ← pow_add]
      congr 1; ring
    have h2 : ∀ n : ℕ, r ^ (-(n + 1 : ℤ)) * r ^ ((-(n + 1 : ℤ)).natAbs ^ 2) = r ^ (n * (n + 1)) := by
      intro n
      have hnat : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
      rw [hnat, ← zpow_natCast r ((n + 1) ^ 2), ← zpow_add₀ hr0.ne',
        show -(n + 1 : ℤ) + ((n + 1) ^ 2 : ℕ) = ((n * (n + 1) : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast]
    simp_rw [h1, h2]
    ring
  rw [hrhs] at hjtp
  have hshift : Tendsto (fun N : ℕ =>
      (∏ n ∈ Finset.range (N + 1),
        (1 - r ^ (2 * (n + 1))) * (1 + r * r ^ (2 * n + 1)) * (1 + r⁻¹ * r ^ (2 * n + 1))) *
      (1 + r ^ (2 * (N + 1))))
      atTop (𝓝 ((2 * ∑' n : ℕ, r ^ (n * (n + 1))) * 1)) := by
    have hlim1 : Tendsto (fun N : ℕ => 1 + r ^ (2 * (N + 1))) atTop (𝓝 1) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp
        (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩ :
          Tendsto (fun N : ℕ => 2 * (N + 1)) atTop atTop)
      simpa using tendsto_const_nhds.add h0
    exact (hjtp.comp (tendsto_add_atTop_nat 1)).mul hlim1
  rw [mul_one] at hshift
  have hprod_eq : ∀ N : ℕ,
      (∏ n ∈ Finset.range (N + 1),
        (1 - r ^ (2 * (n + 1))) * (1 + r * r ^ (2 * n + 1)) * (1 + r⁻¹ * r ^ (2 * n + 1))) *
      (1 + r ^ (2 * (N + 1))) =
      2 * ∏ n ∈ Finset.range (N + 1),
        (1 - r ^ (2 * (n + 1))) * (1 + r ^ (2 * (n + 1))) ^ 2 := by
    intro N
    have hmul1 : ∀ n, r * r ^ (2 * n + 1) = r ^ (2 * (n + 1)) := fun n => by
      rw [← pow_succ']
      congr 1
    have hmul2 : ∀ n, r⁻¹ * r ^ (2 * n + 1) = r ^ (2 * n) := fun n => by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
    simp_rw [hmul1, hmul2, Finset.prod_mul_distrib]
    have htelesc : (∏ n ∈ Finset.range (N + 1), (1 + r ^ (2 * n))) * (1 + r ^ (2 * (N + 1))) =
        2 * ∏ n ∈ Finset.range (N + 1), (1 + r ^ (2 * (n + 1))) := by
      rw [← Finset.prod_range_succ (fun n => 1 + r ^ (2 * n)) (N + 1),
        Finset.prod_range_succ' (fun n => 1 + r ^ (2 * n)) (N + 1)]
      simp only [Nat.mul_zero, pow_zero, show (1 : ℝ) + 1 = 2 by norm_num]
      ring
    simp_rw [sq, Finset.prod_mul_distrib]
    calc
      (∏ x ∈ Finset.range (N + 1), (1 - r ^ (2 * (x + 1)))) *
          (∏ x ∈ Finset.range (N + 1), (1 + r ^ (2 * (x + 1)))) *
          (∏ x ∈ Finset.range (N + 1), (1 + r ^ (2 * x))) *
          (1 + r ^ (2 * (N + 1)))
        = (∏ x ∈ Finset.range (N + 1), (1 - r ^ (2 * (x + 1)))) *
            (∏ x ∈ Finset.range (N + 1), (1 + r ^ (2 * (x + 1)))) *
            ((∏ x ∈ Finset.range (N + 1), (1 + r ^ (2 * x))) * (1 + r ^ (2 * (N + 1)))) := by
          ring
      _ = (∏ x ∈ Finset.range (N + 1), (1 - r ^ (2 * (x + 1)))) *
            (∏ x ∈ Finset.range (N + 1), (1 + r ^ (2 * (x + 1)))) *
            (2 * ∏ x ∈ Finset.range (N + 1), (1 + r ^ (2 * (x + 1)))) := by
          rw [htelesc]
      _ = 2 * ((∏ x ∈ Finset.range (N + 1), (1 - r ^ (2 * (x + 1)))) *
            ((∏ x ∈ Finset.range (N + 1), (1 + r ^ (2 * (x + 1)))) *
              (∏ x ∈ Finset.range (N + 1), (1 + r ^ (2 * (x + 1)))))) := by
          ring
  have hfinal : Tendsto (fun N : ℕ => 2 * r ^ (1 / 4 : ℝ) * ∏ n ∈ Finset.range (N + 1),
      (1 - r ^ (2 * (n + 1))) * (1 + r ^ (2 * (n + 1))) ^ 2)
      atTop (𝓝 (theta2 r)) := by
    have h0 := (hshift.congr hprod_eq).const_mul (r ^ (1 / 4 : ℝ))
    have hlim : r ^ (1 / 4 : ℝ) * (2 * ∑' n : ℕ, r ^ (n * (n + 1))) = theta2 r := by
      unfold theta2; ring
    rw [hlim] at h0
    exact h0.congr fun N => by ring
  exact (tendsto_add_atTop_iff_nat 1).mp hfinal

private lemma eulerPhi_sq_eq_theta4_mul_eulerPhi_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    eulerPhi r ^ 2 = theta4 r * eulerPhi (r ^ 2) := by
  have hr20 : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr21 : r ^ 2 < 1 := by nlinarith
  have hlhs : Tendsto (fun N : ℕ => (∏ m ∈ Finset.range (2 * N), (1 - r ^ (m + 1))) ^ 2)
      atTop (𝓝 (eulerPhi r ^ 2)) :=
    ((tendsto_eulerPhi hr0 hr1).comp
      (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)).pow 2
  have hrhs : Tendsto (fun N : ℕ =>
      (∏ n ∈ Finset.range N, (1 - r ^ (2 * (n + 1))) * (1 - r ^ (2 * n + 1)) ^ 2) *
      (∏ n ∈ Finset.range N, (1 - (r ^ 2) ^ (n + 1))))
      atTop (𝓝 (theta4 r * eulerPhi (r ^ 2))) :=
    (tendsto_theta4 hr0 hr1).mul (tendsto_eulerPhi hr20 hr21)
  have heq : ∀ N : ℕ,
      (∏ m ∈ Finset.range (2 * N), (1 - r ^ (m + 1))) ^ 2 =
      (∏ n ∈ Finset.range N, (1 - r ^ (2 * (n + 1))) * (1 - r ^ (2 * n + 1)) ^ 2) *
      (∏ n ∈ Finset.range N, (1 - (r ^ 2) ^ (n + 1))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
        mul_pow, mul_pow, ih, Finset.prod_range_succ, Finset.prod_range_succ, ← pow_mul]
      have h1 : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
      rw [h1]
      ring
  exact tendsto_nhds_unique hlhs (hrhs.congr fun N => (heq N).symm)

private lemma jacobi_triple_theta_prod {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    theta2 r * theta3 r * theta4 r = 2 * r ^ (1 / 4 : ℝ) * eulerPhi (r ^ 2) ^ 3 := by
  have hr20 : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr21 : r ^ 2 < 1 := by nlinarith
  have hphi2_ne : eulerPhi (r ^ 2) ≠ 0 := (eulerPhi_pos hr20 hr21).ne'
  set A : ℕ → ℝ := fun N => ∏ n ∈ Finset.range N, (1 - (r ^ 2) ^ (n + 1))
  have hA : Tendsto A atTop (𝓝 (eulerPhi (r ^ 2))) := tendsto_eulerPhi hr20 hr21
  have hA2 : Tendsto (fun N => A (2 * N)) atTop (𝓝 (eulerPhi (r ^ 2))) :=
    hA.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  have hlhs := ((tendsto_theta2 hr0 hr1).mul (tendsto_theta3 hr0 hr1)).mul (tendsto_theta4 hr0 hr1)
  have hrhs : Tendsto (fun N : ℕ => 2 * r ^ (1 / 4 : ℝ) * A N * (A (2 * N)) ^ 2)
      atTop (𝓝 (2 * r ^ (1 / 4 : ℝ) * eulerPhi (r ^ 2) ^ 3)) := by
    have h := ((hA.const_mul (2 * r ^ (1 / 4 : ℝ))).mul (hA2.pow 2))
    convert h using 1
    ring
  have heq : ∀ N : ℕ,
      (2 * r ^ (1 / 4 : ℝ) * ∏ n ∈ Finset.range N,
        (1 - r ^ (2 * (n + 1))) * (1 + r ^ (2 * (n + 1))) ^ 2) *
      (∏ n ∈ Finset.range N, (1 - r ^ (2 * (n + 1))) * (1 + r ^ (2 * n + 1)) ^ 2) *
      (∏ n ∈ Finset.range N, (1 - r ^ (2 * (n + 1))) * (1 - r ^ (2 * n + 1)) ^ 2) =
      2 * r ^ (1 / 4 : ℝ) * A N * (A (2 * N)) ^ 2 := by
    intro N
    have hA2_eq : A (2 * N) =
        (∏ n ∈ Finset.range N, (1 - r ^ (4 * n + 2))) *
        (∏ n ∈ Finset.range N, (1 - r ^ (4 * n + 4))) := by
      induction N with
      | zero => simp [A]
      | succ N ih =>
        have hstep : A (2 * (N + 1)) = A (2 * N) * (1 - r ^ (4 * N + 2)) * (1 - r ^ (4 * N + 4)) := by
          simp only [A, show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.prod_range_succ, ← pow_mul]
          congr 2 <;> (congr 2; omega)
        rw [hstep, ih, Finset.prod_range_succ, Finset.prod_range_succ]
        ring
    have hA_eq : A N = ∏ n ∈ Finset.range N, (1 - r ^ (2 * (n + 1))) := by
      refine Finset.prod_congr rfl fun n _ => by rw [← pow_mul]
    have h1 : (∏ n ∈ Finset.range N, (1 - r ^ (2 * (n + 1)))) *
        (∏ n ∈ Finset.range N, (1 + r ^ (2 * (n + 1)))) =
        ∏ n ∈ Finset.range N, (1 - r ^ (4 * n + 4)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ => ?_
      have : r ^ (4 * n + 4) = (r ^ (2 * (n + 1))) ^ 2 := by rw [← pow_mul]; congr 1; omega
      rw [this]; ring
    have h2 : (∏ n ∈ Finset.range N, (1 + r ^ (2 * n + 1))) *
        (∏ n ∈ Finset.range N, (1 - r ^ (2 * n + 1))) =
        ∏ n ∈ Finset.range N, (1 - r ^ (4 * n + 2)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ => ?_
      have : r ^ (4 * n + 2) = (r ^ (2 * n + 1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
      rw [this]; ring
    simp_rw [Finset.prod_mul_distrib, Finset.prod_pow]
    rw [hA2_eq, ← h1, ← h2, hA_eq]
    ring
  exact tendsto_nhds_unique hlhs (hrhs.congr fun N => (heq N).symm)

private lemma theta3_mul_theta4_eq_theta4_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    theta3 r * theta4 r = theta4 (r ^ 2) ^ 2 := by
  have hr20 : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr21 : r ^ 2 < 1 := by nlinarith
  set A : ℕ → ℝ := fun N => ∏ n ∈ Finset.range N, (1 - (r ^ 2) ^ (n + 1))
  have hA : Tendsto A atTop (𝓝 (eulerPhi (r ^ 2))) := tendsto_eulerPhi hr20 hr21
  have hA2 : Tendsto (fun N => A (2 * N)) atTop (𝓝 (eulerPhi (r ^ 2))) :=
    hA.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  have hphi2_ne : eulerPhi (r ^ 2) ≠ 0 := (eulerPhi_pos hr20 hr21).ne'
  have hratio : Tendsto (fun N => (A (2 * N) / A N) ^ 2) atTop (𝓝 1) := by
    have h := (hA2.div hA hphi2_ne).pow 2
    rwa [div_self hphi2_ne, one_pow] at h
  have hlhs : Tendsto (fun N : ℕ =>
      (∏ n ∈ Finset.range N, (1 - r ^ (2 * (n + 1))) * (1 + r ^ (2 * n + 1)) ^ 2) *
      (∏ n ∈ Finset.range N, (1 - r ^ (2 * (n + 1))) * (1 - r ^ (2 * n + 1)) ^ 2) *
      (A (2 * N) / A N) ^ 2)
      atTop (𝓝 (theta3 r * theta4 r)) := by
    have h := ((tendsto_theta3 hr0 hr1).mul (tendsto_theta4 hr0 hr1)).mul hratio
    rwa [mul_one] at h
  have hrhs : Tendsto (fun N : ℕ =>
      (∏ n ∈ Finset.range N, (1 - (r ^ 2) ^ (2 * (n + 1))) * (1 - (r ^ 2) ^ (2 * n + 1)) ^ 2) ^ 2)
      atTop (𝓝 (theta4 (r ^ 2) ^ 2)) :=
    (tendsto_theta4 hr20 hr21).pow 2
  have heq : ∀ N : ℕ,
      (∏ n ∈ Finset.range N, (1 - r ^ (2 * (n + 1))) * (1 + r ^ (2 * n + 1)) ^ 2) *
      (∏ n ∈ Finset.range N, (1 - r ^ (2 * (n + 1))) * (1 - r ^ (2 * n + 1)) ^ 2) *
      (A (2 * N) / A N) ^ 2 =
      (∏ n ∈ Finset.range N, (1 - (r ^ 2) ^ (2 * (n + 1))) * (1 - (r ^ 2) ^ (2 * n + 1)) ^ 2) ^ 2 := by
    intro N
    have hA2_eq : A (2 * N) =
        (∏ n ∈ Finset.range N, (1 - (r ^ 2) ^ (2 * n + 1))) *
        (∏ n ∈ Finset.range N, (1 - (r ^ 2) ^ (2 * (n + 1)))) := by
      induction N with
      | zero => simp [A]
      | succ N ih =>
        have hstep : A (2 * (N + 1)) =
            A (2 * N) * (1 - (r ^ 2) ^ (2 * N + 1)) * (1 - (r ^ 2) ^ (2 * (N + 1))) := by
          simp only [A, show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.prod_range_succ]
        rw [hstep, ih, Finset.prod_range_succ, Finset.prod_range_succ]
        ring
    have hA_ne : A N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => by
      have : (r ^ 2) ^ (n + 1) < 1 := pow_lt_one₀ hr20.le hr21 (by omega)
      linarith
    have hA_eq : A N = ∏ n ∈ Finset.range N, (1 - r ^ (2 * (n + 1))) :=
      Finset.prod_congr rfl fun n _ => by rw [← pow_mul]
    have hcd : (∏ n ∈ Finset.range N, (1 + r ^ (2 * n + 1))) *
        (∏ n ∈ Finset.range N, (1 - r ^ (2 * n + 1))) =
        ∏ n ∈ Finset.range N, (1 - (r ^ 2) ^ (2 * n + 1)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ => ?_
      have : (r ^ 2) ^ (2 * n + 1) = (r ^ (2 * n + 1)) ^ 2 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      rw [this]; ring
    simp_rw [Finset.prod_mul_distrib, Finset.prod_pow]
    rw [div_pow, ← hA_eq, hA2_eq]
    have hcd2 : (∏ x ∈ Finset.range N, (1 + r ^ (2 * x + 1))) ^ 2 *
        (∏ x ∈ Finset.range N, (1 - r ^ (2 * x + 1))) ^ 2 =
        (∏ x ∈ Finset.range N, (1 - (r ^ 2) ^ (2 * x + 1))) ^ 2 := by
      rw [← mul_pow, hcd]
    field_simp [hA_ne]
    calc
      (∏ x ∈ Finset.range N, (1 + r ^ (2 * x + 1))) ^ 2 *
          (∏ x ∈ Finset.range N, (1 - r ^ (2 * x + 1))) ^ 2 *
          (∏ x ∈ Finset.range N, (1 - (r ^ 2) ^ (2 * x + 1))) ^ 2 *
          (∏ x ∈ Finset.range N, (1 - (r ^ 2) ^ (2 * (x + 1)))) ^ 2
        = ((∏ x ∈ Finset.range N, (1 + r ^ (2 * x + 1))) ^ 2 *
            (∏ x ∈ Finset.range N, (1 - r ^ (2 * x + 1))) ^ 2) *
          (∏ x ∈ Finset.range N, (1 - (r ^ 2) ^ (2 * x + 1))) ^ 2 *
          (∏ x ∈ Finset.range N, (1 - (r ^ 2) ^ (2 * (x + 1)))) ^ 2 := by ring
      _ = (∏ x ∈ Finset.range N, (1 - (r ^ 2) ^ (2 * x + 1))) ^ 2 *
          (∏ x ∈ Finset.range N, (1 - (r ^ 2) ^ (2 * x + 1))) ^ 2 *
          (∏ x ∈ Finset.range N, (1 - (r ^ 2) ^ (2 * (x + 1)))) ^ 2 := by rw [hcd2]
      _ = (∏ x ∈ Finset.range N, (1 - (r ^ 2) ^ (2 * x + 1))) ^ 4 *
          (∏ x ∈ Finset.range N, (1 - (r ^ 2) ^ (2 * (x + 1)))) ^ 2 := by ring
  exact tendsto_nhds_unique hlhs (hrhs.congr fun N => (heq N).symm)

/-! ### Step 3: Landen / AGM identities and Poisson summation -/

private lemma summable_theta3 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℤ => r ^ (n.natAbs ^ 2)) := by
  have h := (summable_zpow_mul_rpow_sq hr0 hr1 one_ne_zero).of_abs
  simpa using h

private lemma summable_theta4 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℤ => (-1 : ℝ) ^ n.natAbs * r ^ (n.natAbs ^ 2)) := by
  have h := (summable_zpow_mul_rpow_sq hr0 hr1 (by norm_num : (-1 : ℝ) ≠ 0)).of_abs
  refine h.congr fun n => ?_
  rw [neg_one_zpow_eq_natAbs]

private lemma summable_theta2_nat {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => r ^ (n * (n + 1))) := by
  refine Summable.of_nonneg_of_le (fun n => pow_nonneg hr0.le _) (fun n => ?_)
    (summable_geometric_of_lt_one hr0.le hr1)
  exact pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_mul_of_pos_right n (Nat.succ_pos n))

private lemma theta3_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < theta3 r := by
  have h1 : (1 : ℝ) ≤ theta3 r := by
    have := (summable_theta3 hr0 hr1).le_tsum (0 : ℤ) (fun n _ => pow_nonneg hr0.le _)
    simpa [theta3] using this
  linarith

private lemma theta4_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < theta4 r := by
  have hr20 : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr21 : r ^ 2 < 1 := by nlinarith
  have h := eulerPhi_sq_eq_theta4_mul_eulerPhi_sq hr0 hr1
  have hphi : 0 < eulerPhi r := eulerPhi_pos hr0 hr1
  have hphi2 : 0 < eulerPhi (r ^ 2) := eulerPhi_pos hr20 hr21
  nlinarith

private lemma theta2_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < theta2 r := by
  unfold theta2
  have h1 : (1 : ℝ) ≤ ∑' n : ℕ, r ^ (n * (n + 1)) := by
    have := (summable_theta2_nat hr0 hr1).le_tsum 0 (fun n _ => pow_nonneg hr0.le _)
    simpa using this
  have hr14 : 0 < r ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hr0 _
  nlinarith

private def intEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  invFun m := if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr ((m - 1) / 2)
  left_inv
    | Sum.inl k => by simp
    | Sum.inr k => by simp
  right_inv m := by
    by_cases h : m % 2 = 0
    · simp [h]; omega
    · simp [h]; omega

private lemma theta2_eq_int_sum {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    theta2 r = r ^ (1 / 4 : ℝ) * ∑' k : ℤ, r ^ (k * (k + 1)).toNat := by
  have hsum : Summable (fun k : ℤ => r ^ (k * (k + 1)).toNat) := by
    have h := (summable_zpow_mul_rpow_sq hr0 hr1 hr0.ne').of_abs
    refine h.congr fun k => ?_
    have hnn : 0 ≤ k * (k + 1) := by
      by_cases hk : 0 ≤ k
      · exact mul_nonneg hk (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    rw [← zpow_natCast r (k.natAbs ^ 2), ← zpow_add₀ hr0.ne', ← zpow_natCast r]
    congr 1
    rw [Int.toNat_of_nonneg hnn, natAbs_sq_cast_int]
    ring
  rw [tsum_int_eq_nat_add_neg_succ hsum]
  have h1 : ∀ n : ℕ, r ^ (((n : ℤ) * ((n : ℤ) + 1)).toNat) = r ^ (n * (n + 1)) := by
    intro n
    rw [show ((n : ℤ) * ((n : ℤ) + 1)) = ((n * (n + 1) : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
  have h2 : ∀ n : ℕ, r ^ ((-((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1)).toNat) = r ^ (n * (n + 1)) := by
    intro n
    congr 1
    have : (-((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1)) = ((n * (n + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  simp_rw [h1, h2]
  unfold theta2
  ring

private lemma theta3_eq_theta3_pow4_add_theta2_pow4 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    theta3 r = theta3 (r ^ 4) + theta2 (r ^ 4) := by
  have hr40 : 0 < r ^ 4 := pow_pos hr0 4
  have hr41 : r ^ 4 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
  have hsum : Summable (fun n : ℤ => r ^ (n.natAbs ^ 2)) := summable_theta3 hr0 hr1
  unfold theta3
  rw [tsum_equiv_sum intEvenOddEquiv hsum]
  have heven : ∑' k : ℤ, r ^ ((intEvenOddEquiv (Sum.inl k)).natAbs ^ 2) =
      ∑' k : ℤ, (r ^ 4) ^ (k.natAbs ^ 2) := by
    congr 1; funext k
    change r ^ ((2 * k).natAbs ^ 2) = (r ^ 4) ^ (k.natAbs ^ 2)
    rw [← pow_mul]
    congr 1
    zify
    rw [sq_abs, sq_abs]
    ring
  have hodd : ∑' k : ℤ, r ^ ((intEvenOddEquiv (Sum.inr k)).natAbs ^ 2) = theta2 (r ^ 4) := by
    rw [theta2_eq_int_sum hr40 hr41]
    have hr4_14 : (r ^ 4) ^ (1 / 4 : ℝ) = r := by
      rw [← Real.rpow_natCast r 4, ← Real.rpow_mul hr0.le]
      norm_num
    rw [hr4_14, ← tsum_mul_left]
    congr 1; funext k
    change r ^ ((2 * k + 1).natAbs ^ 2) = r * (r ^ 4) ^ (k * (k + 1)).toNat
    rw [← pow_mul, ← pow_succ']
    congr 1
    have hnn : 0 ≤ k * (k + 1) := by
      by_cases hk : 0 ≤ k
      · exact mul_nonneg hk (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    zify
    rw [sq_abs, Int.toNat_of_nonneg hnn]
    ring
  rw [heven, hodd]

private lemma theta4_eq_theta3_pow4_sub_theta2_pow4 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    theta4 r = theta3 (r ^ 4) - theta2 (r ^ 4) := by
  have hr40 : 0 < r ^ 4 := pow_pos hr0 4
  have hr41 : r ^ 4 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
  have hsum : Summable (fun n : ℤ => (-1 : ℝ) ^ n.natAbs * r ^ (n.natAbs ^ 2)) :=
    summable_theta4 hr0 hr1
  unfold theta4
  rw [tsum_equiv_sum intEvenOddEquiv hsum]
  have heven : ∑' k : ℤ, (-1 : ℝ) ^ (intEvenOddEquiv (Sum.inl k)).natAbs *
      r ^ ((intEvenOddEquiv (Sum.inl k)).natAbs ^ 2) = theta3 (r ^ 4) := by
    unfold theta3
    congr 1; funext k
    change (-1 : ℝ) ^ (2 * k).natAbs * r ^ ((2 * k).natAbs ^ 2) = (r ^ 4) ^ (k.natAbs ^ 2)
    have hsgn : (-1 : ℝ) ^ (2 * k).natAbs = 1 := by
      rw [← neg_one_zpow_eq_natAbs, zpow_mul]
      norm_num
    rw [hsgn, one_mul, ← pow_mul]
    congr 1
    zify
    rw [sq_abs, sq_abs]
    ring
  have hodd : ∑' k : ℤ, (-1 : ℝ) ^ (intEvenOddEquiv (Sum.inr k)).natAbs *
      r ^ ((intEvenOddEquiv (Sum.inr k)).natAbs ^ 2) = -theta2 (r ^ 4) := by
    rw [theta2_eq_int_sum hr40 hr41]
    have hr4_14 : (r ^ 4) ^ (1 / 4 : ℝ) = r := by
      rw [← Real.rpow_natCast r 4, ← Real.rpow_mul hr0.le]
      norm_num
    rw [hr4_14, ← tsum_mul_left, ← tsum_neg]
    congr 1; funext k
    change (-1 : ℝ) ^ (2 * k + 1).natAbs * r ^ ((2 * k + 1).natAbs ^ 2) =
      -(r * (r ^ 4) ^ (k * (k + 1)).toNat)
    have hsgn : (-1 : ℝ) ^ (2 * k + 1).natAbs = -1 := by
      rw [← neg_one_zpow_eq_natAbs, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
      norm_num
    rw [hsgn, neg_one_mul, ← pow_mul, ← pow_succ']
    congr 2
    have hnn : 0 ≤ k * (k + 1) := by
      by_cases hk : 0 ≤ k
      · exact mul_nonneg hk (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    zify
    rw [sq_abs, Int.toNat_of_nonneg hnn]
    ring
  rw [heven, hodd, sub_eq_add_neg]

private def intProdParityEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl p => (p.1 + p.2, p.1 - p.2)
    | Sum.inr p => (p.1 + p.2 + 1, p.1 - p.2)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv
    | Sum.inl (a, b) => by
      have hmod : (a + b + (a - b)) % 2 = 0 := by omega
      dsimp only
      rw [if_pos hmod]
      congr 1; ext <;> omega
    | Sum.inr (a, b) => by
      have hmod : (a + b + 1 + (a - b)) % 2 ≠ 0 := by omega
      dsimp only
      rw [if_neg hmod]
      congr 1; ext <;> omega
  right_inv p := by
    rcases p with ⟨m, n⟩
    dsimp only
    by_cases h : (m + n) % 2 = 0
    · rw [if_pos h]; dsimp only; ext <;> omega
    · rw [if_neg h]; dsimp only; ext <;> omega

private lemma theta3_r2_sq_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    theta3 (r ^ 2) ^ 2 =
      ∑' p : ℤ × ℤ, r ^ ((p.1 + p.2).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) := by
  have hr20 : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr21 : r ^ 2 < 1 := by nlinarith
  have hs3' : Summable (fun n : ℤ => ‖(r ^ 2) ^ (n.natAbs ^ 2)‖) := by
    refine (summable_theta3 hr20 hr21).congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hr20 _)]
  rw [sq, theta3, tsum_mul_tsum_of_summable_norm hs3' hs3']
  congr 1; funext p
  rw [← pow_add, ← pow_mul]
  congr 1
  zify
  rw [sq_abs, sq_abs, sq_abs, sq_abs]
  ring

private lemma theta2_r2_sq_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    theta2 (r ^ 2) ^ 2 =
      ∑' p : ℤ × ℤ, r ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) := by
  have hr20 : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr21 : r ^ 2 < 1 := by nlinarith
  rw [theta2_eq_int_sum hr20 hr21]
  have hr2_14 : ((r ^ 2) ^ (1 / 4 : ℝ)) ^ 2 = r := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hr0.le]
    norm_num
  have hsum_k : Summable (fun k : ℤ => ‖(r ^ 2) ^ (k * (k + 1)).toNat‖) := by
    have h := (summable_zpow_mul_rpow_sq hr20 hr21 hr20.ne').of_abs
    refine h.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hr20 _)]
    have hnn : 0 ≤ k * (k + 1) := by
      by_cases hk : 0 ≤ k
      · exact mul_nonneg hk (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    rw [← zpow_natCast (r ^ 2) (k.natAbs ^ 2), ← zpow_add₀ hr20.ne', ← zpow_natCast (r ^ 2)]
    congr 1
    rw [Int.toNat_of_nonneg hnn, natAbs_sq_cast_int]
    ring
  rw [mul_pow, hr2_14, sq, tsum_mul_tsum_of_summable_norm hsum_k hsum_k, ← tsum_mul_left]
  congr 1; funext p
  rw [← pow_add, ← pow_mul, ← pow_succ']
  congr 1
  have hnn1 : 0 ≤ p.1 * (p.1 + 1) := by
    by_cases hk : 0 ≤ p.1
    · exact mul_nonneg hk (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hnn2 : 0 ≤ p.2 * (p.2 + 1) := by
    by_cases hk : 0 ≤ p.2
    · exact mul_nonneg hk (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  zify
  rw [sq_abs, sq_abs, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2]
  ring

private lemma theta3_sq_landen {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    theta3 r ^ 2 = theta3 (r ^ 2) ^ 2 + theta2 (r ^ 2) ^ 2 := by
  have hs3 : Summable (fun n : ℤ => ‖r ^ (n.natAbs ^ 2)‖) := by
    refine (summable_theta3 hr0 hr1).congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hr0 _)]
  have hprod3 : Summable (fun p : ℤ × ℤ => r ^ (p.1.natAbs ^ 2) * r ^ (p.2.natAbs ^ 2)) :=
    Summable.mul_of_nonneg (f := fun n : ℤ => r ^ (n.natAbs ^ 2)) (g := fun n : ℤ => r ^ (n.natAbs ^ 2))
      (summable_theta3 hr0 hr1) (summable_theta3 hr0 hr1)
      (fun n => pow_nonneg hr0.le _) (fun n => pow_nonneg hr0.le _)
  have hsq3_prod : theta3 r ^ 2 = ∑' p : ℤ × ℤ, r ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    rw [sq, theta3, tsum_mul_tsum_of_summable_norm hs3 hs3]
    congr 1; funext p; rw [pow_add]
  have hsum3_prod : Summable (fun p : ℤ × ℤ => r ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) :=
    hprod3.congr fun p => (pow_add r _ _).symm
  rw [hsq3_prod, tsum_equiv_sum intProdParityEquiv hsum3_prod,
    theta3_r2_sq_eq hr0 hr1, theta2_r2_sq_eq hr0 hr1]
  rfl

private lemma theta4_sq_landen {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    theta4 r ^ 2 = theta3 (r ^ 2) ^ 2 - theta2 (r ^ 2) ^ 2 := by
  have hs4 : Summable (fun n : ℤ => ‖(-1 : ℝ) ^ n.natAbs * r ^ (n.natAbs ^ 2)‖) := by
    refine (summable_theta3 hr0 hr1).congr fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos hr0 _)]
  have hprod4 : Summable (fun p : ℤ × ℤ =>
      ((-1 : ℝ) ^ p.1.natAbs * r ^ (p.1.natAbs ^ 2)) *
      ((-1 : ℝ) ^ p.2.natAbs * r ^ (p.2.natAbs ^ 2))) := by
    refine Summable.of_norm ?_
    have hpos : Summable (fun p : ℤ × ℤ => r ^ (p.1.natAbs ^ 2) * r ^ (p.2.natAbs ^ 2)) :=
      Summable.mul_of_nonneg (f := fun n : ℤ => r ^ (n.natAbs ^ 2)) (g := fun n : ℤ => r ^ (n.natAbs ^ 2))
        (summable_theta3 hr0 hr1) (summable_theta3 hr0 hr1)
        (fun n => pow_nonneg hr0.le _) (fun n => pow_nonneg hr0.le _)
    refine hpos.congr fun p => ?_
    simp [abs_of_pos hr0]
  have hterm : ∀ p : ℤ × ℤ,
      ((-1 : ℝ) ^ p.1.natAbs * r ^ (p.1.natAbs ^ 2)) *
        ((-1 : ℝ) ^ p.2.natAbs * r ^ (p.2.natAbs ^ 2)) =
      (-1 : ℝ) ^ (p.1 + p.2) * r ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := fun p => by
    rw [mul_mul_mul_comm, ← neg_one_zpow_eq_natAbs, ← neg_one_zpow_eq_natAbs,
      ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← pow_add]
  have hsq4_prod : theta4 r ^ 2 =
      ∑' p : ℤ × ℤ, (-1 : ℝ) ^ (p.1 + p.2) * r ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2) := by
    rw [sq, theta4, tsum_mul_tsum_of_summable_norm hs4 hs4]
    congr 1; funext p; exact hterm p
  have hsum4_prod : Summable (fun p : ℤ × ℤ =>
      (-1 : ℝ) ^ (p.1 + p.2) * r ^ (p.1.natAbs ^ 2 + p.2.natAbs ^ 2)) :=
    hprod4.congr hterm
  rw [hsq4_prod, tsum_equiv_sum intProdParityEquiv hsum4_prod]
  have hev : (∑' p : ℤ × ℤ, (-1 : ℝ) ^ ((intProdParityEquiv (Sum.inl p)).1 + (intProdParityEquiv (Sum.inl p)).2) *
      r ^ ((intProdParityEquiv (Sum.inl p)).1.natAbs ^ 2 + (intProdParityEquiv (Sum.inl p)).2.natAbs ^ 2)) =
      theta3 (r ^ 2) ^ 2 := by
    rw [theta3_r2_sq_eq hr0 hr1]
    congr 1; funext p
    change (-1 : ℝ) ^ ((p.1 + p.2) + (p.1 - p.2)) *
      r ^ ((p.1 + p.2).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) =
      r ^ ((p.1 + p.2).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2)
    have hsgn : (-1 : ℝ) ^ ((p.1 + p.2) + (p.1 - p.2)) = 1 := by
      rw [show (p.1 + p.2) + (p.1 - p.2) = 2 * p.1 by ring, zpow_mul]
      norm_num
    rw [hsgn, one_mul]
  have hod : (∑' p : ℤ × ℤ, (-1 : ℝ) ^ ((intProdParityEquiv (Sum.inr p)).1 + (intProdParityEquiv (Sum.inr p)).2) *
      r ^ ((intProdParityEquiv (Sum.inr p)).1.natAbs ^ 2 + (intProdParityEquiv (Sum.inr p)).2.natAbs ^ 2)) =
      -(theta2 (r ^ 2) ^ 2) := by
    rw [theta2_r2_sq_eq hr0 hr1, ← tsum_neg]
    congr 1; funext p
    change (-1 : ℝ) ^ ((p.1 + p.2 + 1) + (p.1 - p.2)) *
      r ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2) =
      -(r ^ ((p.1 + p.2 + 1).natAbs ^ 2 + (p.1 - p.2).natAbs ^ 2))
    have hsgn : (-1 : ℝ) ^ ((p.1 + p.2 + 1) + (p.1 - p.2)) = -1 := by
      rw [show (p.1 + p.2 + 1) + (p.1 - p.2) = 2 * p.1 + 1 by ring,
        zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
      norm_num
    rw [hsgn, neg_one_mul]
  rw [hev, hod, sub_eq_add_neg]

private lemma theta3_sq_add_theta4_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    theta3 r ^ 2 + theta4 r ^ 2 = 2 * theta3 (r ^ 2) ^ 2 := by
  linarith [theta3_sq_landen hr0 hr1, theta4_sq_landen hr0 hr1]

private lemma theta3_sq_sub_theta4_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    theta3 r ^ 2 - theta4 r ^ 2 = 2 * theta2 (r ^ 2) ^ 2 := by
  linarith [theta3_sq_landen hr0 hr1, theta4_sq_landen hr0 hr1]

private lemma theta_at_exp_neg_pi_ratios :
    let q := Real.exp (-Real.pi)
    theta3 q ^ 2 = Real.sqrt 2 * theta4 q ^ 2 ∧ theta2 q = theta4 q := by
  set q : ℝ := Real.exp (-Real.pi)
  set r : ℝ := Real.exp (-(Real.pi / 2))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hr2 : r ^ 2 = q := by
    simp only [r, q, sq, ← Real.exp_add]
    congr 1; ring
  have hr4 : r ^ 4 = Real.exp (-2 * Real.pi) := by
    simp only [r, ← Real.exp_nat_mul]
    congr 1; ring
  have hpoisson : theta3 r = Real.sqrt 2 * theta3 (r ^ 4) := by
    have hp := Real.tsum_exp_neg_mul_int_sq (a := (2 : ℝ)) (by norm_num)
    have h1 : theta3 (r ^ 4) = ∑' n : ℤ, Real.exp (-Real.pi * 2 * (n : ℝ) ^ 2) := by
      unfold theta3
      rw [hr4]
      congr 1; funext n
      rw [← Real.exp_nat_mul]
      congr 1
      have hsq : ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := natAbs_sq_cast_real n
      rw [hsq]; ring
    have h2 : theta3 r = ∑' n : ℤ, Real.exp (-Real.pi / 2 * (n : ℝ) ^ 2) := by
      unfold theta3
      congr 1; funext n
      simp only [r, ← Real.exp_nat_mul]
      congr 1
      have hsq : ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := natAbs_sq_cast_real n
      rw [hsq]; ring
    rw [h1, h2]
    have hmul := congrArg (Real.sqrt 2 * ·) hp
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hcancel : Real.sqrt 2 * (1 / (2 : ℝ) ^ (1 / 2 : ℝ)) = 1 := by
      rw [← Real.sqrt_eq_rpow]
      field_simp [hs2]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul.symm
  have hsplit3 := theta3_eq_theta3_pow4_add_theta2_pow4 hr0 hr1
  have hsplit4 := theta4_eq_theta3_pow4_sub_theta2_pow4 hr0 hr1
  have ht4r : theta4 r = (2 - Real.sqrt 2) * theta3 (r ^ 4) := by linarith
  have hL1 := theta3_sq_add_theta4_sq hr0 hr1
  have hL2 := theta3_sq_sub_theta4_sq hr0 hr1
  have hL3 := theta3_mul_theta4_eq_theta4_sq hr0 hr1
  rw [hr2] at hL1 hL2 hL3
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h3q : theta3 q ^ 2 = (4 - 2 * Real.sqrt 2) * theta3 (r ^ 4) ^ 2 := by
    rw [hpoisson, ht4r] at hL1
    nlinarith [hs2sq]
  have h4q : theta4 q ^ 2 = (2 * Real.sqrt 2 - 2) * theta3 (r ^ 4) ^ 2 := by
    rw [hpoisson, ht4r] at hL3
    nlinarith [hs2sq]
  have h2q : theta2 q ^ 2 = (2 * Real.sqrt 2 - 2) * theta3 (r ^ 4) ^ 2 := by
    rw [hpoisson, ht4r] at hL2
    nlinarith [hs2sq]
  constructor
  · rw [h3q, h4q]
    nlinarith [hs2sq]
  · have hsq_eq : theta2 q ^ 2 = theta4 q ^ 2 := by rw [h2q, h4q]
    have h2pos : 0 < theta2 q := theta2_pos hq0 hq1
    have h4pos : 0 < theta4 q := theta4_pos hq0 hq1
    nlinarith

private lemma tendsto_theta3_pow_two_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun k : ℕ => theta3 (r ^ (2 ^ k))) atTop (𝓝 1) := by
  have hdom : Tendsto (fun k : ℕ => ∑' n : ℤ, (r ^ (2 ^ k)) ^ (n.natAbs ^ 2))
      atTop (𝓝 (∑' n : ℤ, if n = 0 then (1 : ℝ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_theta3 hr0 hr1) ?_ ?_
    · intro n
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ↓reduceIte]
        have hpos : 0 < n.natAbs ^ 2 := by
          have : 0 < n.natAbs := Int.natAbs_pos.mpr hn
          positivity
        have hpow : ∀ k : ℕ, (r ^ (2 ^ k)) ^ (n.natAbs ^ 2) = r ^ (2 ^ k * n.natAbs ^ 2) :=
          fun k => by rw [← pow_mul]
        simp_rw [hpow]
        refine (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp ?_
        refine tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => ?_⟩
        have h2k : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self)
        calc b ≤ k := hk
          _ ≤ 2 ^ k := h2k
          _ = 2 ^ k * 1 := (mul_one _).symm
          _ ≤ 2 ^ k * n.natAbs ^ 2 := Nat.mul_le_mul_left _ hpos
    · refine Eventually.of_forall fun k n => ?_
      rw [Real.norm_eq_abs, abs_of_pos (pow_pos (pow_pos hr0 _) _), ← pow_mul]
      exact pow_le_pow_of_le_one hr0.le hr1.le
        (Nat.le_mul_of_pos_left _ (pow_pos zero_lt_two k))
  have h1 : (∑' n : ℤ, if n = 0 then (1 : ℝ) else 0) = 1 := by simp
  rw [h1] at hdom
  exact hdom

private lemma coe_nnreal_sqrt (x : ℝ≥0) : ((NNReal.sqrt x : ℝ≥0) : ℝ) = Real.sqrt (x : ℝ) := by
  rw [← Real.sqrt_sq (NNReal.coe_nonneg _), ← NNReal.coe_pow, NNReal.sq_sqrt]

private lemma nnreal_agm_mul_left (c a b : ℝ≥0) :
    NNReal.agm (c * a) (c * b) = c * NNReal.agm a b := by
  have hseq : ∀ n : ℕ,
      NNReal.agmSequences (c * a) (c * b) n =
        (c * (NNReal.agmSequences a b n).1, c * (NNReal.agmSequences a b n).2) := by
    intro n
    induction n with
    | zero =>
      simp only [NNReal.agmSequences_zero]
      ext
      · simp only [coe_nnreal_sqrt, NNReal.coe_mul]
        have : (c : ℝ) * (a : ℝ) * ((c : ℝ) * (b : ℝ)) = (c : ℝ) ^ 2 * ((a : ℝ) * (b : ℝ)) := by ring
        rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg c)]
      · simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
        ring
    | succ n ih =>
      rw [NNReal.agmSequences_succ', NNReal.agmSequences_succ', ih]
      ext
      · simp only [coe_nnreal_sqrt, NNReal.coe_mul]
        have : (c : ℝ) * ((NNReal.agmSequences a b n).1 : ℝ) *
            ((c : ℝ) * ((NNReal.agmSequences a b n).2 : ℝ)) =
            (c : ℝ) ^ 2 * (((NNReal.agmSequences a b n).1 : ℝ) *
              ((NNReal.agmSequences a b n).2 : ℝ)) := by ring
        rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg c)]
      · simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
        ring
  have h1 : Tendsto (fun n => (NNReal.agmSequences (c * a) (c * b) n).1) atTop
      (𝓝 (NNReal.agm (c * a) (c * b))) := NNReal.tendsto_agmSequences_fst_agm
  have h2 : Tendsto (fun n => c * (NNReal.agmSequences a b n).1) atTop
      (𝓝 (c * NNReal.agm a b)) :=
    (NNReal.tendsto_agmSequences_fst_agm).const_mul c
  exact tendsto_nhds_unique (h1.congr fun n => congrArg Prod.fst (hseq n)) h2

private lemma agm_theta4_sq_theta3_sq_eq_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ((NNReal.agm ⟨theta4 r ^ 2, sq_nonneg _⟩ ⟨theta3 r ^ 2, sq_nonneg _⟩ : ℝ≥0) : ℝ) = 1 := by
  set a0 : ℝ≥0 := ⟨theta4 r ^ 2, sq_nonneg _⟩
  set b0 : ℝ≥0 := ⟨theta3 r ^ 2, sq_nonneg _⟩
  have hseq : ∀ k : ℕ,
      (((NNReal.agmSequences a0 b0 k).1 : ℝ≥0) : ℝ) = theta4 (r ^ (2 ^ (k + 1))) ^ 2 ∧
      (((NNReal.agmSequences a0 b0 k).2 : ℝ≥0) : ℝ) = theta3 (r ^ (2 ^ (k + 1))) ^ 2 := by
    intro k
    induction k with
    | zero =>
      rw [NNReal.agmSequences_zero]
      simp only [coe_nnreal_sqrt, NNReal.coe_mul, NNReal.coe_div,
        NNReal.coe_add, NNReal.coe_ofNat, zero_add, pow_one]
      have ha0 : (a0 : ℝ) = theta4 r ^ 2 := rfl
      have hb0 : (b0 : ℝ) = theta3 r ^ 2 := rfl
      rw [ha0, hb0]
      constructor
      · rw [← mul_pow, Real.sqrt_sq (mul_pos (theta4_pos hr0 hr1) (theta3_pos hr0 hr1)).le,
          mul_comm, theta3_mul_theta4_eq_theta4_sq hr0 hr1]
      · linarith [theta3_sq_add_theta4_sq hr0 hr1]
    | succ k ih =>
      rw [NNReal.agmSequences_succ']
      simp only [coe_nnreal_sqrt, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat,
        ih.1, ih.2]
      set rk := r ^ (2 ^ (k + 1))
      have hrk0 : 0 < rk := pow_pos hr0 _
      have hrk1 : rk < 1 := pow_lt_one₀ hr0.le hr1 (pow_pos zero_lt_two _).ne'
      have hrk_sq : rk ^ 2 = r ^ (2 ^ (k + 1 + 1)) := by
        simp only [rk, ← pow_mul]
        congr 1
      constructor
      · rw [← mul_pow, Real.sqrt_sq (mul_pos (theta4_pos hrk0 hrk1) (theta3_pos hrk0 hrk1)).le,
          mul_comm, theta3_mul_theta4_eq_theta4_sq hrk0 hrk1, hrk_sq]
      · rw [← hrk_sq]
        linarith [theta3_sq_add_theta4_sq hrk0 hrk1]
  have h1 : Tendsto (fun k => (((NNReal.agmSequences a0 b0 k).2 : ℝ≥0) : ℝ)) atTop
      (𝓝 ((NNReal.agm a0 b0 : ℝ≥0) : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp NNReal.tendsto_agmSequences_snd_agm
  have h2 : Tendsto (fun k => theta3 (r ^ (2 ^ (k + 1))) ^ 2) atTop (𝓝 1) := by
    have h := ((tendsto_theta3_pow_two_pow hr0 hr1).comp (tendsto_add_atTop_nat 1)).pow 2
    simpa using h
  exact tendsto_nhds_unique (h1.congr fun k => (hseq k).2) h2

/-! ### Step 4: Gauss's AGM integral, Beta/Gamma evaluation, and final closed form -/

private noncomputable def ellI (a b : ℝ) : ℝ :=
  ∫ θ in Ioo (0 : ℝ) (Real.pi / 2),
    1 / Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2)

private noncomputable def ellJ (a b : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), 1 / Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2))

private lemma ellI_eq_ellJ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellI a b = ellJ a b := by
  let f : ℝ → ℝ := fun θ => b * Real.tan θ
  have himg : f '' Ioo 0 (Real.pi / 2) = Ioi 0 := by
    ext t
    simp only [mem_image, mem_Ioo, mem_Ioi, f]
    constructor
    · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
      exact mul_pos hb (Real.tan_pos_of_pos_of_lt_pi_div_two h0 hpi)
    · intro ht
      refine ⟨Real.arctan (t / b), ⟨Real.arctan_pos.mpr (div_pos ht hb),
        Real.arctan_lt_pi_div_two _⟩, ?_⟩
      rw [Real.tan_arctan, mul_div_cancel₀ _ hb.ne']
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt f (b / Real.cos θ ^ 2) (Ioo 0 (Real.pi / 2)) θ := by
    intro θ hθ
    have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne'
    have ht := (Real.hasDerivAt_tan hcos).const_mul b
    rw [mul_one_div] at ht
    exact ht.hasDerivWithinAt
  have hinj : InjOn f (Ioo 0 (Real.pi / 2)) := by
    intro x hx y hy hxy
    have htan : Real.tan x = Real.tan y := mul_left_cancel₀ hb.ne' hxy
    exact Real.strictMonoOn_tan.injOn
      ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
      ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩ htan
  unfold ellJ ellI
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hden_pos : 0 < a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by positivity
  simp only [smul_eq_mul, f, abs_of_pos (div_pos hb (sq_pos_of_pos hcos))]
  have halg : ((b * Real.tan θ) ^ 2 + a ^ 2) * ((b * Real.tan θ) ^ 2 + b ^ 2) =
      (b / Real.cos θ ^ 2) ^ 2 * (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) := by
    rw [Real.tan_eq_sin_div_cos]
    have hc : Real.cos θ ≠ 0 := hcos.ne'
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp
    nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
  rw [halg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hb (sq_pos_of_pos hcos)).le]
  have hbcos : b / Real.cos θ ^ 2 ≠ 0 := (div_pos hb (sq_pos_of_pos hcos)).ne'
  field_simp

private lemma integrable_ellJ_integrand {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun t : ℝ => 1 / Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2))) := by
  set c := min a b
  have hc : 0 < c := lt_min ha hb
  have hca : c ≤ a := min_le_left a b
  have hcb : c ≤ b := min_le_right a b
  have hdom : Integrable (fun t : ℝ => (1 / c ^ 2) * ((t / c) ^ 2 + 1)⁻¹) := by
    have h0 : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
    have h1 : Integrable (fun t : ℝ => ((t / c) ^ 2 + 1)⁻¹) := by
      have := h0.comp_div hc.ne'
      exact this.congr (Filter.Eventually.of_forall fun t => by ring_nf)
    exact h1.const_mul (1 / c ^ 2)
  have hcont : Continuous (fun t : ℝ => 1 / Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2))) := by
    refine continuous_const.div ?_ (fun t => (Real.sqrt_pos.mpr (by positivity)).ne')
    fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : (t ^ 2 + c ^ 2) ^ 2 ≤ (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) := by
    rw [sq]
    gcongr
  have hsqrt : t ^ 2 + c ^ 2 ≤ Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ t ^ 2 + c ^ 2)]
    exact Real.sqrt_le_sqrt hsq
  calc
    1 / Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2))
        ≤ 1 / (t ^ 2 + c ^ 2) := one_div_le_one_div_of_le (by positivity) hsqrt
    _ = (1 / c ^ 2) * ((t / c) ^ 2 + 1)⁻¹ := by
        have hc0 : c ≠ 0 := hc.ne'
        field_simp

private lemma integral_univ_eq_two_mul_ellJ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t : ℝ, 1 / Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) = 2 * ellJ a b := by
  let g : ℝ → ℝ := fun t => 1 / Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2))
  have hint : Integrable g := integrable_ellJ_integrand ha hb
  have hunion : Iic (0 : ℝ) ∪ Ioi (0 : ℝ) = univ := Iic_union_Ioi
  have hsplit : ∫ t : ℝ, g t = (∫ t in Iic (0 : ℝ), g t) + ∫ t in Ioi (0 : ℝ), g t := by
    rw [← setIntegral_univ, ← hunion, setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hneg : ∫ t in Iic (0 : ℝ), g t = ∫ t in Ioi (0 : ℝ), g t := by
    rw [integral_Iic_eq_integral_Iio]
    have himg : (fun t : ℝ => -t) '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext x
      simp only [mem_image, mem_Ioi, mem_Iio]
      constructor
      · rintro ⟨t, ht, rfl⟩; linarith
      · intro hx; exact ⟨-x, by linarith, neg_neg x⟩
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [g]
  rw [hsplit, hneg, two_mul]
  rfl

private lemma ellJ_agm_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellJ (Real.sqrt (a * b)) ((a + b) / 2) = ellJ a b := by
  set a' := Real.sqrt (a * b)
  set b' := (a + b) / 2
  have ha' : 0 < a' := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hb' : 0 < b' := by positivity
  let u : ℝ → ℝ := fun t => (t - a * b / t) / 2
  have himg : u '' Ioi (0 : ℝ) = univ := by
    ext y
    simp only [mem_image, mem_Ioi, mem_univ, iff_true, u]
    refine ⟨y + Real.sqrt (y ^ 2 + a * b), ?_, ?_⟩
    · have h1 : y ^ 2 < y ^ 2 + a * b := by linarith [mul_pos ha hb]
      have h2 : |y| < Real.sqrt (y ^ 2 + a * b) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg y) h1
      linarith [neg_le_abs y]
    · have hpos : 0 < y + Real.sqrt (y ^ 2 + a * b) := by
        have h1 : y ^ 2 < y ^ 2 + a * b := by linarith [mul_pos ha hb]
        have h2 : |y| < Real.sqrt (y ^ 2 + a * b) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg y) h1
        linarith [neg_le_abs y]
      have hsq : Real.sqrt (y ^ 2 + a * b) ^ 2 = y ^ 2 + a * b :=
        Real.sq_sqrt (by positivity)
      field_simp [hpos.ne']
      nlinarith
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt u ((1 + a * b / t ^ 2) / 2) (Ioi 0) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.ne'
    have h1 : HasDerivAt (fun x : ℝ => x - a * b / x) (1 + a * b / t ^ 2) t := by
      have hd := (hasDerivAt_id t).sub ((hasDerivAt_inv ht0).const_mul (a * b))
      have hfn : (fun x : ℝ => x - a * b / x) = (id - fun y : ℝ => a * b * y⁻¹) := by
        funext x; simp [div_eq_mul_inv]
      have hde : (1 : ℝ) - a * b * -(t ^ 2)⁻¹ = 1 + a * b / t ^ 2 := by
        rw [div_eq_mul_inv]; ring
      rw [hfn, ← hde]
      exact hd
    exact (h1.div_const 2).hasDerivWithinAt
  have hinj : InjOn u (Ioi 0) := by
    intro x hx y hy hxy
    simp only [mem_Ioi] at hx hy
    dsimp only [u] at hxy
    have h1 : x - a * b / x = y - a * b / y := by linarith
    have h2 : (x - y) * (x * y + a * b) = 0 := by
      have hx0 : x ≠ 0 := hx.ne'
      have hy0 : y ≠ 0 := hy.ne'
      have h3 : x * y * (x - a * b / x) = x * y * (y - a * b / y) := congrArg (x * y * ·) h1
      field_simp at h3
      linarith
    rcases mul_eq_zero.mp h2 with hxy' | hpos
    · linarith
    · linarith [mul_pos hx hy, mul_pos ha hb]
  have hmain : 2 * ellJ a' b' = 2 * ellJ a b := by
    rw [← integral_univ_eq_two_mul_ellJ ha' hb', ← setIntegral_univ, ← himg,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    unfold ellJ
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [mem_Ioi] at ht
    have hdu : 0 < (1 + a * b / t ^ 2) / 2 := by positivity
    simp only [smul_eq_mul, abs_of_pos hdu]
    have ha'sq : a' ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
    have halg : ((u t) ^ 2 + a' ^ 2) * ((u t) ^ 2 + b' ^ 2) =
        ((1 + a * b / t ^ 2) / 4) ^ 2 * ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
      rw [ha'sq]
      simp only [u, b']
      have ht0 : t ≠ 0 := ht.ne'
      field_simp
      ring
    rw [halg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 + a * b / t ^ 2) / 4)]
    have hdu4 : (1 + a * b / t ^ 2) / 4 ≠ 0 := by positivity
    field_simp
    ring
  linarith

private lemma ellI_agm_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellI (Real.sqrt (a * b)) ((a + b) / 2) = ellI a b := by
  rw [ellI_eq_ellJ (Real.sqrt_pos.mpr (mul_pos ha hb)) (by positivity),
    ellJ_agm_step ha hb, ← ellI_eq_ellJ ha hb]

private lemma ellI_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.pi / (2 * b) ≤ ellI a b ∧ ellI a b ≤ Real.pi / (2 * a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hvol : (volume (Ioo (0 : ℝ) (Real.pi / 2))).toReal = Real.pi / 2 := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hcont : ContinuousOn (fun θ : ℝ => 1 / Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))
      (Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.div continuousOn_const ?_ (fun θ _ => ?_)
    · exact Continuous.continuousOn (by fun_prop)
    · have hge : a ^ 2 ≤ a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        have hba : a ^ 2 ≤ b ^ 2 := by nlinarith
        nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
      exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos ha) hge)).ne'
  have hint : IntegrableOn (fun θ : ℝ => 1 / Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))
      (Ioo 0 (Real.pi / 2)) :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hconst_b : IntegrableOn (fun _ : ℝ => 1 / b) (Ioo 0 (Real.pi / 2)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hconst_a : IntegrableOn (fun _ : ℝ => 1 / a) (Ioo 0 (Real.pi / 2)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  constructor
  · have hle : ∫ _ in Ioo (0 : ℝ) (Real.pi / 2), (1 / b : ℝ) ≤ ellI a b := by
      refine setIntegral_mono_on hconst_b hint measurableSet_Ioo fun θ _ => ?_
      have hsc := Real.sin_sq_add_cos_sq θ
      have hba : a ^ 2 ≤ b ^ 2 := by nlinarith
      have hle' : a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 ≤ b ^ 2 := by
        nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
      have hge' : a ^ 2 ≤ a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
        nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
      have hsq : Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) ≤ b :=
        Real.sqrt_le_iff.mpr ⟨hb.le, hle'⟩
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos ha) hge')) hsq
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol] at hle
    linarith [show Real.pi / 2 * (1 / b) = Real.pi / (2 * b) by ring]
  · have hge : ellI a b ≤ ∫ _ in Ioo (0 : ℝ) (Real.pi / 2), (1 / a : ℝ) := by
      refine setIntegral_mono_on hint hconst_a measurableSet_Ioo fun θ _ => ?_
      have hsc := Real.sin_sq_add_cos_sq θ
      have hba : a ^ 2 ≤ b ^ 2 := by nlinarith
      have hge' : a ^ 2 ≤ a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
        nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
      have hsq : a ≤ Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) :=
        Real.le_sqrt_of_sq_le hge'
      exact one_div_le_one_div_of_le ha hsq
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol] at hge
    linarith [show Real.pi / 2 * (1 / a) = Real.pi / (2 * a) by ring]

private lemma ellI_one_sqrt_two_eq_pi_div_two_agm :
    ellI 1 (Real.sqrt 2) = Real.pi / (2 * (NNReal.agm 1 (NNReal.sqrt 2) : ℝ)) := by
  let p : ℕ → ℝ≥0 × ℝ≥0 := NNReal.agmSequences 1 (NNReal.sqrt 2)
  have h1_le_sqrt2 : (1 : ℝ≥0) ≤ NNReal.sqrt 2 := by
    rw [NNReal.le_sqrt_iff_sq_le]
    norm_num
  have hpos1 : ∀ n, (0 : ℝ) < ((p n).1 : ℝ) := by
    intro n
    have h0 : (1 : ℝ≥0) ≤ (p 0).1 := by
      rw [show p 0 = (NNReal.sqrt (1 * NNReal.sqrt 2), (1 + NNReal.sqrt 2) / 2) from rfl]
      exact (NNReal.le_gm_and_am_le h1_le_sqrt2).1
    have hn : (1 : ℝ≥0) ≤ (p n).1 := h0.trans (NNReal.agmSequences_fst_monotone (Nat.zero_le n))
    have : (1 : ℝ) ≤ ((p n).1 : ℝ) := hn
    linarith
  have hinv : ∀ n, ellI ((p n).1 : ℝ) ((p n).2 : ℝ) = ellI 1 (Real.sqrt 2) := by
    intro n
    induction n with
    | zero =>
      simp only [p, NNReal.agmSequences_zero, coe_nnreal_sqrt, NNReal.coe_mul, NNReal.coe_one,
        NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
      exact ellI_agm_step zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)
    | succ n ih =>
      rw [show p (n + 1) = (NNReal.sqrt ((p n).1 * (p n).2), ((p n).1 + (p n).2) / 2) from
        NNReal.agmSequences_succ']
      simp only [coe_nnreal_sqrt, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
      have hpos2 : (0 : ℝ) < ((p n).2 : ℝ) :=
        lt_of_lt_of_le (hpos1 n) (NNReal.agmSequences_fst_le_snd n n)
      rw [ellI_agm_step (hpos1 n) hpos2, ih]
  set M : ℝ := (NNReal.agm 1 (NNReal.sqrt 2) : ℝ)
  have hMpos : 0 < M := by
    have : (0 : ℝ≥0) < NNReal.agm 1 (NNReal.sqrt 2) :=
      NNReal.agm_pos zero_lt_one (by rw [NNReal.sqrt_pos]; norm_num)
    exact this
  have hta : Tendsto (fun n => ((p n).1 : ℝ)) atTop (𝓝 M) :=
    (NNReal.continuous_coe.tendsto _).comp NNReal.tendsto_agmSequences_fst_agm
  have htb : Tendsto (fun n => ((p n).2 : ℝ)) atTop (𝓝 M) :=
    (NNReal.continuous_coe.tendsto _).comp NNReal.tendsto_agmSequences_snd_agm
  have hle : Real.pi / (2 * M) ≤ ellI 1 (Real.sqrt 2) := by
    have ht : Tendsto (fun n => Real.pi / (2 * ((p n).2 : ℝ))) atTop (𝓝 (Real.pi / (2 * M))) :=
      tendsto_const_nhds.div (htb.const_mul 2) (by positivity)
    exact le_of_tendsto ht (Filter.Eventually.of_forall fun n => by
      rw [← hinv n]
      exact (ellI_bounds (hpos1 n) (NNReal.agmSequences_fst_le_snd n n)).1)
  have hge : ellI 1 (Real.sqrt 2) ≤ Real.pi / (2 * M) := by
    have ht : Tendsto (fun n => Real.pi / (2 * ((p n).1 : ℝ))) atTop (𝓝 (Real.pi / (2 * M))) :=
      tendsto_const_nhds.div (hta.const_mul 2) (by positivity)
    exact ge_of_tendsto ht (Filter.Eventually.of_forall fun n => by
      rw [← hinv n]
      exact (ellI_bounds (hpos1 n) (NNReal.agmSequences_fst_le_snd n n)).2)
  exact le_antisymm hge hle

private lemma ellI_one_sqrt_two_eq_integral_quartic :
    ellI 1 (Real.sqrt 2) = ∫ t in Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) := by
  have himg : Real.sin '' Ioo 0 (Real.pi / 2) = Ioo 0 1 := by
    ext t
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
      exact ⟨Real.sin_pos_of_pos_of_lt_pi h0 (by linarith),
        (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hpi.le⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ hpi).trans_eq Real.sin_pi_div_two⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨Real.arcsin t, ⟨Real.arcsin_pos.mpr ht0, ?_⟩, Real.sin_arcsin (by linarith) (by linarith)⟩
      have hle := Real.arcsin_le_pi_div_two t
      rcases hle.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have := congrArg Real.sin heq
        rw [Real.sin_arcsin (by linarith) (by linarith), Real.sin_pi_div_two] at this
        linarith
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt Real.sin (Real.cos θ) (Ioo 0 (Real.pi / 2)) θ :=
    fun θ _ => (Real.hasDerivAt_sin θ).hasDerivWithinAt
  have hinj : InjOn Real.sin (Ioo 0 (Real.pi / 2)) := by
    have hsub : Ioo (0 : ℝ) (Real.pi / 2) ⊆ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      fun θ hθ => ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
    exact Real.strictMonoOn_sin.injOn.mono hsub
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  unfold ellI
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  simp only [smul_eq_mul, abs_of_pos hcos]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h1 : 1 - Real.sin θ ^ 4 = Real.cos θ ^ 2 * (1 + Real.sin θ ^ 2) := by nlinarith
  have h2 : (1 : ℝ) ^ 2 * Real.cos θ ^ 2 + Real.sqrt 2 ^ 2 * Real.sin θ ^ 2 =
      1 + Real.sin θ ^ 2 := by
    rw [Real.sq_sqrt zero_le_two]
    nlinarith
  rw [h1, h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcos.le]
  have hcos0 : Real.cos θ ≠ 0 := hcos.ne'
  field_simp

private lemma four_mul_ellI_eq_beta_real :
    4 * ellI 1 (Real.sqrt 2) =
      ∫ u in Ioo (0 : ℝ) 1, u ^ ((1 / 4 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) := by
  let f : ℝ → ℝ := fun t => t ^ 4
  have himg : f '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u
    simp only [mem_image, mem_Ioo, f]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨pow_pos ht0 4, pow_lt_one₀ ht0.le ht1 (by norm_num)⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨u ^ (1 / 4 : ℝ), ⟨Real.rpow_pos_of_pos hu0 _, Real.rpow_lt_one hu0.le hu1 (by norm_num)⟩, ?_⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      norm_num
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt f (4 * t ^ 3) (Ioo 0 1) t := by
    intro t _
    have := hasDerivAt_pow 4 t
    simpa using this.hasDerivWithinAt
  have hinj : InjOn f (Ioo 0 1) := by
    intro x hx y hy hxy
    have h4 : (4 : ℕ) ≠ 0 := by norm_num
    exact (pow_left_inj₀ hx.1.le hy.1.le h4).mp hxy
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    ellI_one_sqrt_two_eq_integral_quartic, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have h4t3 : 0 < 4 * t ^ 3 := by positivity
  simp only [smul_eq_mul, f, abs_of_pos h4t3]
  have hpow1 : (t ^ 4) ^ ((1 / 4 : ℝ) - 1) = (t ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht0.le]
    norm_num
  have hpow2 : (1 - t ^ 4) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (1 - t ^ 4))⁻¹ := by
    have hpos : 0 ≤ 1 - t ^ 4 := by
      have : t ^ 4 < 1 := pow_lt_one₀ ht0.le ht1 (by norm_num)
      linarith
    norm_num
    rw [Real.rpow_neg hpos, Real.sqrt_eq_rpow]
  rw [hpow1, hpow2]
  have ht3 : t ^ 3 ≠ 0 := (pow_pos ht0 3).ne'
  field_simp

private lemma ellI_one_sqrt_two_eq_Gamma :
    ellI 1 (Real.sqrt 2) = Real.Gamma (1 / 4) * Real.sqrt Real.pi / (4 * Real.Gamma (3 / 4)) := by
  have hbeta : Complex.betaIntegral (1 / 4 : ℂ) (1 / 2 : ℂ) =
      Complex.Gamma (1 / 4 : ℂ) * Complex.Gamma (1 / 2 : ℂ) / Complex.Gamma (3 / 4 : ℂ) := by
    have h := Complex.betaIntegral_eq_Gamma_mul_div (1 / 4 : ℂ) (1 / 2 : ℂ) (by norm_num) (by norm_num)
    rwa [show (1 / 4 : ℂ) + 1 / 2 = 3 / 4 by norm_num] at h
  have hbeta_re : Complex.betaIntegral (1 / 4 : ℂ) (1 / 2 : ℂ) =
      ((∫ u in Ioo (0 : ℝ) 1, u ^ ((1 / 4 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hof : (∫ u in Ioo (0 : ℝ) 1,
        ((u ^ ((1 / 4 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ)) =
        ((∫ u in Ioo (0 : ℝ) 1, u ^ ((1 / 4 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) :=
      integral_ofReal
    rw [← hof]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    push_cast
    rw [show (1 / 4 : ℂ) - 1 = (((1 / 4 : ℝ) - 1 : ℝ) : ℂ) by norm_num,
        show (1 / 2 : ℂ) - 1 = (((1 / 2 : ℝ) - 1 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow hu0, ← Complex.ofReal_cpow hu1]
  have hrhs : Complex.Gamma (1 / 4 : ℂ) * Complex.Gamma (1 / 2 : ℂ) / Complex.Gamma (3 / 4 : ℂ) =
      ((Real.Gamma (1 / 4) * Real.Gamma (1 / 2) / Real.Gamma (3 / 4) : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
    norm_num
  have heq : ∫ u in Ioo (0 : ℝ) 1, u ^ ((1 / 4 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1) =
      Real.Gamma (1 / 4) * Real.Gamma (1 / 2) / Real.Gamma (3 / 4) := by
    exact Complex.ofReal_injective (by rw [← hbeta_re, hbeta, hrhs])
  rw [← four_mul_ellI_eq_beta_real, Real.Gamma_one_half_eq] at heq
  have hG34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp at heq ⊢
  linarith

private lemma agm_one_sqrt_two_eq :
    ((NNReal.agm 1 (NNReal.sqrt 2) : ℝ≥0) : ℝ) =
      Real.sqrt 2 * Real.Gamma (3 / 4) ^ 2 / Real.sqrt Real.pi := by
  set M : ℝ := (NNReal.agm 1 (NNReal.sqrt 2) : ℝ)
  have hMpos : 0 < M := by
    have : (0 : ℝ≥0) < NNReal.agm 1 (NNReal.sqrt 2) :=
      NNReal.agm_pos zero_lt_one (by rw [NNReal.sqrt_pos]; norm_num)
    exact this
  have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpi : 0 < Real.pi := Real.pi_pos
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have hI : Real.pi / (2 * M) = Real.Gamma (1 / 4) * Real.sqrt Real.pi / (4 * Real.Gamma (3 / 4)) := by
    rw [← ellI_one_sqrt_two_eq_pi_div_two_agm, ellI_one_sqrt_two_eq_Gamma]
  have hM : M = 2 * Real.sqrt Real.pi * Real.Gamma (3 / 4) / Real.Gamma (1 / 4) := by
    have h1 : Real.pi * (4 * Real.Gamma (3 / 4)) =
        2 * M * (Real.Gamma (1 / 4) * Real.sqrt Real.pi) := by
      field_simp at hI
      linarith
    have h2 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
    have h3 : (Real.sqrt Real.pi * (4 * Real.Gamma (3 / 4))) * Real.sqrt Real.pi =
        (2 * M * Real.Gamma (1 / 4)) * Real.sqrt Real.pi := by
      calc
        (Real.sqrt Real.pi * (4 * Real.Gamma (3 / 4))) * Real.sqrt Real.pi
            = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (4 * Real.Gamma (3 / 4)) := by ring
        _ = Real.pi * (4 * Real.Gamma (3 / 4)) := by rw [h2]
        _ = 2 * M * (Real.Gamma (1 / 4) * Real.sqrt Real.pi) := h1
        _ = (2 * M * Real.Gamma (1 / 4)) * Real.sqrt Real.pi := by ring
    have h4 : Real.sqrt Real.pi * (4 * Real.Gamma (3 / 4)) = 2 * M * Real.Gamma (1 / 4) :=
      mul_right_cancel₀ hspi.ne' h3
    field_simp [hG14]
    linarith
  have hrefl : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [hs2] at h
    have hmul : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) * Real.sqrt 2 =
        Real.pi * Real.sqrt 2 * Real.sqrt 2 := by
      nlinarith [h, hs2sq]
    exact mul_right_cancel₀ hs2 hmul
  have hG14_eq : Real.Gamma (1 / 4) = Real.pi * Real.sqrt 2 / Real.Gamma (3 / 4) := by
    field_simp [hG34]
    linarith [hrefl]
  rw [hM, hG14_eq]
  have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hG34, hspi.ne', hpi.ne', hs2]
  rw [hpi_sq, hs2_sq]
  ring

private lemma theta3_exp_neg_pi :
    theta3 (Real.exp (-Real.pi)) = Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4) := by
  set q : ℝ := Real.exp (-Real.pi)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have ⟨hratio, _⟩ := theta_at_exp_neg_pi_ratios
  change theta3 q ^ 2 = Real.sqrt 2 * theta4 q ^ 2 at hratio
  have hagm1 := agm_theta4_sq_theta3_sq_eq_one hq0 hq1
  set c : ℝ≥0 := ⟨theta4 q ^ 2, sq_nonneg _⟩
  have hb : (⟨theta3 q ^ 2, sq_nonneg _⟩ : ℝ≥0) = c * NNReal.sqrt 2 := by
    apply Subtype.ext
    change theta3 q ^ 2 = ((c * NNReal.sqrt 2 : ℝ≥0) : ℝ)
    rw [NNReal.coe_mul, coe_nnreal_sqrt]
    change theta3 q ^ 2 = theta4 q ^ 2 * Real.sqrt 2
    linarith
  have hagm2 : NNReal.agm c (c * NNReal.sqrt 2) = c * NNReal.agm 1 (NNReal.sqrt 2) := by
    simpa [mul_one] using nnreal_agm_mul_left c 1 (NNReal.sqrt 2)
  change ((NNReal.agm c ⟨theta3 q ^ 2, sq_nonneg _⟩ : ℝ≥0) : ℝ) = 1 at hagm1
  rw [hb, hagm2, NNReal.coe_mul, agm_one_sqrt_two_eq] at hagm1
  change theta4 q ^ 2 * (Real.sqrt 2 * Real.Gamma (3 / 4) ^ 2 / Real.sqrt Real.pi) = 1 at hagm1
  have hG34 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq : theta3 q ^ 2 = Real.sqrt Real.pi / Real.Gamma (3 / 4) ^ 2 := by
    have h1 : theta3 q ^ 2 * (Real.Gamma (3 / 4) ^ 2 / Real.sqrt Real.pi) = 1 := by
      have : Real.sqrt 2 * theta4 q ^ 2 * (Real.Gamma (3 / 4) ^ 2 / Real.sqrt Real.pi) = 1 := by
        linarith [show theta4 q ^ 2 * (Real.sqrt 2 * Real.Gamma (3 / 4) ^ 2 / Real.sqrt Real.pi) =
          Real.sqrt 2 * theta4 q ^ 2 * (Real.Gamma (3 / 4) ^ 2 / Real.sqrt Real.pi) by ring]
      rwa [← hratio] at this
    field_simp [hG34.ne', hspi.ne'] at h1 ⊢
    linarith
  have hrhs_sq : (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)) ^ 2 =
      Real.sqrt Real.pi / Real.Gamma (3 / 4) ^ 2 := by
    rw [div_pow, ← Real.rpow_natCast (Real.pi ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hpi.le,
      Real.sqrt_eq_rpow]
    norm_num
  have h3pos : 0 < theta3 q := theta3_pos hq0 hq1
  have hrhs_pos : 0 < Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4) :=
    div_pos (Real.rpow_pos_of_pos hpi _) hG34
  nlinarith

private lemma eulerPhi_exp_neg_pi :
    eulerPhi (Real.exp (-Real.pi)) =
      (1 / 2) * Real.exp (Real.pi / 24) * Real.pi ^ (1 / 4 : ℝ) * 2 ^ (5 / 8 : ℝ) /
        Real.Gamma (3 / 4) := by
  set q : ℝ := Real.exp (-Real.pi)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hq20 : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hq21 : q ^ 2 < 1 := by nlinarith
  have ⟨hratio, h24⟩ := theta_at_exp_neg_pi_ratios
  change theta3 q ^ 2 = Real.sqrt 2 * theta4 q ^ 2 at hratio
  change theta2 q = theta4 q at h24
  have hjac := jacobi_triple_theta_prod hq0 hq1
  have hphi_sq := eulerPhi_sq_eq_theta4_mul_eulerPhi_sq hq0 hq1
  have h3pos : 0 < theta3 q := theta3_pos hq0 hq1
  have h4pos : 0 < theta4 q := theta4_pos hq0 hq1
  have hphi_pos : 0 < eulerPhi q := eulerPhi_pos hq0 hq1
  have hphi2_pos : 0 < eulerPhi (q ^ 2) := eulerPhi_pos hq20 hq21
  have h4_eq : theta4 q = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * theta3 q := by
    have hsq : ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * theta3 q) ^ 2 = theta4 q ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul zero_le_two]
      norm_num
      rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow, hratio]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hs2]
    have hpos : 0 < (2 : ℝ) ^ (-(1 / 4 : ℝ)) * theta3 q :=
      mul_pos (Real.rpow_pos_of_pos zero_lt_two _) h3pos
    nlinarith
  have hphi2_eq : eulerPhi (q ^ 2) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * q ^ (-(1 / 12 : ℝ)) * theta3 q := by
    have hcube : ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * q ^ (-(1 / 12 : ℝ)) * theta3 q) ^ 3 = eulerPhi (q ^ 2) ^ 3 := by
      rw [h24, h4_eq] at hjac
      have h2_pow : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add zero_lt_two]; norm_num
      have h2_3 : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 = (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
      have hq_3 : (q ^ (-(1 / 12 : ℝ))) ^ 3 = q ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
      have h2_mul : (2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [show (2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) by norm_num,
          ← Real.rpow_add zero_lt_two]
        norm_num
      have hq_mul : q ^ (1 / 4 : ℝ) * q ^ (-(1 / 4 : ℝ)) = 1 := by
        rw [← Real.rpow_add hq0]; norm_num
      have hstep : 2 * q ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * q ^ (-(1 / 12 : ℝ)) * theta3 q) ^ 3 =
          2 * q ^ (1 / 4 : ℝ) * eulerPhi (q ^ 2) ^ 3 := by
        rw [← hjac, mul_pow, mul_pow, h2_3, hq_3]
        calc
          2 * q ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * q ^ (-(1 / 4 : ℝ)) * theta3 q ^ 3)
            = (2 * (2 : ℝ) ^ (-(3 / 2 : ℝ))) * (q ^ (1 / 4 : ℝ) * q ^ (-(1 / 4 : ℝ))) * theta3 q ^ 3 := by ring
          _ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 1 * theta3 q ^ 3 := by rw [h2_mul, hq_mul]
          _ = ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (-(1 / 4 : ℝ))) * theta3 q ^ 3 := by rw [mul_one, h2_pow]
          _ = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * theta3 q * theta3 q * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * theta3 q) := by ring
      exact mul_left_cancel₀ (mul_pos zero_lt_two (Real.rpow_pos_of_pos hq0 _)).ne' hstep
    have hpos : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * q ^ (-(1 / 12 : ℝ)) * theta3 q :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos hq0 _)) h3pos
    exact ((pow_left_inj₀ hpos.le hphi2_pos.le (by norm_num : (3 : ℕ) ≠ 0)).mp hcube).symm
  have hphi_eq : eulerPhi q = (2 : ℝ) ^ (-(3 / 8 : ℝ)) * q ^ (-(1 / 24 : ℝ)) * theta3 q := by
    have hsq : ((2 : ℝ) ^ (-(3 / 8 : ℝ)) * q ^ (-(1 / 24 : ℝ)) * theta3 q) ^ 2 = eulerPhi q ^ 2 := by
      rw [hphi_sq, h4_eq, hphi2_eq, mul_pow, mul_pow,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(3 / 8 : ℝ))) 2, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast (q ^ (-(1 / 24 : ℝ))) 2, ← Real.rpow_mul hq0.le]
      norm_num
      have h2add : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add zero_lt_two]; norm_num
      calc
        (2 : ℝ) ^ (-(3 / 4 : ℝ)) * q ^ (-(1 / 12 : ℝ)) * theta3 q ^ 2
          = ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) * q ^ (-(1 / 12 : ℝ)) * theta3 q ^ 2 := by rw [h2add]
        _ = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * theta3 q * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * q ^ (-(1 / 12 : ℝ)) * theta3 q) := by ring
    have hpos : 0 < (2 : ℝ) ^ (-(3 / 8 : ℝ)) * q ^ (-(1 / 24 : ℝ)) * theta3 q :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos hq0 _)) h3pos
    nlinarith
  rw [hphi_eq, theta3_exp_neg_pi]
  have hq_exp : q ^ (-(1 / 24 : ℝ)) = Real.exp (Real.pi / 24) := by
    simp only [q, ← Real.exp_mul]
    congr 1; ring
  have h2_eq : (2 : ℝ) ^ (-(3 / 8 : ℝ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (5 / 8 : ℝ) := by
    have h1 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
    rw [h1, ← Real.rpow_add zero_lt_two]
    norm_num
  rw [hq_exp, h2_eq]
  ring

end OMA.P_oeis_a010815

theorem OMA.solution : type_of% @OMA.S_oeis_a010815.main := by
  rw [OMA.P_oeis_a010815.lhs_eq_eulerPhi, OMA.P_oeis_a010815.eulerPhi_exp_neg_pi]
