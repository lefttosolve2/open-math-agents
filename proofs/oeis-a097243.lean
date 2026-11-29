import OMAStatements.S_oeis_a097243
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Proof of OEIS A097243

We prove that for the power series expansion
`1 + 32 * q * Prod_{n>=1} ((1 + q^n) * (1 + q^(2*n)))^8 = Sum_{k>=0} a(k) * q^k`,
evaluating at `q = exp(-pi)` yields `HasSum (fun k => (a k : ℝ) / exp (k * pi)) 3`.

The proof proceeds in four self-contained steps:
1. Establish `theta2 = theta4 > 0` at `q = exp(-pi)` via `jacobiTheta₂_functional_equation`.
2. Prove Cauchy's finite `q`-binomial theorem and its two-sided form, then pass to the limit
   via dominated convergence to express `theta4` and `theta2` as limits of finite products.
3. Combine the ratio of the two theta product limits with Euler's odd-distinct product identity
   to show `1 + 32 * q * (Prod_{n=1}^M ((1 + q^n) * (1 + q^(2*n))))^8 -> 3`.
4. Use coefficient monotonicity and nonnegativity of `polyTrunc` to deduce `HasSum _ 3`.
-/

namespace OMA.A097243Proof

open scoped BigOperators
open Filter Topology Polynomial OMA.S_oeis_a097243

/-! ## Section 1: Basic properties of `q = exp(-pi)` -/

noncomputable def q : ℝ := Real.exp (-Real.pi)

lemma q_pos : 0 < q := Real.exp_pos _

lemma q_lt_one_div_twenty : q < 1 / 20 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he3 : (20 : ℝ) < Real.exp 3 := by
    have h1 : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have h2 : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith [show (20 : ℝ) < (2.718 : ℝ) ^ 3 by norm_num]
  have hlt : q < Real.exp (-3) := Real.exp_lt_exp.mpr (by linarith)
  rw [Real.exp_neg] at hlt
  have hinv : (Real.exp 3)⁻¹ < 1 / 20 := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) he3
  exact lt_trans hlt hinv

lemma q_lt_one : q < 1 := lt_trans q_lt_one_div_twenty (by norm_num)

lemma q_sq_pos : 0 < q ^ 2 := sq_pos_of_pos q_pos

lemma q_sq_lt_half : q ^ 2 < 1 / 2 := by
  nlinarith [q_pos, q_lt_one_div_twenty]

/-! ## Section 2: `theta4 = theta2 > 0` via `jacobiTheta₂_functional_equation` -/

noncomputable def theta4 : ℝ :=
  ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2)

noncomputable def theta2 : ℝ :=
  ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) - 1 / 2) ^ 2)

lemma theta4_eq_theta2 : theta4 = theta2 := by
  have hfe := jacobiTheta₂_functional_equation (1 / 2 : ℂ) Complex.I
  have hlhs : jacobiTheta₂ (1 / 2 : ℂ) Complex.I = (theta4 : ℂ) := by
    rw [jacobiTheta₂, theta4, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [jacobiTheta₂_term]
    have hexp :
        2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 / 2 : ℂ) +
          (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * Complex.I =
        (n : ℂ) * ((Real.pi : ℂ) * Complex.I) + ((-Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination (Real.pi : ℂ) * (n : ℂ) ^ 2 * Complex.I_sq
    rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    push_cast
    rfl
  have hrhs :
      1 / (-Complex.I * Complex.I) ^ (1 / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) ^ 2 / Complex.I) *
          jacobiTheta₂ ((1 / 2 : ℂ) / Complex.I) (-1 / Complex.I) =
        (theta2 : ℂ) := by
    have hI1 : -Complex.I * Complex.I = 1 := by
      rw [neg_mul, Complex.I_mul_I, neg_neg]
    have hI2 : -(Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) ^ 2 / Complex.I = -(Real.pi : ℂ) / 4 := by
      have hne : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hne]
      ring
    have hI3 : (1 / 2 : ℂ) / Complex.I = -Complex.I / 2 := by
      have hne : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hne]
      rw [Complex.I_sq]
      ring
    have hI4 : (-1 : ℂ) / Complex.I = Complex.I := by
      have hne : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hne]
      rw [Complex.I_sq]
    rw [hI1, Complex.one_cpow, div_one, one_mul, hI2, hI3, hI4]
    rw [jacobiTheta₂, ← tsum_mul_left, theta2, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [jacobiTheta₂_term, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination ((Real.pi : ℂ) * (n : ℂ) ^ 2 - (Real.pi : ℂ) * (n : ℂ)) * Complex.I_sq
  rw [hlhs, hrhs] at hfe
  exact Complex.ofReal_injective hfe

lemma summable_q_sq_int : Summable (fun n : ℤ => q ^ (n ^ 2).toNat) := by
  have hgeom : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one q_pos.le q_lt_one
  have hnat : Summable (fun n : ℕ => q ^ (n ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun n => pow_nonneg q_pos.le _) (fun n => ?_) hgeom
    exact pow_le_pow_of_le_one q_pos.le q_lt_one.le (by nlinarith)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine Summable.congr hnat fun n => ?_
    have : ((n : ℤ) ^ 2).toNat = n ^ 2 := by norm_cast
    rw [this]
  · refine Summable.congr hnat fun n => ?_
    have : ((- (n : ℤ)) ^ 2).toNat = n ^ 2 := by
      rw [neg_sq]; norm_cast
    rw [this]

lemma summable_q_tri_int : Summable (fun n : ℤ => q ^ (n * (n - 1)).toNat) := by
  have hgeom : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one q_pos.le q_lt_one
  have hnat : Summable (fun n : ℕ => q ^ (n * (n - 1))) := by
    have hshift : Summable (fun n : ℕ => q ^ (n - 1)) := by
      have := hgeom.comp_injective (Nat.succ_injective)
      -- simpler: bound by `q⁻¹ * q ^ n`
      refine Summable.of_nonneg_of_le (fun n => pow_nonneg q_pos.le _) (fun n => ?_)
        (hgeom.mul_left q⁻¹)
      cases n with
      | zero =>
        simp only [Nat.zero_sub, pow_zero, mul_one]
        exact (one_le_inv₀ q_pos).mpr q_lt_one.le
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ']
        rw [← mul_assoc, inv_mul_cancel₀ q_pos.ne', one_mul]
    refine Summable.of_nonneg_of_le (fun n => pow_nonneg q_pos.le _) (fun n => ?_) hshift
    rcases n with _ | _ | k
    · simp
    · simp
    · exact pow_le_pow_of_le_one q_pos.le q_lt_one.le (by nlinarith)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine Summable.congr hnat fun n => ?_
    congr 1
    rcases n with _ | k
    · simp
    · have : ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) = (((k + 1) * k : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, Int.toNat_natCast]
      simp
  · refine Summable.of_nonneg_of_le (fun n => pow_nonneg q_pos.le _) (fun n => ?_) hgeom
    have h1 : ((-(n : ℤ)) * (-(n : ℤ) - 1)).toNat = n * (n + 1) := by
      have : (-(n : ℤ)) * (-(n : ℤ) - 1) = ((n * (n + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [h1]
    exact pow_le_pow_of_le_one q_pos.le q_lt_one.le (by nlinarith)

lemma theta4_eq_tsum_q : theta4 = ∑' n : ℤ, (-1 : ℝ) ^ n * q ^ (n ^ 2).toNat := by
  rw [theta4]
  refine tsum_congr fun n => ?_
  congr 1
  rw [q, ← Real.exp_nat_mul]
  congr 1
  have hnn : (0 : ℤ) ≤ n ^ 2 := sq_nonneg n
  have hcast : ((n ^ 2).toNat : ℝ) = (n : ℝ) ^ 2 := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  rw [hcast]
  ring

lemma exp_pi_div_four_mul_theta2 :
    Real.exp (Real.pi / 4) * theta2 = ∑' n : ℤ, q ^ (n * (n - 1)).toNat := by
  rw [theta2, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← Real.exp_add, q, ← Real.exp_nat_mul]
  congr 1
  have hnn : (0 : ℤ) ≤ n * (n - 1) := by
    rcases le_or_gt n 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hcast : ((n * (n - 1)).toNat : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    exact_mod_cast Int.toNat_of_nonneg hnn
  rw [hcast]
  ring

lemma theta2_pos : 0 < theta2 := by
  have hsum : Summable (fun n : ℤ => Real.exp (-Real.pi * ((n : ℝ) - 1 / 2) ^ 2)) := by
    have hmul : Summable (fun n : ℤ => Real.exp (-Real.pi / 4) * q ^ (n * (n - 1)).toNat) :=
      summable_q_tri_int.mul_left _
    refine Summable.congr hmul fun n => ?_
    rw [q, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    have hnn : (0 : ℤ) ≤ n * (n - 1) := by
      rcases le_or_gt n 0 with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have hcast : ((n * (n - 1)).toNat : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast]
    ring
  exact hsum.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)

lemma theta4_pos : 0 < theta4 := theta4_eq_theta2 ▸ theta2_pos

/-! ## Section 3: Finite `q`-binomial theorem and two-sided product identity -/

def qbinom : ℕ → ℕ → ℝ → ℝ
  | _, 0, _ => 1
  | 0, _ + 1, _ => 0
  | n + 1, k + 1, u => qbinom n (k + 1) u + u ^ (n - k) * qbinom n k u

lemma qbinom_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → ∀ u : ℝ, qbinom n k u = 0
  | 0, k + 1, _, _ => rfl
  | n + 1, k + 1, h, u => by
    rw [qbinom, qbinom_eq_zero_of_lt (by omega : n < k + 1),
      qbinom_eq_zero_of_lt (by omega : n < k)]
    ring

lemma qbinom_self : ∀ (n : ℕ) (u : ℝ), qbinom n n u = 1
  | 0, _ => rfl
  | n + 1, u => by
    rw [qbinom, qbinom_eq_zero_of_lt (Nat.lt_succ_self n), qbinom_self n]
    simp

noncomputable def poch (u : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 n, (1 - u ^ j)

lemma poch_zero (u : ℝ) : poch u 0 = 1 := by
  simp [poch]

lemma poch_succ (u : ℝ) (n : ℕ) : poch u (n + 1) = poch u n * (1 - u ^ (n + 1)) := by
  unfold poch
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.prod_insert (by simp), mul_comm]

lemma poch_mul_qbinom :
    ∀ (n k : ℕ), k ≤ n → ∀ u : ℝ, poch u k * poch u (n - k) * qbinom n k u = poch u n
  | 0, 0, _, u => by simp [poch_zero, qbinom]
  | n + 1, 0, _, u => by simp [poch_zero, qbinom]
  | n + 1, k + 1, h, u => by
    rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ h) with rfl | hlt
    · simp [poch_zero, qbinom_self]
    · have h1 : k + 1 ≤ n := hlt
      have h2 : k ≤ n := Nat.le_of_lt hlt
      have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [qbinom, mul_add]
      have t1 : poch u (k + 1) * poch u (n + 1 - (k + 1)) * qbinom n (k + 1) u =
          (1 - u ^ (n - k)) * poch u n := by
        rw [hsub, poch_succ u (n - (k + 1)), ← hsub2]
        have ih := poch_mul_qbinom n (k + 1) h1 u
        linear_combination (1 - u ^ (n - k)) * ih
      have t2 : poch u (k + 1) * poch u (n + 1 - (k + 1)) * (u ^ (n - k) * qbinom n k u) =
          (u ^ (n - k) - u ^ (n + 1)) * poch u n := by
        rw [show n + 1 - (k + 1) = n - k by omega, poch_succ u k]
        have ih := poch_mul_qbinom n k h2 u
        have hpow : u ^ (k + 1) * u ^ (n - k) = u ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        linear_combination (1 - u ^ (k + 1)) * u ^ (n - k) * ih - poch u n * hpow
      rw [t1, t2, poch_succ]
      ring

lemma cauchy_qbinom (N : ℕ) (u t : ℝ) :
    ∏ k ∈ Finset.range N, (1 + t * u ^ k) =
      ∑ j ∈ Finset.range (N + 1), u ^ (j * (j - 1) / 2) * qbinom N j u * t ^ j := by
  induction N with
  | zero => simp [qbinom]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, mul_add, mul_one, Finset.sum_mul]
    rw [Finset.sum_range_succ' _ (N + 1)]
    have hsplit :
        ∑ j ∈ Finset.range (N + 1), u ^ (j * (j - 1) / 2) * qbinom N j u * t ^ j =
          1 + ∑ k ∈ Finset.range N,
            u ^ ((k + 1) * k / 2) * qbinom N (k + 1) u * t ^ (k + 1) := by
      rw [Finset.sum_range_succ']
      simp [qbinom, add_comm]
    rw [hsplit]
    have hsecond :
        ∑ j ∈ Finset.range (N + 1),
            u ^ (j * (j - 1) / 2) * qbinom N j u * t ^ j * (t * u ^ N) =
          (∑ k ∈ Finset.range N,
            u ^ (k * (k - 1) / 2) * qbinom N k u * t ^ k * (t * u ^ N)) +
          u ^ (N * (N - 1) / 2) * qbinom N N u * t ^ N * (t * u ^ N) := by
      rw [Finset.sum_range_succ]
    rw [hsecond]
    have hlast :
        u ^ (N * (N - 1) / 2) * qbinom N N u * t ^ N * (t * u ^ N) =
          u ^ ((N + 1) * N / 2) * qbinom (N + 1) (N + 1) u * t ^ (N + 1) := by
      rw [qbinom_self, qbinom_self, pow_succ]
      have hexp : N * (N - 1) / 2 + N = (N + 1) * N / 2 := by
        have h2 : 2 * (N * (N - 1) / 2 + N) = 2 * ((N + 1) * N / 2) := by
          have hd1 : 2 ∣ N * (N - 1) := Nat.even_mul_pred_self N |>.two_dvd
          have hd2 : 2 ∣ (N + 1) * N := by
            simpa [mul_comm] using (Nat.even_mul_succ_self N).two_dvd
          rw [mul_add, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
          cases N with
          | zero => simp
          | succ m => simp only [Nat.add_sub_cancel]; ring
        omega
      calc
        u ^ (N * (N - 1) / 2) * 1 * t ^ N * (t * u ^ N)
            = (u ^ (N * (N - 1) / 2) * u ^ N) * (t ^ N * t) := by ring
        _ = u ^ ((N + 1) * N / 2) * 1 * (t ^ N * t) := by rw [← pow_add, hexp]; ring
    have hmid :
        (∑ k ∈ Finset.range N, u ^ ((k + 1) * k / 2) * qbinom N (k + 1) u * t ^ (k + 1)) +
        (∑ k ∈ Finset.range N, u ^ (k * (k - 1) / 2) * qbinom N k u * t ^ k * (t * u ^ N)) =
        ∑ k ∈ Finset.range N,
          u ^ ((k + 1) * k / 2) * qbinom (N + 1) (k + 1) u * t ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : k < N := Finset.mem_range.mp hk
      rw [qbinom, pow_succ]
      have hexp : k * (k - 1) / 2 + N = (k + 1) * k / 2 + (N - k) := by
        have hd1 : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
        have hd2 : 2 ∣ (k + 1) * k := by
          simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
        have h2 : 2 * (k * (k - 1) / 2 + N) = 2 * ((k + 1) * k / 2 + (N - k)) := by
          rw [mul_add, mul_add, Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
          cases k with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            zify [hlt.le]
            ring
        omega
      have hupow : u ^ (k * (k - 1) / 2) * u ^ N = u ^ ((k + 1) * k / 2) * u ^ (N - k) := by
        rw [← pow_add, ← pow_add, hexp]
      linear_combination qbinom N k u * (t ^ k * t) * hupow
    have hrhs :
        ∑ k ∈ Finset.range (N + 1),
            u ^ ((k + 1) * k / 2) * qbinom (N + 1) (k + 1) u * t ^ (k + 1) + 1 =
          1 + (∑ k ∈ Finset.range N,
            u ^ ((k + 1) * k / 2) * qbinom (N + 1) (k + 1) u * t ^ (k + 1)) +
          u ^ ((N + 1) * N / 2) * qbinom (N + 1) (N + 1) u * t ^ (N + 1) := by
      rw [Finset.sum_range_succ]
      ring
    have h0 : u ^ (0 * (0 - 1) / 2) * qbinom (N + 1) 0 u * t ^ 0 = 1 := by simp [qbinom]
    simp only [Nat.add_sub_cancel]
    rw [h0, hrhs, ← hmid, ← hlast]
    ring

lemma two_sided_qbinom (M : ℕ) {u z : ℝ} (hu : 0 < u) (hz : z ≠ 0) :
    (∏ m ∈ Finset.range M, (1 + z * u ^ m)) *
    (∏ m ∈ Finset.Icc 1 M, (1 + z⁻¹ * u ^ m)) =
      ∑ r ∈ Finset.Icc (-(M : ℤ)) M,
        qbinom (2 * M) (M + r).toNat u * u ^ (r * (r - 1) / 2).toNat * z ^ r := by
  have h1 := cauchy_qbinom (2 * M) u (z * (u ^ M)⁻¹)
  have hfactor : (z ^ M)⁻¹ * u ^ (M * (M + 1) / 2) *
      ∏ k ∈ Finset.range (2 * M), (1 + z * (u ^ M)⁻¹ * u ^ k) =
      (∏ m ∈ Finset.range M, (1 + z * u ^ m)) *
      (∏ m ∈ Finset.Icc 1 M, (1 + z⁻¹ * u ^ m)) := by
    rw [show 2 * M = M + M by ring, Finset.prod_range_add]
    have hsecond :
        ∏ m ∈ Finset.range M, (1 + z * (u ^ M)⁻¹ * u ^ (M + m)) =
          ∏ m ∈ Finset.range M, (1 + z * u ^ m) := by
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [pow_add]
      field_simp [hu.ne']
    have hfirst :
        ∏ k ∈ Finset.range M, (1 + z * (u ^ M)⁻¹ * u ^ k) =
          z ^ M * (u ^ (M * (M + 1) / 2))⁻¹ *
            ∏ m ∈ Finset.Icc 1 M, (1 + z⁻¹ * u ^ m) := by
      have hbij :
          ∏ k ∈ Finset.range M, (1 + z * (u ^ M)⁻¹ * u ^ k) =
            ∏ m ∈ Finset.Icc 1 M, (1 + z * (u ^ m)⁻¹) := by
        refine Finset.prod_bij (fun k _ => M - k) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [Finset.mem_Icc]; omega
        · intro k1 hk1 k2 hk2 h
          rw [Finset.mem_range] at hk1 hk2; omega
        · intro m hm
          rw [Finset.mem_Icc] at hm
          exact ⟨M - m, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          rw [Finset.mem_range] at hk
          have hpow : u ^ M = u ^ (M - k) * u ^ k := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, mul_inv]
          field_simp [hu.ne']
      rw [hbij]
      have hterm :
          ∏ m ∈ Finset.Icc 1 M, (1 + z * (u ^ m)⁻¹) =
            ∏ m ∈ Finset.Icc 1 M, (z * (u ^ m)⁻¹ * (1 + z⁻¹ * u ^ m)) := by
        refine Finset.prod_congr rfl fun m _ => ?_
        field_simp [hu.ne', hz]
        ring
      rw [hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hzprod : ∏ _m ∈ Finset.Icc 1 M, z = z ^ M := by
        rw [Finset.prod_const, Nat.card_Icc]; simp
      have huprod : ∏ m ∈ Finset.Icc 1 M, (u ^ m)⁻¹ = (u ^ (M * (M + 1) / 2))⁻¹ := by
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
        congr 2
        have hsum : ∑ m ∈ Finset.Icc 1 M, m = M * (M + 1) / 2 := by
          have := Finset.sum_range_id (M + 1)
          rw [show Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega] at this
          rw [Finset.sum_insert (by simp), zero_add] at this
          simpa [mul_comm] using this
        exact hsum
      rw [hzprod, huprod]
    rw [hsecond, hfirst]
    field_simp [hu.ne', hz]
  rw [← hfactor, h1, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ => (j : ℤ) - M) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]; omega
  · intro j1 _ j2 _ h; omega
  · intro r hr
    rw [Finset.mem_Icc] at hr
    refine ⟨(M + r).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    have htoNat : ((M : ℤ) + ((j : ℤ) - M)).toNat = j := by omega
    rw [htoNat]
    have hzp : z ^ ((j : ℤ) - M) = (z ^ M)⁻¹ * z ^ j := by
      rw [zpow_sub₀ hz, zpow_natCast, zpow_natCast, div_eq_inv_mul]
    have hup : u ^ (M * (M + 1) / 2) * u ^ (j * (j - 1) / 2) * ((u ^ M)⁻¹) ^ j =
        u ^ (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2).toNat := by
      have hnn : (0 : ℤ) ≤ ((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2 := by
        have hprod : (0 : ℤ) ≤ ((j : ℤ) - M) * ((j : ℤ) - M - 1) := by
          rcases le_or_gt ((j : ℤ) - M) 0 with h | h
          · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
          · exact mul_nonneg (by omega) (by omega)
        exact Int.ediv_nonneg hprod (by norm_num)
      have heq_nat :
          M * (M + 1) / 2 + j * (j - 1) / 2 =
            (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2).toNat + M * j := by
        zify [Int.toNat_of_nonneg hnn]
        have hd1 : (2 : ℤ) ∣ (M : ℤ) * (M + 1) := by
          exact_mod_cast (Nat.even_mul_succ_self M).two_dvd
        have hd2 : (2 : ℤ) ∣ (j : ℤ) * ((j : ℤ) - 1) := by
          rcases Int.even_or_odd (j : ℤ) with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨k * (j - 1), by rw [hk]; ring⟩
          · exact ⟨j * k, by rw [hk]; ring⟩
        have hd3 : (2 : ℤ) ∣ ((j : ℤ) - M) * ((j : ℤ) - M - 1) := by
          rcases Int.even_or_odd ((j : ℤ) - M) with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨k * ((j : ℤ) - M - 1), by rw [hk]; ring⟩
          · exact ⟨((j : ℤ) - M) * k, by rw [hk]; ring⟩
        have hjcast : (j : ℤ) * ((j - 1 : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) - 1) := by
          cases j with
          | zero => simp
          | succ k => simp
        rw [hjcast]
        have hmul2 :
            2 * ((M : ℤ) * (M + 1) / 2 + (j : ℤ) * ((j : ℤ) - 1) / 2) =
              2 * (((j : ℤ) - M) * ((j : ℤ) - M - 1) / 2 + (M : ℤ) * j) := by
          rw [mul_add 2, mul_add 2, Int.mul_ediv_cancel' hd1, Int.mul_ediv_cancel' hd2,
            Int.mul_ediv_cancel' hd3]
          ring
        omega
      rw [inv_pow, ← pow_mul, ← pow_add, heq_nat, pow_add]
      field_simp [hu.ne']
    rw [mul_pow, hzp, ← hup]
    ring

/-! ## Section 4: Convergence of `poch (q ^ 2)` and theta product limits -/

lemma poch_lower_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (n : ℕ) :
    1 - ∑ j ∈ Finset.Icc 1 n, u ^ j ≤ poch u n := by
  induction n with
  | zero => simp [poch_zero]
  | succ n ih =>
    rw [poch_succ]
    have hsum : ∑ j ∈ Finset.Icc 1 (n + 1), u ^ j =
        (∑ j ∈ Finset.Icc 1 n, u ^ j) + u ^ (n + 1) := by
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), add_comm]
    rw [hsum]
    have h1 : 0 ≤ 1 - u ^ (n + 1) := by
      have : u ^ (n + 1) ≤ 1 := pow_le_one₀ hu0 hu1.le
      linarith
    have h2 : 0 ≤ (∑ j ∈ Finset.Icc 1 n, u ^ j) * u ^ (n + 1) :=
      mul_nonneg (Finset.sum_nonneg fun j _ => pow_nonneg hu0 j) (pow_nonneg hu0 _)
    nlinarith

lemma poch_pos_bound {u : ℝ} (hu0 : 0 < u) (hu_half : u < 1 / 2) (n : ℕ) :
    1 - u / (1 - u) ≤ poch u n := by
  have hu1 : u < 1 := lt_trans hu_half (by norm_num)
  have hgeom : ∑ j ∈ Finset.Icc 1 n, u ^ j ≤ u / (1 - u) := by
    have hsum_eq : ∑ j ∈ Finset.Icc 1 n, u ^ j = u * ∑ j ∈ Finset.range n, u ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j1 hj1 j2 hj2 h; rw [Finset.mem_Icc] at hj1 hj2; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj
        rw [← pow_succ', show j - 1 + 1 = j by omega]
    rw [hsum_eq, geom_sum_eq hu1.ne]
    have h1 : (u ^ n - 1) / (u - 1) = (1 - u ^ n) / (1 - u) := by
      have : u - 1 = -(1 - u) := by ring
      rw [this, div_neg, ← neg_div]
      congr 1; ring
    rw [h1, mul_div_assoc']
    have hle : u * (1 - u ^ n) ≤ u := by
      have : 0 ≤ u ^ n := pow_nonneg hu0.le n
      nlinarith
    exact div_le_div_of_nonneg_right hle (by linarith)
  linarith [poch_lower_bound hu0.le hu1 n]

lemma poch_antitone {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : Antitone (poch u) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [poch_succ]
  have hp : 0 ≤ poch u n := Finset.prod_nonneg fun j _ => by
    have : u ^ j ≤ 1 := pow_le_one₀ hu0 hu1.le
    linarith
  have hle : 1 - u ^ (n + 1) ≤ 1 := by
    have : 0 ≤ u ^ (n + 1) := pow_nonneg hu0 _
    linarith
  nlinarith

lemma poch_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (n : ℕ) : poch u n ≤ 1 := by
  have := poch_antitone hu0 hu1 (Nat.zero_le n)
  rwa [poch_zero] at this

lemma exists_poch_limit {u : ℝ} (hu0 : 0 < u) (hu_half : u < 1 / 2) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (poch u) atTop (𝓝 L) ∧ ∀ n : ℕ, L ≤ poch u n := by
  have hu1 : u < 1 := lt_trans hu_half (by norm_num)
  have hanti : Antitone (poch u) := poch_antitone hu0.le hu1
  have hbdd : BddBelow (Set.range (poch u)) :=
    ⟨1 - u / (1 - u), by rintro _ ⟨n, rfl⟩; exact poch_pos_bound hu0 hu_half n⟩
  refine ⟨⨅ n, poch u n, ?_, tendsto_atTop_ciInf hanti hbdd, fun n => ciInf_le hbdd n⟩
  have hc : 0 < 1 - u / (1 - u) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  exact lt_of_lt_of_le hc (le_ciInf fun n => poch_pos_bound hu0 hu_half n)

lemma tendsto_qbinom_atTop {u L : ℝ} (hu0 : 0 < u) (hu_half : u < 1 / 2)
    (hLpos : 0 < L) (hL : Tendsto (poch u) atTop (𝓝 L)) (r : ℤ) :
    Tendsto (fun M : ℕ => if |r| ≤ (M : ℤ) then qbinom (2 * M) (M + r).toNat u else 0)
      atTop (𝓝 (1 / L)) := by
  have hdiv : Tendsto (fun M : ℕ => poch u (2 * M) / (poch u (M + r).toNat * poch u (M - r).toNat))
      atTop (𝓝 (L / (L * L))) := by
    have h2M : Tendsto (fun M : ℕ => poch u (2 * M)) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    have hMr1 : Tendsto (fun M : ℕ => poch u (M + r).toNat) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun b => ⟨b + r.natAbs, fun a ha => by omega⟩)
    have hMr2 : Tendsto (fun M : ℕ => poch u (M - r).toNat) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun b => ⟨b + r.natAbs, fun a ha => by omega⟩)
    exact h2M.div (hMr1.mul hMr2) (mul_ne_zero hLpos.ne' hLpos.ne')
  have hlim : L / (L * L) = 1 / L := by field_simp [hLpos.ne']
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop r.natAbs] with M hM
  have hle : |r| ≤ (M : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  rw [if_pos hle]
  have hle2 : (M + r).toNat ≤ 2 * M := by omega
  have hsub : 2 * M - (M + r).toNat = (M - r).toNat := by omega
  have hmul := poch_mul_qbinom (2 * M) (M + r).toNat hle2 u
  rw [hsub] at hmul
  have hp1 : 0 < poch u (M + r).toNat :=
    lt_of_lt_of_le (by rw [sub_pos, div_lt_one (by linarith)]; linarith)
      (poch_pos_bound hu0 hu_half _)
  have hp2 : 0 < poch u (M - r).toNat :=
    lt_of_lt_of_le (by rw [sub_pos, div_lt_one (by linarith)]; linarith)
      (poch_pos_bound hu0 hu_half _)
  field_simp [hp1.ne', hp2.ne']
  linarith

lemma qbinom_nonneg_and_le {u L : ℝ} (hu0 : 0 < u) (hu_half : u < 1 / 2)
    (hLpos : 0 < L) (hLle : ∀ n : ℕ, L ≤ poch u n) (M : ℕ) (r : ℤ) :
    0 ≤ (if |r| ≤ (M : ℤ) then qbinom (2 * M) (M + r).toNat u else 0) ∧
    (if |r| ≤ (M : ℤ) then qbinom (2 * M) (M + r).toNat u else 0) ≤ 1 / L ^ 2 := by
  split_ifs with hle
  · have ⟨hle_lo, hle_hi⟩ := abs_le.mp hle
    have hle2 : (M + r).toNat ≤ 2 * M := by omega
    have hsub : 2 * M - (M + r).toNat = (M - r).toNat := by omega
    have hmul := poch_mul_qbinom (2 * M) (M + r).toNat hle2 u
    rw [hsub] at hmul
    have hp1 : L ≤ poch u (M + r).toNat := hLle _
    have hp2 : L ≤ poch u (M - r).toNat := hLle _
    have hp1p : 0 < poch u (M + r).toNat := lt_of_lt_of_le hLpos hp1
    have hp2p : 0 < poch u (M - r).toNat := lt_of_lt_of_le hLpos hp2
    have hq_eq : qbinom (2 * M) (M + r).toNat u =
        poch u (2 * M) / (poch u (M + r).toNat * poch u (M - r).toNat) := by
      field_simp [hp1p.ne', hp2p.ne']
      linarith
    rw [hq_eq]
    have hp2M_pos : 0 < poch u (2 * M) := lt_of_lt_of_le hLpos (hLle _)
    have hp2M_le : poch u (2 * M) ≤ 1 := poch_le_one hu0.le (lt_trans hu_half (by norm_num)) _
    refine ⟨div_nonneg hp2M_pos.le (mul_nonneg hp1p.le hp2p.le), ?_⟩
    rw [div_le_div_iff₀ (mul_pos hp1p hp2p) (sq_pos_of_pos hLpos)]
    nlinarith
  · exact ⟨le_rfl, by positivity⟩

lemma tendsto_odd_minus_sq {L : ℝ} (hLpos : 0 < L)
    (hL : Tendsto (poch (q ^ 2)) atTop (𝓝 L)) (hLle : ∀ n : ℕ, L ≤ poch (q ^ 2) n) :
    Tendsto (fun M : ℕ => (∏ k ∈ Finset.Icc 1 M, (1 - q ^ (2 * k - 1))) ^ 2)
      atTop (𝓝 (theta4 / L)) := by
  let F : ℕ → ℤ → ℝ := fun M r =>
    (if |r| ≤ (M : ℤ) then qbinom (2 * M) (M + r).toNat (q ^ 2) else 0) *
      ((-1 : ℝ) ^ r * q ^ (r ^ 2).toNat)
  let G : ℤ → ℝ := fun r => (1 / L) * ((-1 : ℝ) ^ r * q ^ (r ^ 2).toNat)
  have hF_eq : ∀ M : ℕ,
      (∏ k ∈ Finset.Icc 1 M, (1 - q ^ (2 * k - 1))) ^ 2 = ∑' r : ℤ, F M r := by
    intro M
    have hts : ∑' r : ℤ, F M r = ∑ r ∈ Finset.Icc (-(M : ℤ)) M, F M r := by
      refine tsum_eq_sum fun r hr => ?_
      have hnot : ¬ |r| ≤ (M : ℤ) := by
        rw [Finset.mem_Icc] at hr; rw [abs_le]; omega
      simp [F, hnot]
    rw [hts]
    have h2 := two_sided_qbinom M q_sq_pos (neg_ne_zero.mpr q_pos.ne')
    have hlhs :
        (∏ m ∈ Finset.range M, (1 + -q * (q ^ 2) ^ m)) *
        (∏ m ∈ Finset.Icc 1 M, (1 + (-q)⁻¹ * (q ^ 2) ^ m)) =
          (∏ k ∈ Finset.Icc 1 M, (1 - q ^ (2 * k - 1))) ^ 2 := by
      have ha : ∏ m ∈ Finset.range M, (1 + -q * (q ^ 2) ^ m) =
          ∏ k ∈ Finset.Icc 1 M, (1 - q ^ (2 * k - 1)) := by
        refine Finset.prod_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
        · intro m1 _ m2 _ h; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m _
          rw [← pow_mul, neg_mul, ← sub_eq_add_neg, ← pow_succ']
          congr 2
      have hb : ∏ m ∈ Finset.Icc 1 M, (1 + (-q)⁻¹ * (q ^ 2) ^ m) =
          ∏ k ∈ Finset.Icc 1 M, (1 - q ^ (2 * k - 1)) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        rw [inv_neg, neg_mul, ← sub_eq_add_neg, ← pow_mul]
        have hpow : q ^ (2 * k) = q * q ^ (2 * k - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hpow, ← mul_assoc, inv_mul_cancel₀ q_pos.ne', one_mul]
      rw [ha, hb, sq]
    rw [← hlhs, h2]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hle : |r| ≤ (M : ℤ) := by rw [Finset.mem_Icc] at hr; exact abs_le.mpr hr
    simp only [F, if_pos hle]
    have hterm : (q ^ 2) ^ (r * (r - 1) / 2).toNat * (-q) ^ r =
        (-1 : ℝ) ^ r * q ^ (r ^ 2).toNat := by
      rw [show (-q : ℝ) = (-1 : ℝ) * q by ring, mul_zpow]
      have hqp : (q ^ 2) ^ (r * (r - 1) / 2).toNat * q ^ r = q ^ (r ^ 2).toNat := by
        rw [← pow_mul, ← zpow_natCast q, ← zpow_add₀ q_pos.ne', ← zpow_natCast q]
        congr 1
        have hnn1 : (0 : ℤ) ≤ r * (r - 1) / 2 := by
          have : (0 : ℤ) ≤ r * (r - 1) := by
            rcases le_or_gt r 0 with h | h
            · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
            · exact mul_nonneg (by omega) (by omega)
          exact Int.ediv_nonneg this (by norm_num)
        have hd : (2 : ℤ) ∣ r * (r - 1) := by
          rcases Int.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨k * (r - 1), by rw [hk]; ring⟩
          · exact ⟨r * k, by rw [hk]; ring⟩
        have hnn2 : (0 : ℤ) ≤ r ^ 2 := sq_nonneg r
        push_cast [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2]
        rw [Int.mul_ediv_cancel' hd]
        ring
      linear_combination (-1 : ℝ) ^ r * hqp
    linear_combination qbinom (2 * M) (M + r).toNat (q ^ 2) * hterm
  have hlim_G : ∑' r : ℤ, G r = theta4 / L := by
    simp only [G, tsum_mul_left, ← theta4_eq_tsum_q]
    ring
  rw [← hlim_G]
  simp_rw [hF_eq]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun r : ℤ => (1 / L ^ 2) * q ^ (r ^ 2).toNat)
    (summable_q_sq_int.mul_left _) ?_ ?_
  · intro r
    exact (tendsto_qbinom_atTop q_sq_pos q_sq_lt_half hLpos hL r).mul_const _
  · refine Eventually.of_forall fun M r => ?_
    have ⟨h0, hle⟩ := qbinom_nonneg_and_le q_sq_pos q_sq_lt_half hLpos hLle M r
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_nonneg h0, abs_of_nonneg (pow_nonneg q_pos.le _)]
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg q_pos.le _)

lemma tendsto_even_plus_sq {L : ℝ} (hLpos : 0 < L)
    (hL : Tendsto (poch (q ^ 2)) atTop (𝓝 L)) (hLle : ∀ n : ℕ, L ≤ poch (q ^ 2) n) :
    Tendsto (fun M : ℕ => 2 * (∏ k ∈ Finset.Icc 1 M, (1 + q ^ (2 * k))) ^ 2)
      atTop (𝓝 (Real.exp (Real.pi / 4) * theta2 / L)) := by
  let F : ℕ → ℤ → ℝ := fun M r =>
    (if |r| ≤ (M : ℤ) then qbinom (2 * M) (M + r).toNat (q ^ 2) else 0) *
      q ^ (r * (r - 1)).toNat
  let G : ℤ → ℝ := fun r => (1 / L) * q ^ (r * (r - 1)).toNat
  have hF_eq : ∀ M : ℕ,
      2 * (∏ k ∈ Finset.Icc 1 M, (1 + q ^ (2 * k))) ^ 2 / (1 + q ^ (2 * M)) =
        ∑' r : ℤ, F M r := by
    intro M
    have hts : ∑' r : ℤ, F M r = ∑ r ∈ Finset.Icc (-(M : ℤ)) M, F M r := by
      refine tsum_eq_sum fun r hr => ?_
      have hnot : ¬ |r| ≤ (M : ℤ) := by
        rw [Finset.mem_Icc] at hr; rw [abs_le]; omega
      simp [F, hnot]
    rw [hts]
    have h2 := two_sided_qbinom M q_sq_pos one_ne_zero
    have hlhs :
        (∏ m ∈ Finset.range M, (1 + 1 * (q ^ 2) ^ m)) *
        (∏ m ∈ Finset.Icc 1 M, (1 + (1 : ℝ)⁻¹ * (q ^ 2) ^ m)) =
          2 * (∏ k ∈ Finset.Icc 1 M, (1 + q ^ (2 * k))) ^ 2 / (1 + q ^ (2 * M)) := by
      have hpos : 0 < 1 + q ^ (2 * M) := by linarith [pow_nonneg q_pos.le (2 * M)]
      have hb : ∏ m ∈ Finset.Icc 1 M, (1 + (1 : ℝ)⁻¹ * (q ^ 2) ^ m) =
          ∏ k ∈ Finset.Icc 1 M, (1 + q ^ (2 * k)) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [inv_one, one_mul, ← pow_mul]
      have ha : (∏ m ∈ Finset.range M, (1 + (q ^ 2) ^ m)) * (1 + q ^ (2 * M)) =
          2 * ∏ k ∈ Finset.Icc 1 M, (1 + q ^ (2 * k)) := by
        have h0 : ∏ m ∈ Finset.range (M + 1), (1 + q ^ (2 * m)) =
            (∏ m ∈ Finset.range M, (1 + (q ^ 2) ^ m)) * (1 + q ^ (2 * M)) := by
          rw [Finset.prod_range_succ]
          congr 1
          refine Finset.prod_congr rfl fun m _ => ?_
          rw [← pow_mul]
        rw [← h0, Finset.prod_range_succ']
        simp only [Nat.mul_zero, pow_zero]
        have hshift : ∏ k ∈ Finset.range M, (1 + q ^ (2 * (k + 1))) =
            ∏ k ∈ Finset.Icc 1 M, (1 + q ^ (2 * k)) := by
          refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
          · intro k1 _ k2 _ h; omega
          · intro k hk; rw [Finset.mem_Icc] at hk
            exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro k _; rfl
        rw [hshift]; ring
      rw [hb]
      simp only [one_mul]
      field_simp [hpos.ne']
      linear_combination (∏ k ∈ Finset.Icc 1 M, (1 + q ^ (2 * k))) * ha
    rw [← hlhs, h2]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hle : |r| ≤ (M : ℤ) := by rw [Finset.mem_Icc] at hr; exact abs_le.mpr hr
    simp only [F, if_pos hle, one_zpow, mul_one]
    congr 1
    rw [← pow_mul]
    congr 1
    have hd : (2 : ℤ) ∣ r * (r - 1) := by
      rcases Int.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (r - 1), by rw [hk]; ring⟩
      · exact ⟨r * k, by rw [hk]; ring⟩
    have hnn : (0 : ℤ) ≤ r * (r - 1) := by
      rcases le_or_gt r 0 with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have hnn2 : (0 : ℤ) ≤ r * (r - 1) / 2 := Int.ediv_nonneg hnn (by norm_num)
    zify [Int.toNat_of_nonneg hnn, Int.toNat_of_nonneg hnn2]
    exact Int.mul_ediv_cancel' hd
  have hlim_G : ∑' r : ℤ, G r = Real.exp (Real.pi / 4) * theta2 / L := by
    simp only [G, tsum_mul_left, ← exp_pi_div_four_mul_theta2]
    ring
  have hdiv_tendsto :
      Tendsto (fun M : ℕ => 2 * (∏ k ∈ Finset.Icc 1 M, (1 + q ^ (2 * k))) ^ 2 / (1 + q ^ (2 * M)))
        atTop (𝓝 (Real.exp (Real.pi / 4) * theta2 / L)) := by
    rw [← hlim_G]
    simp_rw [hF_eq]
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun r : ℤ => (1 / L ^ 2) * q ^ (r * (r - 1)).toNat)
      (summable_q_tri_int.mul_left _) ?_ ?_
    · intro r
      exact (tendsto_qbinom_atTop q_sq_pos q_sq_lt_half hLpos hL r).mul_const _
    · refine Eventually.of_forall fun M r => ?_
      have ⟨h0, hle⟩ := qbinom_nonneg_and_le q_sq_pos q_sq_lt_half hLpos hLle M r
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_of_nonneg (pow_nonneg q_pos.le _)]
      exact mul_le_mul_of_nonneg_right hle (pow_nonneg q_pos.le _)
  have hden_tendsto : Tendsto (fun M : ℕ => 1 + q ^ (2 * M)) atTop (𝓝 1) := by
    have hq2 : Tendsto (fun M : ℕ => (q ^ 2) ^ M) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one q_sq_pos.le (lt_trans q_sq_lt_half (by norm_num))
    simpa [pow_mul] using tendsto_const_nhds.add hq2
  have hmul := hdiv_tendsto.mul hden_tendsto
  rw [mul_one] at hmul
  refine hmul.congr fun M => ?_
  have hpos : 0 < 1 + q ^ (2 * M) := by linarith [pow_nonneg q_pos.le (2 * M)]
  exact div_mul_cancel₀ _ hpos.ne'

/-! ## Section 5: Euler's odd-distinct identity and limit `= 3` -/

lemma prod_Icc_even_odd (M : ℕ) (f : ℕ → ℝ) :
    ∏ k ∈ Finset.Icc 1 (2 * M), f k =
      (∏ k ∈ Finset.Icc 1 M, f (2 * k)) * (∏ k ∈ Finset.Icc 1 M, f (2 * k - 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : Finset.Icc 1 (2 * (M + 1)) =
        insert (2 * (M + 1)) (insert (2 * (M + 1) - 1) (Finset.Icc 1 (2 * M))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega), ih,
      h2, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    ring

lemma tendsto_euler_odd_distinct {L : ℝ} (hLpos : 0 < L)
    (hL : Tendsto (poch (q ^ 2)) atTop (𝓝 L)) (hLle : ∀ n : ℕ, L ≤ poch (q ^ 2) n) :
    Tendsto (fun M : ℕ =>
        (∏ k ∈ Finset.Icc 1 M, (1 - q ^ (2 * k - 1))) *
        (∏ k ∈ Finset.Icc 1 M, (1 + q ^ k)))
      atTop (𝓝 1) := by
  have h_id : ∀ M : ℕ,
      (∏ k ∈ Finset.Icc 1 M, (1 - q ^ (2 * k - 1))) *
      (∏ k ∈ Finset.Icc 1 (2 * M), (1 + q ^ k)) =
        poch (q ^ 2) (2 * M) / poch (q ^ 2) M := by
    intro M
    have hprod :
        (∏ k ∈ Finset.Icc 1 (2 * M), (1 - q ^ k)) *
        (∏ k ∈ Finset.Icc 1 (2 * M), (1 + q ^ k)) = poch (q ^ 2) (2 * M) := by
      rw [← Finset.prod_mul_distrib, poch]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← pow_mul, mul_comm 2 k, pow_mul]
      ring
    have hsplit :
        ∏ k ∈ Finset.Icc 1 (2 * M), (1 - q ^ k) =
          poch (q ^ 2) M * ∏ k ∈ Finset.Icc 1 M, (1 - q ^ (2 * k - 1)) := by
      rw [prod_Icc_even_odd]
      congr 1
      rw [poch]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← pow_mul]
    rw [hsplit, mul_assoc] at hprod
    have hp : 0 < poch (q ^ 2) M := lt_of_lt_of_le hLpos (hLle M)
    field_simp [hp.ne']
    linarith
  have h2M_ratio :
      Tendsto (fun M : ℕ =>
          (∏ k ∈ Finset.Icc 1 M, (1 - q ^ (2 * k - 1))) *
          (∏ k ∈ Finset.Icc 1 (2 * M), (1 + q ^ k)))
        atTop (𝓝 1) := by
    have h2M : Tendsto (fun M : ℕ => poch (q ^ 2) (2 * M)) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    have hdiv := h2M.div hL hLpos.ne'
    rw [div_self hLpos.ne'] at hdiv
    exact hdiv.congr fun M => (h_id M).symm
  have hodd_lim :
      Tendsto (fun M : ℕ => ∏ k ∈ Finset.Icc 1 M, (1 - q ^ (2 * k - 1)))
        atTop (𝓝 (Real.sqrt (theta4 / L))) := by
    have hsq := (tendsto_odd_minus_sq hLpos hL hLle).sqrt
    refine hsq.congr fun M => ?_
    exact Real.sqrt_sq (Finset.prod_nonneg fun k _ => by
      have : q ^ (2 * k - 1) ≤ 1 := pow_le_one₀ q_pos.le q_lt_one.le
      linarith)
  have hsqrt_pos : 0 < Real.sqrt (theta4 / L) :=
    Real.sqrt_pos.mpr (div_pos theta4_pos hLpos)
  have hplus_2M :
      Tendsto (fun M : ℕ => ∏ k ∈ Finset.Icc 1 (2 * M), (1 + q ^ k))
        atTop (𝓝 (1 / Real.sqrt (theta4 / L))) := by
    have hdiv := h2M_ratio.div hodd_lim hsqrt_pos.ne'
    refine hdiv.congr fun M => ?_
    have hodd_pos : 0 < ∏ k ∈ Finset.Icc 1 M, (1 - q ^ (2 * k - 1)) :=
      Finset.prod_pos fun k hk => by
        rw [Finset.mem_Icc] at hk
        have : q ^ (2 * k - 1) < 1 := pow_lt_one₀ q_pos.le q_lt_one (by omega)
        linarith
    exact mul_div_cancel_left₀ _ hodd_pos.ne'
  have hmono : Monotone (fun M : ℕ => ∏ k ∈ Finset.Icc 1 M, (1 + q ^ k)) := by
    refine monotone_nat_of_le_succ fun n => ?_
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    have hge1 : 1 ≤ 1 + q ^ (n + 1) := by linarith [pow_nonneg q_pos.le (n + 1)]
    have hprod_nn : 0 ≤ ∏ k ∈ Finset.Icc 1 n, (1 + q ^ k) :=
      Finset.prod_nonneg fun k _ => by linarith [pow_nonneg q_pos.le k]
    nlinarith
  have hplus_M :
      Tendsto (fun M : ℕ => ∏ k ∈ Finset.Icc 1 M, (1 + q ^ k))
        atTop (𝓝 (1 / Real.sqrt (theta4 / L))) := by
    have hbdd : BddAbove (Set.range (fun M : ℕ => ∏ k ∈ Finset.Icc 1 M, (1 + q ^ k))) := by
      refine ⟨1 / Real.sqrt (theta4 / L), ?_⟩
      rintro _ ⟨n, rfl⟩
      have hle_even : (∏ k ∈ Finset.Icc 1 n, (1 + q ^ k)) ≤
          ∏ k ∈ Finset.Icc 1 (2 * n), (1 + q ^ k) := hmono (by omega)
      have hsub_mono : Monotone (fun M : ℕ => ∏ k ∈ Finset.Icc 1 (2 * M), (1 + q ^ k)) :=
        fun a b hab => hmono (by omega)
      exact le_trans hle_even (ge_of_tendsto hplus_2M
        (eventually_atTop.mpr ⟨n, fun m hm => hsub_mono hm⟩))
    have hci := tendsto_atTop_ciSup hmono hbdd
    have hci2 : Tendsto (fun M : ℕ => ∏ k ∈ Finset.Icc 1 (2 * M), (1 + q ^ k))
        atTop (𝓝 (⨆ M, ∏ k ∈ Finset.Icc 1 M, (1 + q ^ k))) :=
      hci.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    rwa [tendsto_nhds_unique hci2 hplus_2M] at hci
  have hmul := hodd_lim.mul hplus_M
  rwa [mul_one_div_cancel hsqrt_pos.ne'] at hmul

lemma tendsto_prod_eight :
    Tendsto (fun M : ℕ =>
        1 + 32 * q * (∏ k ∈ Finset.Icc 1 M, ((1 + q ^ k) * (1 + q ^ (2 * k)))) ^ 8)
      atTop (𝓝 3) := by
  obtain ⟨L, hLpos, hL, hLle⟩ := exists_poch_limit q_sq_pos q_sq_lt_half
  have h1 := tendsto_even_plus_sq hLpos hL hLle
  have h2 := tendsto_odd_minus_sq hLpos hL hLle
  have h3 := tendsto_euler_odd_distinct hLpos hL hLle
  have hquot :
      Tendsto (fun M : ℕ =>
          2 * (∏ k ∈ Finset.Icc 1 M, (1 + q ^ (2 * k))) ^ 2 /
          (∏ k ∈ Finset.Icc 1 M, (1 - q ^ (2 * k - 1))) ^ 2)
        atTop (𝓝 (Real.exp (Real.pi / 4))) := by
    have hdiv := h1.div h2 (div_ne_zero theta4_pos.ne' hLpos.ne')
    have hlim : (Real.exp (Real.pi / 4) * theta2 / L) / (theta4 / L) =
        Real.exp (Real.pi / 4) := by
      rw [theta4_eq_theta2]
      field_simp [theta2_pos.ne', hLpos.ne']
    rwa [hlim] at hdiv
  have hprod2 :
      Tendsto (fun M : ℕ =>
          2 * (∏ k ∈ Finset.Icc 1 M, ((1 + q ^ k) * (1 + q ^ (2 * k)))) ^ 2)
        atTop (𝓝 (Real.exp (Real.pi / 4))) := by
    have hmul := hquot.mul (h3.pow 2)
    rw [one_pow, mul_one] at hmul
    refine hmul.congr fun M => ?_
    have hodd_pos : 0 < ∏ k ∈ Finset.Icc 1 M, (1 - q ^ (2 * k - 1)) :=
      Finset.prod_pos fun k hk => by
        rw [Finset.mem_Icc] at hk
        have : q ^ (2 * k - 1) < 1 := pow_lt_one₀ q_pos.le q_lt_one (by omega)
        linarith
    rw [Finset.prod_mul_distrib, mul_pow, mul_pow]
    field_simp [hodd_pos.ne']
  have hpow4 := hprod2.pow 4
  have hexp4 : (Real.exp (Real.pi / 4)) ^ 4 = Real.exp Real.pi := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp4] at hpow4
  have hfinal := (hpow4.const_mul (2 * q)).const_add 1
  have hval : 1 + 2 * q * Real.exp Real.pi = 3 := by
    rw [q, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring
  rw [hval] at hfinal
  refine hfinal.congr fun M => ?_
  ring

/-! ## Section 6: Polynomial monotonicity and `HasSum` -/

lemma poly_nonneg_add {p r : Polynomial ℤ}
    (hp : ∀ i, 0 ≤ p.coeff i) (hr : ∀ i, 0 ≤ r.coeff i) (i : ℕ) :
    0 ≤ (p + r).coeff i := by
  rw [Polynomial.coeff_add]; exact add_nonneg (hp i) (hr i)

lemma poly_nonneg_mul {p r : Polynomial ℤ}
    (hp : ∀ i, 0 ≤ p.coeff i) (hr : ∀ i, 0 ≤ r.coeff i) (i : ℕ) :
    0 ≤ (p * r).coeff i := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hr x.2)

lemma poly_nonneg_pow {p : Polynomial ℤ} (hp : ∀ i, 0 ≤ p.coeff i) (m : ℕ) :
    ∀ i, 0 ≤ (p ^ m).coeff i := by
  induction m with
  | zero =>
    intro i
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ]
    exact poly_nonneg_mul ih hp

lemma poly_nonneg_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ x ∈ s, ∀ i, 0 ≤ (f x).coeff i) :
    ∀ i, 0 ≤ (∏ x ∈ s, f x).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact poly_nonneg_mul (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

noncomputable def factorPoly (n : ℕ) : Polynomial ℤ :=
  ((1 + Polynomial.X ^ n) * (1 + Polynomial.X ^ (2 * n))) ^ 8

lemma factorPoly_coeff_nonneg (n i : ℕ) : 0 ≤ (factorPoly n).coeff i := by
  have h1 : ∀ k : ℕ, ∀ j, 0 ≤ (1 + (Polynomial.X : Polynomial ℤ) ^ k).coeff j := by
    intro k j
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    split_ifs <;> norm_num
  exact poly_nonneg_pow (poly_nonneg_mul (h1 n) (h1 (2 * n))) 8 i

lemma factorPoly_coeff_zero {n : ℕ} (hn : 1 ≤ n) : (factorPoly n).coeff 0 = 1 := by
  rw [factorPoly, Polynomial.coeff_zero_eq_eval_zero]
  simp [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
    zero_pow (by omega : n ≠ 0), zero_pow (by omega : 2 * n ≠ 0)]

lemma X_pow_dvd_factorPoly_sub_one (n : ℕ) :
    (Polynomial.X : Polynomial ℤ) ^ n ∣ factorPoly n - 1 := by
  have hbase : (Polynomial.X : Polynomial ℤ) ^ n ∣
      (1 + Polynomial.X ^ n) * (1 + Polynomial.X ^ (2 * n)) - 1 := by
    refine ⟨1 + Polynomial.X ^ n + Polynomial.X ^ (2 * n), ?_⟩
    have h2 : (Polynomial.X : Polynomial ℤ) ^ (2 * n) = Polynomial.X ^ n * Polynomial.X ^ n := by
      rw [← pow_add, two_mul]
    rw [h2]
    ring
  have hpow : ∀ (P : Polynomial ℤ) (m : ℕ), P - 1 ∣ P ^ m - 1 := by
    intro P m
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨Q, hQ⟩ := ih
      refine ⟨P ^ m + Q, ?_⟩
      linear_combination hQ
  exact dvd_trans hbase (hpow _ 8)

lemma X_pow_dvd_prod_sub_one {k M : ℕ} :
    (Polynomial.X : Polynomial ℤ) ^ (k + 1) ∣
      (∏ n ∈ Finset.Icc (k + 1) M, factorPoly n) - 1 := by
  induction M with
  | zero =>
    have h : Finset.Icc (k + 1) 0 = ∅ := by simp
    rw [h, Finset.prod_empty, sub_self]
    exact dvd_zero _
  | succ M ih =>
    rcases lt_or_ge M k with hlt | hge
    · have h : Finset.Icc (k + 1) (M + 1) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [h, Finset.prod_empty, sub_self]
      exact dvd_zero _
    · have hIcc : Finset.Icc (k + 1) (M + 1) = insert (M + 1) (Finset.Icc (k + 1) M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      have hf : (Polynomial.X : Polynomial ℤ) ^ (k + 1) ∣ factorPoly (M + 1) - 1 :=
        dvd_trans (pow_dvd_pow _ (by omega : k + 1 ≤ M + 1))
          (X_pow_dvd_factorPoly_sub_one (M + 1))
      obtain ⟨A, hA⟩ := hf
      obtain ⟨B, hB⟩ := ih
      refine ⟨A * (∏ n ∈ Finset.Icc (k + 1) M, factorPoly n) + B, ?_⟩
      linear_combination (∏ n ∈ Finset.Icc (k + 1) M, factorPoly n) * hA + hB

lemma coeff_polyTrunc_nonneg (M k : ℕ) : 0 ≤ (polyTrunc M).coeff k := by
  unfold polyTrunc
  have h1 : ∀ j, 0 ≤ (1 : Polynomial ℤ).coeff j := fun j => by
    rw [Polynomial.coeff_one]; split_ifs <;> norm_num
  have h32 : ∀ j, 0 ≤ (32 * Polynomial.X : Polynomial ℤ).coeff j := fun j => by
    rw [show (32 : Polynomial ℤ) = Polynomial.C 32 from rfl,
      Polynomial.coeff_C_mul, Polynomial.coeff_X]
    split_ifs <;> norm_num
  exact poly_nonneg_add h1
    (poly_nonneg_mul h32 (poly_nonneg_prod _ _ fun n _ => factorPoly_coeff_nonneg n)) k

lemma coeff_polyTrunc_le {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (k : ℕ) :
    (polyTrunc M₁).coeff k ≤ (polyTrunc M₂).coeff k := by
  have hsub : polyTrunc M₂ - polyTrunc M₁ =
      32 * Polynomial.X * (∏ n ∈ Finset.Icc 1 M₁, factorPoly n) *
        ((∏ n ∈ Finset.Icc (M₁ + 1) M₂, factorPoly n) - 1) := by
    have hsplit :
        ∏ n ∈ Finset.Icc 1 M₂, factorPoly n =
          (∏ n ∈ Finset.Icc 1 M₁, factorPoly n) *
          (∏ n ∈ Finset.Icc (M₁ + 1) M₂, factorPoly n) := by
      rw [← Finset.prod_union (by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_Icc] at hx1 hx2; omega)]
      congr 1
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    unfold polyTrunc
    change (1 + 32 * Polynomial.X * ∏ n ∈ Finset.Icc 1 M₂, factorPoly n) -
        (1 + 32 * Polynomial.X * ∏ n ∈ Finset.Icc 1 M₁, factorPoly n) = _
    rw [hsplit]
    ring
  have hprod_sub_nn : ∀ i, 0 ≤ ((∏ n ∈ Finset.Icc (M₁ + 1) M₂, factorPoly n) - 1).coeff i := by
    intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_one]
    split_ifs with hi
    · subst hi
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      have h1 : ∏ n ∈ Finset.Icc (M₁ + 1) M₂, (factorPoly n).eval 0 = 1 :=
        Finset.prod_eq_one fun n hn => by
          rw [Finset.mem_Icc] at hn
          rw [← Polynomial.coeff_zero_eq_eval_zero]
          exact factorPoly_coeff_zero (by omega)
      rw [h1]; norm_num
    · rw [sub_zero]
      exact poly_nonneg_prod _ _ (fun n _ => factorPoly_coeff_nonneg n) i
  have h32 : ∀ j, 0 ≤ (32 * Polynomial.X : Polynomial ℤ).coeff j := fun j => by
    rw [show (32 : Polynomial ℤ) = Polynomial.C 32 from rfl,
      Polynomial.coeff_C_mul, Polynomial.coeff_X]
    split_ifs <;> norm_num
  have hnn : 0 ≤ (polyTrunc M₂ - polyTrunc M₁).coeff k := by
    rw [hsub]
    exact poly_nonneg_mul
      (poly_nonneg_mul h32 (poly_nonneg_prod _ _ fun n _ => factorPoly_coeff_nonneg n))
      hprod_sub_nn k
  rw [Polynomial.coeff_sub] at hnn
  linarith

lemma coeff_polyTrunc_eq_a {M k : ℕ} (h : k ≤ M) : (polyTrunc M).coeff k = a k := by
  have hsub : polyTrunc M - polyTrunc k =
      32 * Polynomial.X * (∏ n ∈ Finset.Icc 1 k, factorPoly n) *
        ((∏ n ∈ Finset.Icc (k + 1) M, factorPoly n) - 1) := by
    have hsplit :
        ∏ n ∈ Finset.Icc 1 M, factorPoly n =
          (∏ n ∈ Finset.Icc 1 k, factorPoly n) *
          (∏ n ∈ Finset.Icc (k + 1) M, factorPoly n) := by
      rw [← Finset.prod_union (by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_Icc] at hx1 hx2; omega)]
      congr 1
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    unfold polyTrunc
    change (1 + 32 * Polynomial.X * ∏ n ∈ Finset.Icc 1 M, factorPoly n) -
        (1 + 32 * Polynomial.X * ∏ n ∈ Finset.Icc 1 k, factorPoly n) = _
    rw [hsplit]
    ring
  have hdvd : (Polynomial.X : Polynomial ℤ) ^ (k + 1) ∣ polyTrunc M - polyTrunc k := by
    rw [hsub]
    exact dvd_mul_of_dvd_right X_pow_dvd_prod_sub_one _
  obtain ⟨Q, hQ⟩ := hdvd
  have hzero : (polyTrunc M - polyTrunc k).coeff k = 0 := by
    rw [hQ, Polynomial.coeff_X_pow_mul']
    simp
  rw [Polynomial.coeff_sub] at hzero
  unfold a
  linarith

lemma coeff_polyTrunc_le_a (M k : ℕ) : (polyTrunc M).coeff k ≤ a k := by
  have h1 := coeff_polyTrunc_le (le_max_left M k) k
  have h2 := coeff_polyTrunc_eq_a (le_max_right M k)
  linarith

lemma a_nonneg (k : ℕ) : 0 ≤ a k := coeff_polyTrunc_nonneg k k

lemma eval_polyTrunc_eq (M : ℕ) :
    (polyTrunc M).eval₂ (Int.castRingHom ℝ) q =
      1 + 32 * q * (∏ n ∈ Finset.Icc 1 M, ((1 + q ^ n) * (1 + q ^ (2 * n)))) ^ 8 := by
  unfold polyTrunc
  have hhom : ∀ p : Polynomial ℤ,
      p.eval₂ (Int.castRingHom ℝ) q = Polynomial.eval₂RingHom (Int.castRingHom ℝ) q p :=
    fun _ => rfl
  have hX : Polynomial.eval₂RingHom (Int.castRingHom ℝ) q Polynomial.X = q :=
    Polynomial.eval₂_X _ _
  rw [hhom, map_add, map_one, map_mul, map_mul, map_ofNat, hX, map_prod]
  simp only [map_pow, map_mul, map_add, map_one, hX, Finset.prod_pow]

lemma hasSum_a_mul_q : HasSum (fun k : ℕ => (a k : ℝ) * q ^ k) 3 := by
  let F : ℕ → ℝ := fun M => (polyTrunc M).eval₂ (Int.castRingHom ℝ) q
  have hF_tendsto : Tendsto F atTop (𝓝 3) := by
    simpa only [F, eval_polyTrunc_eq] using tendsto_prod_eight
  have hF_mono : Monotone F := by
    refine monotone_nat_of_le_succ fun M => ?_
    simp only [F, eval_polyTrunc_eq]
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    have hfac : 1 ≤ (1 + q ^ (M + 1)) * (1 + q ^ (2 * (M + 1))) := by
      have h1 : 1 ≤ 1 + q ^ (M + 1) := by linarith [pow_nonneg q_pos.le (M + 1)]
      have h2 : 1 ≤ 1 + q ^ (2 * (M + 1)) := by linarith [pow_nonneg q_pos.le (2 * (M + 1))]
      nlinarith
    have hprod_nn : 0 ≤ ∏ n ∈ Finset.Icc 1 M, ((1 + q ^ n) * (1 + q ^ (2 * n))) :=
      Finset.prod_nonneg fun n _ => mul_nonneg
        (by linarith [pow_nonneg q_pos.le n]) (by linarith [pow_nonneg q_pos.le (2 * n)])
    have hle : (∏ n ∈ Finset.Icc 1 M, ((1 + q ^ n) * (1 + q ^ (2 * n)))) ^ 8 ≤
        (((1 + q ^ (M + 1)) * (1 + q ^ (2 * (M + 1)))) *
          ∏ n ∈ Finset.Icc 1 M, ((1 + q ^ n) * (1 + q ^ (2 * n)))) ^ 8 :=
      pow_le_pow_left₀ hprod_nn (by nlinarith) 8
    nlinarith [q_pos]
  have hF_le_3 : ∀ M : ℕ, F M ≤ 3 := fun M =>
    ge_of_tendsto hF_tendsto (eventually_atTop.mpr ⟨M, fun n hn => hF_mono hn⟩)
  have hpartial_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, (a k : ℝ) * q ^ k ≤ 3 := by
    intro N
    have h1 : ∑ k ∈ Finset.range N, (a k : ℝ) * q ^ k =
        ∑ k ∈ Finset.range N, ((polyTrunc N).coeff k : ℝ) * q ^ k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [coeff_polyTrunc_eq_a (le_of_lt (Finset.mem_range.mp hk))]
    rw [h1]
    let D := max N ((polyTrunc N).natDegree + 1)
    have h2 : ∑ k ∈ Finset.range N, ((polyTrunc N).coeff k : ℝ) * q ^ k ≤
        ∑ k ∈ Finset.range D, ((polyTrunc N).coeff k : ℝ) * q ^ k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _)) ?_
      intro k _ _
      have hc : (0 : ℝ) ≤ ((polyTrunc N).coeff k : ℝ) := by
        exact_mod_cast coeff_polyTrunc_nonneg N k
      exact mul_nonneg hc (pow_nonneg q_pos.le k)
    have h3 : ∑ k ∈ Finset.range D, ((polyTrunc N).coeff k : ℝ) * q ^ k = F N := by
      dsimp only [F]
      rw [Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℝ)
        (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right N _))]
      simp only [Int.coe_castRingHom]
      rfl
    exact le_trans (le_trans h2 (le_of_eq h3)) (hF_le_3 N)
  have ha_nn : ∀ k : ℕ, 0 ≤ (a k : ℝ) * q ^ k := fun k => by
    have hc : (0 : ℝ) ≤ (a k : ℝ) := by exact_mod_cast a_nonneg k
    exact mul_nonneg hc (pow_nonneg q_pos.le k)
  have hsum : Summable (fun k : ℕ => (a k : ℝ) * q ^ k) :=
    summable_of_sum_range_le ha_nn hpartial_le
  have hle3 : ∑' k : ℕ, (a k : ℝ) * q ^ k ≤ 3 :=
    hsum.tsum_le_of_sum_range_le hpartial_le
  have hge3 : 3 ≤ ∑' k : ℕ, (a k : ℝ) * q ^ k := by
    refine le_of_tendsto hF_tendsto (Eventually.of_forall fun M => ?_)
    have hFM : F M = ∑ k ∈ Finset.range ((polyTrunc M).natDegree + 1),
        ((polyTrunc M).coeff k : ℝ) * q ^ k := by
      dsimp only [F]
      rw [Polynomial.eval₂_eq_sum_range]
      simp only [Int.coe_castRingHom]
    rw [hFM]
    have h1 : ∑ k ∈ Finset.range ((polyTrunc M).natDegree + 1),
          ((polyTrunc M).coeff k : ℝ) * q ^ k ≤
        ∑ k ∈ Finset.range ((polyTrunc M).natDegree + 1), (a k : ℝ) * q ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (coeff_polyTrunc_le_a M k))
        (pow_nonneg q_pos.le k)
    exact le_trans h1 (hsum.sum_le_tsum _ fun k _ => ha_nn k)
  have heq : ∑' k : ℕ, (a k : ℝ) * q ^ k = 3 := le_antisymm hle3 hge3
  rw [← heq]
  exact hsum.hasSum

theorem main_proof :
    HasSum (fun k : ℕ => (a k : ℝ) / Real.exp ((k : ℝ) * Real.pi)) 3 := by
  refine hasSum_a_mul_q.congr_fun fun k => ?_
  rw [q, ← Real.exp_nat_mul, mul_neg, Real.exp_neg, div_eq_mul_inv]

end OMA.A097243Proof

open OMA.A097243Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a097243.main :=
  main_proof
