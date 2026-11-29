import OMAStatements.S_oeis_a386656
import Mathlib

/-!
# Proof of OEIS A386656 modulo 6 periodicity

We prove that for `n ≥ 6`, `a(n)` is an integer whose residue modulo 6 equals
`[4, 3, 2, 1, 0, 1][n % 6]`.

Outline:
1. Using the formal derivative on `PowerSeries ℚ`, we prove that the scaled coefficients
   `c m r = m! * [x^m] (W^r / r!)` are integers satisfying the recurrence
   `c (k + 1) (r + 1) = ∑ j ≤ k, C(k, j) * w_int (j + 1) * c (k - j) r`,
   and vanish for `m < r`.
2. We prove Abel's binomial theorem over `ℚ` (via polynomial differentiation and the
   vanishing of `n`-th finite differences of degree `< n` polynomials) and deduce that
   `∑ r ≤ m, c m r = b m`, where `b 0 = 1` and `b m = (1 - m)^(m - 1)` for `m ≥ 1`.
3. Expanding `a k` yields an exact integer formula
   `z k = ∑ n ≤ k, ∑ j ≤ n, C(k, j) * 3^(n * j) * c (k - j) (n - j)`.
4. Modulo 3, all terms with `j ≥ 1` vanish, so `z k ≡ b k (mod 3)`.
5. Modulo 2, `3^(n * j) ≡ 1`, so reindexing gives
   `z k ≡ ∑ m ≤ k, C(k, m) * b m ≡ k + 2^(k - 1) ≡ k (mod 2)` for `k ≥ 2`.
6. Combining the congruences modulo 2 and modulo 3 determines `z n % 6` in all six cases.
-/

namespace OMA.A386656Proof

open OMA.S_oeis_a386656 PowerSeries

/-! ### Part 1: Formal derivative and divided-power integrality of `W` -/

/-- The integer EGF coefficients of `W`: `w_int 0 = 0`, `w_int n = (-n)^(n - 1)` for `n ≥ 1`. -/
def w_int (n : ℕ) : ℤ :=
  if n = 0 then 0 else (-1 : ℤ) ^ (n - 1) * (n : ℤ) ^ (n - 1)

lemma coeff_W_eq (n : ℕ) :
    PowerSeries.coeff n W = (w_int n : ℚ) / (n.factorial : ℚ) := by
  unfold W w_int
  rw [PowerSeries.coeff_mk]
  split_ifs with h
  · simp
  · push_cast; rfl

/-- Formal derivative of a power series over `ℚ`. -/
noncomputable def pderiv (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (k + 1 : ℚ) * PowerSeries.coeff (k + 1) f

lemma coeff_pderiv (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (pderiv f) = (k + 1 : ℚ) * PowerSeries.coeff (k + 1) f := by
  simp [pderiv]

lemma pderiv_mul (f g : PowerSeries ℚ) :
    pderiv (f * g) = pderiv f * g + f * pderiv g := by
  ext k
  rw [coeff_pderiv, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (pderiv f) * PowerSeries.coeff j g)]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j (pderiv g))]
  simp only [coeff_pderiv]
  have hsplit : (k + 1 : ℚ) * ∑ i ∈ Finset.range (k + 2),
      PowerSeries.coeff i f * PowerSeries.coeff (k + 1 - i) g =
      ∑ i ∈ Finset.range (k + 2), (i : ℚ) * PowerSeries.coeff i f * PowerSeries.coeff (k + 1 - i) g +
      ∑ i ∈ Finset.range (k + 2), PowerSeries.coeff i f * ((k + 1 - i : ℕ) : ℚ) * PowerSeries.coeff (k + 1 - i) g := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnat : (i : ℚ) + ((k + 1 - i : ℕ) : ℚ) = (k + 1 : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le hi'
    linear_combination (PowerSeries.coeff i f * PowerSeries.coeff (k + 1 - i) g) * hnat.symm
  rw [hsplit]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : k + 1 - (i + 1) = k - i := by omega
    rw [this]; push_cast; ring
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : k + 1 - i = (k - i) + 1 := by omega
    rw [hsub]; push_cast; ring

lemma pderiv_pow (f : PowerSeries ℚ) :
    ∀ r : ℕ, pderiv (f ^ (r + 1)) = PowerSeries.C ((r + 1 : ℚ)) * f ^ r * pderiv f
  | 0 => by
    simp [pow_one, pow_zero]
  | r + 1 => by
    rw [pow_succ, pderiv_mul, pderiv_pow f r]
    have hC : PowerSeries.C (((r + 1 : ℕ) : ℚ) + 1) = PowerSeries.C ((r : ℚ) + 1) + 1 := by
      push_cast; rw [map_add, map_one]
    rw [hC]
    ring

lemma pderiv_C_mul (a : ℚ) (f : PowerSeries ℚ) :
    pderiv (PowerSeries.C a * f) = PowerSeries.C a * pderiv f := by
  ext k
  simp [coeff_pderiv, PowerSeries.coeff_C_mul]
  ring

/-- Integer scaled coefficients `c m r = m! * [x^m] (W^r / r!)`. -/
def c : ℕ → ℕ → ℤ
  | m, 0 => if m = 0 then 1 else 0
  | 0, _ + 1 => 0
  | k + 1, r + 1 =>
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * w_int (j + 1) * c (k - j) r

lemma c_eq_zero_of_lt : ∀ r m : ℕ, m < r → c m r = 0
  | 0, _, h => by omega
  | _ + 1, 0, _ => rfl
  | r + 1, k + 1, h => by
    unfold c
    refine Finset.sum_eq_zero fun j _ => ?_
    have : k - j < r := by omega
    rw [c_eq_zero_of_lt r (k - j) this, mul_zero]

lemma coeff_W_div_fact (r m : ℕ) :
    (m.factorial : ℚ) * PowerSeries.coeff m (PowerSeries.C ((r.factorial : ℚ)⁻¹) * W ^ r) =
      (c m r : ℚ) := by
  induction r generalizing m with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, mul_one,
      PowerSeries.coeff_one, c]
    split_ifs with h <;> simp [h]
  | succ r ih =>
    cases m with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, PowerSeries.coeff_C_mul, c,
        Int.cast_zero]
      have hW0 : PowerSeries.constantCoeff W = 0 := by
        simpa [PowerSeries.coeff_zero_eq_constantCoeff, w_int] using coeff_W_eq 0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hW0, zero_pow (Nat.succ_ne_zero r),
        mul_zero]
    | succ k =>
      have hder : pderiv (PowerSeries.C (((r + 1).factorial : ℚ)⁻¹) * W ^ (r + 1)) =
          pderiv W * (PowerSeries.C ((r.factorial : ℚ)⁻¹) * W ^ r) := by
        rw [pderiv_C_mul, pderiv_pow]
        have hfact : ((r + 1).factorial : ℚ) = (r + 1 : ℚ) * (r.factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hC : PowerSeries.C (((r + 1).factorial : ℚ)⁻¹) * PowerSeries.C (r + 1 : ℚ) =
            PowerSeries.C ((r.factorial : ℚ)⁻¹) := by
          rw [← map_mul]
          congr 1
          rw [hfact, mul_inv]
          have hr1 : (r + 1 : ℚ) ≠ 0 := by positivity
          field_simp [hr1]
        calc PowerSeries.C (((r + 1).factorial : ℚ)⁻¹) *
              (PowerSeries.C (r + 1 : ℚ) * W ^ r * pderiv W)
            = (PowerSeries.C (((r + 1).factorial : ℚ)⁻¹) * PowerSeries.C (r + 1 : ℚ)) *
              W ^ r * pderiv W := by ring
          _ = PowerSeries.C ((r.factorial : ℚ)⁻¹) * W ^ r * pderiv W := by rw [hC]
          _ = pderiv W * (PowerSeries.C ((r.factorial : ℚ)⁻¹) * W ^ r) := by ring
      have hcoeff := congrArg (PowerSeries.coeff k) hder
      rw [coeff_pderiv] at hcoeff
      conv_rhs at hcoeff =>
        rw [PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i (pderiv W) *
              PowerSeries.coeff j (PowerSeries.C ((r.factorial : ℚ)⁻¹) * W ^ r))]
      have hfac_succ : ((k + 1).factorial : ℚ) = (k.factorial : ℚ) * (k + 1 : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac_succ, mul_assoc, hcoeff, Finset.mul_sum]
      simp only [c, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [coeff_pderiv, coeff_W_eq]
      have hih := ih (k - j)
      have hkj_ne : ((k - j).factorial : ℚ) ≠ 0 := by positivity
      have hj_ne : (j.factorial : ℚ) ≠ 0 := by positivity
      have hj1_ne : (j + 1 : ℚ) ≠ 0 := by positivity
      have hcoeff_r : PowerSeries.coeff (k - j) (PowerSeries.C ((r.factorial : ℚ)⁻¹) * W ^ r) =
          (c (k - j) r : ℚ) / ((k - j).factorial : ℚ) := by
        rw [← hih]; field_simp [hkj_ne]
      rw [hcoeff_r]
      have hchoose : (k.choose j : ℚ) * (j.factorial : ℚ) * ((k - j).factorial : ℚ) =
          (k.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
      have hjfac : ((j + 1).factorial : ℚ) = (j + 1 : ℚ) * (j.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hjfac]
      field_simp [hj1_ne, hj_ne, hkj_ne]
      linear_combination (w_int (j + 1) : ℚ) * (c (k - j) r : ℚ) * hchoose.symm

/-! ### Part 2: Abel's binomial theorem and the row sum of `c` -/

/-- `n`-th finite difference of a polynomial of degree `d < n` vanishes. -/
lemma finite_diff_pow_eq_zero :
    ∀ (n d : ℕ), d < n → ∀ (a b : ℚ),
      ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * (a + k * b) ^ d = 0
  | 0, _, hd, _, _ => by omega
  | n + 1, 0, _, a, b => by
    have h := add_pow (-1 : ℚ) (1 : ℚ) (n + 1)
    simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero n), one_pow, mul_one] at h
    simpa [mul_comm, pow_zero] using h.symm
  | n + 1, d + 1, hd, a, b => by
    have hsplit : ∑ k ∈ Finset.range (n + 2),
        (-1 : ℚ) ^ k * ((n + 1).choose k : ℚ) * (a + k * b) ^ (d + 1) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ k * (n.choose k : ℚ) * ((a + k * b) ^ (d + 1) - (a + (k + 1 : ℚ) * b) ^ (d + 1)) := by
      have h1 : ∑ k ∈ Finset.range (n + 2),
          (-1 : ℚ) ^ k * ((n + 1).choose k : ℚ) * (a + k * b) ^ (d + 1) =
          (a + 0 * b) ^ (d + 1) +
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ) * (a + ((k + 1 : ℕ) : ℚ) * b) ^ (d + 1) := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      rw [h1]
      have h2 : ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ) * (a + ((k + 1 : ℕ) : ℚ) * b) ^ (d + 1) =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ (k + 1) * (n.choose k : ℚ) * (a + (k + 1 : ℚ) * b) ^ (d + 1) +
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ (k + 1) * (n.choose (k + 1) : ℚ) * (a + ((k + 1 : ℕ) : ℚ) * b) ^ (d + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ]; push_cast; ring
      rw [h2]
      have h3 : (a + 0 * b) ^ (d + 1) +
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ (k + 1) * (n.choose (k + 1) : ℚ) * (a + ((k + 1 : ℕ) : ℚ) * b) ^ (d + 1) =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ k * (n.choose k : ℚ) * (a + k * b) ^ (d + 1) := by
        have hstep := Finset.sum_range_succ'
          (fun k => (-1 : ℚ) ^ k * (n.choose k : ℚ) * (a + k * b) ^ (d + 1)) (n + 1)
        rw [Finset.sum_range_succ] at hstep
        simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero,
          pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one] at hstep
        simp only [zero_mul, add_zero]
        linarith
      have h4 : ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ k * (n.choose k : ℚ) * ((a + k * b) ^ (d + 1) - (a + (k + 1 : ℚ) * b) ^ (d + 1)) =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ k * (n.choose k : ℚ) * (a + k * b) ^ (d + 1) +
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ (k + 1) * (n.choose k : ℚ) * (a + (k + 1 : ℚ) * b) ^ (d + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ]; ring
      linarith
    rw [hsplit]
    have hexp : ∀ k : ℕ,
        (a + k * b) ^ (d + 1) - (a + (k + 1 : ℚ) * b) ^ (d + 1) =
        - ∑ j ∈ Finset.range (d + 1),
            ((d + 1).choose j : ℚ) * b ^ (d + 1 - j) * (a + k * b) ^ j := by
      intro k
      have hpow : (a + (k + 1 : ℚ) * b) ^ (d + 1) =
          (∑ j ∈ Finset.range (d + 1),
            ((d + 1).choose j : ℚ) * b ^ (d + 1 - j) * (a + k * b) ^ j) +
          (a + k * b) ^ (d + 1) := by
        have h1 : (a + (k + 1 : ℚ) * b) ^ (d + 1) = ((a + k * b) + b) ^ (d + 1) := by ring
        rw [h1, add_pow, Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      linarith
    simp_rw [hexp, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjlt : j < n := by
      have := Finset.mem_range.mp hj
      omega
    have hfactor : ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (n.choose k : ℚ) * (((d + 1).choose j : ℚ) * b ^ (d + 1 - j) * (a + k * b) ^ j) =
        ((d + 1).choose j : ℚ) * b ^ (d + 1 - j) *
          ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * (a + k * b) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfactor, finite_diff_pow_eq_zero n j hjlt a b, mul_zero]

/-- The auxiliary term in Abel's binomial theorem. -/
def abelTerm (y z : ℚ) (m : ℕ) : ℚ :=
  if m = 0 then 1 else y * (y + m * z) ^ (m - 1)

/-- Polynomial form of Abel's binomial theorem over `ℚ[X]`. -/
lemma abel_poly (y z : ℚ) :
    ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : ℚ) * abelTerm y z (n - k)) *
          (Polynomial.X + Polynomial.C (k * z)) ^ k) =
      (Polynomial.X + Polynomial.C (y + n * z)) ^ n
  | 0 => by simp [abelTerm]
  | n + 1 => by
    set P : Polynomial ℚ := ∑ k ∈ Finset.range (n + 2),
      Polynomial.C (((n + 1).choose k : ℚ) * abelTerm y z (n + 1 - k)) *
        (Polynomial.X + Polynomial.C (k * z)) ^ k
    set Q : Polynomial ℚ := (Polynomial.X + Polynomial.C (y + ((n + 1 : ℕ) : ℚ) * z)) ^ (n + 1)
    have hder : Polynomial.derivative (P - Q) = 0 := by
      rw [map_sub, sub_eq_zero]
      have hP : Polynomial.derivative P =
          Polynomial.C (n + 1 : ℚ) *
            ((∑ k ∈ Finset.range (n + 1),
              Polynomial.C ((n.choose k : ℚ) * abelTerm y z (n - k)) *
                (Polynomial.X + Polynomial.C (k * z)) ^ k).comp (Polynomial.X + Polynomial.C z)) := by
        simp only [P, map_sum]
        rw [Finset.sum_range_succ']
        simp only [pow_zero, mul_one, Polynomial.derivative_C, add_zero]
        rw [Polynomial.sum_comp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_add,
          Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one]
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.add_comp,
          Polynomial.X_comp, Polynomial.C_comp]
        have hch : (((n + 1).choose (k + 1) : ℚ) * (k + 1 : ℚ)) =
            (n + 1 : ℚ) * (n.choose k : ℚ) := by
          have := Nat.add_one_mul_choose_eq n k
          exact_mod_cast this.symm
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hlin : Polynomial.X + Polynomial.C (((k + 1 : ℕ) : ℚ) * z) =
            Polynomial.X + Polynomial.C z + Polynomial.C ((k : ℚ) * z) := by
          push_cast; rw [add_mul, one_mul, map_add]; ring
        rw [hsub, hlin]
        have hCmul : Polynomial.C (((n + 1).choose (k + 1) : ℚ) * abelTerm y z (n - k)) *
            ((k + 1 : ℕ) : Polynomial ℚ) =
            Polynomial.C (n + 1 : ℚ) * Polynomial.C ((n.choose k : ℚ) * abelTerm y z (n - k)) := by
          rw [show ((k + 1 : ℕ) : Polynomial ℚ) = Polynomial.C (k + 1 : ℚ) by simp]
          rw [← map_mul, ← map_mul]
          congr 1
          linear_combination abelTerm y z (n - k) * hch
        calc Polynomial.C (((n + 1).choose (k + 1) : ℚ) * abelTerm y z (n - k)) *
              (((k + 1 : ℕ) : Polynomial ℚ) * (Polynomial.X + Polynomial.C z + Polynomial.C (↑k * z)) ^ k)
            = (Polynomial.C (((n + 1).choose (k + 1) : ℚ) * abelTerm y z (n - k)) *
                ((k + 1 : ℕ) : Polynomial ℚ)) *
                (Polynomial.X + Polynomial.C z + Polynomial.C (↑k * z)) ^ k := by ring
          _ = Polynomial.C (n + 1 : ℚ) *
                (Polynomial.C ((n.choose k : ℚ) * abelTerm y z (n - k)) *
                  (Polynomial.X + Polynomial.C z + Polynomial.C (↑k * z)) ^ k) := by
              rw [hCmul]; ring
      rw [hP, abel_poly y z n, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.C_comp]
      have hQ : Polynomial.derivative Q =
          Polynomial.C (n + 1 : ℚ) *
            (Polynomial.X + Polynomial.C (y + ((n + 1 : ℕ) : ℚ) * z)) ^ n := by
        simp only [Q]
        rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
          Polynomial.derivative_C, add_zero, mul_one]
        push_cast; rfl
      rw [hQ]
      congr 2
      push_cast; rw [add_mul, one_mul, map_add, map_add, map_add]; ring
    have hconst : P - Q = Polynomial.C ((P - Q).coeff 0) :=
      Polynomial.eq_C_of_derivative_eq_zero hder
    have heval : Polynomial.eval (-y - ((n + 1 : ℕ) : ℚ) * z) (P - Q) = 0 := by
      rw [Polynomial.eval_sub]
      have hQ0 : Polynomial.eval (-y - ((n + 1 : ℕ) : ℚ) * z) Q = 0 := by
        simp only [Q, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C]
        have : -y - ((n + 1 : ℕ) : ℚ) * z + (y + ((n + 1 : ℕ) : ℚ) * z) = 0 := by ring
        rw [this, zero_pow (Nat.succ_ne_zero n)]
      have hP0 : Polynomial.eval (-y - ((n + 1 : ℕ) : ℚ) * z) P = 0 := by
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
        have hterm : ∀ k ∈ Finset.range (n + 2),
            ((n + 1).choose k : ℚ) * abelTerm y z (n + 1 - k) *
              (-y - ((n + 1 : ℕ) : ℚ) * z + (k : ℚ) * z) ^ k =
            y * ((-1 : ℚ) ^ k * ((n + 1).choose k : ℚ) *
              ((y + ((n + 1 : ℕ) : ℚ) * z) + (k : ℚ) * (-z)) ^ n) := by
          intro k hk
          have hk' : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hbase : -y - ((n + 1 : ℕ) : ℚ) * z + (k : ℚ) * z =
              -((y + ((n + 1 : ℕ) : ℚ) * z) + (k : ℚ) * (-z)) := by ring
          rw [hbase, neg_pow]
          by_cases hkn : k = n + 1
          · subst hkn
            simp only [Nat.sub_self, abelTerm, ite_true, mul_one]
            have hbase0 : (y + ((n + 1 : ℕ) : ℚ) * z) + ((n + 1 : ℕ) : ℚ) * (-z) = y := by ring
            rw [hbase0, pow_succ]; ring
          · have hsub_ne : n + 1 - k ≠ 0 := by omega
            simp only [abelTerm, hsub_ne, ite_false]
            have hbase2 : y + ((n + 1 - k : ℕ) : ℚ) * z =
                (y + ((n + 1 : ℕ) : ℚ) * z) + (k : ℚ) * (-z) := by
              rw [Nat.cast_sub hk']; ring
            rw [hbase2]
            have hexp : k + (n + 1 - k - 1) = n := by omega
            calc ((n + 1).choose k : ℚ) *
                  (y * ((y + ((n + 1 : ℕ) : ℚ) * z) + (k : ℚ) * (-z)) ^ (n + 1 - k - 1)) *
                  ((-1 : ℚ) ^ k * ((y + ((n + 1 : ℕ) : ℚ) * z) + (k : ℚ) * (-z)) ^ k)
                = y * ((-1 : ℚ) ^ k * ((n + 1).choose k : ℚ) *
                    (((y + ((n + 1 : ℕ) : ℚ) * z) + (k : ℚ) * (-z)) ^ k *
                      ((y + ((n + 1 : ℕ) : ℚ) * z) + (k : ℚ) * (-z)) ^ (n + 1 - k - 1))) := by ring
              _ = y * ((-1 : ℚ) ^ k * ((n + 1).choose k : ℚ) *
                    ((y + ((n + 1 : ℕ) : ℚ) * z) + (k : ℚ) * (-z)) ^ n) := by
                  rw [← pow_add, hexp]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
          finite_diff_pow_eq_zero (n + 1) n (Nat.lt_succ_self n), mul_zero]
      rw [hP0, hQ0, sub_self]
    rw [hconst, Polynomial.eval_C] at heval
    rw [heval, map_zero] at hconst
    exact sub_eq_zero.mp hconst

/-- The closed-form row sum `b 0 = 1`, `b m = (1 - m)^(m - 1)` for `m ≥ 1`. -/
def b (m : ℕ) : ℤ :=
  if m = 0 then 1 else (1 - (m : ℤ)) ^ (m - 1)

lemma b_succ_eq_sum (k : ℕ) :
    b (k + 1) = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * w_int (j + 1) * b (k - j) := by
  have habel := congrArg (Polynomial.eval (-1 : ℚ)) (abel_poly 1 (-1) k)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X] at habel
  have hcast : (b (k + 1) : ℚ) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * (w_int (j + 1) : ℚ) * (b (k - j) : ℚ) := by
    have hrhs : (-1 + (1 + (k : ℚ) * (-1))) ^ k = (b (k + 1) : ℚ) := by
      simp only [b, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      push_cast; congr 1; ring
    rw [← hrhs, ← habel]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw : (-1 + (j : ℚ) * (-1)) ^ j = (w_int (j + 1) : ℚ) := by
      simp only [w_int, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      push_cast
      rw [← mul_pow]
      congr 1; ring
    have hb : abelTerm 1 (-1) (k - j) = (b (k - j) : ℚ) := by
      unfold abelTerm b
      split_ifs with h
      · simp
      · push_cast; rw [one_mul]; congr 1; ring
    rw [← hw, ← hb]; ring
  exact_mod_cast hcast

lemma sum_c_eq_b : ∀ m : ℕ, ∑ r ∈ Finset.range (m + 1), c m r = b m
  | 0 => by simp [c, b]
  | k + 1 => by
    rw [Finset.sum_range_succ']
    have hc0 : c (k + 1) 0 = 0 := rfl
    rw [hc0, add_zero]
    simp only [c]
    rw [Finset.sum_comm]
    rw [b_succ_eq_sum k]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.mul_sum]
    congr 1
    have htrim : ∑ r ∈ Finset.range (k + 1), c (k - j) r =
        ∑ r ∈ Finset.range (k - j + 1), c (k - j) r := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr => ?_).symm
      exact c_eq_zero_of_lt r (k - j) (by simp only [Finset.mem_range, not_lt] at hr; omega)
    rw [htrim]
    exact sum_c_eq_b (k - j)

/-! ### Part 3: Explicit integer formula for `a k` -/

/-- Exact integer expression for `a k`. -/
def z (k : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (n + 1),
    (k.choose j : ℤ) * (3 : ℤ) ^ (n * j) * c (k - j) (n - j)

lemma a_eq_z (k : ℕ) : a k = (z k : ℚ) := by
  unfold a z
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  unfold term
  rw [add_pow, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjk : j ≤ k := le_trans hjn hnk
  have hterm : PowerSeries.C ((n.factorial : ℚ)⁻¹) *
      ((PowerSeries.C ((3 : ℚ) ^ n) * PowerSeries.X) ^ j * W ^ (n - j) * (n.choose j : PowerSeries ℚ)) =
      PowerSeries.C ((3 : ℚ) ^ (n * j) * (j.factorial : ℚ)⁻¹) *
        (PowerSeries.X ^ j * (PowerSeries.C (((n - j).factorial : ℚ)⁻¹) * W ^ (n - j))) := by
    rw [mul_pow, ← map_pow, ← pow_mul]
    have hch : ((n.choose j : ℚ) * (n.factorial : ℚ)⁻¹) =
        (j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹ := by
      have hfac := Nat.choose_mul_factorial_mul_factorial hjn
      have hfacQ : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
          (n.factorial : ℚ) := by exact_mod_cast hfac
      have h1 : (j.factorial : ℚ) ≠ 0 := by positivity
      have h2 : ((n - j).factorial : ℚ) ≠ 0 := by positivity
      have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
      field_simp [h1, h2, h3]
      linarith
    have hnatC : (n.choose j : PowerSeries ℚ) = PowerSeries.C (n.choose j : ℚ) := by
      simp
    rw [hnatC]
    calc PowerSeries.C ((n.factorial : ℚ)⁻¹) *
          (PowerSeries.C ((3 : ℚ) ^ (n * j)) * PowerSeries.X ^ j * W ^ (n - j) *
            PowerSeries.C (n.choose j : ℚ))
        = (PowerSeries.C ((n.choose j : ℚ) * (n.factorial : ℚ)⁻¹) *
            PowerSeries.C ((3 : ℚ) ^ (n * j))) * PowerSeries.X ^ j * W ^ (n - j) := by
          rw [map_mul]; ring
      _ = (PowerSeries.C ((j.factorial : ℚ)⁻¹) * PowerSeries.C (((n - j).factorial : ℚ)⁻¹) *
            PowerSeries.C ((3 : ℚ) ^ (n * j))) * PowerSeries.X ^ j * W ^ (n - j) := by
          rw [hch, map_mul]
      _ = PowerSeries.C ((3 : ℚ) ^ (n * j) * (j.factorial : ℚ)⁻¹) *
            (PowerSeries.X ^ j * (PowerSeries.C (((n - j).factorial : ℚ)⁻¹) * W ^ (n - j))) := by
          rw [map_mul]; ring
  rw [hterm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  simp only [hjk, ite_true]
  have hih := coeff_W_div_fact (n - j) (k - j)
  have hkj_ne : ((k - j).factorial : ℚ) ≠ 0 := by positivity
  have hj_ne : (j.factorial : ℚ) ≠ 0 := by positivity
  have hcoeff_r : PowerSeries.coeff (k - j) (PowerSeries.C (((n - j).factorial : ℚ)⁻¹) * W ^ (n - j)) =
      (c (k - j) (n - j) : ℚ) / ((k - j).factorial : ℚ) := by
    rw [← hih]; field_simp [hkj_ne]
  rw [hcoeff_r]
  have hchoose : (k.choose j : ℚ) * (j.factorial : ℚ) * ((k - j).factorial : ℚ) =
      (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  rw [← hchoose]
  field_simp [hj_ne, hkj_ne]

/-! ### Part 4: Modulo 3 congruence -/

lemma z_mod_three (k : ℕ) : z k ≡ b k [ZMOD 3] := by
  unfold z
  rw [← sum_c_eq_b k]
  refine Int.ModEq.sum fun n _ => ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_zero, pow_zero, mul_one, Nat.sub_zero,
    one_mul]
  have hzero : ∑ j ∈ Finset.range n,
      (k.choose (j + 1) : ℤ) * (3 : ℤ) ^ (n * (j + 1)) * c (k - (j + 1)) (n - (j + 1)) ≡ 0 [ZMOD 3] := by
    rw [Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun j hj => ?_
    have hn : 1 ≤ n := by have := Finset.mem_range.mp hj; omega
    have hpos : 1 ≤ n * (j + 1) := by nlinarith
    have hdvd : (3 : ℤ) ∣ (3 : ℤ) ^ (n * (j + 1)) := dvd_pow_self (3 : ℤ) (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd _) _
  simpa using hzero.add_right (c k n)

/-! ### Part 5: Modulo 2 congruence -/

lemma b_mod_two (m : ℕ) :
    b m ≡ (if m = 1 then 1 else 0) + (if Even m then 1 else 0) [ZMOD 2] := by
  cases m with
  | zero => simp [b, Int.ModEq]
  | succ m =>
    cases m with
    | zero => simp [b, Int.ModEq]
    | succ m =>
      have hne : m + 2 ≠ 0 := by omega
      have hne1 : m + 2 ≠ 1 := by omega
      simp only [b, hne, hne1, ite_false, zero_add]
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub]
      rcases Nat.even_or_odd (m + 2) with he | ho
      · simp only [he, ite_true]
        obtain ⟨t, ht⟩ := he
        have hbase : (1 - ((m + 2 : ℕ) : ℤ)) ≡ 1 [ZMOD 2] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨t, ?_⟩
          have : ((m + 2 : ℕ) : ℤ) = 2 * (t : ℤ) := by exact_mod_cast (by omega : m + 2 = 2 * t)
          linarith
        have hpow := hbase.pow (m + 1)
        rw [one_pow] at hpow
        exact hpow
      · have hnot : ¬ Even (m + 2) := Nat.not_even_iff_odd.mpr ho
        simp only [hnot, ite_false]
        obtain ⟨t, ht⟩ := ho
        have hbase : (1 - ((m + 2 : ℕ) : ℤ)) ≡ 0 [ZMOD 2] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨t, ?_⟩
          have : ((m + 2 : ℕ) : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
          linarith
        have hpow := hbase.pow (m + 1)
        rw [zero_pow (Nat.succ_ne_zero m)] at hpow
        exact hpow

lemma sum_choose_even (k : ℕ) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.range (k + 1), (k.choose m : ℤ) * (if Even m then 1 else 0) = 2 ^ (k - 1) := by
  have h1 : ∑ m ∈ Finset.range (k + 1), (k.choose m : ℤ) * (1 + (-1 : ℤ) ^ m) = 2 ^ k := by
    have ha := add_pow (1 : ℤ) (1 : ℤ) k
    have hb := add_pow (-1 : ℤ) (1 : ℤ) k
    simp only [one_pow, one_mul, mul_one, neg_add_cancel, zero_pow (by omega : k ≠ 0)] at ha hb
    have hsum : ∑ m ∈ Finset.range (k + 1), (k.choose m : ℤ) * (1 + (-1 : ℤ) ^ m) =
        (∑ m ∈ Finset.range (k + 1), (k.choose m : ℤ)) +
        (∑ m ∈ Finset.range (k + 1), (-1 : ℤ) ^ m * (k.choose m : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsum, ← ha, ← hb]
    ring
  have h2 : ∑ m ∈ Finset.range (k + 1), (k.choose m : ℤ) * (1 + (-1 : ℤ) ^ m) =
      2 * ∑ m ∈ Finset.range (k + 1), (k.choose m : ℤ) * (if Even m then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases Nat.even_or_odd m with he | ho
    · simp [he, he.neg_one_pow]; ring
    · have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr ho
      simp [hnot, ho.neg_one_pow]
  have hpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  linarith

lemma z_mod_two (k : ℕ) (hk : 2 ≤ k) : z k ≡ (k : ℤ) [ZMOD 2] := by
  unfold z
  have h1 : (∑ n ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (n + 1),
      (k.choose j : ℤ) * (3 : ℤ) ^ (n * j) * c (k - j) (n - j)) ≡
      (∑ n ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (n + 1),
        (k.choose j : ℤ) * c (k - j) (n - j)) [ZMOD 2] := by
    refine Int.ModEq.sum fun n _ => Int.ModEq.sum fun j _ => ?_
    have h3 : (3 : ℤ) ^ (n * j) ≡ 1 [ZMOD 2] := by
      have : (3 : ℤ) ≡ 1 [ZMOD 2] := by decide
      simpa using this.pow (n * j)
    simpa [mul_one] using (h3.mul_left (k.choose j : ℤ)).mul_right (c (k - j) (n - j))
  have hreindex : (∑ n ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (n + 1),
      (k.choose j : ℤ) * c (k - j) (n - j)) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * b (k - j) := by
    have hswap : (∑ n ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (n + 1),
        (k.choose j : ℤ) * c (k - j) (n - j)) =
        ∑ j ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (k - j + 1),
          (k.choose j : ℤ) * c (k - j) r := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun p => ⟨p.2, p.1 - p.2⟩)
        (fun q => ⟨q.1 + q.2, q.1⟩)
        (fun p hp => ?_) (fun q hq => ?_) (fun p hp => ?_) (fun q _ => ?_) (fun p _ => ?_)
      · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
      · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
      · simp only [Finset.mem_sigma, Finset.mem_range] at hp
        rcases p with ⟨n, j⟩
        exact Sigma.ext (by dsimp at hp ⊢; omega) (heq_of_eq rfl)
      · rcases q with ⟨j, r⟩
        exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
      · dsimp
    rw [hswap]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, sum_c_eq_b]
  have hrefl : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * b (k - j) =
      ∑ m ∈ Finset.range (k + 1), (k.choose m : ℤ) * b m := by
    rw [← Finset.sum_range_reflect (fun m => (k.choose m : ℤ) * b m) (k + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : k + 1 - 1 - j = k - j := by omega
    rw [hsub, Nat.choose_symm hjk]
  have h2 : ∑ m ∈ Finset.range (k + 1), (k.choose m : ℤ) * b m ≡
      ∑ m ∈ Finset.range (k + 1), (k.choose m : ℤ) *
        ((if m = 1 then 1 else 0) + (if Even m then 1 else 0)) [ZMOD 2] :=
    Int.ModEq.sum fun m _ => (b_mod_two m).mul_left (k.choose m : ℤ)
  have h3 : ∑ m ∈ Finset.range (k + 1), (k.choose m : ℤ) *
        ((if m = 1 then 1 else 0) + (if Even m then 1 else 0)) =
      (k : ℤ) + 2 ^ (k - 1) := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, sum_choose_even k (by omega)]
    congr 1
    rw [Finset.sum_eq_single 1]
    · simp
    · intro m _ hm; simp [hm]
    · intro h1'; exfalso; apply h1'; rw [Finset.mem_range]; omega
  have h4 : (k : ℤ) + 2 ^ (k - 1) ≡ (k : ℤ) [ZMOD 2] := by
    have hdvd : (2 : ℤ) ∣ (2 : ℤ) ^ (k - 1) := dvd_pow_self (2 : ℤ) (by omega)
    have h0 : (2 : ℤ) ^ (k - 1) ≡ 0 [ZMOD 2] := Int.modEq_zero_iff_dvd.mpr hdvd
    simpa using h0.add_left (k : ℤ)
  rw [hreindex, hrefl] at h1
  exact (h1.trans h2).trans (h3 ▸ h4)

/-! ### Part 6: Combine mod 2 and mod 3 to determine `z n % 6` -/

lemma b_mod_three (n : ℕ) (hn : 6 ≤ n) :
    b n % 3 =
      if n % 6 = 0 then 1
      else if n % 6 = 1 then 0
      else if n % 6 = 2 then 2
      else if n % 6 = 3 then 1
      else if n % 6 = 4 then 0
      else 1 := by
  have hne : n ≠ 0 := by omega
  simp only [b, hne, ite_false]
  have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h
  · simp only [h, ite_true]
    have hbase : (1 - (n : ℤ)) ≡ 1 [ZMOD 3] := by
      rw [Int.ModEq]; omega
    simpa [Int.ModEq] using hbase.pow (n - 1)
  · simp only [h, ite_true, show (1 : ℕ) ≠ 0 by omega, ite_false]
    have hbase : (1 - (n : ℤ)) ≡ 0 [ZMOD 3] := by
      rw [Int.ModEq]; omega
    simpa [Int.ModEq, zero_pow (by omega : n - 1 ≠ 0)] using hbase.pow (n - 1)
  · simp only [h, ite_true, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false]
    have hbase : (1 - (n : ℤ)) ≡ -1 [ZMOD 3] := by
      rw [Int.ModEq]; omega
    have hodd : Odd (n - 1) := ⟨n / 2 - 1, by omega⟩
    have hpow := hbase.pow (n - 1)
    rw [hodd.neg_one_pow] at hpow
    rw [Int.ModEq] at hpow
    omega
  · simp only [h, ite_true, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega, ite_false]
    have hbase : (1 - (n : ℤ)) ≡ 1 [ZMOD 3] := by
      rw [Int.ModEq]; omega
    simpa [Int.ModEq] using hbase.pow (n - 1)
  · simp only [h, ite_true, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
      show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ite_false]
    have hbase : (1 - (n : ℤ)) ≡ 0 [ZMOD 3] := by
      rw [Int.ModEq]; omega
    simpa [Int.ModEq, zero_pow (by omega : n - 1 ≠ 0)] using hbase.pow (n - 1)
  · simp only [h, show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 1 by omega,
      show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega, ite_false]
    have hbase : (1 - (n : ℤ)) ≡ -1 [ZMOD 3] := by
      rw [Int.ModEq]; omega
    have heven : Even (n - 1) := ⟨(n - 1) / 2, by omega⟩
    have hpow := hbase.pow (n - 1)
    rw [heven.neg_one_pow] at hpow
    rw [Int.ModEq] at hpow
    omega

theorem main_proof :
    ∀ n : ℕ, 6 ≤ n → ∃ z0 : ℤ, a n = (z0 : ℚ) ∧
      z0 % 6 =
        if n % 6 = 0 then 4
        else if n % 6 = 1 then 3
        else if n % 6 = 2 then 2
        else if n % 6 = 3 then 1
        else if n % 6 = 4 then 0
        else 1 := by
  intro n hn
  refine ⟨z n, a_eq_z n, ?_⟩
  have h2 : z n % 2 = (n : ℤ) % 2 := z_mod_two n (by omega)
  have h3 : z n % 3 = b n % 3 := z_mod_three n
  have hb3 := b_mod_three n hn
  rw [hb3] at h3
  split_ifs at h3 ⊢ <;> omega

end OMA.A386656Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a386656.main :=
  OMA.A386656Proof.main_proof
