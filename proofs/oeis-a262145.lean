import OMAStatements.S_oeis_a262145

/-!
# Proof of OEIS A262145

We prove that for every positive integer `m`, the unique rational power series `E` with
`constantCoeff E = 1` and `X * E' = E * Sum_{n >= 1} tangent (n + m) * X^n` has integer
coefficients.

The proof proceeds in four steps:
1. Establish the exponential generating function `X * tanh_ps = X - B_ps(2X) + B_ps(4X)` in
   `PowerSeries Rat`, yielding `(-1)^(N + 1) * tangent N = (2*N - 1)! * coeff (2*N - 1) tanh_ps`.
2. Expand `tanh_ps = u * (1 + u)^(-1)` with `u = (exp(2X) - 1) / 2` to obtain a finite-difference
   formula for `tangent N`, deduce that `tangent N` is an integer `T N`, and show `2^(N - 1) | T N`
   for all `N >= 2` (so `2^r | T(2^r * k + m) - T(2^(r - 1) * k + m)`).
3. Use Euler's theorem on the finite-difference formula to show
   `p^r | T(p^r * k + m) - T(p^(r - 1) * k + m)` for every odd prime `p`, `r >= 1`, `k >= 1`.
4. Apply Mobius inversion to construct an integer Euler product `E_int : PowerSeries Int` whose
   image in `PowerSeries Rat` satisfies the same logarithmic differential equation as `E`, and
   conclude by uniqueness.
-/

namespace OMA.P_oeis_a262145

open scoped BigOperators
open PowerSeries

/-! ### Step 1: Exponential generating function for `tangent N` -/

private noncomputable def B_ps : PowerSeries ℚ :=
  PowerSeries.mk fun k => bernoulli k / (Nat.factorial k : ℚ)

private lemma exp_sub_one_mul_B_ps :
    (PowerSeries.exp ℚ - 1) * B_ps = PowerSeries.X := by
  rw [mul_comm]
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_X]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a B_ps * PowerSeries.coeff b (PowerSeries.exp ℚ - 1))]
    have h0 : ∀ k ∈ Finset.range (m + 1),
        PowerSeries.coeff k B_ps * PowerSeries.coeff (m + 1 - k) (PowerSeries.exp ℚ - 1) =
        (((m + 1).choose k : ℚ) * bernoulli k) / (Nat.factorial (m + 1) : ℚ) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne : m + 1 - k ≠ 0 := by omega
      rw [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one, if_neg hne, sub_zero,
        B_ps, PowerSeries.coeff_mk]
      simp only [Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
      have hch : (((m + 1).choose k * Nat.factorial k * Nat.factorial (m + 1 - k) : ℕ) : ℚ) =
          (Nat.factorial (m + 1) : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m + 1)
      push_cast at hch
      have hf1 : (Nat.factorial (m + 1 - k) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hf2 : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hf3 : (Nat.factorial (m + 1) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp
      linear_combination bernoulli k * hch.symm
    rw [Finset.sum_range_succ]
    have hlast : PowerSeries.coeff (m + 1) B_ps *
        PowerSeries.coeff (m + 1 - (m + 1)) (PowerSeries.exp ℚ - 1) = 0 := by
      simp
    rw [hlast, add_zero]
    rw [Finset.sum_congr rfl h0, ← Finset.sum_div, sum_bernoulli]
    cases m with
    | zero => simp
    | succ m' => simp

private lemma rescale_exp_mul (a b : ℚ) :
    PowerSeries.rescale a (PowerSeries.exp ℚ) * PowerSeries.rescale b (PowerSeries.exp ℚ) =
      PowerSeries.rescale (a + b) (PowerSeries.exp ℚ) := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (PowerSeries.rescale a (PowerSeries.exp ℚ)) *
      PowerSeries.coeff j (PowerSeries.rescale b (PowerSeries.exp ℚ)))]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k (PowerSeries.rescale a (PowerSeries.exp ℚ)) *
        PowerSeries.coeff (n - k) (PowerSeries.rescale b (PowerSeries.exp ℚ)) =
      (a ^ k * b ^ (n - k) * (n.choose k : ℚ)) / (Nat.factorial n : ℚ) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      PowerSeries.coeff_exp]
    simp only [Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
    have hch : ((n.choose k * Nat.factorial k * Nat.factorial (n - k) : ℕ) : ℚ) =
        (Nat.factorial n : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    push_cast at hch
    have hf1 : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hf2 : (Nat.factorial (n - k) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hf3 : (Nat.factorial n : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
    linear_combination a ^ k * b ^ (n - k) * hch.symm
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← add_pow]
  field_simp

private lemma rescale_exp_pow (c : ℚ) (i : ℕ) :
    (PowerSeries.rescale c (PowerSeries.exp ℚ)) ^ i =
      PowerSeries.rescale ((i : ℚ) * c) (PowerSeries.exp ℚ) := by
  induction i with
  | zero =>
    ext n
    cases n with
    | zero => simp
    | succ n => simp [PowerSeries.coeff_one]
  | succ i ih =>
    rw [pow_succ, ih, rescale_exp_mul]
    congr 1
    push_cast
    ring

private lemma rescale_exp_sub_one_mul_B_ps (c : ℚ) :
    (PowerSeries.rescale c (PowerSeries.exp ℚ) - 1) * PowerSeries.rescale c B_ps =
      PowerSeries.C c * PowerSeries.X := by
  have h := congrArg (PowerSeries.rescale c) exp_sub_one_mul_B_ps
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X] at h
  exact h

private noncomputable def u_ps : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) * (PowerSeries.rescale 2 (PowerSeries.exp ℚ) - 1)

private lemma constantCoeff_u_ps : PowerSeries.constantCoeff u_ps = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  unfold u_ps
  rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_one]
  simp

private lemma isUnit_one_add_u_ps : IsUnit (1 + u_ps) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, constantCoeff_u_ps, add_zero]
  exact isUnit_one

private noncomputable def tanh_ps : PowerSeries ℚ :=
  u_ps * ((isUnit_one_add_u_ps.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)

private lemma one_add_u_mul_tanh_ps : (1 + u_ps) * tanh_ps = u_ps := by
  unfold tanh_ps
  have h : (1 + u_ps) * ((isUnit_one_add_u_ps.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = 1 :=
    isUnit_one_add_u_ps.unit.mul_inv
  calc
    (1 + u_ps) * (u_ps * ((isUnit_one_add_u_ps.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ))
        = u_ps * ((1 + u_ps) * ((isUnit_one_add_u_ps.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) := by ring
    _ = u_ps * 1 := by rw [h]
    _ = u_ps := mul_one _

private lemma exp2_add_one_mul_tanh_ps :
    (PowerSeries.rescale 2 (PowerSeries.exp ℚ) + 1) * tanh_ps =
      PowerSeries.rescale 2 (PowerSeries.exp ℚ) - 1 := by
  have h1 : PowerSeries.rescale 2 (PowerSeries.exp ℚ) - 1 = PowerSeries.C 2 * u_ps := by
    unfold u_ps
    rw [← mul_assoc, ← map_mul]
    norm_num
  have h2 : PowerSeries.rescale 2 (PowerSeries.exp ℚ) + 1 = PowerSeries.C 2 * (1 + u_ps) := by
    rw [mul_add, mul_one, ← h1]
    have hc2 : (PowerSeries.C 2 : PowerSeries ℚ) = 1 + 1 := by
      rw [← map_one PowerSeries.C, ← map_add]
      norm_num
    rw [hc2]
    ring
  rw [h2, mul_assoc, one_add_u_mul_tanh_ps, h1]

private lemma X_mul_tanh_ps :
    PowerSeries.X * tanh_ps =
      PowerSeries.X - PowerSeries.rescale 2 B_ps + PowerSeries.rescale 4 B_ps := by
  set e2 : PowerSeries ℚ := PowerSeries.rescale 2 (PowerSeries.exp ℚ)
  set e4 : PowerSeries ℚ := PowerSeries.rescale 4 (PowerSeries.exp ℚ)
  have he4 : e4 = e2 * e2 := by
    show PowerSeries.rescale 4 (PowerSeries.exp ℚ) =
      PowerSeries.rescale 2 (PowerSeries.exp ℚ) * PowerSeries.rescale 2 (PowerSeries.exp ℚ)
    rw [rescale_exp_mul]
    norm_num
  have hfac : e4 - 1 = (e2 - 1) * (e2 + 1) := by
    rw [he4]
    ring
  have hne : e4 - 1 ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 1) h
    simp [e4, PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at h1
  apply mul_left_cancel₀ hne
  have hB2 : (e2 - 1) * PowerSeries.rescale 2 B_ps = PowerSeries.C 2 * PowerSeries.X :=
    rescale_exp_sub_one_mul_B_ps 2
  have hB4 : (e4 - 1) * PowerSeries.rescale 4 B_ps = PowerSeries.C 4 * PowerSeries.X :=
    rescale_exp_sub_one_mul_B_ps 4
  have hc2 : (PowerSeries.C 2 : PowerSeries ℚ) = 2 := by
    rw [← map_ofNat PowerSeries.C 2]
  have hc4 : (PowerSeries.C 4 : PowerSeries ℚ) = 4 := by
    rw [← map_ofNat PowerSeries.C 4]
  calc
    (e4 - 1) * (PowerSeries.X * tanh_ps)
        = PowerSeries.X * (e2 - 1) * ((e2 + 1) * tanh_ps) := by rw [hfac]; ring
    _ = PowerSeries.X * (e2 - 1) * (e2 - 1) := by rw [exp2_add_one_mul_tanh_ps]
    _ = (e2 * e2 - 1) * PowerSeries.X - (e2 + 1) * (2 * PowerSeries.X) + 4 * PowerSeries.X := by ring
    _ = (e4 - 1) * PowerSeries.X - (e2 + 1) * ((e2 - 1) * PowerSeries.rescale 2 B_ps) +
          (e4 - 1) * PowerSeries.rescale 4 B_ps := by rw [hB2, hB4, he4, hc2, hc4]
    _ = (e4 - 1) * (PowerSeries.X - PowerSeries.rescale 2 B_ps + PowerSeries.rescale 4 B_ps) := by
          rw [hfac]; ring

private lemma tangent_eq_coeff_tanh_ps (N : ℕ) (hN : 1 ≤ N) :
    (-1 : ℚ) ^ (N + 1) * OMA.S_oeis_a262145.tangent N =
      (Nat.factorial (2 * N - 1) : ℚ) * PowerSeries.coeff (2 * N - 1) tanh_ps := by
  have hcoeff := congrArg (PowerSeries.coeff (2 * N)) X_mul_tanh_ps
  have h2N : 2 * N = (2 * N - 1) + 1 := by omega
  have hLHS : PowerSeries.coeff (2 * N) (PowerSeries.X * tanh_ps) =
      PowerSeries.coeff (2 * N - 1) tanh_ps := by
    conv_lhs => rw [h2N]
    exact PowerSeries.coeff_succ_X_mul (2 * N - 1) tanh_ps
  rw [hLHS, map_add, map_sub, PowerSeries.coeff_X, if_neg (by omega), zero_sub,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, B_ps, PowerSeries.coeff_mk] at hcoeff
  rw [hcoeff]
  unfold OMA.S_oeis_a262145.tangent
  have hsign : (-1 : ℚ) ^ (N + 1) * (-1 : ℚ) ^ (N + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hfac : (Nat.factorial (2 * N) : ℚ) = (2 * N : ℚ) * (Nat.factorial (2 * N - 1) : ℚ) := by
    have hnat : 2 * N * Nat.factorial (2 * N - 1) = Nat.factorial (2 * N) :=
      Nat.mul_factorial_pred (by omega)
    exact_mod_cast hnat.symm
  have h4 : (4 : ℚ) ^ (2 * N) = (2 : ℚ) ^ (2 * N) * (2 : ℚ) ^ (2 * N) := by
    rw [← mul_pow]
    norm_num
  have hN0 : (2 * N : ℚ) ≠ 0 := by positivity
  have hf0 : (Nat.factorial (2 * N - 1) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [hfac, h4]
  calc
    (-1 : ℚ) ^ (N + 1) *
        ((-1) ^ (N + 1) * 2 ^ (2 * N) * (2 ^ (2 * N) - 1) * bernoulli (2 * N) / (2 * N))
        = ((-1 : ℚ) ^ (N + 1) * (-1) ^ (N + 1)) *
            (2 ^ (2 * N) * (2 ^ (2 * N) - 1) * bernoulli (2 * N) / (2 * N)) := by ring
    _ = 2 ^ (2 * N) * (2 ^ (2 * N) - 1) * bernoulli (2 * N) / (2 * N) := by rw [hsign, one_mul]
    _ = (Nat.factorial (2 * N - 1) : ℚ) *
          (-(2 ^ (2 * N) * (bernoulli (2 * N) / ((2 * N : ℚ) * (Nat.factorial (2 * N - 1) : ℚ)))) +
            2 ^ (2 * N) * 2 ^ (2 * N) *
              (bernoulli (2 * N) / ((2 * N : ℚ) * (Nat.factorial (2 * N - 1) : ℚ)))) := by
          field_simp
          ring

/-! ### Step 2: Finite-difference formula, integrality, and 2-adic divisibility -/

private lemma coeff_pow_eq_zero_of_constantCoeff_zero (f : PowerSeries ℚ)
    (hf : PowerSeries.constantCoeff f = 0) (m k : ℕ) (hkm : k < m) :
    PowerSeries.coeff k (f ^ m) = 0 := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hp_add : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hf, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

private lemma coeff_tanh_ps_eq_sum (M k : ℕ) (hkM : k ≤ M) :
    PowerSeries.coeff k tanh_ps =
      ∑ j ∈ Finset.Icc 1 M, (-1 : ℚ) ^ (j - 1) * PowerSeries.coeff k (u_ps ^ j) := by
  set S : PowerSeries ℚ := ∑ j ∈ Finset.Icc 1 M, (-1 : ℚ) ^ (j - 1) • u_ps ^ j
  have hS_geom : (1 + u_ps) * S = u_ps - (-1 : ℚ) ^ M • u_ps ^ (M + 1) := by
    have hsum : S = u_ps * ∑ j ∈ Finset.range M, (-u_ps) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Algebra.smul_def, PowerSeries.algebraMap_apply]
        simp only [map_pow, map_neg, map_one]
        rw [neg_pow]
        have hj1 : u_ps ^ j = u_ps ^ (j - 1) * u_ps := by
          rw [← pow_succ, Nat.sub_add_cancel hj.1]
        rw [hj1]
        ring
    rw [hsum]
    have hgeom : (1 + u_ps) * ∑ j ∈ Finset.range M, (-u_ps) ^ j = 1 - (-u_ps) ^ M := by
      have hg := geom_sum_mul (-u_ps) M
      have h1 : (-u_ps - 1) = -(1 + u_ps) := by ring
      rw [mul_comm] at hg
      rw [h1] at hg
      linear_combination -hg
    calc
      (1 + u_ps) * (u_ps * ∑ j ∈ Finset.range M, (-u_ps) ^ j)
          = u_ps * ((1 + u_ps) * ∑ j ∈ Finset.range M, (-u_ps) ^ j) := by ring
      _ = u_ps * (1 - (-u_ps) ^ M) := by rw [hgeom]
      _ = u_ps - (-1 : ℚ) ^ M • u_ps ^ (M + 1) := by
            rw [neg_pow, Algebra.smul_def, PowerSeries.algebraMap_apply]
            simp only [map_pow, map_neg, map_one]
            rw [pow_succ]
            ring
  have hdiff : tanh_ps - S =
      ((isUnit_one_add_u_ps.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        ((-1 : ℚ) ^ M • u_ps ^ (M + 1)) := by
    have h1 : (1 + u_ps) * (tanh_ps - S) = (-1 : ℚ) ^ M • u_ps ^ (M + 1) := by
      rw [mul_sub, one_add_u_mul_tanh_ps, hS_geom]
      ring
    have h2 := congrArg (((isUnit_one_add_u_ps.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * ·) h1
    have hinv : ((isUnit_one_add_u_ps.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * (1 + u_ps) = 1 :=
      isUnit_one_add_u_ps.unit.inv_mul
    rw [← mul_assoc, hinv, one_mul] at h2
    exact h2
  have hcoeff_diff : PowerSeries.coeff k (tanh_ps - S) = 0 := by
    rw [hdiff, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hp_add : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [map_smul, coeff_pow_eq_zero_of_constantCoeff_zero u_ps constantCoeff_u_ps (M + 1) p.2
      (by omega), smul_zero, mul_zero]
  rw [map_sub, sub_eq_zero] at hcoeff_diff
  rw [hcoeff_diff]
  simp [S, map_sum, map_smul, smul_eq_mul]

private lemma factorial_mul_coeff_u_ps_pow (j k : ℕ) :
    (Nat.factorial k : ℚ) * PowerSeries.coeff k (u_ps ^ j) =
      (1 / 2 : ℚ) ^ j *
        ∑ i ∈ Finset.range (j + 1),
          (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * ((2 * i : ℚ) ^ k) := by
  have hu : u_ps ^ j = PowerSeries.C ((1 / 2 : ℚ) ^ j) *
      (PowerSeries.rescale 2 (PowerSeries.exp ℚ) + (-1)) ^ j := by
    unfold u_ps
    rw [mul_pow, ← map_pow, sub_eq_add_neg]
  rw [hu, PowerSeries.coeff_C_mul, add_pow, map_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [rescale_exp_pow]
  have hc1 : (-1 : PowerSeries ℚ) ^ (j - i) = PowerSeries.C ((-1 : ℚ) ^ (j - i)) := by simp
  have hc2 : ((j.choose i : ℕ) : PowerSeries ℚ) = PowerSeries.C (j.choose i : ℚ) := by simp
  rw [hc1, hc2]
  have hrearr :
      PowerSeries.rescale ((i : ℚ) * 2) (PowerSeries.exp ℚ) *
          PowerSeries.C ((-1 : ℚ) ^ (j - i)) * PowerSeries.C (j.choose i : ℚ) =
      PowerSeries.C ((-1 : ℚ) ^ (j - i) * (j.choose i : ℚ)) *
          PowerSeries.rescale ((i : ℚ) * 2) (PowerSeries.exp ℚ) := by
    rw [map_mul]; ring
  rw [hrearr, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
  have hf : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

private lemma factorial_mul_coeff_u_ps_pow_via_exp (j k : ℕ) :
    (Nat.factorial k : ℚ) * PowerSeries.coeff k (u_ps ^ j) =
      (1 / 2 : ℚ) ^ j * (2 : ℚ) ^ k *
        ((Nat.factorial k : ℚ) * PowerSeries.coeff k ((PowerSeries.exp ℚ - 1) ^ j)) := by
  have hu : u_ps ^ j = PowerSeries.C ((1 / 2 : ℚ) ^ j) *
      PowerSeries.rescale 2 ((PowerSeries.exp ℚ - 1) ^ j) := by
    unfold u_ps
    rw [mul_pow, ← map_pow]
    simp only [map_pow, map_sub, map_one]
  rw [hu, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
  ring

/-- A power series has integer exponential coefficients if `k! * coeff k f ∈ ℤ` for all `k`. -/
private def IsIntExp (f : PowerSeries ℚ) : Prop :=
  ∀ k : ℕ, ∃ z : ℤ, (Nat.factorial k : ℚ) * PowerSeries.coeff k f = z

private lemma isIntExp_exp : IsIntExp (PowerSeries.exp ℚ) := by
  intro k
  refine ⟨1, ?_⟩
  rw [PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
  have hf : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp
  simp

private lemma isIntExp_mul {f g : PowerSeries ℚ} (hf : IsIntExp f) (hg : IsIntExp g) :
    IsIntExp (f * g) := by
  intro k
  choose zf hzf using hf
  choose zg hzg using hg
  refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      (k.choose p.1 : ℤ) * zf p.1 * zg p.2, ?_⟩
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hp_add : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hch : ((k.choose p.1 * Nat.factorial p.1 * Nat.factorial p.2 : ℕ) : ℚ) =
      (Nat.factorial k : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : p.1 ≤ k)
    have hsub : k - p.1 = p.2 := by omega
    rw [hsub] at h
    exact_mod_cast h
  push_cast at hch
  rw [← hch, ← hzf p.1, ← hzg p.2]
  ring

private lemma isIntExp_of_derivative {f : PowerSeries ℚ}
    (h0 : ∃ z : ℤ, PowerSeries.constantCoeff f = z)
    (hd : IsIntExp (derivative ℚ f)) : IsIntExp f := by
  intro k
  cases k with
  | zero =>
    rcases h0 with ⟨z, hz⟩
    exact ⟨z, by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hz⟩
  | succ k =>
    rcases hd k with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [PowerSeries.coeff_derivative] at hz
    rw [Nat.factorial_succ]
    push_cast
    linear_combination hz

private lemma isIntExp_inv_factorial_mul_exp_sub_one_pow (j : ℕ) :
    IsIntExp (PowerSeries.C ((Nat.factorial j : ℚ)⁻¹) * (PowerSeries.exp ℚ - 1) ^ j) := by
  induction j with
  | zero =>
    intro k
    cases k with
    | zero => exact ⟨1, by simp⟩
    | succ k => exact ⟨0, by simp [PowerSeries.coeff_one]⟩
  | succ j ih =>
    apply isIntExp_of_derivative
    · refine ⟨0, ?_⟩
      rw [map_mul, map_pow, map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_exp]
      simp
    · have hderiv : derivative ℚ (PowerSeries.C ((Nat.factorial (j + 1) : ℚ)⁻¹) *
          (PowerSeries.exp ℚ - 1) ^ (j + 1)) =
          PowerSeries.exp ℚ * (PowerSeries.C ((Nat.factorial j : ℚ)⁻¹) *
            (PowerSeries.exp ℚ - 1) ^ j) := by
        rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
          smul_eq_mul, Derivation.leibniz_pow, Nat.add_sub_cancel, map_sub,
          PowerSeries.derivative_exp, Derivation.map_one_eq_zero, sub_zero, smul_eq_mul,
          nsmul_eq_mul]
        have hfac : ((j + 1 : ℕ) : ℚ) * ((Nat.factorial (j + 1) : ℚ)⁻¹) =
            (Nat.factorial j : ℚ)⁻¹ := by
          rw [Nat.factorial_succ]
          push_cast
          have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
          have hf : (Nat.factorial j : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
          field_simp
        have hC : PowerSeries.C ((Nat.factorial (j + 1) : ℚ)⁻¹) * ((j + 1 : ℕ) : PowerSeries ℚ) =
            PowerSeries.C ((Nat.factorial j : ℚ)⁻¹) := by
          rw [← map_natCast PowerSeries.C (j + 1), ← map_mul, mul_comm, hfac]
        calc
          PowerSeries.C ((Nat.factorial (j + 1) : ℚ)⁻¹) *
              (((j + 1 : ℕ) : PowerSeries ℚ) * ((PowerSeries.exp ℚ - 1) ^ j * PowerSeries.exp ℚ))
              = (PowerSeries.C ((Nat.factorial (j + 1) : ℚ)⁻¹) * ((j + 1 : ℕ) : PowerSeries ℚ)) *
                  (PowerSeries.exp ℚ - 1) ^ j * PowerSeries.exp ℚ := by ring
          _ = PowerSeries.exp ℚ *
                (PowerSeries.C ((Nat.factorial j : ℚ)⁻¹) * (PowerSeries.exp ℚ - 1) ^ j) := by
                rw [hC]; ring
      rw [hderiv]
      exact isIntExp_mul isIntExp_exp ih

private lemma exists_int_stirling (j k : ℕ) :
    ∃ z : ℤ, (Nat.factorial k : ℚ) * PowerSeries.coeff k ((PowerSeries.exp ℚ - 1) ^ j) =
      (Nat.factorial j : ℚ) * (z : ℚ) := by
  rcases isIntExp_inv_factorial_mul_exp_sub_one_pow j k with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [PowerSeries.coeff_C_mul] at hz
  have hf : (Nat.factorial j : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hmul := congrArg ((Nat.factorial j : ℚ) * ·) hz
  rw [← hmul]
  field_simp

/-- Elementary 2-adic factorial bound: `2^q * q! ∣ (2 * q)!`. -/
private lemma two_pow_mul_factorial_dvd_two_mul_factorial (q : ℕ) :
    2 ^ q * Nat.factorial q ∣ Nat.factorial (2 * q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : 2 * (q + 1) = 2 * q + 2 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
    have h2 : 2 ^ q * 2 * ((q + 1) * Nat.factorial q) =
        (2 * q + 2) * (2 ^ q * Nat.factorial q) := by ring
    rw [h2]
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right ih _)

/-- Elementary 2-adic bound: `2^j ∣ 2^(Nat.log 2 j + 1) * j!` for all `j`. -/
private lemma two_pow_dvd_two_pow_log_mul_factorial (j : ℕ) :
    2 ^ j ∣ 2 ^ (Nat.log 2 j + 1) * Nat.factorial j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j < 2
    · interval_cases j <;> simp
    · set q := j / 2
      have hq_pos : 1 ≤ q := by omega
      have hq_lt : q < j := by omega
      have hih := ih q hq_lt
      have hlog : Nat.log 2 j = Nat.log 2 q + 1 := by
        rw [Nat.log_of_one_lt_of_le (by omega) (by omega)]
      have hstep : 2 ^ (2 * q + 1) ∣ 2 ^ (Nat.log 2 q + 2) * (2 ^ q * Nat.factorial q) := by
        have hmul := mul_dvd_mul_left (2 ^ (q + 1)) hih
        have hL : 2 ^ (q + 1) * 2 ^ q = 2 ^ (2 * q + 1) := by
          rw [← pow_add]; congr 1; omega
        have hR : 2 ^ (q + 1) * (2 ^ (Nat.log 2 q + 1) * Nat.factorial q) =
            2 ^ (Nat.log 2 q + 2) * (2 ^ q * Nat.factorial q) := by
          rw [show 2 ^ (q + 1) = 2 * 2 ^ q by rw [pow_succ]; ring,
            show 2 ^ (Nat.log 2 q + 2) = 2 * 2 ^ (Nat.log 2 q + 1) by rw [pow_succ]; ring]
          ring
        rwa [hL, hR] at hmul
      have hdvd1 : 2 ^ j ∣ 2 ^ (2 * q + 1) := Nat.pow_dvd_pow 2 (by omega)
      have hdvd2 : 2 ^ q * Nat.factorial q ∣ Nat.factorial j :=
        (two_pow_mul_factorial_dvd_two_mul_factorial q).trans
          (Nat.factorial_dvd_factorial (by omega : 2 * q ≤ j))
      rw [hlog]
      exact hdvd1.trans (hstep.trans (mul_dvd_mul_left _ hdvd2))

private lemma two_mul_sub_one_lt_two_pow (N : ℕ) (hN : 2 ≤ N) : 2 * N - 1 < 2 ^ N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hle ih =>
    rw [pow_succ]
    omega

private lemma two_pow_pred_dvd_term (N j : ℕ) (hN : 2 ≤ N) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * N - 1) :
    2 ^ (N - 1) ∣ 2 ^ (2 * N - 1 - j) * Nat.factorial j := by
  have hlt : j < 2 ^ N := lt_of_le_of_lt hj2 (two_mul_sub_one_lt_two_pow N hN)
  have hlog : Nat.log 2 j + 1 ≤ N := by
    have : Nat.log 2 j < N := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
    omega
  have h1 : 2 ^ j ∣ 2 ^ N * Nat.factorial j :=
    (two_pow_dvd_two_pow_log_mul_factorial j).trans
      (mul_dvd_mul_right (Nat.pow_dvd_pow 2 hlog) _)
  have h2 := mul_dvd_mul_left (2 ^ (2 * N - 1 - j)) h1
  have hL : 2 ^ (2 * N - 1 - j) * 2 ^ j = 2 ^ N * 2 ^ (N - 1) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hR : 2 ^ (2 * N - 1 - j) * (2 ^ N * Nat.factorial j) =
      2 ^ N * (2 ^ (2 * N - 1 - j) * Nat.factorial j) := by ring
  rw [hL, hR] at h2
  exact (mul_dvd_mul_iff_left (pow_ne_zero N (by norm_num))).mp h2

private lemma tangent_is_int_and_two_adic (N : ℕ) (hN : 1 ≤ N) :
    ∃ z : ℤ, OMA.S_oeis_a262145.tangent N = (z : ℚ) ∧
      (2 ≤ N → ((2 ^ (N - 1) : ℕ) : ℤ) ∣ z) := by
  have h1 := tangent_eq_coeff_tanh_ps N hN
  rw [coeff_tanh_ps_eq_sum (2 * N - 1) (2 * N - 1) le_rfl, Finset.mul_sum] at h1
  have hterm : ∀ j ∈ Finset.Icc 1 (2 * N - 1),
      ∃ w : ℤ,
        (Nat.factorial (2 * N - 1) : ℚ) *
          ((-1 : ℚ) ^ (j - 1) * PowerSeries.coeff (2 * N - 1) (u_ps ^ j)) = (w : ℚ) ∧
        (2 ≤ N → ((2 ^ (N - 1) : ℕ) : ℤ) ∣ w) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : j ≤ 2 * N - 1 := (Finset.mem_Icc.mp hj).2
    rcases exists_int_stirling j (2 * N - 1) with ⟨s, hs⟩
    refine ⟨(-1 : ℤ) ^ (j - 1) * ((2 ^ (2 * N - 1 - j) * Nat.factorial j : ℕ) : ℤ) * s, ?_, ?_⟩
    · have hmul : (Nat.factorial (2 * N - 1) : ℚ) *
          ((-1 : ℚ) ^ (j - 1) * PowerSeries.coeff (2 * N - 1) (u_ps ^ j)) =
          (-1 : ℚ) ^ (j - 1) * ((Nat.factorial (2 * N - 1) : ℚ) *
            PowerSeries.coeff (2 * N - 1) (u_ps ^ j)) := by ring
      rw [hmul, factorial_mul_coeff_u_ps_pow_via_exp, hs]
      have hpow : (1 / 2 : ℚ) ^ j * (2 : ℚ) ^ (2 * N - 1) = (2 : ℚ) ^ (2 * N - 1 - j) := by
        have hsplit : (2 : ℚ) ^ (2 * N - 1) = (2 : ℚ) ^ j * (2 : ℚ) ^ (2 * N - 1 - j) := by
          rw [← pow_add]
          congr 1
          omega
        have h12 : (1 / 2 : ℚ) ^ j * (2 : ℚ) ^ j = 1 := by
          rw [← mul_pow]; norm_num
        rw [hsplit, ← mul_assoc, h12, one_mul]
      rw [hpow]
      push_cast
      ring
    · intro hN2
      have hdvd : ((2 ^ (N - 1) : ℕ) : ℤ) ∣ ((2 ^ (2 * N - 1 - j) * Nat.factorial j : ℕ) : ℤ) := by
        exact_mod_cast two_pow_pred_dvd_term N j hN2 hj1 hj2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd _) _
  choose w hw hwdvd using hterm
  set S : ℤ := ∑ j ∈ Finset.Icc 1 (2 * N - 1), if hj : j ∈ Finset.Icc 1 (2 * N - 1) then w j hj else 0
  refine ⟨(-1 : ℤ) ^ (N + 1) * S, ?_, ?_⟩
  · have hS : (-1 : ℚ) ^ (N + 1) * OMA.S_oeis_a262145.tangent N = (S : ℚ) := by
      rw [h1]
      simp only [S, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [dif_pos hj, hw j hj]
    have hsign : (-1 : ℚ) ^ (N + 1) * (-1 : ℚ) ^ (N + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      OMA.S_oeis_a262145.tangent N
          = ((-1 : ℚ) ^ (N + 1) * (-1 : ℚ) ^ (N + 1)) * OMA.S_oeis_a262145.tangent N := by
              rw [hsign, one_mul]
      _ = (-1 : ℚ) ^ (N + 1) * ((-1 : ℚ) ^ (N + 1) * OMA.S_oeis_a262145.tangent N) := by ring
      _ = (-1 : ℚ) ^ (N + 1) * (S : ℚ) := by rw [hS]
      _ = (((-1 : ℤ) ^ (N + 1) * S : ℤ) : ℚ) := by push_cast; ring
  · intro hN2
    apply dvd_mul_of_dvd_right
    apply Finset.dvd_sum
    intro j hj
    rw [dif_pos hj]
    exact hwdvd j hj hN2

/-- Integer tangent numbers `T N` matching `OMA.S_oeis_a262145.tangent N` for `N ≥ 1`. -/
private noncomputable def T (N : ℕ) : ℤ :=
  if hN : 1 ≤ N then (tangent_is_int_and_two_adic N hN).choose else 0

private lemma tangent_eq_T (N : ℕ) (hN : 1 ≤ N) :
    OMA.S_oeis_a262145.tangent N = (T N : ℚ) := by
  unfold T
  rw [dif_pos hN]
  exact (tangent_is_int_and_two_adic N hN).choose_spec.1

private lemma two_pow_pred_dvd_T (N : ℕ) (hN : 2 ≤ N) :
    ((2 ^ (N - 1) : ℕ) : ℤ) ∣ T N := by
  unfold T
  rw [dif_pos (by omega : 1 ≤ N)]
  exact (tangent_is_int_and_two_adic N (by omega)).choose_spec.2 hN

private lemma le_two_pow_pred (r : ℕ) (hr : 1 ≤ r) : r ≤ 2 ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hle ih =>
    have h1 : r + 1 - 1 = (r - 1) + 1 := by omega
    rw [h1, pow_succ]
    omega

private lemma T_two_pow_dvd (m r k : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ((2 ^ r : ℕ) : ℤ) ∣ T (2 ^ r * k + m) - T (2 ^ (r - 1) * k + m) := by
  have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h2 : r ≤ 2 ^ (r - 1) := le_two_pow_pred r hr
  have hle : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN2 : 2 ≤ 2 ^ (r - 1) * k + m := by nlinarith
  have hN1 : 2 ≤ 2 ^ r * k + m := by nlinarith
  have hr2 : r + 1 ≤ 2 ^ (r - 1) * k + m := by nlinarith
  have hr1 : r + 1 ≤ 2 ^ r * k + m := by nlinarith
  have hdvd2 : ((2 ^ r : ℕ) : ℤ) ∣ T (2 ^ (r - 1) * k + m) := by
    have hpow : ((2 ^ r : ℕ) : ℤ) ∣ ((2 ^ (2 ^ (r - 1) * k + m - 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 2 (by omega)
    exact hpow.trans (two_pow_pred_dvd_T _ hN2)
  have hdvd1 : ((2 ^ r : ℕ) : ℤ) ∣ T (2 ^ r * k + m) := by
    have hpow : ((2 ^ r : ℕ) : ℤ) ∣ ((2 ^ (2 ^ r * k + m - 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 2 (by omega)
    exact hpow.trans (two_pow_pred_dvd_T _ hN1)
  exact dvd_sub hdvd1 hdvd2

/-! ### Step 3: Odd prime congruence for `T` -/

private lemma two_pow_mul_signed_T (M N : ℕ) (hN : 1 ≤ N) (hNM : 2 * N - 1 ≤ M) :
    (2 : ℤ) ^ M * ((-1 : ℤ) ^ (N + 1) * T N) =
      ∑ j ∈ Finset.Icc 1 M,
        (-1 : ℤ) ^ (j - 1) * (2 : ℤ) ^ (M - j) *
          ∑ i ∈ Finset.range (j + 1),
            (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) * ((2 * i : ℤ) ^ (2 * N - 1)) := by
  apply Int.cast_injective (α := ℚ)
  have h1 := tangent_eq_coeff_tanh_ps N hN
  rw [tangent_eq_T N hN, coeff_tanh_ps_eq_sum M (2 * N - 1) hNM, Finset.mul_sum] at h1
  have h2 := congrArg ((2 : ℚ) ^ M * ·) h1
  push_cast
  rw [h2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj2 : j ≤ M := (Finset.mem_Icc.mp hj).2
  have hmul : (2 : ℚ) ^ M *
      ((Nat.factorial (2 * N - 1) : ℚ) *
        ((-1 : ℚ) ^ (j - 1) * PowerSeries.coeff (2 * N - 1) (u_ps ^ j))) =
      (-1 : ℚ) ^ (j - 1) * (2 : ℚ) ^ M *
        ((Nat.factorial (2 * N - 1) : ℚ) * PowerSeries.coeff (2 * N - 1) (u_ps ^ j)) := by ring
  rw [hmul, factorial_mul_coeff_u_ps_pow]
  have hpow : (2 : ℚ) ^ M * (1 / 2 : ℚ) ^ j = (2 : ℚ) ^ (M - j) := by
    have hsplit : (2 : ℚ) ^ M = (2 : ℚ) ^ (M - j) * (2 : ℚ) ^ j := by
      rw [← pow_add]
      congr 1
      omega
    have h21 : (2 : ℚ) ^ j * (1 / 2 : ℚ) ^ j = 1 := by
      rw [← mul_pow]; norm_num
    rw [hsplit, mul_assoc, h21, mul_one]
  calc
    (-1 : ℚ) ^ (j - 1) * (2 : ℚ) ^ M *
        ((1 / 2 : ℚ) ^ j * ∑ i ∈ Finset.range (j + 1),
          (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * (2 * (i : ℚ)) ^ (2 * N - 1))
        = (-1 : ℚ) ^ (j - 1) * ((2 : ℚ) ^ M * (1 / 2 : ℚ) ^ j) *
            ∑ i ∈ Finset.range (j + 1),
              (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * (2 * (i : ℚ)) ^ (2 * N - 1) := by ring
    _ = (-1 : ℚ) ^ (j - 1) * (2 : ℚ) ^ (M - j) *
          ∑ i ∈ Finset.range (j + 1),
            (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * (2 * (i : ℚ)) ^ (2 * N - 1) := by
          rw [hpow]

private lemma odd_prime_pow_sub_dvd_pow_sub (p r k m u : ℕ)
    (hp : p.Prime) (hp2 : p ≠ 2) (hr : 1 ≤ r) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ((p ^ r : ℕ) : ℤ) ∣
      (u : ℤ) ^ (2 * (p ^ r * k + m) - 1) - (u : ℤ) ^ (2 * (p ^ (r - 1) * k + m) - 1) := by
  set N₁ := p ^ r * k + m
  set N₂ := p ^ (r - 1) * k + m
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpr_le : p ^ (r - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
  have hr_le_pr : r ≤ p ^ (r - 1) :=
    (le_two_pow_pred r hr).trans (Nat.pow_le_pow_left (by omega) (r - 1))
  have hr_le_2N2 : r ≤ 2 * N₂ - 1 := by
    have : r + 1 ≤ 2 * (p ^ (r - 1) * k + m) := by nlinarith
    dsimp only [N₂]
    omega
  have h2N2_le_2N1 : 2 * N₂ - 1 ≤ 2 * N₁ - 1 := by
    have : 2 * (p ^ (r - 1) * k + m) ≤ 2 * (p ^ r * k + m) := by nlinarith
    dsimp only [N₁, N₂]
    omega
  by_cases hpu : p ∣ u
  · have hdvd2 : p ^ r ∣ u ^ (2 * N₂ - 1) :=
      (pow_dvd_pow_of_dvd hpu r).trans (Nat.pow_dvd_pow u hr_le_2N2)
    have hdvd1 : p ^ r ∣ u ^ (2 * N₁ - 1) :=
      (pow_dvd_pow_of_dvd hpu r).trans (Nat.pow_dvd_pow u (hr_le_2N2.trans h2N2_le_2N1))
    have hd1 : ((p ^ r : ℕ) : ℤ) ∣ (u : ℤ) ^ (2 * N₁ - 1) := by exact_mod_cast hdvd1
    have hd2 : ((p ^ r : ℕ) : ℤ) ∣ (u : ℤ) ^ (2 * N₂ - 1) := by exact_mod_cast hdvd2
    exact dvd_sub hd1 hd2
  · have hcop : Nat.Coprime u (p ^ r) :=
      (hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right r
    have heuler : u ^ Nat.totient (p ^ r) ≡ 1 [MOD p ^ r] :=
      Nat.ModEq.pow_totient hcop
    have htot : Nat.totient (p ^ r) = p ^ (r - 1) * (p - 1) :=
      Nat.totient_prime_pow hp (by omega)
    have hexp : 2 * N₁ - 1 = (2 * N₂ - 1) + Nat.totient (p ^ r) * (2 * k) := by
      rw [htot]
      have hpr_eq : p ^ r = p ^ (r - 1) * (p - 1) + p ^ (r - 1) := by
        have h1 : p ^ r = p ^ (r - 1) * p := by
          rw [← pow_succ, Nat.sub_add_cancel hr]
        have h2 : p = (p - 1) + 1 := by omega
        calc
          p ^ r = p ^ (r - 1) * ((p - 1) + 1) := by rw [h1, ← h2]
          _ = p ^ (r - 1) * (p - 1) + p ^ (r - 1) := by ring
      have h2eq : 2 * N₁ = 2 * N₂ + p ^ (r - 1) * (p - 1) * (2 * k) := by
        dsimp only [N₁, N₂]
        rw [hpr_eq]
        ring
      have hpos : 1 ≤ 2 * N₂ := by dsimp only [N₂]; nlinarith
      omega
    have hmod : u ^ (2 * N₁ - 1) ≡ u ^ (2 * N₂ - 1) [MOD p ^ r] := by
      rw [hexp, pow_add, pow_mul]
      simpa only [one_pow, mul_one] using
        (Nat.ModEq.refl (u ^ (2 * N₂ - 1))).mul (heuler.pow (2 * k))
    have hzmod : ((((u : ℤ) ^ (2 * N₁ - 1) - (u : ℤ) ^ (2 * N₂ - 1)) : ℤ) : ZMod (p ^ r)) = 0 := by
      rw [Int.cast_sub, sub_eq_zero]
      have h1 : ((u ^ (2 * N₁ - 1) : ℕ) : ZMod (p ^ r)) =
          ((u ^ (2 * N₂ - 1) : ℕ) : ZMod (p ^ r)) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzmod

private lemma T_prime_pow_dvd (m p r k : ℕ) (hm : 1 ≤ m) (hp : p.Prime) (hr : 1 ≤ r)
    (hk : 1 ≤ k) :
    ((p ^ r : ℕ) : ℤ) ∣ T (p ^ r * k + m) - T (p ^ (r - 1) * k + m) := by
  by_cases hp2 : p = 2
  · subst hp2
    exact T_two_pow_dvd m r k hm hr hk
  · set N₁ := p ^ r * k + m
    set N₂ := p ^ (r - 1) * k + m
    set M := 2 * N₁ - 1
    have hN1 : 1 ≤ N₁ := by dsimp only [N₁]; omega
    have hN2 : 1 ≤ N₂ := by dsimp only [N₂]; omega
    have hpr_le : p ^ (r - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
    have hN2M : 2 * N₂ - 1 ≤ M := by
      have : 2 * (p ^ (r - 1) * k + m) ≤ 2 * (p ^ r * k + m) := by nlinarith
      dsimp only [M, N₁, N₂]
      omega
    have h1 := two_pow_mul_signed_T M N₁ hN1 le_rfl
    have h2 := two_pow_mul_signed_T M N₂ hN2 hN2M
    have hsign_eq : (-1 : ℤ) ^ (N₁ + 1) = (-1 : ℤ) ^ (N₂ + 1) := by
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      have hodd1 : Odd (p ^ r) := hp_odd.pow
      have hodd2 : Odd (p ^ (r - 1)) := hp_odd.pow
      have heven : Even ((p ^ r - p ^ (r - 1)) * k) := by
        rcases hodd1 with ⟨a, ha⟩
        rcases hodd2 with ⟨b, hb⟩
        have hsub : p ^ r - p ^ (r - 1) = 2 * (a - b) := by omega
        refine ⟨(a - b) * k, ?_⟩
        rw [hsub]
        ring
      have hdiff : N₁ + 1 = (N₂ + 1) + (p ^ r - p ^ (r - 1)) * k := by
        dsimp only [N₁, N₂]
        have : p ^ (r - 1) * k + (p ^ r - p ^ (r - 1)) * k = p ^ r * k := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hpr_le]
        omega
      rw [hdiff, pow_add, heven.neg_one_pow, mul_one]
    have hsub : (2 : ℤ) ^ M * ((-1 : ℤ) ^ (N₁ + 1) * (T N₁ - T N₂)) =
        ∑ j ∈ Finset.Icc 1 M,
          (-1 : ℤ) ^ (j - 1) * (2 : ℤ) ^ (M - j) *
            ∑ i ∈ Finset.range (j + 1),
              (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) *
                ((2 * i : ℤ) ^ (2 * N₁ - 1) - (2 * i : ℤ) ^ (2 * N₂ - 1)) := by
      have hL : (2 : ℤ) ^ M * ((-1 : ℤ) ^ (N₁ + 1) * (T N₁ - T N₂)) =
          (2 : ℤ) ^ M * ((-1 : ℤ) ^ (N₁ + 1) * T N₁) -
            (2 : ℤ) ^ M * ((-1 : ℤ) ^ (N₂ + 1) * T N₂) := by
        rw [hsign_eq]; ring
      rw [hL, h1, h2, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hdvd_all : ((p ^ r : ℕ) : ℤ) ∣
        (2 : ℤ) ^ M * ((-1 : ℤ) ^ (N₁ + 1) * (T N₁ - T N₂)) := by
      rw [hsub]
      apply Finset.dvd_sum
      intro j _
      apply dvd_mul_of_dvd_right
      apply Finset.dvd_sum
      intro i _
      apply dvd_mul_of_dvd_right
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        odd_prime_pow_sub_dvd_pow_sub p r k m (2 * i) hp hp2 hr hk hm
    have hcop2 : IsCoprime ((p ^ r : ℕ) : ℤ) ((2 : ℤ) ^ M) := by
      have hnat : Nat.Coprime (p ^ r) (2 ^ M) :=
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow r M
      exact (Int.isCoprime_iff_nat_coprime).mpr (by simpa using hnat)
    have hdvd_signed : ((p ^ r : ℕ) : ℤ) ∣ (-1 : ℤ) ^ (N₁ + 1) * (T N₁ - T N₂) :=
      hcop2.dvd_of_dvd_mul_left hdvd_all
    have hunit : IsUnit ((-1 : ℤ) ^ (N₁ + 1)) := (isUnit_one.neg).pow (N₁ + 1)
    exact (hunit.dvd_mul_left).mp hdvd_signed

/-! ### Step 4: Mobius inversion and formal Euler product in `PowerSeries ℤ` -/

private noncomputable def S_mob (m d : ℕ) : ℤ :=
  ∑ e ∈ d.divisors, (ArithmeticFunction.moebius (d / e) : ℤ) * T (e + m)

private lemma prime_pow_dvd_S_mob (m d p : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hp : p ∈ d.primeFactors) :
    ((p ^ d.factorization p : ℕ) : ℤ) ∣ S_mob m d := by
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  set r := d.factorization p
  have hr : 1 ≤ r := Nat.Prime.factorization_pos_of_dvd hprime (by omega)
    (Nat.dvd_of_mem_primeFactors hp)
  have hpr_dvd : p ^ r ∣ d := Nat.ordProj_dvd d p
  set u := d / p ^ r
  have hd_eq : d = p ^ r * u := (Nat.mul_div_cancel' hpr_dvd).symm
  have hu_pos : 1 ≤ u :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hpr_dvd) (pow_pos hprime.pos _)
  have hndvd : ¬ p ∣ u := by
    intro h
    have : p ^ (r + 1) ∣ d := by
      rw [hd_eq, pow_succ]
      exact mul_dvd_mul_left (p ^ r) h
    have := (hprime.pow_dvd_iff_le_factorization (by omega)).mp this
    omega
  have hcop : Nat.Coprime (p ^ r) u :=
    (hprime.coprime_iff_not_dvd.mpr hndvd).pow_left r
  have hS1 : S_mob m d =
      ∑ k ∈ d.divisors, (ArithmeticFunction.moebius k : ℤ) * T (d / k + m) := by
    unfold S_mob
    refine Finset.sum_bij (fun e _ => d / e) ?_ ?_ ?_ ?_
    · intro e he
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), by omega⟩
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := Nat.div_div_self (Nat.dvd_of_mem_divisors he₁) (by omega)
      have h2 := Nat.div_div_self (Nat.dvd_of_mem_divisors he₂) (by omega)
      rw [← h1, ← h2, heq]
    · intro k hk
      refine ⟨d / k, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk), by omega⟩,
        Nat.div_div_self (Nat.dvd_of_mem_divisors hk) (by omega)⟩
    · intro e he
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) (by omega)]
  rw [hS1, hd_eq]
  have hpr_ne : p ^ r ≠ 0 := pow_ne_zero r hprime.ne_zero
  have hu_ne : u ≠ 0 := by omega
  have hS2 :
      ∑ k ∈ (p ^ r * u).divisors,
        (ArithmeticFunction.moebius k : ℤ) * T ((p ^ r * u) / k + m) =
      ∑ ab ∈ (p ^ r).divisors ×ˢ u.divisors,
        (ArithmeticFunction.moebius (ab.1 * ab.2) : ℤ) *
          T ((p ^ r * u) / (ab.1 * ab.2) + m) := by
    symm
    refine Finset.sum_bij (fun ab _ => ab.1 * ab.2) ?_ ?_ ?_ ?_
    · intro ab hab
      rw [Finset.mem_product] at hab
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hab.1)
        (Nat.dvd_of_mem_divisors hab.2), Nat.mul_ne_zero hpr_ne hu_ne⟩
    · intro ab₁ hab₁ ab₂ hab₂ heq
      rw [Finset.mem_product] at hab₁ hab₂
      have ha1 : ab₁.1 ∣ p ^ r := Nat.dvd_of_mem_divisors hab₁.1
      have hb1 : ab₁.2 ∣ u := Nat.dvd_of_mem_divisors hab₁.2
      have ha2 : ab₂.1 ∣ p ^ r := Nat.dvd_of_mem_divisors hab₂.1
      have hb2 : ab₂.2 ∣ u := Nat.dvd_of_mem_divisors hab₂.2
      have hcop12 : Nat.Coprime ab₁.1 ab₂.2 := (hcop.coprime_dvd_left ha1).coprime_dvd_right hb2
      have hcop21 : Nat.Coprime ab₂.1 ab₁.2 := (hcop.coprime_dvd_left ha2).coprime_dvd_right hb1
      have ha_eq : ab₁.1 = ab₂.1 := Nat.dvd_antisymm
        (hcop12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right ab₁.1 ab₁.2))
        (hcop21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right ab₂.1 ab₂.2))
      have ha1_pos : 0 < ab₁.1 := Nat.pos_of_mem_divisors hab₁.1
      have hb_eq : ab₁.2 = ab₂.2 := Nat.eq_of_mul_eq_mul_left ha1_pos (ha_eq ▸ heq)
      exact Prod.ext ha_eq hb_eq
    · intro k hk
      have hk_dvd : k ∣ p ^ r * u := Nat.dvd_of_mem_divisors hk
      have hgcd : Nat.gcd k (p ^ r) * Nat.gcd k u = k := by
        have hcop_g : Nat.Coprime (Nat.gcd k (p ^ r)) (Nat.gcd k u) :=
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
        apply Nat.dvd_antisymm
        · exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
        · have hk_eq : k = Nat.gcd k (p ^ r) * (k / Nat.gcd k (p ^ r)) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left k (p ^ r))).symm
          have hcop_q : Nat.Coprime (k / Nat.gcd k (p ^ r)) (p ^ r / Nat.gcd k (p ^ r)) :=
            Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right k (pow_pos hprime.pos _))
          have hq_dvd_u : k / Nat.gcd k (p ^ r) ∣ u := by
            have h1 : k / Nat.gcd k (p ^ r) ∣ (p ^ r / Nat.gcd k (p ^ r)) * u := by
              have hmul : Nat.gcd k (p ^ r) * (k / Nat.gcd k (p ^ r)) ∣
                  Nat.gcd k (p ^ r) * ((p ^ r / Nat.gcd k (p ^ r)) * u) := by
                rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
                  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
                exact hk_dvd
              exact (mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right k (pow_pos hprime.pos _)).ne').mp hmul
            exact hcop_q.dvd_of_dvd_mul_left h1
          have hq_dvd_gcd : k / Nat.gcd k (p ^ r) ∣ Nat.gcd k u :=
            Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hq_dvd_u
          conv_lhs => rw [hk_eq]
          exact mul_dvd_mul_left _ hq_dvd_gcd
      refine ⟨(Nat.gcd k (p ^ r), Nat.gcd k u), Finset.mem_product.mpr ⟨?_, ?_⟩, hgcd⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hpr_ne⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hu_ne⟩
    · intro _ _; rfl
  rw [hS2, Finset.sum_product_right]
  apply Finset.dvd_sum
  intro b hb
  have hb_dvd : b ∣ u := Nat.dvd_of_mem_divisors hb
  have hub_pos : 1 ≤ u / b := Nat.div_pos (Nat.le_of_dvd hu_pos hb_dvd) (Nat.pos_of_mem_divisors hb)
  have hinner :
      ∑ a ∈ (p ^ r).divisors,
        (ArithmeticFunction.moebius (a * b) : ℤ) * T ((p ^ r * u) / (a * b) + m) =
      (ArithmeticFunction.moebius b : ℤ) *
        (T (p ^ r * (u / b) + m) - T (p ^ (r - 1) * (u / b) + m)) := by
    rw [Nat.divisors_prime_pow hprime, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        (ArithmeticFunction.moebius (p ^ j * b) : ℤ) *
          T ((p ^ r * u) / (p ^ j * b) + m) =
        if j = 0 then (ArithmeticFunction.moebius b : ℤ) * T (p ^ r * (u / b) + m)
        else if j = 1 then -((ArithmeticFunction.moebius b : ℤ) *
          T (p ^ (r - 1) * (u / b) + m))
        else 0 := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcop_jb : Nat.Coprime (p ^ j) b :=
        (hcop.coprime_dvd_left (Nat.pow_dvd_pow p hjr)).coprime_dvd_right hb_dvd
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_jb]
      have hdiv : (p ^ r * u) / (p ^ j * b) = p ^ (r - j) * (u / b) := by
        rw [Nat.mul_div_mul_comm (Nat.pow_dvd_pow p hjr) hb_dvd, Nat.pow_div hjr hprime.pos]
      rw [hdiv]
      by_cases hj0 : j = 0
      · subst hj0
        simp
      · by_cases hj1 : j = 1
        · subst hj1
          simp [ArithmeticFunction.moebius_apply_prime hprime]
        · have hj2 : 2 ≤ j := by omega
          have hnsq : ¬ Squarefree (p ^ j) := by
            intro hsq
            have h2 : p * p ∣ p ^ j := by
              rw [← sq]
              exact Nat.pow_dvd_pow p hj2
            exact hprime.ne_one (Nat.isUnit_iff.mp (hsq p h2))
          simp [hj0, hj1, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    rw [Finset.sum_congr rfl hterm]
    have h0 : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ (Finset.range (r + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0, if_pos rfl, ← Finset.add_sum_erase _ _ h1,
      if_neg (by omega), if_pos rfl]
    have hrest : ∑ x ∈ ((Finset.range (r + 1)).erase 0).erase 1,
        (if x = 0 then (ArithmeticFunction.moebius b : ℤ) * T (p ^ r * (u / b) + m)
         else if x = 1 then -((ArithmeticFunction.moebius b : ℤ) * T (p ^ (r - 1) * (u / b) + m))
         else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hx0, hx1]
    rw [hrest, add_zero]
    ring
  rw [hinner]
  exact dvd_mul_of_dvd_right (T_prime_pow_dvd m p r (u / b) hm hprime hr hub_pos) _

private lemma dvd_S_mob (m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) : (d : ℤ) ∣ S_mob m d := by
  have hprod : (d : ℤ) = ∏ p ∈ d.primeFactors, ((p ^ d.factorization p : ℕ) : ℤ) := by
    have h1 := Nat.prod_factorization_pow_eq_self (by omega : d ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization] at h1
    conv_lhs => rw [← h1]
    push_cast
    rfl
  rw [hprod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    have hcop_nat : Nat.Coprime (p ^ d.factorization p) (q ^ d.factorization q) :=
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
    exact (Int.isCoprime_iff_nat_coprime).mpr (by simpa using hcop_nat)
  · intro p hp
    exact prime_pow_dvd_S_mob m d p hm hd hp

private noncomputable def b_exp (m d : ℕ) : ℤ := S_mob m d / (d : ℤ)

private lemma mul_b_exp (m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (d : ℤ) * b_exp m d = S_mob m d :=
  Int.mul_ediv_cancel' (dvd_S_mob m d hm hd)

private lemma sum_divisors_mul_b_exp (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (d : ℤ) * b_exp m d = T (n + m) := by
  have h1 : ∑ d ∈ n.divisors, (d : ℤ) * b_exp m d = ∑ d ∈ n.divisors, S_mob m d := by
    apply Finset.sum_congr rfl
    intro d hd
    exact mul_b_exp m d hm (Nat.pos_of_mem_divisors hd)
  rw [h1]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := S_mob m) (g := fun k => T (k + m))).mpr
    (fun k _ => by
      unfold S_mob
      exact Nat.sum_divisorsAntidiagonal'
        (fun a b => (ArithmeticFunction.moebius a : ℤ) * T (b + m)))
  exact hinv n (by omega)

private lemma isUnit_one_sub_X_pow {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) :
    IsUnit (1 - (PowerSeries.X : PowerSeries R) ^ d) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  exact isUnit_one

private def agreeUpTo {R : Type*} [CommRing R] (N : ℕ) (f g : PowerSeries R) : Prop :=
  ∀ n ≤ N, PowerSeries.coeff n f = PowerSeries.coeff n g

private lemma agreeUpTo_refl {R : Type*} [CommRing R] (N : ℕ) (f : PowerSeries R) :
    agreeUpTo N f f := fun _ _ => rfl

private lemma agreeUpTo_symm {R : Type*} [CommRing R] {N : ℕ} {f g : PowerSeries R}
    (h : agreeUpTo N f g) : agreeUpTo N g f := fun n hn => (h n hn).symm

private lemma agreeUpTo_mul {R : Type*} [CommRing R] {N : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries R}
    (hf : agreeUpTo N f₁ f₂) (hg : agreeUpTo N g₁ g₂) :
    agreeUpTo N (f₁ * g₁) (f₂ * g₂) := by
  intro n hn
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp_add : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma agreeUpTo_one_inv {R : Type*} [CommRing R] {N : ℕ} (u : (PowerSeries R)ˣ)
    (hu : agreeUpTo N (u : PowerSeries R) 1) :
    agreeUpTo N ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) 1 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n _ =>
    have hmul : PowerSeries.coeff n ((u : PowerSeries R) * ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) =
        PowerSeries.coeff n (1 : PowerSeries R) := by
      rw [Units.mul_inv]
    rw [PowerSeries.coeff_mul] at hmul
    have h0n : (0, n) ∈ Finset.HasAntidiagonal.antidiagonal n :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)
    rw [← Finset.add_sum_erase _ _ h0n] at hmul
    have hrest : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
        PowerSeries.coeff p.1 (u : PowerSeries R) *
          PowerSeries.coeff p.2 ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hp_ne : p ≠ (0, n) := (Finset.mem_erase.mp hp).1
      have hp_add : p.1 + p.2 = n :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      have hp1_pos : p.1 ≠ 0 := by
        intro h0
        apply hp_ne
        exact Prod.ext h0 (by omega)
      have hp1_le : p.1 ≤ N := by omega
      rw [hu p.1 hp1_le, PowerSeries.coeff_one, if_neg hp1_pos, zero_mul]
    rw [hrest, add_zero, hu 0 (Nat.zero_le N), PowerSeries.coeff_one, if_pos rfl, one_mul] at hmul
    exact hmul

private lemma agreeUpTo_one_zpow {R : Type*} [CommRing R] {N : ℕ} (u : (PowerSeries R)ˣ)
    (hu : agreeUpTo N (u : PowerSeries R) 1) (k : ℤ) :
    agreeUpTo N ((u ^ k : (PowerSeries R)ˣ) : PowerSeries R) 1 := by
  induction k using Int.induction_on with
  | zero =>
    simp [agreeUpTo_refl]
  | succ k ih =>
    rw [zpow_add, zpow_one, Units.val_mul]
    simpa only [mul_one] using agreeUpTo_mul ih hu
  | pred k ih =>
    rw [zpow_sub, zpow_one, Units.val_mul]
    simpa only [mul_one] using agreeUpTo_mul ih (agreeUpTo_one_inv u hu)

private lemma agreeUpTo_one_sub_X_pow {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d) :
    agreeUpTo (d - 1) (1 - (PowerSeries.X : PowerSeries R) ^ d) 1 := by
  intro n hn
  rw [map_sub, PowerSeries.coeff_X_pow, if_neg (by omega), sub_zero]

private noncomputable def eulerFactor (m d : ℕ) : PowerSeries ℤ :=
  if hd : 1 ≤ d then
    (((isUnit_one_sub_X_pow (R := ℤ) d hd).unit ^ (-b_exp m d) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  else 1

private lemma agreeUpTo_eulerFactor (m d : ℕ) (hd : 1 ≤ d) :
    agreeUpTo (d - 1) (eulerFactor m d) 1 := by
  unfold eulerFactor
  rw [dif_pos hd]
  exact agreeUpTo_one_zpow _ (agreeUpTo_one_sub_X_pow d hd) (-b_exp m d)

private noncomputable def eulerProd (m N : ℕ) : PowerSeries ℤ :=
  ∏ d ∈ Finset.Icc 1 N, eulerFactor m d

private lemma agreeUpTo_eulerProd (m N M : ℕ) (hNM : N ≤ M) :
    agreeUpTo N (eulerProd m M) (eulerProd m N) := by
  induction M, hNM using Nat.le_induction with
  | base => exact agreeUpTo_refl N _
  | succ M hle ih =>
    have hstep : eulerProd m (M + 1) = eulerProd m M * eulerFactor m (M + 1) := by
      unfold eulerProd
      exact Finset.prod_Icc_succ_top (f := eulerFactor m) (Nat.succ_pos M)
    rw [hstep]
    have hfac : agreeUpTo N (eulerFactor m (M + 1)) 1 := by
      intro n hn
      exact agreeUpTo_eulerFactor m (M + 1) (Nat.succ_pos M) n (by omega)
    simpa only [mul_one] using agreeUpTo_mul ih hfac

private noncomputable def E_int (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => PowerSeries.coeff n (eulerProd m n)

private lemma agreeUpTo_E_int (m N : ℕ) : agreeUpTo N (E_int m) (eulerProd m N) := by
  intro n hn
  simp only [E_int, PowerSeries.coeff_mk]
  exact agreeUpTo_symm (agreeUpTo_eulerProd m n N hn) n le_rfl

private lemma constantCoeff_E_int (m : ℕ) : PowerSeries.constantCoeff (E_int m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [E_int, eulerProd]

private lemma derivative_mul_eq (f g : PowerSeries ℚ) :
    derivative ℚ (f * g) = derivative ℚ f * g + f * derivative ℚ g := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

private lemma derivative_zpow_unit (v : (PowerSeries ℚ)ˣ) (k : ℤ) :
    derivative ℚ ((v ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      ((v ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        ((k : ℚ) • (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
          derivative ℚ (v : PowerSeries ℚ))) := by
  have hinv : derivative ℚ ((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      -(((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        ((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        derivative ℚ (v : PowerSeries ℚ)) := by
    have h1 : derivative ℚ ((v : PowerSeries ℚ) * ((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) = 0 := by
      rw [Units.mul_inv, Derivation.map_one_eq_zero]
    rw [derivative_mul_eq] at h1
    have h2 : (v : PowerSeries ℚ) * derivative ℚ ((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
        -(derivative ℚ (v : PowerSeries ℚ) * ((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) :=
      eq_neg_of_add_eq_zero_right h1
    have h3 := congrArg (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * ·) h2
    simp only [← mul_assoc, Units.inv_mul, one_mul] at h3
    rw [h3]
    ring
  induction k using Int.induction_on with
  | zero =>
    simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Units.val_mul, derivative_mul_eq, ih]
    simp only [Algebra.smul_def, PowerSeries.algebraMap_apply, Int.cast_add, Int.cast_one,
      map_add, map_one]
    have hv : (v : PowerSeries ℚ) * ((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = 1 := Units.mul_inv v
    have hterm : ((v ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * (v : PowerSeries ℚ) *
        (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * derivative ℚ (v : PowerSeries ℚ)) =
        ((v ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * derivative ℚ (v : PowerSeries ℚ) := by
      calc
        ((v ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * (v : PowerSeries ℚ) *
            (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * derivative ℚ (v : PowerSeries ℚ))
            = ((v ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
                ((v : PowerSeries ℚ) * ((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) *
                derivative ℚ (v : PowerSeries ℚ) := by ring
        _ = ((v ^ k : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * derivative ℚ (v : PowerSeries ℚ) := by
              rw [hv, mul_one]
    linear_combination -hterm
  | pred k ih =>
    rw [zpow_sub, zpow_one, Units.val_mul, derivative_mul_eq, ih, hinv]
    simp only [Algebra.smul_def, PowerSeries.algebraMap_apply, Int.cast_sub, Int.cast_one,
      map_sub, map_one]
    ring

private lemma x_mul_derivative_prod {ι : Type*} (s : Finset ι) (f g : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, X * derivative ℚ (f i) = f i * g i) :
    X * derivative ℚ (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, derivative_mul_eq, mul_add]
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    calc
      X * (derivative ℚ (f a) * ∏ i ∈ s, f i) + X * (f a * derivative ℚ (∏ i ∈ s, f i))
          = (X * derivative ℚ (f a)) * ∏ i ∈ s, f i +
              f a * (X * derivative ℚ (∏ i ∈ s, f i)) := by ring
      _ = (f a * g a) * ∏ i ∈ s, f i + f a * ((∏ i ∈ s, f i) * ∑ i ∈ s, g i) := by
            rw [ha', hs']
      _ = f a * (∏ i ∈ s, f i) * (g a + ∑ i ∈ s, g i) := by ring

private lemma inv_one_sub_X_pow_eq (d : ℕ) (hd : 1 ≤ d) :
    (((isUnit_one_sub_X_pow (R := ℚ) d hd).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      PowerSeries.mk fun n => if d ∣ n then (1 : ℚ) else 0 := by
  set u := (isUnit_one_sub_X_pow (R := ℚ) d hd).unit
  set G : PowerSeries ℚ := PowerSeries.mk fun n => if d ∣ n then (1 : ℚ) else 0
  have hmul : (u : PowerSeries ℚ) * G = 1 := by
    ext n
    change PowerSeries.coeff n ((1 - (X : PowerSeries ℚ) ^ d) * G) = PowerSeries.coeff n (1 : PowerSeries ℚ)
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
    by_cases hn0 : n = 0
    · subst hn0
      simp [G, show ¬ d ≤ 0 by omega]
    · rw [PowerSeries.coeff_one, if_neg hn0]
      simp only [G, PowerSeries.coeff_mk]
      by_cases hdn : d ≤ n
      · rw [if_pos hdn]
        have hdvd : d ∣ n ↔ d ∣ (n - d) := by
          constructor
          · intro h; exact Nat.dvd_sub h (dvd_refl d)
          · intro h
            have := dvd_add h (dvd_refl d)
            rwa [Nat.sub_add_cancel hdn] at this
        by_cases h : d ∣ n
        · rw [if_pos h, if_pos (hdvd.mp h), sub_self]
        · rw [if_neg h, if_neg (mt hdvd.mpr h), sub_self]
      · rw [if_neg hdn, sub_zero]
        have hndvd : ¬ d ∣ n := fun h => hdn (Nat.le_of_dvd (by omega) h)
        rw [if_neg hndvd]
  have := congrArg (((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * ·) hmul
  simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_one] using this.symm

private lemma coeff_X_pow_mul_inv (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    PowerSeries.coeff n ((X : PowerSeries ℚ) ^ d *
      (((isUnit_one_sub_X_pow (R := ℚ) d hd).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) =
      if d ∣ n then (1 : ℚ) else 0 := by
  rw [inv_one_sub_X_pow_eq d hd, PowerSeries.coeff_X_pow_mul']
  by_cases hdn : d ≤ n
  · rw [if_pos hdn, PowerSeries.coeff_mk]
    have hdvd : d ∣ (n - d) ↔ d ∣ n := by
      constructor
      · intro h; have := dvd_add h (dvd_refl d); rwa [Nat.sub_add_cancel hdn] at this
      · intro h; exact Nat.dvd_sub h (dvd_refl d)
    simp [hdvd]
  · rw [if_neg hdn]
    have hndvd : ¬ d ∣ n := fun h => hdn (Nat.le_of_dvd (by omega) h)
    rw [if_neg hndvd]

private lemma castQ_eulerFactor (m d : ℕ) (hd : 1 ≤ d) :
    PowerSeries.map (Int.castRingHom ℚ) (eulerFactor m d) =
      (((isUnit_one_sub_X_pow (R := ℚ) d hd).unit ^ (-b_exp m d) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  unfold eulerFactor
  rw [dif_pos hd]
  set f := PowerSeries.map (Int.castRingHom ℚ)
  set uZ := (isUnit_one_sub_X_pow (R := ℤ) d hd).unit
  set uQ := (isUnit_one_sub_X_pow (R := ℚ) d hd).unit
  have hmap : Units.map (f : PowerSeries ℤ →* PowerSeries ℚ) uZ = uQ := by
    ext : 1
    change f (1 - (X : PowerSeries ℤ) ^ d) = 1 - (X : PowerSeries ℚ) ^ d
    simp [f]
  have hzpow : Units.map (f : PowerSeries ℤ →* PowerSeries ℚ) (uZ ^ (-b_exp m d)) =
      uQ ^ (-b_exp m d) := by
    rw [map_zpow, hmap]
  exact congrArg Units.val hzpow

private lemma x_mul_derivative_castQ_eulerFactor (m d : ℕ) (hd : 1 ≤ d) :
    X * derivative ℚ (PowerSeries.map (Int.castRingHom ℚ) (eulerFactor m d)) =
      PowerSeries.map (Int.castRingHom ℚ) (eulerFactor m d) *
        (((d : ℚ) * (b_exp m d : ℚ)) •
          ((X : PowerSeries ℚ) ^ d *
            (((isUnit_one_sub_X_pow (R := ℚ) d hd).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ))) := by
  rw [castQ_eulerFactor m d hd]
  set v := (isUnit_one_sub_X_pow (R := ℚ) d hd).unit
  rw [derivative_zpow_unit v (-b_exp m d)]
  have hdv : derivative ℚ (v : PowerSeries ℚ) = -(PowerSeries.C (d : ℚ) * (X : PowerSeries ℚ) ^ (d - 1)) := by
    change derivative ℚ (1 - (X : PowerSeries ℚ) ^ d) = _
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, Derivation.leibniz_pow,
      PowerSeries.derivative_X, smul_eq_mul, mul_one, nsmul_eq_mul, ← map_natCast PowerSeries.C]
  have hXdv : X * derivative ℚ (v : PowerSeries ℚ) = -(PowerSeries.C (d : ℚ) * (X : PowerSeries ℚ) ^ d) := by
    rw [hdv, mul_neg]
    congr 1
    calc
      X * (PowerSeries.C (d : ℚ) * (X : PowerSeries ℚ) ^ (d - 1))
          = PowerSeries.C (d : ℚ) * (X * (X : PowerSeries ℚ) ^ (d - 1)) := by ring
      _ = PowerSeries.C (d : ℚ) * (X : PowerSeries ℚ) ^ d := by
            rw [← pow_succ', Nat.sub_add_cancel hd]
  simp only [Algebra.smul_def, PowerSeries.algebraMap_apply, Int.cast_neg, map_neg, map_mul]
  calc
    X * (((v ^ (-b_exp m d) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
        (-(PowerSeries.C (b_exp m d : ℚ)) * (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
          derivative ℚ (v : PowerSeries ℚ))))
        = ((v ^ (-b_exp m d) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
            (-(PowerSeries.C (b_exp m d : ℚ)) * (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
              (X * derivative ℚ (v : PowerSeries ℚ)))) := by ring
    _ = ((v ^ (-b_exp m d) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
          (-(PowerSeries.C (b_exp m d : ℚ)) * (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
            -(PowerSeries.C (d : ℚ) * (X : PowerSeries ℚ) ^ d))) := by rw [hXdv]
    _ = ((v ^ (-b_exp m d) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) *
          (PowerSeries.C (d : ℚ) * PowerSeries.C (b_exp m d : ℚ) *
            ((X : PowerSeries ℚ) ^ d * (((v⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)))) := by ring

private lemma coeff_X_mul_derivative (F : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (X * derivative ℚ F) = (n : ℚ) * PowerSeries.coeff n F := by
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

private lemma E_int_satisfies_ode (m : ℕ) (hm : 1 ≤ m) :
    X * derivative ℚ (PowerSeries.map (Int.castRingHom ℚ) (E_int m)) =
      PowerSeries.map (Int.castRingHom ℚ) (E_int m) *
        (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else OMA.S_oeis_a262145.tangent (n + m)) := by
  set f := PowerSeries.map (Int.castRingHom ℚ)
  set C_m : PowerSeries ℚ :=
    PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else OMA.S_oeis_a262145.tangent (n + m)
  ext N
  have hagree : agreeUpTo N (f (E_int m)) (f (eulerProd m N)) := by
    intro n hn
    simp only [f, PowerSeries.coeff_map, eq_intCast]
    rw [agreeUpTo_E_int m N n hn]
  have hLHS : PowerSeries.coeff N (X * derivative ℚ (f (E_int m))) =
      PowerSeries.coeff N (X * derivative ℚ (f (eulerProd m N))) := by
    rw [coeff_X_mul_derivative, coeff_X_mul_derivative, hagree N le_rfl]
  have hRHS : PowerSeries.coeff N (f (E_int m) * C_m) =
      PowerSeries.coeff N (f (eulerProd m N) * C_m) :=
    agreeUpTo_mul hagree (agreeUpTo_refl N C_m) N le_rfl
  rw [hLHS, hRHS]
  have hprod_map : f (eulerProd m N) = ∏ d ∈ Finset.Icc 1 N, f (eulerFactor m d) := by
    unfold eulerProd
    exact map_prod f _ _
  set G_N : PowerSeries ℚ :=
    ∑ d ∈ Finset.Icc 1 N,
      if hd : 1 ≤ d then
        (((d : ℚ) * (b_exp m d : ℚ)) •
          ((X : PowerSeries ℚ) ^ d *
            (((isUnit_one_sub_X_pow (R := ℚ) d hd).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)))
      else 0
  have hode_N : X * derivative ℚ (f (eulerProd m N)) = f (eulerProd m N) * G_N := by
    rw [hprod_map]
    apply x_mul_derivative_prod
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [dif_pos hd1]
    exact x_mul_derivative_castQ_eulerFactor m d hd1
  rw [hode_N]
  have hG_agree : agreeUpTo N G_N C_m := by
    intro n hn
    simp only [G_N, C_m, map_sum, PowerSeries.coeff_mk]
    by_cases hn0 : n = 0
    · subst hn0
      rw [if_pos rfl]
      apply Finset.sum_eq_zero
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [dif_pos hd1, map_smul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), smul_zero]
    · rw [if_neg hn0]
      have hterm : ∀ d ∈ Finset.Icc 1 N,
          PowerSeries.coeff n (if hd : 1 ≤ d then
            (((d : ℚ) * (b_exp m d : ℚ)) •
              ((X : PowerSeries ℚ) ^ d *
                (((isUnit_one_sub_X_pow (R := ℚ) d hd).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)))
          else 0) = if d ∣ n then (d : ℚ) * (b_exp m d : ℚ) else 0 := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        rw [dif_pos hd1, map_smul, coeff_X_pow_mul_inv d n hd1 (by omega)]
        by_cases hdn : d ∣ n
        · simp [hdn]
        · simp [hdn]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, _⟩, hdn⟩
          exact ⟨hdn, hn0⟩
        · rintro ⟨hdn, _⟩
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
          exact ⟨⟨hd_pos, hd_le.trans hn⟩, hdn⟩
      rw [hfilt]
      have hsum := sum_divisors_mul_b_exp m n hm (by omega)
      have hsumQ : ∑ d ∈ n.divisors, (d : ℚ) * (b_exp m d : ℚ) = (T (n + m) : ℚ) := by
        exact_mod_cast hsum
      rw [hsumQ, tangent_eq_T (n + m) (by omega)]
  exact agreeUpTo_mul (agreeUpTo_refl N _) hG_agree N le_rfl

private lemma ode_unique (C_m F G : PowerSeries ℚ)
    (hC0 : PowerSeries.coeff 0 C_m = 0)
    (hF0 : PowerSeries.constantCoeff F = 1) (hG0 : PowerSeries.constantCoeff G = 1)
    (hF : X * derivative ℚ F = F * C_m) (hG : X * derivative ℚ G = G * C_m) :
    F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hF0, hG0]
    | succ k =>
      have h1 := congrArg (PowerSeries.coeff (k + 1)) hF
      have h2 := congrArg (PowerSeries.coeff (k + 1)) hG
      rw [coeff_X_mul_derivative, PowerSeries.coeff_mul] at h1 h2
      have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
          PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 C_m =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
          PowerSeries.coeff p.1 G * PowerSeries.coeff p.2 C_m := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp_add : p.1 + p.2 = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        by_cases hp2 : p.2 = 0
        · rw [hp2, hC0, mul_zero, mul_zero]
        · have hp1 : p.1 < k + 1 := by omega
          rw [ih p.1 hp1]
      have heq : ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) F =
          ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) G := by
        rw [h1, h2, hsum]
      exact mul_left_cancel₀ (by positivity : ((k + 1 : ℕ) : ℚ) ≠ 0) heq

end OMA.P_oeis_a262145

theorem OMA.solution : type_of% @OMA.S_oeis_a262145.main := by
  intro m hm E hE0 hEode n
  have hE_eq : E = PowerSeries.map (Int.castRingHom ℚ) (OMA.P_oeis_a262145.E_int m) := by
    apply OMA.P_oeis_a262145.ode_unique
      (PowerSeries.mk fun k => if k = 0 then (0 : ℚ) else OMA.S_oeis_a262145.tangent (k + m))
    · simp
    · exact hE0
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, OMA.P_oeis_a262145.constantCoeff_E_int, map_one]
    · exact hEode
    · exact OMA.P_oeis_a262145.E_int_satisfies_ode m hm
  rw [hE_eq, PowerSeries.coeff_map]
  exact ⟨PowerSeries.coeff n (OMA.P_oeis_a262145.E_int m), rfl⟩
