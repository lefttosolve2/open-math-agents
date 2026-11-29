import OMAStatements.S_oeis_a156769

/-!
# Proof of OEIS A156769

We prove Meijer's identity `a n = A036279 n * c n` in `ℚ` for all `n ≥ 1`, where:
- `a n = ((2 : ℚ) ^ (2 * n - 2) / ((2 * n - 1).factorial : ℚ)).den`,
- `A036279 n` is the denominator of
  `(-1)^(n - 1) * 2^(2 * n) * (2^(2 * n) - 1) * bernoulli (2 * n) / (2 * n)!`, and
- `c n = (((4 : ℚ)^n - 1) * bernoulli (2 * n) / n).num /
         (((4 : ℚ)^n - 1) * bernoulli (2 * n) / (2 * n)!).num`.

The proof has four parts:
1. Show that the tangent number `T n = (-1)^(n - 1) * 2^(2 * n) * (2^(2 * n) - 1) * bernoulli (2 * n) / (2 * n)`
   is an integer, via the formal power series identity `X * tanh_ps = X - B_ps(2X) + B_ps(4X)`.
2. Prove by strong induction using `sum_bernoulli` that `2 * bernoulli (2 * n)` is a 2-adic unit
   (i.e. a ratio of two odd integers) for all `n ≥ 1`.
3. Use Legendre's formula `padicValNat 2 m! < m` (for `m ≥ 1`) to show that `a n` is the odd part
   of `(2 * n - 1)!`, `A036279 n` is odd, and the numerators of `r3` and `r4` are odd and nonzero.
4. Compare powers of 2 in the cross-multiplied relation `r3 = 2 * (2 * n - 1)! * r4` to conclude
   `r3.num * A036279 n = a n * r4.num` in `ℤ`, and divide by `r4.num ≠ 0` in `ℚ`.
-/

namespace OMA.P_oeis_a156769

open scoped BigOperators
open PowerSeries

/-! ### Step 1: Integrality of the tangent numbers `T n` -/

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

private def T_rat (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ (n - 1) * 2 ^ (2 * n) * (2 ^ (2 * n) - 1) * bernoulli (2 * n) / (2 * n : ℚ)

private lemma T_rat_is_int (n : ℕ) (hn : 1 ≤ n) : ∃ t : ℤ, T_rat n = (t : ℚ) := by
  have hcoeff := congrArg (PowerSeries.coeff (2 * n)) X_mul_tanh_ps
  have h2n : 2 * n = (2 * n - 1) + 1 := by omega
  have hLHS : PowerSeries.coeff (2 * n) (PowerSeries.X * tanh_ps) =
      PowerSeries.coeff (2 * n - 1) tanh_ps := by
    conv_lhs => rw [h2n]
    exact PowerSeries.coeff_succ_X_mul (2 * n - 1) tanh_ps
  rw [hLHS, map_add, map_sub, PowerSeries.coeff_X, if_neg (by omega), zero_sub,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, B_ps, PowerSeries.coeff_mk] at hcoeff
  have hT_eq : (-1 : ℚ) ^ (n - 1) * T_rat n =
      (Nat.factorial (2 * n - 1) : ℚ) * PowerSeries.coeff (2 * n - 1) tanh_ps := by
    rw [hcoeff]
    unfold T_rat
    have hsign : (-1 : ℚ) ^ (n - 1) * (-1 : ℚ) ^ (n - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hfac : (Nat.factorial (2 * n) : ℚ) =
        (2 * n : ℚ) * (Nat.factorial (2 * n - 1) : ℚ) := by
      have hnat : 2 * n * Nat.factorial (2 * n - 1) = Nat.factorial (2 * n) :=
        Nat.mul_factorial_pred (by omega)
      exact_mod_cast hnat.symm
    have h4 : (4 : ℚ) ^ (2 * n) = (2 : ℚ) ^ (2 * n) * (2 : ℚ) ^ (2 * n) := by
      rw [← mul_pow]
      norm_num
    have hN0 : (2 * n : ℚ) ≠ 0 := by positivity
    have hf0 : (Nat.factorial (2 * n - 1) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [hfac, h4]
    calc
      (-1 : ℚ) ^ (n - 1) *
          ((-1) ^ (n - 1) * 2 ^ (2 * n) * (2 ^ (2 * n) - 1) * bernoulli (2 * n) / (2 * n))
          = ((-1 : ℚ) ^ (n - 1) * (-1) ^ (n - 1)) *
              (2 ^ (2 * n) * (2 ^ (2 * n) - 1) * bernoulli (2 * n) / (2 * n)) := by ring
      _ = 2 ^ (2 * n) * (2 ^ (2 * n) - 1) * bernoulli (2 * n) / (2 * n) := by rw [hsign, one_mul]
      _ = (Nat.factorial (2 * n - 1) : ℚ) *
            (-(2 ^ (2 * n) * (bernoulli (2 * n) / ((2 * n : ℚ) * (Nat.factorial (2 * n - 1) : ℚ)))) +
              2 ^ (2 * n) * 2 ^ (2 * n) *
                (bernoulli (2 * n) / ((2 * n : ℚ) * (Nat.factorial (2 * n - 1) : ℚ)))) := by
            field_simp
            ring
  have hsum_int : ∃ s : ℤ,
      (Nat.factorial (2 * n - 1) : ℚ) * PowerSeries.coeff (2 * n - 1) tanh_ps = (s : ℚ) := by
    rw [coeff_tanh_ps_eq_sum (2 * n - 1) (2 * n - 1) le_rfl, Finset.mul_sum]
    refine ⟨∑ j ∈ Finset.Icc 1 (2 * n - 1),
      (-1 : ℤ) ^ (j - 1) * (2 : ℤ) ^ (2 * n - 1 - j) *
        ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - i) * (j.choose i : ℤ) * (i : ℤ) ^ (2 * n - 1),
      ?_⟩
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ 2 * n - 1 := (Finset.mem_Icc.mp hj).2
    have hmul : (Nat.factorial (2 * n - 1) : ℚ) *
        ((-1 : ℚ) ^ (j - 1) * PowerSeries.coeff (2 * n - 1) (u_ps ^ j)) =
      (-1 : ℚ) ^ (j - 1) * ((Nat.factorial (2 * n - 1) : ℚ) *
        PowerSeries.coeff (2 * n - 1) (u_ps ^ j)) := by ring
    rw [hmul, factorial_mul_coeff_u_ps_pow]
    have h2pow : (1 / 2 : ℚ) ^ j * (2 : ℚ) ^ (2 * n - 1) = (2 : ℚ) ^ (2 * n - 1 - j) := by
      have hk : 2 * n - 1 = (2 * n - 1 - j) + j := by omega
      conv_lhs => rw [hk, pow_add]
      rw [one_div, inv_pow]
      field_simp
    have hpull : ∑ i ∈ Finset.range (j + 1),
        (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * (2 * (i : ℚ)) ^ (2 * n - 1) =
      (2 : ℚ) ^ (2 * n - 1) * ∑ i ∈ Finset.range (j + 1),
        (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * (i : ℚ) ^ (2 * n - 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow]
      ring
    rw [hpull]
    calc
      (-1 : ℚ) ^ (j - 1) * ((1 / 2 : ℚ) ^ j * ((2 : ℚ) ^ (2 * n - 1) *
          ∑ i ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * (i : ℚ) ^ (2 * n - 1)))
          = (-1 : ℚ) ^ (j - 1) * ((1 / 2 : ℚ) ^ j * (2 : ℚ) ^ (2 * n - 1)) *
            ∑ i ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * (i : ℚ) ^ (2 * n - 1) := by ring
      _ = (-1 : ℚ) ^ (j - 1) * (2 : ℚ) ^ (2 * n - 1 - j) *
            ∑ i ∈ Finset.range (j + 1), (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * (i : ℚ) ^ (2 * n - 1) := by rw [h2pow]
  obtain ⟨s, hs⟩ := hsum_int
  refine ⟨(-1 : ℤ) ^ (n - 1) * s, ?_⟩
  have hsign : (-1 : ℚ) ^ (n - 1) * (-1 : ℚ) ^ (n - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    T_rat n = ((-1 : ℚ) ^ (n - 1) * (-1 : ℚ) ^ (n - 1)) * T_rat n := by rw [hsign, one_mul]
    _ = (-1 : ℚ) ^ (n - 1) * ((-1 : ℚ) ^ (n - 1) * T_rat n) := by ring
    _ = (-1 : ℚ) ^ (n - 1) * (s : ℚ) := by rw [hT_eq, hs]
    _ = (((-1 : ℤ) ^ (n - 1) * s : ℤ) : ℚ) := by push_cast; ring

/-! ### Step 2: `2 * bernoulli (2 * n)` is a 2-adic unit for all `n ≥ 1` -/

private lemma sum_two_adic_parity {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℚ) (g : ι → ℤ)
    (h : ∀ i ∈ s, ∃ (a : ℤ) (b : ℕ), Odd b ∧ f i = (a : ℚ) / (b : ℚ) ∧ a % 2 = g i % 2) :
    ∃ (A : ℤ) (B : ℕ), Odd B ∧ ∑ i ∈ s, f i = (A : ℚ) / (B : ℚ) ∧
      A % 2 = (∑ i ∈ s, g i) % 2 := by
  induction s using Finset.induction with
  | empty =>
    exact ⟨0, 1, odd_one, by simp, by simp⟩
  | insert x s hxs ih =>
    obtain ⟨a, b, hb, hfx, ha_mod⟩ := h x (Finset.mem_insert_self x s)
    obtain ⟨A, B, hB, hsum, hA_mod⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨a * (B : ℤ) + A * (b : ℤ), b * B, hb.mul hB, ?_, ?_⟩
    · rw [Finset.sum_insert hxs, hfx, hsum]
      have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.pos.ne'
      have hB0 : (B : ℚ) ≠ 0 := by exact_mod_cast hB.pos.ne'
      push_cast
      field_simp
    · rw [Finset.sum_insert hxs]
      obtain ⟨kb, rfl⟩ := hb
      obtain ⟨kB, rfl⟩ := hB
      push_cast
      have hmod : (a * (2 * (kB : ℤ) + 1) + A * (2 * (kb : ℤ) + 1)) % 2 = (a + A) % 2 := by
        rw [show a * (2 * (kB : ℤ) + 1) + A * (2 * (kb : ℤ) + 1) =
          (a + A) + 2 * (a * (kB : ℤ) + A * (kb : ℤ)) by ring]
        omega
      omega

private lemma sum_even_choose_odd (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 2),
      (if Even k then ((2 * n + 1).choose k : ℤ) else 0) = (2 : ℤ) ^ (2 * n) := by
  have h1 : ∑ k ∈ Finset.range (2 * n + 2), ((2 * n + 1).choose k : ℤ) = (2 : ℤ) ^ (2 * n + 1) := by
    have := add_pow (1 : ℤ) 1 (2 * n + 1)
    simpa [one_add_one_eq_two] using this.symm
  have h2 : ∑ k ∈ Finset.range (2 * n + 2),
      (-1 : ℤ) ^ k * ((2 * n + 1).choose k : ℤ) = 0 := by
    have := add_pow (-1 : ℤ) 1 (2 * n + 1)
    simpa [mul_comm] using this.symm
  have hadd : ∑ k ∈ Finset.range (2 * n + 2),
      (1 + (-1 : ℤ) ^ k) * ((2 * n + 1).choose k : ℤ) = (2 : ℤ) ^ (2 * n + 1) := by
    calc
      ∑ k ∈ Finset.range (2 * n + 2), (1 + (-1 : ℤ) ^ k) * ((2 * n + 1).choose k : ℤ)
          = ∑ k ∈ Finset.range (2 * n + 2),
              (((2 * n + 1).choose k : ℤ) + (-1 : ℤ) ^ k * ((2 * n + 1).choose k : ℤ)) := by
            apply Finset.sum_congr rfl; intro k _; ring
      _ = (∑ k ∈ Finset.range (2 * n + 2), ((2 * n + 1).choose k : ℤ)) +
          ∑ k ∈ Finset.range (2 * n + 2), (-1 : ℤ) ^ k * ((2 * n + 1).choose k : ℤ) :=
            Finset.sum_add_distrib
      _ = (2 : ℤ) ^ (2 * n + 1) := by rw [h1, h2, add_zero]
  have hdouble : 2 * ∑ k ∈ Finset.range (2 * n + 2),
      (if Even k then ((2 * n + 1).choose k : ℤ) else 0) = (2 : ℤ) ^ (2 * n + 1) := by
    rw [Finset.mul_sum, ← hadd]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : Even k
    · rw [if_pos hk, hk.neg_one_pow]; ring
    · rw [if_neg hk, (Nat.not_even_iff_odd.mp hk).neg_one_pow]; ring
  have hpow : (2 : ℤ) ^ (2 * n + 1) = 2 * (2 : ℤ) ^ (2 * n) := by rw [pow_succ]; ring
  omega

private lemma two_mul_bernoulli_is_two_adic_unit (n : ℕ) (hn : 1 ≤ n) :
    ∃ (u : ℤ) (v : ℕ), Odd u ∧ Odd v ∧ 2 * bernoulli (2 * n) = (u : ℚ) / (v : ℚ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hsb := sum_bernoulli (2 * n + 1)
    rw [if_neg (by omega), Finset.sum_range_succ] at hsb
    have hch_last : (2 * n + 1).choose (2 * n) = 2 * n + 1 := by
      rw [Nat.choose_symm_of_eq_add (by omega : 2 * n + 1 = 2 * n + 1)]
      exact Nat.choose_one_right (2 * n + 1)
    rw [hch_last] at hsb
    have heq : ((2 * n + 1 : ℕ) : ℚ) * (2 * bernoulli (2 * n)) =
        - ∑ k ∈ Finset.range (2 * n), ((2 * n + 1).choose k : ℚ) * (2 * bernoulli k) := by
      have hmul : 2 * (∑ k ∈ Finset.range (2 * n), ((2 * n + 1).choose k : ℚ) * bernoulli k +
          ((2 * n + 1 : ℕ) : ℚ) * bernoulli (2 * n)) = 0 := by rw [hsb, mul_zero]
      rw [mul_add, Finset.mul_sum] at hmul
      have hrearr : ∑ k ∈ Finset.range (2 * n), 2 * (((2 * n + 1).choose k : ℚ) * bernoulli k) =
          ∑ k ∈ Finset.range (2 * n), ((2 * n + 1).choose k : ℚ) * (2 * bernoulli k) := by
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hrearr] at hmul
      linarith
    let g : ℕ → ℤ := fun k =>
      if k = 1 then 1 else if 2 ≤ k ∧ Even k then ((2 * n + 1).choose k : ℤ) else 0
    have hterms : ∀ k ∈ Finset.range (2 * n),
        ∃ (a : ℤ) (b : ℕ), Odd b ∧
          ((2 * n + 1).choose k : ℚ) * (2 * bernoulli k) = (a : ℚ) / (b : ℚ) ∧
          a % 2 = g k % 2 := by
      intro k hk
      have hk_lt : k < 2 * n := Finset.mem_range.mp hk
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨2, 1, odd_one, ?_, ?_⟩
        · simp [bernoulli_zero]
        · simp [g]
      · by_cases hk1 : k = 1
        · subst hk1
          refine ⟨-(2 * n + 1 : ℤ), 1, odd_one, ?_, ?_⟩
          · rw [Nat.choose_one_right, bernoulli_one]
            push_cast
            ring
          · simp only [g, ↓reduceIte]
            omega
        · by_cases hke : Even k
          · obtain ⟨j, rfl⟩ := hke
            have hj1 : 1 ≤ j := by omega
            have hjn : j < n := by omega
            obtain ⟨u, v, hu, hv, hB⟩ := ih j hjn hj1
            have hjj : j + j = 2 * j := by omega
            rw [hjj] at *
            refine ⟨((2 * n + 1).choose (2 * j) : ℤ) * u, v, hv, ?_, ?_⟩
            · rw [hB]
              push_cast
              ring
            · simp only [g]
              rw [if_neg (by omega), if_pos ⟨by omega, even_two_mul j⟩]
              obtain ⟨ku, rfl⟩ := hu
              rw [show ((2 * n + 1).choose (2 * j) : ℤ) * (2 * ku + 1) =
                ((2 * n + 1).choose (2 * j) : ℤ) + 2 * (((2 * n + 1).choose (2 * j) : ℤ) * ku) by ring]
              omega
          · have hkodd : Odd k := Nat.not_even_iff_odd.mp hke
            have hB0 : bernoulli k = 0 := bernoulli_eq_zero_of_odd hkodd (by omega)
            refine ⟨0, 1, odd_one, ?_, ?_⟩
            · rw [hB0]; simp
            · simp only [g, hk1, ↓reduceIte, show ¬(2 ≤ k ∧ Even k) from fun h => hke h.2]
    obtain ⟨A, B, hB, hsum_eq, hA_mod⟩ := sum_two_adic_parity (Finset.range (2 * n))
      (fun k => ((2 * n + 1).choose k : ℚ) * (2 * bernoulli k)) g hterms
    have hg_sum : ∑ k ∈ Finset.range (2 * n), g k =
        (2 : ℤ) ^ (2 * n) - (2 * n + 1 : ℤ) := by
      have hsplit : ∑ k ∈ Finset.range (2 * n), g k =
          (∑ k ∈ Finset.range (2 * n), (if k = 1 then (1 : ℤ) else 0)) +
          ∑ k ∈ Finset.range (2 * n), (if 2 ≤ k ∧ Even k then ((2 * n + 1).choose k : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk1 : k = 1
        · subst hk1; simp [g]
        · simp [g, hk1]
      have hpart1 : ∑ k ∈ Finset.range (2 * n), (if k = 1 then (1 : ℤ) else 0) = 1 := by
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
      have hpart2 : ∑ k ∈ Finset.range (2 * n),
          (if 2 ≤ k ∧ Even k then ((2 * n + 1).choose k : ℤ) else 0) =
          (2 : ℤ) ^ (2 * n) - 1 - (2 * n + 1 : ℤ) := by
        have hfull := sum_even_choose_odd n
        rw [Finset.sum_range_succ, Finset.sum_range_succ] at hfull
        have hodd_last : ¬ Even (2 * n + 1) := by
          rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩
        rw [if_neg hodd_last, add_zero, if_pos (even_two_mul n), hch_last] at hfull
        have hdiff : ∑ k ∈ Finset.range (2 * n),
            (if Even k then ((2 * n + 1).choose k : ℤ) else 0) =
            1 + ∑ k ∈ Finset.range (2 * n),
              (if 2 ≤ k ∧ Even k then ((2 * n + 1).choose k : ℤ) else 0) := by
          have h0 : ∑ k ∈ Finset.range (2 * n),
              (if k = 0 then (1 : ℤ) else 0) = 1 := by
            rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
          rw [← h0, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk0 : k = 0
          · subst hk0; simp
          · by_cases hk1 : k = 1
            · subst hk1; simp
            · have hk2 : 2 ≤ k := by omega
              by_cases hke : Even k <;> simp [hk0, hk2, hke]
        push_cast at hfull
        linarith
      rw [hsplit, hpart1, hpart2]
      ring
    have hpow_even : (2 : ℤ) ^ (2 * n) % 2 = 0 := by
      have h2n : 2 * n = (2 * n - 1) + 1 := by omega
      rw [h2n, pow_succ]
      omega
    have hA_odd : Odd (-A) := by
      rw [Int.odd_iff]
      rw [hg_sum] at hA_mod
      omega
    refine ⟨-A, (2 * n + 1) * B, hA_odd, Odd.mul ⟨n, rfl⟩ hB, ?_⟩
    have h2n1 : ((2 * n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hB0 : (B : ℚ) ≠ 0 := by exact_mod_cast hB.pos.ne'
    rw [hsum_eq] at heq
    have hdiv : 2 * bernoulli (2 * n) = -((A : ℚ) / (B : ℚ)) / ((2 * n + 1 : ℕ) : ℚ) := by
      rw [eq_div_iff h2n1, mul_comm]
      exact heq
    rw [hdiv]
    push_cast
    field_simp

/-! ### Step 3: 2-adic structure of `a n`, `r2`, `r3`, `r4` -/

private lemma padicValNat_two_factorial_lt (m : ℕ) (hm : 1 ≤ m) :
    padicValNat 2 m.factorial < m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hleg := sub_one_mul_padicValNat_factorial (p := 2) m
  have hdig_pos : 0 < (Nat.digits 2 m).sum := by
    have hne : Nat.digits 2 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hlast_ne : (Nat.digits 2 m).getLast hne ≠ 0 :=
      Nat.getLast_digit_ne_zero 2 (by omega)
    have hmem : (Nat.digits 2 m).getLast hne ∈ Nat.digits 2 m := List.getLast_mem hne
    have hle : (Nat.digits 2 m).getLast hne ≤ (Nat.digits 2 m).sum := List.le_sum_of_mem hmem
    omega
  omega

private lemma factorial_two_pow_mul_odd (m : ℕ) (hm : 1 ≤ m) :
    ∃ k q : ℕ, Odd q ∧ m.factorial = 2 ^ k * q ∧ k < m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨padicValNat 2 m.factorial, m.factorial / 2 ^ padicValNat 2 m.factorial, ?_, ?_,
    padicValNat_two_factorial_lt m hm⟩
  · rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hdvd
    have hpow_dvd : 2 ^ padicValNat 2 m.factorial ∣ m.factorial := pow_padicValNat_dvd
    have hsucc : 2 ^ (padicValNat 2 m.factorial + 1) ∣ m.factorial := by
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, ?_⟩
      have hmul := Nat.mul_div_cancel' hpow_dvd
      rw [hc] at hmul
      rw [pow_succ]
      linarith
    have hle : padicValNat 2 m.factorial + 1 ≤ padicValNat 2 m.factorial :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero m)).mp hsucc
    omega
  · exact (Nat.mul_div_cancel' pow_padicValNat_dvd).symm

private lemma rat_den_dvd_of_eq_div (r : ℚ) (A : ℤ) (B : ℕ) (hB : B ≠ 0)
    (h : r = (A : ℚ) / (B : ℚ)) : r.den ∣ B := by
  have hcross : r.num * (B : ℤ) = A * (r.den : ℤ) := by
    have h1 : (r.num : ℚ) / (r.den : ℚ) = (A : ℚ) / (B : ℚ) := by
      rw [Rat.num_div_den]; exact h
    have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB
    have h2 : (r.num : ℚ) * (B : ℚ) = (A : ℚ) * (r.den : ℚ) := by
      rwa [div_eq_div_iff hd hBq] at h1
    exact_mod_cast h2
  have hnat : r.num.natAbs * B = A.natAbs * r.den := by
    have := congrArg Int.natAbs hcross
    simpa [Int.natAbs_mul] using this
  have hdvd : r.den ∣ r.num.natAbs * B := ⟨A.natAbs, by linarith⟩
  exact r.reduced.symm.dvd_of_dvd_mul_left hdvd

private lemma rat_num_natAbs_dvd_of_eq_div (r : ℚ) (A : ℤ) (B : ℕ) (hB : B ≠ 0)
    (h : r = (A : ℚ) / (B : ℚ)) : r.num.natAbs ∣ A.natAbs := by
  have hcross : r.num * (B : ℤ) = A * (r.den : ℤ) := by
    have h1 : (r.num : ℚ) / (r.den : ℚ) = (A : ℚ) / (B : ℚ) := by
      rw [Rat.num_div_den]; exact h
    have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB
    have h2 : (r.num : ℚ) * (B : ℚ) = (A : ℚ) * (r.den : ℚ) := by
      rwa [div_eq_div_iff hd hBq] at h1
    exact_mod_cast h2
  have hnat : r.num.natAbs * B = A.natAbs * r.den := by
    have := congrArg Int.natAbs hcross
    simpa [Int.natAbs_mul] using this
  have hdvd : r.num.natAbs ∣ A.natAbs * r.den := ⟨B, by linarith⟩
  exact r.reduced.dvd_of_dvd_mul_right hdvd

private lemma odd_of_dvd_odd {d m : ℕ} (hd : d ∣ m) (hm : Odd m) : Odd d := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd] at hm ⊢
  exact fun h2 => hm (h2.trans hd)

private lemma eq_of_two_pow_mul_eq_of_odd {a b x y : ℕ} (hx : Odd x) (hy : Odd y)
    (h : 2 ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : 2 ∣ x := by
        have hsub : 2 ^ a * x = 2 ^ a * (2 ^ (b - a) * y) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]; exact h
        have hx' : x = 2 ^ (b - a) * y := Nat.eq_of_mul_eq_mul_left (by positivity) hsub
        have hba : 1 ≤ b - a := by omega
        rw [hx', show b - a = (b - a - 1) + 1 by omega, pow_succ]
        exact ⟨2 ^ (b - a - 1) * y, by ring⟩
      exact (Nat.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr h2)
    · have h2 : 2 ∣ y := by
        have hsub : 2 ^ b * (2 ^ (a - b) * x) = 2 ^ b * y := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]; exact h
        have hy' : y = 2 ^ (a - b) * x := (Nat.eq_of_mul_eq_mul_left (by positivity) hsub).symm
        have hab' : 1 ≤ a - b := by omega
        rw [hy', show a - b = (a - b - 1) + 1 by omega, pow_succ]
        exact ⟨2 ^ (a - b - 1) * x, by ring⟩
      exact (Nat.not_even_iff_odd.mpr hy) (even_iff_two_dvd.mpr h2)
  subst hab
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

/-! ### Step 4: Main identity -/

private lemma main_proof (n : ℕ) (hn : 1 ≤ n) :
    (OMA.S_oeis_a156769.a n : ℚ) =
      (OMA.S_oeis_a156769.A036279 n : ℚ) * OMA.S_oeis_a156769.c n := by
  set r2 : ℚ := (-1 : ℚ) ^ (n - 1) * 2 ^ (2 * n) * (2 ^ (2 * n) - 1) * bernoulli (2 * n) /
    ((2 * n).factorial : ℚ)
  set r3 : ℚ := ((4 : ℚ) ^ n - 1) * bernoulli (2 * n) / (n : ℚ)
  set r4 : ℚ := ((4 : ℚ) ^ n - 1) * bernoulli (2 * n) / ((2 * n).factorial : ℚ)
  have hA036279 : OMA.S_oeis_a156769.A036279 n = r2.den := rfl
  have hc_def : OMA.S_oeis_a156769.c n = (r3.num : ℚ) / (r4.num : ℚ) := rfl
  rw [hA036279, hc_def]
  -- 1. Express 2 * bernoulli (2 * n) = u / v with Odd u, Odd v
  obtain ⟨u, v, hu, hv, hB⟩ := two_mul_bernoulli_is_two_adic_unit n hn
  have hB' : bernoulli (2 * n) = (u : ℚ) / (2 * (v : ℚ)) := by
    rw [mul_comm (2 : ℚ) (v : ℚ), div_mul_eq_div_div, ← hB]
    ring
  -- 2. Factor (2 * n - 1)! = 2 ^ k * a n with Odd (a n)
  obtain ⟨k, q, hq_odd, hfac1, hk_lt⟩ := factorial_two_pow_mul_odd (2 * n - 1) (by omega)
  have ha_eq_q : OMA.S_oeis_a156769.a n = q := by
    unfold OMA.S_oeis_a156769.a
    have hrat : (2 : ℚ) ^ (2 * n - 2) / ((2 * n - 1).factorial : ℚ) =
        ((2 ^ (2 * n - 2 - k) : ℕ) : ℚ) / (q : ℚ) := by
      rw [hfac1]
      push_cast
      have hpow : (2 : ℚ) ^ (2 * n - 2) = (2 : ℚ) ^ k * (2 : ℚ) ^ (2 * n - 2 - k) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow]
      have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq_odd.pos.ne'
      field_simp
    rw [hrat]
    set r : ℚ := ((2 ^ (2 * n - 2 - k) : ℕ) : ℚ) / (q : ℚ)
    have hcop : Nat.Coprime (2 ^ (2 * n - 2 - k)) q :=
      (Nat.coprime_two_left.mpr hq_odd).pow_left _
    have hq0 : q ≠ 0 := hq_odd.pos.ne'
    have hdvd1 : r.den ∣ q :=
      rat_den_dvd_of_eq_div r ((2 ^ (2 * n - 2 - k) : ℕ) : ℤ) q hq0 (by simp [r])
    have hdvd2 : q ∣ r.den := by
      have hcross : r.num * (q : ℤ) = ((2 ^ (2 * n - 2 - k) : ℕ) : ℤ) * (r.den : ℤ) := by
        have h1 : (r.num : ℚ) / (r.den : ℚ) = ((2 ^ (2 * n - 2 - k) : ℕ) : ℚ) / (q : ℚ) := by
          rw [Rat.num_div_den]
        have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
        have hqq : (q : ℚ) ≠ 0 := by exact_mod_cast hq0
        have h2 : (r.num : ℚ) * (q : ℚ) = ((2 ^ (2 * n - 2 - k) : ℕ) : ℚ) * (r.den : ℚ) := by
          rwa [div_eq_div_iff hd hqq] at h1
        exact_mod_cast h2
      have hnat : r.num.natAbs * q = 2 ^ (2 * n - 2 - k) * r.den := by
        have := congrArg Int.natAbs hcross
        simpa [Int.natAbs_mul] using this
      have hd : q ∣ 2 ^ (2 * n - 2 - k) * r.den := ⟨r.num.natAbs, by linarith⟩
      exact hcop.symm.dvd_of_dvd_mul_left hd
    exact Nat.dvd_antisymm hdvd1 hdvd2
  rw [← ha_eq_q] at hq_odd hfac1
  -- 3. Odd r2.den
  obtain ⟨k2, q2, hq2_odd, hfac2, hk2_lt⟩ := factorial_two_pow_mul_odd (2 * n) (by omega)
  have hr2_den_odd : Odd r2.den := by
    have hden_odd : Odd (v * q2) := hv.mul hq2_odd
    have hr2_eq : r2 =
        (((-1 : ℤ) ^ (n - 1) * (2 : ℤ) ^ (2 * n - 1 - k2) * ((2 : ℤ) ^ (2 * n) - 1) * u : ℤ) : ℚ) /
        ((v * q2 : ℕ) : ℚ) := by
      simp only [r2, hB', hfac2]
      push_cast
      have hpow : (2 : ℚ) ^ (2 * n) = 2 * (2 : ℚ) ^ k2 * (2 : ℚ) ^ (2 * n - 1 - k2) := by
        have hsum : 2 * n = 1 + k2 + (2 * n - 1 - k2) := by omega
        conv_lhs => rw [hsum, pow_add, pow_add, pow_one]
      rw [hpow]
      have hv0 : (v : ℚ) ≠ 0 := by exact_mod_cast hv.pos.ne'
      have hq20 : (q2 : ℚ) ≠ 0 := by exact_mod_cast hq2_odd.pos.ne'
      have h2k2 : (2 : ℚ) ^ k2 ≠ 0 := by positivity
      field_simp
    exact odd_of_dvd_odd (rat_den_dvd_of_eq_div r2 _ (v * q2) hden_odd.pos.ne' hr2_eq) hden_odd
  -- 4. Odd r3.num.natAbs and Odd r4.num.natAbs (and r4.num ≠ 0)
  have h4n_sub_odd : Odd ((4 : ℤ) ^ n - 1) := by
    have h4n : (4 : ℤ) ^ n = 2 * (2 * (4 : ℤ) ^ (n - 1)) := by
      have hn' : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn', pow_succ]
      ring
    rw [Int.odd_iff]
    omega
  have hnum_odd : Odd (((4 : ℤ) ^ n - 1) * u).natAbs := by
    obtain ⟨m, hm⟩ := h4n_sub_odd.mul hu
    rw [hm, Nat.odd_iff]
    omega
  have hr3_num_odd : Odd r3.num.natAbs := by
    have hr3_eq : r3 = ((((4 : ℤ) ^ n - 1) * u : ℤ) : ℚ) / ((2 * n * v : ℕ) : ℚ) := by
      simp only [r3, hB']
      push_cast
      have hv0 : (v : ℚ) ≠ 0 := by exact_mod_cast hv.pos.ne'
      have hn0 : (n : ℚ) ≠ 0 := by positivity
      field_simp
    have hden0 : 2 * n * v ≠ 0 := by have := hv.pos; positivity
    exact odd_of_dvd_odd (rat_num_natAbs_dvd_of_eq_div r3 _ _ hden0 hr3_eq) hnum_odd
  have hr4_num_odd : Odd r4.num.natAbs := by
    have hr4_eq : r4 = ((((4 : ℤ) ^ n - 1) * u : ℤ) : ℚ) /
        ((2 * (2 * n).factorial * v : ℕ) : ℚ) := by
      simp only [r4, hB']
      push_cast
      have hv0 : (v : ℚ) ≠ 0 := by exact_mod_cast hv.pos.ne'
      have hf0 : ((2 * n).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      field_simp
    have hden0 : 2 * (2 * n).factorial * v ≠ 0 := by
      have := hv.pos; have := Nat.factorial_pos (2 * n); positivity
    exact odd_of_dvd_odd (rat_num_natAbs_dvd_of_eq_div r4 _ _ hden0 hr4_eq) hnum_odd
  have hr4_num_ne : r4.num ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero] at hr4_num_odd
    exact Nat.not_odd_zero hr4_num_odd
  -- 5. r3.den is a power of 2
  obtain ⟨t, ht⟩ := T_rat_is_int n hn
  have hr3_den_pow2 : ∃ l : ℕ, r3.den = 2 ^ l := by
    have hr3_eq : r3 = (((-1 : ℤ) ^ (n - 1) * t : ℤ) : ℚ) / ((2 ^ (2 * n - 1) : ℕ) : ℚ) := by
      have hT_rel : T_rat n = (-1 : ℚ) ^ (n - 1) * 2 ^ (2 * n - 1) * r3 := by
        simp only [T_rat, r3]
        have h4 : (4 : ℚ) ^ n = (2 : ℚ) ^ (2 * n) := by rw [pow_mul]; norm_num
        have h2p : (2 : ℚ) ^ (2 * n) = 2 * (2 : ℚ) ^ (2 * n - 1) := by
          have h2n : 2 * n = (2 * n - 1) + 1 := by omega
          conv_lhs => rw [h2n, pow_succ]
          ring
        have hn0 : (n : ℚ) ≠ 0 := by positivity
        rw [h4, h2p]
        field_simp
      have hsign : (-1 : ℚ) ^ (n - 1) * (-1 : ℚ) ^ (n - 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have h2p0 : (2 : ℚ) ^ (2 * n - 1) ≠ 0 := by positivity
      rw [ht] at hT_rel
      push_cast
      rw [eq_div_iff h2p0]
      calc
        r3 * (2 : ℚ) ^ (2 * n - 1)
            = ((-1 : ℚ) ^ (n - 1) * (-1 : ℚ) ^ (n - 1)) * (r3 * (2 : ℚ) ^ (2 * n - 1)) := by
              rw [hsign, one_mul]
        _ = (-1 : ℚ) ^ (n - 1) * ((-1 : ℚ) ^ (n - 1) * 2 ^ (2 * n - 1) * r3) := by ring
        _ = (-1 : ℚ) ^ (n - 1) * (t : ℚ) := by rw [← hT_rel]
    have hdvd : r3.den ∣ 2 ^ (2 * n - 1) :=
      rat_den_dvd_of_eq_div r3 _ (2 ^ (2 * n - 1)) (by positivity) hr3_eq
    obtain ⟨l, _, hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact ⟨l, hl⟩
  obtain ⟨l, hl⟩ := hr3_den_pow2
  -- 6. r4.den = 2 ^ j * r2.den
  have hr4_den_eq : ∃ j : ℕ, r4.den = 2 ^ j * r2.den := by
    have hrel : r2 = (-1 : ℚ) ^ (n - 1) * 2 ^ (2 * n) * r4 := by
      simp only [r2, r4]
      have h4 : (4 : ℚ) ^ n = (2 : ℚ) ^ (2 * n) := by rw [pow_mul]; norm_num
      rw [h4]
      ring
    have hcross : r2.num * (r4.den : ℤ) =
        (-1 : ℤ) ^ (n - 1) * (2 : ℤ) ^ (2 * n) * r4.num * (r2.den : ℤ) := by
      have h1 : (r2.num : ℚ) / (r2.den : ℚ) =
          (-1 : ℚ) ^ (n - 1) * 2 ^ (2 * n) * ((r4.num : ℚ) / (r4.den : ℚ)) := by
        rw [Rat.num_div_den, Rat.num_div_den]; exact hrel
      have hd2 : (r2.den : ℚ) ≠ 0 := by exact_mod_cast r2.den_nz
      have hd4 : (r4.den : ℚ) ≠ 0 := by exact_mod_cast r4.den_nz
      have h2 : (r2.num : ℚ) * (r4.den : ℚ) =
          (-1 : ℚ) ^ (n - 1) * 2 ^ (2 * n) * (r4.num : ℚ) * (r2.den : ℚ) := by
        field_simp at h1 ⊢
        linarith
      exact_mod_cast h2
    have hnat : r2.num.natAbs * r4.den = 2 ^ (2 * n) * r4.num.natAbs * r2.den := by
      have := congrArg Int.natAbs hcross
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hdvd24 : r2.den ∣ r4.den := by
      have hd : r2.den ∣ r2.num.natAbs * r4.den := ⟨2 ^ (2 * n) * r4.num.natAbs, by linarith⟩
      exact r2.reduced.symm.dvd_of_dvd_mul_left hd
    obtain ⟨m, hm⟩ := hdvd24
    have hm_eq : r2.num.natAbs * m = 2 ^ (2 * n) * r4.num.natAbs := by
      have hmul : r2.num.natAbs * (r2.den * m) = (2 ^ (2 * n) * r4.num.natAbs) * r2.den := by
        rw [← hm]; exact hnat
      have hmul' : (r2.num.natAbs * m) * r2.den = (2 ^ (2 * n) * r4.num.natAbs) * r2.den := by
        linarith
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero r2.den_nz) hmul'
    have hcop_m : Nat.Coprime r4.num.natAbs m := by
      have hmdvd : m ∣ r4.den := ⟨r2.den, by rw [hm, mul_comm]⟩
      exact r4.reduced.coprime_dvd_right hmdvd
    have hm_dvd : m ∣ 2 ^ (2 * n) := by
      have hd : m ∣ 2 ^ (2 * n) * r4.num.natAbs := ⟨r2.num.natAbs, by linarith⟩
      exact hcop_m.symm.dvd_of_dvd_mul_right hd
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm_dvd
    exact ⟨j, by rw [hm, hj, mul_comm]⟩
  obtain ⟨j, hj⟩ := hr4_den_eq
  -- 7. Compare powers of 2 in r3 = 2 * (2 * n - 1)! * r4
  have hr34 : r3 = 2 * ((2 * n - 1).factorial : ℚ) * r4 := by
    simp only [r3, r4]
    have hfac : ((2 * n).factorial : ℚ) = (2 * n : ℚ) * ((2 * n - 1).factorial : ℚ) := by
      have hnat : 2 * n * (2 * n - 1).factorial = (2 * n).factorial :=
        Nat.mul_factorial_pred (by omega)
      exact_mod_cast hnat.symm
    have hn0 : (n : ℚ) ≠ 0 := by positivity
    have hf0 : ((2 * n - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [hfac]
    field_simp
  have hcross34 : r3.num * (r4.den : ℤ) =
      2 * ((2 * n - 1).factorial : ℤ) * r4.num * (r3.den : ℤ) := by
    have h1 : (r3.num : ℚ) / (r3.den : ℚ) =
        2 * ((2 * n - 1).factorial : ℚ) * ((r4.num : ℚ) / (r4.den : ℚ)) := by
      rw [Rat.num_div_den, Rat.num_div_den]; exact hr34
    have hd3 : (r3.den : ℚ) ≠ 0 := by exact_mod_cast r3.den_nz
    have hd4 : (r4.den : ℚ) ≠ 0 := by exact_mod_cast r4.den_nz
    have h2 : (r3.num : ℚ) * (r4.den : ℚ) =
        2 * ((2 * n - 1).factorial : ℚ) * (r4.num : ℚ) * (r3.den : ℚ) := by
      field_simp at h1 ⊢
      linarith
    exact_mod_cast h2
  have h2pow_eq : (2 : ℤ) ^ j * (r3.num * (r2.den : ℤ)) =
      (2 : ℤ) ^ (1 + k + l) * ((OMA.S_oeis_a156769.a n : ℤ) * r4.num) := by
    rw [hj, hfac1, hl] at hcross34
    push_cast at hcross34
    rw [pow_add, pow_add, pow_one]
    linarith
  have hj_eq : j = 1 + k + l := by
    have hnat : 2 ^ j * (r3.num.natAbs * r2.den) =
        2 ^ (1 + k + l) * (OMA.S_oeis_a156769.a n * r4.num.natAbs) := by
      have := congrArg Int.natAbs h2pow_eq
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    exact (eq_of_two_pow_mul_eq_of_odd (hr3_num_odd.mul hr2_den_odd)
      (hq_odd.mul hr4_num_odd) hnat).1
  rw [hj_eq] at h2pow_eq
  have hmain_int : r3.num * (r2.den : ℤ) = (OMA.S_oeis_a156769.a n : ℤ) * r4.num :=
    mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (1 + k + l) ≠ 0) h2pow_eq
  have hmain_rat : (r3.num : ℚ) * (r2.den : ℚ) =
      (OMA.S_oeis_a156769.a n : ℚ) * (r4.num : ℚ) := by
    exact_mod_cast hmain_int
  have hr4_q : (r4.num : ℚ) ≠ 0 := by exact_mod_cast hr4_num_ne
  rw [mul_div_assoc', eq_div_iff hr4_q]
  linarith

end OMA.P_oeis_a156769

theorem OMA.solution : type_of% @OMA.S_oeis_a156769.main :=
  OMA.P_oeis_a156769.main_proof
