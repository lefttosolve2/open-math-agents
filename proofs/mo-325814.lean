import OMAStatements.S_mo_325814
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Fintype.Perm

open OMA.S_mo_325814

/-! ### Part 1: Univariate Cauchy product, Bernoulli numbers, and odd vanishing -/

private def mul1 (f g : ℕ → ℚ) (n : ℕ) : ℚ :=
  (Finset.range (n + 1)).sum fun k => f k * g (n - k)

private def one1 (n : ℕ) : ℚ := if n = 0 then 1 else 0
private def exp1 (n : ℕ) : ℚ := (Nat.factorial n : ℚ)⁻¹
private def exp1Neg (n : ℕ) : ℚ := (-1 : ℚ) ^ n * exp1 n
private def phi1 (n : ℕ) : ℚ := (Nat.factorial (n + 1) : ℚ)⁻¹
private def phi1Neg (n : ℕ) : ℚ := (-1 : ℚ) ^ n * phi1 n
private def b1 (n : ℕ) : ℚ := bernoulliQ n / (Nat.factorial n : ℚ)
private def g1 (n : ℕ) : ℚ := bernCoeff n
private def g1Neg (n : ℕ) : ℚ := (-1 : ℚ) ^ n * g1 n

private lemma mul1_comm (f g : ℕ → ℚ) : mul1 f g = mul1 g f := by
  funext n
  simp only [mul1]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hle, mul_comm]

private lemma mul1_assoc_clean : ∀ n : ℕ, ∀ f g h : ℕ → ℚ,
    mul1 (mul1 f g) h n = mul1 f (mul1 g h) n := by
  intro n
  induction n with
  | zero => intro f g h; simp [mul1, mul_assoc]
  | succ n ih =>
    intro f g h
    simp only [mul1, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_range_succ]
    have hprev :
        (Finset.range (n + 1)).sum (fun i =>
          (Finset.range (i + 1)).sum (fun j => f j * g (i - j) * h (n + 1 - i))) =
        (Finset.range (n + 1)).sum (fun j =>
          (Finset.range (n - j + 1)).sum (fun k => f j * (g k * h (n + 1 - j - k)))) := by
      have hsub := ih f g (fun m => h (m + 1))
      simp only [mul1, Finset.sum_mul, Finset.mul_sum] at hsub
      have h1 :
          (Finset.range (n + 1)).sum (fun i =>
            (Finset.range (i + 1)).sum (fun j => f j * g (i - j) * h (n + 1 - i))) =
          (Finset.range (n + 1)).sum (fun i =>
            (Finset.range (i + 1)).sum (fun j => f j * g (i - j) * h (n - i + 1))) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
        have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show n + 1 - i = n - i + 1 by omega]
      rw [h1, hsub]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
      have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hkle : k ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n - j - k + 1 = n + 1 - j - k by omega]
    rw [hprev]
    have hrhs :
        (Finset.range (n + 1 + 1)).sum (fun j =>
          (Finset.range (n + 1 - j + 1)).sum (fun k => f j * (g k * h (n + 1 - j - k)))) =
        (Finset.range (n + 1)).sum (fun j =>
          (Finset.range (n - j + 1)).sum (fun k => f j * (g k * h (n + 1 - j - k))) +
          f j * (g (n + 1 - j) * h 0)) +
        f (n + 1) * (g 0 * h 0) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show n + 1 - j = n - j + 1 by omega, Finset.sum_range_succ,
          show n - j + 1 - (n - j + 1) = 0 by omega]
      · simp
    have hlast :
        (Finset.range (n + 1 + 1)).sum (fun j => f j * g (n + 1 - j) * h 0) =
        (Finset.range (n + 1)).sum (fun j => f j * g (n + 1 - j) * h 0) +
          f (n + 1) * g 0 * h 0 := by
      rw [Finset.sum_range_succ, Nat.sub_self]
    rw [Nat.sub_self, hrhs, Finset.sum_add_distrib, hlast]
    have heq :
        (Finset.range (n + 1)).sum (fun j => f j * g (n + 1 - j) * h 0) =
        (Finset.range (n + 1)).sum (fun j => f j * (g (n + 1 - j) * h 0)) :=
      Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [heq, mul_assoc]
    ring

private lemma mul1_cancel (f g : ℕ → ℚ) (hf0 : f 0 ≠ 0) (hfg : ∀ n, mul1 f g n = 0) :
    ∀ n, g n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := hfg n
    simp only [mul1] at hn
    rw [Finset.sum_range_succ'] at hn
    have hrest : (Finset.range n).sum (fun k => f (k + 1) * g (n - (k + 1))) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hlt : n - (k + 1) < n := by
        have := Finset.mem_range.mp hk; omega
      rw [ih _ hlt, mul_zero]
    rw [hrest, zero_add, Nat.sub_zero] at hn
    exact (mul_eq_zero.mp hn).resolve_left hf0

private lemma bernoulliQ_sum (n : ℕ) :
    (Finset.range (n + 1)).sum (fun k => ((Nat.choose (n + 1) k : ℚ) * bernoulliQ k)) =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [bernoulliQ]
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false]
    rw [Finset.sum_range_succ]
    have hch : Nat.choose (m + 2) (m + 1) = m + 2 := Nat.choose_succ_self_right (m + 1)
    rw [hch]
    have hdef : bernoulliQ (m + 1) =
        -((Finset.range (m + 1)).sum (fun k => (Nat.choose (m + 2) k : ℚ) * bernoulliQ k)) /
          (m + 2 : ℚ) := by
      rw [bernoulliQ]
      congr 1; congr 1
      exact Fin.sum_univ_eq_sum_range (fun k => (Nat.choose (m + 2) k : ℚ) * bernoulliQ k) (m + 1)
    rw [hdef]
    have hnz : ((m + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at hnz ⊢
    field_simp [hnz]
    ring

private lemma mul1_phi1_b1 (n : ℕ) : mul1 phi1 b1 n = one1 n := by
  rw [mul1_comm]
  simp only [mul1, phi1, b1, one1]
  have hnz : (Nat.factorial (n + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hterm : ∀ k ∈ Finset.range (n + 1),
      bernoulliQ k / (Nat.factorial k : ℚ) * (Nat.factorial (n - k + 1) : ℚ)⁻¹ =
        ((Nat.choose (n + 1) k : ℚ) * bernoulliQ k) / (Nat.factorial (n + 1) : ℚ) := by
    intro k hk
    have hle : k ≤ n + 1 := by have := Finset.mem_range.mp hk; omega
    have hsub : n + 1 - k = n - k + 1 := by have := Finset.mem_range.mp hk; omega
    have hch := Nat.choose_mul_factorial_mul_factorial hle
    rw [hsub] at hch
    have hchQ : (Nat.choose (n + 1) k : ℚ) * (Nat.factorial k : ℚ) *
        (Nat.factorial (n - k + 1) : ℚ) = (Nat.factorial (n + 1) : ℚ) := by
      exact_mod_cast hch
    have hk_nz : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnk_nz : (Nat.factorial (n - k + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hk_nz, hnk_nz, hnz]
    rw [← hchQ]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, bernoulliQ_sum]
  split_ifs with h
  · subst h; simp
  · simp

private lemma bernoulliQ_values :
    bernoulliQ 0 = 1 ∧ bernoulliQ 1 = -1 / 2 ∧ bernoulliQ 2 = 1 / 6 ∧
    bernoulliQ 3 = 0 ∧ bernoulliQ 4 = -1 / 30 := by
  have h0 : bernoulliQ 0 = 1 := by simp [bernoulliQ]
  have h1 : bernoulliQ 1 = -1 / 2 := by
    have := bernoulliQ_sum 1
    simp [Finset.sum_range_succ, h0] at this
    linarith
  have h2 : bernoulliQ 2 = 1 / 6 := by
    have := bernoulliQ_sum 2
    simp [Finset.sum_range_succ, h0, h1] at this
    linarith
  have h3 : bernoulliQ 3 = 0 := by
    have := bernoulliQ_sum 3
    simp [Finset.sum_range_succ, h0, h1, h2] at this
    norm_num [Nat.choose] at this
    linarith
  have h4 : bernoulliQ 4 = -1 / 30 := by
    have := bernoulliQ_sum 4
    simp [Finset.sum_range_succ, h0, h1, h2, h3] at this
    norm_num [Nat.choose] at this
    linarith
  exact ⟨h0, h1, h2, h3, h4⟩

private lemma mul1_phi1_g1 (n : ℕ) : 2 * mul1 phi1 g1 n = exp1 n + one1 n := by
  have hg : ∀ k, g1 k = b1 k + if k = 1 then 1 / 2 else 0 := by
    intro k
    simp only [g1, bernCoeff, b1]
    split_ifs with hk
    · subst hk; rw [bernoulliQ_values.2.1]; norm_num
    · ring
  have hsum : mul1 phi1 g1 n = mul1 phi1 b1 n +
      (Finset.range (n + 1)).sum (fun k => phi1 (n - k) * if k = 1 then (1 / 2 : ℚ) else 0) := by
    rw [mul1_comm phi1 g1, mul1_comm phi1 b1]
    simp only [mul1, hg, add_mul, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hsum, mul1_phi1_b1]
  cases n with
  | zero => simp [one1, exp1]; norm_num
  | succ m =>
    have h1mem : 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 1 (fun k _ hk => by simp [hk]) (fun h => absurd h1mem h)]
    simp [one1, exp1, phi1]
    ring

private lemma mul1_exp1_exp1Neg (n : ℕ) : mul1 exp1 exp1Neg n = one1 n := by
  simp only [mul1, exp1, exp1Neg, one1]
  have hnz : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (Nat.factorial k : ℚ)⁻¹ * ((-1 : ℚ) ^ (n - k) * (Nat.factorial (n - k) : ℚ)⁻¹) =
        ((Nat.choose n k : ℚ) * (-1 : ℚ) ^ (n - k)) / (Nat.factorial n : ℚ) := by
    intro k hk
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchQ : (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) =
        (Nat.factorial n : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hk_nz : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnk_nz : (Nat.factorial (n - k) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hk_nz, hnk_nz, hnz]
    rw [← hchQ]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  have hbin := add_pow (1 : ℚ) (-1 : ℚ) n
  simp only [add_neg_cancel, one_pow, one_mul] at hbin
  have hsum : (Finset.range (n + 1)).sum (fun k => (Nat.choose n k : ℚ) * (-1 : ℚ) ^ (n - k)) =
      (0 : ℚ) ^ n := by
    rw [hbin]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hsum]
  cases n with
  | zero => simp
  | succ m => simp

private lemma mul1_exp1_phi1Neg (n : ℕ) : mul1 exp1 phi1Neg n = phi1 n := by
  rw [mul1_comm]
  simp only [mul1, exp1, phi1Neg, phi1]
  have hnz : (Nat.factorial (n + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ k * (Nat.factorial (k + 1) : ℚ)⁻¹ * (Nat.factorial (n - k) : ℚ)⁻¹ =
        (-((Nat.choose (n + 1) (k + 1) : ℚ) * (-1 : ℚ) ^ (k + 1))) / (Nat.factorial (n + 1) : ℚ) := by
    intro k hk
    have hle : k + 1 ≤ n + 1 := by have := Finset.mem_range.mp hk; omega
    have hsub : n + 1 - (k + 1) = n - k := by omega
    have hch := Nat.choose_mul_factorial_mul_factorial hle
    rw [hsub] at hch
    have hchQ : (Nat.choose (n + 1) (k + 1) : ℚ) * (Nat.factorial (k + 1) : ℚ) *
        (Nat.factorial (n - k) : ℚ) = (Nat.factorial (n + 1) : ℚ) := by exact_mod_cast hch
    have hk_nz : (Nat.factorial (k + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnk_nz : (Nat.factorial (n - k) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hk_nz, hnk_nz, hnz]
    rw [← hchQ, pow_succ]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  have hbin := add_pow (-1 : ℚ) (1 : ℚ) (n + 1)
  simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero n), one_pow, mul_one] at hbin
  rw [Finset.sum_range_succ'] at hbin
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul] at hbin
  have hsum : (Finset.range (n + 1)).sum
      (fun k => -((Nat.choose (n + 1) (k + 1) : ℚ) * (-1 : ℚ) ^ (k + 1))) = 1 := by
    rw [Finset.sum_neg_distrib]
    have : (Finset.range (n + 1)).sum
        (fun k => (Nat.choose (n + 1) (k + 1) : ℚ) * (-1 : ℚ) ^ (k + 1)) =
        (Finset.range (n + 1)).sum
        (fun k => (-1 : ℚ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℚ)) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [this]
    linarith
  rw [hsum, one_div]

private lemma g1_even (n : ℕ) : g1Neg n = g1 n := by
  have hmul : ∀ m, mul1 phi1 (fun k => g1Neg k - g1 k) m = 0 := by
    intro m
    have hsub : mul1 phi1 (fun k => g1Neg k - g1 k) m = mul1 phi1 g1Neg m - mul1 phi1 g1 m := by
      simp only [mul1, mul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    have h1 : 2 * mul1 phi1 g1Neg m = exp1 m + one1 m := by
      have hphi : phi1 = mul1 exp1 phi1Neg := (funext mul1_exp1_phi1Neg).symm
      rw [hphi, mul1_assoc_clean]
      have hneg : ∀ k, 2 * mul1 phi1Neg g1Neg k = exp1Neg k + one1 k := by
        intro k
        have hpull : mul1 phi1Neg g1Neg k = (-1 : ℚ) ^ k * mul1 phi1 g1 k := by
          simp only [mul1, phi1Neg, g1Neg, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hpow : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - j) = (-1 : ℚ) ^ k := by
            rw [← pow_add, Nat.add_sub_cancel' hle]
          calc (-1 : ℚ) ^ j * phi1 j * ((-1 : ℚ) ^ (k - j) * g1 (k - j))
              = ((-1 : ℚ) ^ j * (-1 : ℚ) ^ (k - j)) * (phi1 j * g1 (k - j)) := by ring
            _ = (-1 : ℚ) ^ k * (phi1 j * g1 (k - j)) := by rw [hpow]
        rw [hpull, show 2 * ((-1 : ℚ) ^ k * mul1 phi1 g1 k) = (-1 : ℚ) ^ k * (2 * mul1 phi1 g1 k) by ring,
          mul1_phi1_g1]
        cases k with
        | zero => simp [exp1Neg, exp1, one1]
        | succ r => simp [exp1Neg, one1]
      have h2 : 2 * mul1 exp1 (mul1 phi1Neg g1Neg) m =
          mul1 exp1 (fun k => exp1Neg k + one1 k) m := by
        change 2 * (Finset.range (m + 1)).sum (fun k => exp1 k * mul1 phi1Neg g1Neg (m - k)) =
          (Finset.range (m + 1)).sum (fun k => exp1 k * (exp1Neg (m - k) + one1 (m - k)))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← hneg (m - k)]
        ring
      rw [h2]
      have hsplit : mul1 exp1 (fun k => exp1Neg k + one1 k) m =
          mul1 exp1 exp1Neg m + mul1 exp1 one1 m := by
        simp only [mul1, mul_add, Finset.sum_add_distrib]
      rw [hsplit, mul1_exp1_exp1Neg]
      have hone : mul1 exp1 one1 m = exp1 m := by
        simp only [mul1, one1]
        rw [Finset.sum_eq_single m]
        · simp
        · intro k hk hne
          have hlt : k < m := by have := Finset.mem_range.mp hk; omega
          simp [show m - k ≠ 0 by omega]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hone, add_comm]
    have h2 := mul1_phi1_g1 m
    linarith
  have hz := mul1_cancel phi1 (fun k => g1Neg k - g1 k) (by simp [phi1]) hmul n
  linarith

private lemma bernoulliQ_odd_zero (k : ℕ) : bernoulliQ (2 * k + 3) = 0 := by
  have h := g1_even (2 * k + 3)
  simp only [g1Neg, g1, bernCoeff, show 2 * k + 3 ≠ 1 by omega, ite_false] at h
  have hpow : (-1 : ℚ) ^ (2 * k + 3) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hpow] at h
  have hdiv : bernoulliQ (2 * k + 3) / (Nat.factorial (2 * k + 3) : ℚ) = 0 := by linarith
  have hnz : (Nat.factorial (2 * k + 3) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact (div_eq_zero_iff.mp hdiv).resolve_right hnz

/-! ### Part 2: Bivariate Cauchy product and the Bernoulli generating-function identity -/

private def mul2 (P Q : ℕ → ℕ → ℚ) (a b : ℕ) : ℚ :=
  (Finset.range (a + 1)).sum fun i =>
    (Finset.range (b + 1)).sum fun j => P i j * Q (a - i) (b - j)

private lemma mul2_comm (P Q : ℕ → ℕ → ℚ) : mul2 P Q = mul2 Q P := by
  funext a b
  simp only [mul2]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.sub_sub_self hia, Nat.sub_sub_self hjb, mul_comm]

private lemma mul2_assoc (P Q R : ℕ → ℕ → ℚ) : mul2 (mul2 P Q) R = mul2 P (mul2 Q R) := by
  funext a b
  -- Use univariate associativity twice: once in a, once in b
  have hinner : ∀ (f : ℕ → ℕ → ℚ),
      (Finset.range (a + 1)).sum (fun i =>
        (Finset.range (b + 1)).sum (fun j =>
          ((Finset.range (i + 1)).sum (fun i1 =>
            (Finset.range (j + 1)).sum (fun j1 => P i1 j1 * Q (i - i1) (j - j1)))) *
          f (a - i) (b - j))) =
      (Finset.range (a + 1)).sum (fun i1 =>
        (Finset.range (b + 1)).sum (fun j1 =>
          P i1 j1 *
          (Finset.range (a - i1 + 1)).sum (fun i2 =>
            (Finset.range (b - j1 + 1)).sum (fun j2 =>
              Q i2 j2 * f (a - i1 - i2) (b - j1 - j2))))) := by
    intro f
    -- First reindex in i using mul1_assoc_clean for fixed outer j-sums
    have hstep1 :
        (Finset.range (a + 1)).sum (fun i =>
          (Finset.range (i + 1)).sum (fun i1 =>
            (Finset.range (b + 1)).sum (fun j =>
              (Finset.range (j + 1)).sum (fun j1 => P i1 j1 * Q (i - i1) (j - j1)) *
              f (a - i) (b - j)))) =
        (Finset.range (a + 1)).sum (fun i =>
          (Finset.range (b + 1)).sum (fun j =>
            ((Finset.range (i + 1)).sum (fun i1 =>
              (Finset.range (j + 1)).sum (fun j1 => P i1 j1 * Q (i - i1) (j - j1)))) *
            f (a - i) (b - j))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
    rw [← hstep1]
    have hstep2 : ∀ i i1,
        (Finset.range (b + 1)).sum (fun j =>
          (Finset.range (j + 1)).sum (fun j1 => P i1 j1 * Q (i - i1) (j - j1)) *
          f (a - i) (b - j)) =
        (Finset.range (b + 1)).sum (fun j1 =>
          P i1 j1 *
          (Finset.range (b - j1 + 1)).sum (fun j2 => Q (i - i1) j2 * f (a - i) (b - j1 - j2))) := by
      intro i i1
      exact mul1_assoc_clean b (P i1) (Q (i - i1)) (f (a - i))
    simp_rw [hstep2]
    rw [Finset.sum_comm]
    -- Now swap j1 outside, then apply mul1_assoc_clean in i
    have hswap :
        (Finset.range (a + 1)).sum (fun i =>
          (Finset.range (i + 1)).sum (fun i1 =>
            (Finset.range (b + 1)).sum (fun j1 =>
              P i1 j1 * (Finset.range (b - j1 + 1)).sum (fun j2 =>
                Q (i - i1) j2 * f (a - i) (b - j1 - j2))))) =
        (Finset.range (b + 1)).sum (fun j1 =>
          (Finset.range (a + 1)).sum (fun i =>
            (Finset.range (i + 1)).sum (fun i1 =>
              P i1 j1 * (Finset.range (b - j1 + 1)).sum (fun j2 =>
                Q (i - i1) j2 * f (a - i) (b - j1 - j2))))) := by
      trans (Finset.range (a + 1)).sum (fun i =>
        (Finset.range (b + 1)).sum (fun j1 =>
          (Finset.range (i + 1)).sum (fun i1 =>
            P i1 j1 * (Finset.range (b - j1 + 1)).sum (fun j2 =>
              Q (i - i1) j2 * f (a - i) (b - j1 - j2)))))
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    -- Pull j2 outside in the inner sum and apply mul1_assoc_clean in a
    have hpull :
        (Finset.range (a + 1)).sum (fun i =>
          (Finset.range (i + 1)).sum (fun i1 =>
            P i1 j1 * (Finset.range (b - j1 + 1)).sum (fun j2 =>
              Q (i - i1) j2 * f (a - i) (b - j1 - j2)))) =
        (Finset.range (b - j1 + 1)).sum (fun j2 =>
          (Finset.range (a + 1)).sum (fun i =>
            (Finset.range (i + 1)).sum (fun i1 =>
              P i1 j1 * Q (i - i1) j2) * f (a - i) (b - j1 - j2))) := by
      trans (Finset.range (a + 1)).sum (fun i =>
        (Finset.range (b - j1 + 1)).sum (fun j2 =>
          (Finset.range (i + 1)).sum (fun i1 =>
            P i1 j1 * Q (i - i1) j2) * f (a - i) (b - j1 - j2)))
      · refine Finset.sum_congr rfl fun i _ => ?_
        trans (Finset.range (i + 1)).sum (fun i1 =>
          (Finset.range (b - j1 + 1)).sum (fun j2 =>
            P i1 j1 * Q (i - i1) j2 * f (a - i) (b - j1 - j2)))
        · refine Finset.sum_congr rfl fun i1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j2 _ => (mul_assoc _ _ _).symm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j2 _ => (Finset.sum_mul _ _ _).symm
      · exact Finset.sum_comm
    rw [hpull]
    have happ : ∀ j2,
        (Finset.range (a + 1)).sum (fun i =>
          (Finset.range (i + 1)).sum (fun i1 => P i1 j1 * Q (i - i1) j2) *
          f (a - i) (b - j1 - j2)) =
        (Finset.range (a + 1)).sum (fun i1 =>
          P i1 j1 * (Finset.range (a - i1 + 1)).sum (fun i2 =>
            Q i2 j2 * f (a - i1 - i2) (b - j1 - j2))) := fun j2 =>
      mul1_assoc_clean a (fun i1 => P i1 j1) (fun i2 => Q i2 j2) (fun i3 => f i3 (b - j1 - j2))
    simp_rw [happ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
  exact hinner R

private lemma mul2_add_right (P Q R : ℕ → ℕ → ℚ) :
    mul2 P (Q + R) = mul2 P Q + mul2 P R := by
  funext a b
  simp only [mul2, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma mul2_add_left (P Q R : ℕ → ℕ → ℚ) :
    mul2 (P + Q) R = mul2 P R + mul2 Q R := by
  rw [mul2_comm, mul2_add_right, mul2_comm R P, mul2_comm R Q]

private lemma mul2_sub_right (P Q R : ℕ → ℕ → ℚ) :
    mul2 P (Q - R) = mul2 P Q - mul2 P R := by
  funext a b
  simp only [mul2, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma mul2_sub_left (P Q R : ℕ → ℕ → ℚ) :
    mul2 (P - Q) R = mul2 P R - mul2 Q R := by
  rw [mul2_comm, mul2_sub_right, mul2_comm R P, mul2_comm R Q]

private lemma mul2_smul_left (c : ℚ) (P Q : ℕ → ℕ → ℚ) :
    mul2 (c • P) Q = c • mul2 P Q := by
  funext a b
  simp only [mul2, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma mul2_smul_right (c : ℚ) (P Q : ℕ → ℕ → ℚ) :
    mul2 P (c • Q) = c • mul2 P Q := by
  rw [mul2_comm, mul2_smul_left, mul2_comm]

private lemma mul2_cancel (P Q : ℕ → ℕ → ℚ) (hP0 : P 0 0 ≠ 0) (hPQ : mul2 P Q = 0) :
    Q = 0 := by
  have hall : ∀ s a b, a + b = s → Q a b = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b hab
      have h0 : mul2 P Q a b = 0 := congrFun (congrFun hPQ a) b
      simp only [mul2] at h0
      rw [Finset.sum_range_succ'] at h0
      have hrest1 :
          (Finset.range a).sum (fun i =>
            (Finset.range (b + 1)).sum (fun j => P (i + 1) j * Q (a - (i + 1)) (b - j))) = 0 := by
        refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
        have hia : i < a := Finset.mem_range.mp hi
        rw [ih (a - (i + 1) + (b - j)) (by omega) _ _ rfl, mul_zero]
      rw [hrest1, zero_add, Nat.sub_zero, Finset.sum_range_succ'] at h0
      have hrest2 :
          (Finset.range b).sum (fun j => P 0 (j + 1) * Q a (b - (j + 1))) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjb : j < b := Finset.mem_range.mp hj
        rw [ih (a + (b - (j + 1))) (by omega) _ _ rfl, mul_zero]
      rw [hrest2, zero_add, Nat.sub_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left hP0
  funext a b
  exact hall (a + b) a b rfl

private def one2 (a b : ℕ) : ℚ := if a = 0 ∧ b = 0 then 1 else 0
private def U2 (a b : ℕ) : ℚ := if a = 1 ∧ b = 0 then 1 else 0
private def V2 (a b : ℕ) : ℚ := if a = 0 ∧ b = 1 then 1 else 0
private def liftU (f : ℕ → ℚ) (a b : ℕ) : ℚ := if b = 0 then f a else 0
private def liftV (f : ℕ → ℚ) (a b : ℕ) : ℚ := if a = 0 then f b else 0
private def liftUV (f : ℕ → ℚ) (a b : ℕ) : ℚ := ((Nat.choose (a + b) a : ℚ)) * f (a + b)

private lemma mul2_one2_right (P : ℕ → ℕ → ℚ) : mul2 P one2 = P := by
  funext a b
  simp only [mul2, one2]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j hj hne
      have hlt : j < b := by have := Finset.mem_range.mp hj; omega
      simp [show b - j ≠ 0 by omega]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro i hi hne
    have hlt : i < a := by have := Finset.mem_range.mp hi; omega
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [show a - i ≠ 0 by omega]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma mul2_liftU (f g : ℕ → ℚ) : mul2 (liftU f) (liftU g) = liftU (mul1 f g) := by
  funext a b
  simp only [mul2, liftU, mul1]
  cases b with
  | zero => simp
  | succ b' =>
    simp only [Nat.succ_ne_zero, ite_false]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · simp

private lemma mul2_liftV (f g : ℕ → ℚ) : mul2 (liftV f) (liftV g) = liftV (mul1 f g) := by
  funext a b
  simp only [mul2, liftV, mul1]
  cases a with
  | zero => simp
  | succ a' =>
    simp only [Nat.succ_ne_zero, ite_false]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h1 h2
    · omega
    · simp
    · simp
    · simp

private lemma mul2_liftUV (f g : ℕ → ℚ) : mul2 (liftUV f) (liftUV g) = liftUV (mul1 f g) := by
  funext a b
  simp only [mul2, liftUV, mul1]
  have hre :
      (Finset.range (a + 1)).sum (fun i =>
        (Finset.range (b + 1)).sum (fun j =>
          (Nat.choose (i + j) i : ℚ) * f (i + j) *
            ((Nat.choose (a - i + (b - j)) (a - i) : ℚ) * g (a - i + (b - j))))) =
      (Finset.range (a + b + 1)).sum (fun k =>
        f k * g (a + b - k) *
          (Finset.range (k + 1)).sum (fun i =>
            if i ≤ a ∧ k - i ≤ b then
              (Nat.choose k i : ℚ) * (Nat.choose (a + b - k) (a - i) : ℚ)
            else 0)) := by
    rw [Finset.sum_comm]
    trans (Finset.range (a + 1)).sum (fun i =>
      (Finset.range (b + 1)).sum (fun j =>
        (Finset.range (a + b + 1)).sum (fun k =>
          if i + j = k then
            (Nat.choose k i : ℚ) * f k * ((Nat.choose (a + b - k) (a - i) : ℚ) * g (a + b - k))
          else 0)))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Finset.sum_eq_single (i + j)]
      · simp [show a - i + (b - j) = a + b - (i + j) by omega]
      · intro k _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · trans (Finset.range (a + b + 1)).sum (fun k =>
        (Finset.range (a + 1)).sum (fun i =>
          (Finset.range (b + 1)).sum (fun j =>
            if i + j = k then
              (Nat.choose k i : ℚ) * f k * ((Nat.choose (a + b - k) (a - i) : ℚ) * g (a + b - k))
            else 0)))
      · trans (Finset.range (a + 1)).sum (fun i =>
          (Finset.range (a + b + 1)).sum (fun k =>
            (Finset.range (b + 1)).sum (fun j =>
              if i + j = k then
                (Nat.choose k i : ℚ) * f k * ((Nat.choose (a + b - k) (a - i) : ℚ) * g (a + b - k))
              else 0)))
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkab : k ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Finset.mul_sum]
        have hinner :
            (Finset.range (a + 1)).sum (fun i =>
              (Finset.range (b + 1)).sum (fun j =>
                if i + j = k then
                  (Nat.choose k i : ℚ) * f k * ((Nat.choose (a + b - k) (a - i) : ℚ) * g (a + b - k))
                else 0)) =
            (Finset.range (a + 1)).sum (fun i =>
              if i ≤ k ∧ k - i ≤ b then
                (Nat.choose k i : ℚ) * f k * ((Nat.choose (a + b - k) (a - i) : ℚ) * g (a + b - k))
              else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hcond : i ≤ k ∧ k - i ≤ b
          · rw [if_pos hcond, Finset.sum_eq_single (k - i)]
            · simp [show i + (k - i) = k by omega]
            · intro j _ hne; simp [show i + j ≠ k by omega]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          · rw [if_neg hcond]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp [show i + j ≠ k by omega]
        rw [hinner]
        trans (Finset.range (a + b + 1)).sum (fun i =>
          if i ≤ a ∧ i ≤ k ∧ k - i ≤ b then
            f k * g (a + b - k) * ((Nat.choose k i : ℚ) * (Nat.choose (a + b - k) (a - i) : ℚ))
          else 0)
        · trans (Finset.range (a + 1)).sum (fun i =>
            if i ≤ a ∧ i ≤ k ∧ k - i ≤ b then
              f k * g (a + b - k) * ((Nat.choose k i : ℚ) * (Nat.choose (a + b - k) (a - i) : ℚ))
            else 0)
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp only [hia, true_and]
            split_ifs <;> ring
          · refine Finset.sum_subset (Finset.range_mono (by omega : a + 1 ≤ a + b + 1)) fun i _ hi => ?_
            have : ¬ i ≤ a := by rw [Finset.mem_range] at hi; omega
            simp [this]
        · symm
          trans (Finset.range (k + 1)).sum (fun i =>
            if i ≤ a ∧ i ≤ k ∧ k - i ≤ b then
              f k * g (a + b - k) * ((Nat.choose k i : ℚ) * (Nat.choose (a + b - k) (a - i) : ℚ))
            else 0)
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            by_cases h1 : i ≤ a ∧ k - i ≤ b
            · rw [if_pos h1, if_pos ⟨h1.1, hik, h1.2⟩]
            · rw [if_neg h1, mul_zero, if_neg (fun h => h1 ⟨h.1, h.2.2⟩)]
          · refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ a + b + 1)) fun i _ hi => ?_
            have : ¬ i ≤ k := by rw [Finset.mem_range] at hi; omega
            simp [this]
  rw [hre, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkab : k ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hvand :
      (Finset.range (k + 1)).sum (fun i =>
        if i ≤ a ∧ k - i ≤ b then
          (Nat.choose k i : ℚ) * (Nat.choose (a + b - k) (a - i) : ℚ)
        else 0) = (Nat.choose (a + b) a : ℚ) := by
    have hnat := Nat.add_choose_eq k (a + b - k) a
    rw [Nat.add_sub_cancel' hkab] at hnat
    have hq : (Nat.choose (a + b) a : ℚ) =
        ((Finset.antidiagonal a).sum fun p => Nat.choose k p.1 * Nat.choose (a + b - k) p.2 : ℕ) := by
      exact_mod_cast hnat
    rw [hq, Nat.cast_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => ((Nat.choose k x * Nat.choose (a + b - k) y : ℕ) : ℚ))]
    trans (Finset.range (a + b + 1)).sum (fun i =>
      if i ≤ a ∧ i ≤ k then
        (Nat.choose k i : ℚ) * (Nat.choose (a + b - k) (a - i) : ℚ)
      else 0)
    · trans (Finset.range (k + 1)).sum (fun i =>
        if i ≤ a ∧ i ≤ k then
          (Nat.choose k i : ℚ) * (Nat.choose (a + b - k) (a - i) : ℚ)
        else 0)
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hia : i ≤ a
        · by_cases hkb : k - i ≤ b
          · simp [hia, hik, hkb]
          · have hgt : a + b - k < a - i := by omega
            simp [hia, hik, hkb, Nat.choose_eq_zero_of_lt hgt]
        · simp [hia]
      · refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ a + b + 1)) fun i _ hi => ?_
        have : ¬ i ≤ k := by rw [Finset.mem_range] at hi; omega
        simp [this]
    · symm
      trans (Finset.range (a + 1)).sum (fun i =>
        if i ≤ a ∧ i ≤ k then
          (Nat.choose k i : ℚ) * (Nat.choose (a + b - k) (a - i) : ℚ)
        else 0)
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hik : i ≤ k
        · simp [hia, hik, Nat.cast_mul]
        · have hgt : k < i := by omega
          simp [hia, hik, Nat.choose_eq_zero_of_lt hgt]
      · refine Finset.sum_subset (Finset.range_mono (by omega : a + 1 ≤ a + b + 1)) fun i _ hi => ?_
        have : ¬ i ≤ a := by rw [Finset.mem_range] at hi; omega
        simp [this]
  rw [hvand]
  ring

private lemma mul2_expU_expV : mul2 (liftU exp1) (liftV exp1) = liftUV exp1 := by
  funext a b
  simp only [mul2, liftU, liftV, liftUV, exp1]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_self, Nat.sub_zero, ite_true]
      have hchQ : (Nat.choose (a + b) a : ℚ) * (Nat.factorial a : ℚ) * (Nat.factorial b : ℚ) =
          (Nat.factorial (a + b) : ℚ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
        rw [Nat.add_sub_cancel_left] at h
        exact_mod_cast h
      have ha_nz : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hb_nz : (Nat.factorial b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hab_nz : (Nat.factorial (a + b) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [ha_nz, hb_nz, hab_nz]
      rw [← hchQ]
      ring
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro i hi hne
    have hlt : i < a := by have := Finset.mem_range.mp hi; omega
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [show a - i ≠ 0 by omega]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma mul2_U2_phiU : mul2 U2 (liftU phi1) = liftU exp1 - one2 := by
  funext a b
  simp only [mul2, U2, liftU, phi1, exp1, one2, Pi.sub_apply]
  cases a with
  | zero =>
    cases b with
    | zero => simp
    | succ b' => simp
  | succ a' =>
    have h1 : 1 ∈ Finset.range (a' + 2) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 1]
    · rw [Finset.sum_eq_single 0]
      · cases b with
        | zero => simp
        | succ b' => simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro i _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hne]
    · intro h; exact absurd h1 h

private lemma mul2_V2_phiV : mul2 V2 (liftV phi1) = liftV exp1 - one2 := by
  funext a b
  simp only [mul2, V2, liftV, phi1, exp1, one2, Pi.sub_apply]
  cases b with
  | zero =>
    cases a with
    | zero => simp
    | succ a' =>
      simp only [Nat.succ_ne_zero, ite_false, false_and, sub_zero]
      refine Finset.sum_eq_zero fun i _ => by simp
  | succ b' =>
    rw [Finset.sum_eq_single 0]
    · have h1 : 1 ∈ Finset.range (b' + 2) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 1]
      · cases a with
        | zero => simp
        | succ a' => simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd h1 h
    · intro i _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hne]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma mul2_UV_phiUV : mul2 (U2 + V2) (liftUV phi1) = liftUV exp1 - one2 := by
  funext a b
  rw [mul2_add_left]
  simp only [mul2, U2, V2, liftUV, phi1, exp1, one2, Pi.add_apply, Pi.sub_apply]
  have hU :
      (Finset.range (a + 1)).sum (fun i =>
        (Finset.range (b + 1)).sum (fun j =>
          (if i = 1 ∧ j = 0 then (1 : ℚ) else 0) *
            ((Nat.choose (a - i + (b - j)) (a - i) : ℚ) * (Nat.factorial (a - i + (b - j) + 1) : ℚ)⁻¹))) =
      if a = 0 then 0 else
        (Nat.choose (a - 1 + b) (a - 1) : ℚ) * (Nat.factorial (a + b) : ℚ)⁻¹ := by
    cases a with
    | zero => simp
    | succ a' =>
      have h1 : 1 ∈ Finset.range (a' + 2) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 1]
      · rw [Finset.sum_eq_single 0]
        · simp [show a' + b + 1 = a' + 1 + b by omega]
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · intro i _ hne
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hne]
      · intro h; exact absurd h1 h
  have hV :
      (Finset.range (a + 1)).sum (fun i =>
        (Finset.range (b + 1)).sum (fun j =>
          (if i = 0 ∧ j = 1 then (1 : ℚ) else 0) *
            ((Nat.choose (a - i + (b - j)) (a - i) : ℚ) * (Nat.factorial (a - i + (b - j) + 1) : ℚ)⁻¹))) =
      if b = 0 then 0 else
        (Nat.choose (a + (b - 1)) a : ℚ) * (Nat.factorial (a + b) : ℚ)⁻¹ := by
    cases b with
    | zero => simp
    | succ b' =>
      rw [Finset.sum_eq_single 0]
      · have h1 : 1 ∈ Finset.range (b' + 2) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single 1]
        · simp [add_assoc]
        · intro j _ hne; simp [hne]
        · intro h; exact absurd h1 h
      · intro i _ hne
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hU, hV]
  cases a with
  | zero =>
    cases b with
    | zero => simp
    | succ b' => simp
  | succ a' =>
    cases b with
    | zero => simp
    | succ b' =>
      simp only [Nat.succ_ne_zero, ite_false, and_self, Nat.add_sub_cancel, sub_zero]
      have hpas : Nat.choose (a' + (b' + 1)) a' + Nat.choose (a' + 1 + b') (a' + 1) =
          Nat.choose (a' + 1 + (b' + 1)) (a' + 1) := by
        rw [show a' + (b' + 1) = a' + b' + 1 by omega,
          show a' + 1 + b' = a' + b' + 1 by omega,
          show a' + 1 + (b' + 1) = (a' + b' + 1) + 1 by omega]
        exact (Nat.choose_succ_succ (a' + b' + 1) a').symm
      have hpasQ : (Nat.choose (a' + (b' + 1)) a' : ℚ) + (Nat.choose (a' + 1 + b') (a' + 1) : ℚ) =
          (Nat.choose (a' + 1 + (b' + 1)) (a' + 1) : ℚ) := by exact_mod_cast hpas
      rw [← add_mul, hpasQ]

private lemma bernoulli_bivar_identity :
    mul2 (liftUV g1) (mul2 V2 (liftU g1) + mul2 U2 (liftV g1)) -
      mul2 (U2 + V2) (mul2 (liftU g1) (liftV g1)) =
      ((1 / 4 : ℚ)) • mul2 U2 (mul2 V2 (U2 + V2)) := by
  let gU := liftU g1
  let gV := liftV g1
  let gUV := liftUV g1
  let eU := liftU exp1
  let eV := liftV exp1
  let eUV := liftUV exp1
  let pU := liftU phi1
  let pV := liftV phi1
  let pUV := liftUV phi1
  have h2U : (2 : ℚ) • mul2 pU gU = eU + one2 := by
    rw [mul2_liftU]
    funext a b
    simp only [eU, liftU, one2, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    cases b with
    | zero =>
      simp only [ite_true, and_true]
      simpa [one1] using mul1_phi1_g1 a
    | succ b' => simp
  have h2V : (2 : ℚ) • mul2 pV gV = eV + one2 := by
    rw [mul2_liftV]
    funext a b
    simp only [eV, liftV, one2, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    cases a with
    | zero =>
      simp only [ite_true, true_and]
      simpa [one1] using mul1_phi1_g1 b
    | succ a' => simp
  have h2UV : (2 : ℚ) • mul2 pUV gUV = eUV + one2 := by
    rw [mul2_liftUV]
    funext a b
    simp only [eUV, liftUV, one2, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have h := mul1_phi1_g1 (a + b)
    cases a with
    | zero =>
      cases b with
      | zero => simp only [Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul,
          ite_true, and_self]; simpa [one1] using h
      | succ b' =>
        simp only [Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul,
          Nat.succ_ne_zero, and_false, ite_false, add_zero]
        simpa [one1] using h
    | succ a' =>
      simp only [Nat.succ_ne_zero, false_and, ite_false, add_zero]
      have h1 : 2 * ((Nat.choose (a' + 1 + b) (a' + 1) : ℚ) * mul1 phi1 g1 (a' + 1 + b)) =
          (Nat.choose (a' + 1 + b) (a' + 1) : ℚ) * (2 * mul1 phi1 g1 (a' + 1 + b)) := by ring
      rw [h1, h]
      simp [one1]
  -- Define D := LHS - RHS, show 4 • (pUV * pU * pV * D) = 0, then cancel!
  let D := mul2 gUV (mul2 V2 gU + mul2 U2 gV) - mul2 (U2 + V2) (mul2 gU gV) -
      ((1 / 4 : ℚ)) • mul2 U2 (mul2 V2 (U2 + V2))
  suffices hD : D = 0 by
    exact sub_eq_zero.mp hD
  have hzero : (4 : ℚ) • mul2 pUV (mul2 pU (mul2 pV D)) = 0 := by
    -- Expand using mul2_sub_right, mul2_add_right, mul2_smul_right, and substitute
    -- 2•(pU*gU) = eU+1, 2•(pV*gV) = eV+1, 2•(pUV*gUV) = eUV+1,
    -- U2*pU = eU-1, V2*pV = eV-1, (U2+V2)*pUV = eUV-1, eU*eV = eUV!
    have hT1 : (4 : ℚ) • mul2 pUV (mul2 pU (mul2 pV (mul2 gUV (mul2 V2 gU)))) =
        mul2 (eUV + one2) (mul2 (eU + one2) (eV - one2)) := by
      have hre : mul2 pUV (mul2 pU (mul2 pV (mul2 gUV (mul2 V2 gU)))) =
          mul2 (mul2 pUV gUV) (mul2 (mul2 pU gU) (mul2 V2 pV)) := by
        calc mul2 pUV (mul2 pU (mul2 pV (mul2 gUV (mul2 V2 gU))))
            = mul2 pUV (mul2 pU (mul2 gUV (mul2 pV (mul2 V2 gU)))) := by
              rw [← mul2_assoc pV gUV, mul2_comm pV gUV, mul2_assoc]
          _ = mul2 pUV (mul2 gUV (mul2 pU (mul2 pV (mul2 V2 gU)))) := by
              rw [← mul2_assoc pU gUV, mul2_comm pU gUV, mul2_assoc]
          _ = mul2 (mul2 pUV gUV) (mul2 pU (mul2 pV (mul2 V2 gU))) := (mul2_assoc _ _ _).symm
          _ = mul2 (mul2 pUV gUV) (mul2 pU (mul2 gU (mul2 V2 pV))) := by
              rw [mul2_comm V2 gU, ← mul2_assoc pV gU V2, mul2_comm pV gU,
                mul2_assoc gU pV V2, mul2_comm pV V2]
          _ = mul2 (mul2 pUV gUV) (mul2 (mul2 pU gU) (mul2 V2 pV)) := by
              rw [mul2_assoc pU gU]
      rw [hre, mul2_V2_phiV,
        show (4 : ℚ) = 2 * 2 by norm_num, mul_smul, ← mul2_smul_left, h2UV,
        ← mul2_smul_right, ← mul2_smul_left, h2U]
    have hT2 : (4 : ℚ) • mul2 pUV (mul2 pU (mul2 pV (mul2 gUV (mul2 U2 gV)))) =
        mul2 (eUV + one2) (mul2 (eV + one2) (eU - one2)) := by
      have hre : mul2 pUV (mul2 pU (mul2 pV (mul2 gUV (mul2 U2 gV)))) =
          mul2 (mul2 pUV gUV) (mul2 (mul2 pV gV) (mul2 U2 pU)) := by
        calc mul2 pUV (mul2 pU (mul2 pV (mul2 gUV (mul2 U2 gV))))
            = mul2 pUV (mul2 pU (mul2 gUV (mul2 pV (mul2 U2 gV)))) := by
              rw [← mul2_assoc pV gUV, mul2_comm pV gUV, mul2_assoc]
          _ = mul2 pUV (mul2 gUV (mul2 pU (mul2 pV (mul2 U2 gV)))) := by
              rw [← mul2_assoc pU gUV, mul2_comm pU gUV, mul2_assoc]
          _ = mul2 (mul2 pUV gUV) (mul2 pU (mul2 pV (mul2 U2 gV))) := (mul2_assoc _ _ _).symm
          _ = mul2 (mul2 pUV gUV) (mul2 pU (mul2 U2 (mul2 pV gV))) := by
              rw [← mul2_assoc pV U2 gV, mul2_comm pV U2, mul2_assoc U2 pV gV]
          _ = mul2 (mul2 pUV gUV) (mul2 (mul2 pV gV) (mul2 U2 pU)) := by
              rw [← mul2_assoc pU U2, mul2_comm pU U2, mul2_comm (mul2 U2 pU)]
      rw [hre, mul2_U2_phiU,
        show (4 : ℚ) = 2 * 2 by norm_num, mul_smul, ← mul2_smul_left, h2UV,
        ← mul2_smul_right, ← mul2_smul_left, h2V]
    have hT3 : (4 : ℚ) • mul2 pUV (mul2 pU (mul2 pV (mul2 (U2 + V2) (mul2 gU gV)))) =
        mul2 (eUV - one2) (mul2 (eU + one2) (eV + one2)) := by
      have hre : mul2 pUV (mul2 pU (mul2 pV (mul2 (U2 + V2) (mul2 gU gV)))) =
          mul2 (mul2 (U2 + V2) pUV) (mul2 (mul2 pU gU) (mul2 pV gV)) := by
        calc mul2 pUV (mul2 pU (mul2 pV (mul2 (U2 + V2) (mul2 gU gV))))
            = mul2 pUV (mul2 pU (mul2 (U2 + V2) (mul2 pV (mul2 gU gV)))) := by
              rw [← mul2_assoc pV (U2 + V2), mul2_comm pV (U2 + V2), mul2_assoc]
          _ = mul2 pUV (mul2 (U2 + V2) (mul2 pU (mul2 pV (mul2 gU gV)))) := by
              rw [← mul2_assoc pU (U2 + V2), mul2_comm pU (U2 + V2), mul2_assoc]
          _ = mul2 (mul2 (U2 + V2) pUV) (mul2 pU (mul2 pV (mul2 gU gV))) := by
              rw [← mul2_assoc, mul2_comm pUV (U2 + V2)]
          _ = mul2 (mul2 (U2 + V2) pUV) (mul2 (mul2 pU gU) (mul2 pV gV)) := by
              rw [← mul2_assoc pV gU gV, mul2_comm pV gU, mul2_assoc gU pV gV,
                ← mul2_assoc pU gU]
      rw [hre, mul2_UV_phiUV,
        show (4 : ℚ) = 2 * 2 by norm_num, mul_smul, ← mul2_smul_right, ← mul2_smul_right,
        ← mul2_smul_left, h2U, ← mul2_smul_right, h2V]
    have hT4 : (4 : ℚ) • mul2 pUV (mul2 pU (mul2 pV (((1 / 4 : ℚ)) • mul2 U2 (mul2 V2 (U2 + V2))))) =
        mul2 (eUV - one2) (mul2 (eU - one2) (eV - one2)) := by
      rw [mul2_smul_right, mul2_smul_right, mul2_smul_right, smul_smul,
        show (4 : ℚ) * (1 / 4) = 1 by norm_num, one_smul]
      have hre : mul2 pUV (mul2 pU (mul2 pV (mul2 U2 (mul2 V2 (U2 + V2))))) =
          mul2 (mul2 (U2 + V2) pUV) (mul2 (mul2 U2 pU) (mul2 V2 pV)) := by
        calc mul2 pUV (mul2 pU (mul2 pV (mul2 U2 (mul2 V2 (U2 + V2)))))
            = mul2 pUV (mul2 pU (mul2 U2 (mul2 pV (mul2 V2 (U2 + V2))))) := by
              rw [← mul2_assoc pV U2, mul2_comm pV U2, mul2_assoc]
          _ = mul2 pUV (mul2 (mul2 U2 pU) (mul2 (mul2 V2 pV) (U2 + V2))) := by
              rw [← mul2_assoc pU U2, mul2_comm pU U2, ← mul2_assoc pV V2, mul2_comm pV V2]
          _ = mul2 (mul2 (U2 + V2) pUV) (mul2 (mul2 U2 pU) (mul2 V2 pV)) := by
              rw [mul2_comm (mul2 V2 pV) (U2 + V2), ← mul2_assoc (mul2 U2 pU),
                mul2_comm (mul2 U2 pU) (U2 + V2), mul2_assoc (U2 + V2) (mul2 U2 pU),
                ← mul2_assoc pUV (U2 + V2), mul2_comm pUV (U2 + V2)]
      rw [hre, mul2_UV_phiUV, mul2_U2_phiU, mul2_V2_phiV]
    -- Expand D and combine T1 + T2 - T3 - T4
    dsimp only [D]
    have hlin : ∀ A B C,
        (4 : ℚ) • mul2 pUV (mul2 pU (mul2 pV (A - B - C))) =
        (4 : ℚ) • mul2 pUV (mul2 pU (mul2 pV A)) - (4 : ℚ) • mul2 pUV (mul2 pU (mul2 pV B)) -
        (4 : ℚ) • mul2 pUV (mul2 pU (mul2 pV C)) := fun A B C => by
      simp only [mul2_sub_right, smul_sub]
    rw [hlin, mul2_add_right gUV, mul2_add_right pV, mul2_add_right pU, mul2_add_right pUV,
      smul_add, hT1, hT2, hT3, hT4]
    -- Now prove (eUV+1)(eU+1)(eV-1) + (eUV+1)(eV+1)(eU-1) - (eUV-1)(eU+1)(eV+1) - (eUV-1)(eU-1)(eV-1) = 0
    -- Using eU * eV = eUV!
    have hE : mul2 eU eV = eUV := mul2_expU_expV
    have hE2 : mul2 eV eU = eUV := by rw [mul2_comm, hE]
    have h1 : ∀ P, mul2 one2 P = P := fun P => by rw [mul2_comm, mul2_one2_right]
    -- Expand all 4 products into eUV*eUV, eUV, eU, eV, one2
    have expand1 : mul2 (eUV + one2) (mul2 (eU + one2) (eV - one2)) =
        mul2 eUV eUV - mul2 eUV eU + mul2 eUV eV - eUV + eUV - eU + eV - one2 := by
      simp only [mul2_add_left, mul2_add_right, mul2_sub_right,
        hE, h1, mul2_one2_right]
      abel
    have expand2 : mul2 (eUV + one2) (mul2 (eV + one2) (eU - one2)) =
        mul2 eUV eUV - mul2 eUV eV + mul2 eUV eU - eUV + eUV - eV + eU - one2 := by
      simp only [mul2_add_left, mul2_add_right, mul2_sub_right,
        hE2, h1, mul2_one2_right]
      abel
    have expand3 : mul2 (eUV - one2) (mul2 (eU + one2) (eV + one2)) =
        mul2 eUV eUV + mul2 eUV eU + mul2 eUV eV + eUV - eUV - eU - eV - one2 := by
      simp only [mul2_add_left, mul2_add_right, mul2_sub_left,
        hE, h1, mul2_one2_right]
      abel
    have expand4 : mul2 (eUV - one2) (mul2 (eU - one2) (eV - one2)) =
        mul2 eUV eUV - mul2 eUV eU - mul2 eUV eV + eUV - eUV + eU + eV - one2 := by
      simp only [mul2_sub_left, mul2_sub_right,
        hE, h1, mul2_one2_right]
      abel
    rw [expand1, expand2, expand3, expand4]
    abel
  have h1 : mul2 pUV (mul2 pU (mul2 pV D)) = 0 := by
    funext a b
    have h := congrFun (congrFun hzero a) b
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h ⊢
    linarith
  have h2 := mul2_cancel pUV _ (by simp [pUV, liftUV, phi1]) h1
  have h3 := mul2_cancel pU _ (by simp [pU, liftU, phi1]) h2
  exact mul2_cancel pV _ (by simp [pV, liftV, phi1]) h3

/-! ### Part 3: Extracting the exact binomial cancellation coefficient -/

private lemma hockey_stick_nat (i r : ℕ) (hir : i ≤ r) :
    (Finset.range (r + 1)).sum (fun j => if i ≤ j then Nat.choose j i else 0) =
      Nat.choose (r + 1) (i + 1) := by
  induction r with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    by_cases hle : i ≤ r
    · rw [ih hle, if_pos (by omega : i ≤ r + 1), add_comm, ← Nat.choose_succ_succ]
    · have hi : i = r + 1 := by omega
      subst hi
      have hprev : (Finset.range (r + 1)).sum
          (fun j => if r + 1 ≤ j then Nat.choose j (r + 1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have := Finset.mem_range.mp hj
        simp [show ¬ r + 1 ≤ j by omega]
      rw [hprev, zero_add, if_pos (le_refl _), Nat.choose_self, Nat.choose_self]

private lemma bernoulli_coeff_cancel (m a : ℕ) (hm : 1 ≤ m) (ha : a ≤ m) :
    (Finset.range (m + 1)).sum (fun k =>
      if k = 1 ∨ k = m then (0 : ℚ) else
        (Nat.factorial m : ℚ) * bernCoeff k * bernCoeff (m - k + 1) *
          ((if k ≤ a then (Nat.choose (m - k + 1) (a - k + 1) : ℚ) else 0) +
           (if k ≤ m - a then (Nat.choose (m - k + 1) (m - a - k + 1) : ℚ) else 0))) =
      if m = 1 then 1 / 4 else 0 := by
  -- Evaluate bernoulli_bivar_identity at (a + 1, m - a + 1)!
  have hbi := congrFun (congrFun bernoulli_bivar_identity (a + 1)) (m - a + 1)
  have hrhs : (((1 / 4 : ℚ)) • mul2 U2 (mul2 V2 (U2 + V2))) (a + 1) (m - a + 1) =
      if m = 1 then 1 / 4 else 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul2, U2, V2, Pi.add_apply]
    have h1a : 1 ∈ Finset.range (a + 2) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 1]
    · rw [Finset.sum_eq_single 0]
      · simp only [ite_true, and_self, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
        rw [Finset.sum_eq_single 0]
        · have h1b : 1 ∈ Finset.range (m - a + 2) := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single 1]
          · simp only [ite_true, and_self, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
            by_cases hm1 : m = 1
            · subst hm1
              have : a = 0 ∨ a = 1 := by omega
              rcases this with rfl | rfl <;> simp
            · simp only [hm1, ite_false]
              have hne1 : ¬ (a = 1 ∧ m - a = 0) := by omega
              have hne2 : ¬ (a = 0 ∧ m - a = 1) := by omega
              simp [hne1, hne2]
          · intro j _ hne; simp [hne]
          · intro h; exact absurd h1b h
        · intro i _ hne
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro i _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hne]
    · intro h; exact absurd h1a h
  -- Compute LHS of hbi at (a + 1, b + 1) where b = m - a
  set b := m - a
  have hab : a + b = m := by omega
  have hlhs :
      (mul2 (liftUV g1) (mul2 V2 (liftU g1) + mul2 U2 (liftV g1)) -
        mul2 (U2 + V2) (mul2 (liftU g1) (liftV g1))) (a + 1) (b + 1) =
      (Finset.range (a + 1)).sum (fun k =>
        g1 k * g1 (m - k + 1) * (Nat.choose (m - k + 1) (a - k + 1) : ℚ)) +
      (Finset.range (b + 1)).sum (fun k =>
        g1 k * g1 (m - k + 1) * (Nat.choose (m - k + 1) (b - k + 1) : ℚ)) := by
    rw [mul2_add_right]
    simp only [Pi.sub_apply, Pi.add_apply]
    -- Helper: mul2 V2 (liftU g1) i j = if j = 1 then g1 i else 0
    have hVgU : ∀ i j, mul2 V2 (liftU g1) i j = if j = 1 then g1 i else 0 := by
      intro i j
      simp only [mul2, V2, liftU]
      rw [Finset.sum_eq_single 0]
      · cases j with
        | zero => simp
        | succ j' =>
          have h1 : 1 ∈ Finset.range (j' + 2) := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single 1]
          · simp only [ite_true, and_self, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
            by_cases hj : j' = 0
            · subst hj; simp
            · simp [hj]
          · intro l _ hne; simp [hne]
          · intro h; exact absurd h1 h
      · intro l _ hne
        refine Finset.sum_eq_zero fun _ _ => ?_
        simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hUgV : ∀ i j, mul2 U2 (liftV g1) i j = if i = 1 then g1 j else 0 := by
      intro i j
      simp only [mul2, U2, liftV]
      cases i with
      | zero => simp
      | succ i' =>
        have h1 : 1 ∈ Finset.range (i' + 2) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single 1]
        · rw [Finset.sum_eq_single 0]
          · simp only [ite_true, and_self, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
            by_cases hi : i' = 0
            · subst hi; simp
            · simp [hi]
          · intro l _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · intro l _ hne
          refine Finset.sum_eq_zero fun _ _ => ?_
          simp [hne]
        · intro h; exact absurd h1 h
    have hgUgV : ∀ i j, mul2 (liftU g1) (liftV g1) i j = g1 i * g1 j := by
      intro i j
      simp only [mul2, liftU, liftV]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro l _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · intro l hl hne
        have hlt : l < i := by have := Finset.mem_range.mp hl; omega
        refine Finset.sum_eq_zero fun _ _ => ?_
        simp [show i - l ≠ 0 by omega]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hP1 : mul2 (liftUV g1) (mul2 V2 (liftU g1)) (a + 1) (b + 1) =
        (Finset.range (a + 1)).sum (fun k =>
          g1 k * g1 (m - k + 1) * (Nat.choose (m - k + 1) (a - k + 1) : ℚ)) +
        g1 (a + 1) * g1 b := by
      rw [mul2_comm]
      change (Finset.range (a + 2)).sum (fun k =>
        (Finset.range (b + 2)).sum (fun j =>
          mul2 V2 (liftU g1) k j * liftUV g1 (a + 1 - k) (b + 1 - j))) = _
      simp_rw [hVgU, liftUV]
      have h1b : 1 ∈ Finset.range (b + 2) := Finset.mem_range.mpr (by omega)
      have hstep :
          (Finset.range (a + 2)).sum (fun k =>
            (Finset.range (b + 2)).sum (fun j =>
              (if j = 1 then g1 k else 0) *
                ((Nat.choose (a + 1 - k + (b + 1 - j)) (a + 1 - k) : ℚ) *
                  g1 (a + 1 - k + (b + 1 - j))))) =
          (Finset.range (a + 2)).sum (fun k =>
            g1 k * ((Nat.choose (a + 1 - k + b) (a + 1 - k) : ℚ) * g1 (a + 1 - k + b))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single 1]
        · simp
        · intro j _ hne; simp [hne]
        · intro h; exact absurd h1b h
      rw [hstep, Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show a + 1 - k + b = m - k + 1 by omega, show a + 1 - k = a - k + 1 by omega]
      ring
    have hP2 : mul2 (liftUV g1) (mul2 U2 (liftV g1)) (a + 1) (b + 1) =
        (Finset.range (b + 1)).sum (fun k =>
          g1 k * g1 (m - k + 1) * (Nat.choose (m - k + 1) (b - k + 1) : ℚ)) +
        g1 a * g1 (b + 1) := by
      rw [mul2_comm]
      change (Finset.range (a + 2)).sum (fun i =>
        (Finset.range (b + 2)).sum (fun j =>
          mul2 U2 (liftV g1) i j * liftUV g1 (a + 1 - i) (b + 1 - j))) = _
      simp_rw [hUgV, liftUV]
      have h1a : 1 ∈ Finset.range (a + 2) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 1]
      · simp only [ite_true, Nat.add_sub_cancel]
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, Nat.add_zero, Nat.choose_self, Nat.cast_one, one_mul]
        have hcomm : g1 (b + 1) * g1 a = g1 a * g1 (b + 1) := mul_comm _ _
        rw [hcomm]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkb : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsym := Nat.choose_symm (by omega : b - k + 1 ≤ m - k + 1)
        rw [show m - k + 1 - (b - k + 1) = a by omega] at hsym
        rw [show a + (b + 1 - k) = m - k + 1 by omega, ← hsym]
        ring
      · intro i _ hne
        refine Finset.sum_eq_zero fun _ _ => ?_
        simp [hne]
      · intro h; exact absurd h1a h
    have hP3 : mul2 (U2 + V2) (mul2 (liftU g1) (liftV g1)) (a + 1) (b + 1) =
        g1 a * g1 (b + 1) + g1 (a + 1) * g1 b := by
      rw [mul2_add_left]
      change (Finset.range (a + 2)).sum (fun i =>
        (Finset.range (b + 2)).sum (fun j =>
          U2 i j * mul2 (liftU g1) (liftV g1) (a + 1 - i) (b + 1 - j))) +
        (Finset.range (a + 2)).sum (fun i =>
          (Finset.range (b + 2)).sum (fun j =>
            V2 i j * mul2 (liftU g1) (liftV g1) (a + 1 - i) (b + 1 - j))) = _
      simp_rw [U2, V2, hgUgV]
      have h1a : 1 ∈ Finset.range (a + 2) := Finset.mem_range.mpr (by omega)
      have h1b : 1 ∈ Finset.range (b + 2) := Finset.mem_range.mpr (by omega)
      have hA :
          (Finset.range (a + 2)).sum (fun i =>
            (Finset.range (b + 2)).sum (fun j =>
              (if i = 1 ∧ j = 0 then (1 : ℚ) else 0) * (g1 (a + 1 - i) * g1 (b + 1 - j)))) =
          g1 a * g1 (b + 1) := by
        rw [Finset.sum_eq_single 1]
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · intro i _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
        · intro h; exact absurd h1a h
      have hB :
          (Finset.range (a + 2)).sum (fun i =>
            (Finset.range (b + 2)).sum (fun j =>
              (if i = 0 ∧ j = 1 then (1 : ℚ) else 0) * (g1 (a + 1 - i) * g1 (b + 1 - j)))) =
          g1 (a + 1) * g1 b := by
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 1]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact absurd h1b h
        · intro i _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hA, hB]
    rw [hP1, hP2, hP3]
    ring
  rw [hlhs, hrhs] at hbi
  -- Notice g1 1 = 0, so the terms with k = 1 or k = m (where m - k + 1 = 1) are 0!
  have hg1_1 : g1 1 = 0 := by simp [g1, bernCoeff]
  have hclean :
      (Finset.range (m + 1)).sum (fun k =>
        if k = 1 ∨ k = m then (0 : ℚ) else
          bernCoeff k * bernCoeff (m - k + 1) *
            ((if k ≤ a then (Nat.choose (m - k + 1) (a - k + 1) : ℚ) else 0) +
             (if k ≤ b then (Nat.choose (m - k + 1) (b - k + 1) : ℚ) else 0))) =
      (Finset.range (a + 1)).sum (fun k =>
        g1 k * g1 (m - k + 1) * (Nat.choose (m - k + 1) (a - k + 1) : ℚ)) +
      (Finset.range (b + 1)).sum (fun k =>
        g1 k * g1 (m - k + 1) * (Nat.choose (m - k + 1) (b - k + 1) : ℚ)) := by
    have hdrop :
        (Finset.range (m + 1)).sum (fun k =>
          if k = 1 ∨ k = m then (0 : ℚ) else
            bernCoeff k * bernCoeff (m - k + 1) *
              ((if k ≤ a then (Nat.choose (m - k + 1) (a - k + 1) : ℚ) else 0) +
               (if k ≤ b then (Nat.choose (m - k + 1) (b - k + 1) : ℚ) else 0))) =
        (Finset.range (m + 1)).sum (fun k =>
          g1 k * g1 (m - k + 1) *
            ((if k ≤ a then (Nat.choose (m - k + 1) (a - k + 1) : ℚ) else 0) +
             (if k ≤ b then (Nat.choose (m - k + 1) (b - k + 1) : ℚ) else 0))) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = 1 ∨ k = m
      · rw [if_pos hk]
        rcases hk with rfl | rfl
        · simp [hg1_1]
        · simp [hg1_1]
      · rw [if_neg hk]; rfl
    rw [hdrop]
    have hsplit :
        (Finset.range (m + 1)).sum (fun k =>
          g1 k * g1 (m - k + 1) *
            ((if k ≤ a then (Nat.choose (m - k + 1) (a - k + 1) : ℚ) else 0) +
             (if k ≤ b then (Nat.choose (m - k + 1) (b - k + 1) : ℚ) else 0))) =
        (Finset.range (m + 1)).sum (fun k =>
          if k ≤ a then g1 k * g1 (m - k + 1) * (Nat.choose (m - k + 1) (a - k + 1) : ℚ) else 0) +
        (Finset.range (m + 1)).sum (fun k =>
          if k ≤ b then g1 k * g1 (m - k + 1) * (Nat.choose (m - k + 1) (b - k + 1) : ℚ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    congr 1
    · symm
      trans (Finset.range (a + 1)).sum (fun k =>
        if k ≤ a then g1 k * g1 (m - k + 1) * (Nat.choose (m - k + 1) (a - k + 1) : ℚ) else 0)
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hka : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [if_pos hka]
      · refine Finset.sum_subset (Finset.range_mono (by omega : a + 1 ≤ m + 1)) fun k _ hk => ?_
        have hka : ¬ k ≤ a := by rw [Finset.mem_range] at hk; omega
        rw [if_neg hka]
    · symm
      trans (Finset.range (b + 1)).sum (fun k =>
        if k ≤ b then g1 k * g1 (m - k + 1) * (Nat.choose (m - k + 1) (b - k + 1) : ℚ) else 0)
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkb : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [if_pos hkb]
      · refine Finset.sum_subset (Finset.range_mono (by omega : b + 1 ≤ m + 1)) fun k _ hk => ?_
        have hkb : ¬ k ≤ b := by rw [Finset.mem_range] at hk; omega
        rw [if_neg hkb]
  have hfact :
      (Finset.range (m + 1)).sum (fun k =>
        if k = 1 ∨ k = m then (0 : ℚ) else
          (Nat.factorial m : ℚ) * bernCoeff k * bernCoeff (m - k + 1) *
            ((if k ≤ a then (Nat.choose (m - k + 1) (a - k + 1) : ℚ) else 0) +
             (if k ≤ b then (Nat.choose (m - k + 1) (b - k + 1) : ℚ) else 0))) =
      (Nat.factorial m : ℚ) *
        (Finset.range (m + 1)).sum (fun k =>
          if k = 1 ∨ k = m then (0 : ℚ) else
            bernCoeff k * bernCoeff (m - k + 1) *
              ((if k ≤ a then (Nat.choose (m - k + 1) (a - k + 1) : ℚ) else 0) +
               (if k ≤ b then (Nat.choose (m - k + 1) (b - k + 1) : ℚ) else 0))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hfact, hclean, hbi]
  by_cases hm1 : m = 1
  · subst hm1; norm_num
  · simp [hm1]

/-! ### Part 4: Lie algebra identities and all-orders Stasheff L∞ relations -/

private lemma br_antisymm {L : Type*} [AddCommGroup L] [Module ℝ L] {br : L → L → L}
    (hL : isRealLieAlg br) (x y : L) : br y x = -br x y := by
  rcases hL with ⟨haddL, haddR, _, _, halt, _⟩
  have h := halt (x + y)
  rw [haddL, haddR, haddR, halt x, halt y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma br_zero_right {L : Type*} [AddCommGroup L] [Module ℝ L] {br : L → L → L}
    (hL : isRealLieAlg br) (x : L) : br x 0 = 0 := by
  have := hL.2.2.2.1 0 x 0
  simpa using this

private lemma br_neg_left {L : Type*} [AddCommGroup L] [Module ℝ L] {br : L → L → L}
    (hL : isRealLieAlg br) (x y : L) : br (-x) y = -br x y := by
  have := hL.2.2.1 (-1) x y
  simpa using this

private lemma br_neg_right {L : Type*} [AddCommGroup L] [Module ℝ L] {br : L → L → L}
    (hL : isRealLieAlg br) (x y : L) : br x (-y) = -br x y := by
  have := hL.2.2.2.1 (-1) x y
  simpa using this

private lemma br_sub_left {L : Type*} [AddCommGroup L] [Module ℝ L] {br : L → L → L}
    (hL : isRealLieAlg br) (x y z : L) : br (x - y) z = br x z - br y z := by
  rw [sub_eq_add_neg, hL.1, br_neg_left hL, sub_eq_add_neg]

private lemma br_sub_right {L : Type*} [AddCommGroup L] [Module ℝ L] {br : L → L → L}
    (hL : isRealLieAlg br) (x y z : L) : br x (y - z) = br x y - br x z := by
  rw [sub_eq_add_neg, hL.2.1, br_neg_right hL, sub_eq_add_neg]

private lemma br_sum_right {L : Type*} [AddCommGroup L] [Module ℝ L] {br : L → L → L}
    (hL : isRealLieAlg br) {ι : Type*} (s : Finset ι) (x : L) (f : ι → L) :
    br x (s.sum f) = s.sum fun i => br x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [br_zero_right hL]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hL.2.1, ih]

private lemma br_deriv {L : Type*} [AddCommGroup L] [Module ℝ L] {br : L → L → L}
    (hL : isRealLieAlg br) (y a b : L) : br y (br a b) = br (br y a) b + br a (br y b) := by
  have hjac := hL.2.2.2.2.2 y a b
  have h1 : br a (br b y) = -br a (br y b) := by rw [br_antisymm hL y b, br_neg_right hL]
  have h2 : br b (br y a) = -br (br y a) b := br_antisymm hL (br y a) b
  rw [h1, h2] at hjac
  exact eq_of_sub_eq_zero (by rw [← hjac]; abel)

private lemma adPow_add {L : Type*} [AddCommGroup L] [Module ℝ L] {br : L → L → L}
    (hL : isRealLieAlg br) (y : L) (k : ℕ) (a b : L) :
    adPow br y k (a + b) = adPow br y k a + adPow br y k b := by
  induction k with
  | zero => rfl
  | succ k ih => simp [adPow, ih, hL.2.1]

private lemma adPow_smul {L : Type*} [AddCommGroup L] [Module ℝ L] {br : L → L → L}
    (hL : isRealLieAlg br) (y : L) (k : ℕ) (c : ℝ) (a : L) :
    adPow br y k (c • a) = c • adPow br y k a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [adPow, ih, hL.2.2.2.1]

private lemma adPow_add_idx {L : Type*} {br : L → L → L} (y : L) (j k : ℕ) (a : L) :
    adPow br y j (adPow br y k a) = adPow br y (j + k) a := by
  induction j with
  | zero => simp [adPow]
  | succ j ih => simp [adPow, ih, Nat.succ_add]

private lemma adPow_leibniz {L : Type*} [AddCommGroup L] [Module ℝ L] {br : L → L → L}
    (hL : isRealLieAlg br) (y : L) (k : ℕ) (a b : L) :
    adPow br y k (br a b) =
      (Finset.range (k + 1)).sum fun i =>
        ((Nat.choose k i : ℕ) : ℝ) • br (adPow br y i a) (adPow br y (k - i) b) := by
  induction k with
  | zero => simp [adPow]
  | succ k ih =>
    simp only [adPow]
    rw [ih, br_sum_right hL]
    have hstep :
        (Finset.range (k + 1)).sum (fun i =>
          br y (((Nat.choose k i : ℕ) : ℝ) • br (adPow br y i a) (adPow br y (k - i) b))) =
        (Finset.range (k + 1)).sum (fun i =>
          ((Nat.choose k i : ℕ) : ℝ) • br (adPow br y (i + 1) a) (adPow br y (k - i) b)) +
        (Finset.range (k + 1)).sum (fun i =>
          ((Nat.choose k i : ℕ) : ℝ) • br (adPow br y i a) (adPow br y (k - i + 1) b)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hL.2.2.2.1, br_deriv hL, smul_add]
      rfl
    rw [hstep]
    have hfirst :
        (Finset.range (k + 1)).sum (fun i =>
          ((Nat.choose k i : ℕ) : ℝ) • br (adPow br y (i + 1) a) (adPow br y (k - i) b)) =
        (Finset.range k).sum (fun i =>
          ((Nat.choose k i : ℕ) : ℝ) • br (adPow br y (i + 1) a) (adPow br y (k - i) b)) +
        ((Nat.choose k k : ℕ) : ℝ) • br (adPow br y (k + 1) a) (adPow br y 0 b) := by
      rw [Finset.sum_range_succ, Nat.sub_self]
    have hsecond :
        (Finset.range (k + 1)).sum (fun i =>
          ((Nat.choose k i : ℕ) : ℝ) • br (adPow br y i a) (adPow br y (k - i + 1) b)) =
        (Finset.range k).sum (fun i =>
          ((Nat.choose k (i + 1) : ℕ) : ℝ) • br (adPow br y (i + 1) a) (adPow br y (k - (i + 1) + 1) b)) +
        ((Nat.choose k 0 : ℕ) : ℝ) • br (adPow br y 0 a) (adPow br y (k + 1) b) := by
      rw [Finset.sum_range_succ', Nat.sub_zero]
    rw [hfirst, hsecond]
    have hmid :
        (Finset.range k).sum (fun i =>
          ((Nat.choose k i : ℕ) : ℝ) • br (adPow br y (i + 1) a) (adPow br y (k - i) b)) +
        (Finset.range k).sum (fun i =>
          ((Nat.choose k (i + 1) : ℕ) : ℝ) • br (adPow br y (i + 1) a) (adPow br y (k - (i + 1) + 1) b)) =
        (Finset.range k).sum (fun i =>
          ((Nat.choose (k + 1) (i + 1) : ℕ) : ℝ) • br (adPow br y (i + 1) a) (adPow br y (k + 1 - (i + 1)) b)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      rw [show k - (i + 1) + 1 = k - i by omega, show k + 1 - (i + 1) = k - i by omega,
        ← add_smul, Nat.choose_succ_succ, Nat.cast_add]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero]
    rw [← hmid]
    abel

private lemma adPow_telescope {L : Type*} [AddCommGroup L] [Module ℝ L] {br : L → L → L}
    (hL : isRealLieAlg br) (y : L) (m : ℕ) (a b : L) :
    adPow br y m (br a b) - br a (adPow br y m b) =
      (Finset.range m).sum fun j =>
        adPow br y j (br (br y a) (adPow br y (m - 1 - j) b)) := by
  induction m with
  | zero => simp [adPow]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hshift :
        (Finset.range m).sum (fun j =>
          adPow br y (j + 1) (br (br y a) (adPow br y (m + 1 - 1 - (j + 1)) b))) =
        br y ((Finset.range m).sum fun j =>
          adPow br y j (br (br y a) (adPow br y (m - 1 - j) b))) := by
      rw [br_sum_right hL]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j < m := Finset.mem_range.mp hj
      simp only [adPow, show m + 1 - 1 - (j + 1) = m - 1 - j by omega]
    rw [hshift, ← ih, br_sub_right hL, br_deriv hL]
    simp only [adPow, Nat.add_sub_cancel, Nat.sub_zero]
    abel

private lemma hockey_stick_adPow {L : Type*} [AddCommGroup L] [Module ℝ L] {br : L → L → L}
    (hL : isRealLieAlg br) (y a b : L) (r : ℕ) :
    (Finset.range (r + 1)).sum (fun j =>
      adPow br y j (br a (adPow br y (r - j) b))) =
    (Finset.range (r + 1)).sum (fun i =>
      ((Nat.choose (r + 1) (i + 1) : ℕ) : ℝ) • br (adPow br y i a) (adPow br y (r - i) b)) := by
  have hexp :
      (Finset.range (r + 1)).sum (fun j =>
        adPow br y j (br a (adPow br y (r - j) b))) =
      (Finset.range (r + 1)).sum (fun j =>
        (Finset.range (r + 1)).sum (fun i =>
          if i ≤ j then
            ((Nat.choose j i : ℕ) : ℝ) • br (adPow br y i a) (adPow br y (r - i) b)
          else 0)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [adPow_leibniz hL]
    trans (Finset.range (j + 1)).sum (fun i =>
      if i ≤ j then
        ((Nat.choose j i : ℕ) : ℝ) • br (adPow br y i a) (adPow br y (r - i) b)
      else 0)
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [if_pos hij, adPow_add_idx, show j - i + (r - j) = r - i by omega]
    · refine Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ r + 1)) fun i _ hi => ?_
      have : ¬ i ≤ j := by rw [Finset.mem_range] at hi; omega
      rw [if_neg this]
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpull :
      (Finset.range (r + 1)).sum (fun j =>
        if i ≤ j then ((Nat.choose j i : ℕ) : ℝ) • br (adPow br y i a) (adPow br y (r - i) b)
        else 0) =
      (((Finset.range (r + 1)).sum (fun j => if i ≤ j then Nat.choose j i else 0) : ℕ) : ℝ) •
        br (adPow br y i a) (adPow br y (r - i) b) := by
    rw [Nat.cast_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hpull, hockey_stick_nat i r hir]

private lemma stasheff_s_cancel {L : Type} [AddCommGroup L] [Module ℝ L]
    (br : L → L → L) (hL : isRealLieAlg br) (x x' : L × L) (y : L) (m'' : ℕ)
    (hx12 : br x.2 x'.2 - br x.1 x'.1 =
      br (((1 / 2 : ℝ)) • (x.1 + x.2)) (x'.2 - x'.1) +
      br (x.2 - x.1) (((1 / 2 : ℝ)) • (x'.1 + x'.2))) :
    ellDiag br (ell2_00 br x x') y (m'' + 2) +
    (((Nat.choose (m'' + 2) 1 : ℕ) : ℝ) •
      (ellInsert br x' (ellDiag br x y 1) y (m'' + 2 - 1) -
        ellInsert br x (ellDiag br x' y 1) y (m'' + 2 - 1)) +
    ((Nat.choose (m'' + 2) (m'' + 2) : ℕ) : ℝ) •
      (ellInsert br x' (ellDiag br x y (m'' + 2)) y 0 -
        ellInsert br x (ellDiag br x' y (m'' + 2)) y 0)) = 0 := by
  set m := m'' + 2
  set s : L := ((1 / 2 : ℝ)) • (x.1 + x.2)
  set s' : L := ((1 / 2 : ℝ)) • (x'.1 + x'.2)
  set d : L := x.2 - x.1
  set d' : L := x'.2 - x'.1
  have hdiag_m : ellDiag br (ell2_00 br x x') y m =
      ((bernoulliQ m : ℚ) : ℝ) • (adPow br y m (br s d') + adPow br y m (br d s')) := by
    simp only [m, ellDiag, ell2_00, hx12, adPow_add hL]
  have hkm : ((Nat.choose m m : ℕ) : ℝ) •
      (ellInsert br x' (ellDiag br x y m) y 0 -
        ellInsert br x (ellDiag br x' y m) y 0) =
      ((bernoulliQ m : ℚ) : ℝ) •
        (-br (adPow br y m d) s' - br s (adPow br y m d')) := by
    simp only [m, Nat.choose_self, Nat.cast_one, one_smul, ellInsert, ell2_01, ellDiag]
    have h1 : ((1 / 2 : ℝ)) • br (x'.1 + x'.2) (((bernoulliQ (m'' + 2) : ℚ) : ℝ) • adPow br y (m'' + 2) (x.2 - x.1)) =
        ((bernoulliQ (m'' + 2) : ℚ) : ℝ) • (-br (adPow br y (m'' + 2) d) s') := by
      rw [hL.2.2.2.1, smul_comm, ← hL.2.2.1, br_antisymm hL (adPow br y (m'' + 2) d) s']
    have h2 : ((1 / 2 : ℝ)) • br (x.1 + x.2) (((bernoulliQ (m'' + 2) : ℚ) : ℝ) • adPow br y (m'' + 2) (x'.2 - x'.1)) =
        ((bernoulliQ (m'' + 2) : ℚ) : ℝ) • br s (adPow br y (m'' + 2) d') := by
      rw [hL.2.2.2.1, smul_comm, ← hL.2.2.1]
    rw [h1, h2, ← smul_sub]
  have hk1 : ((Nat.choose m 1 : ℕ) : ℝ) •
      (ellInsert br x' (ellDiag br x y 1) y (m - 1) -
        ellInsert br x (ellDiag br x' y 1) y (m - 1)) =
      ((bernoulliQ m : ℚ) : ℝ) •
        (-(adPow br y m (br s d') - br s (adPow br y m d')) -
         (adPow br y m (br d s') - br (adPow br y m d) s')) := by
    have hm_sub : m - 1 = m'' + 1 := by omega
    rw [hm_sub]
    simp only [Nat.choose_one_right, ellInsert, ellDiag, ell2_01]
    have hcoeff : ((m : ℕ) : ℝ) * (((bernCoeff (m'' + 2) * (Nat.factorial (m'' + 1) : ℚ)) : ℚ) : ℝ) =
        ((bernoulliQ m : ℚ) : ℝ) := by
      have hq : (m : ℚ) * (bernCoeff (m'' + 2) * (Nat.factorial (m'' + 1) : ℚ)) = bernoulliQ m := by
        simp only [m, bernCoeff, show m'' + 2 ≠ 1 by omega, ite_false]
        have hfac : (Nat.factorial (m'' + 2) : ℚ) = ((m'' + 2 : ℕ) : ℚ) * (Nat.factorial (m'' + 1) : ℚ) := by
          exact_mod_cast Nat.factorial_succ (m'' + 1)
        have hnz : (Nat.factorial (m'' + 2) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        calc ((m'' + 2 : ℕ) : ℚ) * (bernoulliQ (m'' + 2) / (Nat.factorial (m'' + 2) : ℚ) *
              (Nat.factorial (m'' + 1) : ℚ))
            = bernoulliQ (m'' + 2) * (((m'' + 2 : ℕ) : ℚ) * (Nat.factorial (m'' + 1) : ℚ)) /
                (Nat.factorial (m'' + 2) : ℚ) := by ring
          _ = bernoulliQ (m'' + 2) * (Nat.factorial (m'' + 2) : ℚ) /
                (Nat.factorial (m'' + 2) : ℚ) := by rw [← hfac]
          _ = bernoulliQ (m'' + 2) := mul_div_cancel_right₀ _ hnz
      rw [← Rat.cast_natCast (α := ℝ), ← Rat.cast_mul, hq]
    rw [← smul_sub, smul_smul, hcoeff]
    congr 1
    have hterm1 :
        (Finset.range (m'' + 2)).sum (fun j =>
          adPow br y j (br (((1 / 2 : ℝ)) • br (x.1 + x.2) y)
            (adPow br y (m'' + 1 - j) (x'.2 - x'.1)))) =
        -(adPow br y m (br s d') - br s (adPow br y m d')) := by
      rw [adPow_telescope hL y m s d', ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs : ((1 / 2 : ℝ)) • br (x.1 + x.2) y = -br y s := by
        rw [← hL.2.2.1, br_antisymm hL y s]
      rw [hs, br_neg_left hL, show m'' + 1 - j = m - 1 - j by omega]
      have hneg : ∀ k (u : L), adPow br y k (-u) = -adPow br y k u := by
        intro k u
        have := adPow_smul hL y k (-1) u
        simpa using this
      exact hneg j _
    have hterm2 :
        (Finset.range (m'' + 2)).sum (fun j =>
          adPow br y j (br (((1 / 2 : ℝ)) • br (x'.1 + x'.2) y)
            (adPow br y (m'' + 1 - j) (x.2 - x.1)))) =
        (adPow br y m (br d s') - br (adPow br y m d) s') := by
      have hflip : adPow br y m (br d s') - br (adPow br y m d) s' =
          -(adPow br y m (br s' d) - br s' (adPow br y m d)) := by
        rw [br_antisymm hL s' d, br_antisymm hL s' (adPow br y m d)]
        have hneg : ∀ k (u : L), adPow br y k (-u) = -adPow br y k u := by
          intro k u; simpa using adPow_smul hL y k (-1) u
        rw [hneg]; abel
      rw [hflip, adPow_telescope hL y m s' d, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hs' : ((1 / 2 : ℝ)) • br (x'.1 + x'.2) y = -br y s' := by
        rw [← hL.2.2.1, br_antisymm hL y s']
      rw [hs', br_neg_left hL, show m'' + 1 - j = m - 1 - j by omega]
      have hneg : ∀ k (u : L), adPow br y k (-u) = -adPow br y k u := by
        intro k u; simpa using adPow_smul hL y k (-1) u
      exact hneg j _
    rw [hterm1, hterm2]
  rw [hdiag_m, hkm, hk1, ← smul_add, ← smul_add]
  have : (adPow br y m (br s d') + adPow br y m (br d s')) +
      (-(adPow br y m (br s d') - br s (adPow br y m d')) -
       (adPow br y m (br d s') - br (adPow br y m d) s') +
       (-br (adPow br y m d) s' - br s (adPow br y m d'))) = 0 := by abel
  rw [this, smul_zero]

private lemma stasheff_d_cancel {L : Type} [AddCommGroup L] [Module ℝ L]
    (br : L → L → L) (hL : isRealLieAlg br) (x x' : L × L) (y : L) (m'' : ℕ) :
    (Finset.range (m'' + 2 + 1)).sum (fun k =>
      if k = 1 ∨ k = m'' + 2 then (0 : L) else
        ((Nat.choose (m'' + 2) k : ℕ) : ℝ) •
          (ellInsert br x' (ellDiag br x y k) y (m'' + 2 - k) -
            ellInsert br x (ellDiag br x' y k) y (m'' + 2 - k))) = 0 := by
  set m := m'' + 2
  have hm1 : 1 ≤ m := by omega
  set d : L := x.2 - x.1
  set d' : L := x'.2 - x'.1
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (if k = 1 ∨ k = m then (0 : L) else
        ((Nat.choose m k : ℕ) : ℝ) •
          (ellInsert br x' (ellDiag br x y k) y (m - k) -
            ellInsert br x (ellDiag br x' y k) y (m - k))) =
      (Finset.range (m + 1)).sum (fun a =>
        (if k = 1 ∨ k = m then (0 : ℝ) else
          (((Nat.factorial m : ℚ) * bernCoeff k * bernCoeff (m - k + 1) *
            ((if k ≤ a then (Nat.choose (m - k + 1) (a - k + 1) : ℚ) else 0) +
             (if k ≤ m - a then (Nat.choose (m - k + 1) (m - a - k + 1) : ℚ) else 0)) : ℚ) : ℝ)) •
          br (adPow br y a d) (adPow br y (m - a) d')) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hbad : k = 1 ∨ k = m
    · simp [hbad]
    · rw [if_neg hbad]
      have hk1 : k ≠ 1 := fun h => hbad (Or.inl h)
      have hkm' : k ≠ m := fun h => hbad (Or.inr h)
      set r := m - k
      have hr1 : 1 ≤ r := by omega
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have hdiag_x : ellDiag br x y k = ((bernoulliQ k : ℚ) : ℝ) • adPow br y k d := by
        rcases k with _ | _ | k''
        · simp [ellDiag, ell1, bernoulliQ, adPow, d]
        · exact absurd rfl hk1
        · simp [ellDiag, d]
      have hdiag_x' : ellDiag br x' y k = ((bernoulliQ k : ℚ) : ℝ) • adPow br y k d' := by
        rcases k with _ | _ | k''
        · simp [ellDiag, ell1, bernoulliQ, adPow, d']
        · exact absurd rfl hk1
        · simp [ellDiag, d']
      have hwt : ((Nat.choose m k : ℕ) : ℝ) *
          (((bernCoeff (r' + 2) * (Nat.factorial (r' + 1) : ℚ)) : ℚ) : ℝ) *
          ((bernoulliQ k : ℚ) : ℝ) =
          (((Nat.factorial m : ℚ) * bernCoeff k * bernCoeff (m - k + 1) : ℚ) : ℝ) := by
        have hq : (Nat.choose m k : ℚ) * (bernCoeff (r' + 2) * (Nat.factorial (r' + 1) : ℚ)) *
            bernoulliQ k = (Nat.factorial m : ℚ) * bernCoeff k * bernCoeff (m - k + 1) := by
          have hchQ : (Nat.choose m k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial r : ℚ) =
              (Nat.factorial m : ℚ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
          have hk_nz : (Nat.factorial k : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hbk : bernCoeff k = bernoulliQ k / (Nat.factorial k : ℚ) := by
            simp [bernCoeff, hk1]
          rw [show r' + 2 = m - k + 1 by omega, show r' + 1 = r by omega, ← hchQ, hbk]
          calc (Nat.choose m k : ℚ) * (bernCoeff (m - k + 1) * (Nat.factorial r : ℚ)) * bernoulliQ k
              = ((Nat.choose m k : ℚ) * (Nat.factorial r : ℚ) * bernoulliQ k * bernCoeff (m - k + 1)) *
                  (Nat.factorial k : ℚ) / (Nat.factorial k : ℚ) := by
                rw [mul_div_cancel_right₀ _ hk_nz]; ring
            _ = (Nat.choose m k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial r : ℚ) *
                  (bernoulliQ k / (Nat.factorial k : ℚ)) * bernCoeff (m - k + 1) := by ring
        rw [← Rat.cast_natCast (α := ℝ), ← Rat.cast_mul, ← Rat.cast_mul, hq]
      rw [show ellInsert br x' (ellDiag br x y k) y r =
          ellInsert br x' (ellDiag br x y k) y (r' + 1) by rw [hr'],
        show ellInsert br x (ellDiag br x' y k) y r =
          ellInsert br x (ellDiag br x' y k) y (r' + 1) by rw [hr'],
        hdiag_x, hdiag_x']
      simp only [ellInsert, hL.2.2.1, adPow_smul hL, ← Finset.smul_sum, smul_sub, smul_smul]
      rw [show ((Nat.choose m k : ℕ) : ℝ) *
          ((((bernCoeff (r' + 2) * (Nat.factorial (r' + 1) : ℚ)) : ℚ) : ℝ) *
            ((bernoulliQ k : ℚ) : ℝ)) =
          ((Nat.choose m k : ℕ) : ℝ) *
          (((bernCoeff (r' + 2) * (Nat.factorial (r' + 1) : ℚ)) : ℚ) : ℝ) *
          ((bernoulliQ k : ℚ) : ℝ) by ring, hwt, ← smul_sub]
      -- Apply hockey_stick_adPow to both sums!
      have hS1 := hockey_stick_adPow hL y (adPow br y k d) d' (r' + 1)
      have hS2 := hockey_stick_adPow hL y (adPow br y k d') d (r' + 1)
      rw [hS1, hS2]
      -- Reindex S1 by a = k + i (so i = a - k, k <= a) and -S2 by a = r - i (so i = m - a - k, k <= m - a)
      have hR1 :
          (Finset.range (r' + 2)).sum (fun i =>
            ((Nat.choose (r' + 2) (i + 1) : ℕ) : ℝ) •
              br (adPow br y i (adPow br y k d)) (adPow br y (r' + 1 - i) d')) =
          (Finset.range (m + 1)).sum (fun a =>
            (if k ≤ a then ((Nat.choose (m - k + 1) (a - k + 1) : ℕ) : ℝ) else 0) •
              br (adPow br y a d) (adPow br y (m - a) d')) := by
        trans (Finset.range (m + 1)).sum (fun a =>
          (Finset.range (r' + 2)).sum (fun i =>
            if k + i = a then
              ((Nat.choose (m - k + 1) (i + 1) : ℕ) : ℝ) •
                br (adPow br y a d) (adPow br y (m - a) d')
            else 0))
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hir : i ≤ r' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Finset.sum_eq_single (k + i)]
          · rw [if_pos rfl, adPow_add_idx, show i + k = k + i by omega,
              show r' + 1 - i = m - (k + i) by omega, show r' + 2 = m - k + 1 by omega]
          · intro a _ hne; exact if_neg (Ne.symm hne)
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · refine Finset.sum_congr rfl fun a ha => ?_
          have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          by_cases hka : k ≤ a
          · rw [if_pos hka, Finset.sum_eq_single (a - k)]
            · rw [if_pos (by omega)]
            · intro i _ hne; exact if_neg (by omega)
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          · rw [if_neg hka, zero_smul]
            refine Finset.sum_eq_zero fun i _ => if_neg (by omega)
      have hR2 :
          -(Finset.range (r' + 2)).sum (fun i =>
            ((Nat.choose (r' + 2) (i + 1) : ℕ) : ℝ) •
              br (adPow br y i (adPow br y k d')) (adPow br y (r' + 1 - i) d)) =
          (Finset.range (m + 1)).sum (fun a =>
            (if k ≤ m - a then ((Nat.choose (m - k + 1) (m - a - k + 1) : ℕ) : ℝ) else 0) •
              br (adPow br y a d) (adPow br y (m - a) d')) := by
        rw [← Finset.sum_neg_distrib]
        trans (Finset.range (m + 1)).sum (fun a =>
          (Finset.range (r' + 2)).sum (fun i =>
            if r' + 1 - i = a then
              ((Nat.choose (m - k + 1) (i + 1) : ℕ) : ℝ) •
                br (adPow br y a d) (adPow br y (m - a) d')
            else 0))
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hir : i ≤ r' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Finset.sum_eq_single (r' + 1 - i)]
          · rw [if_pos rfl, adPow_add_idx, show i + k = m - (r' + 1 - i) by omega,
              show r' + 2 = m - k + 1 by omega, ← smul_neg,
              br_antisymm hL (adPow br y (r' + 1 - i) d) (adPow br y (m - (r' + 1 - i)) d'),
              neg_neg]
          · intro a _ hne; exact if_neg (Ne.symm hne)
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · refine Finset.sum_congr rfl fun a ha => ?_
          have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          by_cases hka : k ≤ m - a
          · rw [if_pos hka, Finset.sum_eq_single (m - a - k)]
            · rw [if_pos (by omega)]
            · intro i hi hne
              have hir : i ≤ r' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              exact if_neg (by omega)
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          · rw [if_neg hka, zero_smul]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hir : i ≤ r' + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            exact if_neg (by omega)
      rw [sub_eq_add_neg, hR1, hR2, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← add_smul, smul_smul, if_neg hbad]
      congr 1
      dsimp only [r]
      split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_eq_zero fun a ha => ?_
  have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [← Finset.sum_smul]
  have hsum0 :
      (Finset.range (m + 1)).sum (fun k =>
        if k = 1 ∨ k = m then (0 : ℝ) else
          (((Nat.factorial m : ℚ) * bernCoeff k * bernCoeff (m - k + 1) *
            ((if k ≤ a then (Nat.choose (m - k + 1) (a - k + 1) : ℚ) else 0) +
             (if k ≤ m - a then (Nat.choose (m - k + 1) (m - a - k + 1) : ℚ) else 0)) : ℚ) : ℝ)) = 0 := by
    have hq := bernoulli_coeff_cancel m a hm1 ham
    rw [if_neg (by omega : m ≠ 1)] at hq
    have hcast :
        (((Finset.range (m + 1)).sum (fun k =>
          if k = 1 ∨ k = m then (0 : ℚ) else
            (Nat.factorial m : ℚ) * bernCoeff k * bernCoeff (m - k + 1) *
              ((if k ≤ a then (Nat.choose (m - k + 1) (a - k + 1) : ℚ) else 0) +
               (if k ≤ m - a then (Nat.choose (m - k + 1) (m - a - k + 1) : ℚ) else 0))) : ℚ) : ℝ) = 0 := by
      rw [hq, Rat.cast_zero]
    rw [Rat.cast_sum] at hcast
    exact (Finset.sum_congr rfl fun k _ => by by_cases hk : k = 1 ∨ k = m <;> simp [hk]).trans hcast
  rw [hsum0, zero_smul]

private lemma stasheff_all_orders {L : Type} [AddCommGroup L] [Module ℝ L] (br : L → L → L)
    (hL : isRealLieAlg br) (m : ℕ) (x x' : L × L) (y : L) :
    ellDiag br (ell2_00 br x x') y m +
      (Finset.range (m + 1)).sum (fun k =>
        ((Nat.choose m k : ℕ) : ℝ) •
          (ellInsert br x' (ellDiag br x y k) y (m - k) -
            ellInsert br x (ellDiag br x' y k) y (m - k))) = 0 := by
  let s : L := ((1 / 2 : ℝ)) • (x.1 + x.2)
  let s' : L := ((1 / 2 : ℝ)) • (x'.1 + x'.2)
  let d : L := x.2 - x.1
  let d' : L := x'.2 - x'.1
  have hx0 : x.1 = s - ((1 / 2 : ℝ)) • d := by
    have h : s - ((1 / 2 : ℝ)) • d = ((1 / 2 : ℝ)) • x.1 + ((1 / 2 : ℝ)) • x.1 := by
      simp only [s, d, smul_add, smul_sub]; abel
    rw [h, ← add_smul]; norm_num
  have hx1 : x.2 = s + ((1 / 2 : ℝ)) • d := by
    have h : s + ((1 / 2 : ℝ)) • d = ((1 / 2 : ℝ)) • x.2 + ((1 / 2 : ℝ)) • x.2 := by
      simp only [s, d, smul_add, smul_sub]; abel
    rw [h, ← add_smul]; norm_num
  have hxp0 : x'.1 = s' - ((1 / 2 : ℝ)) • d' := by
    have h : s' - ((1 / 2 : ℝ)) • d' = ((1 / 2 : ℝ)) • x'.1 + ((1 / 2 : ℝ)) • x'.1 := by
      simp only [s', d', smul_add, smul_sub]; abel
    rw [h, ← add_smul]; norm_num
  have hxp1 : x'.2 = s' + ((1 / 2 : ℝ)) • d' := by
    have h : s' + ((1 / 2 : ℝ)) • d' = ((1 / 2 : ℝ)) • x'.2 + ((1 / 2 : ℝ)) • x'.2 := by
      simp only [s', d', smul_add, smul_sub]; abel
    rw [h, ← add_smul]; norm_num
  have hx12 : br x.2 x'.2 - br x.1 x'.1 = br s d' + br d s' := by
    have h : br x.2 x'.2 - br x.1 x'.1 =
        (((1 / 2 : ℝ)) • br s d' + ((1 / 2 : ℝ)) • br s d') +
        (((1 / 2 : ℝ)) • br d s' + ((1 / 2 : ℝ)) • br d s') := by
      rw [hx0, hx1, hxp0, hxp1]
      simp only [hL.1, hL.2.1, br_sub_left hL, br_sub_right hL, hL.2.2.1, hL.2.2.2.1]
      abel
    rw [h, ← add_smul, ← add_smul]
    norm_num
  have hsum12 : ((1 / 2 : ℝ)) • (br x.1 x'.1 + br x.2 x'.2) =
      br s s' + ((1 / 4 : ℝ)) • br d d' := by
    have h : ((1 / 2 : ℝ)) • (br x.1 x'.1 + br x.2 x'.2) =
        (((1 / 2 : ℝ)) • br s s' + ((1 / 2 : ℝ)) • br s s') +
        (((1 / 8 : ℝ)) • br d d' + ((1 / 8 : ℝ)) • br d d') := by
      rw [hx0, hx1, hxp0, hxp1]
      simp only [hL.1, hL.2.1, br_sub_left hL, br_sub_right hL, hL.2.2.1, hL.2.2.2.1,
        smul_add, smul_sub, smul_smul]
      norm_num
      abel
    rw [h, ← add_smul, ← add_smul]
    norm_num
  cases m with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_smul,
      Nat.sub_zero, ellDiag, ellInsert, ell1, ell2_00, ell2_01]
    have h1 : ((1 / 2 : ℝ)) • br (x'.1 + x'.2) (x.2 - x.1) = -br d s' := by
      rw [br_antisymm hL (x.2 - x.1), smul_neg, ← hL.2.2.2.1]
    have h2 : ((1 / 2 : ℝ)) • br (x.1 + x.2) (x'.2 - x'.1) = br s d' := by
      simp only [s, d', hL.2.2.1]
    rw [hx12, h1, h2]
    abel
  | succ m' =>
    -- m = m' + 1 >= 1
    set m := m' + 1
    have hm1 : 1 ≤ m := by omega
    -- Split the sum over k ∈ range (m + 1) into k = 1, k = m, and the rest (k ≠ 1 ∧ k ≠ m)
    -- Wait: handle m = 1 separately (super clean 10 lines!), then m >= 2!
    cases m' with
    | zero =>
      -- m = 1
      simp only [m, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_zero, Nat.sub_self,
        ellDiag, ellInsert, ell1, ell2_00, ell2_01, bernCoeff, bernoulliQ_values.2.2.1,
        Nat.factorial, adPow]
      norm_num
      have hbr_s : ((1 / 2 : ℝ)) • br (x.1 + x.2) y = br s y := by simp only [s, hL.2.2.1]
      have hbr_s' : ((1 / 2 : ℝ)) • br (x'.1 + x'.2) y = br s' y := by simp only [s', hL.2.2.1]
      have hbr_s_s' : ((1 / 2 : ℝ)) • br (x'.1 + x'.2) (br s y) -
          ((1 / 2 : ℝ)) • br (x.1 + x.2) (br s' y) = -br (br s s') y := by
        have ha : ((1 / 2 : ℝ)) • br (x'.1 + x'.2) (br s y) = br s' (br s y) := by
          simp only [s', hL.2.2.1]
        have hb : ((1 / 2 : ℝ)) • br (x.1 + x.2) (br s' y) = br s (br s' y) := by
          simp only [s, hL.2.2.1]
        rw [ha, hb]
        have hjac := hL.2.2.2.2.2 s s' y
        have h1 : br s' (br y s) = -br s' (br s y) := by rw [br_antisymm hL s y, br_neg_right hL]
        have h2 : br y (br s s') = -br (br s s') y := br_antisymm hL (br s s') y
        rw [h1, h2] at hjac
        have hneg : br s' (br s y) - br s (br s' y) - -br (br s s') y =
            -(br s (br s' y) + -br s' (br s y) + -br (br s s') y) := by abel
        exact eq_of_sub_eq_zero (by rw [hneg, hjac, neg_zero])
      have hjac_d :
          (br d (br y d') + br y (br d d')) - (br d' (br y d) + br y (br d' d)) =
          ((3 : ℝ)) • br y (br d d') := by
        have h1 : br y (br d' d) = -br y (br d d') := by rw [br_antisymm hL d d', br_neg_right hL]
        have h2 : br d (br y d') - br d' (br y d) = br y (br d d') := by
          have hd := br_deriv hL y d d'
          have hstep : br (br y d) d' = -br d' (br y d) := br_antisymm hL d' (br y d)
          rw [hd, hstep]
          abel
        rw [h1]
        have : br d (br y d') + br y (br d d') - (br d' (br y d) + -br y (br d d')) =
            (br d (br y d') - br d' (br y d)) + br y (br d d') + br y (br d d') := by abel
        rw [this, h2, show ((3 : ℝ)) • br y (br d d') =
            br y (br d d') + br y (br d d') + br y (br d d') by
          rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]]
      rw [hbr_s, hbr_s', hbr_s_s']
      have ht1 : ((1 / 2 : ℝ)) • br (br x.1 x'.1 + br x.2 x'.2) y =
          br (br s s') y + ((1 / 4 : ℝ)) • br (br d d') y := by
        rw [← hL.2.2.1, hsum12, hL.1, hL.2.2.1 ((1 / 4 : ℝ)) (br d d') y]
      rw [ht1]
      have hdd : br (br d d') y = -br y (br d d') := br_antisymm hL y (br d d')
      rw [hdd, smul_neg]
      have h3 : (((1 / 12 : ℝ)) • (br d (br y d') + br y (br d d')) -
          ((1 / 12 : ℝ)) • (br d' (br y d) + br y (br d' d))) =
          ((1 / 4 : ℝ)) • br y (br d d') := by
        rw [← smul_sub, hjac_d, smul_smul]
        norm_num
      have h3' :
          ((1 / 12 : ℝ)) • br (x.2 - x.1) (br y (x'.2 - x'.1)) + ((1 / 12 : ℝ)) • br y (br (x.2 - x.1) (x'.2 - x'.1)) -
            (((1 / 12 : ℝ)) • br (x'.2 - x'.1) (br y (x.2 - x.1)) + ((1 / 12 : ℝ)) • br y (br (x'.2 - x'.1) (x.2 - x.1))) =
          ((1 / 4 : ℝ)) • br y (br d d') := by
        rw [← smul_add, ← smul_add]
        exact h3
      rw [h3']
      abel
    | succ m'' =>
      -- m = m'' + 2 >= 2!
      -- Step A: Separate k = 1 and k = m from the rest of the sum.
      have hm2 : 2 ≤ m := by omega
      have hsplit :
          (Finset.range (m + 1)).sum (fun k =>
            ((Nat.choose m k : ℕ) : ℝ) •
              (ellInsert br x' (ellDiag br x y k) y (m - k) -
                ellInsert br x (ellDiag br x' y k) y (m - k))) =
          ((Nat.choose m 1 : ℕ) : ℝ) •
            (ellInsert br x' (ellDiag br x y 1) y (m - 1) -
              ellInsert br x (ellDiag br x' y 1) y (m - 1)) +
          ((Nat.choose m m : ℕ) : ℝ) •
            (ellInsert br x' (ellDiag br x y m) y 0 -
              ellInsert br x (ellDiag br x' y m) y 0) +
          (Finset.range (m + 1)).sum (fun k =>
            if k = 1 ∨ k = m then 0 else
              ((Nat.choose m k : ℕ) : ℝ) •
                (ellInsert br x' (ellDiag br x y k) y (m - k) -
                  ellInsert br x (ellDiag br x' y k) y (m - k))) := by
        have h1m : (1 : ℕ) ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
        have hmm : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
        have h1ne : (1 : ℕ) ≠ m := by omega
        let f : ℕ → L := fun k =>
          ((Nat.choose m k : ℕ) : ℝ) •
            (ellInsert br x' (ellDiag br x y k) y (m - k) -
              ellInsert br x (ellDiag br x' y k) y (m - k))
        have hfm : f m = ((Nat.choose m m : ℕ) : ℝ) •
            (ellInsert br x' (ellDiag br x y m) y 0 -
              ellInsert br x (ellDiag br x' y m) y 0) := by
          dsimp only [f]
          rw [Nat.sub_self]
        rw [← hfm]
        change (Finset.range (m + 1)).sum f =
          f 1 + f m + (Finset.range (m + 1)).sum (fun k => if k = 1 ∨ k = m then 0 else f k)
        have hdiff :
            (Finset.range (m + 1)).sum f -
              (Finset.range (m + 1)).sum (fun k => if k = 1 ∨ k = m then 0 else f k) =
            (Finset.range (m + 1)).sum (fun k => if k = 1 ∨ k = m then f k else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k = 1 ∨ k = m <;> simp [hk, f]
        have hpair :
            (Finset.range (m + 1)).sum (fun k => if k = 1 ∨ k = m then f k else 0) = f 1 + f m := by
          have : (Finset.range (m + 1)).sum (fun k => if k = 1 ∨ k = m then f k else 0) =
              (Finset.range (m + 1)).sum (fun k => (if k = 1 then f k else 0) + (if k = m then f k else 0)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases h1 : k = 1
            · subst h1; simp [h1ne]
            · by_cases hm : k = m
              · subst hm; simp [h1]
              · simp [h1, hm]
          rw [this, Finset.sum_add_distrib,
            Finset.sum_eq_single 1 (fun k _ hk => if_neg hk) (fun h => absurd h1m h),
            Finset.sum_eq_single m (fun k _ hk => if_neg hk) (fun h => absurd hmm h),
            if_pos rfl, if_pos rfl]
        exact eq_add_of_sub_eq (by rw [hdiff, hpair])
      rw [hsplit]
      have hs_cancel := stasheff_s_cancel br hL x x' y m'' hx12
      have hd_cancel := stasheff_d_cancel br hL x x' y m''
      rw [← add_assoc, hs_cancel, hd_cancel, add_zero]

private lemma adList_zero {L : Type*} [AddCommGroup L] [Module ℝ L] {br : L → L → L}
    (hL : isRealLieAlg br) (l : List L) : adList br l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp [adList, ih, br_zero_right hL]

private lemma adList_replicate {L : Type*} (br : L → L → L) (n : ℕ) (y x : L) :
    adList br (List.ofFn (fun _ : Fin n => y)) x = adPow br y n x := by
  induction n with
  | zero => simp [adList, adPow]
  | succ n ih =>
    rw [List.ofFn_succ]
    simp only [adList, adPow, ih]

theorem OMA.solution : type_of% @OMA.S_mo_325814.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨bernoulliQ_values.1, bernoulliQ_values.2.1, bernoulliQ_values.2.2.1,
      bernoulliQ_values.2.2.2.1, bernoulliQ_values.2.2.2.2, bernoulliQ_odd_zero⟩
  · intro L _ _ br hL
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x x'; exact ⟨rfl, rfl⟩
    · intro x; simp [ell1]
    · intro x x'; rfl
    · intro n x ys
      simp only [ellHigher, sub_self, adList_zero hL, Finset.sum_const_zero, smul_zero]
    · intro k x ys
      simp only [ellHigher, bernCoeff, show 2 * k + 3 ≠ 1 by omega, ite_false,
        bernoulliQ_odd_zero, zero_div, Rat.cast_zero, zero_smul]
  · intro L _ _ br hL
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n x ys τ
      simp only [ellHigher]
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl
    · intro n x y hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      simp only [ellHigher, ellDiag, bernCoeff, show k + 2 ≠ 1 by omega, ite_false]
      have hconst :
          (Finset.univ : Finset (Equiv.Perm (Fin (k + 2)))).sum
            (fun _ => adList br (List.ofFn (fun _ : Fin (k + 2) => y)) (x.2 - x.1)) =
          ((Nat.factorial (k + 2) : ℕ) : ℝ) • adPow br y (k + 2) (x.2 - x.1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          adList_replicate, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hconst, smul_smul]
      congr 1
      have hnz : (Nat.factorial (k + 2) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hq : bernoulliQ (k + 2) / (Nat.factorial (k + 2) : ℚ) * (Nat.factorial (k + 2) : ℚ) =
          bernoulliQ (k + 2) := div_mul_cancel₀ _ hnz
      exact_mod_cast hq
    · intro x y z
      ext <;> exact hL.2.2.2.2.2 _ _ _
    · exact stasheff_all_orders br hL
