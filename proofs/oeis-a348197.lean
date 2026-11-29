import OMAStatements.S_oeis_a348197
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of OEIS A348197

We prove that for all `n > 7`, `2 * catalan (n - 1) < a n`, where `a n = [x^n] F(F(x))`
and `F(x) = x + sum_{n >= 2} motzkin (n - 2) * x^n`.

The proof works purely algebraically in `PowerSeries ℚ`:
1. Establish the quadratic equations `K = X + K^2` for `K = sum_{n >= 1} catalan (n - 1) * x^n`
   and `F^2 = (1 + X) * F - X - X^2` for `F`.
2. Let `E = 2 * K - X`, `B = subst F F`, `W = B - E`, `T = B + E - F`,
   `S = 2 * ((1 + X) * F - 2 * X + (1 - 2 * X - F) * K)`, and
   `U = (1 + X) * F + 3 * X * K - X^2 - F * K`.
   Prove the exact identities `(1 - T) * W = S` and `(1 - U) * S = 2 * K^8`.
3. Show that `T` and `U` have zero constant term and all nonnegative coefficients, with
   `coeff 1 T = 1`.
4. Conclude by induction that `coeff n S >= 0`, `coeff 8 S >= 2`, and `coeff n W > 0`
   for all `n >= 8`.
-/

namespace OMA.A348197Proof

open OMA.S_oeis_a348197 PowerSeries Finset

private noncomputable def C_ps : PowerSeries ℚ :=
  PowerSeries.mk fun n => (catalan n : ℚ)

private noncomputable def R : PowerSeries ℚ :=
  PowerSeries.mk fun _ => (1 : ℚ)

private noncomputable def G : PowerSeries ℚ :=
  X ^ 2 * R ^ 2

private noncomputable def M : PowerSeries ℚ :=
  PowerSeries.mk fun n => (motzkin n : ℚ)

private noncomputable def K : PowerSeries ℚ :=
  X * C_ps

private noncomputable def E : PowerSeries ℚ :=
  2 * K - X

private noncomputable def B : PowerSeries ℚ :=
  PowerSeries.subst F F

private noncomputable def W : PowerSeries ℚ :=
  B - E

private noncomputable def T : PowerSeries ℚ :=
  B + E - F

private noncomputable def S : PowerSeries ℚ :=
  2 * ((1 + X) * F - 2 * X + (1 - 2 * X - F) * K)

private noncomputable def U : PowerSeries ℚ :=
  (1 + X) * F + 3 * X * K - X ^ 2 - F * K

private lemma coeff_nat_mul (c : ℕ) (f : PowerSeries ℚ) (n : ℕ) :
    coeff n ((c : PowerSeries ℚ) * f) = c * coeff n f := by
  rw [show (c : PowerSeries ℚ) = C (c : ℚ) from rfl, coeff_C_mul]

private lemma coeff_two_mul (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (2 * f) = 2 * coeff n f := by
  simpa using coeff_nat_mul 2 f n

private lemma coeff_three_mul (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (3 * f) = 3 * coeff n f := by
  simpa using coeff_nat_mul 3 f n

private lemma coeff_mul_eq_sum (f g : PowerSeries ℚ) (n : ℕ) :
    coeff n (f * g) = ∑ i ∈ Finset.range (n + 1), coeff i f * coeff (n - i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]

private lemma coeff_C_ps (n : ℕ) : coeff n C_ps = (catalan n : ℚ) := by
  simp [C_ps]

private lemma coeff_R (n : ℕ) : coeff n R = 1 := by
  simp [R]

private lemma coeff_M (n : ℕ) : coeff n M = (motzkin n : ℚ) := by
  simp [M]

private lemma coeff_K (n : ℕ) :
    coeff n K = if n = 0 then 0 else (catalan (n - 1) : ℚ) := by
  cases n with
  | zero => simp [K]
  | succ m => simp [K, coeff_C_ps]

private lemma coeff_F (n : ℕ) :
    coeff n F = if n = 0 then 0 else if n = 1 then 1 else (motzkin (n - 2) : ℚ) := by
  simp [F]

private lemma coeff_E (n : ℕ) :
    coeff n E = if n = 0 then 0 else if n = 1 then 1 else 2 * (catalan (n - 1) : ℚ) := by
  rw [E, map_sub, coeff_two_mul]
  rcases n with _ | _ | m
  · rw [coeff_K, coeff_X]
    simp
  · rw [coeff_K, coeff_X]
    simp [catalan_zero]
    norm_num
  · rw [coeff_K, coeff_X]
    simp

private lemma coeff_F_nonneg (n : ℕ) : 0 ≤ coeff n F := by
  rw [coeff_F]
  split_ifs <;> positivity

private lemma coeff_K_nonneg (n : ℕ) : 0 ≤ coeff n K := by
  rw [coeff_K]
  split_ifs <;> positivity

private lemma coeff_E_nonneg (n : ℕ) : 0 ≤ coeff n E := by
  rw [coeff_E]
  split_ifs <;> positivity

private lemma coeff_mul_nonneg {f g : PowerSeries ℚ}
    (hf : ∀ n, 0 ≤ coeff n f) (hg : ∀ n, 0 ≤ coeff n g) (n : ℕ) :
    0 ≤ coeff n (f * g) := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

private lemma coeff_pow_nonneg {f : PowerSeries ℚ} (hf : ∀ n, 0 ≤ coeff n f) (k n : ℕ) :
    0 ≤ coeff n (f ^ k) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact coeff_mul_nonneg ih hf n

private lemma coeff_pow_eq_zero_of_lt {f : PowerSeries ℚ} (h0 : constantCoeff f = 0) :
    ∀ k n, n < k → coeff n (f ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : p.1 < k
    · rw [ih p.1 h1, zero_mul]
    · have hp2 : p.2 = 0 := by omega
      rw [hp2, coeff_zero_eq_constantCoeff, h0, mul_zero]

private lemma C_ps_eq : C_ps = 1 + X * C_ps ^ 2 := by
  ext n
  cases n with
  | zero => simp [coeff_C_ps, catalan_zero]
  | succ m =>
    rw [coeff_C_ps, map_add, coeff_one, if_neg (Nat.succ_ne_zero m), zero_add,
      coeff_succ_X_mul, sq, coeff_mul, catalan_succ']
    simp [coeff_C_ps]

private lemma K_eq : K = X + K ^ 2 := by
  calc K = X * C_ps := rfl
    _ = X * (1 + X * C_ps ^ 2) := by rw [← C_ps_eq]
    _ = X + (X * C_ps) ^ 2 := by ring
    _ = X + K ^ 2 := rfl

private lemma one_sub_X_mul_R : (1 - X) * R = 1 := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, coeff_zero_eq_constantCoeff_apply (X * R), map_mul,
      constantCoeff_X, zero_mul, sub_zero, coeff_R, coeff_one, if_pos rfl]
  | succ m =>
    rw [sub_mul, one_mul, map_sub, coeff_R, coeff_succ_X_mul, coeff_R, sub_self,
      coeff_one, if_neg (Nat.succ_ne_zero m)]

private lemma sum_range_add_choose (m d : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (i + d).choose d = (m + d + 1).choose (d + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.choose_succ_succ (m + 1 + d) d
    simp only [Nat.succ_eq_add_one] at h
    rw [show m + 1 + d = m + d + 1 from by omega] at h ⊢
    omega

private lemma coeff_R_pow (d m : ℕ) :
    coeff m (R ^ (d + 1)) = ((m + d).choose d : ℚ) := by
  induction d generalizing m with
  | zero => simp [coeff_R]
  | succ d ih =>
    rw [pow_succ, coeff_mul_eq_sum]
    simp_rw [ih, coeff_R, mul_one]
    exact_mod_cast sum_range_add_choose m d

private lemma hasSubst_G : HasSubst G := by
  apply HasSubst.of_constantCoeff_zero'
  simp [G]

private lemma coeff_G_pow_eq_zero {j n : ℕ} (h : n < 2 * j) : coeff n (G ^ j) = 0 := by
  have hG : G ^ j = X ^ (2 * j) * R ^ (2 * j) := by
    simp only [G, mul_pow, ← pow_mul]
  rw [hG, coeff_X_pow_mul']
  exact if_neg (by omega)

private lemma M_eq_R_mul_subst : M = R * PowerSeries.subst G C_ps := by
  ext k
  rw [coeff_M, coeff_mul_eq_sum]
  have hsub : ∀ i ∈ Finset.range (k + 1),
      coeff i R * coeff (k - i) (PowerSeries.subst G C_ps) =
      ∑ j ∈ Finset.range (k / 2 + 1), (catalan j : ℚ) * coeff (k - i) (G ^ j) := by
    intro i _
    rw [coeff_R, one_mul, coeff_subst' hasSubst_G]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k / 2 + 1))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [coeff_C_ps]
    · intro j hj
      simp only [Function.mem_support, ne_eq] at hj
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hlt
      apply hj
      have : k - i < 2 * j := by omega
      rw [coeff_G_pow_eq_zero this, smul_zero]
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  simp only [motzkin, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [← Finset.mul_sum, mul_comm (k.choose (2 * j) : ℚ)]
  congr 1
  have hsum : ∑ i ∈ Finset.range (k + 1), coeff (k - i) (G ^ j) = coeff k (R * G ^ j) := by
    rw [coeff_mul_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_R, one_mul]
  rw [hsum]
  have hRG : R * G ^ j = X ^ (2 * j) * R ^ (2 * j + 1) := by
    simp only [G, mul_pow, ← pow_mul]
    ring
  rw [hRG, coeff_X_pow_mul', if_pos (by omega), coeff_R_pow]
  have hk : k - 2 * j + 2 * j = k := by omega
  rw [hk]

private lemma M_eq : M = 1 + X * M + X ^ 2 * M ^ 2 := by
  have hQ : PowerSeries.subst G C_ps = 1 + G * (PowerSeries.subst G C_ps) ^ 2 := by
    have h1 := congrArg (PowerSeries.subst G) C_ps_eq
    rw [subst_add hasSubst_G, subst_mul hasSubst_G, subst_pow hasSubst_G,
      subst_X hasSubst_G, show (1 : PowerSeries ℚ) = C 1 from rfl, subst_C] at h1
    simpa using h1
  have h1M : (1 - X) * M = 1 + X ^ 2 * M ^ 2 := by
    calc (1 - X) * M = ((1 - X) * R) * PowerSeries.subst G C_ps := by
          rw [M_eq_R_mul_subst, mul_assoc]
      _ = PowerSeries.subst G C_ps := by rw [one_sub_X_mul_R, one_mul]
      _ = 1 + G * (PowerSeries.subst G C_ps) ^ 2 := hQ
      _ = 1 + (X ^ 2 * R ^ 2) * (PowerSeries.subst G C_ps) ^ 2 := rfl
      _ = 1 + X ^ 2 * (R * PowerSeries.subst G C_ps) ^ 2 := by ring
      _ = 1 + X ^ 2 * M ^ 2 := by rw [← M_eq_R_mul_subst]
  linear_combination h1M

private lemma F_eq_X_add : F = X + X ^ 2 * M := by
  ext n
  rcases n with _ | _ | m
  · simp [coeff_F]
  · rw [coeff_F, if_neg (by omega), if_pos rfl, map_add, coeff_X, if_pos rfl,
      coeff_X_pow_mul', if_neg (by omega), add_zero]
  · rw [coeff_F, if_neg (by omega), if_neg (by omega), map_add, coeff_X,
      if_neg (by omega), zero_add, coeff_X_pow_mul', if_pos (by omega), coeff_M]

private lemma F_sq_eq : F ^ 2 = (1 + X) * F - X - X ^ 2 := by
  rw [F_eq_X_add]
  linear_combination -X ^ 2 * M_eq

private lemma hasSubst_F : HasSubst F := by
  apply HasSubst.of_constantCoeff_zero'
  rw [← coeff_zero_eq_constantCoeff, coeff_F]
  simp

private lemma B_eq : B ^ 2 = (1 + F) * B - F - F ^ 2 := by
  have h1 := congrArg (PowerSeries.subst F) F_sq_eq
  rw [subst_pow hasSubst_F, subst_sub hasSubst_F, subst_sub hasSubst_F,
    subst_mul hasSubst_F, subst_add hasSubst_F, subst_pow hasSubst_F,
    subst_X hasSubst_F, show (1 : PowerSeries ℚ) = C 1 from rfl, subst_C] at h1
  simpa [B] using h1

private lemma one_sub_T_mul_W : (1 - T) * W = S := by
  have h2 : 2 * ((1 - T) * W - S) = 0 := by
    have hE : E = 2 * K - X := rfl
    have hW : W = B - E := rfl
    have hT : T = B + E - F := rfl
    have hS : S = 2 * ((1 + X) * F - 2 * X + (1 - 2 * X - F) * K) := rfl
    rw [hW, hT, hS, hE]
    linear_combination -2 * B_eq + 2 * F_sq_eq - 8 * K_eq
  have hmul : C (1 / 2 : ℚ) * (2 * ((1 - T) * W - S)) = 0 := by rw [h2, mul_zero]
  have hc : C (1 / 2 : ℚ) * (2 : PowerSeries ℚ) = 1 := by
    rw [show (2 : PowerSeries ℚ) = C 2 from rfl, ← map_mul]
    norm_num
  have h3 : (1 - T) * W - S = 0 := by
    calc (1 - T) * W - S = 1 * ((1 - T) * W - S) := (one_mul _).symm
      _ = C (1 / 2 : ℚ) * (2 * ((1 - T) * W - S)) := by rw [← mul_assoc, hc]
      _ = 0 := hmul
  exact sub_eq_zero.mp h3

private lemma one_sub_U_mul_S : (1 - U) * S = 2 * K ^ 8 := by
  have hX : X = K - K ^ 2 := by linear_combination -K_eq
  have hF' : F ^ 2 - (1 + X) * F + X + X ^ 2 = 0 := by linear_combination F_sq_eq
  rw [U, S]
  rw [hX] at hF' ⊢
  linear_combination (-2 * (1 - K ^ 2) ^ 2) * hF'

private lemma coeff_B_eq_sum (n : ℕ) :
    coeff n B = ∑ d ∈ Finset.range (n + 1), coeff d F * coeff n (F ^ d) := by
  rw [B, coeff_subst' hasSubst_F]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun d _ => ?_
    simp
  · intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hlt
    apply hd
    have h0 : constantCoeff F = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_F]
      simp
    rw [coeff_pow_eq_zero_of_lt h0 d n (by omega), smul_zero]

private lemma coeff_F_le_coeff_B (n : ℕ) : coeff n F ≤ coeff n B := by
  rw [coeff_B_eq_sum]
  cases n with
  | zero => simp [coeff_F]
  | succ m =>
    have h1 : 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
    have hterm : coeff 1 F * coeff (m + 1) (F ^ 1) = coeff (m + 1) F := by
      simp [coeff_F]
    rw [← hterm]
    exact Finset.single_le_sum (fun d _ => mul_nonneg (coeff_F_nonneg d)
      (coeff_pow_nonneg coeff_F_nonneg d (m + 1))) h1

private lemma coeff_T_zero : coeff 0 T = 0 := by
  rw [T, map_sub, map_add, coeff_B_eq_sum, coeff_E, coeff_F]
  simp [coeff_F]

private lemma coeff_T_one : coeff 1 T = 1 := by
  rw [T, map_sub, map_add, coeff_B_eq_sum, coeff_E, coeff_F]
  simp [Finset.sum_range_succ, coeff_F]

private lemma coeff_T_nonneg (n : ℕ) : 0 ≤ coeff n T := by
  have hT : coeff n T = (coeff n B - coeff n F) + coeff n E := by
    simp [T]
    ring
  rw [hT]
  linarith [coeff_F_le_coeff_B n, coeff_E_nonneg n]

private lemma catalan_mul_succ (n : ℕ) :
    (n + 2) * catalan (n + 1) = (4 * n + 2) * catalan n := by
  have h1 : (n + 1) * catalan n = n.centralBinom := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)
  have h2 : (n + 2) * catalan (n + 1) = (n + 1).centralBinom := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom (n + 1))
  have h3 := Nat.succ_mul_centralBinom_succ n
  have h4 : (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * ((4 * n + 2) * catalan n) := by
    calc (n + 1) * ((n + 2) * catalan (n + 1))
        = (n + 1) * (n + 1).centralBinom := by rw [h2]
      _ = 2 * (2 * n + 1) * n.centralBinom := h3
      _ = 2 * (2 * n + 1) * ((n + 1) * catalan n) := by rw [h1]
      _ = (n + 1) * ((4 * n + 2) * catalan n) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h4

private lemma catalan_div_three_pow_step {n : ℕ} (hn : 4 ≤ n) :
    (catalan n : ℚ) / 3 ^ n ≤ (catalan (n + 1) : ℚ) / 3 ^ (n + 1) := by
  have hrec : ((n : ℚ) + 2) * (catalan (n + 1) : ℚ) = (4 * (n : ℚ) + 2) * (catalan n : ℚ) := by
    exact_mod_cast catalan_mul_succ n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [pow_succ]
  have h3 : 3 * ((n : ℚ) + 2) ≤ 4 * (n : ℚ) + 2 := by
    have : (4 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  have hpos : (0 : ℚ) < (n : ℚ) + 2 := by positivity
  have hcat0 : (0 : ℚ) ≤ (catalan n : ℚ) := by positivity
  have hpow0 : (0 : ℚ) < (3 : ℚ) ^ n := by positivity
  have hmul : 3 * ((n : ℚ) + 2) * (catalan n : ℚ) ≤ (4 * (n : ℚ) + 2) * (catalan n : ℚ) :=
    mul_le_mul_of_nonneg_right h3 hcat0
  have hstep : 3 * (catalan n : ℚ) ≤ (catalan (n + 1) : ℚ) := by nlinarith
  nlinarith

private lemma catalan_div_three_pow_mono {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) :
    (catalan a : ℚ) / 3 ^ a ≤ (catalan b : ℚ) / 3 ^ b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih => exact le_trans ih (catalan_div_three_pow_step (le_trans ha hm))

private def catVal : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | 4 => 14
  | 5 => 42
  | 6 => 132
  | 7 => 429
  | 8 => 1430
  | 9 => 4862
  | 10 => 16796
  | 11 => 58786
  | 12 => 208012
  | _ => 0

private lemma catalan_eq_catVal : ∀ k ≤ 12, catalan k = catVal k := by
  intro k hk
  induction k with
  | zero => exact catalan_zero
  | succ m ih =>
    have hm := ih (by omega)
    have hm_le : m ≤ 11 := by omega
    have hrec := catalan_mul_succ m
    rw [hm] at hrec
    interval_cases m <;> simp only [catVal] at hrec ⊢ <;> omega

private lemma catalan_div_three_pow_le {m k : ℕ} (hm : 12 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (catalan k : ℚ) / 3 ^ k ≤ (catalan m : ℚ) / 3 ^ m := by
  by_cases hk4 : 4 ≤ k
  · exact catalan_div_three_pow_mono hk4 hkm
  · have h12 : (catalan 12 : ℚ) / 3 ^ 12 ≤ (catalan m : ℚ) / 3 ^ m :=
      catalan_div_three_pow_mono (by omega) hm
    have h12_gt : (1 : ℚ) / 3 ≤ (catalan 12 : ℚ) / 3 ^ 12 := by
      rw [catalan_eq_catVal 12 le_rfl]
      norm_num [catVal]
    have hk_le : (catalan k : ℚ) / 3 ^ k ≤ 1 / 3 := by
      interval_cases k
      · simp [catalan_one]
      · simp [catalan_two]; norm_num
      · simp [catalan_three]; norm_num
    exact le_trans hk_le (le_trans h12_gt h12)

private lemma motzkin_succ (k : ℕ) :
    motzkin (k + 1) = motzkin k + ∑ i ∈ Finset.range k, motzkin i * motzkin (k - 1 - i) := by
  have h := congrArg (coeff (k + 1)) M_eq
  rw [coeff_M, map_add, map_add, coeff_one, if_neg (Nat.succ_ne_zero k), zero_add,
    coeff_succ_X_mul, coeff_M] at h
  cases k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    rw [coeff_X_pow_mul', if_neg (by omega), add_zero] at h
    exact_mod_cast h
  | succ m =>
    rw [coeff_X_pow_mul', if_pos (by omega), show m + 1 + 1 - 2 = m from by omega,
      sq, coeff_mul_eq_sum] at h
    simp_rw [coeff_M] at h
    have hcast : (motzkin (m + 2) : ℚ) =
        (motzkin (m + 1) + ∑ i ∈ Finset.range (m + 1), motzkin i * motzkin (m - i) : ℕ) := by
      push_cast
      exact h
    exact_mod_cast hcast

private lemma motzkin_le_catalan_succ : ∀ k, motzkin k ≤ catalan (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simp [motzkin, catalan_zero, catalan_one]
    | succ m =>
      rw [motzkin_succ, catalan_succ',
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j)]
      have hsum : ∑ i ∈ Finset.range m, motzkin i * motzkin (m - 1 - i) ≤
          ∑ i ∈ Finset.range m, catalan (i + 1) * catalan (m - i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        have h1 := ih i (by omega)
        have h2 := ih (m - 1 - i) (by omega)
        rw [show m - 1 - i + 1 = m - i from by omega] at h2
        exact Nat.mul_le_mul h1 h2
      have h0 : motzkin m ≤ catalan 0 * catalan (m + 1) := by
        rw [catalan_zero, one_mul]
        exact ih m (by omega)
      have hcat : catalan 0 * catalan (m + 1) +
          ∑ i ∈ Finset.range m, catalan (i + 1) * catalan (m - i) ≤
          ∑ i ∈ Finset.range (m + 2), catalan i * catalan (m + 1 - i) := by
        rw [Finset.sum_range_succ']
        have hsub : ∑ i ∈ Finset.range (m + 1), catalan (i + 1) * catalan (m + 1 - (i + 1)) =
            ∑ i ∈ Finset.range m, catalan (i + 1) * catalan (m - i) +
            catalan (m + 1) * catalan 0 := by
          rw [Finset.sum_range_succ]
          simp
        rw [hsub, Nat.sub_zero]
        omega
      simp only [Nat.succ_eq_add_one]
      rw [show m + 1 + 1 = m + 2 from rfl]
      omega

private lemma sum_motzkin_div_three_pow_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (motzkin k : ℚ) / 3 ^ k ≤ 3 := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero =>
      simp [motzkin, catalan_zero]
    | succ N =>
      rw [Finset.sum_range_succ']
      have h0 : (motzkin 0 : ℚ) / 3 ^ 0 = 1 := by simp [motzkin, catalan_zero]
      rw [h0]
      have hsplit : ∑ k ∈ Finset.range (N + 1), (motzkin (k + 1) : ℚ) / 3 ^ (k + 1) =
          (1 / 3 : ℚ) * (∑ k ∈ Finset.range (N + 1), (motzkin k : ℚ) / 3 ^ k) +
          (1 / 9 : ℚ) * (∑ k ∈ Finset.range N,
            (∑ i ∈ Finset.range (k + 1), (motzkin i : ℚ) * (motzkin (k - i) : ℚ)) / 3 ^ k) := by
        have hstep : ∀ k ∈ Finset.range (N + 1),
            (motzkin (k + 1) : ℚ) / 3 ^ (k + 1) =
            (1 / 3 : ℚ) * ((motzkin k : ℚ) / 3 ^ k) +
            (∑ i ∈ Finset.range k, (motzkin i : ℚ) * (motzkin (k - 1 - i) : ℚ)) / 3 ^ (k + 1) := by
          intro k _
          rw [motzkin_succ]
          push_cast
          rw [pow_succ]
          ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_range_succ']
        simp only [Finset.range_zero, Finset.sum_empty, zero_div, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsub : ∀ i ∈ Finset.range (k + 1), k + 1 - 1 - i = k - i := fun i _ => by omega
        rw [Finset.sum_congr rfl (fun i hi => by rw [hsub i hi])]
        rw [pow_succ, pow_succ]
        ring
      have hconv : ∑ k ∈ Finset.range N,
          (∑ i ∈ Finset.range (k + 1), (motzkin i : ℚ) * (motzkin (k - i) : ℚ)) / 3 ^ k ≤
          (∑ k ∈ Finset.range (N + 1), (motzkin k : ℚ) / 3 ^ k) ^ 2 := by
        have h1 : ∑ k ∈ Finset.range N,
            (∑ i ∈ Finset.range (k + 1), (motzkin i : ℚ) * (motzkin (k - i) : ℚ)) / 3 ^ k =
            ∑ k ∈ Finset.range N,
              ∑ i ∈ Finset.range (k + 1),
                ((motzkin i : ℚ) / 3 ^ i) * ((motzkin (k - i) : ℚ) / 3 ^ (k - i)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have hpow : (3 : ℚ) ^ i * (3 : ℚ) ^ (k - i) = (3 : ℚ) ^ k := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [div_mul_div_comm, hpow, div_eq_mul_inv]
        rw [h1]
        have h2 : (∑ k ∈ Finset.range (N + 1), (motzkin k : ℚ) / 3 ^ k) ^ 2 =
            ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
              ((motzkin p.1 : ℚ) / 3 ^ p.1) * ((motzkin p.2 : ℚ) / 3 ^ p.2) := by
          rw [sq, Finset.sum_mul_sum, Finset.sum_product]
        rw [h2]
        have h3 : ∑ k ∈ Finset.range N,
            ∑ i ∈ Finset.range (k + 1),
              ((motzkin i : ℚ) / 3 ^ i) * ((motzkin (k - i) : ℚ) / 3 ^ (k - i)) =
            ∑ p ∈ (Finset.range N).biUnion (fun k => HasAntidiagonal.antidiagonal k),
              ((motzkin p.1 : ℚ) / 3 ^ p.1) * ((motzkin p.2 : ℚ) / 3 ^ p.2) := by
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => ((motzkin i : ℚ) / 3 ^ i) * ((motzkin j : ℚ) / 3 ^ j))]
          · intro a _ b _ hab
            change Disjoint (HasAntidiagonal.antidiagonal a) (HasAntidiagonal.antidiagonal b)
            rw [Finset.disjoint_left]
            intro p hpa hpb
            rw [HasAntidiagonal.mem_antidiagonal] at hpa hpb
            exact hab (by omega)
        rw [h3]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
        intro p hp
        rw [Finset.mem_biUnion] at hp
        rcases hp with ⟨k, hk, hpk⟩
        rw [Finset.mem_range] at hk
        rw [HasAntidiagonal.mem_antidiagonal] at hpk
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
      set s := ∑ k ∈ Finset.range (N + 1), (motzkin k : ℚ) / 3 ^ k
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun k _ => by positivity
      rw [hsplit]
      nlinarith

private lemma sum_coeff_F_div_three_pow_le (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, coeff j F / 3 ^ (j - 1) ≤ 2 := by
  cases N with
  | zero => simp
  | succ N =>
    have hsplit : ∑ j ∈ Finset.Icc 1 (N + 1), coeff j F / 3 ^ (j - 1) =
        1 + (1 / 3 : ℚ) * ∑ k ∈ Finset.range N, (motzkin k : ℚ) / 3 ^ k := by
      induction N with
      | zero => simp [coeff_F]
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
        rw [coeff_F, if_neg (by omega), if_neg (by omega)]
        simp only [show m + 2 - 2 = m from by omega, show m + 2 - 1 = m + 1 from by omega,
          pow_succ]
        ring
    rw [hsplit]
    linarith [sum_motzkin_div_three_pow_le N]

private lemma coeff_U_eq (n : ℕ) :
    coeff n U = coeff n F + (if n = 0 then 0 else coeff (n - 1) F) +
      3 * (if n = 0 then 0 else coeff (n - 1) K) -
      (if n = 2 then 1 else 0) -
      ∑ i ∈ Finset.range (n + 1), coeff i F * coeff (n - i) K := by
  have h1 : U = F + X * F + 3 * (X * K) - X ^ 2 - F * K := by
    simp [U]
    ring
  rw [h1]
  simp only [map_sub, map_add, coeff_three_mul]
  have hXF : coeff n (X * F) = if n = 0 then 0 else coeff (n - 1) F := by
    cases n <;> simp
  have hXK : coeff n (X * K) = if n = 0 then 0 else coeff (n - 1) K := by
    cases n <;> simp
  have hX2 : coeff n (X ^ 2 : PowerSeries ℚ) = if n = 2 then 1 else 0 := by
    rw [coeff_X_pow]
  rw [hXF, hXK, hX2, coeff_mul_eq_sum]

private lemma coeff_U_zero : coeff 0 U = 0 := by
  simp [coeff_U_eq, coeff_F, coeff_K]

private lemma sum_range_shift {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ k ∈ Finset.range m, f (k + 1) = ∑ j ∈ Finset.Icc 1 m, f j := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private lemma coeff_U_nonneg_ge14 {n : ℕ} (hn : 14 ≤ n) : 0 ≤ coeff n U := by
  rw [coeff_U_eq]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]
  have hF1 : 0 ≤ coeff n F := coeff_F_nonneg n
  have hF2 : 0 ≤ coeff (n - 1) F := coeff_F_nonneg (n - 1)
  have hK1 : coeff (n - 1) K = (catalan (n - 2) : ℚ) := by
    rw [coeff_K, if_neg (by omega), show n - 1 - 1 = n - 2 from by omega]
  rw [hK1]
  have hconv : ∑ i ∈ Finset.range (n + 1), coeff i F * coeff (n - i) K =
      (∑ j ∈ Finset.Icc 1 (n - 2), coeff j F * (catalan (n - 1 - j) : ℚ)) +
      coeff (n - 1) F := by
    rw [Finset.sum_range_succ, coeff_K, if_pos (by omega), mul_zero, add_zero]
    rw [show n = (n - 1) + 1 from by omega, Finset.sum_range_succ, coeff_K,
      if_neg (by omega), show (n - 1) + 1 - (n - 1) - 1 = 0 from by omega,
      catalan_zero, Nat.cast_one, mul_one]
    congr 1
    rw [show n - 1 = (n - 2) + 1 from by omega, Finset.sum_range_succ']
    have h0 : coeff 0 F * coeff ((n - 2) + 1 + 1 - 0) K = 0 := by
      rw [coeff_F, if_pos rfl, zero_mul]
    rw [h0, add_zero, sum_range_shift (fun j => coeff j F * coeff ((n - 2) + 1 + 1 - j) K)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [coeff_K, if_neg (by omega),
      show (n - 2) + 1 + 1 - j - 1 = (n - 2) + 1 + 1 - 1 - j from by omega]
  rw [hconv]
  have hmain_sum : ∑ j ∈ Finset.Icc 1 (n - 2), coeff j F * (catalan (n - 1 - j) : ℚ) ≤
      2 * (catalan (n - 2) : ℚ) := by
    have hterm : ∀ j ∈ Finset.Icc 1 (n - 2),
        coeff j F * (catalan (n - 1 - j) : ℚ) ≤
        (coeff j F / 3 ^ (j - 1)) * (catalan (n - 2) : ℚ) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hcat := catalan_div_three_pow_le (m := n - 2) (k := n - 1 - j)
        (by omega) (by omega) (by omega)
      have hpow : (3 : ℚ) ^ (n - 2) = (3 : ℚ) ^ (j - 1) * (3 : ℚ) ^ (n - 1 - j) := by
        rw [← pow_add]
        congr 1
        omega
      have hcat' : (catalan (n - 1 - j) : ℚ) ≤ (catalan (n - 2) : ℚ) / (3 : ℚ) ^ (j - 1) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := (div_le_div_iff₀ (by positivity) (by positivity)).mp hcat
        rw [hpow] at hmul
        have hpos : (0 : ℚ) < (3 : ℚ) ^ (n - 1 - j) := by positivity
        nlinarith
      have hFj := coeff_F_nonneg j
      calc coeff j F * (catalan (n - 1 - j) : ℚ)
          ≤ coeff j F * ((catalan (n - 2) : ℚ) / (3 : ℚ) ^ (j - 1)) := by gcongr
        _ = (coeff j F / 3 ^ (j - 1)) * (catalan (n - 2) : ℚ) := by ring
    calc ∑ j ∈ Finset.Icc 1 (n - 2), coeff j F * (catalan (n - 1 - j) : ℚ)
        ≤ ∑ j ∈ Finset.Icc 1 (n - 2), (coeff j F / 3 ^ (j - 1)) * (catalan (n - 2) : ℚ) :=
          Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.Icc 1 (n - 2), coeff j F / 3 ^ (j - 1)) * (catalan (n - 2) : ℚ) := by
          rw [← Finset.sum_mul]
      _ ≤ 2 * (catalan (n - 2) : ℚ) := by
          gcongr
          exact sum_coeff_F_div_three_pow_le (n - 2)
  have hlast : coeff (n - 1) F ≤ (catalan (n - 2) : ℚ) := by
    rw [coeff_F, if_neg (by omega), if_neg (by omega)]
    have h := motzkin_le_catalan_succ (n - 3)
    rw [show n - 3 + 1 = n - 2 from by omega] at h
    rw [show n - 1 - 2 = n - 3 from by omega]
    exact_mod_cast h
  linarith

private def motzVal (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k / 2 + 1), k.choose (2 * j) * catVal j

private lemma motzkin_eq_motzVal {k : ℕ} (hk : k ≤ 24) : motzkin k = motzVal k := by
  rw [motzkin, motzVal]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [catalan_eq_catVal j (by omega)]

private def coeffFFast (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 1 else motzVal (n - 2)

private def coeffKFast (n : ℕ) : ℕ :=
  if n = 0 then 0 else catVal (n - 1)

private lemma coeff_F_eq_cast_fast {n : ℕ} (hn : n ≤ 13) : coeff n F = (coeffFFast n : ℚ) := by
  rw [coeff_F, coeffFFast]
  split_ifs
  · simp
  · simp
  · rw [motzkin_eq_motzVal (by omega)]

private lemma coeff_K_eq_cast_fast {n : ℕ} (hn : n ≤ 13) : coeff n K = (coeffKFast n : ℚ) := by
  rw [coeff_K, coeffKFast]
  split_ifs
  · simp
  · rw [catalan_eq_catVal (n - 1) (by omega)]

private lemma coeff_U_nonneg_of_nat_le {n : ℕ} (hn : n ≤ 13)
    (h : (if n = 2 then 1 else 0) +
        ∑ i ∈ Finset.range (n + 1), coeffFFast i * coeffKFast (n - i) ≤
        coeffFFast n + (if n = 0 then 0 else coeffFFast (n - 1)) +
        3 * (if n = 0 then 0 else coeffKFast (n - 1))) :
    0 ≤ coeff n U := by
  rw [coeff_U_eq]
  rw [coeff_F_eq_cast_fast hn]
  have hsum : ∑ i ∈ Finset.range (n + 1), coeff i F * coeff (n - i) K =
      ∑ i ∈ Finset.range (n + 1), (coeffFFast i : ℚ) * (coeffKFast (n - i) : ℚ) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [coeff_F_eq_cast_fast (by omega), coeff_K_eq_cast_fast (by omega)]
  rw [hsum]
  have hF1 : (if n = 0 then 0 else coeff (n - 1) F) =
      ((if n = 0 then 0 else coeffFFast (n - 1) : ℕ) : ℚ) := by
    split_ifs
    · simp
    · exact coeff_F_eq_cast_fast (by omega)
  have hK1 : (if n = 0 then 0 else coeff (n - 1) K) =
      ((if n = 0 then 0 else coeffKFast (n - 1) : ℕ) : ℚ) := by
    split_ifs
    · simp
    · exact coeff_K_eq_cast_fast (by omega)
  have h2 : (if n = 2 then (1 : ℚ) else 0) = ((if n = 2 then 1 else 0 : ℕ) : ℚ) := by
    split_ifs <;> simp
  rw [hF1, hK1, h2]
  have hq : ((if n = 2 then 1 else 0 : ℕ) : ℚ) +
      (∑ i ∈ Finset.range (n + 1), (coeffFFast i : ℚ) * (coeffKFast (n - i) : ℚ)) ≤
      (coeffFFast n : ℚ) + ((if n = 0 then 0 else coeffFFast (n - 1) : ℕ) : ℚ) +
      3 * ((if n = 0 then 0 else coeffKFast (n - 1) : ℕ) : ℚ) := by
    exact_mod_cast h
  linarith

private lemma coeff_U_nonneg (n : ℕ) : 0 ≤ coeff n U := by
  by_cases hn : 14 ≤ n
  · exact coeff_U_nonneg_ge14 hn
  · apply coeff_U_nonneg_of_nat_le (by omega)
    interval_cases n <;> decide

private lemma coeff_K_pow_eight_eight : coeff 8 (K ^ 8) = 1 := by
  have hK8 : K ^ 8 = X ^ 8 * C_ps ^ 8 := by
    simp only [K, mul_pow]
  rw [hK8, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff,
    map_pow, ← coeff_zero_eq_constantCoeff, coeff_C_ps, catalan_zero]
  norm_num

private lemma coeff_S_eq_rec (n : ℕ) :
    coeff n S = 2 * coeff n (K ^ 8) +
      ∑ j ∈ Finset.Icc 1 n, coeff j U * coeff (n - j) S := by
  have h := congrArg (coeff n) one_sub_U_mul_S
  rw [sub_mul, one_mul, map_sub, coeff_two_mul] at h
  have hmul : coeff n (U * S) = ∑ j ∈ Finset.Icc 1 n, coeff j U * coeff (n - j) S := by
    rw [coeff_mul_eq_sum]
    cases n with
    | zero => simp [coeff_U_zero]
    | succ m =>
      rw [Finset.sum_range_succ', coeff_U_zero, zero_mul, add_zero]
      exact sum_range_shift (fun j => coeff j U * coeff (m + 1 - j) S) (m + 1)
  rw [hmul] at h
  linarith

private lemma coeff_S_nonneg : ∀ n, 0 ≤ coeff n S := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff_S_eq_rec]
    have h1 : 0 ≤ 2 * coeff n (K ^ 8) :=
      mul_nonneg (by norm_num) (coeff_pow_nonneg coeff_K_nonneg 8 n)
    have h2 : 0 ≤ ∑ j ∈ Finset.Icc 1 n, coeff j U * coeff (n - j) S := by
      refine Finset.sum_nonneg fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      exact mul_nonneg (coeff_U_nonneg j) (ih (n - j) (by omega))
    linarith

private lemma coeff_S_eight_pos : 0 < coeff 8 S := by
  rw [coeff_S_eq_rec, coeff_K_pow_eight_eight]
  have h2 : 0 ≤ ∑ j ∈ Finset.Icc 1 8, coeff j U * coeff (8 - j) S :=
    Finset.sum_nonneg fun j _ => mul_nonneg (coeff_U_nonneg j) (coeff_S_nonneg (8 - j))
  linarith

private lemma coeff_W_eq_rec (n : ℕ) :
    coeff n W = coeff n S + ∑ j ∈ Finset.Icc 1 n, coeff j T * coeff (n - j) W := by
  have h := congrArg (coeff n) one_sub_T_mul_W
  rw [sub_mul, one_mul, map_sub] at h
  have hmul : coeff n (T * W) = ∑ j ∈ Finset.Icc 1 n, coeff j T * coeff (n - j) W := by
    rw [coeff_mul_eq_sum]
    cases n with
    | zero => simp [coeff_T_zero]
    | succ m =>
      rw [Finset.sum_range_succ', coeff_T_zero, zero_mul, add_zero]
      exact sum_range_shift (fun j => coeff j T * coeff (m + 1 - j) W) (m + 1)
  rw [hmul] at h
  linarith

private lemma coeff_W_nonneg : ∀ n, 0 ≤ coeff n W := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff_W_eq_rec]
    have h1 := coeff_S_nonneg n
    have h2 : 0 ≤ ∑ j ∈ Finset.Icc 1 n, coeff j T * coeff (n - j) W := by
      refine Finset.sum_nonneg fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      exact mul_nonneg (coeff_T_nonneg j) (ih (n - j) (by omega))
    linarith

private lemma coeff_W_pos {n : ℕ} (hn : 8 ≤ n) : 0 < coeff n W := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [coeff_W_eq_rec]
    have h2 : 0 ≤ ∑ j ∈ Finset.Icc 1 8, coeff j T * coeff (8 - j) W :=
      Finset.sum_nonneg fun j _ => mul_nonneg (coeff_T_nonneg j) (coeff_W_nonneg (8 - j))
    linarith [coeff_S_eight_pos]
  | succ m hm ih =>
    rw [coeff_W_eq_rec]
    have h1 : 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr (by omega)
    have hle : coeff 1 T * coeff m W ≤
        ∑ j ∈ Finset.Icc 1 (m + 1), coeff j T * coeff (m + 1 - j) W :=
      Finset.single_le_sum (fun j _ => mul_nonneg (coeff_T_nonneg j) (coeff_W_nonneg _)) h1
    rw [coeff_T_one, one_mul] at hle
    linarith [coeff_S_nonneg (m + 1)]

theorem main_proof : ∀ n : ℕ, 7 < n → 2 * (catalan (n - 1) : ℚ) < a n := by
  intro n hn
  have hW : 0 < coeff n W := coeff_W_pos (by omega)
  have hE : coeff n E = 2 * (catalan (n - 1) : ℚ) := by
    rw [coeff_E, if_neg (by omega), if_neg (by omega)]
  have hsub : coeff n W = a n - coeff n E := by
    simp [W, B, a]
  linarith

end OMA.A348197Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a348197.main :=
  OMA.A348197Proof.main_proof
