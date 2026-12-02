import OMAStatements.S_mo_212062
import Mathlib

open OMA.S_mo_212062 Finset Filter

namespace MO212062

/-- The `k`-th term: `k! * (n / 2^k)^k`. -/
def f (k n : ℕ) : ℕ := k.factorial * (n / 2 ^ k) ^ k

/-- The sequence `a n = n + ∑_{k ≤ n} k! * (n / 2^k)^k`. -/
def a (n : ℕ) : ℕ := n + ∑ k ∈ range (n + 1), f k n

lemma f_eq_zero {k n : ℕ} (hk : 1 ≤ k) (h : n < 2 ^ k) : f k n = 0 := by
  unfold f
  rw [Nat.div_eq_of_lt h, zero_pow (by omega), mul_zero]

lemma a_ext (n M : ℕ) (hM : n + 1 ≤ M) : a n = n + ∑ k ∈ range M, f k n := by
  unfold a
  congr 1
  apply Finset.sum_subset
  · intro k hk
    rw [mem_range] at hk ⊢
    omega
  · intro k hk hk'
    rw [mem_range] at hk hk'
    apply f_eq_zero (by omega)
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    omega

lemma f_mono (k : ℕ) {m n : ℕ} (h : m ≤ n) : f k m ≤ f k n := by
  unfold f
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_le_div_right h) k)

lemma a_strictMono : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [a_ext n (n + 1 + 1) (by omega)]
  unfold a
  have h : ∑ k ∈ range (n + 1 + 1), f k n ≤ ∑ k ∈ range (n + 1 + 1), f k (n + 1) :=
    Finset.sum_le_sum (fun k _ => f_mono k (Nat.le_succ n))
  omega

lemma a_lower (K : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ K < a n := by
  rw [eventually_atTop]
  refine ⟨2 ^ (K + 1) * (2 * 2 ^ (K + 1)) ^ K + (K + 1), fun n hn => ?_⟩
  have hmpos : 0 < 2 ^ (K + 1) := by positivity
  have hprod : 0 < 2 ^ (K + 1) * (2 * 2 ^ (K + 1)) ^ K := by positivity
  have hx1 : (2 * 2 ^ (K + 1)) ^ K ≤ n / 2 ^ (K + 1) := by
    rw [Nat.le_div_iff_mul_le hmpos]
    calc (2 * 2 ^ (K + 1)) ^ K * 2 ^ (K + 1) = 2 ^ (K + 1) * (2 * 2 ^ (K + 1)) ^ K := by ring
      _ ≤ n := by omega
  have hxpos : 1 ≤ n / 2 ^ (K + 1) :=
    le_trans (Nat.one_le_pow _ _ (by positivity)) hx1
  have hn2 : n < 2 ^ (K + 1) * (n / 2 ^ (K + 1) + 1) := Nat.lt_mul_div_succ n hmpos
  have hn3 : n ≤ 2 * 2 ^ (K + 1) * (n / 2 ^ (K + 1)) := by
    have h4 : 2 ^ (K + 1) * 1 ≤ 2 ^ (K + 1) * (n / 2 ^ (K + 1)) := Nat.mul_le_mul_left _ hxpos
    have h5 : 2 ^ (K + 1) * (n / 2 ^ (K + 1) + 1)
        = 2 ^ (K + 1) * (n / 2 ^ (K + 1)) + 2 ^ (K + 1) * 1 := by ring
    have h6 : 2 * 2 ^ (K + 1) * (n / 2 ^ (K + 1))
        = 2 ^ (K + 1) * (n / 2 ^ (K + 1)) + 2 ^ (K + 1) * (n / 2 ^ (K + 1)) := by ring
    omega
  have h1 : n ^ K ≤ (n / 2 ^ (K + 1)) ^ (K + 1) := by
    calc n ^ K ≤ (2 * 2 ^ (K + 1) * (n / 2 ^ (K + 1))) ^ K := Nat.pow_le_pow_left hn3 K
      _ = (2 * 2 ^ (K + 1)) ^ K * (n / 2 ^ (K + 1)) ^ K := by rw [mul_pow]
      _ ≤ (n / 2 ^ (K + 1)) * (n / 2 ^ (K + 1)) ^ K := Nat.mul_le_mul_right _ hx1
      _ = (n / 2 ^ (K + 1)) ^ (K + 1) := by ring
  have h2 : f (K + 1) n ≤ ∑ k ∈ range (n + 1), f k n :=
    Finset.single_le_sum (f := fun k => f k n) (fun k _ => Nat.zero_le _)
      (mem_range.mpr (by omega))
  have h3 : (n / 2 ^ (K + 1)) ^ (K + 1) ≤ f (K + 1) n := by
    unfold f
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  unfold a
  omega

lemma cube_le_two_pow (L : ℕ) (hL : 11 ≤ L) : (L + 1) ^ 3 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have h1 : 11 * 11 ≤ L * L := Nat.mul_le_mul hL hL
    have h2 : (L + 1 + 1) ^ 3 ≤ 2 * (L + 1) ^ 3 := by nlinarith
    rw [pow_succ 2 L]
    linarith

lemma a_lt (n : ℕ) (hn : 2 ≤ n) : a n < 4 ^ ((Nat.log 2 n + 1) ^ 2) := by
  have hLn : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
  have hsum : ∑ k ∈ range (n + 1), f k n ≤ (Nat.log 2 n + 1) * n ^ (2 * Nat.log 2 n) := by
    have h1 : ∑ k ∈ range (Nat.log 2 n + 1), f k n = ∑ k ∈ range (n + 1), f k n := by
      apply Finset.sum_subset
      · intro k hk
        rw [mem_range] at hk ⊢
        omega
      · intro k hk hk'
        rw [mem_range] at hk hk'
        have hk2 : Nat.log 2 n < k := by omega
        exact f_eq_zero (by omega) (Nat.lt_pow_of_log_lt (by norm_num) hk2)
    rw [← h1]
    calc ∑ k ∈ range (Nat.log 2 n + 1), f k n
        ≤ ∑ _k ∈ range (Nat.log 2 n + 1), n ^ (2 * Nat.log 2 n) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [mem_range] at hk
          unfold f
          calc k.factorial * (n / 2 ^ k) ^ k ≤ k ^ k * n ^ k :=
                Nat.mul_le_mul (Nat.factorial_le_pow k)
                  (Nat.pow_le_pow_left (Nat.div_le_self _ _) k)
            _ ≤ n ^ k * n ^ k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k)
            _ = n ^ (2 * k) := by rw [← pow_add]; congr 1; omega
            _ ≤ n ^ (2 * Nat.log 2 n) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (Nat.log 2 n + 1) * n ^ (2 * Nat.log 2 n) := by
          rw [sum_const, card_range, smul_eq_mul]
  have h2 : a n ≤ n ^ (2 * Nat.log 2 n + 2) := by
    unfold a
    have e1 : n ^ (2 * Nat.log 2 n + 1) = n * n ^ (2 * Nat.log 2 n) := by ring
    have e2 : n ^ (2 * Nat.log 2 n + 2) = n * n ^ (2 * Nat.log 2 n + 1) := by ring
    have h3 : (Nat.log 2 n + 1) * n ^ (2 * Nat.log 2 n) ≤ n * n ^ (2 * Nat.log 2 n) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : n ≤ n ^ (2 * Nat.log 2 n + 1) := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ (2 * Nat.log 2 n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : 2 * n ^ (2 * Nat.log 2 n + 1) ≤ n * n ^ (2 * Nat.log 2 n + 1) :=
      Nat.mul_le_mul_right _ hn
    omega
  have h6 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  calc a n ≤ n ^ (2 * Nat.log 2 n + 2) := h2
    _ < (2 ^ (Nat.log 2 n + 1)) ^ (2 * Nat.log 2 n + 2) := Nat.pow_lt_pow_left h6 (by omega)
    _ = 4 ^ ((Nat.log 2 n + 1) ^ 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
        congr 1
        ring

lemma a_upper (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (a n : ℝ) < (1 + ε) ^ n := by
  rw [eventually_atTop]
  refine ⟨2 ^ (max 11 ⌈3 / ε⌉₊), fun n hn => ?_⟩
  have h11 : 11 ≤ max 11 ⌈3 / ε⌉₊ := le_max_left _ _
  have hce : ⌈3 / ε⌉₊ ≤ max 11 ⌈3 / ε⌉₊ := le_max_right _ _
  have hn2 : 2 ≤ n := by
    have h : 2 ^ 1 ≤ 2 ^ (max 11 ⌈3 / ε⌉₊) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hLL : max 11 ⌈3 / ε⌉₊ ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have hcube : (Nat.log 2 n + 1) ^ 3 ≤ 2 ^ Nat.log 2 n := cube_le_two_pow _ (by omega)
  have hpowL : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hsqpos : 0 < (Nat.log 2 n + 1) ^ 2 := by positivity
  have hq1 : Nat.log 2 n + 1 ≤ 2 ^ Nat.log 2 n / (Nat.log 2 n + 1) ^ 2 := by
    rw [Nat.le_div_iff_mul_le hsqpos]
    calc (Nat.log 2 n + 1) * (Nat.log 2 n + 1) ^ 2 = (Nat.log 2 n + 1) ^ 3 := by ring
      _ ≤ 2 ^ Nat.log 2 n := hcube
  have hq2 : 2 ^ Nat.log 2 n / (Nat.log 2 n + 1) ^ 2 * (Nat.log 2 n + 1) ^ 2 ≤ n :=
    le_trans (Nat.div_mul_le_self _ _) hpowL
  have h3 : (3 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * ε := by
    have h4 : 3 / ε ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
      calc 3 / ε ≤ ((⌈3 / ε⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
        _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : ⌈3 / ε⌉₊ ≤ Nat.log 2 n + 1)
    exact (div_le_iff₀ hε).mp h4
  have h5 : (4 : ℝ) ≤ (1 + ε) ^ (2 ^ Nat.log 2 n / (Nat.log 2 n + 1) ^ 2) := by
    have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε)
      (2 ^ Nat.log 2 n / (Nat.log 2 n + 1) ^ 2)
    have h6 : ((Nat.log 2 n + 1 : ℕ) : ℝ) * ε
        ≤ ((2 ^ Nat.log 2 n / (Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) * ε := by
      apply mul_le_mul_of_nonneg_right _ hε.le
      exact_mod_cast hq1
    linarith
  have h7 : (a n : ℝ) < (4 : ℝ) ^ ((Nat.log 2 n + 1) ^ 2) := by
    exact_mod_cast a_lt n hn2
  calc (a n : ℝ) < (4 : ℝ) ^ ((Nat.log 2 n + 1) ^ 2) := h7
    _ ≤ ((1 + ε) ^ (2 ^ Nat.log 2 n / (Nat.log 2 n + 1) ^ 2)) ^ ((Nat.log 2 n + 1) ^ 2) :=
        pow_le_pow_left₀ (by norm_num) h5 _
    _ = (1 + ε) ^ (2 ^ Nat.log 2 n / (Nat.log 2 n + 1) ^ 2 * (Nat.log 2 n + 1) ^ 2) := by
        rw [← pow_mul]
    _ ≤ (1 + ε) ^ n := pow_le_pow_right₀ (by linarith) hq2

lemma a_periodic (p : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, 0 < t ∧ ∀ n : ℕ, a (n + t) ≡ a n [MOD p] := by
  refine ⟨p * 2 ^ p, Nat.mul_pos hp.pos (by positivity), fun n => ?_⟩
  rw [a_ext n (n + p * 2 ^ p + 1) (by omega)]
  unfold a
  apply Nat.ModEq.add
  · show (n + p * 2 ^ p) % p = n % p
    exact Nat.add_mul_mod_self_left _ _ _
  · have key : ∀ k ∈ range (n + p * 2 ^ p + 1), f k (n + p * 2 ^ p) % p = f k n % p := by
      intro k _
      by_cases hk : p ≤ k
      · have hd : p ∣ k.factorial := (Nat.Prime.dvd_factorial hp).mpr hk
        have h1 : ∀ m, f k m % p = 0 := fun m =>
          Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right hd _)
        rw [h1, h1]
      · have e0 : 2 ^ p = 2 ^ k * 2 ^ (p - k) := by
          rw [← pow_add]; congr 1; omega
        have e1 : p * 2 ^ p = 2 ^ k * (p * 2 ^ (p - k)) := by
          rw [e0]; ring
        have e2 : (n + p * 2 ^ p) / 2 ^ k = n / 2 ^ k + p * 2 ^ (p - k) := by
          rw [e1]; exact Nat.add_mul_div_left _ _ (by positivity)
        have h2 : (n / 2 ^ k + p * 2 ^ (p - k)) ≡ n / 2 ^ k [MOD p] :=
          Nat.add_mul_mod_self_left _ _ _
        have h3 : f k (n + p * 2 ^ p) ≡ f k n [MOD p] := by
          unfold f
          rw [e2]
          exact Nat.ModEq.mul_left _ (Nat.ModEq.pow k h2)
        exact h3
    show (∑ k ∈ range (n + p * 2 ^ p + 1), f k (n + p * 2 ^ p)) % p
        = (∑ k ∈ range (n + p * 2 ^ p + 1), f k n) % p
    calc (∑ k ∈ range (n + p * 2 ^ p + 1), f k (n + p * 2 ^ p)) % p
        = (∑ k ∈ range (n + p * 2 ^ p + 1), f k (n + p * 2 ^ p) % p) % p :=
          Finset.sum_nat_mod _ _ _
      _ = (∑ k ∈ range (n + p * 2 ^ p + 1), f k n % p) % p := by
          rw [Finset.sum_congr rfl key]
      _ = (∑ k ∈ range (n + p * 2 ^ p + 1), f k n) % p := (Finset.sum_nat_mod _ _ _).symm

end MO212062

theorem OMA.solution : type_of% @OMA.S_mo_212062.main :=
  ⟨MO212062.a, MO212062.a_strictMono, MO212062.a_lower, MO212062.a_upper, 0,
    fun p _ hp => MO212062.a_periodic p hp⟩
