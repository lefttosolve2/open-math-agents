import OMAStatements.S_oeis_a096127
import Mathlib

open Nat Finset

-- Count partitions of m*k objects into m unordered blocks of size k.
private lemma blocks (m k : ℕ) (hk : 0 < k) :
    k.factorial ^ m * m.factorial ∣ (m*k).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : m + 1 ∣ (m*k + k).choose k := by
      refine ⟨(m*k + k - 1).choose (k - 1), ?_⟩
      have h := Nat.add_one_mul_choose_eq (m*k + k - 1) (k - 1)
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hk] at h
      apply Nat.eq_of_mul_eq_mul_right hk
      rw [← h]
      ring
    rw [Nat.succ_mul, ← Nat.add_choose_mul_factorial_mul_factorial (m*k) k,
      pow_succ, factorial_succ m]
    refine dvd_trans (dvd_of_eq ?_) (mul_dvd_mul (mul_dvd_mul step ih) (dvd_refl k.factorial))
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a096127.main := by
  intro n hn _ hmax
  by_contra h
  apply hmax
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp he
  -- For each prime, split n into two nonempty parts without losing a p-factor.
  obtain ⟨k, hk, hpk⟩ : ∃ k ∈ Icc 1 (n-1), ¬ p ∣ n.choose k := by
    by_contra! hall
    have hd := Finset.dvd_gcd hall
    rw [Choose.gcd_choose_eq_one_of_not_isPrimePow hn h] at hd
    exact hp.not_dvd_one hd
  obtain ⟨hk₀, hk₁⟩ := mem_Icc.mp hk
  have hc := (hp.coprime_iff_not_dvd.mpr hpk).pow e n
  apply hc.dvd_of_dvd_mul_right
  apply he.trans
  -- Each block partition supplies one extra n! in the product.
  have hd := (mul_dvd_mul (blocks n k hk₀) (blocks n (n-k) (by omega))).trans
    (factorial_mul_factorial_dvd_factorial_add _ _)
  rw [← mul_add, Nat.add_sub_of_le (by omega : k ≤ n), ← sq] at hd
  apply dvd_trans _ (mul_dvd_mul hd (dvd_refl (n.choose k ^ n)))
  apply dvd_of_eq
  have eq := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
  rw [pow_add, ← eq]
  simp only [mul_pow]
  ring
