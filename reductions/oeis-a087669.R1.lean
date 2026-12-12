import OMAStatements.S_oeis_a087669

/-!
Keep a fixed denominator n and update the numerator A by A ↦ A * (A / n)
with integer division. Each numerator divides the next, so prime powers of n
may be acquired at different times. The early doublings in desk note #776695
handle 2. At an odd prime it suffices to find just one new factor in a future
quotient whenever a required prime power has not yet been acquired.
-/

namespace OMA.R_oeis_a087669_R1

open OMA.S_oeis_a087669

def H1 : Prop :=
  ∀ n e k : ℕ, 0 < n → (2 : ℕ) ^ e ∣ n → e < 2 ^ k →
    (2 : ℕ) ^ e ∣ (fun a : ℕ => a * (a / n))^[k] (2 * n + 1)

def H2 : Prop :=
  ∀ n p e k : ℕ, 0 < n → p.Prime → p ≠ 2 → p ^ e ∣ n →
    ¬ p ^ e ∣ (fun a : ℕ => a * (a / n))^[k] (2 * n + 1) →
    ∃ j : ℕ, k ≤ j ∧ p ∣ ((fun a : ℕ => a * (a / n))^[j] (2 * n + 1)) / n

lemma track (n a k : ℕ) :
    f^[k] ((a : ℚ) / n) =
      (((fun b : ℕ => b * (b / n))^[k] a : ℕ) : ℚ) / n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', f,
      Rat.floor_natCast_div_natCast, Int.ofNat_ediv_ofNat, Int.cast_natCast,
      Nat.cast_mul, div_mul_eq_mul_div]

lemma persist (n a i j : ℕ) (h : i ≤ j) :
    (fun b : ℕ => b * (b / n))^[i] a ∣ (fun b : ℕ => b * (b / n))^[j] a := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact dvd_mul_of_dvd_left ih _

lemma acquire (two : H1) (odd : H2) (n : ℕ) (hn : 0 < n) (p : ℕ) (hp : p.Prime)
    (e : ℕ) (hd : p ^ e ∣ n) :
    ∃ k : ℕ, p ^ e ∣ (fun a : ℕ => a * (a / n))^[k] (2 * n + 1) := by
  by_cases he : p = 2
  · subst p
    exact ⟨e, two n e e hn hd (Nat.lt_two_pow_self)⟩
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih =>
    obtain ⟨k, hk⟩ := ih (dvd_trans (pow_dvd_pow p (Nat.le_succ e)) hd)
    by_cases h : p ^ (e + 1) ∣ (fun a : ℕ => a * (a / n))^[k] (2 * n + 1)
    · exact ⟨k, h⟩
    obtain ⟨j, hkj, hj⟩ := odd n p (e + 1) k hn hp he hd h
    refine ⟨j + 1, ?_⟩
    rw [pow_succ, Function.iterate_succ_apply']
    exact mul_dvd_mul (dvd_trans hk (persist n _ k j hkj)) hj

lemma collect (two : H1) (odd : H2) (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : d ∣ n) :
    ∃ k : ℕ, d ∣ (fun a : ℕ => a * (a / n))^[k] (2 * n + 1) := by
  induction d using Nat.recOnPrimeCoprime with
  | zero => exact (hn.ne' (zero_dvd_iff.mp hd)).elim
  | prime_pow p e hp => exact acquire two odd n hn p hp e hd
  | coprime a b _ _ hab ha hb =>
    obtain ⟨i, hi⟩ := ha (dvd_trans (dvd_mul_right a b) hd)
    obtain ⟨j, hj⟩ := hb (dvd_trans (dvd_mul_left b a) hd)
    exact ⟨max i j, hab.mul_dvd_of_dvd_of_dvd
      (dvd_trans hi (persist n _ i _ (le_max_left i j)))
      (dvd_trans hj (persist n _ j _ (le_max_right i j)))⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087669.main := by
  intro two odd n hn
  obtain ⟨k, q, hq⟩ := collect two odd n hn n (dvd_refl _)
  refine ⟨k, ?_⟩
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [show (2 * (n : ℚ) + 1) = ((2 * n + 1 : ℕ) : ℚ) by push_cast; rfl,
    track, hq, Nat.cast_mul, mul_div_cancel_left₀ _ hnq, Rat.den_natCast]

end OMA.R_oeis_a087669_R1
