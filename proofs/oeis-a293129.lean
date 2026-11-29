import OMAStatements.S_oeis_a293129
import Mathlib

/-!
# Proof of OEIS A293129: a(2^n + 1) = 1 for all n ≥ 1

For e = 2 * (2^n + 1) - 1 = 2^(n + 1) + 1 with n ≥ 1, every summand in both
`positiveCoeff m e` and `negativeCoeff m e` vanishes for all m ≥ 1, because any
matching exponent would force an odd divisor of 2^(n + 1) to either exceed 1 or
yield k + 1 = 2^(n + 1) ≥ 4 while k < 3.
-/

namespace OMA.Proof_oeis_a293129

open Finset OMA.S_oeis_a293129

private lemma odd_dvd_two_pow_eq_one {d r : ℕ} (hodd : d % 2 = 1) (hdvd : d ∣ 2 ^ r) :
    d = 1 := by
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨k, _, rfl⟩
  cases k with
  | zero => rfl
  | succ k => simp [pow_succ] at hodd

private lemma positiveCoeff_eq_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    positiveCoeff m (2 ^ (n + 1) + 1) = 0 := by
  unfold positiveCoeff
  rw [Finset.sum_eq_zero, zero_div]
  intro k hk
  rw [Finset.mem_range] at hk
  rw [if_neg]
  intro heq
  have hmul : (2 * m - 1) * (k + 1) = 2 ^ (n + 1) := by
    have h1 : (2 * m - 1) + k * (2 * m - 1) = 2 ^ (n + 1) := by omega
    linarith
  have h1 : 2 * m - 1 = 1 := odd_dvd_two_pow_eq_one (by omega) ⟨k + 1, hmul.symm⟩
  rw [h1, one_mul] at hmul
  have hpow : 4 ≤ 2 ^ (n + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma negativeCoeff_eq_zero {m n : ℕ} (hm : 1 ≤ m) :
    negativeCoeff m (2 ^ (n + 1) + 1) = 0 := by
  unfold negativeCoeff
  rw [Finset.sum_eq_zero, zero_div]
  intro k _
  rw [if_neg]
  intro heq
  have h4 : 4 * m ^ 2 = (2 * m + 1) * (2 * m - 1) + 1 := by
    zify [show 1 ≤ 2 * m by omega]
    ring
  have hmul : (2 * m + 1) * (2 * m - 1 + k) = 2 ^ (n + 1) := by linarith
  have h1 : 2 * m + 1 = 1 := odd_dvd_two_pow_eq_one (by omega) ⟨2 * m - 1 + k, hmul.symm⟩
  omega

end OMA.Proof_oeis_a293129

theorem OMA.solution : type_of% @OMA.S_oeis_a293129.main := by
  intro n hn
  unfold OMA.S_oeis_a293129.a
  have he : 2 * (2 ^ n + 1) - 1 = 2 ^ (n + 1) + 1 := by
    rw [pow_succ]
    omega
  simp only [he]
  have hsum :
      ∑ m ∈ Finset.Icc 1 (2 ^ (n + 1) + 1),
        (OMA.S_oeis_a293129.positiveCoeff m (2 ^ (n + 1) + 1) +
          OMA.S_oeis_a293129.negativeCoeff m (2 ^ (n + 1) + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [OMA.Proof_oeis_a293129.positiveCoeff_eq_zero hm1 hn,
      OMA.Proof_oeis_a293129.negativeCoeff_eq_zero hm1, add_zero]
  rw [hsum, mul_zero, sub_zero]
