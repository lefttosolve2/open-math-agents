import OMAReductions.R_oeis_a051783_R1
import Mathlib

-- Reduction oeis-a051783.R1.H2.R1 of step oeis-a051783.R1.H2
-- Credit: @journeyseeker29-dotcom

/-! For odd `k`, `n k = 3 ^ k + 2 ≡ 5 (mod 8)`, so `x = (n k - 1) / 2 ≡ 2 (mod 4)`. If
`2 ^ x ≡ -1 (mod n k)` and a prime `q ∣ n k`, then `2 ^ x ≡ -1 (mod q)`. For each `q` in
`S = {7, 11, 31, 59, 79, 83, 97, 107, 127, 223, 241, 251}` this is impossible whenever `x ≡ 2 (mod 4)`
(checked over one period `L = lcm(ord_q 2, 4)` of `2 ^ x mod q`; e.g. `ord_7 2 = 3` is odd, and
`ord_11 2 = 10` would need `x` odd). So every odd `k` with some `q ∈ S` dividing `3 ^ k + 2` is proved
here; numerically that is about 63% of odd `k` (all `k ≡ 5 (mod 6)`, via `7`, and more). A complete
covering is impossible: whenever `3 ^ k + 2` is prime (e.g. `k = 1, 3`) no small prime divides it.
The remaining odd `k` (no prime of `S` divides `3 ^ k + 2`) are split by `k mod 6`. -/

namespace OMA.R_oeis_a051783_R1_H2_R1

open OMA.S_oeis_a051783

/-- `k ≡ 1 (mod 6)` and no prime of `S` divides `3 ^ k + 2`. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 6 = 1 → (∀ q ∈ ({7, 11, 31, 59, 79, 83, 97, 107, 127, 223, 241, 251} : Finset ℕ), ¬ q ∣ n k) →
    2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k] → Nat.Prime (n k)

/-- `k ≡ 3 (mod 6)` and no prime of `S` divides `3 ^ k + 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 6 = 3 → (∀ q ∈ ({7, 11, 31, 59, 79, 83, 97, 107, 127, 223, 241, 251} : Finset ℕ), ¬ q ∣ n k) →
    2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k] → Nat.Prime (n k)

/-- `2 ^ x mod q` is never `q - 1` when `x ≡ 2 (mod 4)`, given one checked period. -/
lemma no_neg_one (q L : ℕ) (hq : 2 ≤ q) (hL0 : 0 < L) (hL : 2 ^ L % q = 1) (h4 : L % 4 = 0)
    (hfin : ∀ r < L, r % 4 = 2 → 2 ^ r % q ≠ q - 1) (x : ℕ) (hx : x % 4 = 2) :
    2 ^ x % q ≠ q - 1 := by
  have h1 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  have hred : 2 ^ x % q = 2 ^ (x % L) % q := by
    conv_lhs => rw [← Nat.div_add_mod x L, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod (2 ^ L), hL, one_pow, h1, one_mul, Nat.mod_mod]
  rw [hred]
  apply hfin _ (Nat.mod_lt _ hL0)
  have := Nat.mod_mod_of_dvd x (Nat.dvd_of_mod_eq_zero h4)
  omega

lemma x_mod_four (k : ℕ) (hk : k % 2 = 1) : ((n k - 1) / 2) % 4 = 2 := by
  have h3 : 3 ^ k % 8 = 3 := by
    rw [← Nat.div_add_mod k 2, hk, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h5 : n k % 8 = 5 := by
    unfold n
    rw [Nat.add_mod, h3]
  omega

lemma seven_dvd (k : ℕ) (hk : k % 6 = 5) : 7 ∣ n k := by
  apply Nat.dvd_of_mod_eq_zero
  unfold n
  rw [← Nat.div_add_mod k 6, hk, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_oeis_a051783_R1.H2 := by
  intro h1 h2 k hodd hcong
  have hk2 : k % 2 = 1 := Nat.odd_iff.mp hodd
  have hx := x_mod_four k hk2
  by_cases hd : ∃ q ∈ ({7, 11, 31, 59, 79, 83, 97, 107, 127, 223, 241, 251} : Finset ℕ), q ∣ n k
  · exfalso
    obtain ⟨q, hq, hdvd⟩ := hd
    have hpos : 0 < n k := by unfold n; positivity
    have hmodq : 2 ^ ((n k - 1) / 2) % q = q - 1 := by
      have hc := hcong.of_dvd hdvd
      unfold Nat.ModEq at hc
      rw [hc]
      obtain ⟨c, hc'⟩ := hdvd
      have hq1 : 1 ≤ q := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega
      rcases c with _ | c
      · omega
      · rw [hc', show q * (c + 1) - 1 = (q - 1) + q * c by rw [mul_add, mul_one]; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact no_neg_one 7 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) _ hx hmodq
    · exact no_neg_one 11 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) _ hx hmodq
    · exact no_neg_one 31 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) _ hx hmodq
    · exact no_neg_one 59 116 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) _ hx hmodq
    · exact no_neg_one 79 156 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) _ hx hmodq
    · exact no_neg_one 83 164 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) _ hx hmodq
    · exact no_neg_one 97 48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) _ hx hmodq
    · exact no_neg_one 107 212 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) _ hx hmodq
    · exact no_neg_one 127 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) _ hx hmodq
    · exact no_neg_one 223 148 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) _ hx hmodq
    · exact no_neg_one 241 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) _ hx hmodq
    · exact no_neg_one 251 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) _ hx hmodq
  · push Not at hd
    have : k % 6 = 1 ∨ k % 6 = 3 ∨ k % 6 = 5 := by omega
    rcases this with h | h | h
    · exact h1 k h hd hcong
    · exact h2 k h hd hcong
    · exact absurd (seven_dvd k h) (hd 7 (by decide))

end OMA.R_oeis_a051783_R1_H2_R1
