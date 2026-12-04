import OMAReductions.R_oeis_a136958_R1_H1_R1

namespace OMA.R_oeis_a136958_R1_H1_R1

open OMA.R_oeis_a136958_R1 (uses_last uses_div)
open OMA.S_oeis_a136958 (UsesDigits0478)

theorem quotient_digit_allowed (n i : ℕ) (h : UsesDigits0478 n) :
    n / 10 ^ i % 10 ∈ ({0, 4, 7, 8} : Finset ℕ) := by
  induction i generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [hn]
    · simpa [Finset.mem_insert, Finset.mem_singleton] using
        uses_last n (Nat.pos_of_ne_zero hn) h
  | succ i ih =>
    by_cases hn : n = 0
    · simp [hn]
    · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih (n / 10) (uses_div n (Nat.pos_of_ne_zero hn) h)

def ending88 (hundreds thousands : ℕ) : ℕ :=
  1000 * thousands + 100 * hundreds + 88

theorem check_ending88 :
    ∀ hundreds thousands : ({0, 4, 7, 8} : Finset ℕ),
      let k := ending88 hundreds thousands
      let square := k ^ 2 % 10000
      square / 100 % 10 ∈ ({0, 4, 7, 8} : Finset ℕ) →
      square / 1000 % 10 ∈ ({0, 4, 7, 8} : Finset ℕ) →
      k = 88 := by
  decide +kernel

end OMA.R_oeis_a136958_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a136958_R1_H1_R1.H1 := by
  open OMA.R_oeis_a136958_R1_H1_R1 in
  intro k ⟨hk, hsq⟩ h88
  have hres : k % 10000 = ending88 (k / 100 % 10) (k / 1000 % 10) := by
    unfold ending88
    omega
  have hmod : k ^ 2 % 10000 = (k % 10000) ^ 2 % 10000 := by
    simpa only [pow_two] using Nat.mul_mod k k 10000
  rw [hres] at hmod
  have h100 : k ^ 2 % 10000 / 100 % 10 ∈ ({0, 4, 7, 8} : Finset ℕ) := by
    have heq : k ^ 2 % 10000 / 100 % 10 = k ^ 2 / 10 ^ 2 % 10 := by omega
    rw [heq]
    exact quotient_digit_allowed _ _ hsq
  have h1000 : k ^ 2 % 10000 / 1000 % 10 ∈ ({0, 4, 7, 8} : Finset ℕ) := by
    have heq : k ^ 2 % 10000 / 1000 % 10 = k ^ 2 / 10 ^ 3 % 10 := by omega
    rw [heq]
    exact quotient_digit_allowed _ _ hsq
  rw [hmod] at h100 h1000
  rw [hres]
  exact check_ending88
    ⟨k / 100 % 10, quotient_digit_allowed _ 2 hk⟩
    ⟨k / 1000 % 10, quotient_digit_allowed _ 3 hk⟩ h100 h1000
