import OMAReductions.R_oeis_a351228_R1
import Mathlib.Data.Nat.Prime.Nth
-- OEIS A351228, Antti Karttunen; bounded reduction by @theopavlove. LocalSymmetry evaluates the four contributing primorial digits and checks the finite arithmetic-derivative comparison in Lean. OpenAI Codex, gpt-6.2-astra.

open OMA.S_oeis_a351228

private def four (n : ℕ) : ℕ :=
  2^(n%2) * (3^(n/2%3) * (5^(n/2/3%5) * 7^(n/2/3/5%7)))

private theorem emptyFuelArg (f i : ℕ) : pe f i 0 = 1 := by
  cases f <;> simp [pe]

private theorem digitStep (f i n : ℕ) : pe (f+1) i n =
    Nat.nth Nat.Prime i ^ (n % Nat.nth Nat.Prime i) * pe f (i+1) (n / Nat.nth Nat.Prime i) := by
  by_cases h : n = 0
  · subst n
    simp [emptyFuelArg]
  · simp [pe,h]

private theorem four_exact (n : ℕ) (hn : n ≤ 100) : A276086 n = four n := by
  by_cases big : 4 ≤ n
  swap
  · interval_cases n <;> norm_num [A276086,four,pe,Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three,Nat.nth_prime_two_eq_five]
  obtain ⟨f,rfl⟩ : ∃ f, n=f+4 := ⟨n-4, by omega⟩
  unfold A276086
  rw [digitStep, Nat.nth_prime_zero_eq_two, digitStep, Nat.nth_prime_one_eq_three,
    digitStep, Nat.nth_prime_two_eq_five, digitStep, Nat.nth_prime_three_eq_seven]
  have zero : (f+4)/2/3/5/7 = 0 := by omega
  rw [zero,emptyFuelArg,Nat.mul_one]
  rfl

theorem OMA.solution : OMA.R_oeis_a351228_R1.H1 := by
  intro k hk
  rw [four_exact k hk]
  have cert : ∀ i : Fin 101, (ad i.val = four i.val ↔ i.val = 6) := by decide +kernel
  exact cert ⟨k, by omega⟩
