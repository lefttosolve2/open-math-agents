import OMAStatements.S_oeis_a258073
import Mathlib

/-!
# A258073: every number `1 + 78557 · 2ⁿ` is composite

Selfridge's covering set `{3, 5, 7, 13, 19, 37, 73}`:

1. For each of these primes `p`, the multiplicative order of `2` modulo `p` divides `36`
   (the orders are `2, 4, 3, 12, 18, 36, 9`), so `2^36 ≡ 1 (mod p)` and `1 + 78557 · 2ⁿ` modulo
   `p` depends only on `n mod 36`.
2. A finite check of the residues `r = 0, …, 35` shows that for each `r` one of the seven primes
   divides `1 + 78557 · 2^r`.
3. Hence some `p` in the set divides `1 + 78557 · 2ⁿ`, and since `1 + 78557 · 2ⁿ ≥ 78558 > 73 ≥ p`,
   the divisor is proper and the number is not prime.
-/

namespace OMA.S_oeis_a258073

/-- The covering set. -/
def cover : List ℕ := [3, 5, 7, 13, 19, 37, 73]

/-- Step 2: every residue class modulo `36` is covered by one of the seven primes. -/
lemma residues : ∀ r < 36, ∃ p ∈ cover, (1 + 78557 * 2 ^ r) % p = 0 := by decide

/-- Step 1: modulo any `p` in the cover, `2^36 ≡ 1`, so the term only depends on `n mod 36`. -/
lemma reduce (p : ℕ) (hp : p ∈ cover) (n : ℕ) :
    (1 + 78557 * 2 ^ n) % p = (1 + 78557 * 2 ^ (n % 36)) % p := by
  have h36 : 2 ^ 36 % p = 1 := by
    simp only [cover, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hn : 2 ^ n = (2 ^ 36) ^ (n / 36) * 2 ^ (n % 36) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [hn, Nat.add_mod, Nat.mul_mod, Nat.mul_mod ((2 ^ 36) ^ (n / 36)), Nat.pow_mod, h36,
    one_pow, Nat.one_mod_eq_one.mpr ?_]
  · conv_rhs => rw [Nat.add_mod, Nat.mul_mod]
    simp [Nat.mod_mod]
  · simp only [cover, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.S_oeis_a258073

open OMA.S_oeis_a258073 in
theorem OMA.solution : type_of% @OMA.S_oeis_a258073.main := by
  intro n hprime
  -- step 2 for the residue r = n mod 36, transported to n by step 1
  obtain ⟨p, hp, hdiv⟩ := residues (n % 36) (Nat.mod_lt _ (by norm_num))
  have hdvd : p ∣ a n := by
    unfold a
    exact Nat.dvd_of_mod_eq_zero ((reduce p hp n).trans hdiv)
  -- step 3: p is a proper divisor, since 2 ≤ p ≤ 73 < a n
  have hp2 : 2 ≤ p ∧ p ≤ 73 := by
    simp only [cover, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hbig : 73 < a n := by
    unfold a
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  rcases (Nat.dvd_prime hprime).mp hdvd with h | h <;> omega
