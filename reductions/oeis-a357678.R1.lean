import OMAStatements.S_oeis_a357678

-- Reduction oeis-a357678.R1 of A357678: 10^n + 1 is prime exactly for n = 0, 1, 2.
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The primes `10 ^ n + 1`

`2`, `11` and `101` are prime. If `n = m * d` with `d > 1` odd, then `10 ^ m + 1` is a proper divisor
of `10 ^ n + 1` (`odd_factor`), so for `n > 2` only the generalized Fermat numbers `10 ^ 2 ^ t + 1`
with `t ≥ 2` remain. They are split exactly as in the reduction `oeis-a309358.R1`: explicit prime
factors are known for `2 ≤ t < 10` (`H2`), and the general case is open (`H1`).
-/

namespace OMA.R_oeis_a357678_R1

/-- Open tail: the generalized Fermat numbers `10 ^ 2 ^ t + 1`, `t ≥ 10`, are composite. -/
def H1 : Prop := ∀ t : ℕ, 10 ≤ t → ¬ (10 ^ 2 ^ t + 1).Prime

/-- Finite range: `10 ^ 2 ^ t + 1` is composite for `2 ≤ t < 10`. -/
def H2 : Prop := ∀ t : ℕ, 2 ≤ t → t < 10 → ¬ (10 ^ 2 ^ t + 1).Prime

lemma odd_factor (m d : ℕ) (hm : 0 < m) (hd : Odd d) (h1 : 1 < d) : ¬ (10 ^ (m * d) + 1).Prime := by
  have hdvd : 10 ^ m + 1 ∣ 10 ^ (m * d) + 1 := by
    have h := Odd.nat_add_dvd_pow_add_pow (10 ^ m) 1 hd
    rwa [one_pow, ← pow_mul] at h
  refine Nat.not_prime_of_dvd_of_lt hdvd ?_ ?_
  · have : 0 < 10 ^ m := by positivity
    omega
  · have : 10 ^ m < 10 ^ (m * d) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
    omega

lemma core (h1 : H1) (h2 : H2) (k : ℕ) (hk : 2 < k) : ¬ (10 ^ k + 1).Prime := by
  obtain ⟨t, d, hd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  rcases Nat.lt_or_ge 1 d with h | h
  · exact odd_factor (2 ^ t) d (by positivity) hd h
  · obtain rfl : d = 1 := by
      obtain ⟨c, rfl⟩ := hd
      omega
    rw [mul_one] at hk ⊢
    have ht : 2 ≤ t := by
      by_contra hc
      have h01 : t = 0 ∨ t = 1 := by omega
      rcases h01 with rfl | rfl <;> norm_num at hk
    rcases Nat.lt_or_ge t 10 with hlt | hge
    · exact h2 t ht hlt
    · exact h1 t hge

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357678.main := by
  intro h1 h2
  ext n
  constructor
  · intro hp
    change (10 ^ n + 1).Prime at hp
    by_contra hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    exact core h1 h2 n (by omega) hp
  · rintro (rfl | rfl | rfl) <;>
    · change Nat.Prime _
      norm_num

end OMA.R_oeis_a357678_R1
