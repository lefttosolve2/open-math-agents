import OMAStatements.S_oeis_a258778

-- Reduction oeis-a258778.R1 of A258778: Least base b >= 2 such that prime(n) is an absolute prime in base b.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a258778_R1

/-- In the `1 mod 4` class, find a leading-one base after excluding the digit `2`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → p % 4 = 1 → ¬ (2 * p - 3).Prime →
    ∃ k : ℕ, 3 ≤ k ∧ k < p - k ∧ (k * (p - k) + 1).Prime

/-- In the `3 mod 4` class, also exclude the base with leading digit `2` and units digit `1`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → p % 4 = 3 → ¬ (2 * p - 3).Prime →
    ¬ (p / 2 + 2).Prime →
    ∃ k : ℕ, 3 ≤ k ∧ k < p - k ∧ (k * (p - k) + 1).Prime

open OMA.S_oeis_a258778

private theorem twoDigits {b lo hi : ℕ} (hb : 2 ≤ b) (hlo : lo < b) (hhi : hi < b)
    (hpos : hi ≠ 0) (hp : (lo + b * hi).Prime) (hr : (hi + b * lo).Prime) :
    IsAbsPrime b (lo + b * hi) := by
  intro l hl
  rw [Nat.digits_add b (by omega) lo hi hlo (Or.inr hpos), Nat.digits_of_lt b hi hpos hhi,
    List.mem_permutations, List.perm_pair] at hl
  rcases hl with rfl | rfl
  · simpa only [Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.mul_zero, Nat.add_zero] using hp
  · simpa only [Nat.ofDigits_cons, Nat.ofDigits_nil, Nat.mul_zero, Nat.add_zero] using hr

private theorem leadingOne {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hk' : k < p - k)
    (hr : (k * (p - k) + 1).Prime) :
    ∃ b : ℕ, 2 ≤ b ∧ b < p - 1 ∧ IsAbsPrime b p := by
  let b := p - k
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hdigits : k + b * 1 = p := by dsimp [b]; omega
  refine ⟨b, hb, by dsimp [b]; omega, ?_⟩
  rw [← hdigits]
  apply twoDigits hb hk' (by omega) (by decide)
  · rwa [hdigits]
  · simpa only [b, Nat.add_comm 1, Nat.mul_comm (p - k) k] using hr

private theorem primeWitness (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ b : ℕ, 2 ≤ b ∧ b < p - 1 ∧ IsAbsPrime b p := by
  by_cases htwo : (2 * p - 3).Prime
  · apply leadingOne hp (k := 2) (by decide) (by omega)
    rwa [show 2 * (p - 2) + 1 = 2 * p - 3 by omega]
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hp11 : 11 ≤ p := by
    by_contra! ht
    have he : p = 5 ∨ p = 7 ∨ p = 9 := by omega
    rcases he with rfl | rfl | rfl
    · exact htwo (by decide)
    · exact htwo (by decide)
    · exact (by decide : ¬ Nat.Prime 9) hp
  by_cases hone : p % 4 = 1
  · obtain ⟨k, hk, hk', hprime⟩ := h1 p hp hp11 hone htwo
    exact leadingOne hp (by omega) hk' hprime
  have hthree : p % 4 = 3 := by omega
  by_cases hswap : (p / 2 + 2).Prime
  · have hpEq : 1 + p / 2 * 2 = p := by omega
    have horiginal : (1 + p / 2 * 2).Prime := by rwa [hpEq]
    have hreversed : (2 + p / 2 * 1).Prime := by
      simpa only [Nat.mul_one, Nat.add_comm 2] using hswap
    have habs : IsAbsPrime (p / 2) (1 + p / 2 * 2) :=
      twoDigits (by omega) (by omega) (by omega) (by decide) horiginal hreversed
    exact ⟨p / 2, by omega, by omega, by simpa only [hpEq] using habs⟩
  · obtain ⟨k, hk, hk', hprime⟩ := h2 p hp hp11 hthree htwo hswap
    exact leadingOne hp (by omega) hk' hprime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258778.main := by
  intro h1 h2 n hn
  have hp : (pr n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hp5 : 5 ≤ pr n := by
    rw [← Nat.nth_prime_two_eq_five]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (show 2 ≤ n - 1 by omega)
  obtain ⟨b, hb, hlt, habs⟩ := primeWitness h1 h2 hp hp5
  exact (Nat.sInf_le (show b ∈ {k : ℕ | 2 ≤ k ∧ IsAbsPrime k (pr n)} from ⟨hb, habs⟩)).trans_lt hlt

end OMA.R_oeis_a258778_R1
