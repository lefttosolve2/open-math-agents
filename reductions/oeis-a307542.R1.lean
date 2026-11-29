import OMAStatements.S_oeis_a307542

-- Reduction oeis-a307542.R1 of A307542: even k whose least prime p with k - p prime satisfies k - p < p^2.
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: 63274 is a term. Its least Goldbach prime is 293 (63274 - 293 = 62981 is prime, and for
-- every prime q < 293 the number 63274 - q has a divisor in [2, 252]), and 62981 < 293^2.
-- What remains: no even k > 63274 is a term, split into a finite range (H1) and the tail (H2).

namespace OMA.R_oeis_a307542_R1

open OMA.S_oeis_a307542

/-- Finite range: for even `63274 < k < 10^7`, the least Goldbach prime `p` of `k` has `p^2 ≤ k - p`. -/
def H1 : Prop :=
  ∀ k : ℕ, 63274 < k → k < 10 ^ 7 → Even k → ∀ p : ℕ,
    IsLeast {q : ℕ | q.Prime ∧ (k - q).Prime} p → p ^ 2 ≤ k - p

/-- Tail: for even `k ≥ 10^7`, the least Goldbach prime `p` of `k` has `p^2 ≤ k - p`. -/
def H2 : Prop :=
  ∀ k : ℕ, 10 ^ 7 ≤ k → Even k → ∀ p : ℕ,
    IsLeast {q : ℕ | q.Prime ∧ (k - q).Prime} p → p ^ 2 ≤ k - p

theorem fin_check : ∀ q < 293, q.Prime → ∃ d < 253, 2 ≤ d ∧ (63274 - q) % d = 0 := by
  decide +kernel

theorem least_293 : IsLeast (goldbachPrimes 63274) 293 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rintro q ⟨hq, hq'⟩
  by_contra hlt
  obtain ⟨d, hd, h2, hmod⟩ := fin_check q (not_le.mp hlt) hq
  have hdvd : d ∣ 63274 - q := Nat.dvd_of_mod_eq_zero hmod
  have hq2 := hq.two_le
  exact Nat.not_prime_of_dvd_of_lt hdvd h2 (by omega) hq'

theorem mem_63274 : 63274 ∈ S :=
  ⟨by decide, 293, least_293, by norm_num⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307542.main := by
  intro h1 h2
  refine ⟨mem_63274, ?_⟩
  rintro k ⟨hk, p, hp, hlt⟩
  by_contra hle
  have hgt : 63274 < k := not_le.mp hle
  have := if hs : k < 10 ^ 7 then h1 k hgt hs hk p hp else h2 k (not_lt.mp hs) hk p hp
  omega

end OMA.R_oeis_a307542_R1
