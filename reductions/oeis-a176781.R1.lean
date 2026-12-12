import OMAStatements.S_oeis_a176781

-- Reduction oeis-a176781.R1 of A176781: Smallest prime prime(i) such that concatenation 2//0_(n)//prime(i) is prime.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a176781_R1

/-- There are arbitrarily late concatenations with at most two prime factors,
counted with multiplicity. -/
def H1 : Prop := Set.Infinite {n : ℕ | (2 * 10 ^ (n + 1) + 3).primeFactorsList.length ≤ 2}

/-- From each such index, one can reach an index in the same family with no
prime divisor congruent to `1` modulo `4`. -/
def H2 : Prop := ∀ n : ℕ, (2 * 10 ^ (n + 1) + 3).primeFactorsList.length ≤ 2 →
  ∃ m : ℕ, n ≤ m ∧ (2 * 10 ^ (m + 1) + 3).primeFactorsList.length ≤ 2 ∧
    ∀ p : ℕ, p.Prime → p ∣ 2 * 10 ^ (m + 1) + 3 → p % 4 ≠ 1

open OMA.S_oeis_a176781 (a)

/-- The decimal suffix `2` is impossible, so `3` is chosen exactly when it works. -/
theorem suffix_three_iff (n : ℕ) : a n = 3 ↔ (2 * 10 ^ (n + 1) + 3).Prime := by
  let candidates : Set ℕ := {p | p.Prime ∧ (2 * 10 ^ (n + (Nat.digits 10 p).length) + p).Prime}
  have hd3 : (Nat.digits 10 3).length = 1 := by decide
  have hd2 : (Nat.digits 10 2).length = 1 := by decide
  change sInf candidates = 3 ↔ _
  constructor
  · intro h
    have hmem := Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ h)
    have hthree : 3 ∈ candidates := h ▸ hmem
    simpa only [candidates, Set.mem_ofPred_eq, hd3] using hthree.2
  · intro h
    have hthree : 3 ∈ candidates := ⟨by decide, by simpa only [hd3] using h⟩
    have hle := Nat.sInf_le hthree
    have hmem := Nat.sInf_mem ⟨3, hthree⟩
    have hp : (sInf candidates).Prime := hmem.1
    have hne : sInf candidates ≠ 2 := by
      intro htwo
      have ht : 2 ∈ candidates := htwo ▸ hmem
      have hpow : 0 < (10 : ℕ) ^ (n + 1) := by positivity
      have hbad : ¬ (2 * 10 ^ (n + 1) + 2).Prime :=
        Nat.not_prime_of_mul_eq (a := 2) (b := 10 ^ (n + 1) + 1) (by ring)
          (by decide) (by omega)
      exact hbad (by simpa only [hd2] using ht.2)
    have hge := hp.two_le
    omega

private theorem value_mod_four (n : ℕ) : (2 * 10 ^ (n + 1) + 3) % 4 = 3 := by
  have heq : 2 * 10 ^ (n + 1) + 3 = 20 * 10 ^ n + 3 := by rw [pow_succ]; ring
  rw [heq]
  omega

private theorem prime_of_short_factorization {v : ℕ} (hv : 1 < v) (hmod : v % 4 = 3)
    (hlen : v.primeFactorsList.length ≤ 2)
    (havoid : ∀ p : ℕ, p.Prime → p ∣ v → p % 4 ≠ 1) : v.Prime := by
  have hv0 : v ≠ 0 := by omega
  have hprod := Nat.prod_primeFactorsList hv0
  have hlenpos : 0 < v.primeFactorsList.length := by
    by_contra! hz
    have hnil : v.primeFactorsList = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hnil] at hprod
    omega
  by_cases hsingle : v.primeFactorsList.length = 1
  · obtain ⟨p, hlist⟩ := List.length_eq_one_iff.mp hsingle
    have hp := Nat.prime_of_mem_primeFactorsList (n := v) (p := p) (by simp [hlist])
    have heq : p = v := by simpa [hlist] using hprod
    exact heq ▸ hp
  · obtain ⟨p, q, hlist⟩ := List.length_eq_two.mp (show v.primeFactorsList.length = 2 by omega)
    have pe := (Nat.mem_primeFactorsList hv0).mp (show p ∈ v.primeFactorsList by simp [hlist])
    have qe := (Nat.mem_primeFactorsList hv0).mp (show q ∈ v.primeFactorsList by simp [hlist])
    have hpeq := havoid p pe.1 pe.2
    have hqeq := havoid q qe.1 qe.2
    have hpq : p * q = v := by simpa [hlist] using hprod
    rw [← hpq, Nat.mul_mod] at hmod
    have hp4 : p % 4 < 4 := Nat.mod_lt _ (by decide)
    have hq4 : q % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize p % 4 = r at hpeq hp4 hmod
    generalize q % 4 = s at hqeq hq4 hmod
    interval_cases r <;> interval_cases s <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176781.main := by
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hN⟩ := h₁.exists_gt N
  obtain ⟨m, hnm, hlen, havoid⟩ := h₂ n hn
  have hpos : 1 < 2 * 10 ^ (m + 1) + 3 := by omega
  exact ⟨m, (suffix_three_iff m).mpr (prime_of_short_factorization hpos (value_mod_four m) hlen havoid),
    hN.trans_le hnm⟩

/-- The original conjecture also supplies both almost-prime conditions. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a176781.main) : H1 ∧ H2 := by
  constructor
  · apply h.mono
    intro n hn
    have hp := (suffix_three_iff n).mp hn
    change (2 * 10 ^ (n + 1) + 3).primeFactorsList.length ≤ 2
    simp [Nat.primeFactorsList_prime hp]
  · intro n _
    obtain ⟨m, hm, hnm⟩ := h.exists_gt n
    have hp := (suffix_three_iff m).mp hm
    refine ⟨m, hnm.le, by simp [Nat.primeFactorsList_prime hp], ?_⟩
    intro p hpp hd
    rw [(Nat.prime_dvd_prime_iff_eq hpp hp).mp hd, value_mod_four]
    decide

end OMA.R_oeis_a176781_R1
