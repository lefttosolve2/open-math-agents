import OMAStatements.S_oeis_a397323
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

-- Reduction oeis-a397323.R1 of A397323: a(1) = 1; for n > 1, a(n) is the smallest unused number placed on a hexagon spiral that has a common factor with any earlier term 
-- Credit: @tygyh
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a397323_R1

def H1 : Prop :=
  ∃ a : ℕ → ℕ, a 0 = 1 ∧
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | OMA.S_oeis_a397323.Eligible a n v} (a n)) ∧
    (∀ p : ℕ, Nat.Prime p → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧
      ∀ j : ℕ, 0 < j → j < n →
        OMA.S_oeis_a397323.Adjacent
          (OMA.S_oeis_a397323.position j) (OMA.S_oeis_a397323.position n) → p ∣ a j)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 1 →
    (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | OMA.S_oeis_a397323.Eligible a n v} (a n)) →
    (∀ p : ℕ, Nat.Prime p → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧
      ∀ j : ℕ, 0 < j → j < n →
        OMA.S_oeis_a397323.Adjacent
          (OMA.S_oeis_a397323.position j) (OMA.S_oeis_a397323.position n) → p ∣ a j) →
    ∀ v : ℕ, 0 < v → ∃ n : ℕ, a n = v

theorem H2_proof : H2 := by
  intro a ha0 hleast hcoverage
  have boundedOccurrences : ∀ v : ℕ, ∃ N : ℕ,
      ∀ m : ℕ, 0 < m → m ≤ v → ∃ k : ℕ, k < N ∧ a k = m := by
    intro v
    induction v using Nat.strong_induction_on with
    | h v ih =>
      by_cases hv0 : v = 0
      · subst v
        refine ⟨0, ?_⟩
        intro m hm hmle
        omega
      · have hvpos : 0 < v := by omega
        by_cases hv1 : v = 1
        · subst v
          refine ⟨1, ?_⟩
          intro m hm hmle
          have hm1 : m = 1 := by omega
          subst m
          exact ⟨0, by omega, ha0⟩
        · have hvgt : 1 < v := by omega
          obtain ⟨N, hN⟩ := ih (v - 1) (by omega)
          by_cases hfound : ∃ k : ℕ, a k = v
          · obtain ⟨k, hk⟩ := hfound
            refine ⟨max N (k + 1), ?_⟩
            intro m hm hmle
            by_cases hmv : m = v
            · subst m
              exact ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right N (k + 1)), hk⟩
            · have hmlt : m < v := by omega
              obtain ⟨l, hlN, hlm⟩ := hN m hm (by omega)
              exact ⟨l, lt_of_lt_of_le hlN (le_max_left N (k + 1)), hlm⟩
          · obtain ⟨p, hp, hpv⟩ := Nat.exists_prime_and_dvd (by omega)
            obtain ⟨n, hnN, hnpos, hcover⟩ := hcoverage p hp N
            have hvEligible : OMA.S_oeis_a397323.Eligible a n v := by
              refine ⟨hvpos, ?_, ?_⟩
              · intro j hj heq
                exact hfound ⟨j, heq⟩
              · intro j hjpos hjlt hAdj
                have hpj := hcover j hjpos hjlt hAdj
                have hdiv : p ∣ Nat.gcd v (a j) := Nat.dvd_gcd hpv hpj
                have hgcdpos : 0 < Nat.gcd v (a j) :=
                  Nat.gcd_pos_of_pos_left (a j) hvpos
                exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hgcdpos hdiv)
            have hleastn := hleast n hnpos
            have hle : a n ≤ v := hleastn.2 hvEligible
            have hself : OMA.S_oeis_a397323.Eligible a n (a n) := hleastn.1
            have hge : v ≤ a n := by
              by_contra hlt
              obtain ⟨k, hkN, hkval⟩ := hN (a n) hself.1 (by omega)
              have hkn : k < n := lt_of_lt_of_le hkN hnN
              exact hself.2.1 k hkn hkval
            have hvalue : a n = v := le_antisymm hle hge
            refine ⟨n + 1, ?_⟩
            intro m hm hmle
            by_cases hmv : m = v
            · subst m
              exact ⟨n, by omega, hvalue⟩
            · have hmlt : m < v := by omega
              obtain ⟨k, hkN, hkm⟩ := hN m hm (by omega)
              exact ⟨k, by omega, hkm⟩
  intro v hv
  obtain ⟨N, hN⟩ := boundedOccurrences v
  obtain ⟨n, _, hn⟩ := hN v hv (le_rfl)
  exact ⟨n, hn⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397323.main := by
  rintro ⟨a, ha0, hleast, hcoverage⟩ h2
  refine ⟨a, ha0, hleast, ?_⟩
  exact h2 a ha0 hleast hcoverage

end OMA.R_oeis_a397323_R1
