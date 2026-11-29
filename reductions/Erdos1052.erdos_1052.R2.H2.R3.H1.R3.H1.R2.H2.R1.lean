import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2

/-!
# 2-Adic Order Lock, Odd-Order Elimination (`73, 337, 601`), and Euler Criterion for `R2.H2.R3.H1.R3.H1.R2.H2`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H2` (bounding the multiplicity of
`q % 24 = 1` prime factors of `2 ^ a + 1` when `Even a`).

We isolate three independent proved number-theoretic obstructions and the refined count:
1. `H1`: Exact 2-adic order lock (`2 ^ (a.factorization 2 + 1) ∣ q - 1`).
2. `H2`: Odd-order prime elimination (`¬ 73 ∣ 2 ^ a + 1`, `¬ 337 ∣ 2 ^ a + 1`, `¬ 601 ∣ 2 ^ a + 1`,
   forcing `97 ≤ q`, `q ≠ 337`, `q ≠ 601`).
3. `H3`: Quadratic-residue Euler criterion (`2 ^ ((q - 1) / 2) % q = 1 ∧ 24 ∣ q - 1`).
4. `H4`: Refined `countP` bound intersected with all three invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H2_R1

open scoped Classical

/-- Exact 2-adic order lock for odd prime divisors of `2 ^ a + 1`. -/
def H1 : Prop :=
  ∀ a q : ℕ, 1 ≤ a → q.Prime → 3 ≤ q → q ∣ 2 ^ a + 1 →
    2 ^ (a.factorization 2 + 1) ∣ q - 1

/-- Odd-order exclusion: `73`, `337`, and `601` divide `2 ^ a + 1` for no `a`, forcing `97 ≤ q`. -/
def H2 : Prop :=
  ∀ a q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 24 = 1 →
    97 ≤ q ∧ q ≠ 337 ∧ q ≠ 601

/-- Quadratic-residue Euler criterion for primes `q % 24 = 1`. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime → q % 24 = 1 →
    2 ^ ((q - 1) / 2) % q = 1 ∧ 24 ∣ q - 1

/-- Uniform `q % 24 = 1` seed-factor count for `Even a` refined with 2-adic lock, `97 ≤ q`, and Euler criterion. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Even a →
      a.factorization 3 ≤ c.primeFactorsList.length + 4 →
      (3 ∣ c ∨ ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∨
        (Even a ∧ ∃ p ∈ c.primeFactors, p % 12 = 5 ∧ p ∣ 2 ^ a + 1 ∧ a.factorization 2 < (p - 1).factorization 2)) →
      (2 ^ a + 1).primeFactorsList.countP (fun q => decide (q % 24 = 1 ∧ 97 ≤ q ∧ q ≠ 337 ∧ q ≠ 601 ∧
        2 ^ (a.factorization 2 + 1) ∣ q - 1 ∧ 2 ^ ((q - 1) / 2) % q = 1 ∧ 24 ∣ q - 1)) ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2.H2 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal heven ha3 hcore => ?_⟩
  have hmono : (2 ^ a + 1).primeFactorsList.countP (fun q => decide (q % 24 = 1)) ≤
      (2 ^ a + 1).primeFactorsList.countP (fun q => decide (q % 24 = 1 ∧ 97 ≤ q ∧ q ≠ 337 ∧ q ≠ 601 ∧
        2 ^ (a.factorization 2 + 1) ∣ q - 1 ∧ 2 ^ ((q - 1) / 2) % q = 1 ∧ 24 ∣ q - 1)) := by
    apply List.countP_mono_left
    intro q hq hmod
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hqd : q ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactorsList hq
    have hq24 : q % 24 = 1 := of_decide_eq_true hmod
    obtain ⟨h97, hne337, hne601⟩ := h2 a q hqp hqd hq24
    have hord := h1 a q (by omega) hqp (by omega) hqd
    obtain ⟨heuler, h24⟩ := h3 q hqp hq24
    exact decide_eq_true ⟨hq24, h97, hne337, hne601, hord, heuler, h24⟩
  exact hmono.trans (hK a S ha hS4 hSsub hpS hbal heven ha3 hcore)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H2_R1
