import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2

/-!
# Odd-Part Power Lock, Sharp `1033 ≤ q` Sieve, and Euler Criterion for `R2.H2.R3.H1.R3.H1.R2.H1`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H1` (bounding the multiplicity of
`q % 24 = 1` prime factors of `2 ^ a + 1` when `Odd a`).

When `Odd a` and `q ∣ 2 ^ a + 1`, the multiplicative order of `2` modulo `q` divides `2 * a`
but not `a`, forcing `2 ^ (ordCompl[2] (q - 1)) ≡ -1 [MOD q]`. Every prime `q < 1033` with
`q % 24 = 1` fails this test (`73, 97, 193, 241, 313, 337, 409, 433, 457, 577, 601, 673, 769, 937`),
leaving `1033` as the smallest admissible prime!
1. `H1`: Exact odd-part power lock `2 ^ (ordCompl[2] (q - 1)) % q = q - 1`.
2. `H2`: Sharp threshold `1033 ≤ q` for `q % 24 = 1` prime divisors of `2 ^ a + 1` with `Odd a`.
3. `H3`: Quadratic-residue Euler criterion `2 ^ ((q - 1) / 2) % q = 1 ∧ 24 ∣ q - 1`.
4. `H4`: Refined `countP` bound intersected with all three invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R1

open scoped Classical

/-- Odd-exponent seed lock: `Odd a` and `q ∣ 2 ^ a + 1` force `2 ^ (ordCompl[2] (q - 1)) % q = q - 1`. -/
def H1 : Prop :=
  ∀ a q : ℕ, q.Prime → Odd a → q ∣ 2 ^ a + 1 →
    2 ^ (ordCompl[2] (q - 1)) % q = q - 1

/-- Sharp lower bound `1033 ≤ q` for `q % 24 = 1` prime divisors of `2 ^ a + 1` with `Odd a`. -/
def H2 : Prop :=
  ∀ a q : ℕ, q.Prime → Odd a → q ∣ 2 ^ a + 1 → q % 24 = 1 → 1033 ≤ q

/-- Quadratic-residue Euler criterion for primes `q % 24 = 1`. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime → q % 24 = 1 →
    2 ^ ((q - 1) / 2) % q = 1 ∧ 24 ∣ q - 1

/-- Uniform `q % 24 = 1` seed-factor count for `Odd a` refined with `1033 ≤ q`, odd-part lock, and Euler criterion. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      Odd a → 2 ^ a.primeFactors.card ≤ c.primeFactorsList.length + 1 →
      a.factorization 3 ≤ c.primeFactorsList.length + 4 →
      (3 ∣ c ∨ ¬ 3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∨
        (Even a ∧ ∃ p ∈ c.primeFactors, p % 12 = 5 ∧ p ∣ 2 ^ a + 1 ∧ a.factorization 2 < (p - 1).factorization 2)) →
      (2 ^ a + 1).primeFactorsList.countP (fun q => decide (q % 24 = 1 ∧ 1033 ≤ q ∧
        2 ^ (ordCompl[2] (q - 1)) % q = q - 1 ∧ 2 ^ ((q - 1) / 2) % q = 1 ∧ 24 ∣ q - 1)) ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2.H1 := by
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal hodd h2w ha3 hcore => ?_⟩
  have hmono : (2 ^ a + 1).primeFactorsList.countP (fun q => decide (q % 24 = 1)) ≤
      (2 ^ a + 1).primeFactorsList.countP (fun q => decide (q % 24 = 1 ∧ 1033 ≤ q ∧
        2 ^ (ordCompl[2] (q - 1)) % q = q - 1 ∧ 2 ^ ((q - 1) / 2) % q = 1 ∧ 24 ∣ q - 1)) := by
    apply List.countP_mono_left
    intro q hq hmod
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hqd : q ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactorsList hq
    have hq24 : q % 24 = 1 := of_decide_eq_true hmod
    have hlock := h1 a q hqp hodd hqd
    have h1033 := h2 a q hqp hodd hqd hq24
    obtain ⟨heuler, h24⟩ := h3 q hqp hq24
    exact decide_eq_true ⟨hq24, h1033, hlock, heuler, h24⟩
  exact hmono.trans (hK a S ha hS4 hSsub hpS hbal hodd h2w ha3 hcore)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R1
