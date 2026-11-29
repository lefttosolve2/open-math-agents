import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2

/-!
# CRT Mod-480 Lock, Quadratic-Reciprocity Seed Exclusion, and Mod-11/13/31 Sieve for `R2.H2.R3.H2.R1.H1.R2.H1`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R2.H1` (bounding terminal elements
`q ∈ E` with `ordCompl[2] (1 + q) ∉ E` in the `v_2(1 + q) % 4 = 1` high-jump class).

We isolate three independent number-theoretic obstructions into load-bearing hypotheses:
1. `H1`: CRT mod-480 congruence (`q % 480 = 31 ∨ q % 480 = 223`) and sharp lower bounds
   (`7 ≤ r`, `223 ≤ q`, `31 * r ≤ q`) forced by `32 ∣ 1 + q`, `v % 4 = 1`, `r % 3 = 1`, `r % 5 ∈ {1, 2}`.
2. `H2`: Quadratic-reciprocity seed exclusion (`¬ q ∣ 2 ^ a + 1`) from `q % 8 = 7`.
3. `H3`: Multiplicative-order prime sieve modulo `11`, `13`, and `31` on `1 + q = 2 ^ v * r`.
4. `H4`: Refined terminal-element uniform bound intersected with all three invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H1_R1

open scoped Classical

/-- CRT mod-480 congruence and sharp lower bounds for `v_2(1 + q) % 4 = 1` high jumps. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime →
    let r := ordCompl[2] (1 + q)
    r.Prime → 32 ∣ 1 + q → (1 + q).factorization 2 % 4 = 1 →
    r % 3 = 1 → q % 3 = 1 → (r % 5 = 1 ∨ r % 5 = 2) →
    7 ≤ r ∧ 223 ≤ q ∧ 31 * r ≤ q ∧ (q % 480 = 31 ∨ q % 480 = 223)

/-- Quadratic-reciprocity exclusion of `q % 8 = 7` primes from the variable seed `2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ q a : ℕ, q.Prime → 32 ∣ 1 + q → ¬ q ∣ 2 ^ a + 1

/-- Multiplicative-order sieve modulo 11, 13, and 31 on prime shifts `1 + q = 2 ^ v * r`. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime →
    let r := ordCompl[2] (1 + q)
    3 ≤ r → 32 ∣ 1 + q →
    (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 12) * r) % 13 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1

/-- Uniform terminal-element bound refined with CRT mod-480, seed exclusion, and mod-11/13/31 sieves. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
      (E.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∉ E ∧ 7 ≤ r ∧ 223 ≤ q ∧ 31 * r ≤ q ∧
        (q % 480 = 31 ∨ q % 480 = 223) ∧ ¬ q ∣ 2 ^ a + 1 ∧
        (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 12) * r) % 13 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2.H1 := by
  classical
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  let E := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
  have hsub :
      E.filter (fun q => ordCompl[2] (1 + q) ∉ E) ⊆
      E.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∉ E ∧ 7 ≤ r ∧ 223 ≤ q ∧ 31 * r ≤ q ∧
        (q % 480 = 31 ∨ q % 480 = 223) ∧ ¬ q ∣ 2 ^ a + 1 ∧
        (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 12) * r) % 13 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1) := by
    intro q hq
    obtain ⟨hqE, hrnotE⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, hrS, h32, hv4, hr3, hq3, hr5⟩ := Finset.mem_filter.mp hqE
    have hqp := (hpS q hqS).1
    have hrp := (hpS _ hrS).1
    have hr3le := (Finset.mem_Icc.mp (hSsub hrS)).1
    obtain ⟨hr7, hq223, h31r, h480⟩ := h1 q hqp hrp h32 hv4 hr3 hq3 hr5
    have hseed := h2 q a hqp h32
    obtain ⟨h11, h13, h31⟩ := h3 q hqp hr3le h32
    exact Finset.mem_filter.mpr ⟨hqE, hrnotE, hr7, hq223, h31r, h480, hseed, h11, h13, h31⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hS4 hSsub hpS hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H1_R1
