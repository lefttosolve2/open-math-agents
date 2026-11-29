import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1

/-!
# CRT Mod-480 Lock, Proper Odd-Cofactor Bound, and Mod-7/13/17 Sieve for `R2.H2.R3.H2.R1.H1.R1.H3`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R1.H3` (bounding `v_2(1 + q) % 4 = 1`
high-jump primes `q ∈ E` with a proper odd-cofactor predecessor `s ∈ S`,
`q ∣ ordCompl[2] (1 + s)` and `q < ordCompl[2] (1 + s)`).

We isolate three independent proved number-theoretic obstructions and the refined bound:
1. `H1`: CRT mod-480 congruence (`q % 480 ∈ {31, 223}`) and sharp bounds (`7 ≤ r`, `223 ≤ q`, `31 * r ≤ q`).
2. `H2`: Proper odd-cofactor bound: since `ordCompl[2] (1 + s)` is odd and strictly exceeds its
   divisor `q`, the cofactor is at least `3`, forcing `3 * q ≤ ordCompl[2] (1 + s)` and `6 * q ≤ 1 + s`.
3. `H3`: Multiplicative-order prime sieve modulo `7`, `13`, and `17` on `1 + q = 2 ^ v * r`.
4. `H4`: Refined proper-cofactor count bound intersected with all three invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R2

open scoped Classical

/-- CRT mod-480 congruence and sharp lower bounds for `v_2(1 + q) % 4 = 1` high jumps. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime →
    let r := ordCompl[2] (1 + q)
    r.Prime → 32 ∣ 1 + q → (1 + q).factorization 2 % 4 = 1 →
    r % 3 = 1 → q % 3 = 1 → (r % 5 = 1 ∨ r % 5 = 2) →
    7 ≤ r ∧ 223 ≤ q ∧ 31 * r ≤ q ∧ (q % 480 = 31 ∨ q % 480 = 223)

/-- Proper odd-cofactor factor bound: `q ∣ ordCompl[2] (1 + s)` and `q < ordCompl[2] (1 + s)` force `6 * q ≤ 1 + s`. -/
def H2 : Prop :=
  ∀ q s : ℕ, s.Prime → 3 ≤ s → 0 < q →
    q ∣ ordCompl[2] (1 + s) → q < ordCompl[2] (1 + s) →
    3 * q ≤ ordCompl[2] (1 + s) ∧ 6 * q ≤ 1 + s

/-- Multiplicative-order sieve modulo 7, 13, and 17 on prime shifts `1 + q = 2 ^ v * r`. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime →
    let r := ordCompl[2] (1 + q)
    3 ≤ r → 32 ∣ 1 + q →
    (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 12) * r) % 13 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1

/-- Uniform proper-cofactor count bound refined with CRT mod-480, `6 * q ≤ 1 + s`, and sieves. -/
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
        7 ≤ r ∧ 223 ≤ q ∧ 31 * r ≤ q ∧ (q % 480 = 31 ∨ q % 480 = 223) ∧
        (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 12) * r) % 13 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1 ∧
        ∃ s ∈ S, q ∣ ordCompl[2] (1 + s) ∧ q < ordCompl[2] (1 + s) ∧
          3 * q ≤ ordCompl[2] (1 + s) ∧ 6 * q ≤ 1 + s)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.H3 := by
  classical
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  let E := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
  have hsub :
      E.filter (fun q => ∃ s ∈ S, q ∣ ordCompl[2] (1 + s) ∧ q < ordCompl[2] (1 + s)) ⊆
      E.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        7 ≤ r ∧ 223 ≤ q ∧ 31 * r ≤ q ∧ (q % 480 = 31 ∨ q % 480 = 223) ∧
        (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 12) * r) % 13 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 8) * r) % 17 ≠ 1 ∧
        ∃ s ∈ S, q ∣ ordCompl[2] (1 + s) ∧ q < ordCompl[2] (1 + s) ∧
          3 * q ≤ ordCompl[2] (1 + s) ∧ 6 * q ≤ 1 + s) := by
    intro q hq
    obtain ⟨hqE, s, hsS, hqdvd, hqlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, hrS, h32, hv4, hr3, hq3, hr5⟩ := Finset.mem_filter.mp hqE
    have hqp := (hpS q hqS).1
    have hrp := (hpS _ hrS).1
    have hsp := (hpS s hsS).1
    have hr3le := (Finset.mem_Icc.mp (hSsub hrS)).1
    have hs3le := (Finset.mem_Icc.mp (hSsub hsS)).1
    obtain ⟨hr7, hq223, h31r, h480⟩ := h1 q hqp hrp h32 hv4 hr3 hq3 hr5
    obtain ⟨h3q, h6q⟩ := h2 q s hsp hs3le hqp.pos hqdvd hqlt
    obtain ⟨h7, h13, h17⟩ := h3 q hqp hr3le h32
    exact Finset.mem_filter.mpr
      ⟨hqE, hr7, hq223, h31r, h480, h7, h13, h17, s, hsS, hqdvd, hqlt, h3q, h6q⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hS4 hSsub hpS hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R2
