import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1

/-!
# CRT Mod-480 Lock, Predecessor Parity Lock, and Mod-7/11/31 Sieve for `R2.H2.R3.H2.R1.H1.R1.H2`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R1.H2` (bounding `v_2(1 + q) % 4 = 1`
high-jump primes `q ∈ E` reached via a chain link `ordCompl[2] (1 + s) = q` from `s ∈ S`).

We isolate three independent proved number-theoretic obstructions and the refined bound:
1. `H1`: CRT mod-480 congruence (`q % 480 ∈ {31, 223}`) and sharp bounds (`7 ≤ r`, `223 ≤ q`, `31 * r ≤ q`).
2. `H2`: Predecessor parity lock: for odd primes `q, s` with `q % 3 = 1`, `3 < s`, and `ordCompl[2] (1 + s) = q`,
   we have `1 ≤ v_2(1 + s)`, `2 * q ≤ 1 + s`, `q < s`, `Odd (v_2(1 + s))`, and `s % 3 = 1`.
3. `H3`: Multiplicative-order prime sieve modulo `7`, `11`, and `31` on `1 + q = 2 ^ v * r`.
4. `H4`: Refined chain-link count bound intersected with all three invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H2_R2

open scoped Classical

/-- CRT mod-480 congruence and sharp lower bounds for `v_2(1 + q) % 4 = 1` high jumps. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime →
    let r := ordCompl[2] (1 + q)
    r.Prime → 32 ∣ 1 + q → (1 + q).factorization 2 % 4 = 1 →
    r % 3 = 1 → q % 3 = 1 → (r % 5 = 1 ∨ r % 5 = 2) →
    7 ≤ r ∧ 223 ≤ q ∧ 31 * r ≤ q ∧ (q % 480 = 31 ∨ q % 480 = 223)

/-- Chain-link predecessor parity lock: `q % 3 = 1` and `ordCompl[2] (1 + s) = q` force `Odd v_2(1 + s)` and `s % 3 = 1`. -/
def H2 : Prop :=
  ∀ q s : ℕ, q.Prime → s.Prime → 3 < q → 3 < s → q % 3 = 1 →
    ordCompl[2] (1 + s) = q →
    1 ≤ (1 + s).factorization 2 ∧ 2 * q ≤ 1 + s ∧ q < s ∧
      Odd ((1 + s).factorization 2) ∧ s % 3 = 1

/-- Multiplicative-order sieve modulo 7, 11, and 31 on prime shifts `1 + q = 2 ^ v * r`. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime →
    let r := ordCompl[2] (1 + q)
    3 ≤ r → 32 ∣ 1 + q →
    (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1

/-- Uniform chain-link count bound refined with CRT mod-480, predecessor parity lock, and sieves. -/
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
        (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1 ∧
        ∃ s ∈ S, ordCompl[2] (1 + s) = q ∧ 1 ≤ (1 + s).factorization 2 ∧
          2 * q ≤ 1 + s ∧ q < s ∧ Odd ((1 + s).factorization 2) ∧ s % 3 = 1)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  refine ⟨K, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  let E := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
  have hsub :
      E.filter (fun q => ∃ s ∈ S, ordCompl[2] (1 + s) = q) ⊆
      E.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        7 ≤ r ∧ 223 ≤ q ∧ 31 * r ≤ q ∧ (q % 480 = 31 ∨ q % 480 = 223) ∧
        (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 10) * r) % 11 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1 ∧
        ∃ s ∈ S, ordCompl[2] (1 + s) = q ∧ 1 ≤ (1 + s).factorization 2 ∧
          2 * q ≤ 1 + s ∧ q < s ∧ Odd ((1 + s).factorization 2) ∧ s % 3 = 1) := by
    intro q hq
    obtain ⟨hqE, s, hsS, hords⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqS, hrS, h32, hv4, hr3, hq3, hr5⟩ := Finset.mem_filter.mp hqE
    have hqp := (hpS q hqS).1
    have hrp := (hpS _ hrS).1
    have hsp := (hpS s hsS).1
    have hr3le := (Finset.mem_Icc.mp (hSsub hrS)).1
    obtain ⟨hr7, hq223, h31r, h480⟩ := h1 q hqp hrp h32 hv4 hr3 hq3 hr5
    have hqle : q ≤ 1 + s := hords ▸ Nat.ordCompl_le (1 + s) 2
    have hsgt3 : 3 < s := by omega
    obtain ⟨hv1s, h2q, hqs, hodds, hs3⟩ := h2 q s hqp hsp (by omega) hsgt3 hq3 hords
    obtain ⟨h7, h11, h31⟩ := h3 q hqp hr3le h32
    exact Finset.mem_filter.mpr
      ⟨hqE, hr7, hq223, h31r, h480, h7, h11, h31, s, hsS, hords, hv1s, h2q, hqs, hodds, hs3⟩
  exact (Finset.card_le_card hsub).trans (hK a S ha hS4 hSsub hpS hbal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H2_R2
