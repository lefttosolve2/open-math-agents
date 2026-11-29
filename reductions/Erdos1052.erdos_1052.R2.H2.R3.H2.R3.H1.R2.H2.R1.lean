import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R2

/-!
# Dyadic Ratio, Balance Sourcing, and Mod-7/13/31 Sieve for `R2.H2.R3.H2.R3.H1.R2.H2`

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R2.H2` (mod-3/mod-5 parity-locked
high-jump chain heads).

We split into three independent proved number-theoretic invariants and a refined head count:
1. `H1`: Dyadic jump ratio (`5 ≤ v_2(1 + q)`, `Odd r`, `31 * r ≤ q`).
2. `H2`: Quadratic-reciprocity seed exclusion and unitary-balance sourcing: every high-jump
   chain head `q ∈ S` divides either `σ*(c)` or `1 + s` for a strictly larger `s ∈ S`.
3. `H3`: Multiplicative-order prime sieve modulo `7`, `13`, and `31` on `1 + q = 2 ^ v * r`.
4. `H4`: Refined chain-head count excluding `σ*(c)` (at most `ω(σ*(c))` heads) with all invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R2_H2_R1

open scoped Classical

/-- Dyadic jump ratio and odd-target invariant for high-jump transitions `32 ∣ 1 + q`. -/
def H1 : Prop :=
  ∀ q : ℕ,
    let r := ordCompl[2] (1 + q)
    3 ≤ r → 32 ∣ 1 + q →
    5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 31 * r ≤ q

/-- Unitary-balance sourcing: every `32 ∣ 1 + q` prime in `S` avoids `2 ^ a + 1` and divides `σ*(c)` or `1 + s` (`q < s`). -/
def H2 : Prop :=
  ∀ c a : ℕ, ∀ S : Finset ℕ,
    Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    ∀ q ∈ S, 32 ∣ 1 + q →
      ¬ q ∣ 2 ^ a + 1 ∧
        (q ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∨
          ∃ s ∈ S, q < s ∧ q ∣ 1 + s)

/-- Multiplicative-order sieve modulo 7, 13, and 31 on prime shifts `1 + q = 2 ^ v * r`. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime →
    let r := ordCompl[2] (1 + q)
    3 ≤ r → 32 ∣ 1 + q →
    (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 12) * r) % 13 ≠ 1 ∧
      (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1

/-- Uniform chain-head bound for non-core heads refined with dyadic ratio, predecessor sourcing, and sieves. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧
        (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
        (r % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1) ∧
        5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 31 * r ≤ q ∧ ¬ q ∣ 2 ^ a + 1 ∧
        (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 12) * r) % 13 ≠ 1 ∧
        (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1 ∧
        ∃ s ∈ S, q < s ∧ q ∣ 1 + s)).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R2.H2 := by
  classical
  intro h1 h2 h3 h4 c hc hpow
  obtain ⟨K, hK⟩ := h4 c hc hpow
  let V := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨V.primeFactors.card + K, fun a S ha hS4 hSsub hpS hbal => ?_⟩
  have hV0 : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  let T := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧
    (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
    95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
    (r % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1))
  let R := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧
    (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
    95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
    (r % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1) ∧
    5 ≤ (1 + q).factorization 2 ∧ Odd r ∧ 31 * r ≤ q ∧ ¬ q ∣ 2 ^ a + 1 ∧
    (2 ^ ((1 + q).factorization 2 % 3) * r) % 7 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 12) * r) % 13 ≠ 1 ∧
    (2 ^ ((1 + q).factorization 2 % 5) * r) % 31 ≠ 1 ∧
    ∃ s ∈ S, q < s ∧ q ∣ 1 + s)
  have hcover : T ⊆ V.primeFactors ∪ R := by
    intro q hq
    obtain ⟨hqS, hrS, h32, hhead, h95, hq3, hq5, hlock⟩ := Finset.mem_filter.mp hq
    have hqp := (hpS q hqS).1
    have hr3 := (Finset.mem_Icc.mp (hSsub hrS)).1
    obtain ⟨hv5, hodd, h31r⟩ := h1 q hr3 h32
    obtain ⟨hseed, hsrc⟩ := h2 c a S hc ha hSsub hpS hbal q hqS h32
    obtain ⟨h7, h13, h31⟩ := h3 q hqp hr3 h32
    rcases hsrc with hV | ⟨s, hs, hlt, hqs⟩
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hqp, hV, hV0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hqS, hrS, h32, hhead, h95, hq3, hq5, hlock, hv5, hodd, h31r, hseed, h7, h13, h31, s, hs, hlt, hqs⟩)
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le V.primeFactors R)
  have hRle : R.card ≤ K := hK a S ha hS4 hSsub hpS hbal
  change T.card ≤ V.primeFactors.card + K
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R2_H2_R1
