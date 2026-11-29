import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R1.H3
-- Credit: @tsik2011-dev

/-!
# Explicit three-regime decomposition of the Kobayashi-Wall complement for R3.H1.R1.H3

Eliminates the negated conjunction from `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1.H3` by
splitting into three concrete arithmetic regimes on the repeated odd-prime support `S`:
- `H1`: A small repeated prime `z ∈ S` with `z < 128`.
- `H2`: Every `z ∈ S` satisfies `128 ≤ z`, and some `z ∈ S` satisfies `z < S.card + 3`.
- `H3`: Every `z ∈ S` satisfies `128 ≤ z ∧ S.card + 3 ≤ z`, and the shifted product exceeds
  `2101 / 2097`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R1

/-- Regime 1: some repeated odd prime `z ∈ S` lies below `128`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∃ z ∈ S, z < 128) →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      0 < d ∧ Even (orderOf (2 : ZMod z)) ∧ d ∣ padicValNat 2 n ∧
        Odd (padicValNat 2 n / d)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    1 ≤ padicValNat 2 n → S.card + P.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    padicValNat 2 n ≤ A₁

/-- Regime 2: all repeated odd primes are at least `128`, and some `z ∈ S` has `z < S.card + 3`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z) →
    (∃ z ∈ S, z < S.card + 3) →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      0 < d ∧ Even (orderOf (2 : ZMod z)) ∧ d ∣ padicValNat 2 n ∧
        Odd (padicValNat 2 n / d)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    1 ≤ padicValNat 2 n → S.card + P.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    padicValNat 2 n ≤ A₂

/-- Regime 3: all `z ∈ S` satisfy `128 ≤ z` and `S.card + 3 ≤ z`, and the product exceeds `2101 / 2097`. -/
def H3 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    (2101 : ℚ) / 2097 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      0 < d ∧ Even (orderOf (2 : ZMod z)) ∧ d ∣ padicValNat 2 n ∧
        Odd (padicValNat 2 n / d)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    1 ≤ padicValNat 2 n → S.card + P.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ S, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) →
    padicValNat 2 n ≤ A₃

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1.H3 := by
  intro h1 h2 h3
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨A₂, hA₂⟩ := h2
  obtain ⟨A₃, hA₃⟩ := h3
  refine ⟨max A₁ (max A₂ A₃), ?_⟩
  intro n hn hnsq S hS hnot hseed P ha1 hcnt hodd hcross
  by_cases hs1 : ∃ z ∈ S, z < 128
  · exact (hA₁ n hn hnsq S hS hs1 hseed ha1 hcnt hodd hcross).trans (le_max_left _ _)
  · have hge128 : ∀ z ∈ S, 128 ≤ z := by
      intro z hz
      exact Nat.le_of_not_lt (fun hlt => hs1 ⟨z, hz, hlt⟩)
    by_cases hs2 : ∃ z ∈ S, z < S.card + 3
    · exact (hA₂ n hn hnsq S hS hge128 hs2 hseed ha1 hcnt hodd hcross).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hgeall : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z := by
        intro z hz
        exact ⟨hge128 z hz, Nat.le_of_not_lt (fun hlt => hs2 ⟨z, hz, hlt⟩)⟩
      have hgt : (2101 : ℚ) / 2097 <
          ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
        lt_of_not_ge (fun hle => hnot ⟨hgeall, hle⟩)
      exact (hA₃ n hn hnsq S hS hgeall hgt hseed ha1 hcnt hodd hcross).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R1
