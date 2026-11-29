import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

open scoped Classical

/-- Distinct primes of common order divide a single Mersenne number.
Their product bounds the occupancy of the window when this number is small. -/
def H1 : Prop :=
  ∀ (P : Finset ℕ) (d m : ℕ), 2 ^ d ≤ m ^ 2 →
    (∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ m ≤ p ∧ orderOf (2 : ZMod p) = d) →
    P.card ≤ 2

/-- For large order the congruence on shifted powers of two spaces their
exponents apart. The odd part of the order divides each exponent-gap power
of two minus one, and its two-part divides four for these primes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (P : Finset ℕ) (d m : ℕ), m ≤ d ^ 2 →
    (∀ p ∈ P, p.Prime ∧ m ≤ p ∧ p ≤ m ^ 2 ∧ orderOf (2 : ZMod p) = d ∧
      ∃ q : ℕ, 1 + p = 2 * q ∧ q % 8 = 7 ∧ ordCompl[2] (1 + q) = 1) →
    P.card ≤ B

def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let T := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
      ∀ d m : ℕ, d ^ 2 < m → m ^ 2 < 2 ^ d → ((T.filter (fun p => orderOf (2 : ZMod p) = d)).filter
        (fun p => m ≤ p ∧ p ≤ m ^ 2)).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R2.H2 := by
  classical
  intro small large middle c hc hp
  obtain ⟨B, hB⟩ := large
  obtain ⟨K, hK⟩ := middle c hc hp
  refine ⟨max 2 (max B K), ?_⟩
  intro t S a b u ha hs hsub hprime heq T d m
  by_cases hd : 2 ^ d ≤ m ^ 2
  · apply le_trans (small _ d m hd ?_) (le_max_left _ _)
    intro p h
    obtain ⟨h, hw⟩ := Finset.mem_filter.mp h
    obtain ⟨h, ho⟩ := Finset.mem_filter.mp h
    have hS := (Finset.mem_filter.mp (show p ∈ T from h)).1
    exact ⟨(hprime p hS).1, (Finset.mem_Icc.mp (hsub hS)).1, hw.1, ho⟩
  by_cases hl : m ≤ d ^ 2
  · apply le_trans (hB _ d m hl ?_) ((le_max_left B K).trans (le_max_right _ _))
    intro p h
    obtain ⟨h, hw⟩ := Finset.mem_filter.mp h
    obtain ⟨h, ho⟩ := Finset.mem_filter.mp h
    obtain ⟨hS, hpair, hq⟩ := Finset.mem_filter.mp (show p ∈ T from h)
    exact ⟨(hprime p hS).1, hw.1, hw.2, ho, _, hpair.2, hq.2.2.1, hq.2.2.2.2⟩
  exact (hK t S ha hs hsub hprime heq d m (by omega) (by omega)).trans
    ((le_max_right B K).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1
