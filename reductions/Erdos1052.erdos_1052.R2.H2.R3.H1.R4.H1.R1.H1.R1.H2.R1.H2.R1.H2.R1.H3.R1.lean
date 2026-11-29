import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

open scoped Classical

/-- Remove disjoint prime-companion pairs from a multiplicative balance. -/
def H1 : Prop :=
  ∀ (S P : Finset ℕ) (u v : ℕ), P ⊆ S →
    (∀ p ∈ P, let q := ordCompl[2] (1 + p)
      1 + p = 2 * q ∧ q ∈ S ∧ q % 8 = 7) →
    u * (∏ s ∈ S, (1 + s)) = v * ∏ s ∈ S, s →
    let Q := P.image (fun p => ordCompl[2] (1 + p))
    let R := S \ (P ∪ Q)
    Disjoint P Q ∧
      u * (∏ p ∈ P, (p + 3)) * (∏ s ∈ R, (1 + s)) =
        v * (∏ p ∈ P, p) * ∏ s ∈ R, s

/-- Bound prime blocks in the compressed equation, where each paired
numerator is a power of two and only residual primes contribute shifts. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (t d m : ℕ) (P R : Finset ℕ),
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let Q := P.image (fun p => ordCompl[2] (1 + p))
      let S := R ∪ (P ∪ Q)
      5 ≤ a → d ^ 2 < m → m ^ 2 < 2 ^ d →
      Disjoint P Q → Disjoint R (P ∪ Q) → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      (∀ p ∈ P, let q := ordCompl[2] (1 + p)
        p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * q ∧
        3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1 ∧
        orderOf (2 : ZMod p) = d ∧ m ≤ p ∧ p ≤ m ^ 2) →
      u * (∏ p ∈ P, (p + 3)) * (∏ s ∈ R, (1 + s)) =
        (2 * b) * (∏ p ∈ P, p) * ∏ s ∈ R, s → P.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro cancel bound c hc hf
  obtain ⟨K, hK⟩ := bound c hc hf
  refine ⟨K, ?_⟩
  intro t S a b u ha hs hsub hprime heq T d m hdm hmd
  let P := (T.filter (fun p => orderOf (2 : ZMod p) = d)).filter
    (fun p => m ≤ p ∧ p ≤ m ^ 2)
  let Q := P.image (fun p => ordCompl[2] (1 + p))
  let R := S \ (P ∪ Q)
  have info (p : ℕ) (hp : p ∈ P) := Finset.mem_filter.mp
    (show p ∈ T from (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  have hP : P ⊆ S := fun p hp => (info p hp).1
  have hQ : Q ⊆ S := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (info p hp).2.2.1
  have hU := Finset.union_subset hP hQ
  have hS : R ∪ (P ∪ Q) = S := Finset.sdiff_union_of_subset hU
  obtain ⟨hdis, hbal⟩ := cancel S P u (2*b) hP (by
    intro p hp
    have h := info p hp
    exact ⟨h.2.1.2, h.2.2.1, h.2.2.2.2.1⟩) heq
  apply hK t d m P R ha hdm hmd hdis Finset.sdiff_disjoint
  · change 4 ≤ (R ∪ (P ∪ Q)).card
    rwa [hS]
  · change R ∪ (P ∪ Q) ⊆ _
    rwa [hS]
  · change ∀ p ∈ R ∪ (P ∪ Q), _
    rwa [hS]
  · intro p hp
    obtain ⟨h₁, hw⟩ := Finset.mem_filter.mp hp
    have h := info p hp
    exact ⟨h.2.1.1, h.2.1.2, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2, (Finset.mem_filter.mp h₁).2, hw⟩
  · exact hbal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
