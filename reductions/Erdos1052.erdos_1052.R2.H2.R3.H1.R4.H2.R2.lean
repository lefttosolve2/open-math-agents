import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R4.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R4.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H2_R2

open scoped Classical

def H1 : Prop :=
  ∀ (c n : ℕ) (S : Finset ℕ) (f : ℕ → ℕ), 0 < c →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ c) →
    (∏ p ∈ S, f p) ∣ 2 ^ n * c * ∏ p ∈ S, p →
    (S.filter (fun q => ∃ p ∈ S,
      (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ c ∧ q * r ∣ f p) ∧
      ¬ ∃ r ∈ S, r ≠ q ∧ q * r ∣ f p)).card ≤ c

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun q =>
        3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1 ∧
        ∃ p ∈ S, ∃ r ∈ S, r ≠ q ∧ q * r ∣ 1 + p)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4.H2 := by
  classical
  intro hcore hint c hc hpow
  obtain ⟨K, hK⟩ := hint c hc hpow
  refine ⟨c + K, ?_⟩
  intro a S b u ha hcard hsub hS heq
  have hd : (∏ p ∈ S, (1 + p)) ∣ 2 ^ (a + 1) * c * ∏ p ∈ S, p := by
    have h : 2 ^ (a + 1) * c = 2 * b := by dsimp [b]; rw [pow_succ]; ring
    rw [h, ← heq]
    exact dvd_mul_left _ _
  have hA := hcore c (a + 1) S (fun p => 1 + p) hc.pos
    (fun p hp => ⟨(hS p hp).1, fun h => (hS p hp).2 (dvd_mul_of_dvd_right h _)⟩) hd
  have hB := hK a S ha hcard hsub hS heq
  apply le_trans (Finset.card_le_card _) ((Finset.card_union_le ..).trans (Nat.add_le_add hA hB))
  intro q hq
  obtain ⟨hqS, h3, h8, hm, ho, p, hp, r, hr, hr2, hrq, hloc, hdvd⟩ := Finset.mem_filter.mp hq
  by_cases h : ∃ s ∈ S, s ≠ q ∧ q * s ∣ 1 + p
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqS, h3, h8, hm, ho, p, hp, h⟩)
  · have hrc := hloc.resolve_right (fun hrs => h ⟨r, hrs, hrq, hdvd⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqS, p, hp, ⟨r, hr, hr2, hrc, hdvd⟩, h⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H2_R2
