import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3.H2.R4 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R4

open scoped Classical BigOperators

-- Each non-dyadic unary successor consumes at least one odd prime factor of d.
def H1 : Prop :=
  ∀ (d b c : ℕ) (T : Finset ℕ), 0 < d → Odd d → d.primeFactors.card = 1 →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
    c * (∏ p ∈ T, (1 + p)) = 2 ^ b * d * (∏ p ∈ T, p) →
    ∃ E : Finset ℕ, E.card ≤ d ∧ ∀ p ∈ T, ∀ q : ℕ,
      T.filter (fun r => r ∣ p + 1) = {q} →
      q < p ∧ (p ∈ E ∨ ∃ j : ℕ, p + 1 = 2 ^ j * q)

def H2 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ D : ℕ, ∀ a : ℕ, max 5 k ≤ a → ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ D) ∧
        ∀ p ∈ T, ∀ q ∈ T, (∃ j : ℕ, p + 1 = 2 ^ j * q) → rank q < rank p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3.H2 := by
  classical
  intro exceptions dyadic d k ho hd hlo hhi hone hno
  obtain ⟨B, bound⟩ := dyadic d k ho hd hlo hhi hone hno
  refine ⟨d * (B + 1) + B, ?_⟩
  intro a ha T hp hbal
  obtain ⟨r, hr, hdrop⟩ := bound a ha T hp hbal
  obtain ⟨E, hE, edge⟩ := exceptions d _ _ T (by omega) ho hone hp hbal
  let exceptionalBelow (p : ℕ) := E.filter (fun x => x ≤ p)
  refine ⟨fun p => (exceptionalBelow p).card * (B + 1) + r p, ?_, ?_⟩
  · intro p hpT
    exact Nat.add_le_add (Nat.mul_le_mul_right _
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans hE)) (hr p hpT)
  · intro p hpT q he
    have hq : q ∈ T := by
      have hmem : q ∈ T.filter (fun x => x ∣ p + 1) := by simp [he]
      exact (Finset.mem_filter.mp hmem).1
    obtain ⟨hlt, hcase⟩ := edge p hpT q he
    have inc : exceptionalBelow q ⊆ exceptionalBelow p := by
      intro x hx
      obtain ⟨hxE, hxq⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxE, le_trans hxq hlt.le⟩
    rcases hcase with hex | hpow
    · have hstrict : exceptionalBelow q ⊂ exceptionalBelow p := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨inc, fun eq => ?_⟩
        have hmem : p ∈ exceptionalBelow p := Finset.mem_filter.mpr ⟨hex, le_rfl⟩
        exact (not_le.mpr hlt) (Finset.mem_filter.mp (eq.symm ▸ hmem : p ∈ exceptionalBelow q)).2
      have hc := Nat.mul_le_mul_right (B+1) (Finset.card_lt_card hstrict : (exceptionalBelow q).card + 1 ≤ (exceptionalBelow p).card)
      rw [Nat.succ_mul] at hc
      have := hr q hq
      dsimp only
      omega
    · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Finset.card_le_card inc))
        (hdrop p hpT q hq hpow)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R4
