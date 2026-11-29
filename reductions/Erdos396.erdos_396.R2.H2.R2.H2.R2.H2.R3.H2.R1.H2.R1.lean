import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R1

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R1_H2_R1

open Finset
open scoped Classical

-- Positive density after imposing the tests from the large prime factors.
def H1 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ B M r N : ℕ, 2 * k + 2 ≤ B →
    k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → 1 ≤ r →
    ∃ T ≥ N, ∃ A : Finset ℕ, A ⊆ range T ∧ T ≤ D * A.card ∧
      ∀ t ∈ A, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → T < p ^ r →
        p ∣ M * (t + 1) - 1 - i →
        let q := (M * (t + 1) - 1 - i) / p
        p ∣ Nat.choose (2 * q) q

-- The small prime exceptions have arbitrarily small upper density as
-- the exponent grows. The scale may depend on the progression.
def H2 : Prop :=
  ∀ k B M L : ℕ, 2 * k + 2 ≤ B → k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ r ≥ 1, ∃ N : ℕ, ∀ T ≥ N, ∃ E : Finset ℕ, L * E.card ≤ T ∧
      ∀ t ∈ range T, t ∉ E → ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p → p ^ r ≤ T →
        p ∣ M * (t + 1) - 1 - i →
        let q := (M * (t + 1) - 1 - i) / p
        p ∣ Nat.choose (2 * q) q

-- Absorb the floor and square root terms into a prescribed density budget.
def H3 : Prop :=
  ∀ k D : ℕ, 0 < D → ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ,
    ∃ N : ℕ, ∀ T ≥ N,
      (2 * D) * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < T

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R1.H2 := by
  intro large small scale k
  obtain ⟨D, hD, hlarge⟩ := large k
  obtain ⟨B, hB, hscale⟩ := scale k D hD
  refine ⟨B, by omega, by omega, by omega, ?_⟩
  intro M hM smooth
  obtain ⟨r, hr, N, hs⟩ := small k B M (2 * D) hB hM smooth
  obtain ⟨J, hj⟩ := hscale M
  obtain ⟨T, hT, A, hA, ha, good⟩ := hlarge B M r (max N J) hB hM smooth hr
  obtain ⟨E, he, rest⟩ := hs T (le_trans (le_max_left ..) hT)
  have budget := hj T (le_trans (le_max_right ..) hT)
  refine ⟨T, A \ E, fun _ ht => hA (mem_sdiff.mp ht).1, ?_, ?_⟩
  · have hc : A.card ≤ (A \ E).card + E.card := by
      calc
        A.card ≤ ((A \ E) ∪ E).card := card_le_card (by
          intro x hx
          by_cases h : x ∈ E
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩))
        _ ≤ _ := card_union_le .. 
    by_contra! h
    have hsum := Nat.mul_le_mul_left (2 * D) (hc.trans (Nat.add_le_add_right h E.card))
    rw [Nat.mul_add] at hsum
    nlinarith
  · intro t ht i hi p hp hb hd
    obtain ⟨ha', he'⟩ := mem_sdiff.mp ht
    by_cases h : T < p ^ r
    · exact good t ha' i hi p hp hb h hd
    · exact rest t (hA ha') he' i hi p hp hb (by omega) hd

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R1_H2_R1
