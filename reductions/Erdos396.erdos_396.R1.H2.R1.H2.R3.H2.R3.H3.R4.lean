import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R4

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ n k p : ℕ, k ≤ n → p.Prime → p ∣ n.descFactorial k →
    ∃ i < k, p ∣ n - i

def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → (∃ j : ℕ, p ^ j ≤ 2 * (n % p ^ j)) →
    p ∣ n.centralBinom

def H3 : Prop :=
  ∀ d₀ : ℕ, ∃ d ≥ d₀, ∀ L : ℕ, ∃ N ≥ L,
    N < d * ((range N).filter (fun n => 18 ≤ n ∧
      ∀ p : ℕ, p.Prime → N < p ^ d → ∀ i < 18, p ∣ n - i →
        ∃ j : ℕ, p ^ j ≤ 2 * (n % p ^ j))).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3.H3 := by
  classical
  intro hfactor hcarry hdensity _ _ d₀
  obtain ⟨d, hd, h⟩ := hdensity d₀
  refine ⟨d, hd, fun L => ?_⟩
  obtain ⟨N, hN, hc⟩ := h L
  refine ⟨N, hN, hc.trans_le (Nat.mul_le_mul_left d (card_le_card ?_))⟩
  intro n hn
  obtain ⟨hnN, hk, hw⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hnN, hk, fun p hp hlarge hdiv => ?_⟩
  obtain ⟨i, hi, hpi⟩ := hfactor n 18 p hk hp hdiv
  exact hcarry n p hp (hw p hp hlarge i hi hpi)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R4
