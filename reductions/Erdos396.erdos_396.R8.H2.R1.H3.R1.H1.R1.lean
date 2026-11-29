import OMAReductions.R_Erdos396_erdos_396_R8_H2_R1_H3_R1

namespace OMA.R_Erdos396_erdos_396_R8_H2_R1_H3_R1_H1_R1

def H1 : Prop := by
  classical
  exact ∀ k : ℕ, ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ x : ℕ, M ≤ x ∧
    let A := (Finset.Ioc k x).filter fun n => (∀ p : ℕ, p.Prime → k + 1 < p → p ∣ Nat.descFactorial n (k + 1) →
        let L := Finset.Icc 1 (2 * n)
        let C := L.filter fun a => p ^ a ≤ 2 * (n % p ^ a)
        let B := L.filter fun a => n % p ^ a < (k + 1) % p ^ a
        (∑ a ∈ L, (k + 1) / p ^ a) + (B \ C).card ≤ (C \ B).card)
    x ≤ d * A.card

def H2 : Prop := by
  classical
  exact ∀ k d : ℕ, 0 < d → ∃ M : ℕ, ∀ x : ℕ, M ≤ x →
    let A := (Finset.Ioc k x).filter fun n => ¬ (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ∣ Nat.descFactorial n (k + 1) →
        let L := Finset.Icc 1 (2 * n)
        let C := L.filter fun a => p ^ a ≤ 2 * (n % p ^ a)
        let B := L.filter fun a => n % p ^ a < (k + 1) % p ^ a
        (∑ a ∈ L, (k + 1) / p ^ a) + (B \ C).card ≤ (C \ B).card)
    d * A.card < x

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R8_H2_R1_H3_R1.H1 := by
  classical
  intro large small k
  obtain ⟨d, hd, many⟩ := large k
  obtain ⟨M, few⟩ := small k d hd
  obtain ⟨x, hx, hmany⟩ := many M
  have hfew := few x hx
  dsimp only at hmany hfew
  by_contra h
  have impossible := lt_of_lt_of_le hfew hmany
  apply (Nat.not_lt_of_ge ?_) impossible
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hnx, hl⟩ := Finset.mem_filter.mp hn
  apply Finset.mem_filter.mpr
  refine ⟨hnx, ?_⟩
  intro hs
  apply h
  refine ⟨n, (Finset.mem_Ioc.mp hnx).1, ?_⟩
  intro p hp hdiv
  by_cases hc : p ≤ k + 1
  · exact hs p hp hc hdiv
  · exact hl p hp (by omega) hdiv

end OMA.R_Erdos396_erdos_396_R8_H2_R1_H3_R1_H1_R1
