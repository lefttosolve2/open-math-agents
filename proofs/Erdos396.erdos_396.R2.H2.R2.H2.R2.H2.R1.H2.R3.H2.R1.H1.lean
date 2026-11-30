import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R1
-- Credit: @ArtSabintsev
-- H1 := ∀ p v j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (v % p ^ j) → p ∣ v.centralBinom
-- Proof: Kummer's theorem (Mathlib `Nat.factorization_choose'`): the hypothesis says adding
-- v + v in base p carries out of the lowest j digits, so p divides choose (v + v) v.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R1.H1 := by
  intro p v j hp hj hle
  have hb : Nat.log p (v + v) < max (Nat.log p (v + v)) j + 1 :=
    Nat.lt_succ_of_le (le_max_left _ _)
  have hf := Nat.factorization_choose' (n := v) (k := v) hp hb
  have hmem : j ∈ (Finset.Ico 1 (max (Nat.log p (v + v)) j + 1)).filter
      (fun i => p ^ i ≤ v % p ^ i + v % p ^ i) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj, Nat.lt_succ_of_le (le_max_right _ _)⟩, ?_⟩
    rw [← two_mul]
    exact hle
  have hpos : 0 < (Nat.choose (v + v) v).factorization p := by
    rw [hf]
    exact Finset.card_pos.mpr ⟨j, hmem⟩
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact Nat.dvd_of_factorization_pos (Nat.pos_iff_ne_zero.mp hpos)
