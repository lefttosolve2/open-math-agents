import OMAStatements.S_mo_129263
import Mathlib

/-!
# Pairwise-independent mixture on a 100-element set

Proves `OMA.S_mo_129263.main` by counting the `33`-element subsets of `U = Finset.range 100`
containing `i` (`Nat.choose 99 32`) and containing both `i` and `j` (`Nat.choose 98 31`)
via explicit erasure bijections onto powerset-cards of `U.erase i` and `(U.erase i).erase j`,
then combining with `Nat.add_one_mul_choose_eq`.
-/

open OMA.S_mo_129263

theorem OMA.solution : type_of% @OMA.S_mo_129263.main := by
  intro i hiU j hjU hij
  have hU_card : U.card = 100 := Finset.card_range 100
  have htot_card : (U.powersetCard 33).card = Nat.choose 100 33 := by
    rw [Finset.card_powersetCard, hU_card]
  have hpos : (0 : ℚ) < (Nat.choose 100 33 : ℚ) := by
    exact_mod_cast Nat.choose_pos (by decide : 33 ≤ 100)
  have hch1 : (100 : ℚ) * (Nat.choose 99 32 : ℚ) = (Nat.choose 100 33 : ℚ) * 33 := by
    exact_mod_cast Nat.add_one_mul_choose_eq 99 32
  have hch2 : (99 : ℚ) * (Nat.choose 98 31 : ℚ) = (Nat.choose 99 32 : ℚ) * 32 := by
    exact_mod_cast Nat.add_one_mul_choose_eq 98 31
  constructor
  · have hsingle_eq : ((U.powersetCard 33).filter (fun A => i ∈ A)).card =
        ((U.erase i).powersetCard 32).card := by
      refine Finset.card_bij (fun A _ => A.erase i) ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
        refine ⟨Finset.erase_subset_erase i hA.1.1, ?_⟩
        rw [Finset.card_erase_of_mem hA.2, hA.1.2]
      · intro A₁ hA₁ A₂ hA₂ heq
        simp only [Finset.mem_filter] at hA₁ hA₂
        rw [← Finset.insert_erase hA₁.2, ← Finset.insert_erase hA₂.2, heq]
      · intro B hB
        simp only [Finset.mem_powersetCard] at hB
        have hiB : i ∉ B := fun h => (Finset.notMem_erase i U) (hB.1 h)
        refine ⟨insert i B, ?_, Finset.erase_insert hiB⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.insert_subset_iff.2 ⟨hiU, hB.1.trans (Finset.erase_subset i U)⟩, ?_⟩,
          Finset.mem_insert_self i B⟩
        rw [Finset.card_insert_of_notMem hiB, hB.2]
    have hsingle : ((U.powersetCard 33).filter (fun A => i ∈ A)).card = Nat.choose 99 32 := by
      rw [hsingle_eq, Finset.card_powersetCard, Finset.card_erase_of_mem hiU, hU_card]
    simp only [prob, hsingle, htot_card, hiU, ↓reduceIte]
    field_simp [hpos.ne']
    linarith
  · have hpair_eq : ((U.powersetCard 33).filter (fun A => i ∈ A ∧ j ∈ A)).card =
        (((U.erase i).erase j).powersetCard 31).card := by
      refine Finset.card_bij (fun A _ => (A.erase i).erase j) ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA ⊢
        have hj_erase : j ∈ A.erase i := Finset.mem_erase.2 ⟨hij.symm, hA.2.2⟩
        refine ⟨Finset.erase_subset_erase j (Finset.erase_subset_erase i hA.1.1), ?_⟩
        rw [Finset.card_erase_of_mem hj_erase, Finset.card_erase_of_mem hA.2.1, hA.1.2]
      · intro A₁ hA₁ A₂ hA₂ heq
        simp only [Finset.mem_filter] at hA₁ hA₂
        have hj1 : j ∈ A₁.erase i := Finset.mem_erase.2 ⟨hij.symm, hA₁.2.2⟩
        have hj2 : j ∈ A₂.erase i := Finset.mem_erase.2 ⟨hij.symm, hA₂.2.2⟩
        have her : A₁.erase i = A₂.erase i := by
          rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, heq]
        rw [← Finset.insert_erase hA₁.2.1, ← Finset.insert_erase hA₂.2.1, her]
      · intro B hB
        simp only [Finset.mem_powersetCard] at hB
        have hjB : j ∉ B := fun h => (Finset.notMem_erase j (U.erase i)) (hB.1 h)
        have hiB : i ∉ insert j B := by
          rw [Finset.mem_insert]
          rintro (rfl | h)
          · exact hij rfl
          · exact (Finset.notMem_erase i U) (Finset.erase_subset j (U.erase i) (hB.1 h))
        refine ⟨insert i (insert j B), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.insert_subset_iff.2 ⟨hiU, Finset.insert_subset_iff.2
            ⟨hjU, hB.1.trans ((Finset.erase_subset j (U.erase i)).trans (Finset.erase_subset i U))⟩⟩,
            ?_⟩, Finset.mem_insert_self i _, Finset.mem_insert_of_mem (Finset.mem_insert_self j _)⟩
          rw [Finset.card_insert_of_notMem hiB, Finset.card_insert_of_notMem hjB, hB.2]
        · rw [Finset.erase_insert hiB, Finset.erase_insert hjB]
    have hj_in_erase : j ∈ U.erase i := Finset.mem_erase.2 ⟨hij.symm, hjU⟩
    have hpair : ((U.powersetCard 33).filter (fun A => i ∈ A ∧ j ∈ A)).card = Nat.choose 98 31 := by
      rw [hpair_eq, Finset.card_powersetCard, Finset.card_erase_of_mem hj_in_erase,
        Finset.card_erase_of_mem hiU, hU_card]
    simp only [prob, hpair, htot_card, hiU, hjU, and_self, ↓reduceIte]
    field_simp [hpos.ne']
    linarith
