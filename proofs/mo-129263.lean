import OMAStatements.S_mo_129263
import Mathlib

open OMA.S_mo_129263

namespace OMAH129263
theorem cnt1 (s : Finset ℕ) (i : ℕ) (hi : i ∈ s) (k : ℕ) :
    ((s.powersetCard (k+1)).filter (fun A => i ∈ A)).card = (s.card - 1).choose k := by
  rw [← Finset.card_erase_of_mem hi, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun A => A.erase i) (fun B => insert i B) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hA
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq]
    exact ⟨Finset.erase_subset_erase _ hA.1.1, by rw [Finset.card_erase_of_mem hA.2, hA.1.2]; rfl⟩
  · intro B hB
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hB
    have hiB : i ∉ B := fun h => by simpa using hB.1 h
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨Finset.insert_subset hi (hB.1.trans (Finset.erase_subset _ _)), ?_⟩, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem hiB, hB.2]
  · intro A hA
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hA
    exact Finset.insert_erase hA.2
  · intro B hB
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hB
    have hiB : i ∉ B := fun h => by simpa using hB.1 h
    exact Finset.erase_insert hiB

theorem cnt2 (s : Finset ℕ) (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (k : ℕ) :
    ((s.powersetCard (k+2)).filter (fun A => i ∈ A ∧ j ∈ A)).card = (s.card - 2).choose k := by
  have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hc : s.card - 2 = (s.erase i).card - 1 := by rw [Finset.card_erase_of_mem hi]; omega
  rw [hc, ← cnt1 (s.erase i) j hj' k]
  refine Finset.card_nbij' (fun A => A.erase i) (fun B => insert i B) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hA
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq]
    exact ⟨⟨Finset.erase_subset_erase _ hA.1.1, by rw [Finset.card_erase_of_mem hA.2.1, hA.1.2]; rfl⟩,
      Finset.mem_erase.mpr ⟨hij.symm, hA.2.2⟩⟩
  · intro B hB
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hB
    have hiB : i ∉ B := fun h => by simpa using hB.1.1 h
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨Finset.insert_subset hi (hB.1.1.trans (Finset.erase_subset _ _)), ?_⟩,
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hB.2⟩
    rw [Finset.card_insert_of_notMem hiB, hB.1.2]
  · intro A hA
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hA
    exact Finset.insert_erase hA.2.1
  · intro B hB
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hB
    have hiB : i ∉ B := fun h => by simpa using hB.1.1 h
    exact Finset.erase_insert hiB
end OMAH129263

open OMA.S_mo_129263 OMAH129263 in
theorem OMA.solution : type_of% @OMA.S_mo_129263.main := by
  intro i hi j hj hij
  have hU : U.card = 100 := by simp [U]
  have e1 := Nat.add_one_mul_choose_eq 99 32
  have e2 := Nat.add_one_mul_choose_eq 98 31
  have c0 : ((U.powersetCard 33).card : ℚ) = (Nat.choose 100 33 : ℚ) := by
    rw [Finset.card_powersetCard, hU]
  have q1 : ((100:ℕ) : ℚ) * (Nat.choose 99 32 : ℚ) = (Nat.choose 100 33 : ℚ) * ((33:ℕ):ℚ) := by
    exact_mod_cast e1
  have q2 : ((99:ℕ) : ℚ) * (Nat.choose 98 31 : ℚ) = (Nat.choose 99 32 : ℚ) * ((32:ℕ):ℚ) := by
    exact_mod_cast e2
  have hpos : (0:ℚ) < Nat.choose 100 33 := by exact_mod_cast Nat.choose_pos (by norm_num)
  push_cast at q1 q2
  constructor
  · unfold prob
    rw [cnt1 U i hi 32, hU, c0, if_pos hi]
    norm_num
    field_simp
    nlinarith
  · unfold prob
    rw [cnt2 U i j hi hj hij 31, hU, c0, if_pos ⟨hi, hj⟩]
    norm_num
    field_simp
    nlinarith
