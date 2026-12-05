import OMAStatements.S_mo_129263
import Mathlib.Tactic

namespace OMA.P_mo_129263

open OMA.S_mo_129263

private lemma card_filter_mem {i : ℕ} (hi : i ∈ U) :
    ((U.powersetCard 33).filter (fun A => i ∈ A)).card = Nat.choose 99 32 := by
  have h1 : ((U.powersetCard 33).filter (fun A => i ∈ A)).card =
      ((U.erase i).powersetCard 32).card := by
    refine Finset.card_bij (fun A _ => A.erase i) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase i hA.1.1, ?_⟩
      rw [Finset.card_erase_of_mem hA.2, hA.1.2]
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [Finset.mem_filter] at hA₁ hA₂
      rw [← Finset.insert_erase hA₁.2, ← Finset.insert_erase hA₂.2, heq]
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      have hiB : i ∉ B := fun h => (Finset.mem_erase.mp (hB.1 h)).1 rfl
      refine ⟨insert i B, ?_, Finset.erase_insert hiB⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.insert_subset hi (hB.1.trans (Finset.erase_subset i U)), ?_⟩
      rw [Finset.card_insert_of_notMem hiB, hB.2]
  rw [h1, Finset.card_powersetCard, Finset.card_erase_of_mem hi]
  simp [U]

private lemma card_filter_mem_pair {i j : ℕ} (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j) :
    ((U.powersetCard 33).filter (fun A => i ∈ A ∧ j ∈ A)).card = Nat.choose 98 31 := by
  have h1 : ((U.powersetCard 33).filter (fun A => i ∈ A ∧ j ∈ A)).card =
      (((U.erase i).erase j).powersetCard 31).card := by
    refine Finset.card_bij (fun A _ => (A.erase i).erase j) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hA
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase j (Finset.erase_subset_erase i hA.1.1), ?_⟩
      have hj' : j ∈ A.erase i := Finset.mem_erase.mpr ⟨hij.symm, hA.2.2⟩
      rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hA.2.1, hA.1.2]
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [Finset.mem_filter] at hA₁ hA₂
      have hj1 : j ∈ A₁.erase i := Finset.mem_erase.mpr ⟨hij.symm, hA₁.2.2⟩
      have hj2 : j ∈ A₂.erase i := Finset.mem_erase.mpr ⟨hij.symm, hA₂.2.2⟩
      have heq' : A₁.erase i = A₂.erase i := by
        rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, heq]
      rw [← Finset.insert_erase hA₁.2.1, ← Finset.insert_erase hA₂.2.1, heq']
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      have hjB : j ∉ B := fun h => (Finset.mem_erase.mp (hB.1 h)).1 rfl
      have hiB : i ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hB.1 h)).2).1 rfl
      have hiB' : i ∉ insert j B := by
        simp [Finset.mem_insert, hij, hiB]
      refine ⟨insert i (insert j B), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or,
          or_true, and_self, and_true]
        refine ⟨Finset.insert_subset hi (Finset.insert_subset hj
          (hB.1.trans ((Finset.erase_subset j _).trans (Finset.erase_subset i U)))), ?_⟩
        rw [Finset.card_insert_of_notMem hiB', Finset.card_insert_of_notMem hjB, hB.2]
      · rw [Finset.erase_insert hiB', Finset.erase_insert hjB]
  have hj' : j ∈ U.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  rw [h1, Finset.card_powersetCard, Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi]
  simp [U]

theorem solution :
    ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      prob (fun A => i ∈ A) = 1 / 3 ∧ prob (fun A => i ∈ A ∧ j ∈ A) = 1 / 3 * (1 / 3) := by
  intro i hi j hj hij
  have hcardU : (U.powersetCard 33).card = Nat.choose 100 33 := by
    rw [Finset.card_powersetCard]
    simp [U]
  have hpos100 : (0 : ℚ) < Nat.choose 100 33 := by
    exact_mod_cast Nat.choose_pos (by norm_num : 33 ≤ 100)
  have hpos99 : (0 : ℚ) < Nat.choose 99 32 := by
    exact_mod_cast Nat.choose_pos (by norm_num : 32 ≤ 99)
  have hrel1 : (100 : ℚ) * Nat.choose 99 32 = Nat.choose 100 33 * 33 := by
    exact_mod_cast Nat.add_one_mul_choose_eq 99 32
  have hrel2 : (99 : ℚ) * Nat.choose 98 31 = Nat.choose 99 32 * 32 := by
    exact_mod_cast Nat.add_one_mul_choose_eq 98 31
  constructor
  · unfold prob
    rw [card_filter_mem hi, hcardU, if_pos hi]
    have hdiv : (Nat.choose 99 32 : ℚ) / Nat.choose 100 33 = 33 / 100 := by
      rw [div_eq_div_iff hpos100.ne' (by norm_num)]
      linarith
    rw [mul_div_assoc, hdiv]
    norm_num
  · unfold prob
    rw [card_filter_mem_pair hi hj hij, hcardU, if_pos ⟨hi, hj⟩]
    have hdiv : (Nat.choose 98 31 : ℚ) / Nat.choose 100 33 = 32 / 300 := by
      rw [div_eq_div_iff hpos100.ne' (by norm_num)]
      linear_combination (100 / 33 : ℚ) * hrel2 + (32 / 33 : ℚ) * hrel1
    rw [mul_div_assoc, hdiv]
    norm_num

end OMA.P_mo_129263

theorem OMA.solution : type_of% @OMA.S_mo_129263.main := OMA.P_mo_129263.solution
