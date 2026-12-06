import OMAStatements.S_mo_129263
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

-- Problem: Variant of an Expander graph: Probability that S random points cast a shadow/projection of size at most S/2 on each face of a cube.
-- Upstream: formal-conjectures statements/mo-129263.lean:0 (declaration OMA.S_mo_129263.main)
-- Credit: @kub-inst (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Proof_mo_129263

open Finset

lemma card_powersetCard_filter_mem {s : Finset ℕ} {k i : ℕ} (hi : i ∈ s) :
    ((s.powersetCard (k + 1)).filter (fun A => i ∈ A)).card = (s.erase i).card.choose k := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun A _ => A.erase i) ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter, mem_powersetCard] at hA
    simp only [mem_powersetCard]
    refine ⟨Finset.erase_subset_erase i hA.1.1, ?_⟩
    rw [Finset.card_erase_of_mem hA.2, hA.1.2]
    omega
  · intro A₁ hA₁ A₂ hA₂ heq
    simp only [mem_filter] at hA₁ hA₂
    rw [← Finset.insert_erase hA₁.2, heq, Finset.insert_erase hA₂.2]
  · intro B hB
    simp only [mem_powersetCard] at hB
    have hiB : i ∉ B := fun h => (Finset.mem_erase.mp (hB.1 h)).1 rfl
    refine ⟨insert i B, ?_, Finset.erase_insert hiB⟩
    simp only [mem_filter, mem_powersetCard, mem_insert, true_or, and_true]
    refine ⟨Finset.insert_subset hi (hB.1.trans (Finset.erase_subset i s)), ?_⟩
    rw [Finset.card_insert_of_notMem hiB, hB.2]

lemma card_powersetCard_filter_mem_two {s : Finset ℕ} {k i j : ℕ}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ((s.powersetCard (k + 2)).filter (fun A => i ∈ A ∧ j ∈ A)).card =
      ((s.erase i).erase j).card.choose k := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun A _ => (A.erase i).erase j) ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter, mem_powersetCard] at hA
    simp only [mem_powersetCard]
    have hjAi : j ∈ A.erase i := Finset.mem_erase.mpr ⟨hij.symm, hA.2.2⟩
    refine ⟨Finset.erase_subset_erase j (Finset.erase_subset_erase i hA.1.1), ?_⟩
    rw [Finset.card_erase_of_mem hjAi, Finset.card_erase_of_mem hA.2.1, hA.1.2]
    omega
  · intro A₁ hA₁ A₂ hA₂ heq
    simp only [mem_filter] at hA₁ hA₂
    have hj₁ : j ∈ A₁.erase i := Finset.mem_erase.mpr ⟨hij.symm, hA₁.2.2⟩
    have hj₂ : j ∈ A₂.erase i := Finset.mem_erase.mpr ⟨hij.symm, hA₂.2.2⟩
    have h1 : A₁.erase i = A₂.erase i := by
      rw [← Finset.insert_erase hj₁, heq, Finset.insert_erase hj₂]
    rw [← Finset.insert_erase hA₁.2.1, h1, Finset.insert_erase hA₂.2.1]
  · intro B hB
    simp only [mem_powersetCard] at hB
    have hjB : j ∉ B := fun h => (Finset.mem_erase.mp (hB.1 h)).1 rfl
    have hiB : i ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hB.1 h)).2).1 rfl
    have hi_ins : i ∉ insert j B := by
      simp only [mem_insert, not_or]
      exact ⟨hij, hiB⟩
    refine ⟨insert i (insert j B), ?_, ?_⟩
    · simp only [mem_filter, mem_powersetCard, mem_insert, true_or, or_true, and_self, and_true]
      refine ⟨Finset.insert_subset hi (Finset.insert_subset hj
        (hB.1.trans ((Finset.erase_subset j _).trans (Finset.erase_subset i s)))), ?_⟩
      rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hjB, hB.2]
    · rw [Finset.erase_insert hi_ins, Finset.erase_insert hjB]

end OMA.Proof_mo_129263

theorem OMA.solution : type_of% @OMA.S_mo_129263.main := by
  intro i hi j hj hij
  have hU_card : OMA.S_mo_129263.U.card = 100 := Finset.card_range 100
  have hU_erase1 : (OMA.S_mo_129263.U.erase i).card = 99 := by
    rw [Finset.card_erase_of_mem hi, hU_card]
  have hU_erase2 : ((OMA.S_mo_129263.U.erase i).erase j).card = 98 := by
    have hj' : j ∈ OMA.S_mo_129263.U.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
    rw [Finset.card_erase_of_mem hj', hU_erase1]
  have hc100_pos : (0 : ℚ) < (Nat.choose 100 33 : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : 33 ≤ 100)
  have hc100_ne : (Nat.choose 100 33 : ℚ) ≠ 0 := ne_of_gt hc100_pos
  have hrel1 : (100 : ℚ) * (Nat.choose 99 32 : ℚ) = (Nat.choose 100 33 : ℚ) * 33 := by
    exact_mod_cast Nat.add_one_mul_choose_eq 99 32
  have hrel2 : (99 : ℚ) * (Nat.choose 98 31 : ℚ) = (Nat.choose 99 32 : ℚ) * 32 := by
    exact_mod_cast Nat.add_one_mul_choose_eq 98 31
  constructor
  · unfold OMA.S_mo_129263.prob
    rw [if_pos hi, Finset.card_powersetCard, hU_card,
        OMA.Proof_mo_129263.card_powersetCard_filter_mem hi, hU_erase1]
    field_simp [hc100_ne]
    linarith
  · unfold OMA.S_mo_129263.prob
    rw [if_pos ⟨hi, hj⟩, Finset.card_powersetCard, hU_card,
        OMA.Proof_mo_129263.card_powersetCard_filter_mem_two hi hj hij, hU_erase2]
    field_simp [hc100_ne]
    linarith
