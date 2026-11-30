import OMAStatements.S_mo_129263
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

-- Problem: pairwise independence with sizes 33 and 100 (MathOverflow 129263)
-- Upstream: formal-conjectures statements/mo-129263.lean (declaration OMA.S_mo_129263.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- A ↦ A.erase i is a bijection from the k+1-subsets containing i onto the k-subsets of
-- U \ {i}; so P(i ∈ A) = (200/201)(33/100) + 1/201 = 1/3 and
-- P(i, j ∈ A) = (200/201)(33·32)/(100·99) + 1/201 = 1/9.

namespace OMA.P129263

open Finset

theorem count (s : Finset ℕ) (i : ℕ) (hi : i ∈ s) (k : ℕ) (P : Finset ℕ → Prop)
    [DecidablePred P] :
    ((s.powersetCard (k + 1)).filter (fun A => i ∈ A ∧ P A)).card =
      (((s.erase i).powersetCard k).filter (fun B => P (insert i B))).card := by
  apply Finset.card_nbij' (fun A => A.erase i) (fun B => insert i B)
  · intro A hA
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hA ⊢
    obtain ⟨⟨hs, hc⟩, hiA, hP⟩ := hA
    refine ⟨⟨erase_subset_erase i hs, ?_⟩, ?_⟩
    · rw [card_erase_of_mem hiA, hc]; rfl
    · rw [insert_erase hiA]; exact hP
  · intro B hB
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hB ⊢
    obtain ⟨⟨hs, hc⟩, hP⟩ := hB
    have hiB : i ∉ B := fun h => by simpa using hs h
    refine ⟨⟨insert_subset hi (hs.trans (erase_subset i s)), ?_⟩, mem_insert_self i B, hP⟩
    rw [card_insert_of_notMem hiB, hc]
  · intro A hA
    simp only [coe_filter, Set.mem_setOf_eq] at hA
    exact insert_erase hA.2.1
  · intro B hB
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hB
    have hiB : i ∉ B := fun h => by simpa using hB.1.1 h
    exact erase_insert hiB

theorem one (s : Finset ℕ) (i : ℕ) (hi : i ∈ s) (k : ℕ) :
    ((s.powersetCard (k + 1)).filter (fun A => i ∈ A)).card = (s.card - 1).choose k := by
  have h := count s i hi k (fun _ => True)
  simp only [and_true] at h
  rw [h, Finset.filter_true_of_mem (fun _ _ => trivial), card_powersetCard, card_erase_of_mem hi]

theorem two (s : Finset ℕ) (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (k : ℕ) :
    ((s.powersetCard (k + 2)).filter (fun A => i ∈ A ∧ j ∈ A)).card = (s.card - 2).choose k := by
  rw [count s i hi (k + 1) (fun A => j ∈ A)]
  have e : ∀ B : Finset ℕ, (j ∈ insert i B) ↔ j ∈ B := fun B => by
    simp [Ne.symm hij]
  simp only [e]
  rw [one (s.erase i) j (mem_erase.2 ⟨Ne.symm hij, hj⟩) k, card_erase_of_mem hi]
  congr 1

end OMA.P129263

theorem OMA.solution : type_of% @OMA.S_mo_129263.main := by
  intro i hi j hj hij
  have hU : OMA.S_mo_129263.U.card = 100 := by simp [OMA.S_mo_129263.U]
  have hiU : i ∈ OMA.S_mo_129263.U := hi
  have c1 := OMA.P129263.one _ i hi 32
  have c2 := OMA.P129263.two _ i j hi hj hij 31
  rw [hU] at c1 c2
  have hall : (OMA.S_mo_129263.U.powersetCard 33).card = (100 : ℕ).choose 33 := by
    rw [Finset.card_powersetCard, hU]
  have r1 := Nat.add_one_mul_choose_eq 99 32
  have r2 := Nat.add_one_mul_choose_eq 98 31
  have hpos : ((100 : ℕ).choose 33 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by norm_num : 33 ≤ 100)).ne'
  have q1 : (100 : ℚ) * ((99 : ℕ).choose 32 : ℚ) = ((100 : ℕ).choose 33 : ℚ) * 33 := by
    exact_mod_cast r1
  have q2 : (99 : ℚ) * ((98 : ℕ).choose 31 : ℚ) = ((99 : ℕ).choose 32 : ℚ) * 32 := by
    exact_mod_cast r2
  have nU : ¬ (OMA.S_mo_129263.U ∈ OMA.S_mo_129263.U.powersetCard 33) := by
    simp [Finset.mem_powersetCard, hU]
  refine ⟨?_, ?_⟩
  · unfold OMA.S_mo_129263.prob
    rw [show (32 + 1 : ℕ) = 33 from rfl] at c1
    rw [c1, hall, if_pos hiU]
    simp only [show (100 - 1 : ℕ) = 99 from rfl]
    field_simp
    linear_combination (6 : ℚ) * q1
  · unfold OMA.S_mo_129263.prob
    rw [show (31 + 2 : ℕ) = 33 from rfl] at c2
    rw [c2, hall, if_pos ⟨hiU, hj⟩]
    simp only [show (100 - 2 : ℕ) = 98 from rfl]
    field_simp
    linear_combination (200 / 11 : ℚ) * q2 + (64 / 11 : ℚ) * q1
