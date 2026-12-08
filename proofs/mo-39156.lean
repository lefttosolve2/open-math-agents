import OMAStatements.S_mo_39156
import Mathlib

open OMA.S_mo_39156


theorem OMA.solution : type_of% @OMA.S_mo_39156.main := by
  intro n k l F hk hi
  have hdisj : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.powersetCard l) := by
    intro A hA B hB hAB
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSA hSB
    rw [Finset.mem_powersetCard] at hSA hSB
    have h1 := Finset.card_le_card (Finset.subset_inter hSA.1 hSB.1)
    have h2 := hi A hA B hB hAB
    omega
  have hsub : F.biUnion (fun A => A.powersetCard l) ⊆
      (Finset.univ : Finset (Fin n)).powersetCard l := by
    intro S hS
    obtain ⟨A, -, hS⟩ := Finset.mem_biUnion.1 hS
    rw [Finset.mem_powersetCard] at hS ⊢
    exact ⟨Finset.subset_univ _, hS.2⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at h
  rwa [Finset.sum_congr rfl (fun A hA => by rw [Finset.card_powersetCard, hk A hA]),
    Finset.sum_const, smul_eq_mul] at h
