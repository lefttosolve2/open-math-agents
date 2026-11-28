import OMAReductions.R_Erdos643_erdos_643_parts_ii_R3
import Mathlib

/-!
# Pre-verified proof of PR #40718 H1 (`Erdos643.erdos_643.parts.ii.R3.H1`)
Star lower bound: for `1 ≤ t ≤ n`, `(n - 1).choose (t - 1) ≤ Hypergraph.extremalNumber n t (fun H ↦ ¬ H.HasRepeatedDisjointUnion)`.
Credit: @DPS0340
-/

namespace Scratch40718H1

open Finset

theorem h1 :
    ∀ t n : ℕ, 1 ≤ t → t ≤ n →
      (n - 1).choose (t - 1) ≤
        Hypergraph.extremalNumber n t (fun H ↦ ¬ H.HasRepeatedDisjointUnion) := by
  intro t n ht htn
  classical
  let v0 : Fin n := ⟨0, by omega⟩
  let S : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).erase v0).powersetCard (t - 1)
  let H : Finset (Finset (Fin n)) := S.image (insert v0)
  have hS_notMem : ∀ e ∈ S, v0 ∉ e := by
    intro e he hv
    have hsub := (Finset.mem_powersetCard.mp he).1
    exact (Finset.mem_erase.mp (hsub hv)).1 rfl
  have hH_sub : H ⊆ (Finset.univ : Finset (Fin n)).powersetCard t := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    have he_card : e.card = t - 1 := (Finset.mem_powersetCard.mp he).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem (hS_notMem e he), he_card]
    omega
  have hH_free : ¬ H.HasRepeatedDisjointUnion := by
    rintro ⟨A, hA, B, hB, _, _, _, _, hAB, _⟩
    obtain ⟨eA, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨eB, _, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.disjoint_left.mp hAB (Finset.mem_insert_self v0 eA) (Finset.mem_insert_self v0 eB)
  have hH_card : H.card = (n - 1).choose (t - 1) := by
    have hinj : Set.InjOn (insert v0) (S : Set (Finset (Fin n))) := by
      intro e₁ he₁ e₂ he₂ heq
      have h1 : (insert v0 e₁).erase v0 = e₁ := Finset.erase_insert (hS_notMem e₁ he₁)
      have h2 : (insert v0 e₂).erase v0 = e₂ := Finset.erase_insert (hS_notMem e₂ he₂)
      rw [← h1, ← h2, heq]
    calc H.card = S.card := Finset.card_image_of_injOn hinj
      _ = ((Finset.univ : Finset (Fin n)).erase v0).card.choose (t - 1) := Finset.card_powersetCard _ _
      _ = (n - 1).choose (t - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
  rw [← hH_card]
  unfold Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hH_sub, hH_free⟩

end Scratch40718H1

theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R3.H1 := Scratch40718H1.h1
