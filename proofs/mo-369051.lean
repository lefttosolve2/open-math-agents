import OMAStatements.S_mo_369051
import Mathlib

-- Degree bound: e -> e.erase i injects the edges through i into the (k-1)-subsets of the other
-- n-1 vertices. Degree sum: double counting incidences gives |E| * k.

theorem OMA.solution : type_of% @OMA.S_mo_369051.main := by
  intro n k E hE
  constructor
  · intro i
    have hcard : ((Finset.univ.erase i : Finset (Fin n)).powersetCard (k - 1)).card
        = (n - 1).choose (k - 1) := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
    rw [← hcard]
    apply Finset.card_le_card_of_injOn (fun e => e.erase i)
    · intro e he
      have he' := Finset.mem_filter.mp he
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase i (Finset.subset_univ e), ?_⟩
      rw [Finset.card_erase_of_mem he'.2, hE e he'.1]
    · intro e he e' he' h
      have h1 := (Finset.mem_filter.mp he).2
      have h2 := (Finset.mem_filter.mp he').2
      have h' : e.erase i = e'.erase i := h
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, h']
  · have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset (Fin n))) (t := E) (fun i e => i ∈ e)
    have h1 : ∑ i : Fin n, (E.filter (fun e => i ∈ e)).card = ∑ e ∈ E, e.card := by
      rw [show (∑ i : Fin n, (E.filter (fun e => i ∈ e)).card)
        = ∑ i ∈ (Finset.univ : Finset (Fin n)), (E.bipartiteAbove (fun i e => i ∈ e) i).card from rfl,
        hdc]
      apply Finset.sum_congr rfl
      intro e _
      congr 1
      ext i
      simp [Finset.bipartiteBelow]
    rw [h1, Finset.sum_congr rfl (fun e he => hE e he), Finset.sum_const, smul_eq_mul]
    exact Dvd.intro_left _ rfl
