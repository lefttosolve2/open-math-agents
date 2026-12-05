import OMAStatements.S_mo_455928
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455928.main := by

  intro m k r hr
  refine ⟨?_, ?_⟩
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  · intro s hl hrt
    have hdc : ∑ i : Fin m, OMA.S_mo_455928.leftDeg s i
        = ∑ j : Fin (k*m), OMA.S_mo_455928.rightDeg s j :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i j => (i, j) ∈ s)
    have hL : ∑ i : Fin m, OMA.S_mo_455928.leftDeg s i
        = (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card * r := by
      rw [Finset.card_eq_sum_ones, Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      rcases hl i with h | h
      · simp [h]
      · simp [h, hr]
    have hR : ∑ j : Fin (k*m), OMA.S_mo_455928.rightDeg s j
        = (Finset.univ.filter (fun j => 0 < OMA.S_mo_455928.rightDeg s j)).card * r := by
      rw [Finset.card_eq_sum_ones, Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      rcases hrt j with h | h
      · simp [h]
      · simp [h, hr]
    have heq : (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card
        = (Finset.univ.filter (fun j => 0 < OMA.S_mo_455928.rightDeg s j)).card :=
      Nat.eq_of_mul_eq_mul_right hr (by rw [← hL, ← hR, hdc])
    have hLm : (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card ≤ m := by
      calc (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
    omega
