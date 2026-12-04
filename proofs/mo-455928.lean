import OMAStatements.S_mo_455928

-- Problem: mo-455928
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_455928.main := by
  intro m k r hr
  refine ⟨?_, ?_⟩
  · simp [Fintype.card_prod]; ring
  · intro s hl hrt
    have hs : s.card = ∑ p : Fin m × Fin (k*m), if p ∈ s then 1 else 0 := by
      first
        | simp
        | (rw [← Finset.card_filter]; simp)
        | (rw [← Finset.card_filter]; congr 1; ext p; simp)
    have h1 : ∑ i, OMA.S_mo_455928.leftDeg s i = s.card := by
      rw [hs, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [OMA.S_mo_455928.leftDeg, Finset.card_filter]
    have h2 : ∑ j, OMA.S_mo_455928.rightDeg s j = s.card := by
      rw [hs, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [OMA.S_mo_455928.rightDeg, Finset.card_filter]
    have h3 : ∑ i, OMA.S_mo_455928.leftDeg s i = r * (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card := by
      rw [Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hl i with h | h <;> simp [h, hr]
    have h4 : ∑ j, OMA.S_mo_455928.rightDeg s j = r * (Finset.univ.filter (fun j => 0 < OMA.S_mo_455928.rightDeg s j)).card := by
      rw [Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases hrt j with h | h <;> simp [h, hr]
    have hab : (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card = (Finset.univ.filter (fun j => 0 < OMA.S_mo_455928.rightDeg s j)).card :=
      Nat.eq_of_mul_eq_mul_left hr (by rw [← h3, ← h4, h1, h2])
    have hA : (Finset.univ.filter (fun i => 0 < OMA.S_mo_455928.leftDeg s i)).card ≤ m :=
      le_trans (Finset.card_le_univ _) (le_of_eq (Fintype.card_fin m))
    omega
