import OMAStatements.S_mo_455928

namespace OMA.P_mo_455928

open OMA.S_mo_455928

theorem solution : ∀ m k r : ℕ, 0 < r →
    (Finset.univ : Edges m k).card = k*m^2 ∧
    ∀ s : Edges m k,
      (∀ i, leftDeg s i = 0 ∨ leftDeg s i = r) →
      (∀ j, rightDeg s j = 0 ∨ rightDeg s j = r) →
      (Finset.univ.filter (fun i => 0 < leftDeg s i)).card +
        (Finset.univ.filter (fun j => 0 < rightDeg s j)).card ≤ 2*m := by
  intro m k r hr
  refine ⟨?_, ?_⟩
  · simp [Fintype.card_prod]
    ring
  · intro s hL hR
    have hsumL : ∑ i : Fin m, leftDeg s i = s.card := by
      simp only [leftDeg, Finset.card_filter]
      rw [← Finset.sum_product']
      rw [show (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin (k * m))) = Finset.univ by
        ext p; simp]
      simp [Finset.sum_boole]
    have hsumR : ∑ j : Fin (k * m), rightDeg s j = s.card := by
      simp only [rightDeg, Finset.card_filter]
      rw [← Finset.sum_product']
      have heq : ∑ p ∈ (Finset.univ : Finset (Fin (k * m))) ×ˢ (Finset.univ : Finset (Fin m)),
          (if (p.2, p.1) ∈ s then 1 else 0) =
          ∑ p ∈ (Finset.univ : Finset (Fin m × Fin (k * m))), (if p ∈ s then 1 else 0) := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) (fun _ _ => Finset.mem_univ _)
          (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; simp at h; simp [h])
          (fun q _ => ⟨(q.2, q.1), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [heq]
      simp [Finset.sum_boole]
    have hLmul : ∑ i : Fin m, leftDeg s i =
        (Finset.univ.filter (fun i => 0 < leftDeg s i)).card * r := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < leftDeg s i)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < leftDeg s i), leftDeg s i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have := (Finset.mem_filter.mp hi).2
        omega
      have hr' : ∑ i ∈ Finset.univ.filter (fun i => 0 < leftDeg s i), leftDeg s i =
          ∑ _i ∈ Finset.univ.filter (fun i => 0 < leftDeg s i), r := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hpos := (Finset.mem_filter.mp hi).2
        rcases hL i with h | h
        · omega
        · exact h
      rw [h0, add_zero, hr', Finset.sum_const, smul_eq_mul]
    have hRmul : ∑ j : Fin (k * m), rightDeg s j =
        (Finset.univ.filter (fun j => 0 < rightDeg s j)).card * r := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 < rightDeg s j)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j => ¬ 0 < rightDeg s j), rightDeg s j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have := (Finset.mem_filter.mp hj).2
        omega
      have hr' : ∑ j ∈ Finset.univ.filter (fun j => 0 < rightDeg s j), rightDeg s j =
          ∑ _j ∈ Finset.univ.filter (fun j => 0 < rightDeg s j), r := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hpos := (Finset.mem_filter.mp hj).2
        rcases hR j with h | h
        · omega
        · exact h
      rw [h0, add_zero, hr', Finset.sum_const, smul_eq_mul]
    have heq_card : (Finset.univ.filter (fun i => 0 < leftDeg s i)).card =
        (Finset.univ.filter (fun j => 0 < rightDeg s j)).card := by
      have hmul : (Finset.univ.filter (fun i => 0 < leftDeg s i)).card * r =
          (Finset.univ.filter (fun j => 0 < rightDeg s j)).card * r := by
        rw [← hLmul, ← hRmul, hsumL, hsumR]
      exact Nat.eq_of_mul_eq_mul_right hr hmul
    have hle_m : (Finset.univ.filter (fun i => 0 < leftDeg s i)).card ≤ m := by
      calc (Finset.univ.filter (fun i => 0 < leftDeg s i)).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
        _ = m := Fintype.card_fin m
    omega

end OMA.P_mo_455928

theorem OMA.solution : type_of% @OMA.S_mo_455928.main := OMA.P_mo_455928.solution
