import OMAStatements.S_mo_168669

namespace OMA.P_mo_168669

open OMA.S_mo_168669

theorem solution : IsConnected pos ∧ IsConnected neg ∧ Disjoint pos neg ∧
  pos ∪ neg = {p : ℝ × ℝ | p.1^2-p.2^2=1} := by
  have hpos_eq : pos = (fun t : ℝ => (Real.sqrt (1 + t ^ 2), t)) '' Set.univ := by
    ext ⟨x, y⟩
    simp only [pos, Set.mem_setOf_eq, Set.mem_image, Set.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, hx⟩
      refine ⟨y, ?_, rfl⟩
      have h1 : 1 + y ^ 2 = x ^ 2 := by linarith
      rw [h1, Real.sqrt_sq (le_of_lt hx)]
    · rintro ⟨t, rfl, rfl⟩
      refine ⟨?_, Real.sqrt_pos.mpr (by positivity)⟩
      rw [Real.sq_sqrt (by positivity)]
      ring
  have hneg_eq : neg = (fun t : ℝ => (-Real.sqrt (1 + t ^ 2), t)) '' Set.univ := by
    ext ⟨x, y⟩
    simp only [neg, Set.mem_setOf_eq, Set.mem_image, Set.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, hx⟩
      refine ⟨y, ?_, rfl⟩
      have h1 : 1 + y ^ 2 = (-x) ^ 2 := by linarith
      rw [h1, Real.sqrt_sq (by linarith)]
      ring
    · rintro ⟨t, rfl, rfl⟩
      refine ⟨?_, by linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 1 + t ^ 2 by positivity)]⟩
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + t ^ 2 by positivity)
      nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpos_eq]
    exact isConnected_univ.image _ (Continuous.continuousOn (by fun_prop))
  · rw [hneg_eq]
    exact isConnected_univ.image _ (Continuous.continuousOn (by fun_prop))
  · exact Set.disjoint_left.mpr fun p h1 h2 => by linarith [h1.2, h2.2]
  · ext p
    simp only [Set.mem_union, pos, neg, Set.mem_setOf_eq]
    constructor
    · tauto
    · intro h
      have hp : p.1 ≠ 0 := by intro h0; nlinarith
      rcases lt_or_gt_of_ne hp with h1 | h1
      · exact Or.inr ⟨h, h1⟩
      · exact Or.inl ⟨h, h1⟩

end OMA.P_mo_168669

theorem OMA.solution : type_of% @OMA.S_mo_168669.main := OMA.P_mo_168669.solution
