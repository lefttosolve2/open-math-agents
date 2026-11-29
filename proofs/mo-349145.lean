import OMAStatements.S_mo_349145

open OMA.S_mo_349145 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_349145.main := by
  constructor
  · intro n G inst
    have hn (i : Fin n) (h : 0 < G.degree i) : 0 < weight G i :=
      Real.sqrt_pos.2 (Nat.cast_pos.mpr h)
    have hs (i : Fin n) : weight G i ^ 2 = (G.degree i : ℝ) := Real.sq_sqrt (by positivity)
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      simp only [transpose_apply, normalized, of_apply]
      by_cases h : G.Adj i j
      · simp [h, h.symm, mul_comm]
      · have hji : ¬ G.Adj j i := fun t => h t.symm
        simp only [if_neg hji, if_neg h]
    · intro i
      by_cases h : G.degree i = 0
      · simp [scale, h]
      · simpa [scale, h] using (hn i (Nat.pos_of_ne_zero h)).ne'
    · ext i j
      simp only [diagonal_mul, mul_diagonal, normalized, walk, of_apply]
      by_cases h : G.Adj i j
      · have hi := hn i h.degree_pos_left
        have hj := hn j h.degree_pos_right
        simp [h, scale, h.degree_pos_left.ne', h.degree_pos_right.ne', ← hs i]
        <;> field_simp
      · simp [h]
    · ext i
      change (∑ j, normalized G i j * weight G j) = weight G i
      have entry (j : Fin n) : normalized G i j * weight G j =
          if G.Adj i j then (weight G i)⁻¹ else 0 := by
        by_cases h : G.Adj i j
        · simp [normalized, h, (hn j h.degree_pos_right).ne', mul_assoc, mul_comm, mul_left_comm]
        · simp [normalized, h]
      simp only [entry, ← Finset.sum_filter, ← G.neighborFinset_eq_filter,
        Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, ← hs i]
      by_cases h : weight G i = 0 <;> simp [h, pow_two, mul_assoc]
  · have leaf (i : Fin 5) (h : i ≠ 0) := SimpleGraph.degree_starGraph_of_ne_center h
    norm_num [Fin.sum_univ_succ, normalized, weight, SimpleGraph.degree_starGraph_center,
      SimpleGraph.starGraph_adj, leaf, Real.sqrt_eq_iff_eq_sq]
    have h₂ : (0 : Fin 5) ≠ 2 := by decide
    have h₃ : (0 : Fin 5) ≠ (2 : Fin 4).succ := by decide
    have h₄ : (0 : Fin 5) ≠ (2 : Fin 3).succ.succ := by decide
    norm_num [h₂, h₃, h₄]
