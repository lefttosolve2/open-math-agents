import OMAStatements.S_mo_168669
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_168669.main := by
  have hpos : OMA.S_mo_168669.pos = Set.range (fun t : ℝ => (Real.cosh t, Real.sinh t)) := by
    ext ⟨x, y⟩
    simp only [OMA.S_mo_168669.pos, Set.mem_setOf_eq, Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Real.arsinh y, ?_, Real.sinh_arsinh y⟩
      rw [Real.cosh_arsinh, ← Real.sqrt_sq h2.le]
      congr 1
      linarith
    · rintro ⟨t, rfl, rfl⟩
      exact ⟨Real.cosh_sq_sub_sinh_sq t, Real.cosh_pos t⟩
  have hneg : OMA.S_mo_168669.neg = Set.range (fun t : ℝ => (-Real.cosh t, Real.sinh t)) := by
    ext ⟨x, y⟩
    simp only [OMA.S_mo_168669.neg, Set.mem_setOf_eq, Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Real.arsinh y, ?_, Real.sinh_arsinh y⟩
      rw [Real.cosh_arsinh, ← neg_neg x, ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ -x)]
      congr 2
      linarith
    · rintro ⟨t, rfl, rfl⟩
      refine ⟨by rw [neg_sq]; exact Real.cosh_sq_sub_sinh_sq t, by linarith [Real.cosh_pos t]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpos]
    exact isConnected_range (by fun_prop)
  · rw [hneg]
    exact isConnected_range (by fun_prop)
  · rw [Set.disjoint_iff]
    rintro p ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    linarith
  · ext ⟨x, y⟩
    simp only [OMA.S_mo_168669.pos, OMA.S_mo_168669.neg, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy x 0 with hx | hx | hx
      · exact Or.inr ⟨h, hx⟩
      · subst hx
        nlinarith [sq_nonneg y]
      · exact Or.inl ⟨h, hx⟩
