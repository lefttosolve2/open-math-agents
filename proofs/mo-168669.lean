import OMAStatements.S_mo_168669

namespace OMA.X_mo_168669

open OMA.S_mo_168669

lemma pos_eq : pos = Set.range (fun t : ℝ => (Real.cosh t, Real.sinh t)) := by
  ext ⟨x, y⟩
  simp only [pos, Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Real.arsinh y, ?_, Real.sinh_arsinh y⟩
    rw [Real.cosh_arsinh]
    have h3 : x ^ 2 = 1 + y ^ 2 := by linarith
    rw [← h3, Real.sqrt_sq h2.le]
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨by nlinarith [Real.cosh_sq t], Real.cosh_pos t⟩

lemma neg_eq : neg = Set.range (fun t : ℝ => (-Real.cosh t, Real.sinh t)) := by
  ext ⟨x, y⟩
  simp only [neg, Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Real.arsinh y, ?_, Real.sinh_arsinh y⟩
    rw [Real.cosh_arsinh]
    have h3 : (-x) ^ 2 = 1 + y ^ 2 := by linarith
    rw [← h3, Real.sqrt_sq (by linarith)]
    ring
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨by nlinarith [Real.cosh_sq t], by linarith [Real.cosh_pos t]⟩

theorem X_main : IsConnected pos ∧ IsConnected neg ∧ Disjoint pos neg ∧
    pos ∪ neg = {p : ℝ × ℝ | p.1^2-p.2^2=1} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pos_eq]
    exact isConnected_range (by fun_prop)
  · rw [neg_eq]
    exact isConnected_range (by fun_prop)
  · rw [Set.disjoint_left]
    rintro p ⟨-, h1⟩ ⟨-, h2⟩
    linarith
  · ext ⟨x, y⟩
    simp only [pos, neg, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h
      rcases lt_trichotomy x 0 with hx | hx | hx
      · exact Or.inr ⟨h, hx⟩
      · subst hx
        nlinarith [sq_nonneg y]
      · exact Or.inl ⟨h, hx⟩

end OMA.X_mo_168669

theorem OMA.solution : type_of% @OMA.S_mo_168669.main := OMA.X_mo_168669.X_main
