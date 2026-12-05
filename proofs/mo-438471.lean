import OMAStatements.S_mo_438471

/-!
# Proof for mo-438471: Symplectic forms in real dimension two

We prove `OMA.S_mo_438471.main`:
1. Every `2 × 2` real skew-symmetric matrix `A` has `A 0 0 = A 1 1 = 0` and
   `A 1 0 = -A 0 1`, hence equals `(A 0 1) • J` with determinant `(A 0 1) ^ 2`.
2. `(0, ∞)` and `(-∞, 0)` are connected and their union is `{t : ℝ | t ≠ 0}`.
-/

open OMA.S_mo_438471

/-- Full proof of `OMA.S_mo_438471.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_438471.main := by
  refine ⟨?_, isConnected_Ioi, isConnected_Iio, ?_⟩
  · intro A hA
    have h00 : A 0 0 = 0 := by
      have h := congrFun (congrFun hA 0) 0
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    have h11 : A 1 1 = 0 := by
      have h := congrFun (congrFun hA 1) 1
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    have h10 : A 1 0 = -A 0 1 := by
      have h := congrFun (congrFun hA 0) 1
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      linarith
    refine ⟨A 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [J, h00, h11, h10]
    · rw [Matrix.det_fin_two, h00, h11, h10]
      ring
  · ext t
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_setOf_eq]
    constructor
    · rintro (h | h) <;> linarith
    · intro ht
      rcases lt_trichotomy t 0 with h | rfl | h
      · exact Or.inr h
      · exact absurd rfl ht
      · exact Or.inl h
