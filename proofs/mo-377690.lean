import OMAStatements.S_mo_377690
theorem OMA.solution : type_of% @OMA.S_mo_377690.main := by
  classical
  intro I e b
  constructor
  · constructor
    · intro h i
      let f := fun j => if j = i then (1:ℝ) else 0
      have n : HasSum (fun j => f j ^ 2) 1 := by
        simpa [f, ite_pow] using (hasSum_ite_eq i (1:ℝ))
      have a : HasSum (fun j => e j * f j ^ 2) (e i) := by
        convert! hasSum_ite_eq i (e i) using 1
        funext j
        by_cases eq : j = i
        · subst j
          simp [f]
        · simp [f,eq]
      simpa using h f 1 (e i) n a
    · intro lower f N E n a
      exact hasSum_le (fun i => mul_le_mul_of_nonneg_right (lower i) (sq_nonneg _))
        (n.mul_left b) a
  · intro f N E n a
    have eig (r) (h : ∀ i, f i ≠ 0 → e i = r) : E = r*N := by
      apply a.unique
      convert! n.mul_left r using 1
      funext i
      by_cases z : f i = 0
      · simp [z]
      · rw [h i z]
    refine ⟨fun lower => ⟨?_,eig b⟩,eig⟩
    intro eq i hi
    by_contra bad
    have strict := mul_lt_mul_of_pos_right (lt_of_le_of_ne (lower i) (Ne.symm bad))
      (sq_pos_of_ne_zero hi)
    exact (hasSum_lt (fun j => mul_le_mul_of_nonneg_right (lower j) (sq_nonneg _))
      strict (n.mul_left b) a).ne eq.symm
