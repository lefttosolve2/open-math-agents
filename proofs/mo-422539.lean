import OMAStatements.S_mo_422539

open MvPolynomial OMA.S_mo_422539

theorem OMA.solution : type_of% @OMA.S_mo_422539.main := by
  intro a
  have h (n : ℕ) : bind₁ (triangular a) (triangular a n) = X n := by
    cases n with
    | zero => simp [triangular]
    | succ n =>
      simp only [triangular, map_sub, map_mul, map_pow, bind₁_C_right, bind₁_X_right]
      simp
  refine ⟨h, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero =>
      simp only [triangular, Nat.zero_add, totalDegree_X, le_refl, vars_X, Finset.mem_singleton]
      exact ⟨trivial, fun j hj => hj.le, isWeightedHomogeneous_X _ _ _⟩
    | succ n =>
      rw [triangular]
      refine ⟨?_, ?_, ?_⟩
      · apply (totalDegree_sub _ _).trans
        apply max_le
        · calc
            _ ≤ (C (a n) : MvPolynomial ℕ ℂ).totalDegree + ((X 0 : MvPolynomial ℕ ℂ)^(n+2)).totalDegree :=
              totalDegree_mul _ _
            _ = _ := by simp
        · simp
      · intro j hj
        rcases Finset.mem_union.mp (vars_sub_subset _ hj) with hh | hh
        · rcases Finset.mem_union.mp (vars_mul _ _ hh) with hh | hh
          · simp at hh
          · have := vars_pow _ _ hh
            simp at this
            omega
        · simp at hh
          omega
      · have hX := isWeightedHomogeneous_X (R := ℂ) (fun j : ℕ => j + 1) 0
        have hP : IsWeightedHomogeneous (fun j : ℕ => j + 1)
            (C (a n) * X 0 ^ (n + 2)) (n + 2) := by
          simpa using (hX.pow (n+2)).C_mul (a n)
        exact hP.sub (isWeightedHomogeneous_X _ _ _)
  · intro n he
    have hEval := congrArg (eval fun j : ℕ => if j = n+1 then (1 : ℂ) else 0) he
    norm_num [triangular] at hEval
  · have he : (bind₁ (triangular a)).comp (bind₁ (triangular a)) = AlgHom.id ℂ _ := by
      apply algHom_ext
      intro n
      simpa only [AlgHom.comp_apply, bind₁_X_right, AlgHom.id_apply] using h n
    intro p
    exact DFunLike.congr_fun he p
