import OMAStatements.S_mo_266783

open OMA.S_mo_266783

theorem OMA.solution : type_of% @OMA.S_mo_266783.main := by
  intro K _ _ _
  classical
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  have ha0 : a ≠ 0 := fun h => ha (by simp [h])
  have ha1 : a ≠ 1 := fun h => ha (by simp [h])
  have hA : (1 : K) + a ^ 2 ≠ 0 := by
    intro h
    have h' : (a + 1) ^ 2 = 0 := by linear_combination h + a * h2
    have h'' : a + 1 = 0 := pow_eq_zero_iff (by norm_num) |>.mp h'
    exact ha1 (by linear_combination h'' - h2)
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
  refine ⟨fun _ => 1, fun _ => a ^ 2,
    MvPolynomial.X 0 + MvPolynomial.C (a ^ 2),
    MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨one_ne_zero, ha2⟩
  · intro h
    have h0 := congrFun h 0
    apply hA
    rw [h0]
    linear_combination a ^ 2 * h2
  · intro h
    have h0 := congrArg (MvPolynomial.eval (fun _ => (1 : K))) h
    simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C] at h0
    apply hA
    linear_combination h0 + a * h2
  · intro z
    simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, div_one]
    linear_combination (-a * z 0 * (1 + a ^ 2) - a * (z 0 ^ 2 + a ^ 2) + 2 * a ^ 2 * z 0) * h2
  · intro z
    simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    have ht : z 0 ^ 2 / a ^ 2 * a ^ 2 = z 0 ^ 2 := div_mul_cancel₀ _ ha2
    linear_combination (-a * z 0 * (1 + a ^ 2) - a * (z 0 ^ 2 + a ^ 2) + 2 * a ^ 2 * z 0) * h2
      - (a ^ 2 + 1) * ht
  · simp only [map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    linear_combination a ^ 2 * h2
  · simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    linear_combination a * h2
  · simp only [map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact hA
  · simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    have : a * a ^ 2 + a = a * (1 + a ^ 2) := by ring
    rw [this]
    exact mul_ne_zero ha0 hA
