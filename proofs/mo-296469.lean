import OMAStatements.S_mo_296469

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_296469.main := by
  let M : Matrix (Fin 2) (Fin 2) ℤ_[2] := !![2, 1; 0, 4]
  let D : Matrix (Fin 2) (Fin 2) ℤ_[2] := diagonal ![2, 4]
  let P : Matrix (Fin 2) (Fin 2) ℤ_[2] := !![2, -1; 0, 1]
  have h2 : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
    change PadicInt.toZMod ((2 : ℕ) : ℤ_[2]) = 0
    rw [map_natCast]
    decide
  have h4 : PadicInt.toZMod (4 : ℤ_[2]) = 0 := by
    change PadicInt.toZMod ((4 : ℕ) : ℤ_[2]) = 0
    rw [map_natCast]
    decide
  have hredM : M.map PadicInt.toZMod = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.map_apply, h2, h4]
  have hredD : D.map PadicInt.toZMod = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D, Matrix.map_apply, Matrix.diagonal_apply, h2, h4]
  have applyP (x : Fin 2 → ℤ_[2]) :
      P *ᵥ x = ![2 * x 0 - x 1, x 1] := by
    ext i
    fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  refine ⟨M, D, P, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [M, det_fin_two]
  · norm_num [D, det_diagonal, Fin.prod_univ_two]
  · rw [hredM, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M, D, P, Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two]
  · intro x y h
    change P *ᵥ x = P *ᵥ y at h
    rw [applyP, applyP] at h
    have h0 := congrFun h (0 : Fin 2)
    have h1 : x 1 = y 1 := congrFun h (1 : Fin 2)
    change 2 * x 0 - x 1 = 2 * y 0 - y 1 at h0
    rw [h1, sub_left_inj] at h0
    have hx0 := mul_left_cancel₀ (by norm_num : (2 : ℤ_[2]) ≠ 0) h0
    funext i
    fin_cases i
    · exact hx0
    · exact h1
  · intro x
    let b : Fin 2 := ⟨(PadicInt.toZMod (x 0 + x 1)).val, ZMod.val_lt _⟩
    have hz : PadicInt.toZMod (x 0 + x 1 - (b.val : ℤ_[2])) = 0 := by
      simp [b]
    have hdvd : (2 : ℤ_[2]) ∣ x 0 + x 1 - (b.val : ℤ_[2]) := by
      apply Ideal.mem_span_singleton.mp
      change _ ∈ Ideal.span {((2 : ℕ) : ℤ_[2])}
      rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
      exact hz
    obtain ⟨a, ha⟩ := hdvd
    refine ⟨b, ![a, x 1], ?_⟩
    rw [applyP]
    funext i
    fin_cases i
    · change x 0 = (b.val : ℤ_[2]) + (2 * a - x 1)
      rw [← ha]
      ring
    · change x 1 = 0 + x 1
      simp
  · rintro ⟨e, he⟩
    specialize he (![0, 1] : Fin 2 → ZMod 2)
    rw [hredD, zero_mulVec, ← map_zero e] at he
    have hv := e.injective he
    have hh := congrFun hv (0 : Fin 2)
    rw [hredM] at hh
    norm_num [mulVec, dotProduct, Fin.sum_univ_two] at hh
