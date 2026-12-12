import OMAStatements.S_mo_316576

open OMA.S_mo_316576

theorem OMA.solution : type_of% @OMA.S_mo_316576.main := by
  intro n p ε hε estimate hest
  set S : ℝ := ∑ i, ∑ j, (p i j)^2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hD : 0 < 2 + S + ε := by linarith
  set t := ε / (2 + S + ε) with ht
  have htD : t * (2 + S + ε) = ε := div_mul_cancel₀ _ hD.ne'
  have ht0 : 0 < t := div_pos hε hD
  have ht1 : t < 1 := by rw [ht, div_lt_one hD]; linarith
  have htε : t < ε := by nlinarith
  have htpi : t < Real.pi := by linarith [Real.pi_gt_three]
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  have hsint : Real.sin t < t := Real.sin_lt ht0
  have hcos : 1 - t^2/2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have hcos1 : Real.cos t ≤ 1 := Real.cos_le_one t
  have hsc : Real.sin t ^2 + Real.cos t ^2 = 1 := Real.sin_sq_add_cos_sq t
  have hclt : Real.cos t < 1 := by nlinarith
  have hcε : 1 - Real.cos t < ε := by nlinarith
  have hsε : Real.sin t < ε := by linarith
  have e1 : 2 - 2 * Real.cos t ≤ t^2 := by linarith
  have hSlt : S < (2 + S + ε)^2 := by nlinarith
  have hS2 : t^2 * S < ε^2 := by
    have h' : (t * (2 + S + ε))^2 = t^2 * (2 + S + ε)^2 := by ring
    rw [← htD, h']
    exact mul_lt_mul_of_pos_left hSlt (by positivity)
  have hpt : ∀ i, (p i 0)^2 + (p i 1)^2 + (p i 2)^2 ≤ S := by
    intro i
    have h1 : ∑ j, (p i j)^2 ≤ S :=
      Finset.single_le_sum (f := fun i => ∑ j, (p i j)^2)
        (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)) (Finset.mem_univ i)
    simpa [Fin.sum_univ_three] using h1
  refine ⟨t, ht0, htpi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rx, Matrix.mul_apply, Fin.sum_univ_three] <;> first | linear_combination hsc | ring
  · simp [Rx, Matrix.det_fin_three]
    linear_combination hsc
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ry, Matrix.mul_apply, Fin.sum_univ_three] <;> first | linear_combination hsc | ring
  · simp [Ry, Matrix.det_fin_three]
    linear_combination hsc
  · intro v
    constructor
    · intro h
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2
      have hpos : 0 < 2 - 2 * Real.cos t := by linarith
      have a1 : v 1 * (2 - 2 * Real.cos t) = 0 := by
        linear_combination (Real.cos t - 1) * h1 + Real.sin t * h2 - v 1 * hsc
      have a2 : v 2 * (2 - 2 * Real.cos t) = 0 := by
        linear_combination (- Real.sin t) * h1 + (Real.cos t - 1) * h2 - v 2 * hsc
      exact ⟨(mul_eq_zero.mp a1).resolve_right hpos.ne', (mul_eq_zero.mp a2).resolve_right hpos.ne'⟩
    · rintro ⟨h1, h2⟩
      ext j
      fin_cases j <;> simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1, h2]
  · intro v
    constructor
    · intro h
      have h0 := congrFun h 0
      have h2 := congrFun h 2
      simp [Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h2
      have hpos : 0 < 2 - 2 * Real.cos t := by linarith
      have a0 : v 0 * (2 - 2 * Real.cos t) = 0 := by
        linear_combination (Real.cos t - 1) * h0 - Real.sin t * h2 - v 0 * hsc
      have a2 : v 2 * (2 - 2 * Real.cos t) = 0 := by
        linear_combination Real.sin t * h0 + (Real.cos t - 1) * h2 - v 2 * hsc
      exact ⟨(mul_eq_zero.mp a0).resolve_right hpos.ne', (mul_eq_zero.mp a2).resolve_right hpos.ne'⟩
    · rintro ⟨h0, h2⟩
      ext j
      fin_cases j <;> simp [Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h2]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Rx, Ry, abs_lt] <;> (try constructor) <;> linarith
  · intro i
    have hp := hpt i
    constructor
    · simp [Rx, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      calc _ = (2 - 2 * Real.cos t) * ((p i 1)^2 + (p i 2)^2) := by
              linear_combination ((p i 1)^2 + (p i 2)^2) * hsc
        _ ≤ t^2 * ((p i 1)^2 + (p i 2)^2) :=
              mul_le_mul_of_nonneg_right e1 (by positivity)
        _ ≤ t^2 * S := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p i 0)]) (by positivity)
        _ < ε^2 := hS2
    · simp [Ry, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      calc _ = (2 - 2 * Real.cos t) * ((p i 0)^2 + (p i 2)^2) := by
              linear_combination ((p i 0)^2 + (p i 2)^2) * hsc
        _ ≤ t^2 * ((p i 0)^2 + (p i 2)^2) :=
              mul_le_mul_of_nonneg_right e1 (by positivity)
        _ ≤ t^2 * S := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p i 1)]) (by positivity)
        _ < ε^2 := hS2
  · intro u
    have hu : ∑ j, (u j)^2 = 1 := hest _ _
    rw [Fin.sum_univ_three] at hu
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (u 2)]
