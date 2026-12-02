import OMAStatements.S_mo_474121

open OMA.S_mo_474121 Set Finset

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_474121.main := by
  constructor
  · intro d p
    constructor
    · refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b ha hb _
      simp only [levelOne, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      rw [show (a*x i+b*y i)*p i = a*(x i*p i)+b*(y i*p i) by ring]
      exact (abs_add_le _ _).trans_eq (by simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    · let F : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := {
        toFun := levelOne p
        map_add' := fun x y => funext fun i => by simp [levelOne, add_mul]
        map_smul' := fun c x => funext fun i => by simp [levelOne, mul_assoc] }
      let F' : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
        (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp F
      have he : (fun a => Real.sqrt (oneNormSq (levelOne p a))) = norm ∘ F' := by
        funext a
        rw [Function.comp_apply, EuclideanSpace.norm_eq]
        change Real.sqrt (∑ i, (levelOne p a i)^2) = Real.sqrt (∑ i, ‖levelOne p a i‖^2)
        simp only [Real.norm_eq_abs, sq_abs]
      rw [he]
      simpa only [Set.preimage_univ] using (convexOn_univ_norm (E := EuclideanSpace ℝ (Fin d))).comp_linearMap F'
  · let p (i : Fin 4) (j : Fin 2) : ℝ :=
      if i.val = j.val then 1 else if i.val = j.val + 2 then -1 else 0
    let x (j : Fin 2) : ℝ := if j.val = 0 then 1 else 0
    let y (j : Fin 2) : ℝ := if j.val = 1 then 1 else 0
    have hlevel (a : Fin 2 → ℝ) (i j : Fin 2) :
        levelTwo p a i j = if i < j then a i * a j else if j < i then -(a i * a j) else 0 := by
      fin_cases i <;> fin_cases j
      all_goals
        simp only [levelTwo, Fin.sum_univ_four, Finset.sum_filter]
        simp (disch := decide) only [p, if_pos, if_neg, zero_mul, mul_zero, zero_div, zero_add, add_zero]
        ring
    have xU : x ∈ (univ : Set (Fin 2 → ℝ)) := trivial
    have yU : y ∈ (univ : Set (Fin 2 → ℝ)) := trivial
    have h : (0 : ℝ) ≤ 1/2 := by norm_num
    have ht : (1/2 : ℝ) + 1/2 = 1 := by norm_num
    refine ⟨p, ?_, ?_⟩
    · intro hc
      have hh := hc.2 xU yU h h ht
      simp only [hlevel, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        at hh
      norm_num [x, y, Fin.lt_def] at hh
    · intro hc
      have hh := hc.2 xU yU h h ht
      simp only [twoNormSq, hlevel, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        at hh
      norm_num [x, y, Fin.lt_def] at hh
      exact (not_le_of_gt (Real.sqrt_pos.mpr (by norm_num))) hh
