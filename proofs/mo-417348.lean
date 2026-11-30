import OMAStatements.S_mo_417348

open OMA.S_mo_417348 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417348.main) := by
  intro h
  let k (x t : Space) := Real.exp (- ∑ j : Fin 3, (x j - t j)^2)
  let v (_ : Space) (j : Fin 3) : ℝ := if j = 0 then 1 else 0
  let f (c : ℝ) (x : Space) := Real.exp (c * x 0)
  let C (c : ℝ) := Real.exp (c^2 / 4) * Real.sqrt Real.pi ^ 3
  let p (x : Space) (c : ℝ) (j : Fin 3) (t : ℝ) :=
    Real.exp (-1 * ((x j - if j = 0 then c / 2 else 0) - t)^2)
  have hfactor (c : ℝ) (x t : Space) :
      k x t * f c (x - t) = Real.exp (c^2 / 4) * ∏ j, p x c j (t j) := by
    unfold k f p
    rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp [Fin.sum_univ_three]
    ring
  have hint (c : ℝ) (x : Space) : Integrable (fun t => k x t * f c (x - t)) := by
    simp_rw [hfactor]
    apply Integrable.const_mul
    exact Integrable.fintype_prod fun j =>
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).comp_sub_left _
  have hvalue (c : ℝ) : transform k (f c) = fun _ => C c := by
    funext x
    unfold transform
    simp_rw [hfactor]
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod]
    have hp (j : Fin 3) : (∫ t, p x c j t) = Real.sqrt Real.pi := by
      unfold p
      rw [integral_sub_left_eq_self (fun z : ℝ => Real.exp (-1 * z^2)) volume]
      simpa using integral_gaussian (1 : ℝ)
    simp [hp, C]
  have hder (c : ℝ) (x : Space) : direction v (f c) x = c * f c x := by
    unfold direction
    have hd : HasDerivAt (fun s : ℝ => c * (x 0 + s)) c 0 := by
      exact ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).const_mul c |>.congr_deriv (by ring)
    have heq : (fun s : ℝ => f c (x + s • v x)) =
        (fun s : ℝ => Real.exp (c * (x 0 + s))) := by
      funext s
      simp [f, v]
    rw [heq, hd.exp.deriv]
    simp [f, mul_comm]
  have hintD (c : ℝ) (x : Space) :
      Integrable (fun t => k x t * direction v (f c) (x - t)) := by
    simpa only [hder, mul_left_comm] using (hint c x).const_mul c
  have hvalueD (c : ℝ) : transform k (direction v (f c)) = fun _ => c * C c := by
    funext x
    unfold transform
    simp_rw [hder, mul_left_comm (k x _), integral_const_mul]
    exact congrArg (fun z : ℝ => c * z) (congrFun (hvalue c) x)
  obtain ⟨F, hF⟩ := h k v (fun _ _ => Real.exp_pos _)
  have hFplus := hF (f 1) (by unfold f; fun_prop) (fun _ => Real.exp_pos _) (hint 1) (hintD 1)
  have hFminus := hF (f (-1)) (by unfold f; fun_prop) (fun _ => Real.exp_pos _) (hint (-1)) (hintD (-1))
  rw [hvalue, hvalueD] at hFplus hFminus
  have he : C (-1) = C 1 := by norm_num [C]
  rw [he] at hFminus
  have hz := congrFun (hFplus.symm.trans hFminus) 0
  have hpos : 0 < C 1 := mul_pos (Real.exp_pos _) (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _)
  linarith
