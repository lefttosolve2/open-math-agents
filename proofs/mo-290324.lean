import OMAStatements.S_mo_290324

open OMA.S_mo_290324 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_290324.main := by
  intro a b h₁ h₂
  let I (d : ℕ) := ∫ t in (0:ℝ)..2*Real.pi, Real.cos t ^ d
  have recur (d : ℕ) : I (d+2) = ((d:ℝ)+1)/(d+2) * I d := by
    unfold I
    rw [integral_cos_pow]
    simp
  have moments (d : ℕ) : I d = cosineMoment d := by
    induction d using Nat.twoStepInduction with
    | zero => simp [I,cosineMoment]
    | one => simp [I,cosineMoment,integral_cos,Real.sin_two_pi]
    | more d h₀ h₁ =>
      rw [recur,h₀]
      unfold cosineMoment
      rw [show (d+2)%2=d%2 by omega,show (d+2)/2=d/2+1 by omega]
      split_ifs with hd
      · rw [Finset.prod_range_succ]
        have hcast : (d:ℝ) = 2*(d/2:ℕ) := by exact_mod_cast (show d=2*(d/2) by omega)
        rw [hcast]; ring
      · simp
  let c (i : ℕ) : ℝ := (-1)^i * a^(2*i+1) / (2*i+1).factorial
  let F (ij : ℕ×ℕ) (t : ℝ) := c ij.1 * (-b)^ij.2 * (Real.cos t)^(2*ij.1+1+ij.2)
  let M (ij : ℕ×ℕ) := |c ij.1| * (-b)^ij.2
  have hb : 0 ≤ -b := by linarith
  have sc : Summable (fun i => |c i|) := by
    have h := (Real.summable_pow_div_factorial |a|).comp_injective
      (show Function.Injective (fun i : ℕ => 2*i+1) from fun i j h => by dsimp at h; omega)
    simpa [c,abs_div,abs_mul,abs_pow,Function.comp_def] using h
  have sb : Summable fun j : ℕ => (-b)^j := summable_geometric_of_lt_one hb (by linarith)
  have sm : Summable M := Summable.mul_of_nonneg sc sb (fun _ => abs_nonneg _) (fun _ => pow_nonneg hb _)
  have dom (ij : ℕ×ℕ) (t : ℝ) : ‖F ij t‖ ≤ M ij := by
    simp only [F,M,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hb]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
  have pt (t : ℝ) : HasSum (fun ij => F ij t) (Real.sin (a*Real.cos t)/(1+b*Real.cos t)) := by
    have abslt : ‖-b*Real.cos t‖ < 1 := by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hb]
      exact (mul_le_of_le_one_right hb (Real.abs_cos_le_one _)).trans_lt (by linarith)
    have equ (ij : ℕ×ℕ) : F ij t =
        ((-1)^ij.1*(a*Real.cos t)^(2*ij.1+1)/(2*ij.1+1).factorial) * (-b*Real.cos t)^ij.2 := by
      simp only [F,c,pow_add,mul_pow]; ring
    have ss := sm.of_norm_bounded (f:=fun ij => F ij t) (fun ij => dom ij t)
    simp_rw [equ] at ss ⊢
    simpa [div_eq_mul_inv,sub_eq_add_neg] using
      (Real.hasSum_sin (a*Real.cos t)).mul (hasSum_geometric_of_norm_lt_one abslt) ss
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ:=volume) (a:=(0:ℝ)) (b:=2*Real.pi) (F:=F) (fun ij _ => M ij)
    (fun ij => (show Continuous (F ij) by unfold F; fun_prop).aestronglyMeasurable)
    (fun ij => Filter.Eventually.of_forall fun t _ => dom ij t)
    (Filter.Eventually.of_forall fun _ _ => sm)
    (intervalIntegrable_const) (Filter.Eventually.of_forall fun t _ => pt t)
  apply h.congr
  intro s
  apply Finset.sum_congr rfl
  intro ij _
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul]
  change c ij.1*(-b)^ij.2*I _ = _
  rw [moments]
