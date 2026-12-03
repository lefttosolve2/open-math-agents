import OMAStatements.S_mo_272730

-- Problem: Regularity of weak solutions of an equation related to conformal maps
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_272730.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LTS272730

open OMA.S_mo_272730

theorem cusp0 (x : Fin 4 → ℝ) : cusp x 0 = |x 0| := rfl

theorem cuspS (x : Fin 4 → ℝ) (i : Fin 4) (hi : i ≠ 0) : cusp x i = 0 := by
  fin_cases i <;> simp_all [cusp]

theorem cuspS_fun (i : Fin 4) (hi : i ≠ 0) :
    (fun y : Fin 4 → ℝ => cusp y i) = fun _ => (0 : ℝ) :=
  funext fun y => cuspS y i hi

theorem cusp0_fun : (fun y : Fin 4 → ℝ => cusp y 0) = fun y => |y 0| := rfl

theorem cont : Continuous cusp := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = 0
  · subst hi
    rw [cusp0_fun]
    exact (continuous_apply 0).abs
  · rw [cuspS_fun i hi]
    exact continuous_const

/-- The line t ↦ (t,0,0,0). -/
def line (t : ℝ) : Fin 4 → ℝ := fun i => if i = 0 then t else 0

theorem line_diff : DifferentiableAt ℝ line 0 := by
  refine differentiableAt_pi.2 fun i => ?_
  by_cases hi : i = 0
  · have : (fun t : ℝ => line t i) = fun t => t := by
      funext t; simp [line, hi]
    rw [this]
    exact differentiableAt_id
  · have : (fun t : ℝ => line t i) = fun _ => (0 : ℝ) := by
      funext t; simp [line, hi]
    rw [this]
    exact differentiableAt_const _

theorem line_zero : line 0 = 0 := by
  funext i; simp [line]

theorem not_diff : ¬ DifferentiableAt ℝ cusp 0 := by
  intro h
  have h' : DifferentiableAt ℝ cusp (line 0) := by rw [line_zero]; exact h
  have hc : DifferentiableAt ℝ (fun t : ℝ => cusp (line t)) 0 := h'.comp 0 line_diff
  have h0 := (differentiableAt_pi.1 hc) 0
  have he : (fun t : ℝ => cusp (line t) 0) = fun t => |t| := by
    funext t
    rw [cusp0]
    simp [line]
  rw [he] at h0
  exact not_differentiableAt_abs_zero h0

theorem diff (x : Fin 4 → ℝ) (hx : x 0 ≠ 0) : DifferentiableAt ℝ cusp x := by
  refine differentiableAt_pi.2 fun i => ?_
  by_cases hi : i = 0
  · subst hi
    rw [cusp0_fun]
    have h1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => y 0) x := differentiableAt_apply 0 x
    exact (differentiableAt_abs hx).comp x h1
  · rw [cuspS_fun i hi]
    exact differentiableAt_const _

theorem row1 (x : Fin 4 → ℝ) (hx : DifferentiableAt ℝ cusp x) (v : Fin 4 → ℝ) :
    (fderiv ℝ cusp x v) 1 = 0 := by
  have h1 := (hasFDerivAt_pi'.1 hx.hasFDerivAt) 1
  rw [cuspS_fun 1 (by decide)] at h1
  have h3 := h1.unique (hasFDerivAt_const (0 : ℝ) x)
  have h4 := DFunLike.congr_fun h3 v
  simpa using h4

end LTS272730

theorem OMA.solution : type_of% @OMA.S_mo_272730.main := by
  refine ⟨LTS272730.cont, LTS272730.not_diff, fun x hx => ?_⟩
  have hd := LTS272730.diff x hx
  refine ⟨hd, ?_⟩
  apply Matrix.det_eq_zero_of_row_eq_zero 1
  intro j
  rw [LinearMap.toMatrix_apply]
  simp [LTS272730.row1 x hd]
