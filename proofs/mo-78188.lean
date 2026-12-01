import OMAStatements.S_mo_78188
import Mathlib

open OMA.S_mo_78188 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78188.main) := by
  intro h
  let w : Fin 3 → Fin 3 × Fin 3 := ![(0,1),(0,2),(1,2)]
  have key : ∀ ε : ℝ, rotations 3 3 w ![Real.pi/2 + ε, Real.pi/2, Real.pi/2 - ε]
      = rotations 3 3 w ![Real.pi/2, Real.pi/2, Real.pi/2] := by
    intro ε
    funext x k
    have h1 := Real.sin_sq_add_cos_sq ε
    simp [rotations, givens, w, List.ofFn_succ, Function.comp, Fin.forall_fin_succ]
    fin_cases k <;> simp [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub] <;>
      first | linear_combination (x 2) * h1 | linear_combination (-x 1) * h1
  have hpi := Real.pi_pos
  refine h 3 3 (by norm_num) (by decide) w (by decide) (by decide)
    ![Real.pi/2, Real.pi/2, Real.pi/2] ?_ ?_
  · intro t
    fin_cases t <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp at h <;> linarith
  · intro U hU
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨![Real.pi/2 + r/2, Real.pi/2, Real.pi/2 - r/2], hsub ?_, ?_, key _⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i
      fin_cases i <;> simp [Real.dist_eq, abs_of_pos, hr] <;> linarith [abs_of_pos hr]
    · intro he
      have := congrFun he 0
      simp at this
      linarith
