import OMAStatements.S_mo_27451
import Mathlib

/-!
# MO 27451: a system of linear equations with linear constraints

AI-assisted (Claude). Credit @timlantin.
Source: https://mathoverflow.net/questions/27451

Part 1: with a positive denominator, a / b = r iff a - r * b = 0.
Part 2: n = 2, m = 1, P = {0, 1}, r = 1/2, x1 = (1,0), x2 = (0,1),
y1 = y2 = (1,1), p = 0; the protein ratios at p are 1 and 0.
-/

namespace OMA.P27451

theorem ratio_iff (a b r : ℝ) (hb : 0 < b) : a / b = r ↔ a - r * b = 0 := by
  rw [div_eq_iff hb.ne', sub_eq_zero]

end OMA.P27451

theorem OMA.solution : type_of% @OMA.S_mo_27451.main := by
  refine ⟨?_, ?_⟩
  · intro n m P r x y _
    unfold OMA.S_mo_27451.measured OMA.S_mo_27451.linearized
    refine forall_congr' fun i => ?_
    constructor
    · rintro ⟨h, e⟩
      exact ⟨h, (OMA.P27451.ratio_iff _ _ _ h).1 e⟩
    · rintro ⟨h, e⟩
      exact ⟨h, (OMA.P27451.ratio_iff _ _ _ h).2 e⟩
  · refine ⟨2, 1, fun _ => Finset.univ, fun _ => 1 / 2,
      ![1, 0], ![1, 1], ![0, 1], ![1, 1], 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p
      fin_cases p <;> simp
    · intro p
      fin_cases p <;> simp
    · intro i
      simp [Fin.sum_univ_two]
      norm_num
    · intro i
      simp [Fin.sum_univ_two]
      norm_num
    · simp
    · simp
    · simp
