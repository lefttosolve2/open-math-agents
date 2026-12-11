import OMAStatements.S_mo_253171
import Mathlib

-- Problem: mo-253171
-- Upstream: https://mathoverflow.net/questions/253171
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_253171.main := by
  open OMA.S_mo_253171 in
  have pairings (u : H2Flag) :
      cup3 u u classA = u.q * (2 * u.p + u.q) ∧
      cup3 u u classB = u.p * (u.p + 2 * u.q) := by
    constructor <;> simp [cup3, classA, classB] <;> ring
  open OMA.S_mo_253171 in
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨pairings, ?_⟩⟩
  · intro s t y1 y2
    simp [onFlag, triv1]
  · intro s t y
    cases y
    simp [onFlag, triv1]
    constructor <;> intro h <;> linarith
  · intro u v x1 x2
    simp [onFlag, triv2]
    ring
  · intro u v x
    cases x
    simp [onFlag, triv2]
    constructor <;> intro h <;> linarith
  · norm_num [cup3, classA, classB]
  · intro p q ha hb
    simpa [cup3, classA, classB] using And.intro hb ha
  · intro u
    rw [(pairings u).1, (pairings u).2]
    constructor
    · rintro ⟨ha, hb⟩
      rcases mul_eq_zero.mp ha with hq | ha <;>
        rcases mul_eq_zero.mp hb with hp | hb <;>
        constructor <;> linarith
    · rintro ⟨hp, hq⟩
      simp [hp, hq]
