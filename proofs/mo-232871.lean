import OMAStatements.S_mo_232871
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232871.main := by
  intro G _ u hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    show ((p + q).1 + (p + q).1 - (p + q).2, (p + q).1) =
      (p.1 + p.1 - p.2, p.1) + (q.1 + q.1 - q.2, q.1)
    ext <;> simp <;> abel
  · intro x
    show (x + x - x, x) = (x, x)
    simp
  · intro f hf
    have e1 := congrFun hf (u, 0)
    have e2 := congrFun hf (0, 0)
    change (u + u - 0, u) = (f u, f 0) at e1
    change ((0:G) + 0 - 0, (0:G)) = (f 0, f 0) at e2
    simp only [Prod.mk.injEq] at e1 e2
    apply hu
    rw [e1.2, ← e2.2]
    simp
  · intro f hf
    have e1 := congrFun hf (u, 0)
    have e2 := congrFun hf (0, 0)
    change (u + u - 0, u) = (f 0, f u) at e1
    change ((0:G) + 0 - 0, (0:G)) = (f 0, f 0) at e2
    simp only [Prod.mk.injEq, sub_zero] at e1 e2
    apply hu
    rw [e1.1, ← e2.2]
