import OMAStatements.S_mo_331164
import Mathlib

/-!
Everything is additive. After replacing `br x y` by `D x y - D y x` and expanding all
definitions pointwise, the first component is the left side of `h1 x y z` and the second
component differs from the right side by the left side of `h2 x y z` applied to a vector;
both closing steps are `abel` computations.
-/

theorem OMA.solution : type_of% @OMA.S_mo_331164.main := by
  intro V _ D br h0 h1 h2 x y z F
  refine Prod.ext ?_ ?_
  · have e1 := h1 x y z
    simp only [OMA.S_mo_331164.barD, OMA.S_mo_331164.R, OMA.S_mo_331164.comm, h0, map_sub,
      AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, Prod.fst_sub] at e1 ⊢
    refine Eq.trans ?_ e1
    abel
  · refine AddMonoidHom.ext fun w => ?_
    have e2 := congrArg (fun T : OMA.S_mo_331164.EndV V => T w) (h2 x y z)
    have e3 := congrArg (fun v : V => D v w) (h1 x y z)
    simp only [OMA.S_mo_331164.barD, OMA.S_mo_331164.dR, OMA.S_mo_331164.R,
      OMA.S_mo_331164.comm, h0, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
      Prod.snd_sub, AddMonoidHom.zero_apply, map_add, map_zero,
      AddMonoidHom.add_apply] at e2 e3 ⊢
    have e4 := congrArg₂ (fun a b : V => a + b + b) e2 e3
    simp only [add_zero] at e4
    refine eq_of_sub_eq_zero ?_
    refine Eq.trans ?_ e4
    abel
