import OMAStatements.S_mo_229329
open OMA.S_mo_229329

private lemma perturb (x v : ℝ) :
    HasDerivAt (fun ε => x + ε*v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add x

theorem OMA.solution : type_of% @OMA.S_mo_229329.main := by
  intro σ hs x v
  constructor
  · intro w h
    have d := perturb x v
    simpa [Function.comp_def] using
      d.fun_add (((hs _).hasDerivAt.comp 0 d).fun_mul (perturb w h))
  intro W H n
  induction n with
  | zero => exact fun _ => perturb x v
  | succ n ih =>
    intro k
    simp only [pic, tangent]
    apply (perturb x v).fun_add
    apply HasDerivAt.fun_sum
    intro j _
    simpa [Function.comp_def] using
      ((hs _).hasDerivAt.comp 0 (ih j)).fun_mul (perturb (W j) (H j))
