import OMAStatements.S_mo_130803
import Mathlib
open OMA.S_mo_130803

theorem OMA.solution : type_of% @OMA.S_mo_130803.main := by
  classical
  intro p hp
  constructor
  · convert (isOpen_discrete ({0} : Set (ZMod p))).preimage continuous_snd
    ext ⟨x, y⟩
    simp [eq_comm]
  · intro ⟨e⟩
    have inj : Function.Injective (fun f : HOne ℤ_[p] p => f 1) := by
      intro f g h
      apply ContinuousAddMonoidHom.ext
      intro x
      refine PadicInt.denseRange_intCast.induction_on (p := fun y => f y = g y) x (isClosed_eq f.continuous g.continuous) ?_
      intro n
      have hn : (n : ℤ_[p]) = n • (1 : ℤ_[p]) := by simp
      rw [hn, map_zsmul, map_zsmul]
      exact congrArg (fun a : ZMod p => n • a) h
    letI := Fintype.ofInjective _ inj
    let mk (f : HOne ℤ_[p] p) (b : ZMod p) : HOne (ℤ_[p] × ZMod p) p :=
      { toFun := fun x => f x.1 + x.2 * b
        map_zero' := by simp
        map_add' := by intro x y; simp [add_mul]; abel
        continuous_toFun := by fun_prop }
    have j : Function.Injective (fun t : HOne ℤ_[p] p × ZMod p => mk t.1 t.2) := fun t u h =>
      Prod.ext (ContinuousAddMonoidHom.ext fun x => by simpa using (show t.1 x + 0 * t.2 = u.1 x + 0 * u.2 from congrArg (· (x, 0)) h))
        (by simpa using (show t.1 0 + 1 * t.2 = u.1 0 + 1 * u.2 from congrArg (· (0, 1)) h))
    have k := Fintype.card_le_of_injective _ (e.symm.injective.comp j)
    simp only [Fintype.card_prod, ZMod.card] at k
    have ht := Fintype.card_pos (α := HOne ℤ_[p] p)
    have := hp.out.one_lt
    nlinarith
