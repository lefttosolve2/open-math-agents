import OMAStatements.S_mo_133378
import Mathlib

/-!
Take the algebra to be the field itself. Positive extension groups vanish by projectivity.
A basis in degree zero generates since scalar multiplication is composition with a scalar identity.
-/

open CategoryTheory CategoryTheory.Abelian in
theorem OMA.solution : type_of% @OMA.S_mo_133378.main := by
  classical
  intro k _
  refine ⟨k, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro M N _ _
  let b := Module.finBasis k (Ext M N 0)
  refine ⟨_, fun _ => 0, fun i => b i, ?_⟩
  intro U hg hc n
  apply top_unique
  intro x _
  cases n with
  | zero =>
    rw [← b.sum_repr x]
    apply (U 0).sum_mem
    intro i _
    simpa using hc 0 0 ((b.repr x i) • Ext.mk₀ (𝟙 M)) (b i) (hg i)
  | succ n =>
    rw [Ext.eq_zero_of_projective x]
    exact (U _).zero_mem
