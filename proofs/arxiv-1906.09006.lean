import OMAStatements.S_arxiv_1906_09006
import Mathlib

/-!
The statement is false, in agreement with the source, which reports that reconstruction fails for
sets. Take the initial operad: exactly one operation in arity one and none in the other arities
(all operad laws are equalities in a type with at most one element). It has no operation of arity
two, but the first projection is a natural transformation from the square of the forgetful functor
to the forgetful functor, so the unit map in arity two is not surjective.
-/

private lemma arxiv_1906_09006_ss (p : Prop) (a b : PLift p) : a = b := by
  cases a
  cases b
  rfl

def arxiv_1906_09006_P : OMA.S_arxiv_1906_09006.Operad where
  ops := fun n => PLift (n = 1)
  unit := PLift.up rfl
  comp := fun c d => PLift.up (by
    have hk := PLift.down c
    subst hk
    rw [Fin.sum_univ_one]
    exact PLift.down (d 0))
  relabel := fun e c => PLift.up ((Fin.equiv_iff_eq.mp ⟨e⟩).symm.trans (PLift.down c))
  relabel_refl := fun _ => arxiv_1906_09006_ss _ _ _
  relabel_trans := fun _ _ _ => arxiv_1906_09006_ss _ _ _
  comp_relabel := fun _ _ _ _ _ _ => arxiv_1906_09006_ss _ _ _
  unit_comp := fun _ => arxiv_1906_09006_ss _ _ _
  comp_unit := fun _ => arxiv_1906_09006_ss _ _ _
  assoc := fun _ _ _ => arxiv_1906_09006_ss _ _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_09006.main) := by
  intro h
  obtain ⟨c, -⟩ := (h arxiv_1906_09006_P 2).2 ⟨fun _ x => x 0, fun _ _ _ _ => rfl⟩
  have h21 : (2 : ℕ) = 1 := PLift.down c
  omega
