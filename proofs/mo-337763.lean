import OMAStatements.S_mo_337763
import Mathlib

namespace OMA.MO337763

/-- two non-commuting permutations of `Fin 3` -/
def s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def t : Equiv.Perm (Fin 3) := Equiv.swap 1 2

end OMA.MO337763

theorem OMA.solution : type_of% @OMA.S_mo_337763.main := by
  refine ⟨Equiv.Perm (Fin 3), inferInstance, fun h => ?_⟩
  have h1 := congrArg (fun φ => φ OMA.MO337763.s) h
  simp only [MonoidHom.comp_apply, MonoidHom.one_apply] at h1
  have h2 := congrArg (fun ψ : MulAut (MulAut (Equiv.Perm (Fin 3))) =>
    ψ (MulAut.conj OMA.MO337763.t) (Equiv.swap 0 2)) h1
  simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, MulAut.one_apply] at h2
  revert h2
  decide
