import OMAStatements.S_mo_306207
import Mathlib

open scoped BigOperators

 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306207.main) := by
  intro h
  have hr : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
    intro v
    simp
  have hn (v : Fin 2) : {w : (⊤ : SimpleGraph (Fin 2)).Walk v v | w.IsCycle ∧ w.length = 4} = ∅ := by
    ext w
    change (w.IsCycle ∧ w.length = 4) ↔ False
    rw [iff_false]
    intro hw
    have hs := hw.1.support_nodup
    have hl : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
    have ht : w.support.tail.length = w.support.length - 1 := by
      simp
    have hc : w.support.tail.length ≤ 2 := by
      apply List.Nodup.length_le_card hs
    obtain ⟨_, hh⟩ := hw
    omega
  have hc : OMA.S_mo_306207.cycleCount (⊤ : SimpleGraph (Fin 2)) 4 = 0 := by
    simp [OMA.S_mo_306207.cycleCount, hn]
  have he := h 2 1 (⊤ : SimpleGraph (Fin 2)) hr 4 (by omega)
  rw [hc] at he
  norm_num [pow_succ, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diag] at he
