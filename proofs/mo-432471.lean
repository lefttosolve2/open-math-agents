import OMAStatements.S_mo_432471
import Mathlib
open OMA.S_mo_432471

theorem OMA.solution : type_of% @OMA.S_mo_432471.main := by
  intro n p h hp hs
  have pos : 0 < p 0 := by
    by_contra! hh
    have hz := Finset.sum_nonpos (s := Finset.univ) (f := p) (fun i _ => (h (Fin.zero_le i)).trans hh)
    linarith
  have one : Finset.univ.filter (fun i : Fin (n+1) => i.val < 1) = {0} := by grind
  have all : Finset.univ.filter (fun i : Fin (n+1) => i.val < n+1) = Finset.univ := Finset.filter_true_of_mem (fun i _ => i.isLt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    apply lt_of_lt_of_le pos
    apply Finset.single_le_sum (fun i _ => hp i)
    grind
  · unfold entropy mass
    rw [one]
    simp only [Finset.sum_singleton]
    apply (div_eq_iff pos.ne').2
    ring
  · unfold entropy mass
    simp_all
  · intro k q he
    unfold entropy mass
    congr 1 <;> apply Finset.sum_congr rfl
    · grind
    · grind
