import OMAStatements.S_mo_460685
import Mathlib

namespace OMA.P460685

open OMA.S_mo_460685

theorem sum_hired (a : Fin 2 → Option (Fin 2)) (p : Fin 2 → ℝ) (f : Fin 2) :
    ∑ w ∈ hired a f, p w = (if a 0 = some f then p 0 else 0) + (if a 1 = some f then p 1 else 0) := by
  simp [hired, Finset.sum_filter, Fin.sum_univ_two]

theorem hired_univ (a : Fin 2 → Option (Fin 2)) (f : Fin 2) :
    hired a f = Finset.univ ↔ a 0 = some f ∧ a 1 = some f := by
  simp [hired, Finset.eq_univ_iff_forall, Fin.forall_fin_two]

theorem hired_empty (a : Fin 2 → Option (Fin 2)) (f : Fin 2) :
    hired a f = ∅ ↔ a 0 ≠ some f ∧ a 1 ≠ some f := by
  simp [hired, Finset.filter_eq_empty_iff, Fin.forall_fin_two]

theorem s0 : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
theorem s1 : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
theorem u0e : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
theorem u0 : (Finset.univ : Finset (Fin 2)) ≠ ∅ := by decide

end OMA.P460685

open OMA.S_mo_460685 OMA.P460685 in
theorem OMA.solution : type_of% @OMA.S_mo_460685.main := by
  intro c hc p a ⟨hp, hu, h⟩
  have A := h 0 ∅
  have B := h 0 {0}
  have C := h 0 {1}
  have D := h 0 Finset.univ
  have E := h 1 ∅
  have F := h 1 {0}
  have G := h 1 {1}
  have H := h 1 Finset.univ
  have p0 := hp 0
  have p1 := hp 1
  simp only [val, sum_hired, hired_univ, hired_empty, s0, s1, u0, u0e, Finset.sum_empty,
    Finset.sum_singleton, Fin.sum_univ_two, if_true, if_false, Finset.singleton_ne_empty,
    one_ne_zero, Fin.isValue] at A B C D E F G H
  have z0 := hu 0
  have z1 := hu 1
  rcases h0 : a 0 with _ | f0 <;> rcases h1 : a 1 with _ | f1 <;> (try fin_cases f0) <;>
    (try fin_cases f1) <;> simp_all <;> linarith
