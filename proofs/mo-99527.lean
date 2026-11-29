import OMAStatements.S_mo_99527
import Mathlib

namespace OMA.P99527
open MvPolynomial

lemma e21 : esymm (Fin 2) ℤ 1 = X 0 + X 1 := by
  simp [esymm, Finset.powersetCard_one, Fin.sum_univ_succ]
lemma e22 : esymm (Fin 2) ℤ 2 = X 0 * X 1 := by
  have : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
  simp [esymm, this, Fin.prod_univ_succ]
lemma e31 : esymm (Fin 3) ℤ 1 = X 0 + X 1 + X 2 := by
  simp [esymm, Finset.powersetCard_one, Fin.sum_univ_succ, add_assoc]
lemma e32 : esymm (Fin 3) ℤ 2 = X 0 * X 1 + X 0 * X 2 + X 1 * X 2 := by
  have : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0,1},{0,2},{1,2}} := by decide
  rw [esymm, this]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Finset.prod_pair, add_assoc]
lemma e33 : esymm (Fin 3) ℤ 3 = X 0 * X 1 * X 2 := by
  have : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by decide
  simp [esymm, this, Fin.prod_univ_succ, mul_assoc]
end OMA.P99527

open MvPolynomial OMA.P99527 in
theorem OMA.solution : type_of% @OMA.S_mo_99527.main := by
  intro n h2 h3
  interval_cases n
  · have a0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have a1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [Matrix.det_fin_two, Fin.prod_univ_two, a0, a1]
    simp [e22]
  · have a0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
    have a1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
    have a2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
    rw [Matrix.det_fin_three, Fin.prod_univ_three, a0, a1, a2]
    simp [e32, e33, Finset.prod_pair]
    ring
