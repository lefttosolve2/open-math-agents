import OMAStatements.S_mo_84165
import Mathlib.Tactic.NormNum

open MvPolynomial OMA.S_mo_84165

private theorem pderiv_prod_of_notMem (i : Fin 5) (s : Finset (Fin 5)) (hi : i ∉ s) :
    pderiv i (∏ j ∈ s, (X j : MvPolynomial (Fin 5) ℂ)) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hne : j ≠ i := fun h => hi (h ▸ Finset.mem_insert_self j s)
    rw [Finset.prod_insert hj, pderiv_mul, pderiv_X_of_ne hne,
      ih (fun h => hi (Finset.mem_insert_of_mem h))]
    simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84165.main) := by
  intro h
  let z : Fin 5 → ℂ := fun _ => 1
  have hz : z ≠ 0 := by
    intro hzero
    have hpoint := congrFun hzero (0 : Fin 5)
    simp [z] at hpoint
  have hF : eval z (F (-1)) = 0 := by
    norm_num [F, z]
  obtain ⟨i, hi⟩ := h (-1) (by norm_num) z hz hF
  apply hi
  have hpow : eval z (pderiv i (∑ j : Fin 5, X j ^ 5)) = 5 := by
    simp [z, map_sum, pderiv_X, Pi.single_apply, apply_ite]
  have hprod : eval z (pderiv i (∏ j : Fin 5, X j)) = 1 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (X j : MvPolynomial (Fin 5) ℂ))
      (Finset.mem_univ i), pderiv_mul, pderiv_X_self,
      pderiv_prod_of_notMem i _ (Finset.notMem_erase i _)]
    simp [z]
  rw [F, map_add, pderiv_C_mul, map_add, map_mul, eval_C, hpow, hprod]
  norm_num
