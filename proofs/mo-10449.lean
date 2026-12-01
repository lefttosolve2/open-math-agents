import OMAStatements.S_mo_10449
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_10449.main := by
  classical
  intro A B _ _ _ _ _ _
  have : Finite B := Module.finite_of_finite A
  let : Fintype B := Fintype.ofFinite B
  let q : Polynomial B := ∏ x : B, (X - C x)
  have hm : q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C i
  refine ⟨q + C 1, hm.add_of_left ?_, ?_⟩
  · apply lt_of_le_of_lt degree_C_le
    dsimp [q]
    rw [degree_prod_of_monic _ _ (fun i _ => monic_X_sub_C i)]
    simpa [degree_X_sub_C] using (Fintype.card_pos : 0 < Fintype.card B)
  · intro b
    have hz : q.eval b = 0 := by
      dsimp [q]
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp)
    simp [Polynomial.eval_add, hz]
