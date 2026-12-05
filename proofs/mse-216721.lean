import OMAStatements.S_mse_216721
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_216721.main := by
  intro n x hx hs
  have hx1 : ∀ i, x i ≤ 1 := fun i => by
    have := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
    linarith
  have key : ∀ s : Finset (Fin n), 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hS : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg (fun j _ => hx j)
      nlinarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - x a by linarith [hx1 a]), mul_nonneg (hx a) hS]
  have := key Finset.univ
  rw [ge_iff_le]
  linarith
