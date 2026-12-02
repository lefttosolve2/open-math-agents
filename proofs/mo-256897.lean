import OMAStatements.S_mo_256897
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

open scoped BigOperators
open OMA.S_mo_256897

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_256897.main) := by
  intro h
  let Z1 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
  let Z2 (t : ℝ) : Matrix (Fin 3) (Fin 1) ℝ := fun i _ => if i.val = 0 then t else 0
  have fsum (m : ℕ) (f : (Fin (m + 1) → Fin 3) → ℝ) : (∑ a, f a) = ∑ i, ∑ a, f (Fin.cons i a) :=
    ((Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) => Fin 3) _ _ fun _ => rfl).symm).trans (Fintype.sum_prod_type _)
  have se2 (N : Matrix (Fin 3) (Fin 1) ℝ) : squaredError Z1 N 2 = 1 + (N 0 0 ^ 2 + N 1 0 ^ 2 + N 2 0 ^ 2 - 1) ^ 2 + 2 * N 2 0 ^ 2 := by
    simp [squaredError, tensor, fsum, Fin.sum_univ_three, Fin.sum_univ_two, Fin.prod_univ_succ, Z1]; ring
  have se3 (t : ℝ) : squaredError Z1 (Z2 t) 3 = (1 - t * t * t) ^ 2 + 1 := by
    have c2 (x : Fin 3) (a : Fin 2 → Fin 3) : @Fin.cons 2 (fun _ => Fin 3) x a 2 = a 1 := rfl
    norm_num [squaredError, tensor, fsum, Fin.sum_univ_three, Fin.sum_univ_two, Fin.prod_univ_succ, Z1, Z2, c2, show (2 : Fin 3) ≠ 0 by decide]
    ring
  have rk2 {t : ℝ} (ht : t ≠ 0) : FullColumnRank (Z2 t) :=
    linearIndependent_unique_iff.2 fun h0 => ht (by simpa [Z2] using congrFun h0 0)
  have hm := h 3 2 1 (by decide) (by decide) Z1 (Z2 (-1))
    (Fintype.linearIndependent_iff.2 fun g hg j => by
      fin_cases j <;> [simpa [Z1, Fin.sum_univ_two] using congrFun hg 0;
        simpa [Z1, Fin.sum_univ_two] using congrFun hg 1])
    (rk2 (by norm_num))
    (fun N _ => Real.sqrt_le_sqrt (by rw [se2, se2]; norm_num [Z2]; nlinarith [sq_nonneg (N 0 0 ^ 2 + N 1 0 ^ 2 + N 2 0 ^ 2 - 1), sq_nonneg (N 2 0)]))
    3 (by decide) (Z2 1) (rk2 one_ne_zero)
  unfold error at hm
  rw [se3, se3] at hm; norm_num at hm
