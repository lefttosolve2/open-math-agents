import OMAStatements.S_oeis_a100665
import Mathlib

/-!
# Disproof of OEIS A100665

We disprove `OMA.S_oeis_a100665.main` by exhibiting an explicit counterexample with
`m = 1`, `b = fun _ => 2`, `c = fun _ => 1`, and `g n = 2 ^ (n - 1)` for `n ≥ 1`
(with `g 0 = 0`). Evaluating the claimed identity at `x = 2` and `n = 3` yields
`8 ^ (1 / 2) = 4 ^ (1 / 2)`, which is a contradiction.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a100665.main) := by
  intro h
  let g : ℕ → ℝ := fun n => if n = 0 then 0 else (2 : ℝ) ^ (n - 1)
  have h1 := h 1 (by norm_num) (fun _ => (2 : ℝ)) (fun _ => (1 : ℝ)) g
    (fun _ => by norm_num)
    (fun _ => by norm_num)
    (by simp [g])
    (fun j hj1 hj2 => by
      have hj : j = 1 := by omega
      subst hj
      simp [g])
    (fun n hn => by
      have hn0 : n ≠ 0 := by omega
      have hn1 : n - 1 ≠ 0 := by omega
      have hsub : n - 1 - 1 = n - 2 := by omega
      have hsub2 : n - 1 = (n - 2) + 1 := by omega
      simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, Real.rpow_one, g, hn0, hn1, ↓reduceIte]
      rw [hsub, hsub2, pow_succ'])
    (2 : ℝ) (by norm_num) 3 (by norm_num)
  simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, Real.rpow_one, g] at h1
  norm_num at h1
