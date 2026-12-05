import OMAStatements.S_mo_235777
import Mathlib

/-!
Expand the Bernoulli polynomial as `∑ j ≤ n, bernoulli (n - j) * choose n j * X ^ j`, evaluate at `z`,
regroup the sum by the residue of `j` modulo `m`, and use `z ^ j = z ^ (j % m)` since `z ^ m = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235777.main := by
  intro n m z hm hz
  rw [Polynomial.bernoulli_def, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_monomial]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (n + 1)) (t := Finset.range m)
    (g := fun j => j % m) (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hm))]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjr : j % m = r := (Finset.mem_filter.mp hj).2
  have hzj : z ^ j = z ^ r := by
    calc z ^ j = z ^ (m * (j / m) + j % m) := by rw [Nat.div_add_mod]
      _ = z ^ r := by rw [pow_add, pow_mul, hz, one_pow, one_mul, hjr]
  rw [hzj, map_mul, map_natCast, eq_ratCast]
