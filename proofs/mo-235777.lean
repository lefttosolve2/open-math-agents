import OMAStatements.S_mo_235777
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235777.main := by
  intro n m z hm hz
  rw [Polynomial.bernoulli_def, Polynomial.eval₂_finset_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => j % m) (t := Finset.range m)
    (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hm))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_filter] at hj
  rw [Polynomial.eval₂_monomial, pow_eq_pow_mod j hz, hj.2]
  simp
