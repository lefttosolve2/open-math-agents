import OMAStatements.S_mo_235777
import Mathlib

-- Problem: Values of Bernoulli polynomials at roots of unity
-- Upstream: formal-conjectures statements/mo-235777.lean:0 (declaration OMA.S_mo_235777.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_235777.main := by
  intro n m z hm hz
  rw [Polynomial.bernoulli_def, Polynomial.eval₂_finset_sum]
  simp only [Polynomial.eval₂_monomial]
  have key : ∀ j ∈ Finset.range (n + 1),
      (Rat.castHom ℂ) (bernoulli (n - j) * (n.choose j : ℚ)) * z ^ j =
        ((bernoulli (n - j) : ℚ) : ℂ) * (n.choose j : ℂ) * z ^ (j % m) := by
    intro j _
    rw [pow_eq_pow_mod j hz]
    simp
  rw [Finset.sum_congr rfl key]
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (n + 1)) (t := Finset.range m)
    (g := fun j => j % m) (fun j _ => Finset.mem_range.2 (Nat.mod_lt j hm))]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun j hj => ?_))
  rw [(Finset.mem_filter.1 hj).2]
