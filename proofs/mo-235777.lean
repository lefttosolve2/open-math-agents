import OMAStatements.S_mo_235777

namespace OMA.P_mo_235777

open OMA.S_mo_235777
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_235777.main := by
  intro n m z hm hz
  rw [Polynomial.bernoulli_def]
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial, map_mul, Rat.coe_castHom,
    Rat.cast_natCast]
  have hpow : ∀ j : ℕ, z ^ j = z ^ (j % m) := fun j => by
    have hdiv : j = m * (j / m) + j % m := (Nat.div_add_mod j m).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, hz, one_pow, one_mul]
  have hcongr : (∑ x ∈ Finset.range (n + 1), ((bernoulli (n - x) : ℚ) : ℂ) * (n.choose x : ℂ) * z ^ x) =
      ∑ x ∈ Finset.range (n + 1), ((bernoulli (n - x) : ℚ) : ℂ) * (n.choose x : ℂ) * z ^ (x % m) :=
    Finset.sum_congr rfl fun j _ => by rw [hpow j]
  rw [hcongr]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => j % m) (t := Finset.range m)
    (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hm))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hj).2]

end OMA.P_mo_235777

theorem OMA.solution : type_of% @OMA.S_mo_235777.main :=
  OMA.P_mo_235777.solution
