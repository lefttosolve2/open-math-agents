import OMAStatements.S_mo_235777

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_235777.main := by
  intro n m z hm hzm
  have hpow : ∀ j : ℕ, z ^ j = z ^ (j % m) := by
    intro j
    conv_lhs => rw [← Nat.div_add_mod j m]
    rw [pow_add, pow_mul, hzm, one_pow, one_mul]
  rw [Polynomial.bernoulli_def, Polynomial.eval₂_finset_sum]
  simp only [Polynomial.eval₂_monomial, eq_ratCast, Rat.cast_mul, Rat.cast_natCast]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => j % m) (t := Finset.range m)
    (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hm))]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_filter] at hj
  rw [hpow j, hj.2]
