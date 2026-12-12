import FormalConjectures.Wikipedia.RamanujanTau

open RamanujanTau PowerSeries WithPiTopology Finset

theorem OMA.solution : type_of% @RamanujanTau.τ_two := by
  obtain ⟨s, h⟩ := by simpa using ((continuous_coeff ℤ 1).tendsto _).comp multipliable.hasProd
  simp [τ, Δ]
  rw [← h (s ∪ {1}) (by simp), prod_pow, coeff_one_pow,
    ← mul_prod_erase _ _ (a := 1) (by simp), coeff_mul_prod_one_sub_of_lt_order] <;>
    simp [order_X_pow]
  rintro ⟨_ | _ | _, _ | _⟩ <;> simp
