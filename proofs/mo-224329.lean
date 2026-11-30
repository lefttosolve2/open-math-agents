import OMAStatements.S_mo_224329

open Polynomial

private theorem inverse_from_certificate (z : ℂ) (hz : z ≠ 0) (p : ℤ[X])
    (hp : (2 + z + 2 * z ^ 2) * aeval z p = z) :
    (1 + 2 * (z + z⁻¹)) * aeval z p = 1 := by
  apply mul_left_cancel₀ hz
  rw [← mul_assoc, mul_one]
  have he : z * (1 + 2 * (z + z⁻¹)) = 2 + z + 2 * z ^ 2 := by
    linear_combination 2 * mul_inv_cancel₀ hz
  rw [he, hp]

theorem OMA.solution : type_of% @OMA.S_mo_224329.main := by
  intro n hn z h
  have hpos : 0 < n := by rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide
  have hz : z ≠ 0 := by
    intro he
    simpa [he, zero_pow hpos.ne'] using h.pow_eq_one
  apply Exists.imp (fun p hp => inverse_from_certificate z hz p hp)
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · have hc : z ^ 2 + z + 1 = 0 := by
      have hr := h.isRoot_cyclotomic (by decide)
      simpa [IsRoot.def, cyclotomic_three] using hr
    refine ⟨-1, ?_⟩
    simp only [map_neg, map_one]
    linear_combination -2 * hc
  · have hc : z ^ 2 = -1 :=
      IsPrimitiveRoot.eq_neg_one_of_two_right
        (show IsPrimitiveRoot (z ^ 2) 2 from h.pow_of_dvd (p := 2) (by decide) (by decide))
    refine ⟨1, ?_⟩
    simp only [map_one]
    linear_combination 2 * hc
  · let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hc : z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
      have hr := h.isRoot_cyclotomic (by decide)
      simpa [IsRoot.def, cyclotomic_prime, Finset.sum_range_succ'] using hr
    refine ⟨3 - 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 5, ?_⟩
    simp only [map_ofNat, map_sub, map_add, map_mul, map_pow, aeval_X]
    linear_combination (6 - 4 * z) * hc
  · have h5 : z ^ 5 = -1 :=
      IsPrimitiveRoot.eq_neg_one_of_two_right
        (show IsPrimitiveRoot (z ^ 5) 2 from h.pow_of_dvd (p := 5) (by decide) (by decide))
    have hne : z + 1 ≠ 0 := by
      intro he
      have hz' : z = -1 := eq_neg_of_add_eq_zero_left he
      have hd := (h.pow_eq_one_iff_dvd 2).mp (by norm_num [hz'])
      exact (by decide : ¬ 10 ∣ 2) hd
    have hc : z ^ 4 - z ^ 3 + z ^ 2 - z + 1 = 0 := by
      refine (mul_eq_zero.mp (show (z + 1) * (z ^ 4 - z ^ 3 + z ^ 2 - z + 1) = 0 by
        linear_combination h5)).resolve_left hne
    refine ⟨-1 + 2 * X ^ 2 - 2 * X ^ 3, ?_⟩
    simp only [map_neg, map_one, map_ofNat, map_sub, map_add, map_mul, map_pow, aeval_X]
    linear_combination (-2 - 4 * z) * hc
  · have h6 : IsPrimitiveRoot (z ^ 4) 6 :=
      h.pow_of_dvd (p := 4) (by decide) (by decide)
    have hc : z ^ 8 - z ^ 4 + 1 = 0 := by
      have hr := h6.isRoot_cyclotomic (by decide)
      simpa [IsRoot.def, cyclotomic_six, ← pow_mul] using hr
    refine ⟨-7 - 2 * X + 8 * X ^ 2 - 2 * X ^ 3 + 8 * X ^ 5 - 4 * X ^ 6 - 6 * X ^ 7, ?_⟩
    simp only [map_neg, map_ofNat, map_sub, map_add, map_mul, map_pow, aeval_X]
    linear_combination (-14 - 12 * z) * hc
