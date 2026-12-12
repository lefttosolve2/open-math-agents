import OMAStatements.S_mo_116947

open OMA.S_mo_116947

theorem OMA.solution : type_of% @OMA.S_mo_116947.main := by
  have hms : ∀ x k, massOf (Finsupp.single x k) = k := fun _ _ => Finsupp.sum_single_index rfl
  have hts : ∀ x k, momentOf (Finsupp.single x k) = (k : ℝ) * x := fun _ _ =>
    Finsupp.sum_single_index (by simp)
  have hma : ∀ D E, massOf (D + E) = massOf D + massOf E := fun _ _ =>
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  have hta : ∀ D E, momentOf (D + E) = momentOf D + momentOf E := fun _ _ =>
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)
  have htc : ∀ D, momentOf (compress D) = momentOf D := fun D => by
    rw [compress, hts, center]
    by_cases h0 : massOf D = 0
    · have hD0 : D = 0 := by
        ext x; simp only [Finsupp.coe_zero, Pi.zero_apply]
        by_contra hx
        exact hx (Finset.sum_eq_zero_iff.mp (h0 : ∑ y ∈ D.support, D y = 0) x (Finsupp.mem_support_iff.mpr hx))
      rw [hD0, momentOf, Finsupp.sum_zero_index, mul_zero, mul_zero]
    · exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr h0) _
  have hmc : ∀ D, massOf (compress D) = massOf D := fun D => by rw [compress]; exact hms _ _
  refine ⟨hmc, fun D E => by
      conv_lhs => rw [compress, center, hma, hta]
      conv_rhs => rw [compress, center, hma, hta, hmc, hmc, htc, htc],
    fun p q => by
      simp only [compress, center, hma, hta, hms, hts]
      exact congrArg₂ Finsupp.single (by rw [show (1 + 1 : ℕ) = 2 from rfl]; push_cast; ring) rfl⟩
