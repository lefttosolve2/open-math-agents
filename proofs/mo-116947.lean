import OMAStatements.S_mo_116947

open OMA.S_mo_116947

private lemma massOf_add (D E : ℝ →₀ ℕ) : massOf (D + E) = massOf D + massOf E := by
  unfold massOf
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma momentOf_add (D E : ℝ →₀ ℕ) : momentOf (D + E) = momentOf D + momentOf E := by
  unfold momentOf
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun _ a b => by push_cast; ring)

private lemma massOf_compress (D : ℝ →₀ ℕ) : massOf (compress D) = massOf D := by
  unfold compress massOf
  exact Finsupp.sum_single_index rfl

private lemma momentOf_compress (D : ℝ →₀ ℕ) : momentOf (compress D) = momentOf D := by
  unfold compress momentOf
  rw [Finsupp.sum_single_index (by simp)]
  by_cases hm : massOf D = 0
  · have hD0 : D = 0 := by
      ext x
      have hx_le : D x ≤ massOf D := by
        unfold massOf
        by_cases hx : x ∈ D.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
        · rw [Finsupp.notMem_support_iff.mp hx]
          exact Nat.zero_le _
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    subst hD0
    simp [massOf]
  · unfold center
    have hm_ne : (massOf D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_116947.main := by
  refine ⟨massOf_compress, fun D E => ?_, fun p q => ?_⟩
  · have hmass : massOf (compress D + compress E) = massOf (D + E) := by
      rw [massOf_add, massOf_compress, massOf_compress, ← massOf_add]
    have hmom : momentOf (compress D + compress E) = momentOf (D + E) := by
      rw [momentOf_add, momentOf_compress, momentOf_compress, ← momentOf_add]
    have hctr : center (D + E) = center (compress D + compress E) := by
      unfold center
      rw [hmass, hmom]
    change Finsupp.single (center (D + E)) (massOf (D + E)) =
      Finsupp.single (center (compress D + compress E)) (massOf (compress D + compress E))
    rw [hmass, hctr]
  · unfold compress
    have hm : massOf (Finsupp.single p 1 + Finsupp.single q 1) = 2 := by
      rw [massOf_add]
      simp [massOf]
    have hmom : momentOf (Finsupp.single p 1 + Finsupp.single q 1) = p + q := by
      rw [momentOf_add]
      simp [momentOf]
    rw [hm]
    congr 1
    unfold center
    rw [hm, hmom]
    norm_num
    ring
