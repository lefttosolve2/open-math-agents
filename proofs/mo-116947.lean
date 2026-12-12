import OMAStatements.S_mo_116947

open OMA.S_mo_116947

private theorem mass_add (D E : ℝ →₀ ℕ) : massOf (D+E) = massOf D + massOf E :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private theorem moment_add (D E : ℝ →₀ ℕ) : momentOf (D+E) = momentOf D + momentOf E := by
  unfold momentOf
  apply Finsupp.sum_add_index'
  · intro x; simp
  · intro x n m; simp [Nat.cast_add, add_mul]

private theorem mass_single (x : ℝ) (n : ℕ) : massOf (Finsupp.single x n) = n :=
  Finsupp.sum_single_index rfl

private theorem moment_single (x : ℝ) (n : ℕ) : momentOf (Finsupp.single x n) = (n : ℝ)*x := by
  unfold momentOf
  rw [Finsupp.sum_single_index (by simp)]

private theorem mass_compress (D : ℝ →₀ ℕ) : massOf (compress D) = massOf D :=
  mass_single _ _

private theorem moment_compress (D : ℝ →₀ ℕ) : momentOf (compress D) = momentOf D := by
  by_cases h : massOf D = 0
  · have hD : D = 0 := by
      ext x
      by_contra hx
      have hs : x ∈ D.support := Finsupp.mem_support_iff.2 (by simpa using hx)
      have hle : D x ≤ massOf D := Finset.single_le_sum (by intro; exact fun _ => Nat.zero_le _) hs
      simp only [h, Nat.le_zero] at hle
      exact hx (by simpa using hle)
    subst D
    simp [compress,center,massOf,momentOf]
  · unfold compress center
    rw [moment_single, ← mul_assoc,
      mul_inv_cancel₀ (show (massOf D : ℝ) ≠ 0 by exact_mod_cast h), one_mul]

private theorem same_compression {D E : ℝ →₀ ℕ}
    (hm : massOf D = massOf E) (hv : momentOf D = momentOf E) : compress D = compress E := by
  simp only [compress,center,hm,hv]

theorem OMA.solution : type_of% @OMA.S_mo_116947.main := by
  refine ⟨mass_compress, ?_, ?_⟩
  · intro D E
    apply same_compression
    · rw [mass_add, mass_add, mass_compress, mass_compress]
    · rw [moment_add, moment_add, moment_compress, moment_compress]
  · intro p q
    have hm : massOf (Finsupp.single p 1 + Finsupp.single q 1) = 2 := by
      rw [mass_add, mass_single, mass_single]
    have hv : momentOf (Finsupp.single p 1 + Finsupp.single q 1) = p+q := by
      rw [moment_add, moment_single, moment_single]; simp
    simp [compress,center,hm,hv,div_eq_mul_inv,mul_comm]