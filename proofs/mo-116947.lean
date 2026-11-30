import OMAStatements.S_mo_116947

open OMA.S_mo_116947

private theorem add_mass (D E : ℝ →₀ ℕ) :
    massOf (D + E) = massOf D + massOf E := by
  unfold massOf
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private theorem add_moment (D E : ℝ →₀ ℕ) :
    momentOf (D + E) = momentOf D + momentOf E := by
  unfold momentOf
  apply Finsupp.sum_add_index'
  · simp
  · intros
    push_cast
    ring

private theorem compress_mass (D : ℝ →₀ ℕ) :
    massOf (compress D) = massOf D := by
  simp [massOf, compress, Finsupp.sum_single_index]

private theorem compress_moment (D : ℝ →₀ ℕ) :
    momentOf (compress D) = momentOf D := by
  simp only [compress, momentOf, Finsupp.sum_single_index, Nat.cast_zero, zero_mul]
  change (massOf D : ℝ) * center D = momentOf D
  by_cases h : massOf D = 0
  · have hD : D = 0 := by
      ext x
      have hx : D x ≤ massOf D := by
        by_cases hx : x ∈ D.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
        · simp [Finsupp.notMem_support_iff.mp hx]
      simpa [h] using hx
    simp [hD, massOf, momentOf]
  · have hn : (massOf D : ℝ) ≠ 0 := by exact_mod_cast h
    simp [center, hn]

theorem OMA.solution : type_of% @OMA.S_mo_116947.main := by
  refine ⟨compress_mass, ?_, ?_⟩
  · intro D E
    change Finsupp.single ((massOf (D + E) : ℝ)⁻¹ * momentOf (D + E)) (massOf (D + E)) =
      Finsupp.single ((massOf (compress D + compress E) : ℝ)⁻¹ *
        momentOf (compress D + compress E)) (massOf (compress D + compress E))
    simp only [add_mass, add_moment, compress_mass, compress_moment]
  · intro p q
    unfold compress center
    rw [add_mass, add_moment]
    simp only [massOf, momentOf, Finsupp.sum_single_index, Nat.cast_zero, zero_mul]
    norm_num
    congr 1
    ring
