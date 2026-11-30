import OMAStatements.S_mo_277648

open Matrix OMA.S_mo_277648

private theorem cross_sets (v : Triple) :
    {z | ∃ a ∈ Set.range v, ∃ b ∈ Set.range v, a ⨯₃ b = z} = signed (crosses v) := by
  ext z
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    fin_cases i <;> fin_cases j
    · exact Or.inl (cross_self _)
    · exact Or.inr ⟨2, Or.inl rfl⟩
    · exact Or.inr ⟨1, Or.inr (cross_anticomm _ _).symm⟩
    · exact Or.inr ⟨2, Or.inr (cross_anticomm _ _).symm⟩
    · exact Or.inl (cross_self _)
    · exact Or.inr ⟨0, Or.inl rfl⟩
    · exact Or.inr ⟨1, Or.inl rfl⟩
    · exact Or.inr ⟨0, Or.inr (cross_anticomm _ _).symm⟩
    · exact Or.inl (cross_self _)
  · rintro (rfl | ⟨i, rfl | rfl⟩)
    · exact ⟨v 0, ⟨0, rfl⟩, v 0, ⟨0, rfl⟩, cross_self _⟩
    · fin_cases i
      · exact ⟨v 1, ⟨1, rfl⟩, v 2, ⟨2, rfl⟩, rfl⟩
      · exact ⟨v 2, ⟨2, rfl⟩, v 0, ⟨0, rfl⟩, rfl⟩
      · exact ⟨v 0, ⟨0, rfl⟩, v 1, ⟨1, rfl⟩, rfl⟩
    · fin_cases i
      · exact ⟨v 2, ⟨2, rfl⟩, v 1, ⟨1, rfl⟩, (cross_anticomm _ _).symm⟩
      · exact ⟨v 0, ⟨0, rfl⟩, v 2, ⟨2, rfl⟩, (cross_anticomm _ _).symm⟩
      · exact ⟨v 1, ⟨1, rfl⟩, v 0, ⟨0, rfl⟩, (cross_anticomm _ _).symm⟩

private theorem signed_cross_sets (v : Triple) :
    {z | ∃ a ∈ signed v, ∃ b ∈ signed v, a ⨯₃ b = z} = signed (crosses v) := by
  have neg_mem {z : Vec} : z ∈ signed (crosses v) → -z ∈ signed (crosses v) := by
    rintro (rfl | ⟨i, rfl | rfl⟩)
    · exact Or.inl (neg_zero)
    · exact Or.inr ⟨i, Or.inr rfl⟩
    · exact Or.inr ⟨i, Or.inl (neg_neg _)⟩
  have h (i j : Fin 3) : v i ⨯₃ v j ∈ signed (crosses v) := by
    rw [← cross_sets]
    exact ⟨v i, ⟨i, rfl⟩, v j, ⟨j, rfl⟩, rfl⟩
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | ⟨i, rfl | rfl⟩ <;>
      rcases hb with rfl | ⟨j, rfl | rfl⟩ <;>
      (try simp only [map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply, neg_neg, neg_zero]) <;>
      first | exact Or.inl rfl | exact h i j | exact neg_mem (h i j)
  · rw [← cross_sets v]
    rintro ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, h⟩
    exact ⟨v i, Or.inr ⟨i, Or.inl rfl⟩, v j, Or.inr ⟨j, Or.inl rfl⟩, h⟩

private theorem crosses_twice (v : Triple) : crosses (crosses v) =
    (v 0 ⬝ᵥ (v 1 ⨯₃ v 2)) • v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crosses, cross_apply, Matrix.vec3_dotProduct, Matrix.vecHead, Matrix.vecTail, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem crosses_smul (c : ℝ) (v : Triple) :
    crosses (c • v) = c ^ 2 • crosses v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crosses, cross_apply, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem radius_smul (c : ℝ) (v : Triple) : radius (c • v) = |c| * radius v := by
  simp only [radius, Pi.smul_apply, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    mul_max_of_nonneg _ _ (abs_nonneg c)]

private theorem step_smul (c : ℝ) (hc : c ≠ 0) (v : Triple) : step (c • v) = step v := by
  simp only [step, crosses_smul, OMA.S_mo_277648.normalize, radius_smul, abs_of_nonneg (sq_nonneg c), smul_smul]
  congr 1
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hc), mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_277648.main := by
  refine ⟨fun v => ⟨cross_sets v, signed_cross_sets v⟩, ?_⟩
  intro v hv
  have hx : crosses v 0 ≠ 0 := by
    intro h
    apply hv
    change v 0 ⬝ᵥ crosses v 0 = 0
    rw [h, dotProduct_zero]
  have hr : 0 < radius (crosses v) := by
    have hh : 0 < ‖WithLp.toLp 2 (crosses v 0)‖ := by
      apply norm_pos_iff.mpr
      exact fun h => hx (by simpa using congrArg (WithLp.ofLp) h)
    exact lt_of_lt_of_le hh (le_max_left _ _)
  let c := (radius (crosses v))⁻¹
  have hc : c ≠ 0 := inv_ne_zero hr.ne'
  have hTwo : step (step v) = OMA.S_mo_277648.normalize ((c ^ 2 * (v 0 ⬝ᵥ (v 1 ⨯₃ v 2))) • v) := by
    change OMA.S_mo_277648.normalize (crosses (c • crosses v)) = _
    rw [crosses_smul, crosses_twice, smul_smul]
  rw [hTwo]
  unfold OMA.S_mo_277648.normalize
  rw [smul_smul, step_smul]
  apply mul_ne_zero _ (mul_ne_zero (pow_ne_zero 2 hc) hv)
  apply inv_ne_zero
  rw [radius_smul]
  apply mul_ne_zero (abs_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hc) hv))
  have hv0 : v 0 ≠ 0 := by
    intro h
    exact hv (by simp [h])
  have hh : 0 < ‖WithLp.toLp 2 (v 0)‖ := by
    apply norm_pos_iff.mpr
    exact fun h => hv0 (by simpa using congrArg (WithLp.ofLp) h)
  exact (lt_of_lt_of_le hh (show _ ≤ radius v from le_max_left _ _)).ne'
