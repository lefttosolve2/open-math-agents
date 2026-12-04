import OMAStatements.S_mo_277648

open Matrix OMA.S_mo_277648

private theorem fromRange (v : Triple) :
    {z | ∃ a ∈ Set.range v, ∃ b ∈ Set.range v, a ⨯₃ b = z} = signed (crosses v) := by
  ext z
  change (∃ a ∈ Set.range v, ∃ b ∈ Set.range v, a ⨯₃ b = z) ↔ _
  have h : (∃ a ∈ Set.range v, ∃ b ∈ Set.range v, a ⨯₃ b = z) ↔
      ∃ i j, v i ⨯₃ v j = z := by
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hz⟩
      exact ⟨i, j, hz⟩
    · rintro ⟨i, j, hz⟩
      exact ⟨v i, ⟨i, rfl⟩, v j, ⟨j, rfl⟩, hz⟩
  rw [h]
  simp [signed, crosses, Fin.exists_fin_succ, eq_comm (a := z)]
  tauto

private theorem fromSigned (v : Triple) :
    {z | ∃ a ∈ signed v, ∃ b ∈ signed v, a ⨯₃ b = z} = signed (crosses v) := by
  have pair (i j : Fin 3) : v i ⨯₃ v j ∈ signed (crosses v) := by
    rw [← fromRange]
    exact ⟨v i, ⟨i, rfl⟩, v j, ⟨j, rfl⟩, rfl⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | ⟨i, rfl | rfl⟩ <;>
      rcases hb with rfl | ⟨j, rfl | rfl⟩ <;>
      simp [LinearMap.neg_apply, signed] <;>
      exact pair _ _
  · have inc : Set.range v ⊆ signed v := by
      rintro _ ⟨i, rfl⟩
      exact Or.inr ⟨i, Or.inl rfl⟩
    intro z hz
    rw [← fromRange] at hz
    obtain ⟨a, ha, b, hb, hab⟩ := hz
    exact ⟨a, inc ha, b, inc hb, hab⟩

private theorem crosses_twice (v : Triple) :
    crosses (crosses v) = (v 0 ⬝ᵥ (v 1 ⨯₃ v 2)) • v := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [crosses, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private theorem crosses_scale (c : ℝ) (v : Triple) :
    crosses (c • v) = (c * c) • crosses v := by
  funext i
  fin_cases i <;> simp [crosses, smul_smul]

private theorem radius_scale (c : ℝ) (v : Triple) :
    radius (c • v) = |c| * radius v := by
  simp [radius, norm_smul, Real.norm_eq_abs, mul_max_of_nonneg _ _ (abs_nonneg c)]

private theorem step_scale {c : ℝ} (hc : c ≠ 0) (v : Triple) :
    step (c • v) = step v := by
  simp only [step, crosses_scale, OMA.S_mo_277648.normalize, radius_scale, smul_smul,
    abs_of_nonneg (mul_self_nonneg c)]
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc hc), mul_one]

private theorem step_normalize (v : Triple) : step (normalize v) = step v := by
  by_cases h : radius v = 0
  · have hr : ∀ i, ‖WithLp.toLp 2 (v i)‖ ≤ radius v := by
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hv : v = 0 := by
      funext i
      have hz := hr i
      rw [h, norm_le_zero_iff] at hz
      exact congrArg WithLp.ofLp hz
    simp [hv, OMA.S_mo_277648.normalize]
  · exact step_scale (inv_ne_zero h) v

theorem OMA.solution : type_of% @OMA.S_mo_277648.main := by
  constructor
  · exact fun v => ⟨fromRange v, fromSigned v⟩
  · intro v hv
    calc
      step (step (step v)) = step (step (crosses v)) :=
        congrArg step (step_normalize (crosses v))
      _ = step (crosses (crosses v)) := step_normalize _
      _ = step v := by rw [crosses_twice, step_scale hv]

