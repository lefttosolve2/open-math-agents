import OMAStatements.S_mo_277648

namespace OMA.X_mo_277648

open Matrix OMA.S_mo_277648

private lemma pair_in_signed (v : Triple) (i j : Fin 3) :
    v i ⨯₃ v j ∈ signed (crosses v) := by
  change v i ⨯₃ v j = 0 ∨ ∃ k, v i ⨯₃ v j = crosses v k ∨ v i ⨯₃ v j = -crosses v k
  fin_cases i <;> fin_cases j <;>
    first
    | exact Or.inl (cross_self _)
    | exact Or.inr ⟨0, Or.inl rfl⟩
    | exact Or.inr ⟨1, Or.inl rfl⟩
    | exact Or.inr ⟨2, Or.inl rfl⟩
    | exact Or.inr ⟨0, Or.inr (cross_anticomm _ _).symm⟩
    | exact Or.inr ⟨1, Or.inr (cross_anticomm _ _).symm⟩
    | exact Or.inr ⟨2, Or.inr (cross_anticomm _ _).symm⟩

private lemma pair_exists (v : Triple) {z : Vec} (hz : z ∈ signed (crosses v)) :
    ∃ i j : Fin 3, v i ⨯₃ v j = z := by
  rcases hz with rfl | ⟨k, rfl | rfl⟩
  · exact ⟨0, 0, cross_self _⟩
  · fin_cases k
    · exact ⟨1, 2, rfl⟩
    · exact ⟨2, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
  · fin_cases k
    · exact ⟨2, 1, (cross_anticomm _ _).symm⟩
    · exact ⟨0, 2, (cross_anticomm _ _).symm⟩
    · exact ⟨1, 0, (cross_anticomm _ _).symm⟩

private lemma signed_neg {v : Triple} {z : Vec} (h : z ∈ signed v) : -z ∈ signed v := by
  rcases h with rfl | ⟨i, rfl | rfl⟩
  · exact Or.inl neg_zero
  · exact Or.inr ⟨i, Or.inr rfl⟩
  · exact Or.inr ⟨i, Or.inl (neg_neg _)⟩

private lemma cross_closed (v : Triple) {a b : Vec} (ha : a ∈ signed v) (hb : b ∈ signed v) :
    a ⨯₃ b ∈ signed (crosses v) := by
  rcases ha with rfl | ⟨i, rfl | rfl⟩ <;> rcases hb with rfl | ⟨j, rfl | rfl⟩
  all_goals
    try simp only [map_zero, LinearMap.zero_apply, LinearMap.neg_apply, map_neg,
      neg_neg, neg_zero]
  all_goals
    first
    | exact Or.inl rfl
    | exact pair_in_signed _ i j
    | exact signed_neg (pair_in_signed _ i j)

private lemma radius_pos {v : Triple} (h : v ≠ 0) : 0 < radius v := by
  by_contra! H
  unfold radius at H
  rw [max_le_iff, max_le_iff] at H
  apply h
  funext i
  fin_cases i
  · exact (WithLp.toLp_injective 2) (by
      simpa using norm_eq_zero.mp (le_antisymm H.1 (norm_nonneg _)))
  · exact (WithLp.toLp_injective 2) (by
      simpa using norm_eq_zero.mp (le_antisymm H.2.1 (norm_nonneg _)))
  · exact (WithLp.toLp_injective 2) (by
      simpa using norm_eq_zero.mp (le_antisymm H.2.2 (norm_nonneg _)))

private lemma radius_smul {c : ℝ} (hc : 0 < c) (v : Triple) :
    radius (c • v) = c * radius v := by
  simp only [radius, Pi.smul_apply, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  rw [mul_max_of_nonneg _ _ hc.le, mul_max_of_nonneg _ _ hc.le]

private lemma normalize_smul {c : ℝ} (hc : 0 < c) (v : Triple) :
    S_mo_277648.normalize (c • v) = S_mo_277648.normalize v := by
  unfold S_mo_277648.normalize
  rw [radius_smul hc, smul_smul]
  have he : (c * radius v)⁻¹ * c = (radius v)⁻¹ := by
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  rw [he]

private lemma crosses_smul (c : ℝ) (v : Triple) : crosses (c • v) = c ^ 2 • crosses v := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [crosses, cross_apply, Pi.smul_apply, smul_eq_mul] <;> ring

private abbrev detTriple (v : Triple) : ℝ := v 0 ⬝ᵥ (v 1 ⨯₃ v 2)

private lemma crosses_twice (v : Triple) : crosses (crosses v) = detTriple v • v := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [crosses, detTriple, cross_apply, Matrix.vecHead, Matrix.vecTail, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma step_normalize {v : Triple} (h : v ≠ 0) : step (S_mo_277648.normalize v) = step v := by
  unfold step S_mo_277648.normalize
  change S_mo_277648.normalize (crosses ((radius v)⁻¹ • v)) = S_mo_277648.normalize (crosses v)
  rw [crosses_smul]
  exact normalize_smul (pow_pos (inv_pos.mpr (radius_pos h)) 2) _

private lemma nonzero_crosses {v : Triple} (h : detTriple v ≠ 0) : crosses v ≠ 0 := by
  intro hz
  have hv := congrFun hz (0 : Fin 3)
  change v 1 ⨯₃ v 2 = 0 at hv
  apply h
  unfold detTriple
  rw [hv, dotProduct_zero]

private lemma nonzero_twice {v : Triple} (h : detTriple v ≠ 0) :
    crosses (crosses v) ≠ 0 := by
  have hv : v ≠ 0 := by
    intro hz
    apply h
    simp [detTriple, hz]
  rw [crosses_twice]
  exact smul_ne_zero h hv

end OMA.X_mo_277648

open Matrix OMA.S_mo_277648 OMA.X_mo_277648 in
theorem OMA.solution : type_of% @OMA.S_mo_277648.main := by
  constructor
  · intro v
    constructor
    · ext z
      constructor
      · rintro ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
        exact pair_in_signed v i j
      · intro hz
        obtain ⟨i,j,h⟩ := pair_exists v hz
        exact ⟨v i, ⟨i,rfl⟩, v j, ⟨j,rfl⟩, h⟩
    · ext z
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact cross_closed v ha hb
      · intro hz
        obtain ⟨i,j,h⟩ := pair_exists v hz
        exact ⟨v i, Or.inr ⟨i, Or.inl rfl⟩, v j, Or.inr ⟨j, Or.inl rfl⟩, h⟩
  · intro v hv
    change step (step (S_mo_277648.normalize (crosses v))) = step v
    rw [step_normalize (nonzero_crosses hv)]
    change step (S_mo_277648.normalize (crosses (crosses v))) = step v
    rw [step_normalize (nonzero_twice hv)]
    change S_mo_277648.normalize (crosses (crosses (crosses v))) = S_mo_277648.normalize (crosses v)
    rw [crosses_twice v, crosses_smul]
    exact normalize_smul (sq_pos_of_ne_zero hv) _
