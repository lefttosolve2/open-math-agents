import OMAStatements.S_mo_296403

/-!
# Best constant L^1 approximation of an interval indicator (Proof)

We prove `OMA.S_mo_296403.main`. For any `p in [0, 1]` and `c : R`, monotonicity with
`min p (1 - p) <= p, 1 - p` and the triangle inequality `1 <= |1 - c| + |c|` yield
`min p (1 - p) <= p * |1 - c| + (1 - p) * |c|`, attained at `c = 0` or `c = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p hp0 hp1
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hm0 : 0 ≤ min p (1 - p) := le_min hp0 h1p0
  constructor
  · intro c
    have htri : (1 : ℝ) ≤ |1 - c| + |c| := by
      calc
        (1 : ℝ) = |(1 - c) + c| := by norm_num
        _ ≤ |1 - c| + |c| := abs_add_le (1 - c) c
    have hm1 : min p (1 - p) * |1 - c| ≤ p * |1 - c| :=
      mul_le_mul_of_nonneg_right (min_le_left p (1 - p)) (abs_nonneg _)
    have hm2 : min p (1 - p) * |c| ≤ (1 - p) * |c| :=
      mul_le_mul_of_nonneg_right (min_le_right p (1 - p)) (abs_nonneg _)
    have hm3 : min p (1 - p) ≤ min p (1 - p) * (|1 - c| + |c|) := by
      simpa using mul_le_mul_of_nonneg_left htri hm0
    linarith
  · by_cases hle : p ≤ 1 - p
    · refine ⟨0, ?_⟩
      simp [min_eq_left hle]
    · refine ⟨1, ?_⟩
      have hge : 1 - p ≤ p := le_of_not_ge hle
      simp [min_eq_right hge]
