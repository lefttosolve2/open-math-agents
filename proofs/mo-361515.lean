import OMAStatements.S_mo_361515

theorem OMA.solution : type_of% @OMA.S_mo_361515.main := by
  intro V _ _ _ φ
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    let E : ℕ × ℕ → Set V := fun p => {f | ∀ j, |φ p.1 j f| ≤ (p.2 : ℝ)}
    have hc : ∀ p, IsClosed (E p) := by
      intro p
      simp only [E, Set.setOf_forall]
      exact isClosed_iInter fun j =>
        isClosed_le (continuous_abs.comp (φ p.1 j).continuous) continuous_const
    have hU : (⋃ p, E p) = Set.univ := by
      ext f
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨i, n, hn⟩ := hne f
      exact ⟨(i, n), hn⟩
    obtain ⟨p, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hc hU
    obtain ⟨ε, εpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨f, hf⟩ := h p.1
    set t : ℝ := ε / (2 * (‖f‖ + 1)) with ht
    have tpos : 0 < t := by positivity
    have hmem : x + t • f ∈ E p := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg tpos.le]
      have h1 : t * ‖f‖ ≤ t * (‖f‖ + 1) := by nlinarith [norm_nonneg f]
      have h2 : t * (‖f‖ + 1) = ε / 2 := by
        rw [ht]; field_simp
      linarith
    have hx0 : x ∈ E p := interior_subset hx
    obtain ⟨j, hj⟩ := hf ⌈2 * (p.2 : ℝ) / t⌉₊
    have a1 := hmem j
    have a2 := hx0 j
    rw [map_add, map_smul, smul_eq_mul] at a1
    have key : t * |φ p.1 j f| ≤ 2 * (p.2 : ℝ) := by
      have : |t * φ p.1 j f| ≤ |φ p.1 j x + t * φ p.1 j f| + |φ p.1 j x| := by
        have := abs_sub (φ p.1 j x + t * φ p.1 j f) (φ p.1 j x)
        simpa using this
      rw [abs_mul, abs_of_pos tpos] at this
      linarith
    have hle : |φ p.1 j f| ≤ 2 * (p.2 : ℝ) / t := by
      rw [le_div_iff₀ tpos]; linarith
    have := Nat.le_ceil (2 * (p.2 : ℝ) / t)
    linarith
  · rintro ⟨f, hf⟩ i
    exact ⟨f, hf i⟩
