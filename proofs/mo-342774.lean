import OMAStatements.S_mo_342774

theorem OMA.solution : type_of% @OMA.S_mo_342774.main := by
  intro n k l hn c y
  set s : ℝ := ∑ i, ‖y i‖ with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have key : 0 < s → ∑ i, ((‖y i‖ / s) • c) = c ∧
      ∑ i, Real.sqrt (‖(‖y i‖ / s) • c‖ ^ 2 + ‖y i‖ ^ 2) = Real.sqrt (‖c‖ ^ 2 + s ^ 2) := by
    intro hpos
    refine ⟨?_, ?_⟩
    · rw [← Finset.sum_smul, ← Finset.sum_div, ← hs, div_self hpos.ne', one_smul]
    · have h1 : ∀ i, Real.sqrt (‖(‖y i‖ / s) • c‖ ^ 2 + ‖y i‖ ^ 2)
          = (‖y i‖ / s) * Real.sqrt (‖c‖ ^ 2 + s ^ 2) := by
        intro i
        have hw : 0 ≤ ‖y i‖ / s := div_nonneg (norm_nonneg _) hs0
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
        rw [show (‖y i‖ / s * ‖c‖) ^ 2 + ‖y i‖ ^ 2 = (‖y i‖ / s) ^ 2 * (‖c‖ ^ 2 + s ^ 2) by
          field_simp]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw]
      simp only [h1]
      rw [← Finset.sum_mul, ← Finset.sum_div, ← hs, div_self hpos.ne', one_mul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases hs0.eq_or_lt with h0 | hpos
    · have hy : ∀ i, y i = 0 := by
        intro i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => norm_nonneg (y i))).1 h0.symm i
          (Finset.mem_univ i)
        simpa using this
      refine ⟨Pi.single ⟨0, hn⟩ c, ?_, ?_⟩
      · simp
      · rw [← h0]
        simp only [hy, norm_zero]
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp
        · intro b _ hb
          simp [Pi.single_eq_of_ne hb]
        · simp
    · obtain ⟨h1, h2⟩ := key hpos
      exact ⟨fun i => (‖y i‖ / s) • c, h1, h2.symm⟩
  · rintro t ⟨x, hx, rfl⟩
    let z : Fin n → WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ) := fun i => WithLp.toLp 2 (x i, ‖y i‖)
    have hz : ∀ i, ‖z i‖ = Real.sqrt (‖x i‖ ^ 2 + ‖y i‖ ^ 2) := by
      intro i
      rw [WithLp.prod_norm_eq_of_L2]
      simp [z]
    have hsum : ∑ i, z i = WithLp.toLp 2 (c, s) := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · simp [z, hx, Prod.fst_sum]
      · simp [z, hs, Prod.snd_sum]
    have := norm_sum_le Finset.univ z
    rw [hsum, WithLp.prod_norm_eq_of_L2] at this
    simp only [hz] at this
    simpa [abs_of_nonneg hs0] using this
  · intro hpos
    exact key hpos
