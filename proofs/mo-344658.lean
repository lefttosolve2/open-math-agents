import OMAStatements.S_mo_344658

open Finset Set

private lemma mo344658_formula {ι : Type} [Fintype ι] [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    (y : ι → ℝ) :
    OMA.S_mo_344658.entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε)) := by
  let Z : ℝ := ∑ i : ι, Real.exp (y i / ε)
  have hZ : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  let q : ι → ℝ := fun i => Real.exp (y i / ε) / Z
  have hq_nonneg : ∀ i, 0 ≤ q i := fun i => div_nonneg (Real.exp_pos _).le hZ.le
  have hq_pos : ∀ i, 0 < q i := fun i => div_pos (Real.exp_pos _) hZ
  have hq_sum : ∑ i, q i = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self hZ.ne'
  have hq_mem : q ∈ stdSimplex ℝ ι := ⟨hq_nonneg, hq_sum⟩
  have hq_val : OMA.S_mo_344658.entropyValue ε y q = ε * Real.log Z := by
    unfold OMA.S_mo_344658.entropyValue
    have hterm : ∀ i, q i * y i - ε * (q i * Real.log (q i)) = q i * (ε * Real.log Z) := by
      intro i
      have hlog : Real.log (q i) = y i / ε - Real.log Z := by
        simp only [q, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      rw [hlog]
      have hεne : ε ≠ 0 := hε.ne'
      field_simp
      ring
    simp_rw [hterm, ← Finset.sum_mul, hq_sum, one_mul]
  have h_ub : ∀ p ∈ stdSimplex ℝ ι, OMA.S_mo_344658.entropyValue ε y p ≤ ε * Real.log Z := by
    intro p hp
    rcases hp with ⟨hp_nonneg, hp_sum⟩
    have hpt : ∀ i, p i * y i - ε * (p i * Real.log (p i)) - p i * (ε * Real.log Z) ≤
        ε * (q i - p i) := by
      intro i
      rcases eq_or_lt_of_le (hp_nonneg i) with hp0 | hp_pos
      · rw [← hp0]
        simp only [zero_mul, sub_zero, mul_zero, sub_self]
        exact mul_nonneg hε.le (hq_nonneg i)
      · have hlog_le : Real.log (q i / p i) ≤ q i / p i - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (hq_pos i) hp_pos)
        have h1 : ε * p i * Real.log (q i / p i) ≤ ε * p i * (q i / p i - 1) :=
          mul_le_mul_of_nonneg_left hlog_le (mul_pos hε hp_pos).le
        have hlogq : Real.log (q i / p i) = y i / ε - Real.log Z - Real.log (p i) := by
          rw [Real.log_div (hq_pos i).ne' hp_pos.ne']
          simp only [q, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
        rw [hlogq] at h1
        have hεne : ε ≠ 0 := hε.ne'
        have hpne : p i ≠ 0 := hp_pos.ne'
        have hL : ε * p i * (y i / ε - Real.log Z - Real.log (p i)) =
            p i * y i - ε * (p i * Real.log (p i)) - p i * (ε * Real.log Z) := by
          field_simp
          ring
        have hR : ε * p i * (q i / p i - 1) = ε * (q i - p i) := by
          field_simp
        linarith
    have hsum_le : ∑ i, (p i * y i - ε * (p i * Real.log (p i)) - p i * (ε * Real.log Z)) ≤
        ∑ i, ε * (q i - p i) := Finset.sum_le_sum (fun i _ => hpt i)
    have hLHS : ∑ i, (p i * y i - ε * (p i * Real.log (p i)) - p i * (ε * Real.log Z)) =
        OMA.S_mo_344658.entropyValue ε y p - ε * Real.log Z := by
      unfold OMA.S_mo_344658.entropyValue
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    have hRHS : ∑ i, ε * (q i - p i) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hq_sum, hp_sum, sub_self, mul_zero]
    linarith
  unfold OMA.S_mo_344658.entropyConjugate
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, ⟨q, hq_mem, rfl⟩⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact h_ub p hp
  · apply le_csSup
    · exact ⟨ε * Real.log Z, by rintro _ ⟨p, hp, rfl⟩; exact h_ub p hp⟩
    · exact ⟨q, hq_mem, hq_val⟩

theorem OMA.solution : type_of% @OMA.S_mo_344658.main := by
  intro ι _ _ ε hε
  have hf : ∀ y : ι → ℝ,
      OMA.S_mo_344658.entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε)) :=
    fun y => mo344658_formula hε y
  refine ⟨hf, ?_⟩
  have hsmooth : ContDiff ℝ ⊤ (fun y : ι → ℝ => ε * Real.log (∑ i, Real.exp (y i / ε))) := by
    apply ContDiff.mul contDiff_const
    apply ContDiff.log
    · apply ContDiff.sum
      intro i _
      exact ((contDiff_apply ℝ ℝ i).div_const ε).exp
    · intro y
      exact (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have hfun : OMA.S_mo_344658.entropyConjugate (ι := ι) ε =
      fun y : ι → ℝ => ε * Real.log (∑ i, Real.exp (y i / ε)) := funext hf
  rw [hfun]
  exact hsmooth
