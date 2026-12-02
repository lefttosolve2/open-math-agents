import OMAStatements.S_mo_344658

open Finset Set OMA.S_mo_344658

private lemma log_le_sub_one_of_pos {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ u - 1 := by
  have h := Real.add_one_le_exp (Real.log u)
  rw [Real.exp_log hu] at h
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_344658.main := by
  intro ι _ _ ε hε
  have hformula : ∀ y : ι → ℝ,
      entropyConjugate ε y = ε * Real.log (∑ i : ι, Real.exp (y i / ε)) := by
    intro y
    let Z : ℝ := ∑ i : ι, Real.exp (y i / ε)
    have hZ_pos : 0 < Z :=
      Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
    let q : ι → ℝ := fun i => Real.exp (y i / ε) / Z
    have hq_pos : ∀ i : ι, 0 < q i := fun i => div_pos (Real.exp_pos _) hZ_pos
    have hq_mem : q ∈ stdSimplex ℝ ι := by
      refine ⟨fun i => (hq_pos i).le, ?_⟩
      simp only [q, ← Finset.sum_div]
      exact div_self hZ_pos.ne'
    have hq_val : entropyValue ε y q = ε * Real.log Z := by
      simp only [entropyValue]
      have hterm : ∀ i : ι,
          q i * y i - ε * (q i * Real.log (q i)) = q i * (ε * Real.log Z) := by
        intro i
        have hlogq : Real.log (q i) = y i / ε - Real.log Z := by
          rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
        rw [hlogq]
        field_simp [hε.ne']
        ring
      simp_rw [hterm]
      rw [← Finset.sum_mul, hq_mem.2, one_mul]
    have hle : ∀ p ∈ stdSimplex ℝ ι, entropyValue ε y p ≤ ε * Real.log Z := by
      intro p hp
      have hterm : ∀ i : ι,
          p i * y i - ε * (p i * Real.log (p i)) ≤
            p i * (ε * Real.log Z) + ε * (q i - p i) := by
        intro i
        by_cases hpi : p i = 0
        · rw [hpi]
          simp only [zero_mul, mul_zero, sub_zero, zero_add]
          exact mul_nonneg hε.le (hq_pos i).le
        · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hpi)
          have hlog := log_le_sub_one_of_pos (div_pos (hq_pos i) hpi_pos)
          have hlog_eq : Real.log (q i / p i) =
              y i / ε - Real.log Z - Real.log (p i) := by
            rw [Real.log_div (hq_pos i).ne' hpi_pos.ne',
              Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
          rw [hlog_eq] at hlog
          have hmul : ε * p i * (y i / ε - Real.log Z - Real.log (p i)) ≤
              ε * p i * (q i / p i - 1) :=
            mul_le_mul_of_nonneg_left hlog (mul_nonneg hε.le hpi_pos.le)
          have hlhs : ε * p i * (y i / ε - Real.log Z - Real.log (p i)) =
              (p i * y i - ε * (p i * Real.log (p i))) - p i * (ε * Real.log Z) := by
            field_simp [hε.ne']
            ring
          have hrhs : ε * p i * (q i / p i - 1) = ε * (q i - p i) := by
            field_simp [hpi_pos.ne']
          linarith
      calc
        entropyValue ε y p
            ≤ ∑ i : ι, (p i * (ε * Real.log Z) + ε * (q i - p i)) :=
              Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : ι, p i) * (ε * Real.log Z) + ε * ((∑ i : ι, q i) - (∑ i : ι, p i)) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
                Finset.sum_sub_distrib]
        _ = ε * Real.log Z := by
              rw [hp.2, hq_mem.2]
              ring
    apply le_antisymm
    · refine csSup_le ⟨entropyValue ε y q, ⟨q, hq_mem, rfl⟩⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      exact hle p hp
    · refine le_csSup ?_ ⟨q, hq_mem, hq_val⟩
      refine ⟨ε * Real.log Z, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact hle p hp
  refine ⟨hformula, ?_⟩
  have heq : entropyConjugate (ι := ι) ε =
      fun y : ι → ℝ => ε * Real.log (∑ i : ι, Real.exp (y i / ε)) :=
    funext hformula
  rw [heq]
  refine contDiff_const.mul ?_
  refine ContDiff.log ?_ (fun y => (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne')
  refine ContDiff.sum fun i _ => ?_
  exact ((contDiff_apply ℝ ℝ i).div_const ε).exp
