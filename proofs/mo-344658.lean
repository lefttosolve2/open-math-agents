import OMAStatements.S_mo_344658

open scoped BigOperators
open OMA.S_mo_344658

private lemma weighted_log_bound (x q : ℝ) (hx : 0 ≤ x) (hq : 0 < q) :
    x * (Real.log q - Real.log x) ≤ q - x := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    simpa using hq.le
  have h := Real.log_le_sub_one_of_pos (div_pos hq hx)
  rw [Real.log_div hq.ne' hx.ne'] at h
  calc
    x * (Real.log q - Real.log x) ≤ x * (q / x - 1) :=
      mul_le_mul_of_nonneg_left h hx.le
    _ = q - x := by
      field_simp

private lemma entropy_formula {ι : Type} [Fintype ι] [Nonempty ι]
    {ε : ℝ} (hε : 0 < ε) (y : ι → ℝ) :
    entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε)) := by
  let Z := ∑ i, Real.exp (y i / ε)
  have hZ : 0 < Z := by
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  let q : ι → ℝ := fun i => Real.exp (y i / ε) / Z
  have hq (i : ι) : 0 < q i := div_pos (Real.exp_pos _) hZ
  have hqsum : ∑ i, q i = 1 := by
    change (∑ i, Real.exp (y i / ε) / Z) = 1
    rw [← Finset.sum_div, div_self hZ.ne']
  have hqmem : q ∈ stdSimplex ℝ ι := ⟨fun i => (hq i).le, hqsum⟩
  have hy (i : ι) : y i = ε * (Real.log (q i) + Real.log Z) := by
    change y i = ε * (Real.log (Real.exp (y i / ε) / Z) + Real.log Z)
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp, sub_add_cancel]
    field_simp
  have term (x : ℝ) (i : ι) :
      x * y i - ε * (x * Real.log x) =
        ε * Real.log Z * x + ε * (x * (Real.log (q i) - Real.log x)) := by
    rw [hy i]
    ring
  have hvalue : entropyValue ε y q = ε * Real.log Z := by
    unfold entropyValue
    calc
      (∑ i, (q i * y i - ε * (q i * Real.log (q i)))) =
          ∑ i, ε * Real.log Z * q i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [term, sub_self, mul_zero, mul_zero, add_zero]
      _ = _ := by rw [← Finset.mul_sum, hqsum, mul_one]
  have upper (p : ι → ℝ) (hp : p ∈ stdSimplex ℝ ι) :
      entropyValue ε y p ≤ ε * Real.log Z := by
    obtain ⟨hnonneg, hsum⟩ := hp
    unfold entropyValue
    calc
      (∑ i, (p i * y i - ε * (p i * Real.log (p i)))) ≤
          ∑ i, (ε * Real.log Z * p i + ε * (q i - p i)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [term]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (weighted_log_bound _ _ (hnonneg i) (hq i)) hε.le)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_sub_distrib, hsum, hqsum, sub_self, mul_zero, mul_one, add_zero]
  have hmem : entropyValue ε y q ∈ entropyValue ε y '' stdSimplex ℝ ι :=
    ⟨q, hqmem, rfl⟩
  have hub : ∀ v ∈ entropyValue ε y '' stdSimplex ℝ ι, v ≤ ε * Real.log Z := by
    rintro _ ⟨p, hp, rfl⟩
    exact upper p hp
  unfold entropyConjugate
  apply le_antisymm (csSup_le ⟨_, hmem⟩ hub)
  rw [← hvalue]
  exact le_csSup ⟨_, hub⟩ hmem

theorem OMA.solution : type_of% @OMA.S_mo_344658.main := by
  intro ι _ _ ε hε
  have hformula (y : ι → ℝ) := entropy_formula hε y
  refine ⟨hformula, ?_⟩
  rw [show entropyConjugate (ι := ι) ε =
    (fun y => ε * Real.log (∑ i, Real.exp (y i / ε))) from funext hformula]
  have hs : ContDiff ℝ ⊤ (fun y : ι → ℝ => ∑ i, Real.exp (y i / ε)) := by
    apply ContDiff.sum
    intro i _
    exact ((contDiff_apply ℝ ℝ i).div_const ε).exp
  exact contDiff_const.mul (hs.log fun y =>
    (Finset.sum_pos (fun i _ => Real.exp_pos (y i / ε)) Finset.univ_nonempty).ne')
