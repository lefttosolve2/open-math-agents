import OMAStatements.S_arxiv_1905_12123

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12123.main := by
  intro Ω _ μ _ a ha ha' m hm hpair
  rw [ae_all_iff]
  intro x
  have h := hpair x x
  have hdet : Matrix.det !![OMA.S_arxiv_1905_12123.sineKernel a x x,
      OMA.S_arxiv_1905_12123.sineKernel a x x;
      OMA.S_arxiv_1905_12123.sineKernel a x x, OMA.S_arxiv_1905_12123.sineKernel a x x] = 0 := by
    rw [Matrix.det_fin_two_of]; ring
  rw [hdet, mul_zero, ENNReal.ofReal_zero] at h
  have hmeas : Measurable (fun ω => OMA.S_arxiv_1905_12123.jointCount m x x ω) := by
    unfold OMA.S_arxiv_1905_12123.jointCount
    simp only [if_true]
    exact (measurable_from_nat (f := fun n : ℕ => ((n * (n - 1) : ℕ) : ENNReal))).comp (hm x)
  rw [lintegral_eq_zero_iff hmeas] at h
  filter_upwards [h] with ω hω
  simp only [Pi.zero_apply, OMA.S_arxiv_1905_12123.jointCount, if_true, Nat.cast_eq_zero,
    mul_eq_zero] at hω
  omega
