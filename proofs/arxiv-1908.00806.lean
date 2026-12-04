import OMAStatements.S_arxiv_1908_00806

open OMA.S_arxiv_1908_00806

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_00806.main := by
  intro N h hh a _ _ k f z
  unfold differenceOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hcard : I.card = a := (Finset.mem_powersetCard.mp hI).2
  have hexp_shift : gaussianExponent h (shift h I z) =
      gaussianExponent h z + (∑ i ∈ I, z i) + (a : ℂ) * h / 2 := by
    unfold gaussianExponent shift
    have hsplit : ∀ i : Fin N,
        (z i + if i ∈ I then h else 0) ^ 2 / (2 * h) =
          z i ^ 2 / (2 * h) + (if i ∈ I then z i + h / 2 else 0) := by
      intro i
      by_cases hi : i ∈ I
      · rw [if_pos hi, if_pos hi]
        field_simp [hh]
        ring
      · rw [if_neg hi, if_neg hi, add_zero, add_zero]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib, Finset.sum_const,
      hcard, nsmul_eq_mul, add_assoc]
    congr 2
    ring
  have hg_shift : gaussian h (shift h I z) =
      gaussian h z * (∏ i ∈ I, Complex.exp (z i)) * Complex.exp ((a : ℂ) * h / 2) := by
    unfold gaussian
    rw [hexp_shift, Complex.exp_add, Complex.exp_add, Complex.exp_sum]
  have hg_pow : gaussian h (shift h I z) ^ k =
      gaussian h z ^ k * (∏ i ∈ I, Complex.exp (z i)) ^ k *
        Complex.exp ((a : ℂ) * (k : ℂ) * h / 2) := by
    rw [hg_shift, mul_zpow, mul_zpow, ← Complex.exp_int_mul]
    congr 2
    ring
  have hg_cancel : gaussian h z ^ (-k) * gaussian h z ^ k = 1 := by
    unfold gaussian
    rw [← zpow_add₀ (Complex.exp_ne_zero _), neg_add_cancel, zpow_zero]
  have hexp_cancel : Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) *
      Complex.exp ((a : ℂ) * (k : ℂ) * h / 2) = 1 := by
    rw [← Complex.exp_add]
    have h0 : -(a : ℂ) * (k : ℂ) * h / 2 + (a : ℂ) * (k : ℂ) * h / 2 = 0 := by ring
    rw [h0, Complex.exp_zero]
  dsimp only
  rw [zpow_zero, one_mul, hg_pow]
  calc (∏ i ∈ I, Complex.exp (z i)) ^ k * weight z I * f (shift h I z)
      = (Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) * Complex.exp ((a : ℂ) * (k : ℂ) * h / 2)) *
        (gaussian h z ^ (-k) * gaussian h z ^ k) *
        ((∏ i ∈ I, Complex.exp (z i)) ^ k * weight z I * f (shift h I z)) := by
        rw [hexp_cancel, hg_cancel, one_mul, one_mul]
    _ = Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) * gaussian h z ^ (-k) *
        (weight z I * (gaussian h z ^ k * (∏ i ∈ I, Complex.exp (z i)) ^ k *
          Complex.exp ((a : ℂ) * (k : ℂ) * h / 2) * f (shift h I z))) := by ring
