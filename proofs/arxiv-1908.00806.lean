import OMAStatements.S_arxiv_1908_00806
import Mathlib

lemma OMA.gaussian_shift_aux {N : ℕ} (h : ℂ) (hh : h ≠ 0) (I : Finset (Fin N)) (z : Fin N → ℂ) :
    OMA.S_arxiv_1908_00806.gaussian h (OMA.S_arxiv_1908_00806.shift h I z) =
      OMA.S_arxiv_1908_00806.gaussian h z * (∏ i ∈ I, Complex.exp (z i)) *
        Complex.exp ((I.card : ℂ) * h / 2) := by
  unfold OMA.S_arxiv_1908_00806.gaussian
  have key : OMA.S_arxiv_1908_00806.gaussianExponent h (OMA.S_arxiv_1908_00806.shift h I z) =
      OMA.S_arxiv_1908_00806.gaussianExponent h z + ∑ i ∈ I, z i + (I.card : ℂ) * h / 2 := by
    unfold OMA.S_arxiv_1908_00806.gaussianExponent OMA.S_arxiv_1908_00806.shift
    have h1 : ∀ i : Fin N, (z i + if i ∈ I then h else 0) ^ 2 / (2 * h) =
        z i ^ 2 / (2 * h) + (if i ∈ I then z i + h / 2 else 0) := by
      intro i
      by_cases hi : i ∈ I
      · simp only [hi, if_true]
        field_simp
        ring
      · simp [hi]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [key, Complex.exp_add, Complex.exp_add, Complex.exp_sum]

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_00806.main := by
  intro N h hh a _ _ k f z
  unfold OMA.S_arxiv_1908_00806.differenceOp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hcard : I.card = a := (Finset.mem_powersetCard.mp hI).2
  have hg : OMA.S_arxiv_1908_00806.gaussian h z ≠ 0 := Complex.exp_ne_zero _
  have h₁ : OMA.S_arxiv_1908_00806.gaussian h z ^ (-k) *
      OMA.S_arxiv_1908_00806.gaussian h z ^ k = 1 := by
    rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero k hg)]
  have h₂ : Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) *
      Complex.exp ((a : ℂ) * h / 2) ^ k = 1 := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    have h0 : -(a : ℂ) * (k : ℂ) * h / 2 + (k : ℂ) * ((a : ℂ) * h / 2) = 0 := by ring
    rw [h0, Complex.exp_zero]
  simp only [OMA.gaussian_shift_aux h hh I z, hcard, mul_zpow, zpow_zero, one_mul]
  linear_combination
    (-((∏ i ∈ I, Complex.exp (z i)) ^ k * OMA.S_arxiv_1908_00806.weight z I *
        f (OMA.S_arxiv_1908_00806.shift h I z)) *
      (Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) * Complex.exp ((a : ℂ) * h / 2) ^ k)) * h₁ +
    (-((∏ i ∈ I, Complex.exp (z i)) ^ k * OMA.S_arxiv_1908_00806.weight z I *
        f (OMA.S_arxiv_1908_00806.shift h I z))) * h₂
