import OMAStatements.S_arxiv_1908_00806
import Mathlib

/-!
Termwise identity. For each subset I of size a, the Gaussian exponent of the shifted point equals
the exponent at z plus the sum of the z i over I plus a h / 2. Writing all powers of exponentials
as exponentials of multiples, both sides of each term agree since the exponents agree by ring.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_00806.main := by
  intro N h hh a _ _ k f z
  have h2 : (2 : ℂ) * h ≠ 0 := mul_ne_zero two_ne_zero hh
  unfold OMA.S_arxiv_1908_00806.differenceOp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hcard : I.card = a := (Finset.mem_powersetCard.mp hI).2
  have hexp : OMA.S_arxiv_1908_00806.gaussianExponent h (OMA.S_arxiv_1908_00806.shift h I z) =
      OMA.S_arxiv_1908_00806.gaussianExponent h z + (∑ i ∈ I, z i) + (a : ℂ) * h / 2 := by
    unfold OMA.S_arxiv_1908_00806.gaussianExponent OMA.S_arxiv_1908_00806.shift
    have key : ∀ i, (z i + if i ∈ I then h else 0) ^ 2 / (2 * h) =
        z i ^ 2 / (2 * h) + if i ∈ I then z i + h / 2 else 0 := by
      intro i
      by_cases hi : i ∈ I
      · simp only [hi, ↓reduceIte]
        rw [div_add' _ _ _ h2]
        congr 1
        ring
      · simp only [hi, ↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_ite_mem_eq,
      Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  simp only [OMA.S_arxiv_1908_00806.gaussian, zpow_zero, one_mul]
  rw [hexp, ← Complex.exp_sum, ← Complex.exp_int_mul, ← Complex.exp_int_mul,
    ← Complex.exp_int_mul]
  have e : Complex.exp ((k : ℂ) * ∑ i ∈ I, z i) =
      Complex.exp (-(a : ℂ) * (k : ℂ) * h / 2) *
        Complex.exp (((-k : ℤ) : ℂ) * OMA.S_arxiv_1908_00806.gaussianExponent h z) *
        Complex.exp ((k : ℂ) * (OMA.S_arxiv_1908_00806.gaussianExponent h z +
          (∑ i ∈ I, z i) + (a : ℂ) * h / 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e]
  ring
