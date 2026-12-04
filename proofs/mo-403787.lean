import OMAStatements.S_mo_403787
import Mathlib

lemma OMA.aux_const {R : Type} [CommSemiring R] {n : ℕ} (p : MvPolynomial (Fin n) R) (c : R)
    (h : p = MvPolynomial.C c) : p = MvPolynomial.C (p.coeff 0) := by
  have h0 : p.coeff 0 = c := by rw [h]; simp
  rw [h0]; exact h

lemma OMA.aux_complex (n : ℕ) (p q : MvPolynomial (Fin n) ℂ) (h : p ^ 2 + q ^ 2 = 1) :
    p = MvPolynomial.C (p.coeff 0) ∧ q = MvPolynomial.C (q.coeff 0) := by
  have hI : (MvPolynomial.C Complex.I : MvPolynomial (Fin n) ℂ) * MvPolynomial.C Complex.I = -1 := by
    rw [← MvPolynomial.C_mul, Complex.I_mul_I]; simp
  have h1 : (MvPolynomial.C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) + MvPolynomial.C (1 / 2 : ℂ) = 1 := by
    rw [← MvPolynomial.C_add]; norm_num
  have huv : (p + MvPolynomial.C Complex.I * q) * (p - MvPolynomial.C Complex.I * q) = 1 := by
    rw [← h]
    linear_combination (-(q ^ 2)) * hI
  have hu : IsUnit (p + MvPolynomial.C Complex.I * q) := IsUnit.of_mul_eq_one _ huv
  have hv : IsUnit (p - MvPolynomial.C Complex.I * q) :=
    IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact huv)
  obtain ⟨a, -, ha⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  obtain ⟨b, -, hb⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hv
  have hp : p = MvPolynomial.C ((1 / 2 : ℂ) * (a + b)) := by
    rw [MvPolynomial.C_mul, MvPolynomial.C_add, ← ha, ← hb]
    linear_combination (-p) * h1
  have hq : q = MvPolynomial.C (-Complex.I * (1 / 2 : ℂ) * (a - b)) := by
    rw [MvPolynomial.C_mul, MvPolynomial.C_mul, MvPolynomial.C_sub, MvPolynomial.C_neg, ← ha, ← hb]
    linear_combination (2 * MvPolynomial.C (1 / 2 : ℂ) * q) * hI + (-q) * h1
  exact ⟨OMA.aux_const p _ hp, OMA.aux_const q _ hq⟩

lemma OMA.aux_real (n : ℕ) (p q : MvPolynomial (Fin n) ℝ) (h : p ^ 2 + q ^ 2 = 1) :
    p = MvPolynomial.C (p.coeff 0) ∧ q = MvPolynomial.C (q.coeff 0) := by
  have hinj : Function.Injective
      (MvPolynomial.map (algebraMap ℝ ℂ) : MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℂ) :=
    MvPolynomial.map_injective _ (algebraMap ℝ ℂ).injective
  have h' : (MvPolynomial.map (algebraMap ℝ ℂ) p) ^ 2 + (MvPolynomial.map (algebraMap ℝ ℂ) q) ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, h, map_one]
  obtain ⟨hp, hq⟩ := OMA.aux_complex n _ _ h'
  constructor
  · apply hinj
    rw [MvPolynomial.map_C, ← MvPolynomial.coeff_map]
    exact hp
  · apply hinj
    rw [MvPolynomial.map_C, ← MvPolynomial.coeff_map]
    exact hq

theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by
  exact ⟨OMA.aux_complex, OMA.aux_real⟩
