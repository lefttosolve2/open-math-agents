import OMAStatements.S_mo_432340
import Mathlib

namespace OMA.MO432340

open MvPolynomial OMA.S_mo_432340

/-- The form `(x + y)^2`. -/
noncomputable def f0 : MvPolynomial (Fin 2) ℂ := (X 0 + X 1) ^ 2

/-- A special unitary matrix all of whose column sums are `z` (for `|z| = 1`). -/
noncomputable def Uz (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z.re : ℂ), Complex.I * z.im; Complex.I * z.im, (z.re : ℂ)]

lemma Uz_mem (z : ℂ) (hz : Complex.normSq z = 1) :
    Uz z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h : (z.re : ℂ) * z.re + (z.im : ℂ) * z.im = 1 := by
    rw [Complex.normSq_apply] at hz
    exact_mod_cast hz
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Uz, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
      first | ring1 | linear_combination h - ((z.im : ℂ) * z.im) * Complex.I_sq
  · simp [Uz, Matrix.det_fin_two]
    linear_combination h - ((z.im : ℂ) * z.im) * Complex.I_sq

lemma f0_hom : f0.IsHomogeneous 2 := by
  have := ((isHomogeneous_X ℂ (0 : Fin 2)).add (isHomogeneous_X ℂ (1 : Fin 2))).pow 2
  simpa [f0] using this

lemma f0_symm : f0.IsSymmetric := by
  intro e
  have h : (X 0 + X 1 : MvPolynomial (Fin 2) ℂ) = ∑ i : Fin 2, X i := by
    simp [Fin.sum_univ_two]
  rw [f0, h, map_pow, map_sum]
  simp only [rename_X]
  rw [Equiv.sum_comp e (fun i => (X i : MvPolynomial (Fin 2) ℂ))]

lemma subst_C_mul_f0 (U : Matrix (Fin 2) (Fin 2) ℂ) (a : ℂ) :
    subst U (C a * f0) = C a * (C (U 0 0 + U 1 0) * X 0 + C (U 0 1 + U 1 1) * X 1) ^ 2 := by
  simp only [subst, f0, map_mul, map_pow, map_add, bind₁_X_right, bind₁_C_right,
    Fin.sum_univ_two]
  ring

lemma subst_Uz (z : ℂ) : subst (Uz z) f0 = C (z ^ 2) * f0 := by
  have h := subst_C_mul_f0 (Uz z) 1
  simp only [map_one, one_mul] at h
  rw [h]
  have hz : (z.re : ℂ) + Complex.I * z.im = z := by
    rw [mul_comm]; exact Complex.re_add_im z
  have e1 : Uz z 0 0 + Uz z 1 0 = z := by simp [Uz, hz]
  have e2 : Uz z 0 1 + Uz z 1 1 = z := by
    simp [Uz]; rw [add_comm]; exact hz
  rw [e1, e2, f0, C_pow]
  ring

/-- The univariate polynomial `a ↦ P(a • f0)`. -/
noncomputable def qpoly (P : MvPolynomial (Fin 2 →₀ ℕ) ℂ) : Polynomial ℂ :=
  aeval (fun d => Polynomial.C (coeff d f0) * Polynomial.X) P

lemma eval_qpoly (P : MvPolynomial (Fin 2 →₀ ℕ) ℂ) (a : ℂ) :
    Polynomial.eval a (qpoly P) = evalCoeffs P (C a * f0) := by
  unfold qpoly evalCoeffs
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p d hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, aeval_X, eval_X, Polynomial.eval_C,
      Polynomial.eval_X, coeff_C_mul]
    ring

lemma circle_infinite : {z : ℂ | Complex.normSq z = 1}.Infinite := by
  have hinj : Set.InjOn (fun x : ℝ => (⟨x, Real.sqrt (1 - x ^ 2)⟩ : ℂ)) (Set.Icc 0 1) := by
    intro x _ y _ hxy
    exact congrArg Complex.re hxy
  refine ((Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image hinj).mono ?_
  rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
  have h : (0 : ℝ) ≤ 1 - x ^ 2 := by nlinarith
  simp only [Set.mem_ofPred_eq, Complex.normSq_apply]
  rw [Real.mul_self_sqrt h]
  ring

lemma inv_eq (P : MvPolynomial (Fin 2 →₀ ℕ) ℂ) (hP : IsInvariant 2 2 P) :
    evalCoeffs P f0 = evalCoeffs P (C 4 * f0) := by
  have key : ∀ z : ℂ, Complex.normSq z = 1 →
      Polynomial.eval (z ^ 2) (qpoly P) = Polynomial.eval 1 (qpoly P) := by
    intro z hz
    rw [eval_qpoly, eval_qpoly, ← subst_Uz, hP _ (Uz_mem z hz) _ f0_hom]
    simp
  have hr : (qpoly P).comp (Polynomial.X ^ 2) = Polynomial.C (Polynomial.eval 1 (qpoly P)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine circle_infinite.mono ?_
    intro z hz
    simp only [Set.mem_ofPred_eq, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    exact key z hz
  have h2 := congrArg (Polynomial.eval 2) hr
  simp only [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at h2
  have h4 : ((2 : ℂ)) ^ 2 = 4 := by norm_num
  rw [h4, eval_qpoly, eval_qpoly] at h2
  rw [h2]
  simp

lemma not_equiv (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (h : f0 = subst U (C 4 * f0)) : False := by
  rw [subst_C_mul_f0] at h
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff] at hU
  have hUU := hU.1
  have e00 := congrFun (congrFun hUU 0) 0
  have e01 := congrFun (congrFun hUU 0) 1
  have e10 := congrFun (congrFun hUU 1) 0
  have e11 := congrFun (congrFun hUU 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at e00 e01 e10 e11
  set α := U 0 0 + U 1 0 with hα
  set β := U 0 1 + U 1 1 with hβ
  have h1 := congrArg (eval ![1, 0]) h
  have h2 := congrArg (eval ![0, 1]) h
  simp [f0] at h1 h2
  have hsum : α * (starRingEnd ℂ) α + β * (starRingEnd ℂ) β = 2 := by
    simp only [hα, hβ, map_add]
    linear_combination e00 + e01 + e10 + e11
  rw [Complex.mul_conj, Complex.mul_conj] at hsum
  have hsum' : Complex.normSq α + Complex.normSq β = 2 := by exact_mod_cast hsum
  have n1 : Complex.normSq (4 * α ^ 2) = 1 := by rw [← h1]; simp
  have n2 : Complex.normSq (4 * β ^ 2) = 1 := by rw [← h2]; simp
  simp only [Complex.normSq_mul, map_pow] at n1 n2
  have n4 : Complex.normSq 4 = 16 := by norm_num [Complex.normSq_apply]
  rw [n4] at n1 n2
  have ha := Complex.normSq_nonneg α
  have hb := Complex.normSq_nonneg β
  nlinarith [sq_nonneg (Complex.normSq α - 1), sq_nonneg (Complex.normSq β - 1)]

end OMA.MO432340

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432340.main) := by
  intro hmain
  have hg : (MvPolynomial.C 4 * OMA.MO432340.f0 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := by
    have := (MvPolynomial.isHomogeneous_C (Fin 2) (4 : ℂ)).mul OMA.MO432340.f0_hom
    simpa using this
  have hs : (MvPolynomial.C 4 * OMA.MO432340.f0 : MvPolynomial (Fin 2) ℂ).IsSymmetric := by
    intro e
    rw [map_mul, OMA.MO432340.f0_symm e, MvPolynomial.rename_C]
  obtain ⟨U, hU, h⟩ := hmain 2 2 OMA.MO432340.f0 (MvPolynomial.C 4 * OMA.MO432340.f0)
    OMA.MO432340.f0_hom hg OMA.MO432340.f0_symm hs (fun P hP => OMA.MO432340.inv_eq P hP)
  exact OMA.MO432340.not_equiv U hU h
