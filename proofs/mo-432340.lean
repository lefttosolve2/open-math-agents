import OMAStatements.S_mo_432340
import Mathlib

/-!
Disproof of MathOverflow 432340 as stated: polynomial invariants (polynomials in the coefficients,
not their conjugates) do not separate `SU(m)`-orbits of forms.

Take `m = 2`, `n = 1`, `f = x₀ + x₁` and `g = 0`. Both are homogeneous of degree `1` and
symmetric. Let `P` be an invariant and `φ t = P(coefficients of t x₀)`, a polynomial in `t`.
- *Rotation.* `U = (1/√2) [[1, -1], [1, 1]] ∈ SU(2)` sends `f` to `√2 x₀`, so `P(f) = φ(√2)`.
- *Circle.* `diag(ζ, ζ̄) ∈ SU(2)` for `|ζ| = 1` sends `t x₀` to `t ζ x₀`, so `φ(√2 ζ) = φ(√2)` on the
  circle.
- *Constant.* The polynomial `φ - φ(√2)` has infinitely many roots, so it is zero. Hence
  `P(f) = φ(√2) = φ(0) = P(0)`.

So all invariants agree on `f` and `g`. But `subst U 0 = 0 ≠ f` for every `U`.
-/

open OMA.S_mo_432340
open MvPolynomial

namespace OMA.P432340

/-- `x₀ + x₁`. -/
noncomputable def f : MvPolynomial (Fin 2) ℂ := ∑ i : Fin 2, X i

/-- `1 / √2`. -/
noncomputable def s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

lemma s_mul_s : s * s = 1 / 2 := by
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  unfold s
  rw [← Complex.ofReal_mul, h]
  push_cast; ring

lemma star_s : (starRingEnd ℂ) s = s := by
  unfold s; exact Complex.conj_ofReal _

/-- The rotation `(1/√2) [[1, -1], [1, 1]]`. -/
noncomputable def U : Matrix (Fin 2) (Fin 2) ℂ := !![s, -s; s, s]

/-- `diag (ζ, ζ̄)`. -/
noncomputable def Dg (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![ζ, 0; 0, star ζ]

lemma U_mem : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, star_s] <;> linear_combination 2 * s_mul_s
  · rw [U, Matrix.det_fin_two_of]
    linear_combination 2 * s_mul_s

lemma Dg_mem (ζ : ℂ) (hζ : ζ * (starRingEnd ℂ) ζ = 1) :
    Dg ζ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hζ' : (starRingEnd ℂ) ζ * ζ = 1 := by rw [mul_comm]; exact hζ
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Dg, Matrix.mul_apply, Fin.sum_univ_two, hζ, hζ']
  · rw [Dg, Matrix.det_fin_two_of]
    simp [hζ]

/-- The unit complex number `x + i √(1 - x²)`. -/
noncomputable def ζ (x : ℝ) : ℂ := ⟨x, Real.sqrt (1 - x ^ 2)⟩

lemma ζ_unit {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ζ x * (starRingEnd ℂ) (ζ x) = 1 := by
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rw [Complex.mul_conj, ζ, Complex.normSq_mk, Real.mul_self_sqrt h1]
  push_cast; ring

lemma subst_U_f : subst U f = C (2 * s) * X 0 := by
  unfold subst f
  rw [Fin.sum_univ_two, map_add, bind₁_X_right, bind₁_X_right]
  simp [U, Fin.sum_univ_two, map_mul, map_neg]
  try rw [show (C (2 : ℂ) : MvPolynomial (Fin 2) ℂ) = 2 from map_ofNat C 2]
  ring

lemma subst_Dg (z t : ℂ) : subst (Dg z) (C t * X 0) = C (t * z) * X 0 := by
  simp only [subst, map_mul, bind₁_C_right, bind₁_X_right, Fin.sum_univ_two, Dg]
  simp [Matrix.of_apply, map_mul]
  ring

lemma homog_CX (t : ℂ) : (C t * X 0 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := by
  simpa using (isHomogeneous_C (Fin 2) t).mul (isHomogeneous_X ℂ (0 : Fin 2))

lemma homog_f : f.IsHomogeneous 1 := by
  unfold f
  exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X ℂ i

lemma symm_f : f.IsSymmetric := by
  intro e
  unfold f
  rw [map_sum]
  simp only [rename_X]
  exact Equiv.sum_comp e (fun i => (X i : MvPolynomial (Fin 2) ℂ))

lemma eval_aeval (P : MvPolynomial (Fin 2 →₀ ℕ) ℂ) (g : (Fin 2 →₀ ℕ) → Polynomial ℂ) (t : ℂ) :
    (aeval g P).eval t = eval (fun d => (g d).eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

/-- `φ t` as a polynomial in `t`. -/
noncomputable def q (P : MvPolynomial (Fin 2 →₀ ℕ) ℂ) : Polynomial ℂ :=
  aeval (fun d => Polynomial.C (coeff d (X 0 : MvPolynomial (Fin 2) ℂ)) * Polynomial.X) P

lemma q_eval (P : MvPolynomial (Fin 2 →₀ ℕ) ℂ) (t : ℂ) :
    evalCoeffs P (C t * X 0) = (q P).eval t := by
  rw [q, eval_aeval, evalCoeffs]
  have h : (fun d => coeff d (C t * X 0 : MvPolynomial (Fin 2) ℂ)) =
      (fun d => Polynomial.eval t (Polynomial.C (coeff d (X 0 : MvPolynomial (Fin 2) ℂ)) *
        Polynomial.X)) := by
    funext d
    rw [coeff_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
  rw [h]

lemma invariants_agree (P : MvPolynomial (Fin 2 →₀ ℕ) ℂ) (hP : IsInvariant 2 1 P) :
    evalCoeffs P f = evalCoeffs P 0 := by
  set c := 2 * s with hc
  have hf : evalCoeffs P f = (q P).eval c := by
    rw [← q_eval, ← subst_U_f]
    exact (hP U U_mem f homog_f).symm
  have h0 : evalCoeffs P 0 = (q P).eval 0 := by
    rw [← q_eval]; simp
  have key : ∀ x ∈ Set.Icc (0 : ℝ) 1, (q P).eval (c * ζ x) = (q P).eval c := by
    intro x hx
    rw [← q_eval, ← q_eval, ← subst_Dg]
    exact hP (Dg (ζ x)) (Dg_mem _ (ζ_unit hx)) _ (homog_CX c)
  set r := q P - Polynomial.C ((q P).eval c) with hr
  have hc0 : c ≠ 0 := by
    intro h
    have := congrArg (fun z => z * z) h
    simp only [hc, zero_mul] at this
    have h2 : (2 * s) * (2 * s) = 2 := by linear_combination 4 * s_mul_s
    rw [h2] at this; norm_num at this
  have hroots : Set.Infinite {z | r.IsRoot z} := by
    refine Set.infinite_of_injOn_mapsTo (f := fun x : ℝ => c * ζ x) (s := Set.Icc (0 : ℝ) 1)
      ?_ ?_ (Set.Icc_infinite zero_lt_one)
    · intro x _ y _ hxy
      have h1 : ζ x = ζ y := mul_left_cancel₀ hc0 hxy
      have := congrArg Complex.re h1
      simpa [ζ] using this
    · intro x hx
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hr, Polynomial.eval_sub,
        Polynomial.eval_C, key x hx, sub_self]
  have hr0 : r = 0 := Polynomial.eq_zero_of_infinite_isRoot r hroots
  have : (q P).eval 0 = (q P).eval c := by
    have := congrArg (fun p => Polynomial.eval 0 p) hr0
    simp only [hr, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero] at this
    exact sub_eq_zero.mp this
  rw [hf, h0, this]

end OMA.P432340

open OMA.P432340 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432340.main) := by
  intro h
  obtain ⟨V, -, hV⟩ := h 2 1 f 0 homog_f (isHomogeneous_zero _ _ _) symm_f
    (fun e => map_zero _) invariants_agree
  rw [subst, map_zero] at hV
  have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : ℂ))) hV
  simp [f] at this
