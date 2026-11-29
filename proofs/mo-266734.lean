import OMAStatements.S_mo_266734

open scoped BigOperators
noncomputable section
namespace OMA.S_mo_266734
open MvPolynomial

lemma refl_strength {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : equalStrength p p := by
  constructor <;> exact ⟨1, by norm_num, by simp⟩

lemma single_mag (x : Fin 1 → ℝ) : magnitudeSq (X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) x = (x 0)^2 + 1 := by
  unfold magnitudeSq
  generalize hd : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ).totalDegree = d
  have hd' : d = 1 := hd.symm.trans (totalDegree_X _)
  clear hd
  subst d
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp
    (fun a => ‖eval (fun i => (x i : ℂ)) (derivative (X (0 : Fin 1)) (fun i => (a i).val))‖ ^ 2)]
  simp [derivative, Fin.sum_univ_two, List.ofFn_succ]

lemma neg_single_mag (x : Fin 1 → ℝ) : magnitudeSq (-(X (0 : Fin 1)) : MvPolynomial (Fin 1) ℂ) x = (x 0)^2 + 1 := by
  unfold magnitudeSq
  generalize hd : (-(X (0 : Fin 1)) : MvPolynomial (Fin 1) ℂ).totalDegree = d
  have hd' : d = 1 := by simpa [totalDegree_neg] using hd.symm
  clear hd
  subst d
  rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp
    (fun a => ‖eval (fun i => (x i : ℂ)) (derivative (-(X (0 : Fin 1))) (fun i => (a i).val))‖ ^ 2)]
  simp [derivative, Fin.sum_univ_two, List.ofFn_succ]

def plusPoly (s : ℂ) : MvPolynomial (Fin 2) ℂ := X 0 + C s * X 1

lemma degree_plus (s : ℂ) : (plusPoly s).totalDegree = 1 := by
  have upper : (plusPoly s).totalDegree ≤ 1 := by
    unfold plusPoly
    calc
      _ ≤ max (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ).totalDegree (C s * X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ).totalDegree := totalDegree_add _ _
      _ ≤ 1 := by
        have h := totalDegree_mul (C s : MvPolynomial (Fin 2) ℂ) (X 1)
        simp only [totalDegree_C, totalDegree_X, zero_add] at h
        simp only [totalDegree_X, max_le_iff, le_refl, true_and]
        exact h
  have lower : (plusPoly s).totalDegree ≠ 0 := by
    intro h
    have hc := totalDegree_eq_zero_iff_eq_C.mp h
    have hh := congrArg (pderiv (0 : Fin 2)) hc
    simp [plusPoly] at hh
  omega

lemma two_mag (s : ℂ) (x : Fin 2 → ℝ) : magnitudeSq (plusPoly s) x = ‖(x 0 : ℂ) + s * x 1‖^2 + 1 + ‖s‖^2 := by
  unfold magnitudeSq
  generalize hd : (plusPoly s).totalDegree = d
  have hd' : d = 1 := hd.symm.trans (degree_plus s)
  clear hd
  subst d
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp
    (fun a => ‖eval (fun i => (x i : ℂ)) (derivative (plusPoly s) (fun i => (a i).val))‖ ^ 2)]
  rw [Fintype.sum_prod_type]
  simp [derivative, plusPoly, Fin.sum_univ_two, List.ofFn_succ]
  ring

lemma sign_strength : equalStrength (X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) (-X 0) := by
  constructor <;> refine ⟨1, by norm_num, ?_⟩ <;> intro x <;>
    simp [single_mag, neg_single_mag]

lemma plus_same : plus (X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) (X (0 : Fin 1)) = plusPoly 1 := by
  simp [plus, plusPoly, Fin.castAdd, Fin.natAdd]

lemma plus_opp : plus (X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) (-X (0 : Fin 1)) = plusPoly (-1) := by
  simp [plus, plusPoly, Fin.castAdd, Fin.natAdd]

end OMA.S_mo_266734

open OMA.S_mo_266734 MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266734.main) := by
  intro h
  have hh := h 1 1 (X 0) (X 0) (X 0) (-X 0) (refl_strength _) sign_strength
  rw [plus_same, plus_opp] at hh
  obtain ⟨C, hC, hbound⟩ := hh.1
  have hbad := hbound ![C+1, C+1]
  rw [two_mag, two_mag] at hbad
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_add,
    Complex.ofReal_one, neg_one_mul, norm_one, norm_neg, one_pow] at hbad
  have hnorm : ‖(C : ℂ) + 1 + ((C : ℂ) + 1)‖ ^ 2 = (2 * C + 2) ^ 2 := by
    have hc : (C : ℂ) + 1 + ((C : ℂ) + 1) = ((2 * C + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [one_mul, add_neg_cancel, norm_zero] at hbad
  rw [hnorm] at hbad
  nlinarith [sq_nonneg C]

