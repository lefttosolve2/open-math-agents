import OMAStatements.S_arxiv_2610_20146
import Mathlib

open OMA.S_arxiv_2610_20146 MvPolynomial

namespace OMA.P_arxiv_2610_20146

lemma hz (k : Type) [CommRing k] [Algebra ℂ k] : z k ^ 2 + z k + 1 = 0 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have h2 := h.geom_sum_eq_zero (by norm_num)
  simp [Finset.sum_range_succ] at h2
  have h3 : ζ ^ 2 + ζ + 1 = 0 := by
    unfold ζ
    linear_combination h2
  unfold z
  have := congrArg (algebraMap ℂ k) h3
  simpa using this

lemma inMu_C (k : Type) [CommRing k] [Algebra ℂ k] (c : k) :
    inMu k (C c) = algebraMap k (Amu k) c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k) (Amu k)]; rfl

lemma inNu_C (k : Type) [CommRing k] [Algebra ℂ k] (c : k) :
    inNu k (C c) = algebraMap k (Anu k) c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k) (Anu k)]; rfl

lemma units_Mu (k : Type) [CommRing k] [Algebra ℂ k] :
    IsUnit (inMu k (thetaMu k)) ∧ IsUnit (inMu k (1 + X 1 * C (z k ^ 2 - 1))) ∧
    IsUnit (inMu k (C (2 * z k + 1) * X 1 - 1)) ∧ IsUnit (inMu k (C (z k + 2) * X 1 - 2)) := by
  have h : IsUnit (inMu k (fMu k)) := IsLocalization.Away.algebraMap_isUnit (fMu k)
  simp only [fMu, inMu, map_mul] at h
  exact ⟨isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)),
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)),
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h), isUnit_of_mul_isUnit_right h⟩

lemma units_Nu (k : Type) [CommRing k] [Algebra ℂ k] :
    IsUnit (inNu k (thetaNu k)) ∧ IsUnit (inNu k (1 + X 1 * C (z k - 1))) ∧
    IsUnit (inNu k (C 3 * X 1 - 1)) ∧ IsUnit (inNu k (C 3 * X 1 - 2)) := by
  have h : IsUnit (inNu k (fNu k)) := IsLocalization.Away.algebraMap_isUnit (fNu k)
  simp only [fNu, inNu, map_mul] at h
  exact ⟨isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)),
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)),
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h), isUnit_of_mul_isUnit_right h⟩

/-- inverse of θ_μ in the μ-chart. -/
noncomputable def tMu (k : Type) [CommRing k] [Algebra ℂ k] : Amu k :=
  ↑((units_Mu k).1.unit⁻¹)

lemma tMu_mul (k : Type) [CommRing k] [Algebra ℂ k] : tMu k * inMu k (thetaMu k) = 1 :=
  (units_Mu k).1.val_inv_mul

/-- inverse of θ_ν in the ν-chart. -/
noncomputable def tNu (k : Type) [CommRing k] [Algebra ℂ k] : Anu k :=
  ↑((units_Nu k).1.unit⁻¹)

lemma tNu_mul (k : Type) [CommRing k] [Algebra ℂ k] : tNu k * inNu k (thetaNu k) = 1 :=
  (units_Nu k).1.val_inv_mul

/-- the map on polynomials ν ↦ (expressions in μ). -/
noncomputable def g1 (k : Type) [CommRing k] [Algebra ℂ k] : MvPolynomial (Fin 2) k →ₐ[k] Amu k :=
  aeval ![inMu k (C (z k ^ 2) * X 0 * thetaMu k), inMu k (C (z k) * X 1) * tMu k]

noncomputable def g2 (k : Type) [CommRing k] [Algebra ℂ k] : MvPolynomial (Fin 2) k →ₐ[k] Anu k :=
  aeval ![inNu k (C (z k) * X 0 * thetaNu k), inNu k (C (z k ^ 2) * X 1) * tNu k]

lemma g1_facts (k : Type) [CommRing k] [Algebra ℂ k] :
    g1 k (thetaNu k) * inMu k (thetaMu k) = 1 ∧
    g1 k (1 + X 1 * C (z k - 1)) * inMu k (thetaMu k) = inMu k (1 + X 1 * C (z k ^ 2 - 1)) ∧
    g1 k (C 3 * X 1 - 1) * inMu k (thetaMu k) = inMu k (C (2 * z k + 1) * X 1 - 1) ∧
    g1 k (C 3 * X 1 - 2) * inMu k (thetaMu k) = inMu k (C (z k + 2) * X 1 - 2) := by
  have ht := tMu_mul k
  have hz2 := congrArg (algebraMap k (Amu k)) (hz k)
  simp only [map_add, map_mul, map_pow, map_one, map_zero] at hz2
  simp only [g1, thetaNu, thetaMu, map_add, map_mul, map_sub, map_one, map_ofNat, aeval_X, aeval_C,
    inMu_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_pow] at ht ⊢
  set m2 := inMu k (X 1)
  set zz := algebraMap k (Amu k) (z k)
  set t := tMu k
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (zz * (zz ^ 2 - 1) * m2) * ht + (m2 * (zz - 1)) * hz2
  · linear_combination (zz * (zz - 1) * m2) * ht
  · linear_combination (3 * zz * m2) * ht
  · linear_combination (3 * zz * m2) * ht

lemma g2_facts (k : Type) [CommRing k] [Algebra ℂ k] :
    g2 k (thetaMu k) * inNu k (thetaNu k) = 1 ∧
    g2 k (1 + X 1 * C (z k ^ 2 - 1)) * inNu k (thetaNu k) = inNu k (1 + X 1 * C (z k - 1)) ∧
    g2 k (C (2 * z k + 1) * X 1 - 1) * inNu k (thetaNu k) = inNu k (C 3 * X 1 - 1) ∧
    g2 k (C (z k + 2) * X 1 - 2) * inNu k (thetaNu k) = inNu k (C 3 * X 1 - 2) := by
  have ht := tNu_mul k
  have hz2 := congrArg (algebraMap k (Anu k)) (hz k)
  simp only [map_add, map_pow, map_one, map_zero] at hz2
  simp only [g2, thetaNu, thetaMu, map_add, map_mul, map_sub, map_one, map_ofNat, aeval_X, aeval_C,
    inNu_C, Matrix.cons_val_zero, Matrix.cons_val_one, map_pow] at ht ⊢
  set n2 := inNu k (X 1)
  set zz := algebraMap k (Anu k) (z k)
  set t := tNu k
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (zz ^ 2 * (zz - 1) * n2) * ht + (n2 * (zz - 1)) * hz2
  · linear_combination (zz ^ 2 * (zz ^ 2 - 1) * n2) * ht + (n2 * zz * (zz - 1)) * hz2
  · linear_combination ((2 * zz + 1) * zz ^ 2 * n2) * ht + (2 * n2 * (zz - 1)) * hz2
  · linear_combination ((zz + 2) * zz ^ 2 * n2) * ht + (n2 * (zz - 1)) * hz2

lemma g1_unit (k : Type) [CommRing k] [Algebra ℂ k] : IsUnit (g1 k (fNu k)) := by
  obtain ⟨h1, h2, h3, h4⟩ := g1_facts k
  obtain ⟨u1, u2, u3, u4⟩ := units_Mu k
  have e1 : IsUnit (g1 k (thetaNu k)) := isUnit_of_mul_isUnit_left (h1 ▸ isUnit_one)
  have e2 : IsUnit (g1 k (1 + X 1 * C (z k - 1))) := isUnit_of_mul_isUnit_left (h2 ▸ u2)
  have e3 : IsUnit (g1 k (C 3 * X 1 - 1)) := isUnit_of_mul_isUnit_left (h3 ▸ u3)
  have e4 : IsUnit (g1 k (C 3 * X 1 - 2)) := isUnit_of_mul_isUnit_left (h4 ▸ u4)
  simp only [fNu, map_mul]
  exact ((e1.mul e2).mul e3).mul e4

lemma g2_unit (k : Type) [CommRing k] [Algebra ℂ k] : IsUnit (g2 k (fMu k)) := by
  obtain ⟨h1, h2, h3, h4⟩ := g2_facts k
  obtain ⟨u1, u2, u3, u4⟩ := units_Nu k
  have e1 : IsUnit (g2 k (thetaMu k)) := isUnit_of_mul_isUnit_left (h1 ▸ isUnit_one)
  have e2 : IsUnit (g2 k (1 + X 1 * C (z k ^ 2 - 1))) := isUnit_of_mul_isUnit_left (h2 ▸ u2)
  have e3 : IsUnit (g2 k (C (2 * z k + 1) * X 1 - 1)) := isUnit_of_mul_isUnit_left (h3 ▸ u3)
  have e4 : IsUnit (g2 k (C (z k + 2) * X 1 - 2)) := isUnit_of_mul_isUnit_left (h4 ▸ u4)
  simp only [fMu, map_mul]
  exact ((e1.mul e2).mul e3).mul e4

noncomputable def phi1 (k : Type) [CommRing k] [Algebra ℂ k] : Anu k →ₐ[k] Amu k :=
  IsLocalization.Away.liftAlgHom (fNu k) (g1_unit k)

noncomputable def phi2 (k : Type) [CommRing k] [Algebra ℂ k] : Amu k →ₐ[k] Anu k :=
  IsLocalization.Away.liftAlgHom (fMu k) (g2_unit k)

lemma phi1_in (k : Type) [CommRing k] [Algebra ℂ k] (p : MvPolynomial (Fin 2) k) :
    phi1 k (inNu k p) = g1 k p := by
  simp [phi1, inNu, IsLocalization.Away.liftAlgHom]

lemma phi2_in (k : Type) [CommRing k] [Algebra ℂ k] (p : MvPolynomial (Fin 2) k) :
    phi2 k (inMu k p) = g2 k p := by
  simp [phi2, inMu, IsLocalization.Away.liftAlgHom]

lemma phi2_tMu (k : Type) [CommRing k] [Algebra ℂ k] : phi2 k (tMu k) = inNu k (thetaNu k) := by
  have h := congrArg (phi2 k) (tMu_mul k)
  rw [map_mul, map_one, phi2_in] at h
  have h1 := (g2_facts k).1
  linear_combination (inNu k (thetaNu k)) * h - (phi2 k (tMu k)) * h1

lemma phi1_tNu (k : Type) [CommRing k] [Algebra ℂ k] : phi1 k (tNu k) = inMu k (thetaMu k) := by
  have h := congrArg (phi1 k) (tNu_mul k)
  rw [map_mul, map_one, phi1_in] at h
  have h1 := (g1_facts k).1
  linear_combination (inMu k (thetaMu k)) * h - (phi1 k (tNu k)) * h1

lemma comp21 (k : Type) [CommRing k] [Algebra ℂ k] : (phi2 k).comp (phi1 k) = AlgHom.id k (Anu k) := by
  apply Localization.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  have hz2 := congrArg (algebraMap k (Anu k)) (hz k)
  simp only [map_add, map_pow, map_one, map_zero] at hz2
  have hf := (g2_facts k).1
  have ht := tNu_mul k
  fin_cases i
  · simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change phi2 k (phi1 k (inNu k (X 0))) = inNu k (X 0)
    rw [phi1_in]
    simp only [g1, aeval_X, Matrix.cons_val_zero]
    rw [phi2_in]
    simp only [g2, map_mul, aeval_X, aeval_C, Matrix.cons_val_zero, inNu_C, map_pow] at hf ⊢
    linear_combination (algebraMap k (Anu k) (z k) ^ 3 * inNu k (X 0)) * hf
      + (inNu k (X 0) * (algebraMap k (Anu k) (z k) - 1)) * hz2
  · simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change phi2 k (phi1 k (inNu k (X 1))) = inNu k (X 1)
    rw [phi1_in]
    simp only [g1, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [map_mul, phi2_tMu, phi2_in]
    simp only [g2, map_mul, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, inNu_C,
      map_pow]
    linear_combination (algebraMap k (Anu k) (z k) ^ 3 * inNu k (X 1)) * ht
      + (inNu k (X 1) * (algebraMap k (Anu k) (z k) - 1)) * hz2

lemma comp12 (k : Type) [CommRing k] [Algebra ℂ k] : (phi1 k).comp (phi2 k) = AlgHom.id k (Amu k) := by
  apply Localization.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  have hz2 := congrArg (algebraMap k (Amu k)) (hz k)
  simp only [map_add, map_pow, map_one, map_zero] at hz2
  have hf := (g1_facts k).1
  have ht := tMu_mul k
  fin_cases i
  · simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change phi1 k (phi2 k (inMu k (X 0))) = inMu k (X 0)
    rw [phi2_in]
    simp only [g2, aeval_X, Matrix.cons_val_zero]
    rw [phi1_in]
    simp only [g1, map_mul, aeval_X, aeval_C, Matrix.cons_val_zero, inMu_C, map_pow] at hf ⊢
    linear_combination (algebraMap k (Amu k) (z k) ^ 3 * inMu k (X 0)) * hf
      + (inMu k (X 0) * (algebraMap k (Amu k) (z k) - 1)) * hz2
  · simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change phi1 k (phi2 k (inMu k (X 1))) = inMu k (X 1)
    rw [phi2_in]
    simp only [g2, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [map_mul, phi1_tNu, phi1_in]
    simp only [g1, map_mul, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, inMu_C,
      map_pow]
    linear_combination (algebraMap k (Amu k) (z k) ^ 3 * inMu k (X 1)) * ht
      + (inMu k (X 1) * (algebraMap k (Amu k) (z k) - 1)) * hz2

end OMA.P_arxiv_2610_20146

open OMA.P_arxiv_2610_20146 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_20146.main := by
  intro k _ _
  refine ⟨AlgEquiv.ofAlgHom (phi1 k) (phi2 k) (comp12 k) (comp21 k), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change phi1 k (inNu k (X 0)) = _
    rw [phi1_in]
    simp [g1]
  · change phi1 k (inNu k (X 1)) * _ = _
    rw [phi1_in]
    simp only [g1, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_assoc, tMu_mul, mul_one]
  · change phi1 k (inNu k (thetaNu k)) * _ = _
    rw [phi1_in]
    exact (g1_facts k).1
  · change phi2 k (inMu k (X 0)) = _
    rw [phi2_in]
    simp [g2]
  · change phi2 k (inMu k (X 1)) * _ = _
    rw [phi2_in]
    simp only [g2, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_assoc, tNu_mul, mul_one]
  · change phi2 k (inMu k (thetaMu k)) * _ = _
    rw [phi2_in]
    exact (g2_facts k).1
