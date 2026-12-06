import OMAStatements.S_arxiv_2610_20146
import Mathlib

namespace H20146

open MvPolynomial OMA.S_arxiv_2610_20146

section
variable (k : Type) [CommRing k] [Algebra ℂ k]

lemma z3 : z k ^ 3 = 1 := by
  have h : IsPrimitiveRoot ζ 3 := by
    have := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    unfold ζ
    simpa using this
  unfold z
  rw [← map_pow, h.pow_eq_one, map_one]

lemma hCmu (r : k) : algebraMap k (Amu k) r = inMu k (C r) := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k) (Amu k), MvPolynomial.algebraMap_eq]

lemma hCnu (r : k) : algebraMap k (Anu k) r = inNu k (C r) := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k) (Anu k), MvPolynomial.algebraMap_eq]

lemma ZmuCube : (inMu k (C (z k))) ^ 3 = 1 := by
  rw [← map_pow, ← map_pow, z3, map_one, map_one]

lemma ZnuCube : (inNu k (C (z k))) ^ 3 = 1 := by
  rw [← map_pow, ← map_pow, z3, map_one, map_one]

lemma unitsMu : IsUnit (inMu k (thetaMu k)) ∧ IsUnit (inMu k (1 + X 1 * C (z k ^ 2 - 1))) ∧
    IsUnit (inMu k (C (2 * z k + 1) * X 1 - 1)) ∧ IsUnit (inMu k (C (z k + 2) * X 1 - 2)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Amu k) (fMu k)
  simp only [fMu, map_mul] at h
  exact ⟨isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)),
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)),
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h), isUnit_of_mul_isUnit_right h⟩

lemma unitsNu : IsUnit (inNu k (thetaNu k)) ∧ IsUnit (inNu k (1 + X 1 * C (z k - 1))) ∧
    IsUnit (inNu k (C 3 * X 1 - 1)) ∧ IsUnit (inNu k (C 3 * X 1 - 2)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Anu k) (fNu k)
  simp only [fNu, map_mul] at h
  exact ⟨isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)),
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)),
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h), isUnit_of_mul_isUnit_right h⟩

noncomputable abbrev Imu : Amu k := Ring.inverse (inMu k (thetaMu k))
noncomputable abbrev Inu : Anu k := Ring.inverse (inNu k (thetaNu k))

lemma hImu : inMu k (thetaMu k) * Imu k = 1 := Ring.mul_inverse_cancel _ (unitsMu k).1
lemma hInu : inNu k (thetaNu k) * Inu k = 1 := Ring.mul_inverse_cancel _ (unitsNu k).1

noncomputable abbrev gMu : MvPolynomial (Fin 2) k →ₐ[k] Amu k :=
  aeval ![inMu k (C (z k ^ 2) * X 0 * thetaMu k), inMu k (C (z k) * X 1) * Imu k]

noncomputable abbrev gNu : MvPolynomial (Fin 2) k →ₐ[k] Anu k :=
  aeval ![inNu k (C (z k) * X 0 * thetaNu k), inNu k (C (z k ^ 2) * X 1) * Inu k]

lemma gMuX0 : gMu k (X 0) = inMu k (C (z k ^ 2) * X 0 * thetaMu k) := by simp
lemma gMuX1 : gMu k (X 1) = inMu k (C (z k) * X 1) * Imu k := by simp
lemma gNuX0 : gNu k (X 0) = inNu k (C (z k) * X 0 * thetaNu k) := by simp
lemma gNuX1 : gNu k (X 1) = inNu k (C (z k ^ 2) * X 1) * Inu k := by simp
lemma gMuC (r : k) : gMu k (C r) = inMu k (C r) := by rw [aeval_C, hCmu]
lemma gNuC (r : k) : gNu k (C r) = inNu k (C r) := by rw [aeval_C, hCnu]

lemma gMu_facts :
    gMu k (thetaNu k) = Imu k ∧
    gMu k (1 + X 1 * C (z k - 1)) = Imu k * inMu k (1 + X 1 * C (z k ^ 2 - 1)) ∧
    gMu k (C 3 * X 1 - 1) = Imu k * inMu k (C (2 * z k + 1) * X 1 - 1) ∧
    gMu k (C 3 * X 1 - 2) = Imu k * inMu k (C (z k + 2) * X 1 - 2) := by
  have hZ := ZmuCube k
  have hI := hImu k
  simp only [thetaNu, thetaMu, map_add, map_sub, map_one, map_mul, map_pow, map_ofNat, gMuX1,
    gMuC] at hI ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (inMu k (X 1) * Imu k) * hZ - hI
  · linear_combination -hI
  · linear_combination hI
  · linear_combination 2 * hI

lemma gNu_facts :
    gNu k (thetaMu k) = Inu k ∧
    gNu k (1 + X 1 * C (z k ^ 2 - 1)) = Inu k * inNu k (1 + X 1 * C (z k - 1)) ∧
    gNu k (C (2 * z k + 1) * X 1 - 1) = Inu k * inNu k (C 3 * X 1 - 1) ∧
    gNu k (C (z k + 2) * X 1 - 2) = Inu k * inNu k (C 3 * X 1 - 2) := by
  have hZ := ZnuCube k
  have hI := hInu k
  simp only [thetaNu, thetaMu, map_add, map_sub, map_one, map_mul, map_pow, map_ofNat, gNuX1,
    gNuC] at hI ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (inNu k (X 1) * Inu k) * hZ - hI
  · linear_combination (inNu k (C (z k)) * inNu k (X 1) * Inu k) * hZ - hI
  · linear_combination (2 * inNu k (X 1) * Inu k) * hZ + hI
  · linear_combination (inNu k (X 1) * Inu k) * hZ + 2 * hI

end

end H20146

namespace H20146

open MvPolynomial OMA.S_arxiv_2610_20146

section
variable (k : Type) [CommRing k] [Algebra ℂ k]

lemma unitG1 : IsUnit (gMu k (fNu k)) := by
  obtain ⟨a1, a2, a3, a4⟩ := gMu_facts k
  obtain ⟨u1, u2, u3, u4⟩ := unitsMu k
  have uI : IsUnit (Imu k) := isUnit_ringInverse.2 u1
  simp only [fNu, map_mul, a1, a2, a3, a4]
  exact ((uI.mul (uI.mul u2)).mul (uI.mul u3)).mul (uI.mul u4)

lemma unitG2 : IsUnit (gNu k (fMu k)) := by
  obtain ⟨a1, a2, a3, a4⟩ := gNu_facts k
  obtain ⟨u1, u2, u3, u4⟩ := unitsNu k
  have uI : IsUnit (Inu k) := isUnit_ringInverse.2 u1
  simp only [fMu, map_mul, a1, a2, a3, a4]
  exact ((uI.mul (uI.mul u2)).mul (uI.mul u3)).mul (uI.mul u4)

noncomputable abbrev phi : Anu k →ₐ[k] Amu k := IsLocalization.Away.liftAlgHom (fNu k) (unitG1 k)
noncomputable abbrev psi : Amu k →ₐ[k] Anu k := IsLocalization.Away.liftAlgHom (fMu k) (unitG2 k)

lemma phi_eq (p : MvPolynomial (Fin 2) k) : phi k (inNu k p) = gMu k p := by
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl

lemma psi_eq (p : MvPolynomial (Fin 2) k) : psi k (inMu k p) = gNu k p := by
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl

lemma psi_I : psi k (Imu k) = inNu k (thetaNu k) := by
  have h1 : psi k (Imu k) * Inu k = 1 := by
    rw [← (gNu_facts k).1, ← psi_eq, ← map_mul, mul_comm, hImu, map_one]
  have h2 := hInu k
  linear_combination -(psi k (Imu k)) * h2 + inNu k (thetaNu k) * h1

lemma phi_I : phi k (Inu k) = inMu k (thetaMu k) := by
  have h1 : phi k (Inu k) * Imu k = 1 := by
    rw [← (gMu_facts k).1, ← phi_eq, ← map_mul, mul_comm, hInu, map_one]
  have h2 := hImu k
  linear_combination -(phi k (Inu k)) * h2 + inMu k (thetaMu k) * h1

lemma comp1 : ∀ x, psi k (phi k x) = x := by
  have : (psi k).toRingHom.comp (phi k).toRingHom = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (fNu k))
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
      rw [phi_eq, gMuC, psi_eq, gNuC]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
      rw [phi_eq]
      have hZ := ZnuCube k
      have hI := hInu k
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, gMuX0, psi_eq, map_mul, gNuC, gNuX0, (gNu_facts k).1]
        simp only [map_pow] 
        linear_combination (inNu k (X 0) * inNu k (thetaNu k) * Inu k) * hZ + inNu k (X 0) * hI
      · simp only [Fin.mk_one, Fin.isValue, gMuX1, map_mul, psi_eq, gNuC, gNuX1, psi_I, map_pow]
        linear_combination (inNu k (X 1) * inNu k (thetaNu k) * Inu k) * hZ + inNu k (X 1) * hI
  intro x
  exact congrArg (fun f => f x) this

lemma comp2 : ∀ x, phi k (psi k x) = x := by
  have : (phi k).toRingHom.comp (psi k).toRingHom = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (fMu k))
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
      rw [psi_eq, gNuC, phi_eq, gMuC]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.id_apply]
      rw [psi_eq]
      have hZ := ZmuCube k
      have hI := hImu k
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, gNuX0, phi_eq, map_mul, gMuC, gMuX0, (gMu_facts k).1]
        simp only [map_pow]
        linear_combination (inMu k (X 0) * inMu k (thetaMu k) * Imu k) * hZ + inMu k (X 0) * hI
      · simp only [Fin.mk_one, Fin.isValue, gNuX1, map_mul, phi_eq, gMuC, gMuX1, phi_I, map_pow]
        linear_combination (inMu k (X 1) * inMu k (thetaMu k) * Imu k) * hZ + inMu k (X 1) * hI
  intro x
  exact congrArg (fun f => f x) this

theorem X : ∀ (k : Type) [CommRing k] [Algebra ℂ k],
    ∃ φ : Anu k ≃ₐ[k] Amu k,
      φ (inNu k (X 0)) = inMu k (C (z k ^ 2) * X 0 * thetaMu k) ∧
      φ (inNu k (X 1)) * inMu k (thetaMu k) = inMu k (C (z k) * X 1) ∧
      φ (inNu k (thetaNu k)) * inMu k (thetaMu k) = 1 ∧
      φ.symm (inMu k (X 0)) = inNu k (C (z k) * X 0 * thetaNu k) ∧
      φ.symm (inMu k (X 1)) * inNu k (thetaNu k) = inNu k (C (z k ^ 2) * X 1) ∧
      φ.symm (inMu k (thetaMu k)) * inNu k (thetaNu k) = 1 := by
  intro k _ _
  refine ⟨AlgEquiv.ofAlgHom (phi k) (psi k) (AlgHom.ext (comp2 k)) (AlgHom.ext (comp1 k)), ?_⟩
  simp only [AlgEquiv.ofAlgHom_apply, AlgEquiv.ofAlgHom_symm_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [phi_eq, gMuX0]
  · rw [phi_eq, gMuX1, mul_assoc, mul_comm (Imu k), hImu, mul_one]
  · rw [phi_eq, (gMu_facts k).1, mul_comm, hImu]
  · rw [psi_eq, gNuX0]
  · rw [psi_eq, gNuX1, mul_assoc, mul_comm (Inu k), hInu, mul_one]
  · rw [psi_eq, (gNu_facts k).1, mul_comm, hInu]

end

end H20146

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_20146.main := H20146.X
