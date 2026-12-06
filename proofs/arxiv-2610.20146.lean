import OMAStatements.S_arxiv_2610_20146

open OMA.S_arxiv_2610_20146 MvPolynomial

private lemma zeta_cube : ζ ^ 3 = 1 := by
  rw [ζ, ← Complex.exp_nat_mul]
  have harg : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma z_cube (k : Type) [CommRing k] [Algebra ℂ k] : z k ^ 3 = 1 := by
  rw [z, ← map_pow, zeta_cube, map_one]

private noncomputable def thetaNuUnit (k : Type) [CommRing k] [Algebra ℂ k] : (Anu k)ˣ :=
  let hNu_unit : IsUnit (inNu k (fNu k)) :=
    IsLocalization.map_units (Anu k) ⟨fNu k, Submonoid.mem_powers (fNu k)⟩
  (by
    simp only [fNu, inNu, map_mul] at hNu_unit
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hNu_unit)) :
    IsUnit (inNu k (thetaNu k))).unit

private noncomputable def thetaMuUnit (k : Type) [CommRing k] [Algebra ℂ k] : (Amu k)ˣ :=
  let hMu_unit : IsUnit (inMu k (fMu k)) :=
    IsLocalization.map_units (Amu k) ⟨fMu k, Submonoid.mem_powers (fMu k)⟩
  (by
    simp only [fMu, inMu, map_mul] at hMu_unit
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hMu_unit)) :
    IsUnit (inMu k (thetaMu k))).unit

private lemma thetaNuUnit_coe (k : Type) [CommRing k] [Algebra ℂ k] :
    (thetaNuUnit k : Anu k) = inNu k (thetaNu k) :=
  IsUnit.unit_spec _

private lemma thetaMuUnit_coe (k : Type) [CommRing k] [Algebra ℂ k] :
    (thetaMuUnit k : Amu k) = inMu k (thetaMu k) :=
  IsUnit.unit_spec _

private noncomputable def gNu (k : Type) [CommRing k] [Algebra ℂ k] :
    MvPolynomial (Fin 2) k →ₐ[k] Amu k :=
  MvPolynomial.aeval ![inMu k (C (z k ^ 2) * X 0 * thetaMu k),
    inMu k (C (z k) * X 1) * ((thetaMuUnit k)⁻¹ : (Amu k)ˣ)]

private noncomputable def gMu (k : Type) [CommRing k] [Algebra ℂ k] :
    MvPolynomial (Fin 2) k →ₐ[k] Anu k :=
  MvPolynomial.aeval ![inNu k (C (z k) * X 0 * thetaNu k),
    inNu k (C (z k ^ 2) * X 1) * ((thetaNuUnit k)⁻¹ : (Anu k)ˣ)]

private lemma gNu_C (k : Type) [CommRing k] [Algebra ℂ k] (c : k) :
    gNu k (C c) = inMu k (C c) := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k) (Amu k) c]

private lemma gMu_C (k : Type) [CommRing k] [Algebra ℂ k] (c : k) :
    gMu k (C c) = inNu k (C c) := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k) (Anu k) c]

private lemma gNu_X0 (k : Type) [CommRing k] [Algebra ℂ k] :
    gNu k (X 0) = inMu k (C (z k ^ 2) * X 0 * thetaMu k) := by
  simp [gNu]

private lemma gNu_X1 (k : Type) [CommRing k] [Algebra ℂ k] :
    gNu k (X 1) = inMu k (C (z k) * X 1) * ((thetaMuUnit k)⁻¹ : (Amu k)ˣ) := by
  simp [gNu]

private lemma gMu_X0 (k : Type) [CommRing k] [Algebra ℂ k] :
    gMu k (X 0) = inNu k (C (z k) * X 0 * thetaNu k) := by
  simp [gMu]

private lemma gMu_X1 (k : Type) [CommRing k] [Algebra ℂ k] :
    gMu k (X 1) = inNu k (C (z k ^ 2) * X 1) * ((thetaNuUnit k)⁻¹ : (Anu k)ˣ) := by
  simp [gMu]

private lemma kill_unit_mid {R : Type*} [CommRing R] (u : Rˣ) (a b : R) :
    (a * (u⁻¹ : Rˣ) * b) * (u : R) = a * b := by
  calc
    (a * (u⁻¹ : Rˣ) * b) * (u : R) = a * ((u⁻¹ : Rˣ) * (u : R)) * b := by ring
    _ = a * b := by rw [Units.inv_mul, mul_one]

private lemma kill_unit_right {R : Type*} [CommRing R] (u : Rˣ) (a b : R) :
    (a * (b * (u⁻¹ : Rˣ))) * (u : R) = a * b := by
  calc
    (a * (b * (u⁻¹ : Rˣ))) * (u : R) = a * b * ((u⁻¹ : Rˣ) * (u : R)) := by ring
    _ = a * b := by rw [Units.inv_mul, mul_one]

private lemma gNu_thetaNu (k : Type) [CommRing k] [Algebra ℂ k] :
    gNu k (thetaNu k) * (thetaMuUnit k : Amu k) = 1 := by
  rw [thetaNu, map_add, map_one, map_mul, gNu_X1, gNu_C, add_mul, one_mul, kill_unit_mid]
  rw [thetaMuUnit_coe, ← map_mul, ← map_add, thetaMu]
  have h1 : (1 + X 1 * C (z k - 1) + C (z k) * X 1 * C (z k ^ 2 - 1) : MvPolynomial (Fin 2) k) =
      1 + X 1 * C (z k ^ 3 - 1) := by
    simp only [map_sub, map_one, map_pow]
    ring
  rw [h1, z_cube k, sub_self, map_zero, mul_zero, add_zero, map_one]

private lemma gNu_factor2 (k : Type) [CommRing k] [Algebra ℂ k] :
    gNu k (1 + X 1 * C (z k - 1)) * (thetaMuUnit k : Amu k) =
      inMu k (1 + X 1 * C (z k ^ 2 - 1)) := by
  rw [map_add, map_one, map_mul, gNu_X1, gNu_C, add_mul, one_mul, kill_unit_mid]
  rw [thetaMuUnit_coe, ← map_mul, ← map_add, thetaMu]
  refine congrArg (inMu k) ?_
  simp only [map_sub, map_one, map_pow]
  ring

private lemma gNu_factor3 (k : Type) [CommRing k] [Algebra ℂ k] :
    gNu k (C 3 * X 1 - 1) * (thetaMuUnit k : Amu k) =
      inMu k (C (2 * z k + 1) * X 1 - 1) := by
  rw [map_sub, map_mul, map_one, gNu_X1, gNu_C, sub_mul, one_mul, kill_unit_right]
  rw [thetaMuUnit_coe, ← map_mul, ← map_sub, thetaMu]
  refine congrArg (inMu k) ?_
  simp only [map_add, map_mul, map_sub, map_one, map_ofNat]
  ring

private lemma gNu_factor4 (k : Type) [CommRing k] [Algebra ℂ k] :
    gNu k (C 3 * X 1 - 2) * (thetaMuUnit k : Amu k) =
      inMu k (C (z k + 2) * X 1 - 2) := by
  rw [map_sub, map_mul, gNu_X1, gNu_C, map_ofNat (gNu k) 2, sub_mul, kill_unit_right]
  have h2Mu : inMu k 2 = (2 : Amu k) := map_ofNat (algebraMap (MvPolynomial (Fin 2) k) (Amu k)) 2
  rw [thetaMuUnit_coe, ← h2Mu]
  simp only [inMu, ← map_mul, ← map_sub]
  refine congrArg (inMu k) ?_
  rw [thetaMu]
  simp only [map_add, map_sub, map_one, map_ofNat]
  ring

private lemma gNu_fNu_unit (k : Type) [CommRing k] [Algebra ℂ k] :
    IsUnit (gNu k (fNu k)) := by
  have hMu_unit : IsUnit (inMu k (fMu k)) :=
    IsLocalization.map_units (Amu k) ⟨fMu k, Submonoid.mem_powers (fMu k)⟩
  have hprod : gNu k (fNu k) * (thetaMuUnit k : Amu k) ^ 5 = inMu k (fMu k) := by
    dsimp only [fNu, fMu]
    rw [map_mul, map_mul, map_mul]
    calc
      gNu k (thetaNu k) * gNu k (1 + X 1 * C (z k - 1)) * gNu k (C 3 * X 1 - 1) *
          gNu k (C 3 * X 1 - 2) * (thetaMuUnit k : Amu k) ^ 5
          = (thetaMuUnit k : Amu k) * (gNu k (thetaNu k) * (thetaMuUnit k : Amu k)) *
              (gNu k (1 + X 1 * C (z k - 1)) * (thetaMuUnit k : Amu k)) *
              (gNu k (C 3 * X 1 - 1) * (thetaMuUnit k : Amu k)) *
              (gNu k (C 3 * X 1 - 2) * (thetaMuUnit k : Amu k)) := by ring
      _ = (thetaMuUnit k : Amu k) * 1 * inMu k (1 + X 1 * C (z k ^ 2 - 1)) *
            inMu k (C (2 * z k + 1) * X 1 - 1) * inMu k (C (z k + 2) * X 1 - 2) := by
          rw [gNu_thetaNu, gNu_factor2, gNu_factor3, gNu_factor4]
      _ = inMu k (thetaMu k) * inMu k (1 + X 1 * C (z k ^ 2 - 1)) *
            inMu k (C (2 * z k + 1) * X 1 - 1) * inMu k (C (z k + 2) * X 1 - 2) := by
          rw [thetaMuUnit_coe, mul_one]
      _ = inMu k (thetaMu k * (1 + X 1 * C (z k ^ 2 - 1)) *
            (C (2 * z k + 1) * X 1 - 1) * (C (z k + 2) * X 1 - 2)) := by
          simp only [inMu, map_mul]
  exact isUnit_of_mul_isUnit_left (hprod ▸ hMu_unit)

private lemma gMu_thetaMu (k : Type) [CommRing k] [Algebra ℂ k] :
    gMu k (thetaMu k) * (thetaNuUnit k : Anu k) = 1 := by
  rw [thetaMu, map_add, map_one, map_mul, gMu_X1, gMu_C, add_mul, one_mul, kill_unit_mid]
  rw [thetaNuUnit_coe, ← map_mul, ← map_add, thetaNu]
  have h1 : (1 + X 1 * C (z k ^ 2 - 1) + C (z k ^ 2) * X 1 * C (z k - 1) : MvPolynomial (Fin 2) k) =
      1 + X 1 * C (z k ^ 3 - 1) := by
    simp only [map_sub, map_one, map_pow]
    ring
  rw [h1, z_cube k, sub_self, map_zero, mul_zero, add_zero, map_one]

private lemma gMu_factor2 (k : Type) [CommRing k] [Algebra ℂ k] :
    gMu k (1 + X 1 * C (z k ^ 2 - 1)) * (thetaNuUnit k : Anu k) =
      inNu k (1 + X 1 * C (z k - 1)) := by
  rw [map_add, map_one, map_mul, gMu_X1, gMu_C, add_mul, one_mul, kill_unit_mid]
  rw [thetaNuUnit_coe, ← map_mul, ← map_add, thetaNu]
  refine congrArg (inNu k) ?_
  have h1 : (1 + X 1 * C (z k ^ 2 - 1) + C (z k ^ 2) * X 1 * C (z k ^ 2 - 1) : MvPolynomial (Fin 2) k) =
      1 + X 1 * C (z k * z k ^ 3 - 1) := by
    simp only [map_sub, map_one, map_mul, map_pow]
    ring
  rw [h1, z_cube k, mul_one]

private lemma gMu_factor3 (k : Type) [CommRing k] [Algebra ℂ k] :
    gMu k (C (2 * z k + 1) * X 1 - 1) * (thetaNuUnit k : Anu k) =
      inNu k (C 3 * X 1 - 1) := by
  rw [map_sub, map_mul, map_one, gMu_X1, gMu_C, sub_mul, one_mul, kill_unit_right]
  rw [thetaNuUnit_coe, ← map_mul, ← map_sub, thetaNu]
  refine congrArg (inNu k) ?_
  have h1 : (C (2 * z k + 1) * (C (z k ^ 2) * X 1) - (1 + X 1 * C (z k ^ 2 - 1)) : MvPolynomial (Fin 2) k) =
      C (2 * z k ^ 3 + 1) * X 1 - 1 := by
    simp only [map_add, map_sub, map_mul, map_one, map_pow, map_ofNat]
    ring
  rw [h1, z_cube k]
  congr 1
  norm_num

private lemma gMu_factor4 (k : Type) [CommRing k] [Algebra ℂ k] :
    gMu k (C (z k + 2) * X 1 - 2) * (thetaNuUnit k : Anu k) =
      inNu k (C 3 * X 1 - 2) := by
  rw [map_sub, map_mul, gMu_X1, gMu_C, map_ofNat (gMu k) 2, sub_mul, kill_unit_right]
  have h2Nu : inNu k 2 = (2 : Anu k) := map_ofNat (algebraMap (MvPolynomial (Fin 2) k) (Anu k)) 2
  rw [thetaNuUnit_coe, ← h2Nu]
  simp only [inNu, ← map_mul, ← map_sub]
  refine congrArg (inNu k) ?_
  rw [thetaNu]
  have h1 : (C (z k + 2) * (C (z k ^ 2) * X 1) - 2 * (1 + X 1 * C (z k ^ 2 - 1)) : MvPolynomial (Fin 2) k) =
      C (z k ^ 3 + 2) * X 1 - 2 := by
    simp only [map_add, map_sub, map_one, map_pow, map_ofNat]
    ring
  rw [h1, z_cube k]
  congr 1
  norm_num

private lemma gMu_fMu_unit (k : Type) [CommRing k] [Algebra ℂ k] :
    IsUnit (gMu k (fMu k)) := by
  have hNu_unit : IsUnit (inNu k (fNu k)) :=
    IsLocalization.map_units (Anu k) ⟨fNu k, Submonoid.mem_powers (fNu k)⟩
  have hprod : gMu k (fMu k) * (thetaNuUnit k : Anu k) ^ 5 = inNu k (fNu k) := by
    dsimp only [fMu, fNu]
    rw [map_mul, map_mul, map_mul]
    calc
      gMu k (thetaMu k) * gMu k (1 + X 1 * C (z k ^ 2 - 1)) * gMu k (C (2 * z k + 1) * X 1 - 1) *
          gMu k (C (z k + 2) * X 1 - 2) * (thetaNuUnit k : Anu k) ^ 5
          = (thetaNuUnit k : Anu k) * (gMu k (thetaMu k) * (thetaNuUnit k : Anu k)) *
              (gMu k (1 + X 1 * C (z k ^ 2 - 1)) * (thetaNuUnit k : Anu k)) *
              (gMu k (C (2 * z k + 1) * X 1 - 1) * (thetaNuUnit k : Anu k)) *
              (gMu k (C (z k + 2) * X 1 - 2) * (thetaNuUnit k : Anu k)) := by ring
      _ = (thetaNuUnit k : Anu k) * 1 * inNu k (1 + X 1 * C (z k - 1)) *
            inNu k (C 3 * X 1 - 1) * inNu k (C 3 * X 1 - 2) := by
          rw [gMu_thetaMu, gMu_factor2, gMu_factor3, gMu_factor4]
      _ = inNu k (thetaNu k) * inNu k (1 + X 1 * C (z k - 1)) *
            inNu k (C 3 * X 1 - 1) * inNu k (C 3 * X 1 - 2) := by
          rw [thetaNuUnit_coe, mul_one]
      _ = inNu k (thetaNu k * (1 + X 1 * C (z k - 1)) *
            (C 3 * X 1 - 1) * (C 3 * X 1 - 2)) := by
          simp only [inNu, map_mul]
  exact isUnit_of_mul_isUnit_left (hprod ▸ hNu_unit)

private noncomputable def phiHom (k : Type) [CommRing k] [Algebra ℂ k] : Anu k →ₐ[k] Amu k :=
  { toRingHom := IsLocalization.Away.lift (fNu k) (gNu_fNu_unit k)
    commutes' := fun c => by
      change (IsLocalization.Away.lift (fNu k) (gNu_fNu_unit k)) (inNu k (C c)) = algebraMap k (Amu k) c
      rw [IsLocalization.Away.lift_eq]
      exact (gNu k).commutes c }

private noncomputable def psiHom (k : Type) [CommRing k] [Algebra ℂ k] : Amu k →ₐ[k] Anu k :=
  { toRingHom := IsLocalization.Away.lift (fMu k) (gMu_fMu_unit k)
    commutes' := fun c => by
      change (IsLocalization.Away.lift (fMu k) (gMu_fMu_unit k)) (inMu k (C c)) = algebraMap k (Anu k) c
      rw [IsLocalization.Away.lift_eq]
      exact (gMu k).commutes c }

private lemma phiHom_map (k : Type) [CommRing k] [Algebra ℂ k] (p : MvPolynomial (Fin 2) k) :
    phiHom k (inNu k p) = gNu k p :=
  IsLocalization.Away.lift_eq (fNu k) (gNu_fNu_unit k) p

private lemma psiHom_map (k : Type) [CommRing k] [Algebra ℂ k] (q : MvPolynomial (Fin 2) k) :
    psiHom k (inMu k q) = gMu k q :=
  IsLocalization.Away.lift_eq (fMu k) (gMu_fMu_unit k) q

private lemma phiHom_tNu (k : Type) [CommRing k] [Algebra ℂ k] :
    phiHom k (inNu k (thetaNu k)) = ((thetaMuUnit k)⁻¹ : (Amu k)ˣ) := by
  calc
    phiHom k (inNu k (thetaNu k))
        = phiHom k (inNu k (thetaNu k)) * ((thetaMuUnit k : Amu k) * ((thetaMuUnit k)⁻¹ : (Amu k)ˣ)) := by simp
    _ = (phiHom k (inNu k (thetaNu k)) * (thetaMuUnit k : Amu k)) * ((thetaMuUnit k)⁻¹ : (Amu k)ˣ) := by ring
    _ = 1 * ((thetaMuUnit k)⁻¹ : (Amu k)ˣ) := by rw [phiHom_map, gNu_thetaNu]
    _ = ((thetaMuUnit k)⁻¹ : (Amu k)ˣ) := one_mul _

private lemma psiHom_tMu (k : Type) [CommRing k] [Algebra ℂ k] :
    psiHom k (inMu k (thetaMu k)) = ((thetaNuUnit k)⁻¹ : (Anu k)ˣ) := by
  calc
    psiHom k (inMu k (thetaMu k))
        = psiHom k (inMu k (thetaMu k)) * ((thetaNuUnit k : Anu k) * ((thetaNuUnit k)⁻¹ : (Anu k)ˣ)) := by simp
    _ = (psiHom k (inMu k (thetaMu k)) * (thetaNuUnit k : Anu k)) * ((thetaNuUnit k)⁻¹ : (Anu k)ˣ) := by ring
    _ = 1 * ((thetaNuUnit k)⁻¹ : (Anu k)ˣ) := by rw [psiHom_map, gMu_thetaMu]
    _ = ((thetaNuUnit k)⁻¹ : (Anu k)ˣ) := one_mul _

private lemma psiHom_uMu_inv (k : Type) [CommRing k] [Algebra ℂ k] :
    psiHom k ((thetaMuUnit k)⁻¹ : (Amu k)ˣ) = (thetaNuUnit k : Anu k) := by
  calc
    psiHom k ((thetaMuUnit k)⁻¹ : (Amu k)ˣ)
        = psiHom k ((thetaMuUnit k)⁻¹ : (Amu k)ˣ) *
            (psiHom k (thetaMuUnit k : Amu k) * (thetaNuUnit k : Anu k)) := by
            rw [thetaMuUnit_coe, psiHom_tMu, Units.inv_mul, mul_one]
    _ = psiHom k (((thetaMuUnit k)⁻¹ : (Amu k)ˣ) * (thetaMuUnit k : Amu k)) * (thetaNuUnit k : Anu k) := by
            rw [← mul_assoc, ← map_mul]
    _ = (thetaNuUnit k : Anu k) := by rw [Units.inv_mul, map_one, one_mul]

private lemma phiHom_uNu_inv (k : Type) [CommRing k] [Algebra ℂ k] :
    phiHom k ((thetaNuUnit k)⁻¹ : (Anu k)ˣ) = (thetaMuUnit k : Amu k) := by
  calc
    phiHom k ((thetaNuUnit k)⁻¹ : (Anu k)ˣ)
        = phiHom k ((thetaNuUnit k)⁻¹ : (Anu k)ˣ) *
            (phiHom k (thetaNuUnit k : Anu k) * (thetaMuUnit k : Amu k)) := by
            rw [thetaNuUnit_coe, phiHom_tNu, Units.inv_mul, mul_one]
    _ = phiHom k (((thetaNuUnit k)⁻¹ : (Anu k)ˣ) * (thetaNuUnit k : Anu k)) * (thetaMuUnit k : Amu k) := by
            rw [← mul_assoc, ← map_mul]
    _ = (thetaMuUnit k : Amu k) := by rw [Units.inv_mul, map_one, one_mul]

private lemma poly_cube_X {k : Type} [CommRing k] {a : k} (ha : a ^ 3 = 1) (j : Fin 2) :
    C (a ^ 2) * (C a * X j) = (X j : MvPolynomial (Fin 2) k) := by
  have h1 : C (a ^ 2) * (C a * X j) = C (a ^ 3) * X j := by
    simp only [map_pow]
    ring
  rw [h1, ha, map_one, one_mul]

private lemma poly_cube_X' {k : Type} [CommRing k] {a : k} (ha : a ^ 3 = 1) (j : Fin 2) :
    C a * (C (a ^ 2) * X j) = (X j : MvPolynomial (Fin 2) k) := by
  have h1 : C a * (C (a ^ 2) * X j) = C (a ^ 3) * X j := by
    simp only [map_pow]
    ring
  rw [h1, ha, map_one, one_mul]

private lemma psi_comp_phi (k : Type) [CommRing k] [Algebra ℂ k] :
    (psiHom k).comp (phiHom k) = AlgHom.id k (Anu k) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (fNu k))
  ext i
  fin_cases i
  · change psiHom k (phiHom k (inNu k (X 0))) = inNu k (X 0)
    rw [phiHom_map, gNu_X0]
    simp only [inMu, map_mul]
    rw [psiHom_map, psiHom_map, gMu_C, gMu_X0, psiHom_tMu]
    simp only [inNu, map_mul]
    have huNu' : algebraMap (MvPolynomial (Fin 2) k) (Anu k) (thetaNu k) = (thetaNuUnit k : Anu k) :=
      (thetaNuUnit_coe k).symm
    rw [huNu']
    calc
      inNu k (C (z k ^ 2)) * (inNu k (C (z k)) * inNu k (X 0) * (thetaNuUnit k : Anu k)) *
          ((thetaNuUnit k)⁻¹ : (Anu k)ˣ)
          = inNu k (C (z k ^ 2)) * (inNu k (C (z k)) * inNu k (X 0)) *
              ((thetaNuUnit k : Anu k) * ((thetaNuUnit k)⁻¹ : (Anu k)ˣ)) := by ring
      _ = inNu k (C (z k ^ 2) * (C (z k) * X 0)) := by
            rw [Units.mul_inv, mul_one]
            simp only [inNu, ← map_mul]
      _ = inNu k (X 0) := congrArg (inNu k) (poly_cube_X (z_cube k) 0)
  · change psiHom k (phiHom k (inNu k (X 1))) = inNu k (X 1)
    rw [phiHom_map, gNu_X1]
    simp only [inMu, map_mul]
    rw [psiHom_map, psiHom_map, gMu_C, gMu_X1, psiHom_uMu_inv]
    simp only [inNu, map_mul]
    calc
      inNu k (C (z k)) * (inNu k (C (z k ^ 2)) * inNu k (X 1) * ((thetaNuUnit k)⁻¹ : (Anu k)ˣ)) *
          (thetaNuUnit k : Anu k)
          = inNu k (C (z k)) * (inNu k (C (z k ^ 2)) * inNu k (X 1)) *
              (((thetaNuUnit k)⁻¹ : (Anu k)ˣ) * (thetaNuUnit k : Anu k)) := by ring
      _ = inNu k (C (z k) * (C (z k ^ 2) * X 1)) := by
            rw [Units.inv_mul, mul_one]
            simp only [inNu, ← map_mul]
      _ = inNu k (X 1) := congrArg (inNu k) (poly_cube_X' (z_cube k) 1)

private lemma phi_comp_psi (k : Type) [CommRing k] [Algebra ℂ k] :
    (phiHom k).comp (psiHom k) = AlgHom.id k (Amu k) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (fMu k))
  ext i
  fin_cases i
  · change phiHom k (psiHom k (inMu k (X 0))) = inMu k (X 0)
    rw [psiHom_map, gMu_X0]
    simp only [inNu, map_mul]
    rw [phiHom_map, phiHom_map, gNu_C, gNu_X0, phiHom_tNu]
    simp only [inMu, map_mul]
    have huMu' : algebraMap (MvPolynomial (Fin 2) k) (Amu k) (thetaMu k) = (thetaMuUnit k : Amu k) :=
      (thetaMuUnit_coe k).symm
    rw [huMu']
    calc
      inMu k (C (z k)) * (inMu k (C (z k ^ 2)) * inMu k (X 0) * (thetaMuUnit k : Amu k)) *
          ((thetaMuUnit k)⁻¹ : (Amu k)ˣ)
          = inMu k (C (z k)) * (inMu k (C (z k ^ 2)) * inMu k (X 0)) *
              ((thetaMuUnit k : Amu k) * ((thetaMuUnit k)⁻¹ : (Amu k)ˣ)) := by ring
      _ = inMu k (C (z k) * (C (z k ^ 2) * X 0)) := by
            rw [Units.mul_inv, mul_one]
            simp only [inMu, ← map_mul]
      _ = inMu k (X 0) := congrArg (inMu k) (poly_cube_X' (z_cube k) 0)
  · change phiHom k (psiHom k (inMu k (X 1))) = inMu k (X 1)
    rw [psiHom_map, gMu_X1]
    simp only [inNu, map_mul]
    rw [phiHom_map, phiHom_map, gNu_C, gNu_X1, phiHom_uNu_inv]
    simp only [inMu, map_mul]
    calc
      inMu k (C (z k ^ 2)) * (inMu k (C (z k)) * inMu k (X 1) * ((thetaMuUnit k)⁻¹ : (Amu k)ˣ)) *
          (thetaMuUnit k : Amu k)
          = inMu k (C (z k ^ 2)) * (inMu k (C (z k)) * inMu k (X 1)) *
              (((thetaMuUnit k)⁻¹ : (Amu k)ˣ) * (thetaMuUnit k : Amu k)) := by ring
      _ = inMu k (C (z k ^ 2) * (C (z k) * X 1)) := by
            rw [Units.inv_mul, mul_one]
            simp only [inMu, ← map_mul]
      _ = inMu k (X 1) := congrArg (inMu k) (poly_cube_X (z_cube k) 1)

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_20146.main := by
  intro k _ _
  let φ : Anu k ≃ₐ[k] Amu k :=
    AlgEquiv.ofAlgHom (phiHom k) (psiHom k) (phi_comp_psi k) (psi_comp_phi k)
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change phiHom k (inNu k (X 0)) = _
    rw [phiHom_map, gNu_X0]
  · change phiHom k (inNu k (X 1)) * inMu k (thetaMu k) = _
    rw [phiHom_map, gNu_X1, ← thetaMuUnit_coe k, mul_assoc, Units.inv_mul, mul_one]
  · change phiHom k (inNu k (thetaNu k)) * inMu k (thetaMu k) = 1
    rw [phiHom_tNu, ← thetaMuUnit_coe k, Units.inv_mul]
  · change psiHom k (inMu k (X 0)) = _
    rw [psiHom_map, gMu_X0]
  · change psiHom k (inMu k (X 1)) * inNu k (thetaNu k) = _
    rw [psiHom_map, gMu_X1, ← thetaNuUnit_coe k, mul_assoc, Units.inv_mul, mul_one]
  · change psiHom k (inMu k (thetaMu k)) * inNu k (thetaNu k) = 1
    rw [psiHom_tMu, ← thetaNuUnit_coe k, Units.inv_mul]
