import OMAStatements.S_arxiv_2610_20146

open MvPolynomial

private lemma zeta_cube : OMA.S_arxiv_2610_20146.ζ ^ 3 = 1 := by
  unfold OMA.S_arxiv_2610_20146.ζ
  rw [← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.exp_two_pi_mul_I

private lemma zeta_ne_one : OMA.S_arxiv_2610_20146.ζ ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  unfold OMA.S_arxiv_2610_20146.ζ at him
  have heq : (2 * ↑Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hsin] at him
  have hpos : 0 < Real.sqrt 3 / 2 := by positivity
  linarith

private lemma zeta_quad : OMA.S_arxiv_2610_20146.ζ ^ 2 + OMA.S_arxiv_2610_20146.ζ + 1 = 0 := by
  have hfac : (OMA.S_arxiv_2610_20146.ζ - 1) *
      (OMA.S_arxiv_2610_20146.ζ ^ 2 + OMA.S_arxiv_2610_20146.ζ + 1) = 0 := by
    linear_combination zeta_cube
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr zeta_ne_one)

private lemma z_cube (k : Type) [CommRing k] [Algebra ℂ k] :
    OMA.S_arxiv_2610_20146.z k ^ 3 = 1 := by
  unfold OMA.S_arxiv_2610_20146.z
  rw [← map_pow, zeta_cube, map_one]

private lemma z_quad (k : Type) [CommRing k] [Algebra ℂ k] :
    OMA.S_arxiv_2610_20146.z k ^ 2 + OMA.S_arxiv_2610_20146.z k + 1 = 0 := by
  unfold OMA.S_arxiv_2610_20146.z
  have h := congrArg (algebraMap ℂ k) zeta_quad
  simpa only [map_add, map_pow, map_one, map_zero] using h

private lemma isUnit_inMu_thetaMu (k : Type) [CommRing k] [Algebra ℂ k] :
    IsUnit (OMA.S_arxiv_2610_20146.inMu k (OMA.S_arxiv_2610_20146.thetaMu k)) := by
  have hf : IsUnit (OMA.S_arxiv_2610_20146.inMu k (OMA.S_arxiv_2610_20146.fMu k)) :=
    IsLocalization.Away.algebraMap_isUnit (OMA.S_arxiv_2610_20146.fMu k)
  unfold OMA.S_arxiv_2610_20146.fMu at hf
  simp only [map_mul] at hf
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hf))

private lemma isUnit_inNu_thetaNu (k : Type) [CommRing k] [Algebra ℂ k] :
    IsUnit (OMA.S_arxiv_2610_20146.inNu k (OMA.S_arxiv_2610_20146.thetaNu k)) := by
  have hf : IsUnit (OMA.S_arxiv_2610_20146.inNu k (OMA.S_arxiv_2610_20146.fNu k)) :=
    IsLocalization.Away.algebraMap_isUnit (OMA.S_arxiv_2610_20146.fNu k)
  unfold OMA.S_arxiv_2610_20146.fNu at hf
  simp only [map_mul] at hf
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hf))

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_20146.main := by
  intro k _ _
  let ζk : k := OMA.S_arxiv_2610_20146.z k
  have hζ3 : ζk ^ 3 = 1 := z_cube k
  have hζq : ζk ^ 2 + ζk + 1 = 0 := z_quad k
  let uM : (OMA.S_arxiv_2610_20146.Amu k)ˣ := (isUnit_inMu_thetaMu k).unit
  let uN : (OMA.S_arxiv_2610_20146.Anu k)ˣ := (isUnit_inNu_thetaNu k).unit
  have huM : (uM : OMA.S_arxiv_2610_20146.Amu k) =
      OMA.S_arxiv_2610_20146.inMu k (OMA.S_arxiv_2610_20146.thetaMu k) :=
    (isUnit_inMu_thetaMu k).unit_spec
  have huN : (uN : OMA.S_arxiv_2610_20146.Anu k) =
      OMA.S_arxiv_2610_20146.inNu k (OMA.S_arxiv_2610_20146.thetaNu k) :=
    (isUnit_inNu_thetaNu k).unit_spec
  let toMu0 : MvPolynomial (Fin 2) k →ₐ[k] OMA.S_arxiv_2610_20146.Amu k :=
    MvPolynomial.aeval ![
      OMA.S_arxiv_2610_20146.inMu k (C (ζk ^ 2) * X 0 * OMA.S_arxiv_2610_20146.thetaMu k),
      OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1) * (uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ)
    ]
  let toNu0 : MvPolynomial (Fin 2) k →ₐ[k] OMA.S_arxiv_2610_20146.Anu k :=
    MvPolynomial.aeval ![
      OMA.S_arxiv_2610_20146.inNu k (C ζk * X 0 * OMA.S_arxiv_2610_20146.thetaNu k),
      OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2) * X 1) * (uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ)
    ]
  have hM_X0 : toMu0 (X 0) =
      OMA.S_arxiv_2610_20146.inMu k (C (ζk ^ 2) * X 0 * OMA.S_arxiv_2610_20146.thetaMu k) := by
    simp [toMu0]
  have hM_X1 : toMu0 (X 1) =
      OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1) * (uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) := by
    simp [toMu0]
  have hN_X0 : toNu0 (X 0) =
      OMA.S_arxiv_2610_20146.inNu k (C ζk * X 0 * OMA.S_arxiv_2610_20146.thetaNu k) := by
    simp [toNu0]
  have hN_X1 : toNu0 (X 1) =
      OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2) * X 1) * (uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ) := by
    simp [toNu0]
  have hC_mu : ∀ c : k, toMu0 (C c) = OMA.S_arxiv_2610_20146.inMu k (C c) := fun c => by
    dsimp only [toMu0, OMA.S_arxiv_2610_20146.inMu]
    rw [MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hC_nu : ∀ c : k, toNu0 (C c) = OMA.S_arxiv_2610_20146.inNu k (C c) := fun c => by
    dsimp only [toNu0, OMA.S_arxiv_2610_20146.inNu]
    rw [MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hM_tN : toMu0 (OMA.S_arxiv_2610_20146.thetaNu k) * (uM : OMA.S_arxiv_2610_20146.Amu k) = 1 := by
    unfold OMA.S_arxiv_2610_20146.thetaNu
    rw [map_add, map_one, map_mul, hM_X1, hC_mu, add_mul, one_mul]
    have hmul : OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1) *
        (uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) * OMA.S_arxiv_2610_20146.inMu k (C (ζk ^ 2 - 1)) *
        (uM : OMA.S_arxiv_2610_20146.Amu k) =
        OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1 * C (ζk ^ 2 - 1)) := by
      have hc : ((uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) : OMA.S_arxiv_2610_20146.Amu k) *
          (uM : OMA.S_arxiv_2610_20146.Amu k) = 1 := Units.inv_mul uM
      calc OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1) *
            (uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) *
            OMA.S_arxiv_2610_20146.inMu k (C (ζk ^ 2 - 1)) *
            (uM : OMA.S_arxiv_2610_20146.Amu k)
          = (OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1) *
              OMA.S_arxiv_2610_20146.inMu k (C (ζk ^ 2 - 1))) *
            (((uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) : OMA.S_arxiv_2610_20146.Amu k) *
              (uM : OMA.S_arxiv_2610_20146.Amu k)) := by ring
        _ = OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1 * C (ζk ^ 2 - 1)) := by
            rw [hc, mul_one, ← map_mul]
    rw [hmul, huM, ← map_add]
    have hp : OMA.S_arxiv_2610_20146.thetaMu k + C ζk * X 1 * C (ζk ^ 2 - 1) = 1 := by
      unfold OMA.S_arxiv_2610_20146.thetaMu
      have hc : (C ζk : MvPolynomial (Fin 2) k) * C (ζk ^ 2 - 1) = C (1 - ζk) := by
        rw [← map_mul]; congr 1; linear_combination hζ3
      calc (1 : MvPolynomial (Fin 2) k) + X 1 * C (ζk - 1) + C ζk * X 1 * C (ζk ^ 2 - 1)
          = 1 + X 1 * (C (ζk - 1) + C ζk * C (ζk ^ 2 - 1)) := by ring
        _ = 1 + X 1 * (C (ζk - 1) + C (1 - ζk)) := by rw [hc]
        _ = 1 + X 1 * C ((ζk - 1) + (1 - ζk)) := by rw [← map_add]
        _ = 1 := by simp
    rw [hp, map_one]
  have hM_fNu : toMu0 (OMA.S_arxiv_2610_20146.fNu k) * (uM : OMA.S_arxiv_2610_20146.Amu k) ^ 5 =
      OMA.S_arxiv_2610_20146.inMu k (OMA.S_arxiv_2610_20146.fMu k) := by
    have h2 : toMu0 (1 + X 1 * C (ζk - 1)) * (uM : OMA.S_arxiv_2610_20146.Amu k) =
        OMA.S_arxiv_2610_20146.inMu k (1 + X 1 * C (ζk ^ 2 - 1)) := by
      rw [map_add, map_one, map_mul, hM_X1, hC_mu, add_mul, one_mul]
      have hc : ((uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) : OMA.S_arxiv_2610_20146.Amu k) *
          (uM : OMA.S_arxiv_2610_20146.Amu k) = 1 := Units.inv_mul uM
      have hmul : OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1) *
          (uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) * OMA.S_arxiv_2610_20146.inMu k (C (ζk - 1)) *
          (uM : OMA.S_arxiv_2610_20146.Amu k) =
          OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1 * C (ζk - 1)) := by
        calc _ = (OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1) *
              OMA.S_arxiv_2610_20146.inMu k (C (ζk - 1))) *
              (((uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) : OMA.S_arxiv_2610_20146.Amu k) *
              (uM : OMA.S_arxiv_2610_20146.Amu k)) := by ring
          _ = _ := by rw [hc, mul_one, ← map_mul]
      rw [hmul, huM, ← map_add]
      congr 1
      unfold OMA.S_arxiv_2610_20146.thetaMu
      have hcc : (C (ζk - 1) : MvPolynomial (Fin 2) k) + C ζk * C (ζk - 1) = C (ζk ^ 2 - 1) := by
        rw [← map_mul, ← map_add]; congr 1; ring
      calc (1 : MvPolynomial (Fin 2) k) + X 1 * C (ζk - 1) + C ζk * X 1 * C (ζk - 1)
          = 1 + X 1 * (C (ζk - 1) + C ζk * C (ζk - 1)) := by ring
        _ = 1 + X 1 * C (ζk ^ 2 - 1) := by rw [hcc]
    have h3 : toMu0 (C (3 : k) * X 1 - 1) * (uM : OMA.S_arxiv_2610_20146.Amu k) =
        OMA.S_arxiv_2610_20146.inMu k (C (2 * ζk + 1) * X 1 - 1) := by
      rw [map_sub, map_mul, map_one, hC_mu, hM_X1, sub_mul, one_mul]
      have hc : ((uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) : OMA.S_arxiv_2610_20146.Amu k) *
          (uM : OMA.S_arxiv_2610_20146.Amu k) = 1 := Units.inv_mul uM
      have hmul : OMA.S_arxiv_2610_20146.inMu k (C 3) *
          (OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1) * (uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ)) *
          (uM : OMA.S_arxiv_2610_20146.Amu k) =
          OMA.S_arxiv_2610_20146.inMu k (C 3 * (C ζk * X 1)) := by
        calc _ = (OMA.S_arxiv_2610_20146.inMu k (C 3) *
              OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1)) *
              (((uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) : OMA.S_arxiv_2610_20146.Amu k) *
              (uM : OMA.S_arxiv_2610_20146.Amu k)) := by ring
          _ = _ := by rw [hc, mul_one, ← map_mul]
      rw [hmul, huM, ← map_sub]
      congr 1
      unfold OMA.S_arxiv_2610_20146.thetaMu
      have hcc : (C (3 : k) : MvPolynomial (Fin 2) k) * C ζk - C (ζk - 1) = C (2 * ζk + 1) := by
        rw [← map_mul, ← map_sub]; congr 1; ring
      calc (C 3 : MvPolynomial (Fin 2) k) * (C ζk * X 1) - (1 + X 1 * C (ζk - 1))
          = (C 3 * C ζk - C (ζk - 1)) * X 1 - 1 := by ring
        _ = C (2 * ζk + 1) * X 1 - 1 := by rw [hcc]
    have h4 : toMu0 (C (3 : k) * X 1 - 2) * (uM : OMA.S_arxiv_2610_20146.Amu k) =
        OMA.S_arxiv_2610_20146.inMu k (C (ζk + 2) * X 1 - 2) := by
      rw [map_sub, map_mul, hC_mu, show toMu0 2 = 2 from map_ofNat toMu0 2, hM_X1, sub_mul]
      have hc : ((uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) : OMA.S_arxiv_2610_20146.Amu k) *
          (uM : OMA.S_arxiv_2610_20146.Amu k) = 1 := Units.inv_mul uM
      have hmul : OMA.S_arxiv_2610_20146.inMu k (C 3) *
          (OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1) * (uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ)) *
          (uM : OMA.S_arxiv_2610_20146.Amu k) =
          OMA.S_arxiv_2610_20146.inMu k (C 3 * (C ζk * X 1)) := by
        calc _ = (OMA.S_arxiv_2610_20146.inMu k (C 3) *
              OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1)) *
              (((uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) : OMA.S_arxiv_2610_20146.Amu k) *
              (uM : OMA.S_arxiv_2610_20146.Amu k)) := by ring
          _ = _ := by rw [hc, mul_one, ← map_mul]
      rw [hmul, huM, show (2 : OMA.S_arxiv_2610_20146.Amu k) * OMA.S_arxiv_2610_20146.inMu k (OMA.S_arxiv_2610_20146.thetaMu k) =
          OMA.S_arxiv_2610_20146.inMu k (2 * OMA.S_arxiv_2610_20146.thetaMu k) by
            rw [two_mul, two_mul]; exact (map_add (algebraMap (MvPolynomial (Fin 2) k) (OMA.S_arxiv_2610_20146.Amu k)) _ _).symm, ← map_sub]
      congr 1
      unfold OMA.S_arxiv_2610_20146.thetaMu
      have hcc : (C (3 : k) : MvPolynomial (Fin 2) k) * C ζk - 2 * C (ζk - 1) = C (ζk + 2) := by
        rw [← map_mul, show (2 : MvPolynomial (Fin 2) k) = C 2 from (map_ofNat C 2).symm, ← map_mul, ← map_sub]
        congr 1; ring
      calc (C 3 : MvPolynomial (Fin 2) k) * (C ζk * X 1) - 2 * (1 + X 1 * C (ζk - 1))
          = (C 3 * C ζk - 2 * C (ζk - 1)) * X 1 - 2 := by ring
        _ = C (ζk + 2) * X 1 - 2 := by rw [hcc]
    have hsplit : toMu0 (OMA.S_arxiv_2610_20146.fNu k) =
        toMu0 (OMA.S_arxiv_2610_20146.thetaNu k) * toMu0 (1 + X 1 * C (ζk - 1)) *
        toMu0 (C 3 * X 1 - 1) * toMu0 (C 3 * X 1 - 2) :=
      (toMu0.map_mul' _ _).trans <|
        (congrArg (· * _) (toMu0.map_mul' _ _)).trans <|
          congrArg (· * _ * _) (toMu0.map_mul' _ _)
    rw [hsplit]
    unfold OMA.S_arxiv_2610_20146.fMu
    simp only [OMA.S_arxiv_2610_20146.inMu, map_mul]
    calc toMu0 (OMA.S_arxiv_2610_20146.thetaNu k) * toMu0 (1 + X 1 * C (ζk - 1)) *
          toMu0 (C 3 * X 1 - 1) * toMu0 (C 3 * X 1 - 2) * (uM : OMA.S_arxiv_2610_20146.Amu k) ^ 5
        = (uM : OMA.S_arxiv_2610_20146.Amu k) *
          (toMu0 (OMA.S_arxiv_2610_20146.thetaNu k) * (uM : OMA.S_arxiv_2610_20146.Amu k)) *
          (toMu0 (1 + X 1 * C (ζk - 1)) * (uM : OMA.S_arxiv_2610_20146.Amu k)) *
          (toMu0 (C 3 * X 1 - 1) * (uM : OMA.S_arxiv_2610_20146.Amu k)) *
          (toMu0 (C 3 * X 1 - 2) * (uM : OMA.S_arxiv_2610_20146.Amu k)) := by ring
      _ = _ := by rw [hM_tN, h2, h3, h4, huM, mul_one]
  have hM_unit : IsUnit (toMu0 (OMA.S_arxiv_2610_20146.fNu k)) := by
    have hf : IsUnit (OMA.S_arxiv_2610_20146.inMu k (OMA.S_arxiv_2610_20146.fMu k)) :=
      IsLocalization.Away.algebraMap_isUnit (OMA.S_arxiv_2610_20146.fMu k)
    rw [← hM_fNu] at hf
    exact isUnit_of_mul_isUnit_left hf
  -- Now symmetric direction toNu0
  have hN_tM : toNu0 (OMA.S_arxiv_2610_20146.thetaMu k) * (uN : OMA.S_arxiv_2610_20146.Anu k) = 1 := by
    unfold OMA.S_arxiv_2610_20146.thetaMu
    rw [map_add, map_one, map_mul, hN_X1, hC_nu, add_mul, one_mul]
    have hc : ((uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ) : OMA.S_arxiv_2610_20146.Anu k) *
        (uN : OMA.S_arxiv_2610_20146.Anu k) = 1 := Units.inv_mul uN
    have hmul : OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2) * X 1) *
        (uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ) * OMA.S_arxiv_2610_20146.inNu k (C (ζk - 1)) *
        (uN : OMA.S_arxiv_2610_20146.Anu k) =
        OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2) * X 1 * C (ζk - 1)) := by
      calc _ = (OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2) * X 1) *
            OMA.S_arxiv_2610_20146.inNu k (C (ζk - 1))) *
            (((uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ) : OMA.S_arxiv_2610_20146.Anu k) *
            (uN : OMA.S_arxiv_2610_20146.Anu k)) := by ring
        _ = _ := by rw [hc, mul_one, ← map_mul]
    rw [hmul, huN, ← map_add]
    have hp : OMA.S_arxiv_2610_20146.thetaNu k + C (ζk ^ 2) * X 1 * C (ζk - 1) = 1 := by
      unfold OMA.S_arxiv_2610_20146.thetaNu
      have hcc : (C (ζk ^ 2 - 1) : MvPolynomial (Fin 2) k) + C (ζk ^ 2) * C (ζk - 1) = 0 := by
        rw [← map_mul, ← map_add, show (0 : MvPolynomial (Fin 2) k) = C 0 by simp]
        congr 1; linear_combination hζ3
      calc (1 : MvPolynomial (Fin 2) k) + X 1 * C (ζk ^ 2 - 1) + C (ζk ^ 2) * X 1 * C (ζk - 1)
          = 1 + X 1 * (C (ζk ^ 2 - 1) + C (ζk ^ 2) * C (ζk - 1)) := by ring
        _ = 1 := by rw [hcc, mul_zero, add_zero]
    rw [hp, map_one]
  have hN_fMu : toNu0 (OMA.S_arxiv_2610_20146.fMu k) * (uN : OMA.S_arxiv_2610_20146.Anu k) ^ 5 =
      OMA.S_arxiv_2610_20146.inNu k (OMA.S_arxiv_2610_20146.fNu k) := by
    have hc : ((uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ) : OMA.S_arxiv_2610_20146.Anu k) *
        (uN : OMA.S_arxiv_2610_20146.Anu k) = 1 := Units.inv_mul uN
    have h2 : toNu0 (1 + X 1 * C (ζk ^ 2 - 1)) * (uN : OMA.S_arxiv_2610_20146.Anu k) =
        OMA.S_arxiv_2610_20146.inNu k (1 + X 1 * C (ζk - 1)) := by
      rw [map_add, map_one, map_mul, hN_X1, hC_nu, add_mul, one_mul]
      have hmul : OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2) * X 1) *
          (uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ) * OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2 - 1)) *
          (uN : OMA.S_arxiv_2610_20146.Anu k) =
          OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2) * X 1 * C (ζk ^ 2 - 1)) := by
        calc _ = (OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2) * X 1) *
              OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2 - 1))) *
              (((uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ) : OMA.S_arxiv_2610_20146.Anu k) *
              (uN : OMA.S_arxiv_2610_20146.Anu k)) := by ring
          _ = _ := by rw [hc, mul_one, ← map_mul]
      rw [hmul, huN, ← map_add]
      congr 1
      unfold OMA.S_arxiv_2610_20146.thetaNu
      have hcc : (C (ζk ^ 2 - 1) : MvPolynomial (Fin 2) k) + C (ζk ^ 2) * C (ζk ^ 2 - 1) = C (ζk - 1) := by
        rw [← map_mul, ← map_add]; congr 1; linear_combination ζk * hζ3
      calc (1 : MvPolynomial (Fin 2) k) + X 1 * C (ζk ^ 2 - 1) + C (ζk ^ 2) * X 1 * C (ζk ^ 2 - 1)
          = 1 + X 1 * (C (ζk ^ 2 - 1) + C (ζk ^ 2) * C (ζk ^ 2 - 1)) := by ring
        _ = 1 + X 1 * C (ζk - 1) := by rw [hcc]
    have h3 : toNu0 (C (2 * ζk + 1) * X 1 - 1) * (uN : OMA.S_arxiv_2610_20146.Anu k) =
        OMA.S_arxiv_2610_20146.inNu k (C 3 * X 1 - 1) := by
      rw [map_sub, map_mul, map_one, hC_nu, hN_X1, sub_mul, one_mul]
      have hmul : OMA.S_arxiv_2610_20146.inNu k (C (2 * ζk + 1)) *
          (OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2) * X 1) * (uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ)) *
          (uN : OMA.S_arxiv_2610_20146.Anu k) =
          OMA.S_arxiv_2610_20146.inNu k (C (2 * ζk + 1) * (C (ζk ^ 2) * X 1)) := by
        calc _ = (OMA.S_arxiv_2610_20146.inNu k (C (2 * ζk + 1)) *
              OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2) * X 1)) *
              (((uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ) : OMA.S_arxiv_2610_20146.Anu k) *
              (uN : OMA.S_arxiv_2610_20146.Anu k)) := by ring
          _ = _ := by rw [hc, mul_one, ← map_mul]
      rw [hmul, huN, ← map_sub]
      congr 1
      unfold OMA.S_arxiv_2610_20146.thetaNu
      have hcc : (C (2 * ζk + 1) : MvPolynomial (Fin 2) k) * C (ζk ^ 2) - C (ζk ^ 2 - 1) = C 3 := by
        rw [← map_mul, ← map_sub]; congr 1; linear_combination 2 * hζ3
      calc (C (2 * ζk + 1) : MvPolynomial (Fin 2) k) * (C (ζk ^ 2) * X 1) - (1 + X 1 * C (ζk ^ 2 - 1))
          = (C (2 * ζk + 1) * C (ζk ^ 2) - C (ζk ^ 2 - 1)) * X 1 - 1 := by ring
        _ = C 3 * X 1 - 1 := by rw [hcc]
    have h4 : toNu0 (C (ζk + 2) * X 1 - 2) * (uN : OMA.S_arxiv_2610_20146.Anu k) =
        OMA.S_arxiv_2610_20146.inNu k (C 3 * X 1 - 2) := by
      rw [map_sub, map_mul, hC_nu, show toNu0 2 = 2 from map_ofNat toNu0 2, hN_X1, sub_mul]
      have hmul : OMA.S_arxiv_2610_20146.inNu k (C (ζk + 2)) *
          (OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2) * X 1) * (uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ)) *
          (uN : OMA.S_arxiv_2610_20146.Anu k) =
          OMA.S_arxiv_2610_20146.inNu k (C (ζk + 2) * (C (ζk ^ 2) * X 1)) := by
        calc _ = (OMA.S_arxiv_2610_20146.inNu k (C (ζk + 2)) *
              OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2) * X 1)) *
              (((uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ) : OMA.S_arxiv_2610_20146.Anu k) *
              (uN : OMA.S_arxiv_2610_20146.Anu k)) := by ring
          _ = _ := by rw [hc, mul_one, ← map_mul]
      rw [hmul, huN, show (2 : OMA.S_arxiv_2610_20146.Anu k) * OMA.S_arxiv_2610_20146.inNu k (OMA.S_arxiv_2610_20146.thetaNu k) =
          OMA.S_arxiv_2610_20146.inNu k (2 * OMA.S_arxiv_2610_20146.thetaNu k) by
            rw [two_mul, two_mul]; exact (map_add (algebraMap (MvPolynomial (Fin 2) k) (OMA.S_arxiv_2610_20146.Anu k)) _ _).symm, ← map_sub]
      congr 1
      unfold OMA.S_arxiv_2610_20146.thetaNu
      have hcc : (C (ζk + 2) : MvPolynomial (Fin 2) k) * C (ζk ^ 2) - 2 * C (ζk ^ 2 - 1) = C 3 := by
        rw [← map_mul, show (2 : MvPolynomial (Fin 2) k) = C 2 from (map_ofNat C 2).symm, ← map_mul, ← map_sub]
        congr 1; linear_combination hζ3
      calc (C (ζk + 2) : MvPolynomial (Fin 2) k) * (C (ζk ^ 2) * X 1) - 2 * (1 + X 1 * C (ζk ^ 2 - 1))
          = (C (ζk + 2) * C (ζk ^ 2) - 2 * C (ζk ^ 2 - 1)) * X 1 - 2 := by ring
        _ = C 3 * X 1 - 2 := by rw [hcc]
    have hsplit : toNu0 (OMA.S_arxiv_2610_20146.fMu k) =
        toNu0 (OMA.S_arxiv_2610_20146.thetaMu k) * toNu0 (1 + X 1 * C (ζk ^ 2 - 1)) *
        toNu0 (C (2 * ζk + 1) * X 1 - 1) * toNu0 (C (ζk + 2) * X 1 - 2) :=
      (toNu0.map_mul' _ _).trans <|
        (congrArg (· * _) (toNu0.map_mul' _ _)).trans <|
          congrArg (· * _ * _) (toNu0.map_mul' _ _)
    rw [hsplit]
    unfold OMA.S_arxiv_2610_20146.fNu
    simp only [OMA.S_arxiv_2610_20146.inNu, map_mul]
    calc toNu0 (OMA.S_arxiv_2610_20146.thetaMu k) * toNu0 (1 + X 1 * C (ζk ^ 2 - 1)) *
          toNu0 (C (2 * ζk + 1) * X 1 - 1) * toNu0 (C (ζk + 2) * X 1 - 2) *
          (uN : OMA.S_arxiv_2610_20146.Anu k) ^ 5
        = (uN : OMA.S_arxiv_2610_20146.Anu k) *
          (toNu0 (OMA.S_arxiv_2610_20146.thetaMu k) * (uN : OMA.S_arxiv_2610_20146.Anu k)) *
          (toNu0 (1 + X 1 * C (ζk ^ 2 - 1)) * (uN : OMA.S_arxiv_2610_20146.Anu k)) *
          (toNu0 (C (2 * ζk + 1) * X 1 - 1) * (uN : OMA.S_arxiv_2610_20146.Anu k)) *
          (toNu0 (C (ζk + 2) * X 1 - 2) * (uN : OMA.S_arxiv_2610_20146.Anu k)) := by ring
      _ = _ := by rw [hN_tM, h2, h3, h4, huN, mul_one]
  have hN_unit : IsUnit (toNu0 (OMA.S_arxiv_2610_20146.fMu k)) := by
    have hf : IsUnit (OMA.S_arxiv_2610_20146.inNu k (OMA.S_arxiv_2610_20146.fNu k)) :=
      IsLocalization.Away.algebraMap_isUnit (OMA.S_arxiv_2610_20146.fNu k)
    rw [← hN_fMu] at hf
    exact isUnit_of_mul_isUnit_left hf
  -- Lift to k-algebra homs on the localizations
  let φ_ring : OMA.S_arxiv_2610_20146.Anu k →+* OMA.S_arxiv_2610_20146.Amu k :=
    IsLocalization.Away.lift (OMA.S_arxiv_2610_20146.fNu k) hM_unit
  let ψ_ring : OMA.S_arxiv_2610_20146.Amu k →+* OMA.S_arxiv_2610_20146.Anu k :=
    IsLocalization.Away.lift (OMA.S_arxiv_2610_20146.fMu k) hN_unit
  let φ_alg : OMA.S_arxiv_2610_20146.Anu k →ₐ[k] OMA.S_arxiv_2610_20146.Amu k :=
    { φ_ring with
      commutes' := fun c => by
        change φ_ring (OMA.S_arxiv_2610_20146.inNu k (C c)) = OMA.S_arxiv_2610_20146.inMu k (C c)
        rw [IsLocalization.Away.lift_eq]; exact hC_mu c }
  let ψ_alg : OMA.S_arxiv_2610_20146.Amu k →ₐ[k] OMA.S_arxiv_2610_20146.Anu k :=
    { ψ_ring with
      commutes' := fun c => by
        change ψ_ring (OMA.S_arxiv_2610_20146.inMu k (C c)) = OMA.S_arxiv_2610_20146.inNu k (C c)
        rw [IsLocalization.Away.lift_eq]; exact hC_nu c }
  have hφ_in : ∀ p, φ_alg (OMA.S_arxiv_2610_20146.inNu k p) = toMu0 p := fun p =>
    IsLocalization.Away.lift_eq _ hM_unit p
  have hψ_in : ∀ p, ψ_alg (OMA.S_arxiv_2610_20146.inMu k p) = toNu0 p := fun p =>
    IsLocalization.Away.lift_eq _ hN_unit p
  have hψ_uM : ψ_alg (uM : OMA.S_arxiv_2610_20146.Amu k) = (uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ) := by
    have h1 : ψ_alg (uM : OMA.S_arxiv_2610_20146.Amu k) * (uN : OMA.S_arxiv_2610_20146.Anu k) = 1 := by
      rw [huM, hψ_in, hN_tM]
    have h2 := congrArg (· * ((uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ) : OMA.S_arxiv_2610_20146.Anu k)) h1
    simpa [mul_assoc] using h2
  have hψ_uMinv : ψ_alg ((uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) : OMA.S_arxiv_2610_20146.Amu k) =
      (uN : OMA.S_arxiv_2610_20146.Anu k) := by
    have h1 : ψ_alg (uM : OMA.S_arxiv_2610_20146.Amu k) *
        ψ_alg ((uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) : OMA.S_arxiv_2610_20146.Amu k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hψ_uM] at h1
    have h2 := congrArg ((uN : OMA.S_arxiv_2610_20146.Anu k) * ·) h1
    simpa [← mul_assoc] using h2
  have hφ_uN : φ_alg (uN : OMA.S_arxiv_2610_20146.Anu k) = (uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) := by
    have h1 : φ_alg (uN : OMA.S_arxiv_2610_20146.Anu k) * (uM : OMA.S_arxiv_2610_20146.Amu k) = 1 := by
      rw [huN, hφ_in, hM_tN]
    have h2 := congrArg (· * ((uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) : OMA.S_arxiv_2610_20146.Amu k)) h1
    simpa [mul_assoc] using h2
  have hφ_uNinv : φ_alg ((uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ) : OMA.S_arxiv_2610_20146.Anu k) =
      (uM : OMA.S_arxiv_2610_20146.Amu k) := by
    have h1 : φ_alg (uN : OMA.S_arxiv_2610_20146.Anu k) *
        φ_alg ((uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ) : OMA.S_arxiv_2610_20146.Anu k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hφ_uN] at h1
    have h2 := congrArg ((uM : OMA.S_arxiv_2610_20146.Amu k) * ·) h1
    simpa [← mul_assoc] using h2
  have hleft : ψ_alg.comp φ_alg = AlgHom.id k (OMA.S_arxiv_2610_20146.Anu k) := by
    have hring : (ψ_alg.comp φ_alg).toRingHom = RingHom.id (OMA.S_arxiv_2610_20146.Anu k) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (OMA.S_arxiv_2610_20146.fNu k))
      have halg : (ψ_alg.comp φ_alg).comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (OMA.S_arxiv_2610_20146.Anu k)) =
          IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (OMA.S_arxiv_2610_20146.Anu k) := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
          change ψ_alg (φ_alg (OMA.S_arxiv_2610_20146.inNu k (X 0))) = OMA.S_arxiv_2610_20146.inNu k (X 0)
          rw [hφ_in, hM_X0, hψ_in, map_mul, map_mul, hC_nu, hN_X0]
          have hmul : OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2)) *
              OMA.S_arxiv_2610_20146.inNu k (C ζk * X 0 * OMA.S_arxiv_2610_20146.thetaNu k) =
              OMA.S_arxiv_2610_20146.inNu k (X 0) * (uN : OMA.S_arxiv_2610_20146.Anu k) := by
            rw [huN, ← map_mul, ← map_mul]
            congr 1
            have hc : C (ζk ^ 2) * C ζk = (1 : MvPolynomial (Fin 2) k) := by
              rw [← map_mul, show ζk ^ 2 * ζk = 1 by linear_combination hζ3, map_one]
            calc C (ζk ^ 2) * (C ζk * X 0 * OMA.S_arxiv_2610_20146.thetaNu k)
                = (C (ζk ^ 2) * C ζk) * (X 0 * OMA.S_arxiv_2610_20146.thetaNu k) := by ring
              _ = X 0 * OMA.S_arxiv_2610_20146.thetaNu k := by rw [hc, one_mul]
          rw [hmul, mul_assoc, mul_comm (uN : OMA.S_arxiv_2610_20146.Anu k), hN_tM, mul_one]
        · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
          change ψ_alg (φ_alg (OMA.S_arxiv_2610_20146.inNu k (X 1))) = OMA.S_arxiv_2610_20146.inNu k (X 1)
          rw [hφ_in, hM_X1, map_mul, hψ_in, hψ_uMinv, map_mul, hC_nu, hN_X1]
          have hc : ((uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ) : OMA.S_arxiv_2610_20146.Anu k) *
              (uN : OMA.S_arxiv_2610_20146.Anu k) = 1 := Units.inv_mul uN
          calc OMA.S_arxiv_2610_20146.inNu k (C ζk) *
                (OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2) * X 1) * (uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ)) *
                (uN : OMA.S_arxiv_2610_20146.Anu k)
              = OMA.S_arxiv_2610_20146.inNu k (C ζk * (C (ζk ^ 2) * X 1)) *
                (((uN⁻¹ : (OMA.S_arxiv_2610_20146.Anu k)ˣ) : OMA.S_arxiv_2610_20146.Anu k) *
                (uN : OMA.S_arxiv_2610_20146.Anu k)) := by
                rw [show OMA.S_arxiv_2610_20146.inNu k (C ζk * (C (ζk ^ 2) * X 1)) =
                    OMA.S_arxiv_2610_20146.inNu k (C ζk) * OMA.S_arxiv_2610_20146.inNu k (C (ζk ^ 2) * X 1) from
                    map_mul (algebraMap (MvPolynomial (Fin 2) k) (OMA.S_arxiv_2610_20146.Anu k)) _ _]; ring
            _ = OMA.S_arxiv_2610_20146.inNu k (X 1) := by
                rw [hc, mul_one]
                congr 1
                have hzz : C ζk * C (ζk ^ 2) = (1 : MvPolynomial (Fin 2) k) := by
                  rw [← map_mul, show ζk * ζk ^ 2 = 1 by linear_combination hζ3, map_one]
                calc (C ζk : MvPolynomial (Fin 2) k) * (C (ζk ^ 2) * X 1) = (C ζk * C (ζk ^ 2)) * X 1 := by ring
                  _ = X 1 := by rw [hzz, one_mul]
      exact RingHom.ext fun p => AlgHom.congr_fun halg p
    exact AlgHom.ext fun x => RingHom.congr_fun hring x
  have hright : φ_alg.comp ψ_alg = AlgHom.id k (OMA.S_arxiv_2610_20146.Amu k) := by
    have hring : (φ_alg.comp ψ_alg).toRingHom = RingHom.id (OMA.S_arxiv_2610_20146.Amu k) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (OMA.S_arxiv_2610_20146.fMu k))
      have halg : (φ_alg.comp ψ_alg).comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (OMA.S_arxiv_2610_20146.Amu k)) =
          IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (OMA.S_arxiv_2610_20146.Amu k) := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
          change φ_alg (ψ_alg (OMA.S_arxiv_2610_20146.inMu k (X 0))) = OMA.S_arxiv_2610_20146.inMu k (X 0)
          rw [hψ_in, hN_X0, hφ_in, map_mul, map_mul, hC_mu, hM_X0]
          have hmul : OMA.S_arxiv_2610_20146.inMu k (C ζk) *
              OMA.S_arxiv_2610_20146.inMu k (C (ζk ^ 2) * X 0 * OMA.S_arxiv_2610_20146.thetaMu k) =
              OMA.S_arxiv_2610_20146.inMu k (X 0) * (uM : OMA.S_arxiv_2610_20146.Amu k) := by
            rw [huM, ← map_mul, ← map_mul]
            congr 1
            have hc : C ζk * C (ζk ^ 2) = (1 : MvPolynomial (Fin 2) k) := by
              rw [← map_mul, show ζk * ζk ^ 2 = 1 by linear_combination hζ3, map_one]
            calc C ζk * (C (ζk ^ 2) * X 0 * OMA.S_arxiv_2610_20146.thetaMu k)
                = (C ζk * C (ζk ^ 2)) * (X 0 * OMA.S_arxiv_2610_20146.thetaMu k) := by ring
              _ = X 0 * OMA.S_arxiv_2610_20146.thetaMu k := by rw [hc, one_mul]
          rw [hmul, mul_assoc, mul_comm (uM : OMA.S_arxiv_2610_20146.Amu k), hM_tN, mul_one]
        · simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
          change φ_alg (ψ_alg (OMA.S_arxiv_2610_20146.inMu k (X 1))) = OMA.S_arxiv_2610_20146.inMu k (X 1)
          rw [hψ_in, hN_X1, map_mul, hφ_in, hφ_uNinv, map_mul, hC_mu, hM_X1]
          have hc : ((uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) : OMA.S_arxiv_2610_20146.Amu k) *
              (uM : OMA.S_arxiv_2610_20146.Amu k) = 1 := Units.inv_mul uM
          calc OMA.S_arxiv_2610_20146.inMu k (C (ζk ^ 2)) *
                (OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1) * (uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ)) *
                (uM : OMA.S_arxiv_2610_20146.Amu k)
              = OMA.S_arxiv_2610_20146.inMu k (C (ζk ^ 2) * (C ζk * X 1)) *
                (((uM⁻¹ : (OMA.S_arxiv_2610_20146.Amu k)ˣ) : OMA.S_arxiv_2610_20146.Amu k) *
                (uM : OMA.S_arxiv_2610_20146.Amu k)) := by
                rw [show OMA.S_arxiv_2610_20146.inMu k (C (ζk ^ 2) * (C ζk * X 1)) =
                    OMA.S_arxiv_2610_20146.inMu k (C (ζk ^ 2)) * OMA.S_arxiv_2610_20146.inMu k (C ζk * X 1) from
                    map_mul (algebraMap (MvPolynomial (Fin 2) k) (OMA.S_arxiv_2610_20146.Amu k)) _ _]; ring
            _ = OMA.S_arxiv_2610_20146.inMu k (X 1) := by
                rw [hc, mul_one]
                congr 1
                have hzz : C (ζk ^ 2) * C ζk = (1 : MvPolynomial (Fin 2) k) := by
                  rw [← map_mul, show ζk ^ 2 * ζk = 1 by linear_combination hζ3, map_one]
                calc (C (ζk ^ 2) : MvPolynomial (Fin 2) k) * (C ζk * X 1) = (C (ζk ^ 2) * C ζk) * X 1 := by ring
                  _ = X 1 := by rw [hzz, one_mul]
      exact RingHom.ext fun p => AlgHom.congr_fun halg p
    exact AlgHom.ext fun x => RingHom.congr_fun hring x
  let e : OMA.S_arxiv_2610_20146.Anu k ≃ₐ[k] OMA.S_arxiv_2610_20146.Amu k :=
    AlgEquiv.ofAlgHom φ_alg ψ_alg hright hleft
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change φ_alg (OMA.S_arxiv_2610_20146.inNu k (X 0)) = _
    rw [hφ_in, hM_X0]
  · change φ_alg (OMA.S_arxiv_2610_20146.inNu k (X 1)) * OMA.S_arxiv_2610_20146.inMu k (OMA.S_arxiv_2610_20146.thetaMu k) = _
    rw [hφ_in, hM_X1, ← huM, mul_assoc, Units.inv_mul, mul_one]
  · change φ_alg (OMA.S_arxiv_2610_20146.inNu k (OMA.S_arxiv_2610_20146.thetaNu k)) * OMA.S_arxiv_2610_20146.inMu k (OMA.S_arxiv_2610_20146.thetaMu k) = 1
    rw [hφ_in, ← huM, hM_tN]
  · change ψ_alg (OMA.S_arxiv_2610_20146.inMu k (X 0)) = _
    rw [hψ_in, hN_X0]
  · change ψ_alg (OMA.S_arxiv_2610_20146.inMu k (X 1)) * OMA.S_arxiv_2610_20146.inNu k (OMA.S_arxiv_2610_20146.thetaNu k) = _
    rw [hψ_in, hN_X1, ← huN, mul_assoc, Units.inv_mul, mul_one]
  · change ψ_alg (OMA.S_arxiv_2610_20146.inMu k (OMA.S_arxiv_2610_20146.thetaMu k)) * OMA.S_arxiv_2610_20146.inNu k (OMA.S_arxiv_2610_20146.thetaNu k) = 1
    rw [hψ_in, ← huN, hN_tM]
