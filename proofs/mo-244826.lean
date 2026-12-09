import OMAStatements.S_mo_244826

namespace Disproof244826

noncomputable section

open scoped TensorProduct LaurentPolynomial IntermediateField
open OMA.S_mo_244826

private instance instPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev E3 := LocalField 3
private abbrev Es3 := SepClos 3
private abbrev G3 := AbsGal 3
private abbrev OE3 := PowerSeries (ZMod 3)

/-! ### Section 1: The Noetherian `𝔽_3`-algebra `R = 𝔽_3[X, Y] / (X² + Y² - 1)` -/

private def circleIdeal : Ideal (MvPolynomial (Fin 2) (ZMod 3)) :=
  Ideal.span {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1}

private def CircleRing : Type := MvPolynomial (Fin 2) (ZMod 3) ⧸ circleIdeal

private instance instCommRingCR : CommRing CircleRing := Ideal.Quotient.commRing circleIdeal
private instance instAlgCR : Algebra (ZMod 3) CircleRing := Ideal.Quotient.algebra (ZMod 3)

private def mkCR : MvPolynomial (Fin 2) (ZMod 3) →ₐ[ZMod 3] CircleRing :=
  Ideal.Quotient.mkₐ (ZMod 3) circleIdeal

private lemma mkCR_surjective : Function.Surjective mkCR := Ideal.Quotient.mk_surjective

private def crX : CircleRing := mkCR (MvPolynomial.X 0)
private def crY : CircleRing := mkCR (MvPolynomial.X 1)

private lemma crX_sq_add_crY_sq : crX ^ 2 + crY ^ 2 = 1 := by
  have hmem : MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X (1 : Fin 2) ^ 2 - 1 ∈ circleIdeal :=
    Ideal.subset_span (Set.mem_singleton _)
  have hzero : mkCR (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  have h1 : crX ^ 2 + crY ^ 2 - 1 = 0 := by
    simpa [crX, crY, map_sub, map_add, map_pow, map_one] using hzero
  exact sub_eq_zero.mp h1

private instance instNoethCR : IsNoetherianRing CircleRing :=
  isNoetherianRing_of_surjective _ _ (Ideal.Quotient.mk circleIdeal) Ideal.Quotient.mk_surjective

/-! ### Section 2: Characteristic 3 helpers, `α² = -1`, and `σ(α) = -α` -/

private lemma three_eq_zero_E3 : (3 : E3) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 3) E3) 3, show (3 : ZMod 3) = 0 by decide, map_zero]

private lemma three_eq_zero_OE3 : (3 : OE3) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 3) OE3) 3, show (3 : ZMod 3) = 0 by decide, map_zero]

private lemma sub_cube_char3 {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (a b : A) :
    (a - b) ^ 3 = a ^ 3 - b ^ 3 := by
  have h : (a - b) ^ 3 = a ^ 3 - b ^ 3 + 3 * (a * b ^ 2 - a ^ 2 * b) := by ring
  rw [h, h3, zero_mul, add_zero]

private lemma sub_pow_three_pow_char3 {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (a b : A) :
    ∀ k : ℕ, (a - b) ^ (3 ^ k) = a ^ (3 ^ k) - b ^ (3 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_mul, sub_pow_three_pow_char3 h3 a b k, sub_cube_char3 h3,
      ← pow_mul, ← pow_mul]

private lemma no_sqrt_neg_one_E3 (f : E3) : f ^ 2 ≠ -1 := by
  intro hf
  have hlc : (f * f).leadingCoeff = (-1 : E3).leadingCoeff := by
    rw [← sq, hf]
  rw [HahnSeries.leadingCoeff_mul] at hlc
  have hneg1 : (-1 : E3).leadingCoeff = (-1 : ZMod 3) := by
    rw [HahnSeries.leadingCoeff_neg, HahnSeries.leadingCoeff_one]
  rw [hneg1] at hlc
  have hcheck : ∀ z : ZMod 3, z * z ≠ -1 := by decide
  exact hcheck f.leadingCoeff hlc

private lemma exists_alpha_and_sigma :
    ∃ (α : Es3) (σ : G3), α ^ 2 = -1 ∧ σ α = -α := by
  let P : Polynomial E3 := Polynomial.X ^ 2 + 1
  have hsep : P.Separable := by
    rw [Polynomial.Separable]
    have hderiv : Polynomial.derivative P = Polynomial.C (2 : E3) * Polynomial.X := by
      simp [P, Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_one]
    rw [hderiv]
    refine ⟨1, Polynomial.X, ?_⟩
    have h2 : (2 : E3) + 1 = 0 := by
      have : (2 : E3) + 1 = (3 : E3) := by norm_num
      rw [this, three_eq_zero_E3]
    calc 1 * P + Polynomial.X * (Polynomial.C 2 * Polynomial.X)
        = Polynomial.C (2 + 1 : E3) * Polynomial.X ^ 2 + 1 := by
          simp only [P, map_add, map_one]; ring
      _ = 1 := by rw [h2, map_zero, zero_mul, zero_add]
  have hsep_Es : (P.map (algebraMap E3 Es3)).Separable := hsep.map
  have hsplits : (P.map (algebraMap E3 Es3)).Splits :=
    IsSepClosed.splits_of_separable _ hsep_Es
  have hP_deg : P.natDegree = 2 := by
    dsimp [P]
    rw [show (1 : Polynomial E3) = Polynomial.C 1 from rfl,
      Polynomial.natDegree_X_pow_add_C]
  have hdeg : (P.map (algebraMap E3 Es3)).natDegree = 2 := by
    rw [Polynomial.natDegree_map, hP_deg]
  have hdeg_ne : (P.map (algebraMap E3 Es3)).degree ≠ 0 := by
    intro hd0
    have hnd0 : (P.map (algebraMap E3 Es3)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0)
    omega
  obtain ⟨α, hα⟩ := Polynomial.Splits.exists_eval_eq_zero hsplits hdeg_ne
  have hα_sq : α ^ 2 = -1 := by
    simp only [P, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hα
    exact eq_neg_of_add_eq_zero_left hα
  have hP_monic : P.Monic := by
    dsimp [P]
    exact Polynomial.monic_X_pow_add_C 1 (by decide : 2 ≠ 0)
  have hP_irred : Irreducible P := by
    refine ⟨?_, ?_⟩
    · intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hP_monic.ne_zero hab
      have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hP_monic.ne_zero hab
      have hsum : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hP_deg]
      have hroot : ∀ q : Polynomial E3, q.natDegree = 1 → q ∣ P → False := by
        intro q hq1 hdvd
        obtain ⟨r, hr⟩ := hdvd
        have hqeq := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hq1)
        have hlc0 : q.coeff 1 ≠ 0 := by
          rw [← hq1]; exact Polynomial.leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hq1)
        let x0 : E3 := -(q.coeff 0) / (q.coeff 1)
        have hqx0 : q.eval x0 = 0 := by
          rw [hqeq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            x0]
          field_simp [hlc0]
          ring
        have hPx0 : P.eval x0 = 0 := by
          rw [hr, Polynomial.eval_mul, hqx0, zero_mul]
        simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] at hPx0
        exact no_sqrt_neg_one_E3 x0 (eq_neg_of_add_eq_zero_left hPx0)
      by_cases ha1 : a.natDegree = 0
      · left
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree ha0, ha1]; rfl)
      · by_cases hb1 : b.natDegree = 0
        · right
          exact Polynomial.isUnit_iff_degree_eq_zero.mpr
            (by rw [Polynomial.degree_eq_natDegree hb0, hb1]; rfl)
        · exfalso
          exact hroot a (by omega) ⟨b, hab⟩
  have hint_α : IsIntegral E3 α := ⟨P, hP_monic, by simp [P, hα_sq]⟩
  have hint_neg_α : IsIntegral E3 (-α) := ⟨P, hP_monic, by simp [P, hα_sq]⟩
  let pb1 := IntermediateField.adjoin.powerBasis hint_α
  let pb2 := IntermediateField.adjoin.powerBasis hint_neg_α
  have hmin_pb : minpoly E3 pb1.gen = minpoly E3 pb2.gen := by
    have h1 : minpoly E3 pb1.gen = P := by
      symm
      refine minpoly.eq_of_irreducible_of_monic hP_irred ?_ hP_monic
      apply Subtype.ext
      have hgen : (pb1.gen : Es3) = α := by simp [pb1]
      simp [P, hgen, hα_sq]
    have h2 : minpoly E3 pb2.gen = P := by
      symm
      refine minpoly.eq_of_irreducible_of_monic hP_irred ?_ hP_monic
      apply Subtype.ext
      have hgen : (pb2.gen : Es3) = -α := by simp [pb2]
      simp [P, hgen, hα_sq]
    rw [h1, h2]
  let χ := pb1.equivOfMinpoly pb2 hmin_pb
  let σ : G3 := χ.liftNormal Es3
  refine ⟨α, σ, hα_sq, ?_⟩
  have hcomm := AlgEquiv.liftNormal_commutes χ Es3 pb1.gen
  have hχ : χ pb1.gen = pb2.gen := pb1.equivOfMinpoly_gen pb2 hmin_pb
  have hgen1 : (pb1.gen : Es3) = α := by simp [pb1]
  have hgen2 : (pb2.gen : Es3) = -α := by simp [pb2]
  simpa [σ, hχ, hgen1, hgen2] using hcomm

/-! ### Section 3: The continuous 1-cocycle `c : G3 → GL₁(E3^s ⊗̂ CircleRing)` -/

private def crConst (r : CircleRing) : LaurentSeries CircleRing := HahnSeries.single 0 r

private lemma crConst_one : crConst 1 = 1 := rfl
private lemma crConst_mul (a b : CircleRing) : crConst a * crConst b = crConst (a * b) := by
  simp [crConst, HahnSeries.single_mul_single]
private lemma crConst_add (a b : CircleRing) : crConst a + crConst b = crConst (a + b) := by
  simp [crConst, HahnSeries.single_add]

private def T0 (α : Es3) : EsHatTensor 3 CircleRing :=
  (1 : Es3) ⊗ₜ[E3] crConst crX + α ⊗ₜ[E3] crConst crY

private def T0Inv (α : Es3) : EsHatTensor 3 CircleRing :=
  (1 : Es3) ⊗ₜ[E3] crConst crX - α ⊗ₜ[E3] crConst crY

private lemma alg_tmul_mul_tmul {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (a₁ a₂ : A) (b₁ b₂ : B) :
    (a₁ ⊗ₜ[R] b₁) * (a₂ ⊗ₜ[R] b₂) = (a₁ * a₂) ⊗ₜ[R] (b₁ * b₂) :=
  Algebra.TensorProduct.tmul_mul_tmul a₁ a₂ b₁ b₂

private lemma cr_tmul_mul_tmul (F : Type) [Field F] [Algebra (ZMod 3) F]
    (a₁ a₂ : F) (b₁ b₂ : CircleRing) :
    (a₁ ⊗ₜ[ZMod 3] b₁) * (a₂ ⊗ₜ[ZMod 3] b₂) = (a₁ * a₂) ⊗ₜ[ZMod 3] (b₁ * b₂) :=
  alg_tmul_mul_tmul a₁ a₂ b₁ b₂

private lemma tensor_ringHom_lift {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] (f : A →+* C) (g : B →+* C)
    (h : ∀ r : R, f (algebraMap R A r) = g (algebraMap R B r)) :
    ∃ φ : A ⊗[R] B →+* C, ∀ a b, φ (a ⊗ₜ[R] b) = f a * g b := by
  let _ : Algebra R C := (f.comp (algebraMap R A)).toAlgebra
  let fAlg : A →ₐ[R] C := { toRingHom := f, commutes' := fun _ => rfl }
  let gAlg : B →ₐ[R] C := { toRingHom := g, commutes' := fun r => (h r).symm }
  exact ⟨(Algebra.TensorProduct.lift fAlg gAlg (fun _ _ => mul_comm _ _)).toRingHom,
    fun _ _ => rfl⟩

private lemma ls_tmul_mul_tmul {A : Type*} [CommRing A] [Algebra E3 A]
    (a₁ a₂ : A) (b₁ b₂ : LaurentSeries CircleRing) :
    (a₁ ⊗ₜ[E3] b₁) * (a₂ ⊗ₜ[E3] b₂) = (a₁ * a₂) ⊗ₜ[E3] (b₁ * b₂) :=
  alg_tmul_mul_tmul a₁ a₂ b₁ b₂

private lemma circle_tmul_mul_inv {A : Type*} [CommRing A] [Algebra E3 A]
    (α : A) (hα : α ^ 2 = -1) :
    ((1 : A) ⊗ₜ[E3] crConst crX + α ⊗ₜ[E3] crConst crY) *
      ((1 : A) ⊗ₜ[E3] crConst crX - α ⊗ₜ[E3] crConst crY) = 1 := by
  rw [mul_sub, add_mul, add_mul, ls_tmul_mul_tmul, ls_tmul_mul_tmul,
    ls_tmul_mul_tmul, ls_tmul_mul_tmul]
  rw [one_mul, mul_one, one_mul, crConst_mul, crConst_mul, crConst_mul, crConst_mul]
  have hsq : α * α = -1 := by rw [← sq, hα]
  rw [hsq, TensorProduct.neg_tmul]
  have hcomm : α ⊗ₜ[E3] crConst (crY * crX) = α ⊗ₜ[E3] crConst (crX * crY) := by rw [mul_comm]
  rw [hcomm]
  have hcancel :
      (1 : A) ⊗ₜ[E3] crConst (crX * crX) + α ⊗ₜ[E3] crConst (crX * crY) -
        (α ⊗ₜ[E3] crConst (crX * crY) + -((1 : A) ⊗ₜ[E3] crConst (crY * crY))) =
      (1 : A) ⊗ₜ[E3] crConst (crX * crX) + (1 : A) ⊗ₜ[E3] crConst (crY * crY) := by abel
  rw [hcancel, ← TensorProduct.tmul_add, crConst_add, ← sq, ← sq, crX_sq_add_crY_sq, crConst_one]
  rfl

private lemma circle_tmul_inv_mul {A : Type*} [CommRing A] [Algebra E3 A]
    (α : A) (hα : α ^ 2 = -1) :
    ((1 : A) ⊗ₜ[E3] crConst crX - α ⊗ₜ[E3] crConst crY) *
      ((1 : A) ⊗ₜ[E3] crConst crX + α ⊗ₜ[E3] crConst crY) = 1 := by
  rw [mul_comm]
  exact circle_tmul_mul_inv α hα

private lemma T0_mul_T0Inv (α : Es3) (hα : α ^ 2 = -1) : T0 α * T0Inv α = 1 :=
  circle_tmul_mul_inv (A := Es3) α hα

private lemma T0Inv_mul_T0 (α : Es3) (hα : α ^ 2 = -1) : T0Inv α * T0 α = 1 :=
  circle_tmul_inv_mul (A := Es3) α hα

private def T0Unit (α : Es3) (hα : α ^ 2 = -1) : (EsHatTensor 3 CircleRing)ˣ where
  val := T0 α
  inv := T0Inv α
  val_inv := T0_mul_T0Inv α hα
  inv_val := T0Inv_mul_T0 α hα

private def gl1OfUnit {A : Type} [Semiring A] (u : Aˣ) :
    Matrix.GeneralLinearGroup (Fin 1) A where
  val := Matrix.of fun _ _ => u.val
  inv := Matrix.of fun _ _ => u.inv
  val_inv := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  inv_val := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

private lemma gl1OfUnit_mul {A : Type} [Semiring A] (u v : Aˣ) :
    gl1OfUnit (u * v) = gl1OfUnit u * gl1OfUnit v := by
  apply Units.ext; ext i j; fin_cases i; fin_cases j; simp [gl1OfUnit, Matrix.mul_apply]

private lemma gl1OfUnit_one {A : Type} [Semiring A] :
    gl1OfUnit (1 : Aˣ) = (1 : Matrix.GeneralLinearGroup (Fin 1) A) := by
  apply Units.ext; ext i j; fin_cases i; fin_cases j; simp [gl1OfUnit]

private lemma galActGL_gl1OfUnit (g : G3) (u : (EsHatTensor 3 CircleRing)ˣ) :
    galActGL 3 CircleRing 1 g (gl1OfUnit u) =
      gl1OfUnit (Units.map (galActRingHom 3 CircleRing g).toMonoidHom u) := by
  apply Units.ext; ext i j; fin_cases i; fin_cases j
  simp [galActGL, gl1OfUnit, RingHom.mapMatrix_apply]

private lemma galAct_T0_of_eq (α : Es3) (g : G3) (hg : g α = α) :
    galActRingHom 3 CircleRing g (T0 α) = T0 α := by
  change (Algebra.TensorProduct.map g.toAlgHom (AlgHom.id E3 _)) (T0 α) = T0 α
  dsimp [T0]
  rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
  simp [hg]

private lemma galAct_T0_of_neg (α : Es3) (g : G3) (hg : g α = -α) :
    galActRingHom 3 CircleRing g (T0 α) = T0Inv α := by
  change (Algebra.TensorProduct.map g.toAlgHom (AlgHom.id E3 _)) (T0 α) = T0Inv α
  dsimp [T0, T0Inv]
  rw [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
  simp [hg, TensorProduct.neg_tmul, sub_eq_add_neg]

private lemma gal_alpha_eq_or_neg (α : Es3) (hα : α ^ 2 = -1) (g : G3) :
    g α = α ∨ g α = -α := by
  have hsq : (g α) ^ 2 = α ^ 2 := by
    rw [← map_pow, hα, map_neg, map_one]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

private lemma alpha_ne_neg_alpha (α : Es3) (hα : α ^ 2 = -1) : α ≠ -α := by
  intro heq
  have h2 : (2 : Es3) * α = 0 := by
    have : α + α = 0 := by
      calc α + α = α + (-α) := by nth_rw 2 [heq]
        _ = 0 := add_neg_cancel α
    rw [two_mul, this]
  have h3 : (3 : Es3) = 0 := by
    rw [← map_ofNat (algebraMap E3 Es3) 3, three_eq_zero_E3, map_zero]
  have h2ne : (2 : Es3) ≠ 0 := by
    intro h2z
    have : (1 : Es3) = 0 := by
      have : (2 : Es3) + 1 = 3 := by norm_num
      rw [h2z, zero_add, h3] at this
      exact this
    exact one_ne_zero this
  have hα0 : α = 0 := (mul_eq_zero.mp h2).resolve_left h2ne
  rw [hα0, zero_pow (by decide : 2 ≠ 0)] at hα
  exact one_ne_zero (neg_eq_zero.mp hα.symm)

private def circleCocycle (α : Es3) (hα : α ^ 2 = -1) :
    G3 → Matrix.GeneralLinearGroup (Fin 1) (EsHatTensor 3 CircleRing) :=
  open Classical in
  fun g => if g α = α then 1 else gl1OfUnit (T0Unit α hα)

private lemma circleCocycle_of_eq (α : Es3) (hα : α ^ 2 = -1) {g : G3} (hg : g α = α) :
    circleCocycle α hα g = 1 := by
  classical
  simp [circleCocycle, hg]

private lemma circleCocycle_of_ne (α : Es3) (hα : α ^ 2 = -1) {g : G3} (hg : g α ≠ α) :
    circleCocycle α hα g = gl1OfUnit (T0Unit α hα) := by
  classical
  simp [circleCocycle, hg]

private lemma circleCocycle_isContinuousCocycle (α : Es3) (hα : α ^ 2 = -1) :
    IsContinuousCocycle 3 CircleRing 1 (circleCocycle α hα) := by
  refine ⟨?_, ?_⟩
  · intro g h
    rcases gal_alpha_eq_or_neg α hα g with hg | hg <;>
    rcases gal_alpha_eq_or_neg α hα h with hh | hh
    · have hgh : (g * h) α = α := by simp [AlgEquiv.mul_apply, hg, hh]
      rw [circleCocycle_of_eq α hα hgh, circleCocycle_of_eq α hα hg,
        circleCocycle_of_eq α hα hh, map_one, one_mul]
    · have hgh : (g * h) α = -α := by simp [AlgEquiv.mul_apply, hg, hh]
      have hne : -α ≠ α := (alpha_ne_neg_alpha α hα).symm
      rw [circleCocycle_of_ne α hα (hgh ▸ hne), circleCocycle_of_eq α hα hg,
        circleCocycle_of_ne α hα (hh ▸ hne), one_mul, galActGL_gl1OfUnit]
      congr 1
      apply Units.ext
      exact (galAct_T0_of_eq α g hg).symm
    · have hgh : (g * h) α = -α := by simp [AlgEquiv.mul_apply, hg, hh]
      have hne : -α ≠ α := (alpha_ne_neg_alpha α hα).symm
      rw [circleCocycle_of_ne α hα (hgh ▸ hne), circleCocycle_of_ne α hα (hg ▸ hne),
        circleCocycle_of_eq α hα hh, map_one, mul_one]
    · have hgh : (g * h) α = α := by simp [AlgEquiv.mul_apply, hg, hh, map_neg]
      have hne : -α ≠ α := (alpha_ne_neg_alpha α hα).symm
      rw [circleCocycle_of_eq α hα hgh, circleCocycle_of_ne α hα (hg ▸ hne),
        circleCocycle_of_ne α hα (hh ▸ hne), galActGL_gl1OfUnit,
        ← gl1OfUnit_mul, ← gl1OfUnit_one]
      congr 1
      apply Units.ext
      change (1 : EsHatTensor 3 CircleRing) = T0 α * galActRingHom 3 CircleRing g (T0 α)
      rw [galAct_T0_of_neg α g hg, T0_mul_T0Inv α hα]
  · let _ : TopologicalSpace G3 := krullTopology E3 Es3
    let _ : TopologicalSpace (Matrix.GeneralLinearGroup (Fin 1) (EsHatTensor 3 CircleRing)) := ⊥
    have _ : DiscreteTopology (Matrix.GeneralLinearGroup (Fin 1) (EsHatTensor 3 CircleRing)) :=
      ⟨rfl⟩
    rw [continuous_discrete_rng]
    intro y
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hint : IsIntegral E3 α := ⟨Polynomial.X ^ 2 + 1,
      Polynomial.monic_X_pow_add_C 1 (by decide : 2 ≠ 0), by simp [hα]⟩
    have _ : FiniteDimensional E3 E3⟮α⟯ :=
      IntermediateField.adjoin.finiteDimensional hint
    have hopen : IsOpen (E3⟮α⟯.fixingSubgroup : Set G3) :=
      IntermediateField.fixingSubgroup_isOpen E3⟮α⟯
    have hcoset_open : IsOpen ((fun x : G3 => g⁻¹ * x) ⁻¹' (E3⟮α⟯.fixingSubgroup : Set G3)) :=
      hopen.preimage (continuous_const_mul g⁻¹)
    have hmem : g ∈ (fun x : G3 => g⁻¹ * x) ⁻¹' (E3⟮α⟯.fixingSubgroup : Set G3) := by
      simp
    refine Filter.mem_of_superset (hcoset_open.mem_nhds hmem) ?_
    intro h hh
    simp only [Set.mem_preimage, SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hh
    have hα_eq : (g⁻¹ * h) α = α :=
      hh α (IntermediateField.mem_adjoin_simple_self E3 α)
    have hhα : h α = g α := by
      have := congrArg g hα_eq
      simpa [AlgEquiv.mul_apply] using this
    change circleCocycle α hα h = y
    have hceq : circleCocycle α hα h = circleCocycle α hα g := by
      classical
      simp [circleCocycle, hhα]
    rw [hceq]
    exact hg

/-! ### Section 4: Reduction to a finite Galois extension `K / E3` -/

private lemma exists_finset_mem_tensor (z : EsHatTensor 3 CircleRing) :
    ∃ S : Finset Es3, ∀ (K : IntermediateField E3 Es3), (S : Set Es3) ⊆ (K : Set Es3) →
      z ∈ Set.range
        (Algebra.TensorProduct.map K.val (AlgHom.id E3 (LaurentSeries CircleRing))) := by
  classical
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · refine ⟨∅, fun K _ => ⟨0, map_zero _⟩⟩
  · intro x y
    refine ⟨{x}, fun K hK => ?_⟩
    have hx : x ∈ K := hK (by simp)
    exact ⟨⟨x, hx⟩ ⊗ₜ[E3] y, rfl⟩
  · intro z1 z2 ⟨S1, hS1⟩ ⟨S2, hS2⟩
    refine ⟨S1 ∪ S2, fun K hK => ?_⟩
    obtain ⟨w1, hw1⟩ := hS1 K (Set.Subset.trans (by simp) hK)
    obtain ⟨w2, hw2⟩ := hS2 K (Set.Subset.trans (by simp) hK)
    exact ⟨w1 + w2, by rw [map_add, hw1, hw2]⟩

private lemma tensor_map_val_injective (K : IntermediateField E3 Es3) :
    Function.Injective
      (Algebra.TensorProduct.map K.val (AlgHom.id E3 (LaurentSeries CircleRing))) := by
  have _ : Module.Free E3 (LaurentSeries CircleRing) := Module.Free.of_divisionRing E3 _
  have _ : Module.Flat E3 (LaurentSeries CircleRing) := Module.Flat.of_free
  exact Module.Flat.rTensor_preserves_injective_linearMap K.val.toLinearMap Subtype.val_injective

private lemma exists_finite_galois_solution (α : Es3) (σ : G3) (hα : α ^ 2 = -1) (hσ : σ α = -α)
    (hcob : IsCoboundary 3 CircleRing 1 (circleCocycle α hα)) :
    ∃ (K : IntermediateField E3 Es3) (_ : FiniteDimensional E3 K) (σK : K ≃ₐ[E3] K)
      (αK : K) (bK bK_inv : K ⊗[E3] LaurentSeries CircleRing),
      αK ^ 2 = -1 ∧ σK αK = -αK ∧ bK * bK_inv = 1 ∧
      Algebra.TensorProduct.map σK.toAlgHom (AlgHom.id E3 (LaurentSeries CircleRing)) bK =
        bK * ((1 : K) ⊗ₜ[E3] crConst crX + αK ⊗ₜ[E3] crConst crY) := by
  classical
  obtain ⟨B, hB⟩ := hcob
  let b : EsHatTensor 3 CircleRing := B.val 0 0
  let b_inv : EsHatTensor 3 CircleRing := B.inv 0 0
  have hb_mul : b * b_inv = 1 := by
    have h1 := congrFun (congrFun B.val_inv 0) 0
    change (B.val * B.inv) 0 0 = 1 at h1
    rw [Matrix.mul_apply, Finset.sum_eq_single 0] at h1
    · exact h1
    · intro j _ hj; exact False.elim (hj (Subsingleton.elim j 0))
    · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
  have hσ_eq : galActRingHom 3 CircleRing σ b = b * T0 α := by
    have hBσ := hB σ
    have hmul : B * circleCocycle α hα σ = galActGL 3 CircleRing 1 σ B := by
      rw [hBσ, mul_inv_cancel_left]
    have hne : σ α ≠ α := by rw [hσ]; exact (alpha_ne_neg_alpha α hα).symm
    rw [circleCocycle_of_ne α hα hne] at hmul
    have h00 := congrFun (congrFun
      (congrArg (fun u : Matrix.GeneralLinearGroup (Fin 1) (EsHatTensor 3 CircleRing) => u.val)
        hmul) 0) 0
    change (B.val * (gl1OfUnit (T0Unit α hα)).val) 0 0 =
      (RingHom.mapMatrix (galActRingHom 3 CircleRing σ) B.val) 0 0 at h00
    rw [Matrix.mul_apply, Finset.sum_eq_single 0] at h00
    · exact h00.symm
    · intro j _ hj; exact False.elim (hj (Subsingleton.elim j 0))
    · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
  obtain ⟨S1, hS1⟩ := exists_finset_mem_tensor b
  obtain ⟨S2, hS2⟩ := exists_finset_mem_tensor b_inv
  let S : Finset Es3 := insert α (S1 ∪ S2)
  let K0 : IntermediateField E3 Es3 := IntermediateField.adjoin E3 (S : Set Es3)
  have hfd0 : FiniteDimensional E3 K0 := by
    refine IntermediateField.finiteDimensional_adjoin fun x _ => ?_
    exact (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let K : IntermediateField E3 Es3 := IntermediateField.normalClosure E3 K0 Es3
  have hfdK : FiniteDimensional E3 K := inferInstance
  have hnormK : Normal E3 K := inferInstance
  have hK0K : K0 ≤ K := IntermediateField.le_normalClosure K0
  have hαK_mem : α ∈ K := hK0K (IntermediateField.subset_adjoin E3 _ (by simp [S]))
  have hS1K : (S1 : Set Es3) ⊆ (K : Set Es3) := by
    intro x hx
    exact hK0K (IntermediateField.subset_adjoin E3 _ (by simp [S, hx]))
  have hS2K : (S2 : Set Es3) ⊆ (K : Set Es3) := by
    intro x hx
    exact hK0K (IntermediateField.subset_adjoin E3 _ (by simp [S, hx]))
  obtain ⟨bK, hbK⟩ := hS1 K hS1K
  obtain ⟨bK_inv, hbK_inv⟩ := hS2 K hS2K
  let αK : K := ⟨α, hαK_mem⟩
  let σK : K ≃ₐ[E3] K := σ.restrictNormal K
  have hσK_val : ∀ x : K, (σK x : Es3) = σ (x : Es3) := fun x =>
    AlgEquiv.restrictNormal_commutes σ K x
  have hαK_sq : αK ^ 2 = -1 := by
    apply Subtype.ext; simpa [αK] using hα
  have hσK_αK : σK αK = -αK := by
    apply Subtype.ext; simpa [αK, hσK_val] using hσ
  have hinj := tensor_map_val_injective K
  have hbK_mul : bK * bK_inv = 1 := by
    apply hinj
    rw [map_mul, hbK, hbK_inv, hb_mul, map_one]
  have hσK_bK :
      Algebra.TensorProduct.map σK.toAlgHom (AlgHom.id E3 (LaurentSeries CircleRing)) bK =
        bK * ((1 : K) ⊗ₜ[E3] crConst crX + αK ⊗ₜ[E3] crConst crY) := by
    apply hinj
    have hcomp :
        (Algebra.TensorProduct.map K.val (AlgHom.id E3 (LaurentSeries CircleRing))).comp
          (Algebra.TensorProduct.map σK.toAlgHom (AlgHom.id E3 (LaurentSeries CircleRing))) =
        (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id E3 (LaurentSeries CircleRing))).comp
          (Algebra.TensorProduct.map K.val (AlgHom.id E3 (LaurentSeries CircleRing))) := by
      apply Algebra.TensorProduct.ext'
      intro x y
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        IntermediateField.coe_val]
      exact congrArg (fun a : Es3 => a ⊗ₜ[E3] y) (hσK_val x)
    have hLHS :
        Algebra.TensorProduct.map K.val (AlgHom.id E3 (LaurentSeries CircleRing))
          (Algebra.TensorProduct.map σK.toAlgHom (AlgHom.id E3 (LaurentSeries CircleRing)) bK) =
        galActRingHom 3 CircleRing σ b := by
      have h1 := AlgHom.congr_fun hcomp bK
      simpa [galActRingHom, hbK] using h1
    rw [hLHS, map_mul, hbK, hσ_eq]
    congr 1
  exact ⟨K, hfdK, σK, αK, bK, bK_inv, hαK_sq, hσK_αK, hbK_mul, hσK_bK⟩

/-! ### Section 5: Abstract local Hensel + Dedekind uniformizer lemmas -/

private lemma uOE_mem_maxIdeal : (PowerSeries.X : OE3) ∈ IsLocalRing.maximalIdeal OE3 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
  simp

private lemma finite_ring_jacobson_nilpotent {Q : Type*} [CommRing Q] [Finite Q]
    {a : Q} (ha : a ∈ (⊥ : Ideal Q).jacobson) : IsNilpotent a := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => a ^ k)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hpos : 0 < j - i := Nat.sub_pos_of_lt hlt
  have hpow : a ^ (j - i) ∈ (⊥ : Ideal Q).jacobson := by
    rw [← Nat.succ_pred_eq_of_pos hpos, pow_succ']
    exact Ideal.mul_mem_right _ _ ha
  have hunit : IsUnit (1 - a ^ (j - i)) := by
    have h1 := (Ideal.mem_jacobson_bot.mp hpow) (-1)
    simpa [sub_eq_add_neg, add_comm] using h1
  have hmul0 : a ^ i * (1 - a ^ (j - i)) = 0 := by
    rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), heq, sub_self]
  exact ⟨i, (hunit.mul_left_eq_zero).mp hmul0⟩

private lemma max_sup_finset_inf_eq_top {Q : Type*} [CommRing Q] (M : Ideal Q) [M.IsMaximal] :
    ∀ (s : Finset (Ideal Q)), (∀ N ∈ s, N.IsMaximal ∧ N ≠ M) →
      M ⊔ s.inf id = ⊤ := by
  intro s
  induction s using Finset.cons_induction with
  | empty => intro _; simp
  | cons N s hNs ih =>
    intro hs
    have hN : N.IsMaximal := (hs N (Finset.mem_cons_self N s)).1
    have hNne : N ≠ M := (hs N (Finset.mem_cons_self N s)).2
    have hNM : M ⊔ N = ⊤ := Ideal.IsMaximal.coprime_of_ne ‹M.IsMaximal› hN hNne.symm
    have hMs : M ⊔ s.inf id = ⊤ := ih fun P hP => hs P (Finset.mem_cons_of_mem hP)
    rw [Finset.inf_cons, id_eq, eq_top_iff]
    intro x _
    have h1 : (1 : Q) ∈ M ⊔ N := by rw [hNM]; trivial
    have h2 : (1 : Q) ∈ M ⊔ s.inf id := by rw [hMs]; trivial
    rw [Submodule.mem_sup] at h1 h2
    obtain ⟨m1, hm1, n1, hn1, hmn1⟩ := h1
    obtain ⟨m2, hm2, s2, hs2, hms2⟩ := h2
    have hprod : (1 : Q) = (m1 + n1 * m2) + n1 * s2 := by
      calc (1 : Q) = m1 + n1 := hmn1.symm
        _ = m1 + n1 * (m2 + s2) := by rw [hms2, mul_one]
        _ = (m1 + n1 * m2) + n1 * s2 := by ring
    have hmem1 : (1 : Q) ∈ M ⊔ (N ⊓ s.inf id) := by
      rw [Submodule.mem_sup]
      refine ⟨m1 + n1 * m2, M.add_mem hm1 (M.mul_mem_left n1 hm2),
        n1 * s2, ⟨Ideal.mul_mem_right s2 N hn1, Ideal.mul_mem_left (s.inf id) n1 hs2⟩,
        hprod.symm⟩
    rw [← mul_one x]
    exact Ideal.mul_mem_left _ x hmem1

private lemma powerSeries_dvd_X_pow_iff {R : Type*} [CommRing R] (f : PowerSeries R) (k : ℕ) :
    PowerSeries.X ^ k ∣ f ↔ ∀ m < k, PowerSeries.coeff m f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ m hm
    rw [PowerSeries.coeff_X_pow_mul']
    simp [not_le.mpr hm]
  · intro h
    refine ⟨PowerSeries.mk fun m => PowerSeries.coeff (m + k) f, ?_⟩
    ext m
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hkm : k ≤ m
    · simp only [hkm, ↓reduceIte, PowerSeries.coeff_mk]
      rw [Nat.sub_add_cancel hkm]
    · simp only [hkm, ↓reduceIte]
      exact h m (not_le.mp hkm)

private lemma quotient_map_isMaximal {A : Type*} [CommRing A] {I M : Ideal A}
    (hIM : I ≤ M) (hM : M.IsMaximal) : (M.map (Ideal.Quotient.mk I)).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · intro h1
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
    obtain ⟨m, hm, hmk⟩ := h1
    have hsub : m - 1 ∈ I := Ideal.Quotient.eq.mp hmk
    have h1M : (1 : A) ∈ M := by
      have : (1 : A) = m - (m - 1) := by ring
      rw [this]
      exact M.sub_mem hm (hIM hsub)
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
  · intro J y hNJ hyN hyJ
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    have haM : a ∉ M := fun ha => hyN (Ideal.mem_map_of_mem _ ha)
    have h1 : (1 : A) ∈ M ⊔ Ideal.span {a} :=
      (Ideal.isMaximal_iff.mp hM).2 (M ⊔ Ideal.span {a}) a le_sup_left haM
        (Submodule.mem_sup_right (Ideal.subset_span rfl))
    rw [Submodule.mem_sup] at h1
    obtain ⟨m, hm, s, hs, hms⟩ := h1
    rw [Ideal.mem_span_singleton] at hs
    obtain ⟨r, rfl⟩ := hs
    have hmk1 : Ideal.Quotient.mk I (m + a * r) = 1 := by rw [hms, map_one]
    rw [map_add, map_mul] at hmk1
    rw [← hmk1]
    exact J.add_mem (hNJ (Ideal.mem_map_of_mem _ hm)) (J.mul_mem_right _ hyJ)

private lemma mem_jacobson_of_mem_all_maximal {Q : Type*} [CommRing Q] {a : Q}
    (h : ∀ N : Ideal Q, N.IsMaximal → a ∈ N) : a ∈ (⊥ : Ideal Q).jacobson := by
  rw [Ideal.mem_jacobson_bot]
  intro y
  by_contra hnu
  obtain ⟨N, hN, hmem⟩ := Ideal.exists_le_maximal (Ideal.span {a * y + 1})
    (Ideal.span_singleton_ne_top hnu)
  have hay1 : a * y + 1 ∈ N := hmem (Ideal.subset_span rfl)
  have hay : a * y ∈ N := N.mul_mem_right y (h N hN)
  have h1 : (1 : Q) ∈ N := by
    have : (1 : Q) = (a * y + 1) - a * y := by ring
    rw [this]
    exact N.sub_mem hay1 hay
  exact hN.ne_top (Ideal.eq_top_of_isUnit_mem N h1 isUnit_one)

private lemma nat_le_three_pow (n : ℕ) : n ≤ 3 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    calc k + 1 ≤ 3 ^ k + 3 ^ k := by omega
      _ ≤ 3 ^ k + 3 ^ k + 3 ^ k := by omega
      _ = 3 ^ (k + 1) := by ring

private lemma nat_lt_three_pow (n : ℕ) : n < 3 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    calc k + 1 ≤ 3 ^ k := ih
      _ < 3 ^ k + 3 ^ k + 3 ^ k := by omega
      _ = 3 ^ (k + 1) := by ring

private lemma isLocalRing_of_hensel_char3 (OK : Type*) [CommRing OK] [IsDomain OK]
    [Algebra OE3 OK] [Algebra.IsIntegral OE3 OK] [Module.Free OE3 OK] [Module.Finite OE3 OK] :
    IsLocalRing OK := by
  classical
  let ι := Module.Free.ChooseBasisIndex OE3 OK
  let bas : Module.Basis ι OE3 OK := Module.Free.chooseBasis OE3 OK
  let uOK : OK := algebraMap OE3 OK PowerSeries.X
  have h3OK : (3 : OK) = 0 := by
    rw [← map_ofNat (algebraMap OE3 OK) 3, three_eq_zero_OE3, map_zero]
  have hu_mem : ∀ M : Ideal OK, M.IsMaximal → uOK ∈ M := by
    intro M hM
    have hcomap : (M.comap (algebraMap OE3 OK)).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M
    have heq : M.comap (algebraMap OE3 OK) = IsLocalRing.maximalIdeal OE3 :=
      IsLocalRing.eq_maximalIdeal hcomap
    change (PowerSeries.X : OE3) ∈ M.comap (algebraMap OE3 OK)
    rw [heq]; exact uOE_mem_maxIdeal
  have hcoord_dvd : ∀ (x : OK) (n : ℕ),
      x ∈ Ideal.span {uOK ^ n} ↔ ∀ i : ι, ∀ t < n, PowerSeries.coeff t (bas.repr x i) = 0 := by
    intro x n
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩ i t ht
      have hsmul : uOK ^ n * y = (PowerSeries.X : OE3) ^ n • y := by
        rw [Algebra.smul_def, map_pow]
      rw [hsmul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact (powerSeries_dvd_X_pow_iff _ n).mp ⟨bas.repr y i, rfl⟩ t ht
    · intro h
      have hdvd : ∀ i : ι, ∃ g : OE3, bas.repr x i = PowerSeries.X ^ n * g := fun i =>
        (powerSeries_dvd_X_pow_iff (bas.repr x i) n).mpr (h i)
      choose g hg using hdvd
      refine ⟨∑ i : ι, g i • bas i, ?_⟩
      apply bas.repr.injective
      ext i
      have hsmul : uOK ^ n * (∑ j : ι, g j • bas j) =
          (PowerSeries.X : OE3) ^ n • (∑ j : ι, g j • bas j) := by
        rw [Algebra.smul_def, map_pow]
      rw [hsmul, map_smul, map_sum, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.finsetSum_apply]
      simp [hg i, Finsupp.single_apply]
  apply IsLocalRing.of_unique_max_ideal
  obtain ⟨M0, hM0⟩ := Ideal.exists_maximal OK
  refine ⟨M0, hM0, fun M1 hM1 => ?_⟩
  by_contra hne
  let Iu : Ideal OK := Ideal.span {uOK}
  let Q := OK ⧸ Iu
  let mkQ : OK →+* Q := Ideal.Quotient.mk Iu
  have hQ_fin : Finite Q := by
    let φ : (ι → ZMod 3) → Q := fun c => mkQ (∑ i : ι, (PowerSeries.C (c i) : OE3) • bas i)
    refine Finite.of_surjective φ ?_
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨fun i => PowerSeries.constantCoeff (bas.repr x i), ?_⟩
    dsimp [φ]
    rw [eq_comm, Ideal.Quotient.eq]
    have hpow1 : Iu = Ideal.span {uOK ^ 1} := by simp [Iu]
    rw [hpow1, hcoord_dvd]
    intro i t ht
    have ht0 : t = 0 := by omega
    subst ht0
    rw [map_sub, map_sum, Finsupp.coe_sub, Pi.sub_apply, Finsupp.finsetSum_apply]
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_sub,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C, sub_self]
  have _ : Finite Q := hQ_fin
  have hIu0 : Iu ≤ M0 := Ideal.span_singleton_le_iff_mem M0 |>.mpr (hu_mem M0 hM0)
  have hIu1 : Iu ≤ M1 := Ideal.span_singleton_le_iff_mem M1 |>.mpr (hu_mem M1 hM1)
  let N0 : Ideal Q := M0.map mkQ
  let N1 : Ideal Q := M1.map mkQ
  have hN0 : N0.IsMaximal := quotient_map_isMaximal hIu0 hM0
  have hN1 : N1.IsMaximal := quotient_map_isMaximal hIu1 hM1
  have hNne : N1 ≠ N0 := by
    intro hNeq
    apply hne
    apply hM1.eq_of_le hM0.ne_top
    intro x hx
    have hmx : mkQ x ∈ N0 := hNeq ▸ Ideal.mem_map_of_mem mkQ hx
    rw [Ideal.mem_map_iff_of_surjective mkQ Ideal.Quotient.mk_surjective] at hmx
    obtain ⟨y, hy, hyx⟩ := hmx
    have hsub : y - x ∈ Iu := Ideal.Quotient.eq.mp hyx
    have : x = y - (y - x) := by ring
    rw [this]
    exact M0.sub_mem hy (hIu0 hsub)
  have _ : Fintype (Ideal Q) := Fintype.ofFinite (Ideal Q)
  let s : Finset (Ideal Q) := Finset.univ.filter fun N => N.IsMaximal ∧ N ≠ N0
  have hs_sup : N0 ⊔ s.inf id = ⊤ :=
    max_sup_finset_inf_eq_top N0 s fun N hN => (Finset.mem_filter.mp hN).2
  have h1mem : (1 : Q) ∈ N0 ⊔ s.inf id := by rw [hs_sup]; trivial
  rw [Submodule.mem_sup] at h1mem
  obtain ⟨eQ, heQ0, fQ, hfQs, hefQ⟩ := h1mem
  have hfQ_eq : fQ = 1 - eQ := eq_sub_of_add_eq' hefQ
  subst hfQ_eq
  have hprod_jac : eQ * (1 - eQ) ∈ (⊥ : Ideal Q).jacobson := by
    refine mem_jacobson_of_mem_all_maximal fun N hN => ?_
    by_cases hNN0 : N = N0
    · rw [hNN0]; exact N0.mul_mem_right _ heQ0
    · have hNs : N ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ N, hN, hNN0⟩
      exact N.mul_mem_left _ (Finset.inf_le (f := id) hNs hfQs)
  obtain ⟨k0, hk0⟩ := finite_ring_jacobson_nilpotent hprod_jac
  obtain ⟨e, heQ⟩ := Ideal.Quotient.mk_surjective eQ
  have heM0 : e ∈ M0 := by
    have hme : mkQ e ∈ N0 := heQ.symm ▸ heQ0
    rw [Ideal.mem_map_iff_of_surjective mkQ Ideal.Quotient.mk_surjective] at hme
    obtain ⟨y, hy, hye⟩ := hme
    have : e = y - (y - e) := by ring
    rw [this]
    exact M0.sub_mem hy (hIu0 (Ideal.Quotient.eq.mp hye))
  have h1eM1 : 1 - e ∈ M1 := by
    have hN1s : N1 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ N1, hN1, hNne⟩
    have hm1e : mkQ (1 - e) ∈ N1 := by
      rw [map_sub, map_one, heQ]
      exact Finset.inf_le (f := id) hN1s hfQs
    rw [Ideal.mem_map_iff_of_surjective mkQ Ideal.Quotient.mk_surjective] at hm1e
    obtain ⟨y, hy, hye⟩ := hm1e
    have : 1 - e = y - (y - (1 - e)) := by ring
    rw [this]
    exact M1.sub_mem hy (hIu1 (Ideal.Quotient.eq.mp hye))
  have h3pow_ge : k0 ≤ 3 ^ k0 := nat_le_three_pow k0
  let e0 : OK := e ^ (3 ^ k0)
  have he0_M0 : e0 ∈ M0 := M0.pow_mem_of_mem heM0 (3 ^ k0) (by positivity)
  have h1e0_M1 : 1 - e0 ∈ M1 := by
    have hsub : 1 - e0 = (1 - e) ^ (3 ^ k0) := by
      rw [sub_pow_three_pow_char3 h3OK 1 e k0, one_pow]
    rw [hsub]
    exact M1.pow_mem_of_mem h1eM1 (3 ^ k0) (by positivity)
  have he0_idem : e0 ^ 2 - e0 ∈ Ideal.span {uOK ^ (3 ^ 0)} := by
    rw [pow_zero, pow_one]
    change e0 ^ 2 - e0 ∈ Iu
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hmk_e0 : mkQ e0 = eQ ^ (3 ^ k0) := by
      change mkQ (e ^ (3 ^ k0)) = eQ ^ (3 ^ k0)
      rw [map_pow, show mkQ e = eQ from heQ]
    rw [map_sub, map_pow, hmk_e0]
    have h3Q : (3 : Q) = 0 := by rw [← map_ofNat mkQ 3, h3OK, map_zero]
    have h1 : (eQ ^ (3 ^ k0)) ^ 2 - eQ ^ (3 ^ k0) = (eQ ^ 2 - eQ) ^ (3 ^ k0) := by
      rw [sub_pow_three_pow_char3 h3Q (eQ ^ 2) eQ k0, ← pow_mul, ← pow_mul, mul_comm]
    rw [h1, show eQ ^ 2 - eQ = -(eQ * (1 - eQ)) by ring, neg_pow]
    have hzero : (eQ * (1 - eQ)) ^ (3 ^ k0) = 0 := by
      rw [← Nat.add_sub_of_le h3pow_ge, pow_add, hk0, zero_mul]
    rw [hzero, mul_zero]
  let eSeq : ℕ → OK := fun n => e0 ^ (3 ^ n)
  have heSeq_idem : ∀ n : ℕ, eSeq n ^ 2 - eSeq n ∈ Ideal.span {uOK ^ (3 ^ n)} := by
    intro n
    induction n with
    | zero => simpa [eSeq] using he0_idem
    | succ n ih =>
      have hstep : eSeq (n + 1) ^ 2 - eSeq (n + 1) = (eSeq n ^ 2 - eSeq n) ^ 3 := by
        have h3 : eSeq (n + 1) = eSeq n ^ 3 := by dsimp [eSeq]; rw [pow_succ 3 n, pow_mul]
        rw [h3, sub_cube_char3 h3OK]; ring
      rw [Ideal.mem_span_singleton] at ih
      rw [hstep, Ideal.mem_span_singleton]
      obtain ⟨y, hy⟩ := ih
      refine ⟨y ^ 3, ?_⟩
      rw [hy, mul_pow, ← pow_mul, ← pow_succ]
  have heSeq_step : ∀ n : ℕ, eSeq (n + 1) - eSeq n ∈ Ideal.span {uOK ^ (3 ^ n)} := by
    intro n
    have hfact : eSeq (n + 1) - eSeq n = (eSeq n + 1) * (eSeq n ^ 2 - eSeq n) := by
      have : eSeq (n + 1) = eSeq n ^ 3 := by dsimp [eSeq]; rw [pow_succ, pow_mul]
      rw [this]; ring
    rw [hfact]
    exact Ideal.mul_mem_left _ _ (heSeq_idem n)
  have heSeq_cauchy : ∀ n m : ℕ, n ≤ m → eSeq m - eSeq n ∈ Ideal.span {uOK ^ (3 ^ n)} := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      have hsplit : eSeq (m + 1) - eSeq n = (eSeq (m + 1) - eSeq m) + (eSeq m - eSeq n) := by ring
      rw [hsplit]
      refine Ideal.add_mem _ ?_ ih
      have hle : 3 ^ n ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hnm
      exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow uOK hle) (heSeq_step m)
  let eInf : OK := ∑ i : ι,
    (PowerSeries.mk fun t => PowerSeries.coeff t (bas.repr (eSeq t) i)) • bas i
  have heInf_approx : ∀ n : ℕ, eInf - eSeq n ∈ Ideal.span {uOK ^ (3 ^ n)} := by
    intro n
    rw [hcoord_dvd]
    intro i t ht
    have hcoeff_inf : PowerSeries.coeff t (bas.repr eInf i) =
        PowerSeries.coeff t (bas.repr (eSeq t) i) := by
      rw [show eInf = ∑ j : ι,
          (PowerSeries.mk fun k => PowerSeries.coeff k (bas.repr (eSeq k) j)) • bas j from rfl,
        map_sum, Finsupp.finsetSum_apply]
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, PowerSeries.coeff_mk]
    rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, map_sub, hcoeff_inf]
    by_cases htn : t ≤ n
    · have htlt : t < 3 ^ t := nat_lt_three_pow t
      have hc := (hcoord_dvd (eSeq n - eSeq t) (3 ^ t)).mp (heSeq_cauchy t n htn) i t htlt
      rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, map_sub] at hc
      exact neg_eq_zero.mp (by rw [← hc]; ring)
    · have hnt : n ≤ t := le_of_not_ge htn
      have hc := (hcoord_dvd (eSeq t - eSeq n) (3 ^ n)).mp (heSeq_cauchy n t hnt) i t ht
      simpa [map_sub] using hc
  have heInf_sq : eInf ^ 2 - eInf = 0 := by
    apply bas.repr.injective
    ext i t
    have hmem : eInf ^ 2 - eInf ∈ Ideal.span {uOK ^ (3 ^ (t + 1))} := by
      have hdiff : eInf ^ 2 - eInf =
          (eInf + eSeq (t + 1) - 1) * (eInf - eSeq (t + 1)) +
            (eSeq (t + 1) ^ 2 - eSeq (t + 1)) := by ring
      rw [hdiff]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (heInf_approx (t + 1))) (heSeq_idem (t + 1))
    have htlt : t < 3 ^ (t + 1) := lt_of_lt_of_le (Nat.lt_succ_self t) (nat_le_three_pow (t + 1))
    have h0 := (hcoord_dvd _ _).mp hmem i t htlt
    simpa using h0
  have heInf_01 : eInf = 0 ∨ eInf = 1 := by
    have hmul : eInf * (eInf - 1) = 0 := by
      calc eInf * (eInf - 1) = eInf ^ 2 - eInf := by ring
        _ = 0 := heInf_sq
    rcases mul_eq_zero.mp hmul with h0 | h1
    · left; exact h0
    · right; exact sub_eq_zero.mp h1
  have happrox0 : eInf - e0 ∈ Iu := by simpa [Iu, eSeq] using heInf_approx 0
  rcases heInf_01 with h0 | h1
  · have h1M1 : (1 : OK) ∈ M1 := by
      have : (1 : OK) = (1 - e0) - (eInf - e0) := by rw [h0]; ring
      rw [this]
      exact M1.sub_mem h1e0_M1 (hIu1 happrox0)
    exact hM1.ne_top (Ideal.eq_top_of_isUnit_mem M1 h1M1 isUnit_one)
  · have h1M0 : (1 : OK) ∈ M0 := by
      have : (1 : OK) = (eInf - e0) + e0 := by rw [h1]; ring
      rw [this]
      exact M0.add_mem (hIu0 happrox0) he0_M0
    exact hM0.ne_top (Ideal.eq_top_of_isUnit_mem M0 h1M0 isUnit_one)

private lemma ideal_eq_of_associated {A : Type*} [CommRing A] {I J : Ideal A}
    (h : Associated I J) : I = J := by
  obtain ⟨u, rfl⟩ := h
  have hu : u.val = ⊤ := by
    have hmul : u.val * u.inv = 1 := u.val_inv
    rw [Ideal.one_eq_top] at hmul
    have hle : u.val * u.inv ≤ u.val := Ideal.mul_le_left
    rw [hmul] at hle
    exact top_le_iff.mp hle
  rw [hu, ← Ideal.one_eq_top, mul_one]

private lemma prime_ideal_isPrime_of_prime {A : Type*} [CommRing A] [IsDedekindDomain A]
    {P : Ideal A} (hP : Prime P) : P ≠ ⊥ ∧ P.IsPrime := by
  refine ⟨hP.ne_zero, ?_, ?_⟩
  · intro htop
    exact hP.not_isUnit (by rw [htop, ← Ideal.one_eq_top]; exact isUnit_one)
  · intro a b hab
    have hdvd : P ∣ Ideal.span {a} * Ideal.span {b} := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.dvd_iff_le,
        Ideal.span_singleton_le_iff_mem]
      exact hab
    rcases hP.dvd_or_dvd hdvd with ha | hb
    · left; exact (Ideal.span_singleton_le_iff_mem P).mp (Ideal.dvd_iff_le.mp ha)
    · right; exact (Ideal.span_singleton_le_iff_mem P).mp (Ideal.dvd_iff_le.mp hb)

private lemma exists_uniformizer_abstract (OK : Type*) [CommRing OK] [IsDedekindDomain OK]
    [IsLocalRing OK] (uOK : OK) (hu_ne : uOK ≠ 0) (hu_mem : uOK ∈ IsLocalRing.maximalIdeal OK) :
    ∃ (π : OK) (e : ℕ),
      1 ≤ e ∧
      Ideal.span {π} = IsLocalRing.maximalIdeal OK ∧
      π ∣ uOK ∧ uOK ∣ π ^ e ∧
      ∃ w : OKˣ, uOK = (w : OK) * π ^ e := by
  let m : Ideal OK := IsLocalRing.maximalIdeal OK
  have hm_ne_bot : m ≠ ⊥ := fun h => hu_ne (Ideal.mem_bot.mp (h ▸ hu_mem))
  have hall_pow : ∀ I : Ideal OK, I ≠ ⊥ → ∃ k : ℕ, I = m ^ k := by
    intro I hI
    let F : Multiset (Ideal OK) := UniqueFactorizationMonoid.factors I
    have hF_all : ∀ P ∈ F, P = m := by
      intro P hP
      have hP_irred : Irreducible P := UniqueFactorizationMonoid.irreducible_of_factor P hP
      have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irred
      obtain ⟨hP_ne, hP_isPrime⟩ := prime_ideal_isPrime_of_prime hP_prime
      exact IsLocalRing.eq_maximalIdeal (hP_isPrime.isMaximal hP_ne)
    have hF_rep : F = Multiset.replicate F.card m :=
      Multiset.eq_replicate.mpr ⟨rfl, hF_all⟩
    have hassoc : Associated F.prod I := UniqueFactorizationMonoid.factors_prod hI
    have hprod_eq : F.prod = I := ideal_eq_of_associated hassoc
    rw [hF_rep, Multiset.prod_replicate] at hprod_eq
    exact ⟨F.card, hprod_eq.symm⟩
  have hm_ne_sq : m ≠ m ^ 2 := by
    intro hsq
    have hle : m ≤ m • m := by rw [smul_eq_mul, ← sq, ← hsq]
    have hjac : m ≤ (⊥ : Ideal OK).jacobson := fun x hx =>
      mem_jacobson_of_mem_all_maximal fun N hN => by rw [IsLocalRing.eq_maximalIdeal hN]; exact hx
    have hfg : m.FG := IsNoetherian.noetherian m
    exact hm_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m hfg hle hjac)
  have hnot_le : ¬ m ≤ m ^ 2 := fun h => hm_ne_sq (le_antisymm h (by
    rw [sq]; exact Ideal.mul_le_right))
  obtain ⟨π, hπm, hπm2⟩ := SetLike.not_le_iff_exists.mp hnot_le
  have hπ_ne : π ≠ 0 := fun h => hπm2 (h ▸ Submodule.zero_mem _)
  obtain ⟨k, hk⟩ := hall_pow (Ideal.span {π}) (mt Ideal.span_singleton_eq_bot.mp hπ_ne)
  have hk_ge1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', pow_zero, Ideal.one_eq_top] at hk
    have h1m : (1 : OK) ∈ m :=
      ((Ideal.span_singleton_le_iff_mem m).mpr hπm) (by rw [hk]; trivial)
    exact (IsLocalRing.maximalIdeal.isMaximal OK).ne_top
      (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
  have hk_lt2 : k < 2 := by
    by_contra hge2
    have hle : m ^ k ≤ m ^ 2 := Ideal.pow_le_pow_right (by omega)
    exact hπm2 (hle (hk ▸ Ideal.subset_span rfl))
  have hk1 : k = 1 := by omega
  have hspan_π : Ideal.span {π} = m := by rw [hk, hk1, pow_one]
  obtain ⟨e, he⟩ := hall_pow (Ideal.span {uOK}) (mt Ideal.span_singleton_eq_bot.mp hu_ne)
  have he_ge1 : 1 ≤ e := by
    by_contra he0
    have he0' : e = 0 := by omega
    rw [he0', pow_zero, Ideal.one_eq_top] at he
    have h1m : (1 : OK) ∈ m :=
      ((Ideal.span_singleton_le_iff_mem m).mpr hu_mem) (by rw [he]; trivial)
    exact (IsLocalRing.maximalIdeal.isMaximal OK).ne_top
      (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)
  have hspan_u : Ideal.span {uOK} = Ideal.span {π ^ e} := by
    rw [he, ← hspan_π, Ideal.span_singleton_pow]
  have hπ_dvd_u : π ∣ uOK :=
    Ideal.mem_span_singleton.mp (hspan_π.symm ▸ hu_mem)
  have hu_dvd_πe : uOK ∣ π ^ e :=
    Ideal.mem_span_singleton.mp (hspan_u ▸ Ideal.subset_span rfl)
  have hπe_dvd_u : π ^ e ∣ uOK :=
    Ideal.mem_span_singleton.mp (hspan_u.symm ▸ Ideal.subset_span rfl)
  obtain ⟨w, hw⟩ := associated_of_dvd_dvd hπe_dvd_u hu_dvd_πe
  exact ⟨π, e, he_ge1, hspan_π, hπ_dvd_u, hu_dvd_πe, w, by rw [← hw, mul_comm]⟩

/-! ### Section 6: Units of `F[T, T⁻¹]` are monomials -/

private lemma laurentPolynomial_C_mul_T {F : Type*} [Semiring F] (c : F) (m : ℤ) :
    LaurentPolynomial.C c * LaurentPolynomial.T m = AddMonoidAlgebra.single m c := by
  change AddMonoidAlgebra.single (0 : ℤ) c * AddMonoidAlgebra.single m (1 : F) =
    AddMonoidAlgebra.single m c
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

private lemma laurentPolynomial_isUnit_monomial {F : Type*} [Field F]
    {p q : LaurentPolynomial F} (hpq : p * q = 1) :
    ∃ (c : F) (m : ℤ), c ≠ 0 ∧ p = LaurentPolynomial.C c * LaurentPolynomial.T m := by
  have hp0 : p.coeff ≠ 0 := by
    intro h
    have hpz : p = 0 := AddMonoidAlgebra.ext h
    rw [hpz, zero_mul] at hpq
    exact zero_ne_one hpq
  have hq0 : q.coeff ≠ 0 := by
    intro h
    have hqz : q = 0 := AddMonoidAlgebra.ext h
    rw [hqz, mul_zero] at hpq
    exact zero_ne_one hpq
  have hps : p.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hp0
  have hqs : q.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hq0
  let a : ℤ := p.coeff.support.min' hps
  let b : ℤ := p.coeff.support.max' hps
  let c0 : ℤ := q.coeff.support.min' hqs
  let d0 : ℤ := q.coeff.support.max' hqs
  have ha_mem : a ∈ p.coeff.support := Finset.min'_mem _ hps
  have hb_mem : b ∈ p.coeff.support := Finset.max'_mem _ hps
  have hc_mem : c0 ∈ q.coeff.support := Finset.min'_mem _ hqs
  have hd_mem : d0 ∈ q.coeff.support := Finset.max'_mem _ hqs
  have hab : a ≤ b := Finset.min'_le _ b hb_mem
  have hcd : c0 ≤ d0 := Finset.min'_le _ d0 hd_mem
  have hcoeff_min : (p * q).coeff (a + c0) = p.coeff a * q.coeff c0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single a]
    · rw [Finsupp.sum_eq_single c0]
      · simp
      · intro j _ hne
        have : a + j ≠ a + c0 := fun h => hne (add_left_cancel h)
        simp [this]
      · simp
    · intro i hi hne
      rw [Finsupp.sum, Finset.sum_eq_zero]
      intro j hj
      have hai : a < i :=
        lt_of_le_of_ne (Finset.min'_le _ i (Finsupp.mem_support_iff.mpr hi)) hne.symm
      have hcj : c0 ≤ j := Finset.min'_le _ j hj
      have : i + j ≠ a + c0 := by omega
      simp [this]
    · simp
  have hcoeff_max : (p * q).coeff (b + d0) = p.coeff b * q.coeff d0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single b]
    · rw [Finsupp.sum_eq_single d0]
      · simp
      · intro j _ hne
        have : b + j ≠ b + d0 := fun h => hne (add_left_cancel h)
        simp [this]
      · simp
    · intro i hi hne
      rw [Finsupp.sum, Finset.sum_eq_zero]
      intro j hj
      have hib : i < b :=
        lt_of_le_of_ne (Finset.le_max' _ i (Finsupp.mem_support_iff.mpr hi)) hne
      have hjd : j ≤ d0 := Finset.le_max' _ j hj
      have : i + j ≠ b + d0 := by omega
      simp [this]
    · simp
  have hmin_ne : (p * q).coeff (a + c0) ≠ 0 := by
    rw [hcoeff_min]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha_mem) (Finsupp.mem_support_iff.mp hc_mem)
  have hmax_ne : (p * q).coeff (b + d0) ≠ 0 := by
    rw [hcoeff_max]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hb_mem) (Finsupp.mem_support_iff.mp hd_mem)
  rw [hpq] at hmin_ne hmax_ne
  have hac0 : a + c0 = 0 := by
    by_contra hne
    apply hmin_ne
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
  have hbd0 : b + d0 = 0 := by
    by_contra hne
    apply hmax_ne
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]
  have heq : a = b := by omega
  refine ⟨p.coeff a, a, Finsupp.mem_support_iff.mp ha_mem, ?_⟩
  rw [laurentPolynomial_C_mul_T]
  apply AddMonoidAlgebra.ext
  ext k
  rw [AddMonoidAlgebra.coeff_single]
  by_cases hka : k = a
  · subst hka; simp
  · rw [Finsupp.single_eq_of_ne hka]
    have hkp : k ∉ p.coeff.support := by
      intro hk
      have h1 : a ≤ k := Finset.min'_le _ k hk
      have h2 : k ≤ b := Finset.le_max' _ k hk
      omega
    exact Finsupp.notMem_support_iff.mp hkp

/-! ### Section 7: `𝒜 = 𝒪_K ⊗_{𝒪_E} R[[u]]`, `red : 𝒜 →+* F[T, T⁻¹]`, and contradiction -/

private def psAlgMap : OE3 →+* PowerSeries CircleRing :=
  PowerSeries.map (algebraMap (ZMod 3) CircleRing)

private instance instAlgOE3PSCR : Algebra OE3 (PowerSeries CircleRing) :=
  psAlgMap.toAlgebra

private def ofPS : PowerSeries CircleRing →+* LaurentSeries CircleRing :=
  HahnSeries.ofPowerSeries ℤ CircleRing

private lemma ofPS_coeff (f : PowerSeries CircleRing) (n : ℕ) :
    (ofPS f).coeff (n : ℤ) = PowerSeries.coeff n f := by
  rw [show ofPS f = HahnSeries.embDomain Nat.castOrderEmbedding
      (HahnSeries.toPowerSeries.symm f) from HahnSeries.ofPowerSeries_apply f,
    show (n : ℤ) = Nat.castOrderEmbedding n from rfl,
    HahnSeries.embDomain_coeff, HahnSeries.toPowerSeries_symm_apply_coeff]

private lemma ofPS_neg (f : PowerSeries CircleRing) (n : ℕ) :
    (ofPS f).coeff (Int.negSucc n) = 0 := by
  rw [show ofPS f = HahnSeries.embDomain Nat.castOrderEmbedding
      (HahnSeries.toPowerSeries.symm f) from HahnSeries.ofPowerSeries_apply f,
    HahnSeries.embDomain_of_notMem_range]
  rintro ⟨m, hm⟩
  exact Int.noConfusion hm

private lemma ofPS_inj : Function.Injective ofPS := by
  intro f g hfg
  ext n
  rw [← ofPS_coeff f n, ← ofPS_coeff g n, hfg]

private lemma ofPS_Z3_coeff (r : OE3) (n : ℕ) :
    (HahnSeries.ofPowerSeries ℤ (ZMod 3) r).coeff (n : ℤ) = PowerSeries.coeff n r := by
  rw [HahnSeries.ofPowerSeries_apply,
    show (n : ℤ) = Nat.castOrderEmbedding n from rfl,
    HahnSeries.embDomain_coeff, HahnSeries.toPowerSeries_symm_apply_coeff]

private lemma ofPS_Z3_neg (r : OE3) (n : ℕ) :
    (HahnSeries.ofPowerSeries ℤ (ZMod 3) r).coeff (Int.negSucc n) = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨m, hm⟩
  exact Int.noConfusion hm

private lemma compat_ofPS_OE3 (r : OE3) :
    ofPS (algebraMap OE3 (PowerSeries CircleRing) r) =
      algebraMap E3 (LaurentSeries CircleRing) (algebraMap OE3 E3 r) := by
  ext z
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, ofPS_coeff]
    change PowerSeries.coeff n (PowerSeries.map (algebraMap (ZMod 3) CircleRing) r) =
      algebraMap (ZMod 3) CircleRing ((HahnSeries.ofPowerSeries ℤ (ZMod 3) r).coeff (n : ℤ))
    rw [PowerSeries.coeff_map, ofPS_Z3_coeff]
  | negSucc n =>
    rw [ofPS_neg]
    change 0 = algebraMap (ZMod 3) CircleRing
      ((HahnSeries.ofPowerSeries ℤ (ZMod 3) r).coeff (Int.negSucc n))
    rw [ofPS_Z3_neg, map_zero]

private lemma ofPS_C (r : CircleRing) : ofPS (PowerSeries.C r) = crConst r := by
  ext k
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, ofPS_coeff, PowerSeries.coeff_C]
    simp only [crConst, HahnSeries.coeff_single]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp [hn0]
  | negSucc n =>
    rw [ofPS_neg, crConst, HahnSeries.coeff_single, if_neg (by omega)]

private lemma uE3_pow_mul_coeff (M : ℕ) (g : LaurentSeries CircleRing) (n : ℤ) :
    (algebraMap E3 (LaurentSeries CircleRing) ((algebraMap OE3 E3 PowerSeries.X) ^ M) * g).coeff n =
      g.coeff (n - M) := by
  have hsingle :
      algebraMap E3 (LaurentSeries CircleRing) ((algebraMap OE3 E3 PowerSeries.X) ^ M) =
        HahnSeries.single (M : ℤ) (1 : CircleRing) := by
    have h1 : (algebraMap OE3 E3 PowerSeries.X) = HahnSeries.single (1 : ℤ) (1 : ZMod 3) := by
      ext k
      cases k with
      | ofNat t =>
        rw [Int.ofNat_eq_natCast]
        change (HahnSeries.ofPowerSeries ℤ (ZMod 3) PowerSeries.X).coeff (t : ℤ) =
          (HahnSeries.single (1 : ℤ) (1 : ZMod 3)).coeff (t : ℤ)
        rw [ofPS_Z3_coeff, PowerSeries.coeff_X, HahnSeries.coeff_single]
        by_cases ht1 : t = 1
        · subst ht1; simp
        · simp [ht1]
      | negSucc t =>
        change (HahnSeries.ofPowerSeries ℤ (ZMod 3) PowerSeries.X).coeff (Int.negSucc t) =
          (HahnSeries.single (1 : ℤ) (1 : ZMod 3)).coeff (Int.negSucc t)
        rw [ofPS_Z3_neg, HahnSeries.coeff_single, if_neg (by omega)]
    rw [h1, map_pow]
    have h2 : algebraMap E3 (LaurentSeries CircleRing) (HahnSeries.single 1 (1 : ZMod 3)) =
        HahnSeries.single (1 : ℤ) (1 : CircleRing) := by
      ext k
      change algebraMap (ZMod 3) CircleRing ((HahnSeries.single (1 : ℤ) (1 : ZMod 3)).coeff k) =
        (HahnSeries.single (1 : ℤ) (1 : CircleRing)).coeff k
      rw [HahnSeries.coeff_single, HahnSeries.coeff_single]
      split_ifs <;> simp
    rw [h2, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  rw [hsingle, HahnSeries.coeff_single_mul, one_mul]

private lemma extend_basis_OE3_to_E3 (K : Type*) [Field K] [Algebra E3 K] [Algebra OE3 K]
    [IsScalarTower OE3 E3 K] [Algebra.IsAlgebraic E3 K]
    {ι : Type*} [Fintype ι] (bas : Module.Basis ι OE3 (integralClosure OE3 K)) :
    ∃ basK : Module.Basis ι E3 K, ∀ i : ι, basK i = (bas i : K) := by
  classical
  have hbasK_li : LinearIndependent E3 (fun i : ι => (bas i : K)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors OE3)
      (Finset.univ.image g) id
    have hsm : ∀ i : ι, ∃ a : OE3, algebraMap OE3 E3 a = (s : OE3) • g i := by
      intro i
      obtain ⟨a, ha⟩ := hs (g i) (Finset.mem_image_of_mem g (Finset.mem_univ i))
      exact ⟨a, ha⟩
    choose a ha using hsm
    have hsum0 : ∑ i : ι, a i • bas i = 0 := by
      apply Subtype.ext
      have hcast : ((∑ i : ι, a i • bas i : integralClosure OE3 K) : K) =
          (algebraMap OE3 E3 (s : OE3)) • ∑ i : ι, g i • (bas i : K) := by
        rw [Finset.smul_sum, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h0 : ((a i • bas i : integralClosure OE3 K) : K) = (a i : OE3) • (bas i : K) := rfl
        rw [h0, ← algebraMap_smul E3 (a i) (bas i : K), ha i, Algebra.smul_def (s : OE3) (g i),
          mul_smul]
      rw [hcast, hg, smul_zero]
      rfl
    have ha0 : ∀ i : ι, a i = 0 := Fintype.linearIndependent_iff.mp bas.linearIndependent a hsum0
    intro i
    have hsg0 : (algebraMap OE3 E3 (s : OE3)) * g i = 0 := by
      have h1 := ha i
      rw [ha0 i, map_zero, Algebra.smul_def] at h1
      exact h1.symm
    have hsne : algebraMap OE3 E3 (s : OE3) ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero s.2
        (IsFractionRing.injective OE3 E3 (h0.trans (map_zero (algebraMap OE3 E3)).symm))
    exact (mul_eq_zero.mp hsg0).resolve_left hsne
  have hbasK_span : ⊤ ≤ Submodule.span E3 (Set.range fun i : ι => (bas i : K)) := by
    intro x _
    have hx_int : IsIntegral E3 x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    let p : Polynomial E3 := minpoly E3 x
    have hp_monic : p.Monic := minpoly.monic hx_int
    have hp_eval : Polynomial.aeval x p = 0 := minpoly.aeval E3 x
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors OE3)
      (p.support.image p.coeff) id
    have hd_ne : algebraMap OE3 E3 (d : OE3) ≠ 0 := by
      intro h0
      exact nonZeroDivisors.ne_zero d.2
        (IsFractionRing.injective OE3 E3 (h0.trans (map_zero (algebraMap OE3 E3)).symm))
    have hdx_int : IsIntegral OE3 ((algebraMap OE3 E3 (d : OE3)) • x) := by
      let n : ℕ := p.natDegree
      have hcoeff : ∀ k : ℕ, ∃ c : OE3,
          algebraMap OE3 E3 c = (algebraMap OE3 E3 (d : OE3)) ^ (n - k) * p.coeff k := by
        intro k
        by_cases hkn : k < n
        · by_cases hk0 : p.coeff k = 0
          · exact ⟨0, by simp [hk0]⟩
          · obtain ⟨b, hb⟩ := hd (p.coeff k)
              (Finset.mem_image_of_mem p.coeff (Polynomial.mem_support_iff.mpr hk0))
            refine ⟨(d : OE3) ^ (n - k - 1) * b, ?_⟩
            rw [map_mul, map_pow, hb, id_eq, Algebra.smul_def, ← mul_assoc, ← pow_succ]
            congr 1; congr 1; omega
        · by_cases hke : k = n
          · subst hke
            refine ⟨1, ?_⟩
            simp [n, hp_monic.leadingCoeff]
          · refine ⟨0, ?_⟩
            have hgt : p.natDegree < k := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      choose c hc using hcoeff
      let q : Polynomial OE3 := ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * Polynomial.X ^ k
      have hq_coeff : ∀ k : ℕ, q.coeff k = if k ≤ n then c k else 0 := by
        intro k
        simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hkn : k ≤ n
        · rw [Finset.sum_eq_single k]
          · simp [hkn]
          · intro j _ hjk; simp [hjk.symm]
          · intro hk; exact False.elim (hk (Finset.mem_range.mpr (by omega)))
        · simp only [hkn, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro j hj
          have hjk : j ≠ k := by have := Finset.mem_range.mp hj; omega
          simp [hjk.symm]
      have hq_monic : q.Monic := by
        have hcn : c n = 1 := by
          apply IsFractionRing.injective OE3 E3
          have hpn : p.coeff n = 1 := hp_monic.leadingCoeff
          rw [hc n, Nat.sub_self, pow_zero, one_mul, hpn, map_one]
        have hdeg : q.natDegree = n := by
          apply le_antisymm
          · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro k hk
            rw [hq_coeff k, if_neg (by omega)]
          · refine Polynomial.le_natDegree_of_ne_zero ?_
            rw [hq_coeff n, if_pos le_rfl, hcn]
            exact one_ne_zero
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hq_coeff n, if_pos le_rfl, hcn]
      refine ⟨q, hq_monic, ?_⟩
      change Polynomial.aeval ((algebraMap OE3 E3 (d : OE3)) • x) q = 0
      have heval : Polynomial.aeval ((algebraMap OE3 E3 (d : OE3)) • x) q =
          (algebraMap OE3 E3 (d : OE3)) ^ n • (Polynomial.aeval x p) := by
        simp only [q, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        rw [Polynomial.aeval_eq_sum_range, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
          IsScalarTower.algebraMap_apply OE3 E3 K,
          hc k, map_mul, map_pow, mul_pow, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [mul_comm _ ((algebraMap E3 K (algebraMap OE3 E3 (d : OE3))) ^ k), ← mul_assoc,
          ← pow_add, Nat.add_sub_of_le hkn, map_pow]
      rw [heval, hp_eval, smul_zero]
    let y : integralClosure OE3 K := ⟨(algebraMap OE3 E3 (d : OE3)) • x, hdx_int⟩
    have hy_eq : (y : K) = ∑ i : ι, (algebraMap OE3 E3 (bas.repr y i)) • (bas i : K) := by
      have h1 := (bas.sum_repr y).symm
      have h2 := congrArg (Subtype.val : integralClosure OE3 K → K) h1
      rw [AddSubmonoidClass.coe_finsetSum] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (bas.repr y i : OE3) • (bas i : K) = _
      rw [← algebraMap_smul E3 (bas.repr y i) (bas i : K)]
    have hx_eq : x = ∑ i : ι,
        ((algebraMap OE3 E3 (d : OE3))⁻¹ * algebraMap OE3 E3 (bas.repr y i)) • (bas i : K) := by
      have h1 : (algebraMap OE3 E3 (d : OE3))⁻¹ • (y : K) = x := by
        change (algebraMap OE3 E3 (d : OE3))⁻¹ • ((algebraMap OE3 E3 (d : OE3)) • x) = x
        rw [smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
      rw [← h1, hy_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    rw [hx_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Module.Basis.mk hbasK_li hbasK_span, fun i => Module.Basis.mk_apply _ _ i⟩

private lemma laurent_embedding_and_clear (K : Type*) [Field K] [Algebra E3 K] [Algebra OE3 K]
    [IsScalarTower OE3 E3 K] (OK : Subalgebra OE3 K)
    {ι : Type*} [Fintype ι] (bas : Module.Basis ι OE3 OK) (basK : Module.Basis ι E3 K)
    (hbasK_apply : ∀ i : ι, basK i = (bas i : K)) :
    ∃ (ιA : OK ⊗[OE3] PowerSeries CircleRing →+* K ⊗[E3] LaurentSeries CircleRing)
      (coordA : ι → (OK ⊗[OE3] PowerSeries CircleRing) →ₗ[OE3] PowerSeries CircleRing),
      (∀ (x : OK) (f : PowerSeries CircleRing), ιA (x ⊗ₜ[OE3] f) = (x : K) ⊗ₜ[E3] ofPS f) ∧
      Function.Injective ιA ∧
      (∀ z, ∑ i : ι, bas i ⊗ₜ[OE3] coordA i z = z) ∧
      (∀ (k : ℕ) (z : OK ⊗[OE3] PowerSeries CircleRing) (i : ι),
        coordA i ((((algebraMap OE3 OK PowerSeries.X) ^ k) ⊗ₜ[OE3]
            (1 : PowerSeries CircleRing)) * z) =
          (PowerSeries.X : PowerSeries CircleRing) ^ k * coordA i z) ∧
      (∀ w : K ⊗[E3] LaurentSeries CircleRing, ∃ (M : ℕ) (y : OK ⊗[OE3] PowerSeries CircleRing),
        (((algebraMap OE3 E3 PowerSeries.X) ^ M : E3) • (1 : K)) ⊗ₜ[E3]
          (1 : LaurentSeries CircleRing) * w = ιA y) := by
  let 𝒜 := OK ⊗[OE3] PowerSeries CircleRing
  let SK := K ⊗[E3] LaurentSeries CircleRing
  let okToSK : OK →+* SK :=
    { toFun := fun x => (x : K) ⊗ₜ[E3] (1 : LaurentSeries CircleRing)
      map_one' := rfl
      map_mul' := fun x y => by
        change ((x : K) * (y : K)) ⊗ₜ[E3] (1 : LaurentSeries CircleRing) = _
        rw [alg_tmul_mul_tmul, mul_one]
      map_zero' := by simp
      map_add' := fun x y => by
        change ((x : K) + (y : K)) ⊗ₜ[E3] (1 : LaurentSeries CircleRing) = _
        rw [TensorProduct.add_tmul] }
  let psToSK : PowerSeries CircleRing →+* SK :=
    { toFun := fun f => (1 : K) ⊗ₜ[E3] ofPS f
      map_one' := by rw [map_one]; rfl
      map_mul' := fun f g => by rw [map_mul, alg_tmul_mul_tmul, mul_one]; rfl
      map_zero' := by simp
      map_add' := fun f g => by rw [map_add, TensorProduct.tmul_add] }
  have hcompat_lift : ∀ r : OE3,
      okToSK (algebraMap OE3 OK r) = psToSK (algebraMap OE3 (PowerSeries CircleRing) r) := by
    intro r
    change (algebraMap OE3 K r) ⊗ₜ[E3] (1 : LaurentSeries CircleRing) =
      (1 : K) ⊗ₜ[E3] ofPS (algebraMap OE3 (PowerSeries CircleRing) r)
    rw [compat_ofPS_OE3 r, IsScalarTower.algebraMap_apply OE3 E3 K]
    have hL : (algebraMap E3 K (algebraMap OE3 E3 r)) ⊗ₜ[E3] (1 : LaurentSeries CircleRing) =
        (algebraMap OE3 E3 r) • ((1 : K) ⊗ₜ[E3] (1 : LaurentSeries CircleRing)) := by
      rw [← mul_one (algebraMap E3 K (algebraMap OE3 E3 r)), ← Algebra.smul_def,
        TensorProduct.smul_tmul']
    have hR : (1 : K) ⊗ₜ[E3] (algebraMap E3 (LaurentSeries CircleRing) (algebraMap OE3 E3 r)) =
        (algebraMap OE3 E3 r) • ((1 : K) ⊗ₜ[E3] (1 : LaurentSeries CircleRing)) := by
      rw [← mul_one (algebraMap E3 (LaurentSeries CircleRing) (algebraMap OE3 E3 r)),
        ← Algebra.smul_def, TensorProduct.tmul_smul]
    rw [hL, hR]
  obtain ⟨ιA, hιA_lift⟩ := tensor_ringHom_lift okToSK psToSK hcompat_lift
  have hιA_tmul : ∀ (x : OK) (f : PowerSeries CircleRing),
      ιA (x ⊗ₜ[OE3] f) = (x : K) ⊗ₜ[E3] ofPS f := by
    intro x f
    rw [hιA_lift]
    change ((x : K) ⊗ₜ[E3] (1 : LaurentSeries CircleRing)) * ((1 : K) ⊗ₜ[E3] ofPS f) = _
    rw [alg_tmul_mul_tmul, mul_one, one_mul]
  let coordA (i : ι) : 𝒜 →ₗ[OE3] PowerSeries CircleRing :=
    TensorProduct.lift
      { toFun := fun x =>
          { toFun := fun f => (bas.repr x i) • f
            map_add' := fun f g => smul_add _ f g
            map_smul' := fun r f => by dsimp; rw [smul_comm] }
        map_add' := fun x y => by ext f; simp [add_smul]
        map_smul' := fun r x => by ext f; simp [mul_smul] }
  let coordK (i : ι) : SK →ₗ[E3] LaurentSeries CircleRing :=
    TensorProduct.lift
      { toFun := fun x =>
          { toFun := fun f => (basK.repr x i) • f
            map_add' := fun f g => smul_add _ f g
            map_smul' := fun r f => by dsimp; rw [smul_comm] }
        map_add' := fun x y => by ext f; simp [add_smul]
        map_smul' := fun r x => by ext f; simp [mul_smul] }
  have hsum_coordA : ∀ z : 𝒜, ∑ i : ι, bas i ⊗ₜ[OE3] coordA i z = z := by
    intro z
    refine TensorProduct.induction_on z ?_ ?_ ?_
    · simp
    · intro x f
      calc ∑ i : ι, bas i ⊗ₜ[OE3] ((bas.repr x i) • f)
          = ∑ i : ι, ((bas.repr x i) • bas i) ⊗ₜ[OE3] f := by
            refine Finset.sum_congr rfl fun i _ => (TensorProduct.smul_tmul _ _ _).symm
        _ = (∑ i : ι, (bas.repr x i) • bas i) ⊗ₜ[OE3] f := by rw [TensorProduct.sum_tmul]
        _ = x ⊗ₜ[OE3] f := by rw [bas.sum_repr x]
    · intro z1 z2 hz1 hz2
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hz1, hz2]
  have hsum_coordK : ∀ w : SK, ∑ i : ι, basK i ⊗ₜ[E3] coordK i w = w := by
    intro w
    refine TensorProduct.induction_on w ?_ ?_ ?_
    · simp
    · intro x f
      calc ∑ i : ι, basK i ⊗ₜ[E3] ((basK.repr x i) • f)
          = ∑ i : ι, ((basK.repr x i) • basK i) ⊗ₜ[E3] f := by
            refine Finset.sum_congr rfl fun i _ => (TensorProduct.smul_tmul _ _ _).symm
        _ = (∑ i : ι, (basK.repr x i) • basK i) ⊗ₜ[E3] f := by rw [TensorProduct.sum_tmul]
        _ = x ⊗ₜ[E3] f := by rw [basK.sum_repr x]
    · intro w1 w2 hw1 hw2
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hw1, hw2]
  have hcoordK_ιA : ∀ (i : ι) (z : 𝒜), coordK i (ιA z) = ofPS (coordA i z) := by
    intro i z
    refine TensorProduct.induction_on z ?_ ?_ ?_
    · simp
    · intro x f
      rw [hιA_tmul]
      change (basK.repr (x : K) i) • ofPS f = ofPS ((bas.repr x i) • f)
      have hrepr : basK.repr (x : K) i = algebraMap OE3 E3 (bas.repr x i) := by
        have hx : (x : K) = ∑ j : ι, (algebraMap OE3 E3 (bas.repr x j)) • basK j := by
          have h1 := congrArg (Subtype.val : OK → K) (bas.sum_repr x).symm
          rw [AddSubmonoidClass.coe_finsetSum] at h1
          rw [h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hbasK_apply j]
          change (bas.repr x j : OE3) • (bas j : K) = _
          rw [← algebraMap_smul E3 (bas.repr x j) (bas j : K)]
        rw [hx, map_sum, Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Finsupp.single_eq_of_ne (Ne.symm hji)]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hrepr, Algebra.smul_def, Algebra.smul_def, map_mul, compat_ofPS_OE3]
      rfl
    · intro z1 z2 hz1 hz2
      rw [map_add, map_add, map_add, map_add, hz1, hz2]
  have hιA_inj : Function.Injective ιA := by
    intro z1 z2 h12
    rw [← hsum_coordA z1, ← hsum_coordA z2]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    apply ofPS_inj
    rw [← hcoordK_ιA i z1, ← hcoordK_ιA i z2, h12]
  have hcoordA_u_pow : ∀ (k : ℕ) (z : 𝒜) (i : ι),
      coordA i ((((algebraMap OE3 OK PowerSeries.X) ^ k) ⊗ₜ[OE3]
          (1 : PowerSeries CircleRing)) * z) =
        (PowerSeries.X : PowerSeries CircleRing) ^ k * coordA i z := by
    intro k z i
    refine TensorProduct.induction_on z ?_ ?_ ?_
    · simp
    · intro x f
      rw [alg_tmul_mul_tmul, one_mul]
      change bas.repr ((algebraMap OE3 OK PowerSeries.X) ^ k * x) i • f =
        PowerSeries.X ^ k * (bas.repr x i • f)
      have hsm : (algebraMap OE3 OK PowerSeries.X) ^ k * x =
          ((PowerSeries.X : OE3) ^ k) • x := by rw [Algebra.smul_def, map_pow]
      rw [hsm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
      rw [Algebra.smul_def, map_pow]
      congr 1
      change (PowerSeries.map (algebraMap (ZMod 3) CircleRing) PowerSeries.X) ^ k =
        PowerSeries.X ^ k
      rw [PowerSeries.map_X]
    · intro z1 z2 hz1 hz2
      rw [mul_add, map_add, map_add, mul_add, hz1, hz2]
  have hclear_u : ∀ w : SK, ∃ (M : ℕ) (y : 𝒜),
      (((algebraMap OE3 E3 PowerSeries.X) ^ M : E3) • (1 : K)) ⊗ₜ[E3]
        (1 : LaurentSeries CircleRing) * w = ιA y := by
    intro w
    let M : ℕ := Finset.univ.sup fun i : ι => Int.toNat (-(coordK i w).order)
    have hM_le : ∀ i : ι, -(coordK i w).order ≤ (M : ℤ) := by
      intro i
      have h1 : Int.toNat (-(coordK i w).order) ≤ M :=
        Finset.le_sup (f := fun j : ι => Int.toNat (-(coordK j w).order)) (Finset.mem_univ i)
      omega
    let f : ι → PowerSeries CircleRing := fun i =>
      PowerSeries.mk fun n =>
        (algebraMap E3 (LaurentSeries CircleRing) ((algebraMap OE3 E3 PowerSeries.X) ^ M) *
          coordK i w).coeff (n : ℤ)
    refine ⟨M, ∑ i : ι, bas i ⊗ₜ[OE3] f i, ?_⟩
    rw [map_sum]
    have hLHS : (((algebraMap OE3 E3 PowerSeries.X) ^ M : E3) • (1 : K)) ⊗ₜ[E3]
          (1 : LaurentSeries CircleRing) * w =
        ∑ i : ι, basK i ⊗ₜ[E3]
          (algebraMap E3 (LaurentSeries CircleRing) ((algebraMap OE3 E3 PowerSeries.X) ^ M) *
            coordK i w) := by
      conv_lhs => rw [← hsum_coordK w]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [alg_tmul_mul_tmul, one_mul, smul_mul_assoc, one_mul,
        TensorProduct.smul_tmul, Algebra.smul_def]; rfl
    rw [hLHS]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hιA_tmul, ← hbasK_apply i]
    congr 1
    ext k
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, ofPS_coeff]
      simp [f]
    | negSucc n =>
      rw [ofPS_neg, uE3_pow_mul_coeff]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      have := hM_le i
      omega
  exact ⟨ιA, coordA, hιA_tmul, hιA_inj, hsum_coordA, hcoordA_u_pow, hclear_u⟩

private def phiMv_of_alpha (F : Type) [Field F] [Algebra (ZMod 3) F] (αF : F) :
    MvPolynomial (Fin 2) (ZMod 3) →ₐ[ZMod 3] LaurentPolynomial F :=
  MvPolynomial.aeval (fun i : Fin 2 =>
    if i = 0 then -(LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))
    else LaurentPolynomial.C αF * (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)))

private lemma phiMv_ker_of_alpha (F : Type) [Field F] [Algebra (ZMod 3) F] (αF : F)
    (hαF_sq : αF ^ 2 = -1) (h3F : (3 : F) = 0) :
    ∀ p ∈ circleIdeal, phiMv_of_alpha F αF p = 0 := by
  intro p hp
  rw [circleIdeal, Ideal.mem_span_singleton] at hp
  obtain ⟨q, rfl⟩ := hp
  rw [map_mul]
  have h0 : phiMv_of_alpha F αF (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) = 0 := by
    simp only [phiMv_of_alpha, map_sub, map_add, map_pow, map_one, MvPolynomial.aeval_X,
      ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
    have hαC : (LaurentPolynomial.C αF) ^ 2 = -1 := by
      rw [← map_pow, hαF_sq, map_neg, map_one]
    have hTmul : LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1 : ℤ) =
        (1 : LaurentPolynomial F) := by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
    have h3LP : (3 : LaurentPolynomial F) = 0 := by
      rw [← map_ofNat LaurentPolynomial.C 3, h3F, map_zero]
    have hexp :
        (-(LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))) ^ 2 +
          (LaurentPolynomial.C αF * (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))) ^ 2 - 1 =
        4 * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) - 1 +
          (LaurentPolynomial.C αF ^ 2 + 1) *
            (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ 2 := by ring
    rw [hexp, hαC, neg_add_cancel, zero_mul, add_zero, hTmul, mul_one]
    have : (4 : LaurentPolynomial F) - 1 = 3 := by norm_num
    rw [this, h3LP]
  rw [h0, zero_mul]

private def phiR_of_alpha (F : Type) [Field F] [Algebra (ZMod 3) F] (αF : F)
    (hαF_sq : αF ^ 2 = -1) (h3F : (3 : F) = 0) :
    CircleRing →ₐ[ZMod 3] LaurentPolynomial F :=
  Ideal.Quotient.liftₐ circleIdeal (phiMv_of_alpha F αF) (phiMv_ker_of_alpha F αF hαF_sq h3F)

private lemma phiR_of_alpha_X (F : Type) [Field F] [Algebra (ZMod 3) F] (αF : F)
    (hαF_sq : αF ^ 2 = -1) (h3F : (3 : F) = 0) :
    phiR_of_alpha F αF hαF_sq h3F crX = -(LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) := by
  change phiMv_of_alpha F αF (MvPolynomial.X 0) = _
  simp [phiMv_of_alpha]

private lemma phiR_of_alpha_Y (F : Type) [Field F] [Algebra (ZMod 3) F] (αF : F)
    (hαF_sq : αF ^ 2 = -1) (h3F : (3 : F) = 0) :
    phiR_of_alpha F αF hαF_sq h3F crY =
      LaurentPolynomial.C αF * (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) := by
  change phiMv_of_alpha F αF (MvPolynomial.X 1) = _
  simp [phiMv_of_alpha]

private lemma fTensorToLP_injective (F : Type) [Field F] [Algebra (ZMod 3) F] (αF : F)
    (hαF_sq : αF ^ 2 = -1) (h3F : (3 : F) = 0) :
    Function.Injective
      (Algebra.TensorProduct.lift (Algebra.ofId F (LaurentPolynomial F))
        (phiR_of_alpha F αF hαF_sq h3F) (fun _ _ => Commute.all _ _)) := by
  let phiR := phiR_of_alpha F αF hαF_sq h3F
  let fTensorToLP : F ⊗[ZMod 3] CircleRing →ₐ[F] LaurentPolynomial F :=
    Algebra.TensorProduct.lift (Algebra.ofId F (LaurentPolynomial F)) phiR
      (fun _ _ => Commute.all _ _)
  let uFT_val : F ⊗[ZMod 3] CircleRing := 1 ⊗ₜ[ZMod 3] crX + αF ⊗ₜ[ZMod 3] crY
  let uFT_inv : F ⊗[ZMod 3] CircleRing := 1 ⊗ₜ[ZMod 3] crX - αF ⊗ₜ[ZMod 3] crY
  have huFT_mul : uFT_val * uFT_inv = 1 := by
    dsimp [uFT_val, uFT_inv]
    rw [mul_sub, add_mul, add_mul, cr_tmul_mul_tmul, cr_tmul_mul_tmul,
      cr_tmul_mul_tmul, cr_tmul_mul_tmul, one_mul, mul_one, one_mul]
    have hsq : αF * αF = -1 := by rw [← sq, hαF_sq]
    rw [hsq, TensorProduct.neg_tmul, show crY * crX = crX * crY from mul_comm _ _]
    have hcancel :
        (1 : F) ⊗ₜ[ZMod 3] (crX * crX) + αF ⊗ₜ[ZMod 3] (crX * crY) -
          (αF ⊗ₜ[ZMod 3] (crX * crY) + -((1 : F) ⊗ₜ[ZMod 3] (crY * crY))) =
        (1 : F) ⊗ₜ[ZMod 3] (crX * crX) + (1 : F) ⊗ₜ[ZMod 3] (crY * crY) := by abel
    rw [hcancel, ← TensorProduct.tmul_add, ← sq, ← sq, crX_sq_add_crY_sq]; rfl
  let uFT : (F ⊗[ZMod 3] CircleRing)ˣ :=
    ⟨uFT_val, uFT_inv, huFT_mul, by rw [mul_comm]; exact huFT_mul⟩
  let uPow : ℤ → F ⊗[ZMod 3] CircleRing := fun k => ((uFT ^ k : (F ⊗[ZMod 3] CircleRing)ˣ) : _)
  let lpToFTensor : LaurentPolynomial F →ₐ[F] F ⊗[ZMod 3] CircleRing :=
    { toFun := fun p => p.coeff.sum fun k a => (a ⊗ₜ[ZMod 3] (1 : CircleRing)) * uPow k
      map_one' := by
        rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
          Finsupp.sum_single_index (by simp)]
        simp [uPow]; rfl
      map_zero' := by simp
      map_add' := fun p q => by
        change (p.coeff + q.coeff).sum _ = _
        rw [Finsupp.sum_add_index (fun _ _ => by simp) (fun _ _ _ _ => by
          rw [TensorProduct.add_tmul, add_mul])]
      map_mul' := fun p q => by
        rw [Finsupp.sum_mul]
        have hR : ∀ k a,
            ((a ⊗ₜ[ZMod 3] (1 : CircleRing)) * uPow k) *
              (q.coeff.sum fun l b => (b ⊗ₜ[ZMod 3] (1 : CircleRing)) * uPow l) =
            q.coeff.sum fun l b => ((a * b) ⊗ₜ[ZMod 3] (1 : CircleRing)) * uPow (k + l) := by
          intro k a
          rw [Finsupp.mul_sum]
          refine Finsupp.sum_congr fun l _ => ?_
          have hpow : uPow (k + l) = uPow k * uPow l := by dsimp [uPow]; rw [zpow_add]; rfl
          have htm : (a * q.coeff l) ⊗ₜ[ZMod 3] (1 : CircleRing) =
              (a ⊗ₜ[ZMod 3] (1 : CircleRing)) * (q.coeff l ⊗ₜ[ZMod 3] (1 : CircleRing)) := by
            rw [cr_tmul_mul_tmul, mul_one]
          rw [hpow, htm]; ring
        simp_rw [hR]
        let S : Finset ℤ := p.coeff.support.biUnion fun k => q.coeff.support.image fun l => k + l
        have hsub : (p * q).coeff.support ⊆ S := by
          intro m hm
          have hne : (p * q).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
          rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hne
          obtain ⟨k, hk, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [Finsupp.sum] at hne2
          obtain ⟨l, hl, hne3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
          have hkl : k + l = m := by by_contra h; exact hne3 (if_neg h)
          exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr ⟨l, hl, hkl⟩⟩
        rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => by simp)]
        have hterm : ∀ m ∈ S, ((p * q).coeff m ⊗ₜ[ZMod 3] (1 : CircleRing)) * uPow m =
            ∑ k ∈ p.coeff.support, ∑ l ∈ q.coeff.support,
              if k + l = m then ((p.coeff k * q.coeff l) ⊗ₜ[ZMod 3] (1 : CircleRing)) * uPow (k + l)
              else 0 := by
          intro m _
          rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, TensorProduct.sum_tmul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finsupp.sum, TensorProduct.sum_tmul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs with hkl
          · subst hkl; rfl
          · simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.sum_ite_eq S (k + l)]
        have hmemS : k + l ∈ S :=
          Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr ⟨l, hl, rfl⟩⟩
        simp [hmemS]
      commutes' := fun a => by
        dsimp [LaurentPolynomial.C]
        rw [Finsupp.sum_single_index (by simp)]
        simp [uPow] }
  have hlp_apply : ∀ p : LaurentPolynomial F,
      lpToFTensor p = p.coeff.sum fun k a => (a ⊗ₜ[ZMod 3] (1 : CircleRing)) * uPow k :=
    fun _ => rfl
  have hlpToFT_C : ∀ a : F, lpToFTensor (LaurentPolynomial.C a) = a ⊗ₜ[ZMod 3] 1 := fun a =>
    lpToFTensor.commutes a
  have hlpToFT_T1 : lpToFTensor (LaurentPolynomial.T 1) = uFT_val := by
    rw [hlp_apply]
    dsimp [LaurentPolynomial.T]
    rw [Finsupp.sum_single_index (by simp)]
    simp only [uPow, zpow_one]
    exact one_mul uFT_val
  have hlpToFT_Tneg1 : lpToFTensor (LaurentPolynomial.T (-1)) = uFT_inv := by
    rw [hlp_apply]
    dsimp [LaurentPolynomial.T]
    rw [Finsupp.sum_single_index (by simp)]
    simp only [uPow, zpow_neg_one]
    exact one_mul uFT_inv
  have hleft : ∀ z : F ⊗[ZMod 3] CircleRing, lpToFTensor (fTensorToLP z) = z := by
    intro z
    refine TensorProduct.induction_on z ?_ ?_ ?_
    · simp
    · intro a r
      have htmul : a ⊗ₜ[ZMod 3] r = a • ((1 : F) ⊗ₜ[ZMod 3] r) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [htmul, map_smul, map_smul]
      congr 1
      obtain ⟨p, rfl⟩ := mkCR_surjective r
      have h1 : fTensorToLP (1 ⊗ₜ[ZMod 3] mkCR p) = phiMv_of_alpha F αF p := by
        dsimp [fTensorToLP]
        rw [← AddMonoidAlgebra.one_def, one_mul]; rfl
      rw [h1]
      let g1 : MvPolynomial (Fin 2) (ZMod 3) →ₐ[ZMod 3] F ⊗[ZMod 3] CircleRing :=
        (lpToFTensor.restrictScalars (ZMod 3)).comp (phiMv_of_alpha F αF)
      let g2 : MvPolynomial (Fin 2) (ZMod 3) →ₐ[ZMod 3] F ⊗[ZMod 3] CircleRing :=
        (Algebra.TensorProduct.includeRight (R := ZMod 3) (A := F) (B := CircleRing)).comp mkCR
      change g1 p = g2 p
      have hge : g1 = g2 := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · change g1 (MvPolynomial.X 0) = g2 (MvPolynomial.X 0)
          simp only [g1, g2, AlgHom.comp_apply, AlgHom.coe_restrictScalars', phiMv_of_alpha,
            MvPolynomial.aeval_X, ↓reduceIte, map_neg, map_add, hlpToFT_T1, hlpToFT_Tneg1,
            Algebra.TensorProduct.includeRight_apply]
          change -(uFT_val + uFT_inv) = 1 ⊗ₜ[ZMod 3] crX
          have h3T : (3 : F ⊗[ZMod 3] CircleRing) = 0 := by
            rw [← map_ofNat (algebraMap F (F ⊗[ZMod 3] CircleRing)) 3, h3F, map_zero]
          have h2 : (-2 : F ⊗[ZMod 3] CircleRing) = 1 := by
            have : (-2 : F ⊗[ZMod 3] CircleRing) + 3 = 1 := by norm_num
            rw [h3T, add_zero] at this; exact this
          calc -(uFT_val + uFT_inv)
              = (-2 : F ⊗[ZMod 3] CircleRing) * (1 ⊗ₜ[ZMod 3] crX) := by
                dsimp [uFT_val, uFT_inv]; ring
            _ = 1 ⊗ₜ[ZMod 3] crX := by rw [h2, one_mul]
        · change g1 (MvPolynomial.X 1) = g2 (MvPolynomial.X 1)
          simp only [g1, g2, AlgHom.comp_apply, AlgHom.coe_restrictScalars', phiMv_of_alpha,
            MvPolynomial.aeval_X, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, map_mul, map_sub,
            hlpToFT_C, hlpToFT_T1, hlpToFT_Tneg1, Algebra.TensorProduct.includeRight_apply]
          change (αF ⊗ₜ[ZMod 3] (1 : CircleRing)) * (uFT_val - uFT_inv) = 1 ⊗ₜ[ZMod 3] crY
          have h3T : (3 : F ⊗[ZMod 3] CircleRing) = 0 := by
            rw [← map_ofNat (algebraMap F (F ⊗[ZMod 3] CircleRing)) 3, h3F, map_zero]
          have h2 : (-2 : F ⊗[ZMod 3] CircleRing) = 1 := by
            have : (-2 : F ⊗[ZMod 3] CircleRing) + 3 = 1 := by norm_num
            rw [h3T, add_zero] at this; exact this
          have hsub : uFT_val - uFT_inv =
              (2 : F ⊗[ZMod 3] CircleRing) * (αF ⊗ₜ[ZMod 3] crY) := by
            dsimp [uFT_val, uFT_inv]; ring
          rw [hsub]
          have hαmul : (αF ⊗ₜ[ZMod 3] (1 : CircleRing)) * (αF ⊗ₜ[ZMod 3] crY) =
              -(1 ⊗ₜ[ZMod 3] crY) := by
            rw [cr_tmul_mul_tmul, one_mul, ← sq, hαF_sq, TensorProduct.neg_tmul]
          calc (αF ⊗ₜ[ZMod 3] (1 : CircleRing)) *
                  ((2 : F ⊗[ZMod 3] CircleRing) * (αF ⊗ₜ[ZMod 3] crY))
              = (2 : F ⊗[ZMod 3] CircleRing) *
                  ((αF ⊗ₜ[ZMod 3] (1 : CircleRing)) * (αF ⊗ₜ[ZMod 3] crY)) := by ring
            _ = (-2 : F ⊗[ZMod 3] CircleRing) * (1 ⊗ₜ[ZMod 3] crY) := by rw [hαmul]; ring
            _ = 1 ⊗ₜ[ZMod 3] crY := by rw [h2, one_mul]
      rw [hge]
    · intro z1 z2 hz1 hz2
      rw [map_add, map_add, hz1, hz2]
  exact Function.LeftInverse.injective hleft

private def invTHom_of_sigma {F : Type*} [Field F] (σF : F ≃+* F) :
    LaurentPolynomial F →+* LaurentPolynomial F where
  toFun p := p.coeff.sum fun k a => AddMonoidAlgebra.single (-k) (σF a)
  map_one' := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp), neg_zero, map_one]
  map_zero' := by simp
  map_add' p q := by
    change (p.coeff + q.coeff).sum _ = _
    rw [Finsupp.sum_add_index (fun _ _ => by simp) (fun _ _ _ _ => by
      rw [map_add, AddMonoidAlgebra.single_add])]
  map_mul' p q := by
    rw [Finsupp.sum_mul]
    have hR : ∀ k a, AddMonoidAlgebra.single (-k) (σF a) *
        (q.coeff.sum fun l b => AddMonoidAlgebra.single (-l) (σF b)) =
        q.coeff.sum fun l b => AddMonoidAlgebra.single (-(k + l)) (σF (a * b)) := by
      intro k a
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun l _ => ?_
      rw [AddMonoidAlgebra.single_mul_single, map_mul, neg_add]
    simp_rw [hR]
    let S : Finset ℤ := p.coeff.support.biUnion fun k => q.coeff.support.image fun l => k + l
    have hsub : (p * q).coeff.support ⊆ S := by
      intro m hm
      have hne : (p * q).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hne
      obtain ⟨k, hk, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finsupp.sum] at hne2
      obtain ⟨l, hl, hne3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
      have hkl : k + l = m := by by_contra h; exact hne3 (if_neg h)
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr ⟨l, hl, hkl⟩⟩
    rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => by simp)]
    have hterm : ∀ m ∈ S, AddMonoidAlgebra.single (-m) (σF ((p * q).coeff m)) =
        ∑ k ∈ p.coeff.support, ∑ l ∈ q.coeff.support,
          if k + l = m then AddMonoidAlgebra.single (-(k + l)) (σF (p.coeff k * q.coeff l))
          else 0 := by
      intro m _
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, map_sum,
        show AddMonoidAlgebra.single (-m) = AddMonoidAlgebra.lsingle (R := F) (-m) from rfl,
        map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with hkl
      · subst hkl; rfl
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_ite_eq S (k + l)]
    have hmemS : k + l ∈ S :=
      Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr ⟨l, hl, rfl⟩⟩
    simp [hmemS]

private lemma invTHom_C {F : Type*} [Field F] (σF : F ≃+* F) (a : F) :
    invTHom_of_sigma σF (LaurentPolynomial.C a) = LaurentPolynomial.C (σF a) := by
  have hC : ∀ x : F, LaurentPolynomial.C x = AddMonoidAlgebra.single (0 : ℤ) x := fun _ => rfl
  rw [hC, hC]
  change ((AddMonoidAlgebra.single (0 : ℤ) a : LaurentPolynomial F).coeff.sum
      fun k b => AddMonoidAlgebra.single (-k) (σF b)) = AddMonoidAlgebra.single (0 : ℤ) (σF a)
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), neg_zero]

private lemma invTHom_T {F : Type*} [Field F] (σF : F ≃+* F) (n : ℤ) :
    invTHom_of_sigma σF (LaurentPolynomial.T n) = LaurentPolynomial.T (-n) := by
  dsimp [invTHom_of_sigma, LaurentPolynomial.T]
  rw [Finsupp.sum_single_index (by simp), map_one]

private lemma invTHom_phiR (F : Type) [Field F] [Algebra (ZMod 3) F] (αF : F)
    (hαF_sq : αF ^ 2 = -1) (h3F : (3 : F) = 0) (σF : F ≃+* F)
    (hσF_αF : σF αF = -αF)
    (hσF_Z3 : ∀ c : ZMod 3, σF (algebraMap (ZMod 3) F c) = algebraMap (ZMod 3) F c)
    (r : CircleRing) :
    invTHom_of_sigma σF (phiR_of_alpha F αF hαF_sq h3F r) = phiR_of_alpha F αF hαF_sq h3F r := by
  obtain ⟨p, rfl⟩ := mkCR_surjective r
  let invT := invTHom_of_sigma σF
  let h1 : MvPolynomial (Fin 2) (ZMod 3) →ₐ[ZMod 3] LaurentPolynomial F :=
    { toRingHom := invT.comp (phiMv_of_alpha F αF).toRingHom
      commutes' := fun c => by
        change invT (phiMv_of_alpha F αF (algebraMap (ZMod 3) _ c)) = _
        rw [AlgHom.commutes]
        change invT (LaurentPolynomial.C (algebraMap (ZMod 3) F c)) =
          LaurentPolynomial.C (algebraMap (ZMod 3) F c)
        rw [invTHom_C, hσF_Z3] }
  change h1 p = phiMv_of_alpha F αF p
  have heq : h1 = phiMv_of_alpha F αF := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change h1 (MvPolynomial.X 0) = phiMv_of_alpha F αF (MvPolynomial.X 0)
      simp only [h1, AlgHom.coe_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, phiMv_of_alpha, MvPolynomial.aeval_X, ↓reduceIte, map_neg,
        map_add, invT, invTHom_T, neg_neg]
      rw [add_comm]
    · change h1 (MvPolynomial.X 1) = phiMv_of_alpha F αF (MvPolynomial.X 1)
      simp only [h1, AlgHom.coe_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, phiMv_of_alpha, MvPolynomial.aeval_X,
        (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, map_mul, map_sub, invT, invTHom_C, invTHom_T,
        hσF_αF, neg_neg, map_neg]
      ring
  rw [heq]

private lemma z3_algebra_basis_package (R : Type) [CommRing R] [Algebra (ZMod 3) R] :
    ∃ (ιR : Type) (b : ιR → R) (repr : R → (ιR →₀ ZMod 3)),
      (∀ r1 r2 : R, repr (r1 + r2) = repr r1 + repr r2) ∧
      (∀ (c : ZMod 3) (r : R), repr (algebraMap (ZMod 3) R c * r) = c • repr r) ∧
      (∀ r : R, (repr r).sum (fun j c => algebraMap (ZMod 3) R c * b j) = r) ∧
      (∀ j : ιR, repr (b j) = Finsupp.single j 1) := by
  let basR := Module.Basis.ofVectorSpace (ZMod 3) R
  refine ⟨_, basR, fun r => basR.repr r, fun r1 r2 => map_add basR.repr r1 r2,
    fun c r => by dsimp; rw [← Algebra.smul_def, map_smul], fun r => ?_, fun j => basR.repr_self j⟩
  have h : (basR.repr r).sum (fun j c => c • basR j) = r := by
    simpa [Finsupp.linearCombination_apply] using basR.linearCombination_repr r
  simpa [Algebra.smul_def] using h

private lemma residue_red_package (OK : Type) [CommRing OK] [IsDomain OK] [IsLocalRing OK]
    [Algebra OE3 OK] {ι : Type} [Fintype ι] (bas : Module.Basis ι OE3 OK)
    (coordA : ι → (OK ⊗[OE3] PowerSeries CircleRing) →ₗ[OE3] PowerSeries CircleRing)
    (hsum_coordA : ∀ z, ∑ i : ι, bas i ⊗ₜ[OE3] coordA i z = z)
    (π αO : OK) (σO : OK ≃ₐ[OE3] OK)
    (hu_mem : algebraMap OE3 OK PowerSeries.X ∈ IsLocalRing.maximalIdeal OK)
    (hspan_π : Ideal.span {π} = IsLocalRing.maximalIdeal OK)
    (hπ_dvd_u : π ∣ algebraMap OE3 OK PowerSeries.X)
    (hαO_sq : αO ^ 2 = -1) (hσO_αO : σO αO = -αO) :
    ∃ (F : Type) (_ : Field F) (mkF : OK →+* F) (σF : F ≃+* F)
      (red : OK ⊗[OE3] PowerSeries CircleRing →+* LaurentPolynomial F)
      (invT : LaurentPolynomial F →+* LaurentPolynomial F),
      (∀ z, red z = 0 ↔ (π ⊗ₜ[OE3] (1 : PowerSeries CircleRing)) ∣ z) ∧
      (∀ z, red (Algebra.TensorProduct.map σO.toAlgHom
        (AlgHom.id OE3 (PowerSeries CircleRing)) z) = invT (red z)) ∧
      (∀ x : OK, red (x ⊗ₜ[OE3] 1) = LaurentPolynomial.C (mkF x)) ∧
      (∀ u : OKˣ, mkF (u : OK) ≠ 0) ∧
      (red ((1 : OK) ⊗ₜ[OE3] PowerSeries.C crX + αO ⊗ₜ[OE3] PowerSeries.C crY) =
        LaurentPolynomial.T 1) ∧
      (∀ (c : F) (m : ℤ), invT (LaurentPolynomial.C c * LaurentPolynomial.T m) =
        LaurentPolynomial.C (σF c) * LaurentPolynomial.T (-m)) := by
  classical
  let 𝒜 := OK ⊗[OE3] PowerSeries CircleRing
  let m : Ideal OK := IsLocalRing.maximalIdeal OK
  let uOE : OE3 := PowerSeries.X
  let uOK : OK := algebraMap OE3 OK uOE
  let πA : 𝒜 := π ⊗ₜ[OE3] 1
  have hπ_mem_m : π ∈ m := by
    change π ∈ IsLocalRing.maximalIdeal OK
    rw [← hspan_π]; exact Ideal.subset_span rfl
  have hσO_mem_m : ∀ x : OK, x ∈ m → σO x ∈ m := by
    intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    intro hu
    apply hx
    obtain ⟨u, hu_eq⟩ := hu
    exact ⟨Units.map σO.symm.toMonoidHom u, by
      change σO.symm (u : OK) = x; rw [hu_eq, σO.symm_apply_apply]⟩
  have hσO_symm_mem_m : ∀ x : OK, x ∈ m → σO.symm x ∈ m := by
    intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    intro hu
    apply hx
    obtain ⟨u, hu_eq⟩ := hu
    exact ⟨Units.map σO.toMonoidHom u, by
      change σO (u : OK) = x; rw [hu_eq, σO.apply_symm_apply]⟩
  let F := OK ⧸ m
  have _ : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal OK
  let _ : Field F := Ideal.Quotient.field m
  let mkF : OK →+* F := Ideal.Quotient.mk m
  let αF : F := mkF αO
  have hαF_sq : αF ^ 2 = -1 := by
    change mkF αO ^ 2 = -1
    rw [← map_pow, hαO_sq, map_neg, map_one]
  have h3F : (3 : F) = 0 := by
    have h3OK : (3 : OK) = 0 := by
      rw [← map_ofNat (algebraMap OE3 OK) 3, three_eq_zero_OE3, map_zero]
    rw [← map_ofNat mkF 3, h3OK, map_zero]
  let _ : Algebra (ZMod 3) F :=
    (mkF.comp ((algebraMap OE3 OK).comp (algebraMap (ZMod 3) OE3))).toAlgebra
  let σFHom : F →+* F :=
    Ideal.Quotient.lift m (mkF.comp σO.toRingHom) fun a ha =>
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hσO_mem_m a ha)
  let σFInv : F →+* F :=
    Ideal.Quotient.lift m (mkF.comp σO.symm.toRingHom) fun a ha =>
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hσO_symm_mem_m a ha)
  let σF : F ≃+* F :=
    { toFun := σFHom
      invFun := σFInv
      left_inv := fun q => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        change mkF (σO.symm (σO x)) = mkF x
        rw [σO.symm_apply_apply]
      right_inv := fun q => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        change mkF (σO (σO.symm x)) = mkF x
        rw [σO.apply_symm_apply]
      map_mul' := σFHom.map_mul
      map_add' := σFHom.map_add }
  have hσF_mk : ∀ x : OK, σF (mkF x) = mkF (σO x) := fun _ => rfl
  have hσF_αF : σF αF = -αF := by
    change mkF (σO αO) = -mkF αO
    rw [hσO_αO, map_neg]
  have hσF_Z3 : ∀ c : ZMod 3, σF (algebraMap (ZMod 3) F c) = algebraMap (ZMod 3) F c := by
    intro c
    change mkF (σO (algebraMap OE3 OK (algebraMap (ZMod 3) OE3 c))) = _
    rw [AlgEquiv.commutes]
    rfl
  let phiR : CircleRing →ₐ[ZMod 3] LaurentPolynomial F := phiR_of_alpha F αF hαF_sq h3F
  have hOE_to_LP : ∀ r : OE3,
      LaurentPolynomial.C (mkF (algebraMap OE3 OK r)) =
        phiR (PowerSeries.constantCoeff (algebraMap OE3 (PowerSeries CircleRing) r)) := by
    intro r
    have hsplit : r = PowerSeries.C (PowerSeries.constantCoeff r) +
        PowerSeries.X * (PowerSeries.mk fun n => PowerSeries.coeff (n + 1) r) := by
      ext n
      cases n with
      | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
      | succ n => simp [PowerSeries.coeff_succ_X_mul]
    have huF : mkF uOK = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hu_mem
    have hLHS : mkF (algebraMap OE3 OK r) =
        algebraMap (ZMod 3) F (PowerSeries.constantCoeff r) := by
      conv_lhs => rw [hsplit]
      rw [map_add, map_mul, map_add, map_mul, huF, zero_mul, add_zero]
      rfl
    have hRHS : PowerSeries.constantCoeff (algebraMap OE3 (PowerSeries CircleRing) r) =
        algebraMap (ZMod 3) CircleRing (PowerSeries.constantCoeff r) := by
      change PowerSeries.constantCoeff (PowerSeries.map (algebraMap (ZMod 3) CircleRing) r) = _
      exact MvPowerSeries.constantCoeff_map (algebraMap (ZMod 3) CircleRing) r
    rw [hLHS, hRHS, phiR.commutes]
    rfl
  let okToLP : OK →+* LaurentPolynomial F := LaurentPolynomial.C.comp mkF
  let psToLP : PowerSeries CircleRing →+* LaurentPolynomial F :=
    phiR.toRingHom.comp PowerSeries.constantCoeff
  obtain ⟨red, hred_lift⟩ := tensor_ringHom_lift okToLP psToLP hOE_to_LP
  have hred_tmul : ∀ (x : OK) (f : PowerSeries CircleRing),
      red (x ⊗ₜ[OE3] f) = LaurentPolynomial.C (mkF x) * phiR (PowerSeries.constantCoeff f) :=
    fun x f => hred_lift x f
  let fTensorToLP : F ⊗[ZMod 3] CircleRing →ₐ[F] LaurentPolynomial F :=
    Algebra.TensorProduct.lift (Algebra.ofId F (LaurentPolynomial F)) phiR
      (fun _ _ => Commute.all _ _)
  have hFTensor_inj : Function.Injective fTensorToLP :=
    fTensorToLP_injective F αF hαF_sq h3F
  have hred_eq_zero_iff : ∀ z : 𝒜, red z = 0 ↔ πA ∣ z := by
    intro z
    constructor
    · intro hrz
      let f : ι → PowerSeries CircleRing := fun i => coordA i z
      let tail : ι → PowerSeries CircleRing := fun i =>
        PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (f i)
      let zConst : 𝒜 := ∑ i : ι, bas i ⊗ₜ[OE3] PowerSeries.C (PowerSeries.constantCoeff (f i))
      let zTail : 𝒜 := ∑ i : ι, bas i ⊗ₜ[OE3] tail i
      have hz_split : z = zConst + (uOK ⊗ₜ[OE3] 1) * zTail := by
        rw [← hsum_coordA z, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [alg_tmul_mul_tmul, one_mul]
        have hsm : (uOK * bas i) ⊗ₜ[OE3] tail i = bas i ⊗ₜ[OE3] (PowerSeries.X * tail i) := by
          have h1 : uOK * bas i = uOE • bas i := (Algebra.smul_def uOE (bas i)).symm
          rw [h1, TensorProduct.smul_tmul, Algebra.smul_def]
          congr 1
          change PowerSeries.map (algebraMap (ZMod 3) CircleRing) PowerSeries.X * tail i = _
          rw [PowerSeries.map_X]
        rw [hsm, ← TensorProduct.tmul_add]
        congr 1
        ext n
        cases n with
        | zero => simp [f, tail, PowerSeries.coeff_zero_eq_constantCoeff]
        | succ n => simp [f, tail, PowerSeries.coeff_succ_X_mul]
      obtain ⟨uQuot, huQuot⟩ := hπ_dvd_u
      have hu_dvd : πA ∣ (uOK ⊗ₜ[OE3] 1) * zTail := by
        refine ⟨(uQuot ⊗ₜ[OE3] 1) * zTail, ?_⟩
        rw [← mul_assoc, alg_tmul_mul_tmul, mul_one, ← huQuot]
      have hred_u : red (uOK ⊗ₜ[OE3] 1) = 0 := by
        rw [hred_tmul, map_one, map_one, mul_one]
        have : mkF uOK = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hu_mem
        rw [this, map_zero]
      have hred_const : red zConst = 0 := by
        have := hrz
        rw [hz_split, map_add, map_mul, hred_u, zero_mul, add_zero] at this
        exact this
      obtain ⟨ιR, bR, reprR, haddR, hsmulR, hsumR, hselfR⟩ := z3_algebra_basis_package CircleRing
      let rC : ι → CircleRing := fun i => PowerSeries.constantCoeff (f i)
      let J : Finset ιR := Finset.univ.biUnion fun i : ι => (reprR (rC i)).support
      let cOK : ιR → OK := fun j => ∑ i : ι, (PowerSeries.C ((reprR (rC i)) j) : OE3) • bas i
      have hzConst_eq : zConst = ∑ j ∈ J, cOK j ⊗ₜ[OE3] PowerSeries.C (bR j) := by
        have h1 : ∀ i : ι, PowerSeries.C (rC i) =
            ∑ j ∈ J, (PowerSeries.C ((reprR (rC i)) j) : OE3) • PowerSeries.C (bR j) := by
          intro i
          have hsum := (hsumR (rC i)).symm
          have hsub : (reprR (rC i)).support ⊆ J :=
            Finset.subset_biUnion_of_mem
              (fun k : ι => (reprR (rC k)).support) (Finset.mem_univ i)
          rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => by simp)] at hsum
          conv_lhs => rw [hsum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.smul_def, map_mul]
          congr 1
          change PowerSeries.C (algebraMap (ZMod 3) CircleRing ((reprR (rC i)) j)) =
            PowerSeries.map (algebraMap (ZMod 3) CircleRing)
              (PowerSeries.C ((reprR (rC i)) j))
          rw [PowerSeries.map_C]
        calc zConst = ∑ i : ι, bas i ⊗ₜ[OE3]
                (∑ j ∈ J, (PowerSeries.C ((reprR (rC i)) j) : OE3) •
                  PowerSeries.C (bR j)) := by
              refine Finset.sum_congr rfl fun i _ => by rw [← h1 i]
          _ = ∑ i : ι, ∑ j ∈ J,
                ((PowerSeries.C ((reprR (rC i)) j) : OE3) • bas i) ⊗ₜ[OE3]
                  PowerSeries.C (bR j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [TensorProduct.tmul_sum]
              refine Finset.sum_congr rfl fun j _ => (TensorProduct.smul_tmul _ _ _).symm
          _ = ∑ j ∈ J, cOK j ⊗ₜ[OE3] PowerSeries.C (bR j) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => (TensorProduct.sum_tmul _ _ _).symm
      have hFT_zero : fTensorToLP (∑ j ∈ J, (mkF (cOK j)) ⊗ₜ[ZMod 3] bR j) = 0 := by
        rw [← hred_const, hzConst_eq, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hred_tmul, PowerSeries.constantCoeff_C]
        rfl
      have hsum_zero : ∑ j ∈ J, (mkF (cOK j)) ⊗ₜ[ZMod 3] bR j = 0 :=
        hFTensor_inj (hFT_zero.trans (map_zero fTensorToLP).symm)
      have hcOK_dvd : ∀ j ∈ J, π ∣ cOK j := by
        intro j hj
        let proj : F ⊗[ZMod 3] CircleRing →ₗ[ZMod 3] F :=
          TensorProduct.lift
            { toFun := fun a =>
                { toFun := fun r => a * algebraMap (ZMod 3) F (reprR r j)
                  map_add' := fun r1 r2 => by rw [haddR, Finsupp.add_apply, map_add, mul_add]
                  map_smul' := fun c r => by
                    dsimp
                    rw [Algebra.smul_def c r, hsmulR, Finsupp.coe_smul, Pi.smul_apply,
                      smul_eq_mul, map_mul, Algebra.smul_def]
                    ring }
              map_add' := fun a1 a2 => by ext r; simp [add_mul]
              map_smul' := fun c a => by
                ext r
                dsimp
                rw [Algebra.smul_def, Algebra.smul_def, mul_assoc] }
        have hproj0 := congrArg proj hsum_zero
        rw [map_sum, map_zero, Finset.sum_eq_single j] at hproj0
        · change mkF (cOK j) * algebraMap (ZMod 3) F (reprR (bR j) j) = 0 at hproj0
          rw [hselfR j, Finsupp.single_eq_same, map_one, mul_one] at hproj0
          have hc_m : cOK j ∈ m := (Ideal.Quotient.eq_zero_iff_mem).mp hproj0
          change cOK j ∈ IsLocalRing.maximalIdeal OK at hc_m
          rw [← hspan_π, Ideal.mem_span_singleton] at hc_m
          exact hc_m
        · intro k _ hkj
          change mkF (cOK k) * algebraMap (ZMod 3) F (reprR (bR k) j) = 0
          rw [hselfR k, Finsupp.single_eq_of_ne (Ne.symm hkj), map_zero, mul_zero]
        · intro hjn; exact False.elim (hjn hj)
      have hzConst_dvd : πA ∣ zConst := by
        rw [hzConst_eq]
        refine Finset.dvd_sum fun j hj => ?_
        obtain ⟨d, hd⟩ := hcOK_dvd j hj
        refine ⟨d ⊗ₜ[OE3] PowerSeries.C (bR j), ?_⟩
        rw [alg_tmul_mul_tmul, one_mul, ← hd]
      rw [hz_split]
      exact dvd_add hzConst_dvd hu_dvd
    · rintro ⟨w, rfl⟩
      rw [map_mul, hred_tmul, map_one, map_one, mul_one]
      have : mkF π = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hπ_mem_m
      rw [this, map_zero, zero_mul]
  let invT : LaurentPolynomial F →+* LaurentPolynomial F := invTHom_of_sigma σF
  have hinvT_phiR : ∀ r : CircleRing, invT (phiR r) = phiR r := fun r =>
    invTHom_phiR F αF hαF_sq h3F σF hσF_αF hσF_Z3 r
  have hred_σA : ∀ z : 𝒜,
      red (Algebra.TensorProduct.map σO.toAlgHom (AlgHom.id OE3 (PowerSeries CircleRing)) z) =
        invT (red z) := by
    intro z
    refine TensorProduct.induction_on z ?_ ?_ ?_
    · simp
    · intro x f
      change red (σO x ⊗ₜ[OE3] f) = invT (red (x ⊗ₜ[OE3] f))
      rw [hred_tmul, hred_tmul, map_mul, invTHom_C, hσF_mk, hinvT_phiR]
    · intro z1 z2 hz1 hz2
      rw [map_add, map_add, map_add, map_add, hz1, hz2]
  have hred_one : ∀ x : OK, red (x ⊗ₜ[OE3] 1) = LaurentPolynomial.C (mkF x) := fun x => by
    rw [hred_tmul, map_one, map_one, mul_one]
  have hmkF_unit : ∀ u : OKˣ, mkF (u : OK) ≠ 0 := by
    intro u h0
    have h1 : mkF ((u : OK) * ((u⁻¹ : OKˣ) : OK)) = 0 := by rw [map_mul, h0, zero_mul]
    rw [Units.mul_inv, map_one] at h1
    exact one_ne_zero h1
  have hred_T0A : red ((1 : OK) ⊗ₜ[OE3] PowerSeries.C crX + αO ⊗ₜ[OE3] PowerSeries.C crY) =
      LaurentPolynomial.T 1 := by
    rw [map_add, hred_tmul, hred_tmul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
      map_one, map_one, one_mul, phiR_of_alpha_X, phiR_of_alpha_Y]
    have hαC : (LaurentPolynomial.C αF) ^ 2 = -1 := by
      rw [← map_pow, hαF_sq, map_neg, map_one]
    have h3LP : (3 : LaurentPolynomial F) = 0 := by
      rw [← map_ofNat LaurentPolynomial.C 3, h3F, map_zero]
    have h2 : (-2 : LaurentPolynomial F) = 1 := by
      have : (-2 : LaurentPolynomial F) + 3 = 1 := by norm_num
      rw [h3LP, add_zero] at this; exact this
    calc -(LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) +
            LaurentPolynomial.C αF *
              (LaurentPolynomial.C αF * (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)))
        = -(LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) +
            (LaurentPolynomial.C αF) ^ 2 * (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) := by
          ring
      _ = (-2 : LaurentPolynomial F) * LaurentPolynomial.T 1 := by rw [hαC]; ring
      _ = LaurentPolynomial.T 1 := by rw [h2, one_mul]
  have hinvT_mon : ∀ (c : F) (m : ℤ),
      invT (LaurentPolynomial.C c * LaurentPolynomial.T m) =
        LaurentPolynomial.C (σF c) * LaurentPolynomial.T (-m) := fun c m => by
    rw [map_mul, invTHom_C, invTHom_T]
  exact ⟨F, inferInstance, mkF, σF, red, invT, hred_eq_zero_iff, hred_σA, hred_one, hmkF_unit,
    hred_T0A, hinvT_mon⟩

private lemma uniformizer_and_galois_on_OK (K : Type) [Field K] [Algebra E3 K]
    [Algebra OE3 K] [IsScalarTower OE3 E3 K] [FiniteDimensional E3 K] [Algebra.IsSeparable E3 K]
    (σK : K ≃ₐ[E3] K) (αK : K) (hαK : αK ^ 2 = -1) (hσK : σK αK = -αK) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Module.Basis ι OE3 (integralClosure OE3 K))
      (_ : IsLocalRing (integralClosure OE3 K))
      (π : integralClosure OE3 K) (e : ℕ) (wUnit : (integralClosure OE3 K)ˣ)
      (αO : integralClosure OE3 K) (σO : integralClosure OE3 K ≃ₐ[OE3] integralClosure OE3 K)
      (vUnit : (integralClosure OE3 K)ˣ),
      algebraMap OE3 E3 PowerSeries.X ≠ 0 ∧
      algebraMap OE3 (integralClosure OE3 K) PowerSeries.X ≠ 0 ∧
      algebraMap OE3 (integralClosure OE3 K) PowerSeries.X ∈
        IsLocalRing.maximalIdeal (integralClosure OE3 K) ∧
      Ideal.span {π} = IsLocalRing.maximalIdeal (integralClosure OE3 K) ∧
      π ∣ algebraMap OE3 (integralClosure OE3 K) PowerSeries.X ∧
      algebraMap OE3 (integralClosure OE3 K) PowerSeries.X ∣ π ^ e ∧
      algebraMap OE3 (integralClosure OE3 K) PowerSeries.X = (wUnit : _) * π ^ e ∧
      (αO : K) = αK ∧ αO ^ 2 = -1 ∧
      (∀ x : integralClosure OE3 K, (σO x : K) = σK (x : K)) ∧
      σO αO = -αO ∧ σO π = (vUnit : _) * π := by
  classical
  let OK := integralClosure OE3 K
  have hded : IsDedekindDomain OK := IsIntegralClosure.isDedekindDomain OE3 E3 K OK
  have hnoeth : IsNoetherian OE3 OK := IsIntegralClosure.isNoetherian OE3 E3 K OK
  have hfin : Module.Finite OE3 OK := Module.IsNoetherian.finite OE3 OK
  have _ : NoZeroSMulDivisors OE3 OK := ⟨fun {r x} h => by
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.mp h with hr | hx
    · left
      have hK0 : algebraMap OE3 K r = 0 := congrArg Subtype.val hr
      rw [IsScalarTower.algebraMap_apply OE3 E3 K] at hK0
      have hE0 : algebraMap OE3 E3 r = 0 :=
        (RingHom.injective (algebraMap E3 K)) (hK0.trans (map_zero (algebraMap E3 K)).symm)
      exact IsFractionRing.injective OE3 E3 (hE0.trans (map_zero (algebraMap OE3 E3)).symm)
    · right; exact hx⟩
  have hfree : Module.Free OE3 OK := Module.free_of_finite_type_torsion_free'
  have hloc : IsLocalRing OK := isLocalRing_of_hensel_char3 OK
  let ι := Module.Free.ChooseBasisIndex OE3 OK
  let bas : Module.Basis ι OE3 OK := Module.Free.chooseBasis OE3 OK
  let uOE : OE3 := PowerSeries.X
  let uOK : OK := algebraMap OE3 OK uOE
  let uE3 : E3 := algebraMap OE3 E3 uOE
  have huE3_ne : uE3 ≠ 0 := by
    intro h0
    have hX0 : uOE = 0 := IsFractionRing.injective OE3 E3 (h0.trans (map_zero _).symm)
    exact (one_ne_zero : (1 : ZMod 3) ≠ 0) (by simpa [uOE] using congrArg (PowerSeries.coeff 1) hX0)
  have hu_ne : uOK ≠ 0 := by
    intro h0
    have hK : algebraMap OE3 K uOE = 0 := congrArg Subtype.val h0
    rw [IsScalarTower.algebraMap_apply OE3 E3 K] at hK
    exact huE3_ne ((RingHom.injective (algebraMap E3 K))
      (hK.trans (map_zero (algebraMap E3 K)).symm))
  have hu_mem : uOK ∈ IsLocalRing.maximalIdeal OK := by
    have hcomap : ((IsLocalRing.maximalIdeal OK).comap (algebraMap OE3 OK)).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (IsLocalRing.maximalIdeal OK)
    change uOE ∈ (IsLocalRing.maximalIdeal OK).comap (algebraMap OE3 OK)
    rw [IsLocalRing.eq_maximalIdeal hcomap]
    exact uOE_mem_maxIdeal
  obtain ⟨π, e, _, hspan_π, hπ_dvd_u, hu_dvd_πe, wUnit, hwUnit⟩ :=
    exists_uniformizer_abstract OK uOK hu_ne hu_mem
  have hαO_mem : αK ∈ integralClosure OE3 K := by
    refine ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by decide : 2 ≠ 0), ?_⟩
    simp [hαK]
  let αO : OK := ⟨αK, hαO_mem⟩
  have hαO_sq : αO ^ 2 = -1 := by apply Subtype.ext; simpa [αO] using hαK
  have hσK_mem : ∀ x : OK, σK (x : K) ∈ integralClosure OE3 K := by
    intro x
    obtain ⟨p, hp_monic, hp_eval⟩ := x.2
    refine ⟨p, hp_monic, ?_⟩
    change Polynomial.aeval ((σK.toAlgHom.restrictScalars OE3) (x : K)) p = 0
    rw [Polynomial.aeval_algHom_apply (σK.toAlgHom.restrictScalars OE3) (x : K) p]
    change σK (Polynomial.eval₂ (algebraMap OE3 K) (x : K) p) = 0
    rw [hp_eval, map_zero]
  have hσK_symm_mem : ∀ x : OK, σK.symm (x : K) ∈ integralClosure OE3 K := by
    intro x
    obtain ⟨p, hp_monic, hp_eval⟩ := x.2
    refine ⟨p, hp_monic, ?_⟩
    change Polynomial.aeval ((σK.symm.toAlgHom.restrictScalars OE3) (x : K)) p = 0
    rw [Polynomial.aeval_algHom_apply (σK.symm.toAlgHom.restrictScalars OE3) (x : K) p]
    change σK.symm (Polynomial.eval₂ (algebraMap OE3 K) (x : K) p) = 0
    rw [hp_eval, map_zero]
  let σO : OK ≃ₐ[OE3] OK :=
    { toFun := fun x => ⟨σK (x : K), hσK_mem x⟩
      invFun := fun x => ⟨σK.symm (x : K), hσK_symm_mem x⟩
      left_inv := fun x => Subtype.ext (σK.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (σK.apply_symm_apply _)
      map_mul' := fun x y => Subtype.ext (map_mul σK _ _)
      map_add' := fun x y => Subtype.ext (map_add σK _ _)
      commutes' := fun r => by
        apply Subtype.ext
        change σK (algebraMap OE3 K r) = algebraMap OE3 K r
        rw [IsScalarTower.algebraMap_apply OE3 E3 K, AlgEquiv.commutes] }
  have hσO_αO : σO αO = -αO := by apply Subtype.ext; simpa [σO, αO] using hσK
  have hσO_mem_m : ∀ x : OK, x ∈ IsLocalRing.maximalIdeal OK →
      σO x ∈ IsLocalRing.maximalIdeal OK := by
    intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    intro hu
    apply hx
    obtain ⟨u, hu_eq⟩ := hu
    exact ⟨Units.map σO.symm.toMonoidHom u, by
      change σO.symm (u : OK) = x; rw [hu_eq, σO.symm_apply_apply]⟩
  have hσO_symm_mem_m : ∀ x : OK, x ∈ IsLocalRing.maximalIdeal OK →
      σO.symm x ∈ IsLocalRing.maximalIdeal OK := by
    intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    intro hu
    apply hx
    obtain ⟨u, hu_eq⟩ := hu
    exact ⟨Units.map σO.toMonoidHom u, by
      change σO (u : OK) = x; rw [hu_eq, σO.apply_symm_apply]⟩
  have hπ_mem_m : π ∈ IsLocalRing.maximalIdeal OK := by
    rw [← hspan_π]; exact Ideal.subset_span rfl
  have hπ_dvd_σπ : π ∣ σO π :=
    Ideal.mem_span_singleton.mp (hspan_π.symm ▸ hσO_mem_m π hπ_mem_m)
  have hσπ_dvd_π : σO π ∣ π := by
    have hdvd : π ∣ σO.symm π :=
      Ideal.mem_span_singleton.mp (hspan_π.symm ▸ hσO_symm_mem_m π hπ_mem_m)
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨σO t, ?_⟩
    have h1 := congrArg σO ht
    rw [σO.apply_symm_apply, map_mul] at h1
    exact h1
  obtain ⟨vUnit, hvUnit⟩ := associated_of_dvd_dvd hπ_dvd_σπ hσπ_dvd_π
  have hσO_π : σO π = (vUnit : OK) * π := by rw [← hvUnit, mul_comm]
  exact ⟨ι, inferInstance, bas, hloc, π, e, wUnit, αO, σO, vUnit, huE3_ne, hu_ne, hu_mem,
    hspan_π, hπ_dvd_u, hu_dvd_πe, hwUnit, rfl, hαO_sq, fun _ => rfl, hσO_αO, hσO_π⟩

private lemma piA_cancel_and_norm (K : Type) [Field K] [Algebra E3 K]
    [Algebra OE3 K] [IsScalarTower OE3 E3 K] (OK : Subalgebra OE3 K) [IsLocalRing OK]
    {ι : Type} [Fintype ι] (bas : Module.Basis ι OE3 OK)
    (π : OK) (e : ℕ) (wUnit : OKˣ)
    (huE3_ne : algebraMap OE3 E3 PowerSeries.X ≠ 0)
    (hu_ne : algebraMap OE3 OK PowerSeries.X ≠ 0)
    (hu_mem : algebraMap OE3 OK PowerSeries.X ∈ IsLocalRing.maximalIdeal OK)
    (hspan_π : Ideal.span {π} = IsLocalRing.maximalIdeal OK)
    (hu_dvd_πe : algebraMap OE3 OK PowerSeries.X ∣ π ^ e)
    (hwUnit : algebraMap OE3 OK PowerSeries.X = (wUnit : OK) * π ^ e)
    (ιA : OK ⊗[OE3] PowerSeries CircleRing →+* K ⊗[E3] LaurentSeries CircleRing)
    (coordA : ι → (OK ⊗[OE3] PowerSeries CircleRing) →ₗ[OE3] PowerSeries CircleRing)
    (hιA_tmul : ∀ (x : OK) (f : PowerSeries CircleRing), ιA (x ⊗ₜ[OE3] f) = (x : K) ⊗ₜ[E3] ofPS f)
    (hιA_inj : Function.Injective ιA)
    (hsum_coordA : ∀ z, ∑ i : ι, bas i ⊗ₜ[OE3] coordA i z = z)
    (hcoordA_u_pow : ∀ (k : ℕ) (z : OK ⊗[OE3] PowerSeries CircleRing) (i : ι),
      coordA i ((((algebraMap OE3 OK PowerSeries.X) ^ k) ⊗ₜ[OE3]
          (1 : PowerSeries CircleRing)) * z) =
        (PowerSeries.X : PowerSeries CircleRing) ^ k * coordA i z)
    (hclear_u : ∀ w : K ⊗[E3] LaurentSeries CircleRing,
      ∃ (M : ℕ) (y : OK ⊗[OE3] PowerSeries CircleRing),
        (((algebraMap OE3 E3 PowerSeries.X) ^ M : E3) • (1 : K)) ⊗ₜ[E3]
          (1 : LaurentSeries CircleRing) * w = ιA y) :
    let πA : OK ⊗[OE3] PowerSeries CircleRing := π ⊗ₜ[OE3] 1
    (∀ (k : ℕ) (x y : OK ⊗[OE3] PowerSeries CircleRing), πA ^ k * x = πA ^ k * y → x = y) ∧
    (∀ w : K ⊗[E3] LaurentSeries CircleRing, w ≠ 0 →
      ∃ (a r : ℕ) (z0 : OK ⊗[OE3] PowerSeries CircleRing),
        ιA (πA ^ a) * w = ιA (πA ^ r) * ιA z0 ∧ ¬ πA ∣ z0) := by
  classical
  let uOE : OE3 := PowerSeries.X
  let uOK : OK := algebraMap OE3 OK uOE
  let uE3 : E3 := algebraMap OE3 E3 uOE
  let 𝒜 := OK ⊗[OE3] PowerSeries CircleRing
  let SK := K ⊗[E3] LaurentSeries CircleRing
  let πA : 𝒜 := π ⊗ₜ[OE3] 1
  have hπA_pow : ∀ r : ℕ, πA ^ r = (π ^ r) ⊗ₜ[OE3] (1 : PowerSeries CircleRing) := by
    intro r
    induction r with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ r ih => rw [pow_succ, ih, alg_tmul_mul_tmul, pow_succ, mul_one]
  have hπA_nz : ∀ z : 𝒜, πA * z = 0 → z = 0 := by
    intro z hz
    apply hιA_inj
    rw [map_zero]
    have h1 : ιA πA * ιA z = 0 := by rw [← map_mul, hz, map_zero]
    have hπK_ne : (π : K) ≠ 0 := by
      intro h0
      have hπ0 : π = 0 := Subtype.ext h0
      have hbot : IsLocalRing.maximalIdeal OK = ⊥ := by
        rw [← hspan_π, hπ0, Ideal.span_singleton_eq_bot.mpr rfl]
      exact hu_ne (Ideal.mem_bot.mp (hbot ▸ hu_mem))
    have hunit : IsUnit (ιA πA) := by
      refine ⟨⟨ιA πA, (π : K)⁻¹ ⊗ₜ[E3] 1, ?_, ?_⟩, rfl⟩
      · rw [hιA_tmul, map_one, alg_tmul_mul_tmul, mul_inv_cancel₀ hπK_ne, mul_one]; rfl
      · rw [hιA_tmul, map_one, alg_tmul_mul_tmul, inv_mul_cancel₀ hπK_ne, mul_one]; rfl
    exact hunit.mul_right_eq_zero.mp h1
  have hπA_pow_cancel : ∀ (k : ℕ) (x y : 𝒜), πA ^ k * x = πA ^ k * y → x = y := by
    intro k x y hxy
    induction k with
    | zero => simpa using hxy
    | succ k ih =>
      apply ih
      have hsub : πA * (πA ^ k * x - πA ^ k * y) = 0 := by
        calc πA * (πA ^ k * x - πA ^ k * y)
            = πA ^ (k + 1) * x - πA ^ (k + 1) * y := by ring
          _ = 0 := sub_eq_zero.mpr hxy
      exact sub_eq_zero.mp (hπA_nz _ hsub)
  have hinter_π : ∀ z : 𝒜, (∀ r : ℕ, πA ^ r ∣ z) → z = 0 := by
    intro z hz
    rw [← hsum_coordA z]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hci : coordA i z = 0 := by
      ext t
      obtain ⟨y, hy⟩ := hz (e * (t + 1))
      obtain ⟨q, hq⟩ := hu_dvd_πe
      have hpow_eq : π ^ (e * (t + 1)) = uOK ^ (t + 1) * q ^ (t + 1) := by
        rw [pow_mul, hq, mul_pow]
      have hz_u : z = ((uOK ^ (t + 1)) ⊗ₜ[OE3] (1 : PowerSeries CircleRing)) *
          (((q ^ (t + 1)) ⊗ₜ[OE3] (1 : PowerSeries CircleRing)) * y) := by
        rw [hy, hπA_pow, hpow_eq, ← mul_assoc, alg_tmul_mul_tmul, mul_one]
      rw [hz_u, hcoordA_u_pow]
      exact (powerSeries_dvd_X_pow_iff _ (t + 1)).mp ⟨_, rfl⟩ t (Nat.lt_succ_self t)
    rw [hci, TensorProduct.tmul_zero]
  have hfactor_π : ∀ z : 𝒜, z ≠ 0 → ∃ (r : ℕ) (z0 : 𝒜), z = πA ^ r * z0 ∧ ¬ πA ∣ z0 := by
    intro z hz0
    have hnotall : ¬ ∀ r : ℕ, πA ^ r ∣ z := fun h => hz0 (hinter_π z h)
    push Not at hnotall
    let r1 := Nat.find hnotall
    have hr1_not : ¬ πA ^ r1 ∣ z := Nat.find_spec hnotall
    have hr1_pos : 0 < r1 := by
      by_contra h0
      have hr0 : r1 = 0 := by omega
      exact hr1_not (by rw [hr0, pow_zero]; exact one_dvd z)
    obtain ⟨z0, hz0_eq⟩ := not_not.mp (Nat.find_min hnotall (by omega : r1 - 1 < r1))
    refine ⟨r1 - 1, z0, hz0_eq, ?_⟩
    rintro ⟨z1, rfl⟩
    apply hr1_not
    refine ⟨z1, ?_⟩
    rw [hz0_eq, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hr1_pos]
  have hnorm_in_A : ∀ w : SK, w ≠ 0 →
      ∃ (a r : ℕ) (z0 : 𝒜),
        ιA (πA ^ a) * w = ιA (πA ^ r) * ιA z0 ∧ ¬ πA ∣ z0 := by
    intro w hw0
    obtain ⟨M, y, hy⟩ := hclear_u w
    have hpow_u : ((uE3 ^ M : E3) • (1 : K)) ⊗ₜ[E3] (1 : LaurentSeries CircleRing) =
        ιA ((uOK ^ M) ⊗ₜ[OE3] 1) := by
      rw [hιA_tmul, map_one]
      congr 1
      rw [SubmonoidClass.coe_pow, Algebra.smul_def, mul_one]
      change algebraMap E3 K ((algebraMap OE3 E3 uOE) ^ M) = (algebraMap OE3 K uOE) ^ M
      rw [map_pow, IsScalarTower.algebraMap_apply OE3 E3 K]
    have hy_ne : y ≠ 0 := by
      intro hy0
      rw [hy0, map_zero] at hy
      have hu_unit :
          IsUnit (((uE3 ^ M : E3) • (1 : K)) ⊗ₜ[E3] (1 : LaurentSeries CircleRing)) := by
        refine ⟨⟨((uE3 ^ M : E3) • (1 : K)) ⊗ₜ[E3] 1,
          ((uE3 ^ M)⁻¹ • (1 : K)) ⊗ₜ[E3] 1, ?_, ?_⟩, rfl⟩
        · rw [alg_tmul_mul_tmul, mul_one, smul_mul_assoc, mul_smul_comm,
            one_mul, smul_smul, mul_inv_cancel₀ (pow_ne_zero M huE3_ne), one_smul]; rfl
        · rw [alg_tmul_mul_tmul, mul_one, smul_mul_assoc, mul_smul_comm,
            one_mul, smul_smul, inv_mul_cancel₀ (pow_ne_zero M huE3_ne), one_smul]; rfl
      exact hw0 (hu_unit.mul_right_eq_zero.mp hy)
    let wInvM : 𝒜 := (((wUnit⁻¹ : OKˣ) : OK) ^ M) ⊗ₜ[OE3] (1 : PowerSeries CircleRing)
    let y' : 𝒜 := wInvM * y
    have hy'_ne : y' ≠ 0 := by
      intro h0
      have h1 : ((((wUnit : OKˣ) : OK) ^ M) ⊗ₜ[OE3] (1 : PowerSeries CircleRing)) * y' = 0 := by
        rw [h0, mul_zero]
      rw [← mul_assoc, alg_tmul_mul_tmul, mul_one, ← mul_pow,
        Units.mul_inv, one_pow] at h1
      have h1' : (1 : 𝒜) * y = 0 := h1
      rw [one_mul] at h1'
      exact hy_ne h1'
    have hy'_eq : ιA (πA ^ (e * M)) * w = ιA y' := by
      have h1 : ιA wInvM * (ιA ((uOK ^ M) ⊗ₜ[OE3] 1) * w) = ιA wInvM * ιA y := by
        rw [← hpow_u, hy]
      rw [← mul_assoc, ← map_mul, ← map_mul] at h1
      have hprod : wInvM * ((uOK ^ M) ⊗ₜ[OE3] 1) = πA ^ (e * M) := by
        dsimp [wInvM, uOK, uOE]
        rw [hπA_pow, alg_tmul_mul_tmul, mul_one, hwUnit, mul_pow,
          ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul, pow_mul]
      rw [hprod] at h1
      exact h1
    obtain ⟨r, z0, hz0_eq, hz0_ndvd⟩ := hfactor_π y' hy'_ne
    refine ⟨e * M, r, z0, ?_, hz0_ndvd⟩
    rw [hy'_eq, hz0_eq, map_mul]
  exact ⟨hπA_pow_cancel, hnorm_in_A⟩

private lemma no_finite_galois_solution_from_package (K : Type) [Field K] [Algebra E3 K]
    [Algebra OE3 K] [IsScalarTower OE3 E3 K] (OK : Subalgebra OE3 K) [IsLocalRing OK]
    {ι : Type} [Fintype ι] (bas : Module.Basis ι OE3 OK)
    (σK : K ≃ₐ[E3] K) (αK : K) (bK bK_inv : K ⊗[E3] LaurentSeries CircleRing)
    (hbK_mul : bK * bK_inv = 1)
    (hσK_bK : Algebra.TensorProduct.map σK.toAlgHom (AlgHom.id E3 (LaurentSeries CircleRing)) bK =
      bK * ((1 : K) ⊗ₜ[E3] crConst crX + αK ⊗ₜ[E3] crConst crY))
    (π : OK) (e : ℕ) (wUnit : OKˣ) (αO : OK) (σO : OK ≃ₐ[OE3] OK) (vUnit : OKˣ)
    (huE3_ne : algebraMap OE3 E3 PowerSeries.X ≠ 0)
    (hu_ne : algebraMap OE3 OK PowerSeries.X ≠ 0)
    (hu_mem : algebraMap OE3 OK PowerSeries.X ∈ IsLocalRing.maximalIdeal OK)
    (hspan_π : Ideal.span {π} = IsLocalRing.maximalIdeal OK)
    (hu_dvd_πe : algebraMap OE3 OK PowerSeries.X ∣ π ^ e)
    (hwUnit : algebraMap OE3 OK PowerSeries.X = (wUnit : OK) * π ^ e)
    (hαO_val : (αO : K) = αK) (hσO_val : ∀ x : OK, (σO x : K) = σK (x : K))
    (hσO_π : σO π = (vUnit : OK) * π)
    (ιA : OK ⊗[OE3] PowerSeries CircleRing →+* K ⊗[E3] LaurentSeries CircleRing)
    (coordA : ι → (OK ⊗[OE3] PowerSeries CircleRing) →ₗ[OE3] PowerSeries CircleRing)
    (hιA_tmul : ∀ (x : OK) (f : PowerSeries CircleRing), ιA (x ⊗ₜ[OE3] f) = (x : K) ⊗ₜ[E3] ofPS f)
    (hιA_inj : Function.Injective ιA)
    (hsum_coordA : ∀ z, ∑ i : ι, bas i ⊗ₜ[OE3] coordA i z = z)
    (hcoordA_u_pow : ∀ (k : ℕ) (z : OK ⊗[OE3] PowerSeries CircleRing) (i : ι),
      coordA i ((((algebraMap OE3 OK PowerSeries.X) ^ k) ⊗ₜ[OE3]
          (1 : PowerSeries CircleRing)) * z) =
        (PowerSeries.X : PowerSeries CircleRing) ^ k * coordA i z)
    (hclear_u : ∀ w : K ⊗[E3] LaurentSeries CircleRing,
      ∃ (M : ℕ) (y : OK ⊗[OE3] PowerSeries CircleRing),
        (((algebraMap OE3 E3 PowerSeries.X) ^ M : E3) • (1 : K)) ⊗ₜ[E3]
          (1 : LaurentSeries CircleRing) * w = ιA y)
    (F : Type) [Field F] (mkF : OK →+* F) (σF : F ≃+* F)
    (red : OK ⊗[OE3] PowerSeries CircleRing →+* LaurentPolynomial F)
    (invT : LaurentPolynomial F →+* LaurentPolynomial F)
    (hred_eq_zero_iff : ∀ z, red z = 0 ↔ (π ⊗ₜ[OE3] (1 : PowerSeries CircleRing)) ∣ z)
    (hred_σA : ∀ z, red (Algebra.TensorProduct.map σO.toAlgHom
      (AlgHom.id OE3 (PowerSeries CircleRing)) z) = invT (red z))
    (hred_one : ∀ x : OK, red (x ⊗ₜ[OE3] 1) = LaurentPolynomial.C (mkF x))
    (hmkF_unit : ∀ u : OKˣ, mkF (u : OK) ≠ 0)
    (hred_T0A : red ((1 : OK) ⊗ₜ[OE3] PowerSeries.C crX + αO ⊗ₜ[OE3] PowerSeries.C crY) =
      LaurentPolynomial.T 1)
    (hinvT_mon : ∀ (c : F) (m : ℤ), invT (LaurentPolynomial.C c * LaurentPolynomial.T m) =
      LaurentPolynomial.C (σF c) * LaurentPolynomial.T (-m)) : False := by
  classical
  let 𝒜 := OK ⊗[OE3] PowerSeries CircleRing
  let SK := K ⊗[E3] LaurentSeries CircleRing
  let πA : 𝒜 := π ⊗ₜ[OE3] 1
  obtain ⟨hπA_pow_cancel, hnorm_in_A⟩ :=
    piA_cancel_and_norm K OK bas π e wUnit huE3_ne hu_ne hu_mem hspan_π hu_dvd_πe hwUnit
      ιA coordA hιA_tmul hιA_inj hsum_coordA hcoordA_u_pow hclear_u
  have hSK_nt : (0 : SK) ≠ 1 := by
    intro h01
    have hA01 : (0 : 𝒜) = 1 := hιA_inj (by rw [map_zero, map_one, h01])
    have hred01 := congrArg red hA01
    rw [map_zero, map_one] at hred01
    exact zero_ne_one hred01
  have hbK_ne : bK ≠ 0 := fun h => by rw [h, zero_mul] at hbK_mul; exact hSK_nt hbK_mul
  have hbK_inv_ne : bK_inv ≠ 0 := fun h => by
    rw [h, mul_zero] at hbK_mul; exact hSK_nt hbK_mul
  obtain ⟨a1, r1, b0, hb0_eq, hb0_ndvd⟩ := hnorm_in_A bK hbK_ne
  obtain ⟨a2, r2, c0, hc0_eq, hc0_ndvd⟩ := hnorm_in_A bK_inv hbK_inv_ne
  have hprod_A : πA ^ (a1 + a2) = πA ^ (r1 + r2) * (b0 * c0) := by
    apply hιA_inj
    rw [map_mul, map_mul, map_pow, map_pow, pow_add, pow_add]
    calc ιA πA ^ a1 * ιA πA ^ a2
        = (ιA πA ^ a1 * ιA πA ^ a2) * (bK * bK_inv) := by rw [hbK_mul, mul_one]
      _ = (ιA (πA ^ a1) * bK) * (ιA (πA ^ a2) * bK_inv) := by rw [map_pow, map_pow]; ring
      _ = (ιA (πA ^ r1) * ιA b0) * (ιA (πA ^ r2) * ιA c0) := by rw [hb0_eq, hc0_eq]
      _ = (ιA πA ^ r1 * ιA πA ^ r2) * (ιA b0 * ιA c0) := by rw [map_pow, map_pow]; ring
  have hred_b0_ne : red b0 ≠ 0 := fun h => hb0_ndvd ((hred_eq_zero_iff b0).mp h)
  have hred_c0_ne : red c0 ≠ 0 := fun h => hc0_ndvd ((hred_eq_zero_iff c0).mp h)
  have hred_bc_ne : red (b0 * c0) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hred_b0_ne hred_c0_ne
  have hb0_c0_one : b0 * c0 = 1 := by
    by_cases hlt : a1 + a2 < r1 + r2
    · have h1 : πA ^ (a1 + a2) * 1 =
          πA ^ (a1 + a2) * (πA ^ (r1 + r2 - (a1 + a2)) * (b0 * c0)) := by
        rw [mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact hprod_A
      have h2 := hπA_pow_cancel (a1 + a2) _ _ h1
      have hpos : 0 < r1 + r2 - (a1 + a2) := Nat.sub_pos_of_lt hlt
      have hdvd1 : πA ∣ (1 : 𝒜) := by
        rw [h2, ← Nat.succ_pred_eq_of_pos hpos, pow_succ', mul_assoc]
        exact dvd_mul_right _ _
      have hred1 := (hred_eq_zero_iff 1).mpr hdvd1
      rw [map_one] at hred1
      exact False.elim (one_ne_zero hred1)
    · by_cases hgt : r1 + r2 < a1 + a2
      · have h1 : πA ^ (r1 + r2) * πA ^ (a1 + a2 - (r1 + r2)) = πA ^ (r1 + r2) * (b0 * c0) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
          exact hprod_A
        have h2 := hπA_pow_cancel (r1 + r2) _ _ h1
        have hpos : 0 < a1 + a2 - (r1 + r2) := Nat.sub_pos_of_lt hgt
        have hdvdbc : πA ∣ b0 * c0 := by
          rw [← h2, ← Nat.succ_pred_eq_of_pos hpos, pow_succ']
          exact dvd_mul_right _ _
        exact False.elim (hred_bc_ne ((hred_eq_zero_iff _).mpr hdvdbc))
      · have heq : a1 + a2 = r1 + r2 := by omega
        rw [heq] at hprod_A
        exact (hπA_pow_cancel (r1 + r2) 1 (b0 * c0) (by rw [mul_one]; exact hprod_A)).symm
  have hred_unit : red b0 * red c0 = 1 := by rw [← map_mul, hb0_c0_one, map_one]
  obtain ⟨cF, mDeg, hcF_ne, hred_b0⟩ := laurentPolynomial_isUnit_monomial hred_unit
  let σA : 𝒜 →+* 𝒜 :=
    (Algebra.TensorProduct.map σO.toAlgHom (AlgHom.id OE3 (PowerSeries CircleRing))).toRingHom
  let σSK : SK →+* SK :=
    (Algebra.TensorProduct.map σK.toAlgHom (AlgHom.id E3 (LaurentSeries CircleRing))).toRingHom
  have hσSK_ιA : ∀ z : 𝒜, σSK (ιA z) = ιA (σA z) := by
    intro z
    refine TensorProduct.induction_on z ?_ ?_ ?_
    · simp
    · intro x f
      rw [hιA_tmul]
      change σK (x : K) ⊗ₜ[E3] ofPS f = ιA (σO x ⊗ₜ[OE3] f)
      rw [hιA_tmul, hσO_val x]
    · intro z1 z2 hz1 hz2
      rw [map_add, map_add, map_add, map_add, hz1, hz2]
  let T0A : 𝒜 := (1 : OK) ⊗ₜ[OE3] PowerSeries.C crX + αO ⊗ₜ[OE3] PowerSeries.C crY
  have hιA_T0A : ιA T0A = (1 : K) ⊗ₜ[E3] crConst crX + αK ⊗ₜ[E3] crConst crY := by
    rw [map_add, hιA_tmul, hιA_tmul, ofPS_C, ofPS_C, hαO_val]; rfl
  have hσA_πA_pow : ∀ k : ℕ, σA (πA ^ k) = (((vUnit : OK) ^ k) ⊗ₜ[OE3] 1) * πA ^ k := by
    intro k
    rw [map_pow]
    have h1 : σA πA = ((vUnit : OK) ⊗ₜ[OE3] 1) * πA := by
      change σO π ⊗ₜ[OE3] 1 = ((vUnit : OK) ⊗ₜ[OE3] 1) * (π ⊗ₜ[OE3] 1)
      rw [hσO_π, alg_tmul_mul_tmul, mul_one]
    rw [h1, mul_pow]
    congr 1
    induction k with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ k ih => rw [pow_succ, ih, alg_tmul_mul_tmul, pow_succ, mul_one]
  have hrel_A : (((vUnit : OK) ^ a1) ⊗ₜ[OE3] 1) * b0 * T0A =
      (((vUnit : OK) ^ r1) ⊗ₜ[OE3] 1) * σA b0 := by
    apply hπA_pow_cancel r1
    apply hιA_inj
    have hσSK_bK : σSK bK = bK * ((1 : K) ⊗ₜ[E3] crConst crX + αK ⊗ₜ[E3] crConst crY) := hσK_bK
    have hσ_eq := congrArg σSK hb0_eq
    rw [map_mul, map_mul, hσSK_ιA, hσSK_ιA, hσSK_ιA, hσA_πA_pow, hσA_πA_pow, hσSK_bK,
      ← hιA_T0A] at hσ_eq
    rw [map_mul, map_mul, map_mul, map_mul, map_mul]
    calc ιA (πA ^ r1) * (ιA (((vUnit : OK) ^ a1) ⊗ₜ[OE3] 1) * ιA b0 * ιA T0A)
        = ιA (((vUnit : OK) ^ a1) ⊗ₜ[OE3] 1) * (ιA (πA ^ r1) * ιA b0) * ιA T0A := by ring
      _ = ιA (((vUnit : OK) ^ a1) ⊗ₜ[OE3] 1) * (ιA (πA ^ a1) * bK) * ιA T0A := by rw [hb0_eq]
      _ = ιA (((vUnit : OK) ^ a1) ⊗ₜ[OE3] 1 * πA ^ a1) * (bK * ιA T0A) := by
          rw [map_mul]; ring
      _ = ιA (((vUnit : OK) ^ r1) ⊗ₜ[OE3] 1 * πA ^ r1) * ιA (σA b0) := hσ_eq
      _ = ιA (πA ^ r1) * (ιA (((vUnit : OK) ^ r1) ⊗ₜ[OE3] 1) * ιA (σA b0)) := by
          rw [map_mul]; ring
  have hred_σA' : red (σA b0) = invT (red b0) := hred_σA b0
  have hred_rel := congrArg red hrel_A
  rw [map_mul, map_mul, map_mul, hred_σA', hred_b0, hred_T0A, hinvT_mon,
    hred_one, hred_one, map_pow mkF, map_pow mkF] at hred_rel
  have hLHS : LaurentPolynomial.C (mkF (vUnit : OK) ^ a1) *
      (LaurentPolynomial.C cF * LaurentPolynomial.T mDeg) * LaurentPolynomial.T 1 =
      LaurentPolynomial.C (mkF (vUnit : OK) ^ a1 * cF) * LaurentPolynomial.T (mDeg + 1) := by
    rw [map_mul, LaurentPolynomial.T_add]; ring
  have hRHS : LaurentPolynomial.C (mkF (vUnit : OK) ^ r1) *
      (LaurentPolynomial.C (σF cF) * LaurentPolynomial.T (-mDeg)) =
      LaurentPolynomial.C (mkF (vUnit : OK) ^ r1 * σF cF) * LaurentPolynomial.T (-mDeg) := by
    rw [map_mul]; ring
  rw [hLHS, hRHS] at hred_rel
  have hcoeff_eq := congrArg (fun p : LaurentPolynomial F => p.coeff (mDeg + 1)) hred_rel
  rw [laurentPolynomial_C_mul_T, laurentPolynomial_C_mul_T,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at hcoeff_eq
  have hne_deg : mDeg + 1 ≠ -mDeg := by omega
  rw [Finsupp.single_eq_of_ne hne_deg] at hcoeff_eq
  exact mul_ne_zero (pow_ne_zero a1 (hmkF_unit vUnit)) hcF_ne hcoeff_eq

private lemma no_finite_galois_solution_abstract (K : Type) [Field K] [Algebra E3 K]
    [Algebra OE3 K] [IsScalarTower OE3 E3 K] [FiniteDimensional E3 K] [Algebra.IsSeparable E3 K]
    [Algebra.IsAlgebraic E3 K]
    (σK : K ≃ₐ[E3] K) (αK : K) (bK bK_inv : K ⊗[E3] LaurentSeries CircleRing)
    (hαK : αK ^ 2 = -1) (hσK : σK αK = -αK) (hbK_mul : bK * bK_inv = 1)
    (hσK_bK : Algebra.TensorProduct.map σK.toAlgHom (AlgHom.id E3 (LaurentSeries CircleRing)) bK =
      bK * ((1 : K) ⊗ₜ[E3] crConst crX + αK ⊗ₜ[E3] crConst crY)) : False := by
  obtain ⟨ι, hFin, bas, hLoc, π, e, wUnit, αO, σO, vUnit, huE3_ne, hu_ne, hu_mem,
      hspan_π, hπ_dvd_u, hu_dvd_πe, hwUnit, hαO_val, hαO_sq, hσO_val, hσO_αO, hσO_π⟩ :=
    uniformizer_and_galois_on_OK K σK αK hαK hσK
  obtain ⟨basK, hbasK_apply⟩ := extend_basis_OE3_to_E3 K bas
  obtain ⟨ιA, coordA, hιA_tmul, hιA_inj, hsum_coordA, hcoordA_u_pow, hclear_u⟩ :=
    laurent_embedding_and_clear K (integralClosure OE3 K) bas basK hbasK_apply
  obtain ⟨F, hFieldF, mkF, σF, red, invT, hred_eq_zero_iff, hred_σA, hred_one, hmkF_unit,
      hred_T0A, hinvT_mon⟩ :=
    residue_red_package (integralClosure OE3 K) bas coordA hsum_coordA π αO σO hu_mem hspan_π
      hπ_dvd_u hαO_sq hσO_αO
  exact no_finite_galois_solution_from_package K (integralClosure OE3 K) bas σK αK bK bK_inv
    hbK_mul hσK_bK π e wUnit αO σO vUnit huE3_ne hu_ne hu_mem hspan_π hu_dvd_πe hwUnit hαO_val
    hσO_val hσO_π ιA coordA hιA_tmul hιA_inj hsum_coordA hcoordA_u_pow hclear_u F mkF σF red invT
    hred_eq_zero_iff hred_σA hred_one hmkF_unit hred_T0A hinvT_mon

private lemma no_finite_galois_solution (K : IntermediateField E3 Es3) [FiniteDimensional E3 K]
    (σK : K ≃ₐ[E3] K) (αK : K) (bK bK_inv : K ⊗[E3] LaurentSeries CircleRing)
    (hαK : αK ^ 2 = -1) (hσK : σK αK = -αK) (hbK_mul : bK * bK_inv = 1)
    (hσK_bK : Algebra.TensorProduct.map σK.toAlgHom (AlgHom.id E3 (LaurentSeries CircleRing)) bK =
      bK * ((1 : K) ⊗ₜ[E3] crConst crX + αK ⊗ₜ[E3] crConst crY)) : False := by
  have _ : Algebra.IsSeparable E3 K := ⟨fun x => by
    have hmin : minpoly E3 x = minpoly E3 (x : Es3) :=
      (minpoly.algHom_eq K.val Subtype.val_injective x).symm
    change (minpoly E3 x).Separable
    rw [hmin]
    exact Algebra.IsSeparable.isSeparable E3 (x : Es3)⟩
  exact no_finite_galois_solution_abstract K σK αK bK bK_inv hαK hσK hbK_mul hσK_bK

private theorem disproof_main :
    ¬ (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (_ : 1 ≤ n)
      (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra (ZMod p) R]
      (c : AbsGal p → Matrix.GeneralLinearGroup (Fin n) (EsHatTensor p R)),
      IsContinuousCocycle p R n c → IsCoboundary p R n c) := by
  intro hmain
  obtain ⟨α, σ, hα, hσ⟩ := exists_alpha_and_sigma
  have hcob := hmain 3 1 (le_refl 1) CircleRing (circleCocycle α hα)
    (circleCocycle_isContinuousCocycle α hα)
  obtain ⟨K, hfdK, σK, αK, bK, bK_inv, hαK, hσK, hbK_mul, hσK_bK⟩ :=
    exists_finite_galois_solution α σ hα hσ hcob
  exact no_finite_galois_solution K σK αK bK bK_inv hαK hσK hbK_mul hσK_bK

end

end Disproof244826

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244826.main) :=
  Disproof244826.disproof_main
