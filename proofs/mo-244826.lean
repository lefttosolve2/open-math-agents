import OMAStatements.S_mo_244826

namespace OMA.S_mo_244826

open Polynomial
open scoped TensorProduct LaurentPolynomial BigOperators

noncomputable section

private abbrev F := ZMod 3

private def quad (K : Type) [Ring K] : K[X] := X ^ 2 + 1

private lemma quad_monic (K : Type) [CommRing K] [Nontrivial K] : (quad K).Monic := by
  unfold quad
  exact (monic_X_pow 2).add_of_left (by simp)

private lemma quad_degree (K : Type) [CommRing K] [Nontrivial K] : (quad K).natDegree = 2 := by
  unfold quad
  rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]

private lemma no_square_F (x : F) : x ^ 2 ≠ -1 := by
  fin_cases x <;> decide

private lemma quad_irreducible_F : Irreducible (quad F) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (p := quad F)
  · simp [quad_degree]
  · intro x hx
    have h : x ^ 2 + 1 = 0 := by simpa [IsRoot, quad] using hx
    exact no_square_F x (eq_neg_of_add_eq_zero_left h)

local instance : Fact (Irreducible (quad F)) := ⟨quad_irreducible_F⟩

private abbrev D := AdjoinRoot (quad F)

private def alpha : D := AdjoinRoot.root (quad F)

private lemma alpha_sq : alpha ^ 2 = -1 := by
  apply eq_neg_of_add_eq_zero_left
  have h := AdjoinRoot.eval₂_root (quad F)
  change (X ^ 2 + 1 : F[X]).eval₂ (AdjoinRoot.of (quad F)) alpha = 0 at h
  rwa [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h

private def conjD : D →ₐ[F] D :=
  AdjoinRoot.liftAlgHom (quad F) (Algebra.ofId F D) (-alpha) (by
    simp only [quad, eval₂_add, eval₂_pow, eval₂_X, eval₂_one, neg_sq, alpha_sq, neg_add_cancel])

private lemma conjD_alpha : conjD alpha = -alpha := by
  simp [conjD, alpha]

private lemma conjD_two (x : D) : conjD (conjD x) = x := by
  have h : conjD.comp conjD = AlgHom.id F D := by
    ext
    change conjD (conjD alpha) = alpha
    simp [conjD_alpha]
  exact DFunLike.congr_fun h x

private abbrev B := LaurentPolynomial D

private def conjB : B →+* B :=
  LaurentPolynomial.invert.toRingHom.comp
    (AddMonoidAlgebra.mapRingHom ℤ conjD.toRingHom)

private lemma conjB_coeff (x : B) (n : ℤ) : (conjB x).coeff n = conjD (x.coeff (-n)) := by
  simp [conjB, AddMonoidAlgebra.mapRingHom]

private lemma conjB_two (x : B) : conjB (conjB x) = x := by
  ext n
  simp [conjB_coeff, conjD_two]

private lemma conjB_C (a : D) : conjB (LaurentPolynomial.C a) =
    LaurentPolynomial.C (conjD a) := by
  unfold conjB
  rw [RingHom.comp_apply, ← LaurentPolynomial.single_eq_C,
    AddMonoidAlgebra.mapRingHom_single, LaurentPolynomial.single_eq_C]
  simp

private lemma conjB_T (n : ℤ) : conjB (LaurentPolynomial.T n) = LaurentPolynomial.T (-n) := by
  unfold conjB
  rw [RingHom.comp_apply]
  have h : (AddMonoidAlgebra.mapRingHom ℤ conjD.toRingHom) (LaurentPolynomial.T n) =
      LaurentPolynomial.T n := by
    unfold LaurentPolynomial.T
    rw [AddMonoidAlgebra.mapRingHom_single, AlgHom.toRingHom_eq_coe, map_one]
  rw [h]
  exact LaurentPolynomial.invert_T n

private def fixedB : Subalgebra F B where
  carrier := {x | conjB x = x}
  mul_mem' := fun {a b} ha hb => by
    change conjB a = a at ha
    change conjB b = b at hb
    change conjB (a * b) = a * b
    rw [map_mul, ha, hb]
  add_mem' := fun {a b} ha hb => by
    change conjB a = a at ha
    change conjB b = b at hb
    change conjB (a + b) = a + b
    rw [map_add, ha, hb]
  algebraMap_mem' r := by
    change conjB (LaurentPolynomial.C (algebraMap F D r)) = _
    rw [conjB_C, conjD.commutes]
    rfl

private abbrev R := fixedB

private def realPart (x : B) : R :=
  ⟨-(x + conjB x), by
    change conjB (-(x + conjB x)) = _
    rw [map_neg, map_add, conjB_two, add_comm]⟩

private def imagPart (x : B) : R :=
  ⟨LaurentPolynomial.C alpha * (x - conjB x), by
    change conjB (LaurentPolynomial.C alpha * (x - conjB x)) = _
    rw [map_mul, conjB_C, conjD_alpha, map_neg, map_sub, conjB_two]
    ring⟩

private lemma three_B : (3 : B) = 0 := by
  have h : (3 : F) = 0 := by decide
  simpa only [map_ofNat, map_zero] using congrArg (algebraMap F B) h

private lemma real_fixed (a : R) : realPart (a : B) = a := by
  apply Subtype.ext
  have ha : conjB (a : B) = a := a.property
  change -((a : B) + conjB a) = a
  rw [ha]
  linear_combination (-↑a : B) * three_B

private lemma real_mul_fixed (x : B) (a : R) : realPart (x * a) = realPart x * a := by
  apply Subtype.ext
  have ha : conjB (a : B) = a := a.property
  change -(x * ↑a + conjB (x * ↑a)) = -(x + conjB x) * ↑a
  rw [map_mul, ha]
  ring

private lemma real_zero : realPart 0 = 0 := by
  apply Subtype.ext
  change -(0 + conjB 0) = (0 : B)
  simp

private lemma real_add (x y : B) : realPart (x + y) = realPart x + realPart y := by
  apply Subtype.ext
  change -(x + y + conjB (x + y)) = -(x + conjB x) + -(y + conjB y)
  rw [map_add]
  ring

private lemma comap_map_fixed (I : Ideal R) :
    (I.map fixedB.val.toRingHom).comap fixedB.val.toRingHom = I := by
  apply le_antisymm _ Ideal.le_comap_map
  intro a ha
  change (a : B) ∈ I.map fixedB.val.toRingHom at ha
  rw [← Ideal.span_eq I, Ideal.map_span] at ha
  have hm : ∀ z ∈ Ideal.span (fixedB.val.toRingHom '' (I : Set R)),
      ∀ y : B, realPart (y * z) ∈ I := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨r, hr, rfl⟩ y
      change realPart (y * (r : B)) ∈ I
      rw [real_mul_fixed]
      exact Ideal.mul_mem_left _ _ hr
    · intro y
      simpa only [mul_zero, real_zero] using I.zero_mem
    · intro x z _ _ hx hz y
      rw [mul_add, real_add]
      exact add_mem (hx y) (hz y)
    · intro b z _ hz y
      change realPart (y * (b * z)) ∈ I
      rw [← mul_assoc]
      exact hz (y * b)
  simpa only [one_mul, real_fixed] using hm (a : B) ha 1

private lemma noetherian_R : IsNoetherianRing R := by
  classical
  let : IsNoetherianRing B := IsLocalization.isNoetherianRing
    (Submonoid.powers (X : D[X])) B inferInstance
  have hs : StrictMono (fun I : (Ideal R)ᵒᵈ =>
      (OrderDual.toDual ((OrderDual.ofDual I).map fixedB.val.toRingHom) : (Ideal B)ᵒᵈ)) := by
    intro I J h
    change (OrderDual.ofDual J : Ideal R) < OrderDual.ofDual I at h
    change (OrderDual.ofDual J : Ideal R).map fixedB.val.toRingHom <
      (OrderDual.ofDual I : Ideal R).map fixedB.val.toRingHom
    exact lt_of_le_of_ne (Ideal.map_mono h.le) (fun e =>
      h.ne (by simpa only [comap_map_fixed] using
        congrArg (Ideal.comap fixedB.val.toRingHom) e))
  rw [isNoetherianRing_iff, isNoetherian_iff']
  exact hs.wellFoundedLT

private def powersSeries : Multiplicative ℤ →* LaurentSeries D where
  toFun n := HahnSeries.single n.toAdd 1
  map_one' := rfl
  map_mul' a b := by rw [HahnSeries.single_mul_single, one_mul]; rfl

private def polySeries : B →+* LaurentSeries D :=
  AddMonoidAlgebra.liftNCRingHom HahnSeries.C powersSeries fun _ _ => Commute.all _ _

private lemma polySeries_coeff (x : B) (n : ℤ) : (polySeries x).coeff n = x.coeff n := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb]
  | single m d =>
    unfold polySeries
    rw [AddMonoidAlgebra.liftNCRingHom_single]
    change (HahnSeries.C d * HahnSeries.single m 1).coeff n = _
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one,
      HahnSeries.coeff_single]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : n = m <;> simp [h, eq_comm]

private lemma order_poly_le {x : B} {n : ℤ} (h : x.coeff n ≠ 0) :
    (polySeries x).order ≤ n :=
  HahnSeries.order_le_of_coeff_ne_zero (by simpa only [polySeries_coeff] using h)

private lemma poly_lead_ne {x : B} (hx : x ≠ 0) :
    x.coeff (polySeries x).order ≠ 0 := by
  rw [← polySeries_coeff, ← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_ne_zero]
  intro h
  apply hx
  ext n
  simpa only [polySeries_coeff, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using congrArg (fun f => f.coeff n) h

private lemma order_poly_conj_bound {x : B} (hx : x ≠ 0) :
    (polySeries x).order + (polySeries (conjB x)).order ≤ 0 := by
  have h := poly_lead_ne hx
  have hs : (conjB x).coeff (-(polySeries x).order) ≠ 0 := by
    rw [conjB_coeff, neg_neg]
    exact fun e => h (conjD.injective (e.trans conjD.map_zero.symm))
  have := order_poly_le hs
  omega

private lemma polySeries_T (n : ℤ) :
    polySeries (LaurentPolynomial.T n) = HahnSeries.single n 1 := by
  ext m
  rw [polySeries_coeff]
  rfl

private lemma poly_obstruction (x y : B) (hunit : x * y = 1) :
    conjB x ≠ x * LaurentPolynomial.T 1 := by
  have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one hunit
  have hy : y ≠ 0 := right_ne_zero_of_mul_eq_one hunit
  have hconj : conjB x * conjB y = 1 := by rw [← map_mul, hunit, map_one]
  have orders {a b : B} (h : a * b = 1) :
      (polySeries a).order + (polySeries b).order = 0 := by
    have hh : polySeries a * polySeries b = 1 := by rw [← map_mul, h, map_one]
    rw [← HahnSeries.order_mul (left_ne_zero_of_mul_eq_one hh) (right_ne_zero_of_mul_eq_one hh),
      hh, HahnSeries.order_one]
  have h₁ := orders hunit
  have h₂ := orders hconj
  have h₃ := order_poly_conj_bound hx
  have h₄ := order_poly_conj_bound hy
  intro he
  have h₅ : (polySeries (conjB x)).order = (polySeries x).order + 1 := by
    rw [he, map_mul, polySeries_T, HahnSeries.order_mul, HahnSeries.order_single one_ne_zero]
    · exact HahnSeries.leadingCoeff_ne_zero.mp (by
        rw [HahnSeries.leadingCoeff_eq, polySeries_coeff]
        exact poly_lead_ne hx)
    · exact HahnSeries.single_ne_zero one_ne_zero
  omega

private abbrev A := LaurentSeries R

private abbrev T := LaurentSeries B

local instance : Algebra Base A := seriesAlgebra R

local instance : Algebra Base T := seriesAlgebra B

private def intoT : A →ₐ[Base] T where
  toRingHom := mapSeries fixedB.val.toRingHom
  commutes' a := by
    ext n
    rfl

private def conjT : T →+* T := mapSeries conjB

private lemma conjT_intoT (x : A) : conjT (intoT x) = intoT x := by
  apply HahnSeries.ext
  funext n
  exact (x.coeff n).property

private lemma conjT_C (x : B) : conjT (HahnSeries.C x) = HahnSeries.C (conjB x) :=
  HahnSeries.map_C x conjB

private lemma conjT_order (x : T) : (conjT x).order = x.order := by
  have inj : Function.Injective conjB := (Function.Involutive.injective conjB_two)
  by_cases hx : x = 0
  · simp [hx]
  have hx' : conjT x ≠ 0 := by
    intro hz
    apply hx
    apply HahnSeries.ext
    funext n
    apply inj
    rw [HahnSeries.coeff_zero, map_zero]
    exact congrArg (fun v : T => v.coeff n) hz
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    change conjB (x.coeff x.order) ≠ 0
    rw [← HahnSeries.leadingCoeff_eq]
    exact fun he => HahnSeries.leadingCoeff_ne_zero.mpr hx
      (inj (he.trans conjB.map_zero.symm))
  · apply HahnSeries.order_le_of_coeff_ne_zero
    intro he
    apply HahnSeries.leadingCoeff_ne_zero.mpr hx'
    rw [HahnSeries.leadingCoeff_eq]
    change conjB (x.coeff (conjT x).order) = 0
    rw [he, map_zero]

private lemma conjT_leading (x : T) :
    (conjT x).leadingCoeff = conjB x.leadingCoeff := by
  simp only [HahnSeries.leadingCoeff_eq, conjT_order]
  rfl

private lemma series_obstruction (x y : T) (hunit : x * y = 1) :
    conjT x ≠ x * HahnSeries.C (LaurentPolynomial.T 1) := by
  have h : x.leadingCoeff * y.leadingCoeff = 1 := by
    rw [← HahnSeries.leadingCoeff_mul, hunit, HahnSeries.leadingCoeff_one]
  intro he
  apply poly_obstruction _ _ h
  simpa only [conjT_leading, HahnSeries.leadingCoeff_mul, HahnSeries.C_apply,
    HahnSeries.leadingCoeff_of_single] using congrArg HahnSeries.leadingCoeff he

private lemma two_Base_ne : (2 : Base) ≠ 0 := by
  intro h
  have hc : (HahnSeries.C (2 : F) : Base) = HahnSeries.C (0 : F) := by
    simpa only [map_ofNat, map_zero] using h
  exact (by decide : (2 : F) ≠ 0) (by
    simpa only [HahnSeries.C_apply, HahnSeries.coeff_single_same] using
      congrArg (fun x : Base => x.coeff 0) hc)

private lemma no_square_Base (x : Base) : x ^ 2 ≠ -1 := by
  intro h
  apply no_square_F x.leadingCoeff
  simpa only [pow_two, HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_neg,
    HahnSeries.leadingCoeff_one] using congrArg HahnSeries.leadingCoeff h

private lemma quad_irreducible_Base : Irreducible (quad Base) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (p := quad Base)
  · simp [quad_degree]
  · intro x hx
    have h : x ^ 2 + 1 = 0 := by simpa [IsRoot, quad] using hx
    exact no_square_Base x (eq_neg_of_add_eq_zero_left h)

private lemma quad_separable_Base : (quad Base).Separable := by
  simpa [quad] using
    (Polynomial.separable_X_pow_sub_C (n := 2) (-1 : Base) two_Base_ne (by simp))

local instance : Fact (Irreducible (quad Base)) := ⟨quad_irreducible_Base⟩

private abbrev Q := AdjoinRoot (quad Base)

private def delta : Q := AdjoinRoot.root (quad Base)

private lemma delta_sq : delta ^ 2 = -1 := by
  apply eq_neg_of_add_eq_zero_left
  have h := AdjoinRoot.eval₂_root (quad Base)
  change (X ^ 2 + 1 : Base[X]).eval₂ (AdjoinRoot.of (quad Base)) delta = 0 at h
  rwa [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h

private lemma root_exists : ∃ β : Closure, β ^ 2 = -1 := by
  obtain ⟨β, hβ⟩ := IsSepClosed.exists_root ((quad Base).map (algebraMap Base Closure))
    (by
      rw [degree_map, degree_eq_natDegree (quad_monic Base).ne_zero, quad_degree]
      decide)
    quad_separable_Base.map
  exact ⟨β, eq_neg_of_add_eq_zero_left (by simpa [IsRoot, quad] using hβ)⟩

private def alphaB : B := LaurentPolynomial.C alpha

private lemma alphaB_sq : alphaB ^ 2 = -1 := by
  rw [alphaB, ← map_pow, alpha_sq, map_neg, map_one]

private def alphaT : T := HahnSeries.C alphaB

private lemma alphaT_sq : alphaT ^ 2 = -1 := by
  rw [alphaT, ← map_pow, alphaB_sq, map_neg, map_one]

private lemma conjT_alphaT : conjT alphaT = -alphaT := by
  rw [alphaT, conjT_C, alphaB, conjB_C, conjD_alpha, map_neg, map_neg]

private def tB : B := LaurentPolynomial.T 1

private def tBinv : B := LaurentPolynomial.T (-1)

private lemma tB_mul_inv : tB * tBinv = 1 := by
  unfold tB tBinv
  rw [← LaurentPolynomial.T_add]
  simp

private lemma conjB_tB : conjB tB = tBinv :=
  conjB_T 1

private def rA : A := HahnSeries.C (realPart tB)

private def iA : A := HahnSeries.C (imagPart tB)

private lemma intoT_C (x : R) : intoT (HahnSeries.C x) = HahnSeries.C (x : B) :=
  HahnSeries.map_C x fixedB.val.toRingHom

private lemma t_decomp : intoT rA + alphaT * intoT iA = HahnSeries.C tB := by
  rw [rA, iA, intoT_C, intoT_C, alphaT, ← map_mul, ← map_add]
  apply congrArg HahnSeries.C
  change -(tB + conjB tB) + alphaB * (alphaB * (tB - conjB tB)) = tB
  rw [← mul_assoc, ← pow_two, alphaB_sq]
  linear_combination (-tB) * three_B

private lemma t_norm : rA ^ 2 + iA ^ 2 = 1 := by
  unfold rA iA
  rw [← map_pow, ← map_pow, ← map_add, ← map_one HahnSeries.C]
  congr 1
  apply Subtype.ext
  change (-(tB + conjB tB)) ^ 2 + (alphaB * (tB - conjB tB)) ^ 2 = 1
  rw [conjB_tB, mul_pow, alphaB_sq]
  linear_combination 4 * tB_mul_inv + three_B

private def mapQ (β : Closure) (hβ : β ^ 2 = -1) : Q →ₐ[Base] Closure :=
  AdjoinRoot.liftAlgHom (quad Base) (Algebra.ofId Base Closure) β (by
    simp only [quad, eval₂_add, eval₂_pow, eval₂_X, eval₂_one, hβ, neg_add_cancel])

private lemma mapQ_delta (β : Closure) (hβ : β ^ 2 = -1) : mapQ β hβ delta = β :=
  AdjoinRoot.liftAlgHom_root ..

private def conjQ : Q →ₐ[Base] Q :=
  AdjoinRoot.liftAlgHom (quad Base) (Algebra.ofId Base Q) (-delta) (by
    simp only [quad, eval₂_add, eval₂_pow, eval₂_X, eval₂_one, neg_sq, delta_sq, neg_add_cancel])

private lemma conjQ_delta : conjQ delta = -delta :=
  AdjoinRoot.liftAlgHom_root ..

private def mapQT : Q →ₐ[Base] T :=
  AdjoinRoot.liftAlgHom (quad Base) (Algebra.ofId Base T) alphaT (by
    simp only [quad, eval₂_add, eval₂_pow, eval₂_X, eval₂_one, alphaT_sq, neg_add_cancel])

private lemma mapQT_delta : mapQT delta = alphaT :=
  AdjoinRoot.liftAlgHom_root ..

private abbrev CQ := Q ⊗[Base] A

private abbrev CG := Closure ⊗[Base] A

private def interpret : CQ →ₐ[Base] T :=
  Algebra.TensorProduct.lift mapQT intoT fun _ _ => Commute.all _ _

private def includeQ (j : Q →ₐ[Base] Closure) : CQ →ₐ[Base] CG :=
  Algebra.TensorProduct.map j (AlgHom.id Base A)

private def moveG (σ : Galois) : CG →ₐ[Base] CG :=
  Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id Base A)

private def moveQ : CQ →ₐ[Base] CQ :=
  Algebra.TensorProduct.map conjQ (AlgHom.id Base A)

private lemma tensor_include_injective (j : Q →ₐ[Base] Closure) :
    Function.Injective (includeQ j) := by
  let : Module.Free Base A := Module.Free.of_divisionRing Base A
  exact TensorProduct.map_injective_of_flat_flat j.toLinearMap (LinearMap.id : A →ₗ[Base] A)
    j.injective Function.injective_id

private lemma act_values (σ : Galois) (b : CGˣ) :
    (act (A := A) σ b).val = moveG σ b.val :=
  rfl

private lemma tUnit_eq :
    ((1 : Q) ⊗ₜ[Base] rA + delta ⊗ₜ[Base] iA : CQ) *
      ((1 : Q) ⊗ₜ[Base] rA - delta ⊗ₜ[Base] iA) = 1 := by
  calc
    _ = ((1 : Q) ⊗ₜ[Base] rA : CQ) ^ 2 - (delta ⊗ₜ[Base] iA : CQ) ^ 2 := by ring
    _ = (1 : Q) ⊗ₜ[Base] (rA ^ 2 + iA ^ 2) := by
      simp only [pow_two, Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.tmul_add]
      rw [← pow_two delta, delta_sq, TensorProduct.neg_tmul, sub_neg_eq_add]
    _ = 1 := by rw [t_norm, Algebra.TensorProduct.one_def]

private def tUnit : CQˣ where
  val := (1 : Q) ⊗ₜ[Base] rA + delta ⊗ₜ[Base] iA
  inv := (1 : Q) ⊗ₜ[Base] rA - delta ⊗ₜ[Base] iA
  val_inv := tUnit_eq
  inv_val := (mul_comm (_ : CQ) _).trans tUnit_eq

private def tG (j : Q →ₐ[Base] Closure) : CGˣ :=
  Units.map (includeQ j).toRingHom.toMonoidHom tUnit

private lemma tG_values (j : Q →ₐ[Base] Closure) :
    (tG j : CG) = (1 : Closure) ⊗ₜ[Base] rA + (j delta) ⊗ₜ[Base] iA := by
  change includeQ j ((1 : Q) ⊗ₜ[Base] rA + delta ⊗ₜ[Base] iA) = _
  simp [includeQ]

private lemma tG_inv_values (j : Q →ₐ[Base] Closure) :
    ((tG j)⁻¹ : CGˣ).val = (1 : Closure) ⊗ₜ[Base] rA - (j delta) ⊗ₜ[Base] iA := by
  change includeQ j ((1 : Q) ⊗ₜ[Base] rA - delta ⊗ₜ[Base] iA) = _
  simp [includeQ]

private lemma interpret_tUnit : interpret (tUnit : CQ) = HahnSeries.C tB := by
  change interpret ((1 : Q) ⊗ₜ[Base] rA + delta ⊗ₜ[Base] iA) = _
  rw [map_add]
  simpa only [interpret, Algebra.TensorProduct.lift_tmul, map_one, one_mul, mapQT_delta]
    using t_decomp

private lemma interpret_moveQ (x : CQ) : interpret (moveQ x) = conjT (interpret x) := by
  have he : ∀ q : Q, mapQT (conjQ q) = conjT (mapQT q) := by
    have hbase : ∀ b : Base, conjT (algebraMap Base T b) = algebraMap Base T b := by
      intro b
      simpa only [AlgHom.commutes] using conjT_intoT (algebraMap Base A b)
    let C : T →ₐ[Base] T := { conjT with commutes' := hbase }
    have h : mapQT.comp conjQ = C.comp mapQT := by
      ext : 1
      change mapQT (conjQ delta) = conjT (mapQT delta)
      rw [conjQ_delta, map_neg, mapQT_delta, conjT_alphaT]
    exact DFunLike.congr_fun h
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change interpret (Algebra.TensorProduct.map conjQ (AlgHom.id Base A) (a ⊗ₜ[Base] b)) = _
    rw [Algebra.TensorProduct.map_tmul]
    simp only [AlgHom.id_apply, interpret, Algebra.TensorProduct.lift_tmul,
      he, map_mul, conjT_intoT]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma include_moveQ (j : Q →ₐ[Base] Closure) (σ : Galois)
    (hσ : σ (j delta) = -(j delta)) (x : CQ) :
    moveG σ (includeQ j x) = includeQ j (moveQ x) := by
  have h : σ.toAlgHom.comp j = j.comp conjQ := by
    ext : 1
    change σ (j delta) = j (conjQ delta)
    rw [conjQ_delta, map_neg, hσ]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have ha : σ (j a) = j (conjQ a) := DFunLike.congr_fun h a
    simp only [moveG, includeQ, moveQ, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, AlgEquiv.coe_toAlgHom, ha]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma beta_sign {β : Closure} (hβ : β ^ 2 = -1) (σ : Galois) :
    σ β = β ∨ σ β = -β := by
  have h : (σ β) ^ 2 = β ^ 2 := by simp [← map_pow, hβ]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

private lemma beta_nonzero {β : Closure} (hβ : β ^ 2 = -1) : β ≠ 0 := by
  intro h
  simp [h] at hβ

private lemma beta_distinct {β : Closure} (hβ : β ^ 2 = -1) : -β ≠ β := by
  intro h
  apply beta_nonzero hβ
  have htwo : (2 : Closure) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (algebraMap Base Closure).injective.ne two_Base_ne
  have hh : (2 : Closure) * β = 0 := by linear_combination -h
  exact (mul_eq_zero.mp hh).resolve_left htwo

private lemma beta_moves {β : Closure} (hβ : β ^ 2 = -1) : ∃ σ : Galois, σ β ≠ β := by
  classical
  by_contra! h
  rcases (InfiniteGalois.mem_range_algebraMap_iff_fixed β).2 h with ⟨x, hx⟩
  apply no_square_Base x
  apply (algebraMap Base Closure).injective
  rwa [map_pow, hx, map_neg, map_one]

private lemma fixes_range_iff (β : Closure) (hβ : β ^ 2 = -1) (σ : Galois) :
    σ ∈ (mapQ β hβ).fieldRange.fixingSubgroup ↔ σ β = β := by
  let j := mapQ β hβ
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    exact h β (AlgHom.mem_fieldRange.mpr ⟨delta, mapQ_delta β hβ⟩)
  · intro h x hx
    obtain ⟨q, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    have he : σ.toAlgHom.comp j = j := by
      ext : 1
      change σ (j delta) = j delta
      simpa only [j, mapQ_delta] using h
    exact DFunLike.congr_fun he q

private lemma move_tG_fix {β : Closure} (hβ : β ^ 2 = -1) (σ : Galois)
    (hσ : σ β = β) : act (A := A) σ (tG (mapQ β hβ)) = tG (mapQ β hβ) := by
  apply Units.ext
  rw [act_values, tG_values, map_add]
  simp [moveG, mapQ_delta, hσ]

private lemma move_tG_flip {β : Closure} (hβ : β ^ 2 = -1) (σ : Galois)
    (hσ : σ β = -β) :
    act (A := A) σ (tG (mapQ β hβ)) = (tG (mapQ β hβ))⁻¹ := by
  apply Units.ext
  rw [act_values, tG_values, tG_inv_values, map_add]
  simp [moveG, mapQ_delta, hσ, TensorProduct.neg_tmul, sub_eq_add_neg]

private def coordinateCocycle (β : Closure) (hβ : β ^ 2 = -1) (σ : Galois) : CGˣ := by
  classical
  exact if σ β = β then 1 else tG (mapQ β hβ)

private lemma cocycle_eq (β : Closure) (hβ : β ^ 2 = -1) (σ τ : Galois) :
    coordinateCocycle β hβ (σ * τ) =
      coordinateCocycle β hβ σ * act (A := A) σ (coordinateCocycle β hβ τ) := by
  classical
  have hn : -β ≠ β := beta_distinct hβ
  rcases beta_sign hβ σ with hσ | hσ <;>
    rcases beta_sign hβ τ with hτ | hτ
  · simp [coordinateCocycle, AlgEquiv.mul_apply, hσ, hτ]
  · simp [coordinateCocycle, AlgEquiv.mul_apply, hσ, hτ, hn, move_tG_fix hβ σ hσ]
  · simp [coordinateCocycle, AlgEquiv.mul_apply, hσ, hτ, hn]
  · simp [coordinateCocycle, AlgEquiv.mul_apply, hσ, hτ, hn, move_tG_flip hβ σ hσ]

private lemma cocycle_continuous (β : Closure) (hβ : β ^ 2 = -1)
    [TopologicalSpace CGˣ] : Continuous (coordinateCocycle β hβ) := by
  classical
  let j := mapQ β hβ
  let K := j.fieldRange
  let : FiniteDimensional Base Q :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis (quad_monic Base).ne_zero).basis
  let : FiniteDimensional Base K :=
    Module.Finite.of_surjective j.equivFieldRange.toLinearMap j.equivFieldRange.surjective
  have hopen : IsOpen (K.fixingSubgroup : Set Galois) := K.fixingSubgroup_isOpen
  have hclosed : IsClosed (K.fixingSubgroup : Set Galois) :=
    K.fixingSubgroup.isClosed_of_isOpen hopen
  have hset : {σ : Galois | σ β = β} = (K.fixingSubgroup : Set Galois) := by
    ext σ
    exact (fixes_range_iff β hβ σ).symm
  unfold coordinateCocycle
  apply Continuous.if _ continuous_const continuous_const
  have hfront : frontier (K.fixingSubgroup : Set Galois) = ∅ :=
    by rw [frontier, hclosed.closure_eq, hopen.interior_eq, Set.sdiff_self]
  rw [hset, hfront]
  simp

private lemma coordinate_map {U V : Type} [CommRing U] [CommRing V]
    [Algebra Base U] [Algebra Base V] {ι : Type} [DecidableEq ι]
    (basis : Module.Basis ι Base A) (f : U →ₐ[Base] V) (x : U ⊗[Base] A) (i : ι) :
    TensorProduct.equivFinsuppOfBasisRight basis
      (Algebra.TensorProduct.map f (AlgHom.id Base A) x) i =
    f (TensorProduct.equivFinsuppOfBasisRight basis x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u a =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, Algebra.smul_def, map_mul,
      AlgHom.commutes]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

private lemma tensor_fixed_in_range (β : Closure) (hβ : β ^ 2 = -1) (x : CG)
    (hx : ∀ σ : Galois, σ β = β → moveG σ x = x) :
    ∃ y : CQ, includeQ (mapQ β hβ) y = x := by
  classical
  let j := mapQ β hβ
  let : Module.Free Base A := Module.Free.of_divisionRing Base A
  let basis := Module.Free.chooseBasis Base A
  let ex := TensorProduct.equivFinsuppOfBasisRight (M := Closure) basis
  let ey := TensorProduct.equivFinsuppOfBasisRight (M := Q) basis
  have hcoef (i) : (ex x) i ∈ j.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup j.fieldRange, IntermediateField.mem_fixedField_iff]
    intro σ hs
    have hc := coordinate_map basis σ.toAlgHom x i
    change ex (moveG σ x) i = σ (ex x i) at hc
    rw [hx σ ((fixes_range_iff β hβ σ).mp hs)] at hc
    exact hc.symm
  let r : Closure → Q := fun z =>
    if hz : z ∈ j.fieldRange then j.equivFieldRange.symm ⟨z, hz⟩ else 0
  have hr0 : r 0 = 0 := by
    unfold r
    rw [dif_pos j.fieldRange.zero_mem]
    exact j.equivFieldRange.symm.map_zero
  let y := ey.symm ((ex x).mapRange r hr0)
  refine ⟨y, ex.injective ?_⟩
  apply Finsupp.ext
  intro i
  have hc := coordinate_map basis j y i
  change ex (includeQ j y) i = j (ey y i) at hc
  rw [hc]
  change j (ey (ey.symm ((ex x).mapRange r hr0)) i) = ex x i
  rw [ey.apply_symm_apply, Finsupp.mapRange_apply]
  dsimp only [r]
  rw [dif_pos (hcoef i)]
  exact congrArg Subtype.val (j.equivFieldRange.apply_symm_apply ⟨ex x i, hcoef i⟩)

private lemma not_coboundary (β : Closure) (hβ : β ^ 2 = -1) :
    ¬ ∃ b : CGˣ, ∀ σ : Galois, coordinateCocycle β hβ σ = b⁻¹ * act (A := A) σ b := by
  classical
  rintro ⟨b, hb⟩
  let j := mapQ β hβ
  have hmul (σ : Galois) : b * coordinateCocycle β hβ σ = act (A := A) σ b := by
    rw [hb, ← mul_assoc, mul_inv_cancel, one_mul]
  have hfixed (σ : Galois) (hσ : σ β = β) : act (A := A) σ b = b := by
    simpa only [coordinateCocycle, if_pos hσ, mul_one] using (hmul σ).symm
  obtain ⟨x, hx⟩ := tensor_fixed_in_range β hβ b.val
    (fun σ hσ => congrArg Units.val (hfixed σ hσ))
  obtain ⟨y, hy⟩ := tensor_fixed_in_range β hβ (b⁻¹).val (fun σ hσ => by
    have hf := congrArg Inv.inv (hfixed σ hσ)
    simpa only [← map_inv, act_values] using congrArg Units.val hf)
  have hi := tensor_include_injective j
  have hxy : x * y = 1 := by
    apply hi
    rw [map_mul, hx, hy, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact ((includeQ j).map_one).symm
  obtain ⟨σ, hσ⟩ := beta_moves hβ
  have hflip := (beta_sign hβ σ).resolve_left hσ
  have he : moveQ x = x * (tUnit : CQ) := by
    apply hi
    rw [← include_moveQ j σ (by simpa only [j, mapQ_delta] using hflip), hx, map_mul, hx]
    have hh := congrArg Units.val (hmul σ)
    change moveG σ b.val = b.val * (tG j).val
    simpa only [coordinateCocycle, if_neg hσ, Units.val_mul, act_values] using hh.symm
  apply series_obstruction (interpret x) (interpret y)
  · rw [← map_mul, hxy]
    exact interpret.map_one
  · simpa only [interpret_moveQ, map_mul, interpret_tUnit, tB] using congrArg interpret he

end

end OMA.S_mo_244826

open OMA.S_mo_244826 in
theorem OMA.solution : type_of% @OMA.S_mo_244826.main := by
  classical
  obtain ⟨β, hβ⟩ := root_exists
  exact ⟨R, inferInstance, inferInstance, noetherian_R,
    coordinateCocycle β hβ, @cocycle_continuous β hβ ⊥, cocycle_eq β hβ, not_coboundary β hβ⟩

