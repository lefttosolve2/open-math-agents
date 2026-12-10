import OMAReductions.R_mo_361229_R1_H3_R1
set_option maxHeartbeats 8000000 in
section
set_option synthInstance.maxHeartbeats 200000 in
section

noncomputable section

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R : Type} [CommRing R]

abbrev Stalk (m : MaximalSpectrum R) := Localization.AtPrime m.1
abbrev maximal (m : MaximalSpectrum R) := IsLocalRing.maximalIdeal (Stalk m)
abbrev Completed (m : MaximalSpectrum R) := AdicCompletion (maximal m) (Stalk m)

noncomputable def stageEquiv (m : MaximalSpectrum R) (n : ℕ) :
    (R ⧸ m.1 ^ n) ≃+* (Stalk m ⧸ maximal m ^ n) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdealPow m.1 (Stalk m) n).toRingEquiv

theorem stageEquiv_natural (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b)
    (z : R ⧸ m.1 ^ b) :
    Ideal.Quotient.factorPow (maximal m) h (stageEquiv m b z) =
      stageEquiv m a (Ideal.Quotient.factorPow m.1 h z) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

theorem eval_natural {A : Type*} [CommRing A] (I : Ideal A) {a b : ℕ} (h : a ≤ b)
    (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I b x) =
      AdicCompletion.evalₐ I a x := by
  have hk (n : ℕ) : I^n • (⊤ : Ideal A) ≤ I^n := Ideal.mul_le_left
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x (hk b),
      ← AdicCompletion.factor_eval_eq_evalₐ I x (hk a)]
  have hx := x.property h
  change Submodule.mapQ _ _ LinearMap.id _ (x.val b) = x.val a at hx
  change Ideal.Quotient.factorPow I h (Submodule.factor (hk b) (x.val b)) =
    Submodule.factor (hk a) (x.val a)
  rw [← hx]
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val b)
  rw [← hr]
  rfl

noncomputable def stageValue (m : MaximalSpectrum R) (n : ℕ) (x : Completed m) : R ⧸ m.1 ^ n :=
  (stageEquiv m n).symm (AdicCompletion.evalₐ (maximal m) n x)

theorem stageValue_natural (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b) (x : Completed m) :
    Ideal.Quotient.factorPow m.1 h (stageValue m b x) = stageValue m a x := by
  apply (stageEquiv m a).injective
  rw [← stageEquiv_natural m h]
  simpa [stageValue] using eval_natural (maximal m) h x

variable [IsNoetherianRing R] (hres : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))

def powerIdeal (m : MaximalSpectrum R) (n : ℕ) : FinIdeal R :=
  letI := hres m
  ⟨m.1 ^ n, Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n⟩

def readFinite (I : FinIdeal R) : profCompl R →+* R ⧸ I.1 :=
  (Pi.evalRingHom (fun J : FinIdeal R => R ⧸ J.1) I).comp (profCompl R).subtype

noncomputable def localStage (m : MaximalSpectrum R) (n : ℕ) :
    profCompl R →+* (Stalk m ⧸ maximal m ^ n) :=
  (stageEquiv m n).toRingHom.comp (readFinite (powerIdeal hres m n))

theorem localStage_natural (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b) :
    (Ideal.Quotient.factorPow (maximal m) h).comp (localStage hres m b) = localStage hres m a := by
  apply RingHom.ext
  intro x
  change Ideal.Quotient.factorPow (maximal m) h (stageEquiv m b (x.val (powerIdeal hres m b))) =
    stageEquiv m a (x.val (powerIdeal hres m a))
  exact (stageEquiv_natural m h (x.val (powerIdeal hres m b))).trans
    (congrArg (stageEquiv m a) (x.property (powerIdeal hres m b) (powerIdeal hres m a)
      (Ideal.pow_le_pow_right h)))

noncomputable def toProduct : profCompl R →+* ∀ m : MaximalSpectrum R, Completed m :=
  RingHom.pi fun m => AdicCompletion.liftRingHom (maximal m)
    (localStage hres m) (fun h => localStage_natural hres m h)

theorem stageValue_toProduct (m : MaximalSpectrum R) (n : ℕ) (x : profCompl R) :
    stageValue m n (toProduct hres x m) = x.val (powerIdeal hres m n) := by
  change (stageEquiv m n).symm (AdicCompletion.evalₐ _ _ (AdicCompletion.liftRingHom (maximal m)
    (localStage hres m) (fun h => localStage_natural hres m h) x)) = _
  rw [AdicCompletion.evalₐ_liftRingHom]
  exact (stageEquiv m n).symm_apply_apply _

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- Every finite-index ideal contains an intersection of powers of maximal
ideals, indexed by the finite maximal spectrum of its quotient. -/
theorem finite_quotient_power_cover {R : Type} [CommRing R] (I : FinIdeal R) :
    ∃ (n : ℕ) (m : MaximalSpectrum (R ⧸ I.1) → MaximalSpectrum R),
      (⨅ j, (m j).1 ^ n) ≤ I.1 := by
  let Q := R ⧸ I.1
  let : Finite Q := I.prop
  let q : R →+* Q := Ideal.Quotient.mk I.1
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let m (j : MaximalSpectrum Q) : MaximalSpectrum R :=
    ⟨j.1.comap q, Ideal.comap_isMaximal_of_surjective q hq⟩
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := Q)
  refine ⟨n, m, ?_⟩
  intro x hx
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  have h : q x ∈ ⨅ j : MaximalSpectrum Q, j.1 ^ n := by
    apply Ideal.mem_iInf.mpr
    intro j
    have hj := Ideal.mem_map_of_mem q (Ideal.mem_iInf.mp hx j)
    change q x ∈ Ideal.map q ((j.1.comap q) ^ n) at hj
    rwa [Ideal.map_pow, Ideal.map_comap_of_surjective q hq] at hj
  rw [← IsArtinianRing.nilradical_pow_eq_iInf Q n, hn] at h
  exact h

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- Consistent prescriptions on any collection of finite quotient coordinates
extend to an element of the full profinite completion. Finite approximation
is provided by a single element of the original ring on each finite list. -/
theorem lift_of_finite_approximation {R T : Type} [CommRing R]
    (J : T → FinIdeal R) (v : (i : T) → R ⧸ (J i).1)
    (approx : ∀ s : Finset T, ∃ r : R, ∀ i ∈ s, Ideal.Quotient.mk (J i).1 r = v i) :
    ∃ x : profCompl R, ∀ i, x.val (J i) = v i := by
  classical
  choose a ha using approx
  let β : FinIdeal R ⊕ T → Type := Sum.elim (fun I => R ⧸ I.1) (fun _ => PUnit)
  have (i : FinIdeal R ⊕ T) : Finite (β i) := by
    cases i with
    | inl I => exact I.prop
    | inr t => exact inferInstanceAs (Finite PUnit)
  let g (s : Finset (FinIdeal R ⊕ T)) : (i : FinIdeal R ⊕ T) → β i
    | .inl I => Ideal.Quotient.mk I.1 (a s.toRight)
    | .inr _ => PUnit.unit
  obtain ⟨χ, hχ⟩ := Finset.rado_selection g
  let x (I : FinIdeal R) : R ⧸ I.1 := χ (.inl I)
  have hx (I K : FinIdeal R) (hle : I.1 ≤ K.1) : Ideal.Quotient.factor hle (x I) = x K := by
    obtain ⟨t, _, ht⟩ := hχ {Sum.inl I, Sum.inl K}
    change Ideal.Quotient.factor hle (χ (.inl I)) = χ (.inl K)
    rw [ht _ (by simp), ht _ (by simp)]
    rfl
  refine ⟨⟨x, hx⟩, ?_⟩
  intro i
  obtain ⟨t, hst, ht⟩ := hχ {Sum.inl (J i), Sum.inr i}
  change χ (.inl (J i)) = v i
  rw [ht _ (by simp)]
  exact ha _ i (Finset.mem_toRight.mpr (hst (by simp)))

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

/-- Compatible residues at all powers of maximal ideals can be realized on
any finite list by one element of the ring. -/
theorem finite_power_approximation {R : Type} [CommRing R]
    (v : (m : MaximalSpectrum R) → (n : ℕ) → R ⧸ m.1 ^ n)
    (hv : ∀ (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b),
      Ideal.Quotient.factorPow m.1 h (v m b) = v m a)
    (s : Finset (MaximalSpectrum R × ℕ)) :
    ∃ r : R, ∀ p ∈ s, Ideal.Quotient.mk (p.1.1 ^ p.2) r = v p.1 p.2 := by
  classical
  let T := s.image Prod.fst
  let N := s.sup Prod.snd
  let J (m : T) : Ideal R := m.val.1 ^ N
  have hcop : Pairwise (fun i j : T => IsCoprime (J i) (J j)) := by
    intro i j hij
    exact (i.val.isCoprime_of_ne (Subtype.val_injective.ne hij)).pow
  obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective (I := J) hcop (fun m => v m.val N)
  refine ⟨r, ?_⟩
  intro p hp
  have hm : p.1 ∈ T := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hn : p.2 ≤ N := Finset.le_sup (f := Prod.snd) hp
  have htop : Ideal.Quotient.mk (p.1.1 ^ N) r = v p.1 N := hr ⟨p.1, hm⟩
  exact (congrArg (Ideal.Quotient.factorPow p.1.1 hn) htop).trans (hv _ hn)

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (hres : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))

theorem toProduct_injective : Function.Injective (toProduct hres) := by
  classical
  intro x y h
  have hs (m : MaximalSpectrum R) (n : ℕ) :
      x.val (powerIdeal hres m n) = y.val (powerIdeal hres m n) := by
    change @Eq (R ⧸ m.1 ^ n) _ _
    exact (stageValue_toProduct hres m n x).symm.trans
      ((congrArg (stageValue m n) (congrFun h m)).trans (stageValue_toProduct hres m n y))
  apply Subtype.ext
  funext I
  let Q := R ⧸ I.1
  let : Finite Q := I.prop
  obtain ⟨n, m, hbelow⟩ := finite_quotient_power_cover I
  let F (j : MaximalSpectrum Q) : Ideal R := (m j).1 ^ n
  let : ∀ j : MaximalSpectrum Q, Finite (R ⧸ F j) := fun j => (powerIdeal hres (m j) n).prop
  let U : FinIdeal R := ⟨⨅ j, F j,
    Finite.of_injective (Ideal.quotientInfToPiQuotient F) (Ideal.quotientInfToPiQuotient_inj F)⟩
  have hU : x.val U = y.val U := by
    apply Ideal.quotientInfToPiQuotient_inj F
    funext j
    let J := powerIdeal hres (m j) n
    have hj : U.1 ≤ J.1 := iInf_le F j
    have hf (z : R ⧸ U.1) :
        Ideal.quotientInfToPiQuotient F z j = Ideal.Quotient.factor hj z := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      rfl
    rw [hf, hf, x.property U J hj, y.property U J hj]
    exact hs (m j) n
  exact (x.property U I hbelow).symm.trans ((congrArg (Ideal.Quotient.factor hbelow) hU).trans
    (y.property U I hbelow))

theorem toProduct_surjective : Function.Surjective (toProduct hres) := by
  intro y
  let J (p : MaximalSpectrum R × ℕ) := powerIdeal hres p.1 p.2
  let v (p : MaximalSpectrum R × ℕ) : R ⧸ (J p).1 := stageValue p.1 p.2 (y p.1)
  have happ (s : Finset (MaximalSpectrum R × ℕ)) :
      ∃ r : R, ∀ p ∈ s, Ideal.Quotient.mk (J p).1 r = v p :=
    finite_power_approximation (fun m n => stageValue m n (y m))
      (fun m _ _ h => stageValue_natural m h (y m)) s
  obtain ⟨x, hx⟩ := lift_of_finite_approximation J v happ
  refine ⟨x, ?_⟩
  funext m
  apply AdicCompletion.ext_evalₐ
  intro n
  apply (stageEquiv m n).symm.injective
  change stageValue m n (toProduct hres x m) = stageValue m n (y m)
  rw [stageValue_toProduct]
  exact hx (m, n)

/-- Canonical decomposition of the exact finite-quotient profinite completion
of a Noetherian commutative ring with finite closed residue fields. -/
noncomputable def profiniteEquivCompletedStalks :
    profCompl R ≃+* ∀ m : MaximalSpectrum R, Completed m :=
  RingEquiv.ofBijective (toProduct hres) ⟨toProduct_injective hres, toProduct_surjective hres⟩

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

variable {R : Type} [CommRing R] [IsNoetherianRing R]

/-- Localization at a maximal ideal followed by completion keeps the closed
point's residue field. -/
noncomputable def closedResidueEquiv (m : MaximalSpectrum R) :
    (R ⧸ m.1) ≃+* IsLocalRing.ResidueField (Completed m) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal m.1 (Stalk m)).trans
    (RingEquiv.ofBijective (IsLocalRing.ResidueField.map (algebraMap (Stalk m) (Completed m)))
      (AdicCompletion.residueField_map_bijective (Stalk m)))

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Arithmetic

theorem int_jacobson_bot : Ideal.jacobson (⊥ : Ideal ℤ) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  have hu := (Ideal.mem_jacobson_bot.mp hx) x
  rcases Int.isUnit_iff.mp hu with h | h
  · nlinarith [sq_nonneg x]
  · nlinarith [sq_nonneg x]

theorem int_isJacobsonRing : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    exact int_jacobson_bot
  · let : P.IsMaximal := hP.isMaximal_of_ne_bot h
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- A field which is a finite integer module must be a finite field. -/
theorem finite_field_of_finite_int_module (K : Type*) [Field K] [Module.Finite ℤ K] :
    Finite K := by
  have hchar : ringChar K ≠ 0 := by
    intro h
    let : CharP K 0 := h ▸ (inferInstance : CharP K (ringChar K))
    let : CharZero K := CharP.charP_to_charZero K
    exact Int.not_isField
      (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective ℤ K)
        (Field.toIsField K))
  let : NeZero (ringChar K) := ⟨hchar⟩
  let : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  let : Module.Finite (ZMod (ringChar K)) K :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar K)) K
  exact Module.finite_of_finite (ZMod (ringChar K))

/-- The arithmetic Nullstellensatz in the finite-field form needed by the completion argument. -/
theorem finite_field_of_finiteType_int (K : Type*) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  let : IsJacobsonRing ℤ := int_isJacobsonRing
  let : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  exact finite_field_of_finite_int_module K

/-- Every closed residue field of a finite-type integer algebra is finite. -/
theorem finite_closed_residue (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R]
    (m : MaximalSpectrum R) : Finite (R ⧸ m.1) := by
  let := Ideal.Quotient.field m.1
  refine @finite_field_of_finiteType_int (R ⧸ m.1) (Ideal.Quotient.field m.1) ?_
  exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mk m.1).toIntAlgHom
    Ideal.Quotient.mk_surjective

end ProfiniteDomain.Arithmetic

/-!
# Reading local factors from an abstract product-ring isomorphism

This verifies the local-factor step of the w02 proof for MO 361229. The index
types of the two products can be infinite or empty.
-/

namespace ProfiniteDomain.LocalFactors

/-- An atom among the nonzero idempotents, ordered by multiplication. -/
def Primitive {A : Type*} [CommRing A] (e : A) : Prop :=
  e ≠ 0 ∧ IsIdempotentElem e ∧
    ∀ f : A, IsIdempotentElem f → e * f = f → f = 0 ∨ f = e

theorem local_idempotent_zero_or_one {A : Type*} [CommRing A] [IsLocalRing A]
    {e : A} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with h | h
  · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit h).mp he)
  · left
    have hc := (IsIdempotentElem.iff_eq_one_of_isUnit h).mp he.one_sub
    simpa using hc

variable {ι κ : Type*}
variable (R : ι → Type*) (S : κ → Type*)
variable [∀ i, CommRing (R i)] [∀ j, CommRing (S j)]

/-- The idempotent of a single coordinate. -/
noncomputable def coordinate (i : ι) : ∀ k, R k := by
  classical exact Pi.single i 1

@[simp] theorem coordinate_same (i : ι) : coordinate R i i = 1 := by
  classical simp [coordinate]

theorem coordinate_other {i k : ι} (h : k ≠ i) : coordinate R i k = 0 := by
  classical simp [coordinate, h]

theorem coordinate_idempotent (i : ι) : IsIdempotentElem (coordinate R i) := by
  classical
  change Pi.single i (1 : R i) * Pi.single i 1 = Pi.single i 1
  rw [← Pi.single_mul, one_mul]

variable [∀ i, IsLocalRing (R i)] [∀ j, IsLocalRing (S j)]

theorem coordinate_nonzero (i : ι) : coordinate R i ≠ 0 := by
  intro h
  simpa using congrFun h i

theorem coordinate_primitive (i : ι) : Primitive (coordinate R i) := by
  classical
  refine ⟨coordinate_nonzero R i, coordinate_idempotent R i, ?_⟩
  intro f hf h
  have hsingle : Pi.single i (f i) = f := by
    simpa [coordinate] using ((Pi.single_mul_left (f := f) (i := i) (1 : R i)).trans h)
  have hi : IsIdempotentElem (f i) := congrFun hf.eq i
  rcases local_idempotent_zero_or_one hi with hz | ho
  · exact Or.inl (by simpa [hz] using hsingle.symm)
  · exact Or.inr (by simpa [ho, coordinate] using hsingle.symm)

theorem primitive_iff_coordinate (e : ∀ i, R i) :
    Primitive e ↔ ∃ i, e = coordinate R i := by
  classical
  constructor
  · rintro ⟨hne, he, hmin⟩
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    have hoi : e i = 1 :=
      (local_idempotent_zero_or_one (show IsIdempotentElem (e i) from congrFun he.eq i)).resolve_left hi
    have hfix : e * coordinate R i = coordinate R i := by
      simpa [coordinate, hoi] using (Pi.single_mul_right (f := e) (i := i) (1 : R i)).symm
    exact ⟨i, ((hmin _ (coordinate_idempotent R i) hfix).resolve_left (coordinate_nonzero R i)).symm⟩
  · rintro ⟨i, rfl⟩
    exact coordinate_primitive R i

theorem coordinate_injective : Function.Injective (coordinate R) := by
  intro i j h
  by_contra hne
  have h' := congrFun h i
  rw [coordinate_same, coordinate_other R hne] at h'
  exact one_ne_zero h'

/-- All primitive idempotents in the product, indexed without repetition. -/
noncomputable def coordinateEquiv : ι ≃ {e : ∀ i, R i // Primitive e} :=
  Equiv.ofBijective (fun i => ⟨coordinate R i, coordinate_primitive R i⟩)
    ⟨fun _ _ h => coordinate_injective R (congrArg Subtype.val h), by
      intro e
      obtain ⟨i, hi⟩ := (primitive_iff_coordinate R e.val).mp e.property
      exact ⟨i, Subtype.ext hi.symm⟩⟩

section Transport

variable {A B : Type*} [CommRing A] [CommRing B]

theorem Primitive.map (f : A ≃+* B) {e : A} (h : Primitive e) : Primitive (f e) := by
  refine ⟨fun hz => h.1 (f.injective (by simpa using hz)), ?_, ?_⟩
  · change f e * f e = f e
    rw [← map_mul, h.2.1.eq]
  · intro a ha hef
    have hpre : IsIdempotentElem (f.symm a) := by
      change f.symm a * f.symm a = f.symm a
      rw [← map_mul, ha.eq]
    have hfix : e * f.symm a = f.symm a := by
      apply f.injective
      simpa using hef
    rcases h.2.2 _ hpre hfix with hz | he
    · exact Or.inl (by simpa using congrArg f hz)
    · exact Or.inr (by simpa using congrArg f he)

/-- An abstract ring isomorphism carries primitive idempotents bijectively. -/
def primitiveEquiv (f : A ≃+* B) : {e : A // Primitive e} ≃ {e : B // Primitive e} where
  toFun e := ⟨f e.val, e.property.map f⟩
  invFun e := ⟨f.symm e.val, e.property.map f.symm⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)

end Transport

variable (φ : (∀ i, R i) ≃+* (∀ j, S j))

/-- The induced bijection of the indices of the two products. -/
noncomputable def indexEquiv : ι ≃ κ :=
  (coordinateEquiv R).trans ((primitiveEquiv φ).trans (coordinateEquiv S).symm)

theorem map_coordinate (i : ι) :
    φ (coordinate R i) = coordinate S (indexEquiv R S φ i) :=
  congrArg Subtype.val ((coordinateEquiv S).apply_symm_apply
    (primitiveEquiv φ (coordinateEquiv R i))).symm

section Factor

omit [∀ i, IsLocalRing (R i)] [∀ j, IsLocalRing (S j)] in
open Classical in
theorem eval_single {i : ι} {j : κ}
    (h : φ (coordinate R i) = coordinate S j) (x : ∀ i, R i) :
    φ (Pi.single i (x i)) j = φ x j := by
  have heq : Pi.single i (x i) = coordinate R i * x := by
    simpa [coordinate] using (Pi.single_mul_left (f := x) (i := i) (1 : R i))
  simp [heq, map_mul, h]

/-- The isomorphism on factors cut out by a corresponding pair of idempotents. -/
noncomputable def factorEquivOfCoordinate {i : ι} {j : κ}
    (h : φ (coordinate R i) = coordinate S j) : R i ≃+* S j := by
  classical
  have hh : φ.symm (coordinate S j) = coordinate R i := by rw [← h, φ.symm_apply_apply]
  refine
    { toFun := fun a => φ (Pi.single i a) j
      invFun := fun b => φ.symm (Pi.single j b) i
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_
      map_add' := ?_ }
  · intro a
    simpa using eval_single S R φ.symm hh (φ (Pi.single i a))
  · intro b
    simpa using eval_single R S φ h (φ.symm (Pi.single j b))
  · intro a b
    simp [Pi.single_mul, map_mul]
  · intro a b
    simp [Pi.single_add, map_add]

/-- An abstract isomorphism between products of commutative local rings
restricts to a ring isomorphism on each corresponding pair of factors. -/
noncomputable def factorEquiv (i : ι) : R i ≃+* S (indexEquiv R S φ i) :=
  factorEquivOfCoordinate R S φ (map_coordinate R S φ i)

end Factor

end ProfiniteDomain.LocalFactors

namespace ProfiniteDomain.Decomposition

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [hNR : IsNoetherianRing R] [hNS : IsNoetherianRing S]
variable (hR : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))
variable (hS : ∀ m : MaximalSpectrum S, Finite (S ⧸ m.1))

include hR hS hNR hNS

/-- An abstract isomorphism of profinite completions matches closed points, identifying
the complete local ring and the original residue field at each pair of points. -/
theorem exists_closedPointMatching_of_finiteResidues (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S, ∀ m,
      Nonempty (Completed m ≃+* Completed (σ m)) ∧
      Nonempty ((R ⧸ m.1) ≃+* (S ⧸ (σ m).1)) := by
  let f := ((profiniteEquivCompletedStalks hR).symm.trans e).trans (profiniteEquivCompletedStalks hS)
  let σ := LocalFactors.indexEquiv (Completed (R := R)) (Completed (R := S)) f
  refine ⟨σ, fun m => ?_⟩
  let g : Completed m ≃+* Completed (σ m) :=
    LocalFactors.factorEquiv (Completed (R := R)) (Completed (R := S)) f m
  exact ⟨⟨g⟩, ⟨((closedResidueEquiv m).trans
    (IsLocalRing.ResidueField.mapEquiv g)).trans (closedResidueEquiv (σ m)).symm⟩⟩

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- The registered profinite completion of a finite-type integer algebra is the product
of its completed local rings at its closed points. -/
noncomputable def finiteTypeProfiniteEquiv (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] :
    profCompl R ≃+* ∀ m : MaximalSpectrum R, Completed m := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  exact profiniteEquivCompletedStalks (Arithmetic.finite_closed_residue R)

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- An abstract isomorphism of profinite completions matches closed points, identifying
the complete local ring and the original residue field at each pair of points. -/
theorem exists_closedPointMatching (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S, ∀ m,
      Nonempty (Completed m ≃+* Completed (σ m)) ∧
      Nonempty ((R ⧸ m.1) ≃+* (S ⧸ (σ m).1)) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  exact exists_closedPointMatching_of_finiteResidues (Arithmetic.finite_closed_residue R)
    (Arithmetic.finite_closed_residue S) e

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Components

/-- Incomparability and going down identify the height of each prime with the
height of its contraction. -/
theorem height_under_integral_goingDown {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Algebra.HasGoingDown A B] (P : Ideal B) [P.IsPrime] :
    P.height = (P.under A).height := by
  let f := PrimeSpectrum.comap (algebraMap A B)
  have hf : StrictMono f := fun _ _ h => Ideal.IsIntegral.comap_lt_comap h
  have hlift : ∀ a : PrimeSpectrum B, ∀ b : PrimeSpectrum A,
      b < f a → ∃ a' : PrimeSpectrum B, a' < a ∧ f a' = b := by
    intro a b hb
    obtain ⟨Q, hQa, hQ, hlo⟩ := Ideal.exists_ideal_lt_liesOver_of_lt
      (p := b.asIdeal) (q := a.asIdeal.under A) a.asIdeal hb
    let : Q.LiesOver b.asIdeal := hlo
    exact ⟨⟨Q, hQ⟩, hQa, PrimeSpectrum.ext_iff.mpr (Q.over_def b.asIdeal).symm⟩
  let a : PrimeSpectrum B := ⟨P, inferInstance⟩
  exact a.height_eq_orderHeight.trans ((Order.height_eq_of_strictMono f hf hlift a).trans
    (f a).height_eq_orderHeight.symm)

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

/-- A common height of closed points rises by one per variable over a
noetherian Jacobson base. -/
theorem height_maximal_mvPolynomial_of_base (C : Type*) [CommRing C] [IsNoetherianRing C]
    [IsJacobsonRing C] (b : ℕ) (hc : ∀ P : Ideal C, P.IsMaximal → P.height = b)
    (n : ℕ) (P : Ideal (MvPolynomial (Fin n) C)) (hP : P.IsMaximal) : P.height = b+n := by
  let : P.IsMaximal := hP
  induction n with
  | zero =>
    let e := MvPolynomial.isEmptyRingEquiv C (Fin 0)
    simpa only [Nat.cast_zero, add_zero] using
      (e.height_map P).symm.trans (hc (P.map e) (Ideal.map_isMaximal_of_equiv e))
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv C n).toRingEquiv
    let Q := P.map e
    let : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := Q.under (MvPolynomial (Fin n) C)
    have hp : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    let : Q.LiesOver p := ⟨rfl⟩
    have hQ : Q.height = p.height + 1 := Polynomial.height_eq_height_add_one p Q
    calc
      P.height = Q.height := (e.height_map P).symm
      _ = (b : ℕ∞) + n + 1 := hQ.trans (congrArg (· + 1) (ih p hp))
      _ = (b : ℕ∞) + (n+1 : ℕ) := by simp [Nat.cast_add, add_assoc]

/-- The maximal ideals of the integer principal open D(z) all have height one.
The element z² + 1 remains a nonunit in the localization. -/
theorem height_maximal_integer_away (z : ℤ) (hz : z ≠ 0) (P : Ideal (Localization.Away z))
    [P.IsMaximal] : P.height = 1 := by
  let C := Localization.Away z
  have hpow : Submonoid.powers z ≤ nonZeroDivisors ℤ := powers_le_nonZeroDivisors_of_noZeroDivisors hz
  let : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C hpow
  let : IsPrincipalIdealRing C := ⟨fun I => by
    rw [← IsLocalization.map_under (Submonoid.powers z) C I]
    infer_instance⟩
  have hinj : Function.Injective (algebraMap ℤ C) := IsLocalization.injective C hpow
  apply IsPrincipalIdealRing.height_eq_one_of_isMaximal P
  intro hf
  -- The nonunit z² + 1 is coprime to every power of z.
  have hx : z * z + 1 ≠ 0 := by nlinarith [sq_nonneg z]
  have hmap : algebraMap ℤ C (z * z + 1) ≠ 0 := by
    intro h
    apply hx
    apply hinj
    simpa using h
  have hu : IsUnit (algebraMap ℤ C (z * z + 1)) :=
    isUnit_iff_exists_inv.mpr (hf.mul_inv_cancel hmap)
  obtain ⟨k, hk⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := C) z).mp hu
  have hc : IsCoprime (z * z + 1) z := ⟨1, -z, by ring⟩
  have hunit : IsUnit (z * z + 1) := (hc.pow_right (n := k)).isUnit_of_dvd hk
  rcases Int.isUnit_iff.mp hunit with h | h
  · have hzz : z * z = 0 := by linarith
    exact (mul_eq_zero.mp hzz).elim hz hz
  · nlinarith [sq_nonneg z]

/-- Noether-normalized integer algebras on D(z) have uniform closed local
dimension. The finite integral injective normalization is a stated input. -/
theorem localDimension_eq_global_of_integer_open_normalization (z : ℤ) (hz : z ≠ 0)
    (n : ℕ) (A : Type*) [CommRing A] [IsDomain A]
    [Algebra (MvPolynomial (Fin n) (Localization.Away z)) A]
    [Algebra.IsIntegral (MvPolynomial (Fin n) (Localization.Away z)) A]
    [FaithfulSMul (MvPolynomial (Fin n) (Localization.Away z)) A]
    (m : Ideal A) [m.IsMaximal] : ringKrullDim (Localization.AtPrime m) = ringKrullDim A := by
  let C := Localization.Away z
  let hFT : Algebra.FiniteType ℤ C := by
    change Algebra.FiniteType ℤ (Localization.Away z)
    infer_instance
  let D := MvPolynomial (Fin n) C
  have hpow : Submonoid.powers z ≤ nonZeroDivisors ℤ := powers_le_nonZeroDivisors_of_noZeroDivisors hz
  let : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C hpow
  let : IsPrincipalIdealRing C := ⟨fun I => by
    rw [← IsLocalization.map_under (Submonoid.powers z) C I]
    infer_instance⟩
  let : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing ℤ C
  let : IsJacobsonRing ℤ := Arithmetic.int_isJacobsonRing
  let : IsJacobsonRing C := isJacobsonRing_of_finiteType (A := ℤ) (B := C)
  have hclosed (P : Ideal A) (hp : P.IsMaximal) : P.height = (1 : ℕ∞) + n := by
    let : P.IsMaximal := hp
    exact (height_under_integral_goingDown (A := D) P).trans
      (height_maximal_mvPolynomial_of_base C 1 (fun Q hQ => @height_maximal_integer_away z hz Q hQ)
        n (P.under D) (Ideal.IsMaximal.under D P))
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m]
  refine le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top') ?_
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro P hP
  rw [hclosed P hP, hclosed m inferInstance]

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

/-- A finite collection of elements integral after base and target localization
has a single denominator which makes every element integral in the original algebra. -/
theorem exists_common_integral_multiple {C A C' A' : Type*} [CommRing C] [CommRing A]
    [CommRing C'] [CommRing A'] [Algebra C A] [Algebra C C'] [Algebra A A']
    [Algebra C A'] [Algebra C' A'] [IsScalarTower C A A'] [IsScalarTower C C' A']
    (M : Submonoid C) [IsLocalization M C']
    [IsLocalization (Algebra.algebraMapSubmonoid A M) A']
    (t : Finset A) (h : ∀ x ∈ t, IsIntegral C' (algebraMap A A' x)) :
    ∃ c : M, ∀ x ∈ t, IsIntegral C ((c : C) • x) := by
  classical
  have single (x : A) (hx : IsIntegral C' (algebraMap A A' x)) :
      ∃ c : M, IsIntegral C ((c : C) • x) := by
    obtain ⟨u, hu⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M (algebraMap A A' x) hx
    have hux : IsIntegral C (algebraMap A A' ((u : C) • x)) := by
      simpa only [Submonoid.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply] using hu
    obtain ⟨v, hv, hint⟩ := IsLocalization.exists_isIntegral_smul_of_isIntegral_map
      (Sₘ := A') M hux
    exact ⟨⟨v * u, M.mul_mem hv u.property⟩, by simpa only [mul_smul] using hint⟩
  induction t using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a t hat ih =>
    obtain ⟨u, hu⟩ := single a (h a (Finset.mem_insert_self _ _))
    obtain ⟨v, hv⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    refine ⟨u * v, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simpa only [Submonoid.coe_mul, mul_comm (u : C) (v : C), mul_smul] using
        IsIntegral.smul (v : C) hu
    · simpa only [Submonoid.coe_mul, mul_smul] using IsIntegral.smul (u : C) (hv x hx)

/-- Applied to the finite-type generators, one denominator suffices for all
the monic polynomial relations in a generic Noether normalization. -/
theorem exists_integral_multiple_generators {C A C' A' : Type*} [CommRing C] [CommRing A]
    [CommRing C'] [CommRing A'] [Algebra C A] [Algebra C C'] [Algebra A A']
    [Algebra C A'] [Algebra C' A'] [IsScalarTower C A A'] [IsScalarTower C C' A']
    [Algebra.FiniteType C A] [Algebra.IsIntegral C' A'] (M : Submonoid C) [IsLocalization M C']
    [IsLocalization (Algebra.algebraMapSubmonoid A M) A'] :
    ∃ (t : Finset A) (c : M), Algebra.adjoin C (t : Set A) = ⊤ ∧
      ∀ x ∈ t, IsIntegral C ((c : C) • x) := by
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra C A).FG)
  obtain ⟨c, hc⟩ := exists_common_integral_multiple (C' := C') (A' := A') M t
    (fun x _ => Algebra.IsIntegral.isIntegral (algebraMap A A' x))
  exact ⟨t, c, ht, hc⟩

/-- After the common denominator is inverted, each original generator becomes
integral over the corresponding localized base. -/
theorem integral_image_of_unit_multiple {C A L B : Type*}
    [CommRing C] [CommRing A] [CommRing L] [CommRing B]
    [Algebra C A] [Algebra C L] [Algebra C B] [Algebra A B] [Algebra L B]
    [IsScalarTower C A B] [IsScalarTower C L B]
    {c : C} {x : A} (hc : IsUnit (algebraMap C L c)) (hx : IsIntegral C (c • x)) :
    IsIntegral L (algebraMap A B x) := by
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv'.mp hc
  have hu : algebraMap L B t * algebraMap C B c = 1 := by
    simpa only [map_mul, map_one, ← IsScalarTower.algebraMap_apply] using congrArg (algebraMap L B) ht
  apply IsIntegral.of_mul_unit (x := algebraMap A B x) (y := algebraMap C B c) (r := t) hu
  have h := (hx.map (IsScalarTower.toAlgHom C A B)).tower_top (A := L)
  simpa only [IsScalarTower.toAlgHom_apply, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply, mul_comm (algebraMap C B c) _] using h

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

/-- The localized target is integral once a common denominator for integral
multiples of a finite algebra generating set is inverted. -/
theorem integral_on_one_open_of_generator_multiples {C A L B : Type*}
    [CommRing C] [CommRing A] [CommRing L] [CommRing B]
    [Algebra C A] [Algebra C L] [Algebra C B] [Algebra A B] [Algebra L B]
    [IsScalarTower C A B] [IsScalarTower C L B]
    (c : C) [IsLocalization.Away (algebraMap C A c) B]
    (unit : IsUnit (algebraMap C L c)) (t : Finset A) (ht : Algebra.adjoin C (t : Set A) = ⊤)
    (hm : ∀ x ∈ t, IsIntegral C (c • x)) : Algebra.IsIntegral L B := by
  let f := IsScalarTower.toAlgHom C A B
  let I := (integralClosure L B).restrictScalars C
  have hle : Algebra.adjoin C (t : Set A) ≤ I.comap f := by
    apply Algebra.adjoin_le
    intro x hx
    exact integral_image_of_unit_multiple (A := A) (B := B) unit (hm x hx)
  rw [ht] at hle
  have halg (x : A) : IsIntegral L (algebraMap A B x) := hle (show x ∈ (⊤ : Subalgebra C A) from trivial)
  constructor
  intro b
  obtain ⟨⟨x, ⟨s, hs⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers (algebraMap C A c)) b
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff s (algebraMap C A c)).mp hs
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp (unit.pow k)
  apply IsIntegral.of_mul_unit (y := algebraMap A B s) (r := v)
  · rw [← hk, map_pow, ← IsScalarTower.algebraMap_apply C A B]
    simpa only [map_mul, map_pow, map_one, ← IsScalarTower.algebraMap_apply C L B] using
      congrArg (algebraMap L B) hv
  · exact hb.symm ▸ halg x

/-- An integral localization of a finite-type map spreads to one principal
open. The statement records the denominator before choosing its two localizations. -/
theorem exists_one_integral_open {C A C' A' : Type*} [CommRing C] [CommRing A]
    [CommRing C'] [CommRing A'] [Algebra C A] [Algebra C C'] [Algebra A A']
    [Algebra C A'] [Algebra C' A'] [IsScalarTower C A A'] [IsScalarTower C C' A']
    [Algebra.FiniteType C A] [Algebra.IsIntegral C' A'] (M : Submonoid C) [IsLocalization M C']
    [IsLocalization (Algebra.algebraMapSubmonoid A M) A'] :
    ∃ c : M, ∀ (L B : Type) [CommRing L] [CommRing B] [Algebra C L] [Algebra C B]
      [Algebra A B] [Algebra L B] [IsScalarTower C A B] [IsScalarTower C L B]
      [IsLocalization.Away (algebraMap C A (c : C)) B],
      IsUnit (algebraMap C L (c : C)) → Algebra.IsIntegral L B := by
  obtain ⟨t, c, ht, hm⟩ := exists_integral_multiple_generators (A := A) (C' := C') (A' := A') M
  refine ⟨c, ?_⟩
  intro L B _ _ _ _ _ _ _ _ _ hc
  exact integral_on_one_open_of_generator_multiples (c : C) hc t ht hm

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

/-- Rescaling all affine coordinates by a unit is an automorphism. -/
noncomputable def dilateCoordinates (K : Type*) [CommRing K] (ι : Type*) (u : Kˣ) :
    MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : ι => MvPolynomial.C (u : K) * MvPolynomial.X i)
    (MvPolynomial.aeval fun i : ι => MvPolynomial.C (↑u⁻¹ : K) * MvPolynomial.X i)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← MvPolynomial.C_mul]
      simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← MvPolynomial.C_mul]
      simp)

/-- Normalization of the rational generic fiber can be chosen so that all of
its independent coordinates are images of elements of the original algebra. -/
theorem exists_lifted_generic_normalization (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Algebra ℚ B] [Algebra.FiniteType ℚ B] [Nontrivial B]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) B] :
    ∃ (n : ℕ) (g : MvPolynomial (Fin n) ℚ →ₐ[ℚ] B), Function.Injective g ∧ g.IsIntegral ∧
      ∀ i : Fin n, ∃ x : A, algebraMap A B x = g (MvPolynomial.X i) := by
  obtain ⟨n, h, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℚ B
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite M
    (fun i : Fin n => h (MvPolynomial.X i))
  obtain ⟨z, hz, heq⟩ := b.property
  have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
  let u : ℚˣ := Units.mk0 (z : ℚ) (Int.cast_ne_zero.mpr hz0)
  let d := dilateCoordinates ℚ (Fin n) u
  let g := h.comp d.toAlgHom
  refine ⟨n, g, hinj.comp d.injective, ?_, ?_⟩
  · exact RingHom.IsIntegral.trans d.toRingEquiv.toRingHom h.toRingHom
      (RingHom.isIntegral_of_surjective _ d.surjective) hint
  · intro i
    obtain ⟨x, hx⟩ := hb i
    have hval : (b : A) = (z : A) := by simpa using heq.symm
    refine ⟨x, hx.trans ?_⟩
    change (b : A) • h (MvPolynomial.X i) = g (MvPolynomial.X i)
    rw [hval]
    simp [g, d, dilateCoordinates, u, Algebra.smul_def, MvPolynomial.C_eq_algebraMap,
      -MvPolynomial.algebraMap_eq]

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

/-- Rational normalization with lifted coordinates descends to one integer open. -/
theorem exists_integer_open_normalization_of_generic (A B : Type)
    [CommRing A] [CommRing B] [Algebra.FiniteType ℤ A]
    [Algebra A B] [Algebra ℚ B] [Algebra.FiniteType ℚ B] [Nontrivial B]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) B] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ n : ℕ,
      ∃ f : MvPolynomial (Fin n) (Localization.Away z) →+* Localization.Away (z : A),
        Function.Injective f ∧ RingHom.IsIntegral
          (R := MvPolynomial (Fin n) (Localization.Away z))
          (A := Localization.Away (z : A)) f := by
  classical
  obtain ⟨n, g, hg, hgi, hx⟩ := exists_lifted_generic_normalization A B
  choose x hx using hx
  let C := MvPolynomial (Fin n) ℤ
  let C' := MvPolynomial (Fin n) ℚ
  let h : C →ₐ[ℤ] A := MvPolynomial.aeval x
  let : Algebra C C' := MvPolynomial.algebraMvPolynomial
  have hcomm : (algebraMap A B).comp h.toRingHom =
      g.toRingHom.comp (algebraMap C C') := by
    apply MvPolynomial.ringHom_ext'
    · exact Subsingleton.elim _ _
    · intro i
      change (algebraMap A B) ((MvPolynomial.aeval (R := ℤ) x) (MvPolynomial.X i)) =
        g ((MvPolynomial.map (algebraMap ℤ ℚ)) (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X, MvPolynomial.map_X]
      exact hx i
  have hh : Function.Injective h := by
    intro p q hpq
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    apply hg
    change g (algebraMap C C' p) = g (algebraMap C C' q)
    exact (DFunLike.congr_fun hcomm p).symm.trans
      ((congrArg (algebraMap A B) hpq).trans (DFunLike.congr_fun hcomm q))
  let : Algebra C A := h.toRingHom.toAlgebra
  let : Algebra C B := ((algebraMap A B).comp h.toRingHom).toAlgebra
  let : Algebra C' B := g.toRingHom.toAlgebra
  let : IsScalarTower C A B := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower C C' B := IsScalarTower.of_algebraMap_eq' hcomm
  let : Algebra.FiniteType C A := Algebra.FiniteType.of_restrictScalars_finiteType ℤ C A
  let : Algebra.IsIntegral C' B := ⟨hgi⟩
  let M := Algebra.algebraMapSubmonoid C (nonZeroDivisors ℤ)
  let : IsLocalization M C' := by
    change IsLocalization ((nonZeroDivisors ℤ).map MvPolynomial.C) C'
    infer_instance
  have hM : Algebra.algebraMapSubmonoid A M =
      Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ) := by
    ext a
    simp only [M, Algebra.algebraMapSubmonoid, Submonoid.mem_map]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hza⟩
      exact ⟨z, hz, by simpa only [← IsScalarTower.algebraMap_apply] using hza⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨algebraMap ℤ C z, ⟨z, hz, rfl⟩, (IsScalarTower.algebraMap_apply ℤ C A z).symm⟩
  let : IsLocalization (Algebra.algebraMapSubmonoid A M) B := hM.symm ▸ inferInstance
  obtain ⟨c, hc⟩ := exists_one_integral_open (A := A) (C' := C') (A' := B) M
  obtain ⟨z, hz, hzc⟩ := c.property
  have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
  let L := MvPolynomial (Fin n) (Localization.Away z)
  let T := Localization.Away (z : A)
  let : Algebra C L := MvPolynomial.algebraMvPolynomial
  have hcA : algebraMap C A (c : C) = (z : A) := by
    rw [← hzc]
    exact (IsScalarTower.algebraMap_apply ℤ C A z).symm
  let : IsLocalization.Away (c : C) L := by
    rw [← hzc]
    change IsLocalization (Submonoid.powers (MvPolynomial.C z)) L
    rw [← Submonoid.map_powers]
    infer_instance
  let : IsLocalization.Away (algebraMap C A (c : C)) T := hcA.symm ▸ inferInstance
  let : Algebra L T := localizationAlgebra (Submonoid.powers (c : C)) A
  let : IsScalarTower C L T :=
    isScalarTower_localizationAlgebra (Submonoid.powers (c : C)) A
  have hu : IsUnit (algebraMap C L (c : C)) :=
    IsLocalization.Away.algebraMap_isUnit (S := L) (c : C)
  let : Algebra.IsIntegral L T := hc L T hu
  refine ⟨z, hz0, n, algebraMap L T, ?_, ?_⟩
  · exact localizationAlgebra_injective (M := Submonoid.powers (c : C)) (S := A) L T hh
  · exact fun t => Algebra.IsIntegral.isIntegral t

open scoped TensorProduct

/-- A characteristic-zero affine integral integer algebra has an injective
integral polynomial normalization after inverting a nonzero integer. -/
theorem exists_integer_open_normalization (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ n : ℕ,
      ∃ f : MvPolynomial (Fin n) (Localization.Away z) →+* Localization.Away (z : A),
        Function.Injective f ∧ RingHom.IsIntegral
          (R := MvPolynomial (Fin n) (Localization.Away z))
          (A := Localization.Away (z : A)) f := by
  letI : Algebra A (ℚ ⊗[ℤ] A) := Algebra.TensorProduct.rightAlgebra
  let B := ℚ ⊗[ℤ] A
  have hM : Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ) ≤ nonZeroDivisors A := by
    rintro r ⟨z, hz, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero
      (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz))
  let : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hM
  exact exists_integer_open_normalization_of_generic A B

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

variable {A : Type*} [CommRing A]

/-- A product of witnesses lies in every ideal on the list while avoiding the prime. -/
private theorem exists_separator (P : Ideal A) (hp : P.IsPrime)
    (T : Finset (Ideal A)) (hT : ∀ Q ∈ T, ¬ Q ≤ P) :
    ∃ a : A, a ∉ P ∧ ∀ Q ∈ T, a ∈ Q := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
  | @insert Q T hQT ih =>
    have hQP := hT Q (Finset.mem_insert_self Q T)
    have hex : ∃ x : A, x ∈ Q ∧ x ∉ P := by
      by_contra! h
      exact hQP (fun x hx => h x hx)
    obtain ⟨x, hxQ, hxP⟩ := hex
    obtain ⟨y, hyP, hy⟩ := ih (fun J hJ => hT J (Finset.mem_insert_of_mem hJ))
    refine ⟨x * y, fun h => (hp.mem_or_mem h).elim hxP hyP, ?_⟩
    intro J hJ
    rcases Finset.mem_insert.mp hJ with rfl | hJ
    · exact J.mul_mem_right y hxQ
    · exact J.mul_mem_left x (hy J hJ)

/-- Every basic open meeting a given irreducible component contains a closed point
of that component which belongs to no other irreducible component. -/
theorem exists_closedPoint_on_only_component [IsNoetherianRing A] [IsJacobsonRing A]
    (P : minimalPrimes A) (f : A) (hf : f ∉ P.1) :
    ∃ m : MaximalSpectrum A, P.1 ≤ m.1 ∧ f ∉ m.1 ∧
      ∀ Q : minimalPrimes A, Q.1 ≤ m.1 → Q = P := by
  classical
  have hp : P.1.IsPrime := P.property.1.1
  let others := (minimalPrimes.finite_of_isNoetherianRing A).toFinset.erase P.1
  have hothers : ∀ Q ∈ others, ¬ Q ≤ P.1 := by
    intro Q hQ hle
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hQ
    have hmin : Q ∈ minimalPrimes A := by simpa using hmem
    exact hne (le_antisymm hle (P.property.2 ⟨hmin.1.1, bot_le⟩ hle))
  obtain ⟨a, haP, ha⟩ := exists_separator P.1 hp others hothers
  have haf : a * f ∉ P.1 := fun h => (hp.mem_or_mem h).elim haP hf
  obtain ⟨M, hPM, hM, hafM⟩ : ∃ M : Ideal A, P.1 ≤ M ∧ M.IsMaximal ∧ a * f ∉ M := by
    by_contra! h
    apply haf
    rw [← isJacobsonRing_iff_prime_eq.mp (inferInstance : IsJacobsonRing A) P.1 hp]
    exact Ideal.mem_sInf.mpr fun J hJ => h J hJ.1 hJ.2
  refine ⟨⟨M, hM⟩, hPM, fun h => hafM (M.mul_mem_left a h), ?_⟩
  intro Q hQM
  apply Subtype.ext
  by_contra hne
  have hmem : Q.1 ∈ others := by
    apply Finset.mem_erase.mpr
    exact ⟨hne, by simp⟩
  exact hafM (M.mul_mem_right f (hQM (ha Q.1 hmem)))

/-- At a closed point private to a component, the entire interval of primes
below the maximal ideal belongs to that component. This identifies the prime
chains available for computing the local dimension on the component. -/
theorem le_every_prime_below_private_closedPoint
    (P : minimalPrimes A) (m : MaximalSpectrum A)
    (hprivate : ∀ Q : minimalPrimes A, Q.1 ≤ m.1 → Q = P)
    (J : Ideal A) (hJ : J.IsPrime) (hJm : J ≤ m.1) : P.1 ≤ J := by
  let : J.IsPrime := hJ
  obtain ⟨Q, hQ, hQJ⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := J) bot_le
  have heq := hprivate ⟨Q, hQ⟩ (hQJ.trans hJm)
  exact (congrArg Subtype.val heq) ▸ hQJ

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

variable {A : Type*} [CommRing A]

/-- The point of a closed affine subscheme determined by an ambient prime
containing the defining ideal. -/
def quotientPoint (I : Ideal A) (q : PrimeSpectrum A) (hIq : I ≤ q.asIdeal) :
    PrimeSpectrum (A ⧸ I) :=
  ⟨q.asIdeal.map (Ideal.Quotient.mk I), Ideal.isPrime_map_quotientMk_of_isPrime hIq⟩

/-- If every prime below a point contains I, quotienting by I preserves its
entire interval of generalizations, including its specialization order. -/
def quotientPrimeInterval (I : Ideal A) (m : PrimeSpectrum A)
    (h : ∀ q : PrimeSpectrum A, q ≤ m → I ≤ q.asIdeal) :
    Set.Iic m ≃o Set.Iic (quotientPoint I m (h m le_rfl)) where
  toFun q := ⟨quotientPoint I q.1 (h q.1 q.2), Ideal.map_mono q.2⟩
  invFun q := by
    let mk := Ideal.Quotient.mk I
    refine ⟨⟨q.1.asIdeal.comap mk, Ideal.comap_isPrime mk q.1.asIdeal⟩, ?_⟩
    have hle : q.1.asIdeal.comap mk ≤ (m.asIdeal.map mk).comap mk :=
      Ideal.comap_mono q.2
    exact hle.trans_eq (Ideal.comap_map_mk (h m le_rfl))
  left_inv q := by
    apply Subtype.ext
    apply PrimeSpectrum.ext_iff.mpr
    change (q.1.asIdeal.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = q.1.asIdeal
    exact Ideal.comap_map_mk (h q.1 q.2)
  right_inv q := by
    apply Subtype.ext
    apply PrimeSpectrum.ext_iff.mpr
    change (q.1.asIdeal.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) = q.1.asIdeal
    exact Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q.1.asIdeal
  map_rel_iff' := by
    intro q r
    change q.1.asIdeal.map (Ideal.Quotient.mk I) ≤ r.1.asIdeal.map (Ideal.Quotient.mk I) ↔
      q.1.asIdeal ≤ r.1.asIdeal
    rw [Ideal.map_le_iff_le_comap, Ideal.comap_map_mk (h r.1 r.2)]

/-- The ambient local ring and the local ring of the closed subscheme have
equal Krull dimension under the interval hypothesis. -/
theorem localDimension_eq_quotient (I : Ideal A) (m : PrimeSpectrum A)
    (h : ∀ q : PrimeSpectrum A, q ≤ m → I ≤ q.asIdeal) :
    ringKrullDim (Localization.AtPrime m.asIdeal) =
      ringKrullDim (Localization.AtPrime (quotientPoint I m (h m le_rfl)).asIdeal) := by
  let q := quotientPoint I m (h m le_rfl)
  let ambient := IsLocalization.AtPrime.primeSpectrumOrderIso
    (Localization.AtPrime m.asIdeal) m.asIdeal
  let component := IsLocalization.AtPrime.primeSpectrumOrderIso
    (Localization.AtPrime q.asIdeal) q.asIdeal
  exact Order.krullDim_eq_of_orderIso ((ambient.trans (quotientPrimeInterval I m h)).trans component.symm)

/-- Each irreducible component has closed points in every basic open meeting
it at which its own local dimension equals the ambient local dimension. -/
theorem exists_closedPoint_with_component_dimension [IsNoetherianRing A] [IsJacobsonRing A]
    (P : minimalPrimes A) (f : A) (hf : f ∉ P.1) :
    ∃ (m : MaximalSpectrum A) (hPm : P.1 ≤ m.asIdeal), f ∉ m.asIdeal ∧
      ringKrullDim (Localization.AtPrime m.toPrimeSpectrum.asIdeal) =
        ringKrullDim (Localization.AtPrime (quotientPoint P.1 m.toPrimeSpectrum hPm).asIdeal) := by
  obtain ⟨m, hPm, hfm, hprivate⟩ := exists_closedPoint_on_only_component P f hf
  refine ⟨m, hPm, hfm, localDimension_eq_quotient P.1 m.toPrimeSpectrum ?_⟩
  intro q hqm
  exact le_every_prime_below_private_closedPoint P m hprivate q.asIdeal q.isPrime hqm

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

open IsLocalRing

/-- A system of at most `n` parameters, expressed solely in the local ring. -/
def ParameterCover (A : Type*) [CommRing A] [IsLocalRing A] (n : ℕ) : Prop :=
  ∃ s : Finset A, s.card ≤ n ∧ Ideal.span (s : Set A) ≤ maximalIdeal A ∧
    ∃ k : ℕ, maximalIdeal A ^ k ≤ Ideal.span (s : Set A)

/-- The least number of generators in these covers computes local dimension. -/
theorem parameterCover_iff_height_le (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (n : ℕ) : ParameterCover A n ↔ (maximalIdeal A).height ≤ n := by
  constructor
  · rintro ⟨s, hcard, hproper, k, hpower⟩
    have hmin : maximalIdeal A ∈ (Ideal.span (s : Set A)).minimalPrimes := by
      refine ⟨⟨inferInstance, hproper⟩, ?_⟩
      intro J hJ _
      let : J.IsPrime := hJ.1
      exact Ideal.IsPrime.le_of_pow_le (hpower.trans hJ.2)
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans (by exact_mod_cast hcard)
  · intro h
    obtain ⟨s, hmin, hcard⟩ :=
      (maximalIdeal A).exists_finset_card_eq_height_of_isNoetherianRing
    have hrad : maximalIdeal A ≤ (Ideal.span (s : Set A)).radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun J hJ => ?_
      exact hmin.2 ⟨hJ.2, hJ.1⟩ (le_maximalIdeal hJ.2.ne_top)
    obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
      (IsNoetherian.noetherian (maximalIdeal A))
    refine ⟨s, ?_, hmin.le, k, hk⟩
    exact_mod_cast hcard.trans_le h

/-- Extending the maximal ideal carries every parameter cover forward. -/
theorem ParameterCover.map {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B) (hm : (maximalIdeal A).map f = maximalIdeal B) {n : ℕ}
    (h : ParameterCover A n) : ParameterCover B n := by
  classical
  obtain ⟨s, hs, hsm, k, hk⟩ := h
  refine ⟨s.image f, Finset.card_image_le.trans hs, ?_, k, ?_⟩
  · simpa only [← hm, Finset.coe_image, ← Ideal.map_span] using Ideal.map_mono (f := f) hsm
  · simpa only [← hm, Finset.coe_image, ← Ideal.map_span, ← Ideal.map_pow] using
      Ideal.map_mono (f := f) hk

/-- Evaluation on each infinitesimal quotient and Nakayama lift parameter covers
back to the original noetherian local ring. The auxiliary local ring may be arbitrary. -/
theorem ParameterCover.descend {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    (f : A →+* B) (hm : (maximalIdeal A).map f = maximalIdeal B)
    (truncation : ∀ k : ℕ, ∃ g : B →+* A ⧸ maximalIdeal A ^ k,
      g.comp f = Ideal.Quotient.mk (maximalIdeal A ^ k)) {n : ℕ} (h : ParameterCover B n) :
    ParameterCover A n := by
  classical
  obtain ⟨s, hcard, hproper, k, hpow⟩ := h
  let m := maximalIdeal A
  let mk := Ideal.Quotient.mk (m ^ (k + 1))
  obtain ⟨g, hg⟩ := truncation (k + 1)
  choose lift hlift using fun b : B => (Ideal.Quotient.mk_surjective (I := m ^ (k+1)) (g b))
  let t := s.image lift
  let I := Ideal.span (t : Set A)
  have hI : I.map mk = (Ideal.span (s : Set B)).map g := by
    change (Ideal.span ((s.image lift : Finset A) : Set A)).map mk = _
    rw [Ideal.map_span, Ideal.map_span, Finset.coe_image, Set.image_image]
    exact congrArg (fun v : B → A ⧸ m ^ (k + 1) => Ideal.span (v '' (s : Set B))) (funext hlift)
  have hm' : (maximalIdeal B).map g = m.map mk := by rw [← hm, Ideal.map_map, hg]
  have hIm : I ≤ m := by
    have himage : I.map mk ≤ m.map mk := by rw [hI, ← hm']; exact Ideal.map_mono hproper
    have hle := Ideal.map_le_iff_le_comap.mp himage
    exact hle.trans_eq (Ideal.comap_map_mk (Ideal.pow_le_self (Nat.succ_ne_zero k)))
  have hpow' : (m ^ k).map mk ≤ I.map mk := by
    rw [Ideal.map_pow, ← hm', hI, ← Ideal.map_pow]
    exact Ideal.map_mono hpow
  have hlifted : m ^ k ≤ I ⊔ m ^ (k+1) := by
    have hh := Ideal.map_le_iff_le_comap.mp hpow'
    rw [Ideal.comap_map_of_surjective' mk Ideal.Quotient.mk_surjective I] at hh
    simpa only [mk, Ideal.mk_ker] using hh
  have hfinal : m ^ k ≤ I :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian (m ^ k))
      (maximalIdeal_le_jacobson (⊥ : Ideal A)) (by simpa only [m, Ideal.smul_eq_mul, pow_succ'] using hlifted)
  exact ⟨t, Finset.card_image_le.trans hcard, hIm, k, hfinal⟩

end ProfiniteDomain.Components

namespace ProfiniteDomain.Components

open IsLocalRing

/-- Parameter covers in a noetherian local ring and in its completion have the
same possible sizes. Only the finite quotients and Nakayama are used. -/
theorem parameterCover_adicCompletion_iff (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (n : ℕ) :
    ParameterCover (AdicCompletion (maximalIdeal A) A) n ↔ ParameterCover A n := by
  let f := algebraMap A (AdicCompletion (maximalIdeal A) A)
  have hm : (maximalIdeal A).map f = maximalIdeal (AdicCompletion (maximalIdeal A) A) :=
    AdicCompletion.maximalIdeal_eq_map.symm
  constructor
  · apply ParameterCover.descend f hm
    intro k
    refine ⟨(AdicCompletion.evalₐ (maximalIdeal A) k).toRingHom, ?_⟩
    ext x
    exact (AdicCompletion.evalₐ (maximalIdeal A) k).commutes x
  · exact ParameterCover.map f hm

private theorem height_le_of_completionEquiv (C D : Type*) [CommRing C] [CommRing D] [IsLocalRing C] [IsLocalRing D]
    [IsNoetherianRing C] [IsNoetherianRing D]
    (g : AdicCompletion (maximalIdeal C) C ≃+* AdicCompletion (maximalIdeal D) D) :
    (maximalIdeal D).height ≤ (maximalIdeal C).height := by
  let n := (maximalIdeal C).height.toNat
  have hn : (n : ℕ∞) = (maximalIdeal C).height :=
    ENat.natCast_toNat_eq_self.mpr (Ideal.height_ne_top Ideal.IsPrime.ne_top')
  rw [← hn, ← parameterCover_iff_height_le]
  apply (parameterCover_adicCompletion_iff D n).mp
  apply ParameterCover.map g.toRingHom
  · exact eq_maximalIdeal (Ideal.map_isMaximal_of_equiv g)
  · apply (parameterCover_adicCompletion_iff C n).mpr
    exact (parameterCover_iff_height_le C n).mpr hn.ge

/-- An isomorphism of completions of noetherian local rings preserves the
Krull dimensions of the original rings. -/
theorem localDimension_eq_of_completionEquiv (A B : Type*) [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B) :
    ringKrullDim A = ringKrullDim B := by
  have h : (maximalIdeal A).height = (maximalIdeal B).height :=
    le_antisymm (height_le_of_completionEquiv B A e.symm) (height_le_of_completionEquiv A B e)
  rw [← maximalIdeal_height_eq_ringKrullDim (R := A), ← maximalIdeal_height_eq_ringKrullDim (R := B), h]

end ProfiniteDomain.Components

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

omit [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] in
/-- An integer vanishes at a closed point precisely when its image is zero in
the residue field. Abstract residue-ring isomorphisms therefore preserve this condition. -/
theorem int_mem_iff_of_residueEquiv (r : MaximalSpectrum R) (s : MaximalSpectrum S)
    (g : (R ⧸ r.1) ≃+* (S ⧸ s.1)) (z : ℤ) : (z : R) ∈ r.1 ↔ (z : S) ∈ s.1 := by
  have criterion (A : Type) [CommRing A] (I : Ideal A) :
      (z : A) ∈ I ↔ (z : A ⧸ I) = 0 := by
    simpa only [map_intCast] using (Ideal.Quotient.eq_zero_iff_mem (I := I) (a := (z : A))).symm
  rw [criterion, criterion]
  constructor
  · intro h
    simpa only [map_intCast, map_zero] using congrArg g h
  · intro h
    simpa only [map_intCast, map_zero] using congrArg g.symm h

/-- Restricting to the principal open where an integer is invertible preserves
both the matched completed stalks and the residue-field isomorphisms. -/
theorem exists_matching_away (e : profCompl R ≃+* profCompl S) (z : ℤ) :
    ∃ σ : {r : MaximalSpectrum R // (z : R) ∉ r.1} ≃ {s : MaximalSpectrum S // (z : S) ∉ s.1},
      ∀ r, Nonempty (Completed r.1 ≃+* Completed (σ r).1) ∧
        Nonempty ((R ⧸ r.1.1) ≃+* (S ⧸ (σ r).1.1)) := by
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  have keep (r : MaximalSpectrum R) : (z : R) ∉ r.1 ↔ (z : S) ∉ (σ r).1 := by
    obtain ⟨g⟩ := (hσ r).2
    exact (int_mem_iff_of_residueEquiv r (σ r) g z).not
  exact ⟨σ.subtypeEquiv keep, fun r => hσ r.1⟩

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable (A : Type) [CommRing A] [Algebra.FiniteType ℤ A] (x : A)

private theorem localized_maximal_under (M : MaximalSpectrum (Localization.Away x)) :
    (M.1.under A).IsMaximal := by
  let C := Localization.Away x
  let alg : Algebra ℤ C := inferInstance
  have fg : @Algebra.FiniteType ℤ C _ _ alg := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have forAlg (a : Algebra ℤ C) : @Algebra.FiniteType ℤ C _ _ a := by
    exact (Subsingleton.elim alg a) ▸ fg
  let : Finite (C ⧸ M.1) := @Arithmetic.finite_closed_residue C _ (forAlg _) M
  let : Finite (A ⧸ M.1.under A) :=
    Finite.of_injective (Ideal.quotientMap M.1 (algebraMap A C) le_rfl) Ideal.quotientMap_injective
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

/-- Closed points of the localized finite-type integer algebra are exactly the
closed points of the starting algebra belonging to D(x). -/
noncomputable def closedPointsLocalizedEquiv :
    MaximalSpectrum (Localization.Away x) ≃ {r : MaximalSpectrum A // x ∉ r.1} where
  toFun M := ⟨⟨M.1.under A, localized_maximal_under A x M⟩,
    (Ideal.disjoint_powers_iff_notMem_of_isPrime x).mp
      ((IsLocalization.disjoint_under_iff (Submonoid.powers x) (Localization.Away x) M.1).mpr M.isMaximal.ne_top)⟩
  invFun r := by
    let C := Localization.Away x
    let J := r.1.asIdeal.map (algebraMap A C)
    have hcon : J.under A = r.1.asIdeal := IsLocalization.under_map_of_isPrime_disjoint
      (Submonoid.powers x) C r.1.isMaximal.isPrime ((Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr r.2)
    let : (J.under A).IsMaximal := hcon.symm ▸ r.1.isMaximal
    exact ⟨J, Ideal.IsMaximal.of_isLocalization_of_disjoint (Submonoid.powers x)⟩
  left_inv M := by
    apply MaximalSpectrum.ext
    exact IsLocalization.map_under (Submonoid.powers x) (Localization.Away x) M.1
  right_inv r := by
    apply Subtype.ext
    apply MaximalSpectrum.ext
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers x) (Localization.Away x)
      r.1.isMaximal.isPrime ((Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr r.2)

/-- The identification of closed points above preserves the full residue field. -/
noncomputable def localizedResidueEquiv (M : MaximalSpectrum (Localization.Away x)) :
    (A ⧸ ((closedPointsLocalizedEquiv A x M).1.asIdeal)) ≃+* ((Localization.Away x) ⧸ M.asIdeal) :=
  RingEquiv.ofBijective (Ideal.quotientMap M.1 (algebraMap A (Localization.Away x)) le_rfl)
    ⟨Ideal.quotientMap_injective, IsLocalization.surjective_quotientMap_of_maximal_of_localization
      (Submonoid.powers x) (Localization.Away x) (localized_maximal_under A x M)⟩

/-- Localizing at x also leaves the dimension of each retained closed stalk unchanged. -/
theorem localizedClosedDimension (M : MaximalSpectrum (Localization.Away x)) :
    ringKrullDim (Stalk M) = ringKrullDim (Stalk (closedPointsLocalizedEquiv A x M).1) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height M.1,
      IsLocalization.AtPrime.ringKrullDim_eq_height ((closedPointsLocalizedEquiv A x M).1.asIdeal)]
  exact congrArg (fun h : ℕ∞ => (h : WithBot ℕ∞))
    (IsLocalization.height_under (Submonoid.powers x) M.1).symm

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

variable (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]

/-- The map from a finite-type integer algebra to its closed-point completions is faithful. -/
noncomputable def stalkMap : R →+* ∀ m : MaximalSpectrum R, Completed m :=
  RingHom.pi fun m ↦ (algebraMap (Stalk m) (Completed m)).comp (algebraMap R (Stalk m))

theorem stalkMap_injective : Function.Injective (stalkMap R) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  intro x y h
  apply MaximalSpectrum.toPiLocalization_injective R
  funext m
  apply AdicCompletion.of_injective (maximal m) (Stalk m)
  exact congrFun h m

/-- An embedding into the precise completion appearing in the registered statement. -/
noncomputable def faithfulCompletionMap : R →+* profCompl R :=
  (finiteTypeProfiniteEquiv R).symm.toRingHom.comp (stalkMap R)

theorem faithfulCompletionMap_injective : Function.Injective (faithfulCompletionMap R) :=
  (finiteTypeProfiniteEquiv R).symm.injective.comp (stalkMap_injective R)

variable {R} {S : Type} [CommRing S] [Algebra.FiniteType ℤ S]

/-- A nonzero integer in a source domain acts regularly on each of its completed stalks,
by localization and flatness of Noetherian completion. -/
theorem completed_int_mul_injective [IsDomain R] (m : MaximalSpectrum R) (z : ℤ) (hz : (z : R) ≠ 0) :
    Function.Injective (fun x : Completed m ↦ (z : Completed m) * x) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  have loc : Function.Injective (algebraMap R (Stalk m)) :=
    IsLocalization.injective (Stalk m) m.1.primeCompl_le_nonZeroDivisors
  have hn : (z : Stalk m) ≠ 0 := by
    intro h
    apply hz
    apply loc
    simpa only [map_intCast, map_zero] using h
  have reg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Completed m)
    (mem_nonZeroDivisors_of_ne_zero hn)
  intro x y h
  apply reg
  simpa only [Algebra.smul_def, map_intCast] using h

/-- In every characteristic, an integer that is nonzero in the first domain is a
non-zero-divisor in the second ring. No reducedness hypothesis on the latter is used. -/
theorem int_mul_injective_of_equiv [IsDomain R] (e : profCompl R ≃+* profCompl S)
    (z : ℤ) (hz : (z : R) ≠ 0) : Function.Injective (fun x : S ↦ (z : S) * x) := by
  let f := (finiteTypeProfiniteEquiv R).toRingHom.comp
    (e.symm.toRingHom.comp (faithfulCompletionMap S))
  have hf : Function.Injective f :=
    (finiteTypeProfiniteEquiv R).injective.comp
      (e.symm.injective.comp (faithfulCompletionMap_injective S))
  intro x y h
  apply hf
  funext m
  apply completed_int_mul_injective m z hz
  let q := (Pi.evalRingHom (fun m : MaximalSpectrum R ↦ Completed m) m).comp f
  change (z : Completed m) * q x = (z : Completed m) * q y
  simpa only [map_mul, map_intCast] using congrArg q h

/-- In mixed characteristic, every nonzero rational integer acts injectively in the target. -/
theorem charZero_int_mul_injective [IsDomain R] [CharZero R]
    (e : profCompl R ≃+* profCompl S) (z : ℤ) (hz : z ≠ 0) :
    Function.Injective (fun x : S ↦ (z : S) * x) :=
  int_mul_injective_of_equiv e z (Int.cast_ne_zero.mpr hz)

end ProfiniteDomain.Reducedness

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- Local dimensions match at all closed points of the two actual principal opens. -/
theorem exists_localized_matching_dimensions (e : profCompl R ≃+* profCompl S) (z : ℤ) :
    ∃ σ : MaximalSpectrum (Localization.Away (z : R)) ≃ MaximalSpectrum (Localization.Away (z : S)),
      ∀ r, ringKrullDim (Stalk r) = ringKrullDim (Stalk (σ r)) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  obtain ⟨σ, hσ⟩ := exists_matching_away e z
  let a := closedPointsLocalizedEquiv R (z : R)
  let b := closedPointsLocalizedEquiv S (z : S)
  let τ := (a.trans σ).trans b.symm
  refine ⟨τ, fun r => ?_⟩
  obtain ⟨g⟩ := (hσ (a r)).1
  have hpoint : b (τ r) = σ (a r) := b.apply_symm_apply _
  calc
    ringKrullDim (Stalk r) = ringKrullDim (Stalk (a r).1) := localizedClosedDimension _ _ _
    _ = ringKrullDim (Stalk (σ (a r)).1) := Components.localDimension_eq_of_completionEquiv (Stalk (a r).1) (Stalk (σ (a r)).1) g
    _ = ringKrullDim (Stalk (b (τ r)).1) := congrArg (fun s : {v : MaximalSpectrum S // (z : S) ∉ v.1} => ringKrullDim (Stalk s.1)) hpoint.symm
    _ = ringKrullDim (Stalk (τ r)) := (localizedClosedDimension _ _ _).symm

private theorem pointDimension_le_global {T : Type*} [CommRing T] (q : PrimeSpectrum T) :
    ringKrullDim (Localization.AtPrime q.asIdeal) ≤ ringKrullDim T :=
  (IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal (Localization.AtPrime q.asIdeal)).le.trans
    (Ideal.height_le_ringKrullDim_of_ne_top q.isPrime.ne_top)

/-- On a normalized source open it suffices to know the source's uniform
closed dimensions. No dimension assertion about points over the excluded primes is used. -/
theorem localized_componentDimension_eq (e : profCompl R ≃+* profCompl S) (z : ℤ)
    (hd : ∀ r : MaximalSpectrum (Localization.Away (z : R)),
      ringKrullDim (Stalk r) = ringKrullDim (Localization.Away (z : R)))
    (P : minimalPrimes (Localization.Away (z : S))) :
    ringKrullDim (Localization.Away (z : S) ⧸ P.1) = ringKrullDim (Localization.Away (z : R)) := by
  let A := Localization.Away (z : R)
  let B := Localization.Away (z : S)
  let : Algebra.FiniteType ℤ B := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℤ B
  let : IsJacobsonRing ℤ := Arithmetic.int_isJacobsonRing
  let : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := ℤ) (B := B)
  obtain ⟨σ, hσ⟩ := exists_localized_matching_dimensions e z
  have hu (s : MaximalSpectrum B) : ringKrullDim (Stalk s) = ringKrullDim A := by
    obtain ⟨r, rfl⟩ := σ.surjective s
    exact (hσ r).symm.trans (hd r)
  have hglobal : ringKrullDim B ≤ ringKrullDim A := by
    apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
    intro m hm
    let s : MaximalSpectrum B := ⟨m, hm⟩
    let : m.IsPrime := hm.isPrime
    exact ((IsLocalization.AtPrime.ringKrullDim_eq_height m (Stalk s)).symm.trans (hu s)).le
  refine le_antisymm ((ringKrullDim_quotient_le P.1).trans hglobal) ?_
  have h1 : (1 : B) ∉ P.1 := fun h => P.property.1.1.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  obtain ⟨s, hPs, _, heq⟩ := Components.exists_closedPoint_with_component_dimension P 1 h1
  let q := Components.quotientPoint P.1 s.toPrimeSpectrum hPs
  calc
    ringKrullDim A = ringKrullDim (Stalk s) := (hu s).symm
    _ = ringKrullDim (Localization.AtPrime q.asIdeal) := heq
    _ ≤ ringKrullDim (B ⧸ P.1) := pointDimension_le_global q

/-- The target injects into its principal localization whenever the chosen
integer is nonzero in the source domain. -/
theorem target_injective_to_integer_open [IsDomain R] (e : profCompl R ≃+* profCompl S)
    (z : ℤ) (hz : (z : R) ≠ 0) : Function.Injective (algebraMap S (Localization.Away (z : S))) := by
  intro x y h
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (z : S))
    (Localization.Away (z : S))).mp h
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff t.1 (z : S)).mp t.2
  have hz' : ((z ^ k : ℤ) : R) ≠ 0 := by simpa only [Int.cast_pow] using pow_ne_zero k hz
  apply Reducedness.int_mul_injective_of_equiv e (z ^ k) hz'
  simpa only [Int.cast_pow, ← hk] using ht

/-- Domainhood of the normalized target open descends to the original ring. -/
theorem domain_of_target_integer_open [IsDomain R] (e : profCompl R ≃+* profCompl S)
    (z : ℤ) (hz : (z : R) ≠ 0) (hd : IsDomain (Localization.Away (z : S))) : IsDomain S := by
  let : IsDomain (Localization.Away (z : S)) := hd
  let f := algebraMap S (Localization.Away (z : S))
  have hi : Function.Injective f := target_injective_to_integer_open e z hz
  have hp : (⊥ : Ideal S).IsPrime := by
    rw [← Ideal.comap_bot_of_injective f hi]
    infer_instance
  exact (RingEquiv.quotientBot S).isDomain_iff.mp ((Ideal.Quotient.isDomain_iff_prime _).mpr hp)

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.PointBounds

open Module

/-- Distinct algebra maps to a field remain linearly independent on a finite family
that spans the source as a module. -/
theorem independent_restrictions {B A K : Type*} [CommRing B] [CommRing A] [Field K]
    [Algebra B A] [Algebra B K] {m : ℕ} (t : Fin m → A)
    (ht : Submodule.span B (Set.range t) = ⊤) :
    LinearIndependent K (fun f : A →ₐ[B] K => fun i => f (t i)) := by
  classical
  let u : (A →ₐ[B] K) → (A →* K) := fun f => f.toRingHom.toMonoidHom
  have hu : Function.Injective u := fun f g e => AlgHom.ext fun a => DFunLike.congr_fun e a
  have chars : LinearIndependent K (fun f : A →ₐ[B] K => fun a => f a) :=
    (linearIndependent_monoidHom A K).comp u hu
  apply linearIndependent_iff'.mpr
  intro s c h i hi
  apply (linearIndependent_iff'.mp chars) s c _ i hi
  let L : A →ₗ[B] K := ∑ f ∈ s, c f • f.toLinearMap
  have hspan : Submodule.span B (Set.range t) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change L (t j) = 0
    simpa [L, LinearMap.sum_apply, Finset.sum_apply] using congrFun h j
  funext a
  have ha : L a = 0 := hspan (by rw [ht]; trivial : a ∈ Submodule.span B (Set.range t))
  simpa [L, LinearMap.sum_apply, Finset.sum_apply] using ha

/-- A finite algebra map with m module generators has at most m points over
each field-valued base point. This bound is uniform under all field extensions. -/
theorem pointFiber_card_le {B A K : Type*} [CommRing B] [CommRing A] [Field K]
    [Algebra B A] [Algebra B K] {m : ℕ} (t : Fin m → A)
    (ht : Submodule.span B (Set.range t) = ⊤) : Nat.card (A →ₐ[B] K) ≤ m := by
  classical
  have h := independent_restrictions (K := K) t ht
  let : Finite (A →ₐ[B] K) := h.finite
  let := Fintype.ofFinite (A →ₐ[B] K)
  simpa [Nat.card_eq_fintype_card] using h.fintype_card_le_finrank

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.PointBounds

/-- An injective integral algebra map preserves absolute Krull dimension by
incomparability, going up, and lying over. No domain hypothesis is needed. -/
theorem ringKrullDim_eq_of_injective_integral (B A : Type*) [CommRing B] [CommRing A]
    [Algebra B A] [Algebra.IsIntegral B A] (inj : Function.Injective (algebraMap B A)) :
    ringKrullDim A = ringKrullDim B := by
  let f := PrimeSpectrum.comap (algebraMap B A)
  have hstrict : StrictMono f := fun _ _ h => Ideal.IsIntegral.comap_lt_comap h
  have onto : Function.Surjective f := by
    intro b
    have hk : RingHom.ker (algebraMap B A) = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp inj
    obtain ⟨Q, _, hQ, hcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral b.asIdeal (⊥ : Ideal A)
        (by rw [← RingHom.ker_eq_comap_bot, hk]; exact bot_le)
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext_iff.mpr hcomap⟩
  have lift : ∀ a : PrimeSpectrum A, ∀ b : PrimeSpectrum B,
      f a < b → ∃ a' : PrimeSpectrum A, a < a' ∧ f a' = b := by
    intro a b hab
    obtain ⟨Q, haQ, hQ, hcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime b.asIdeal a.asIdeal hab.le
    let q : PrimeSpectrum A := ⟨Q, hQ⟩
    have hq : f q = b := PrimeSpectrum.ext_iff.mpr hcomap
    refine ⟨q, lt_of_le_of_ne haQ ?_, hq⟩
    exact fun heq => hab.ne ((congrArg f heq).trans hq)
  change Order.krullDim (PrimeSpectrum A) = Order.krullDim (PrimeSpectrum B)
  apply le_antisymm (Order.krullDim_le_of_strictMono f hstrict)
  rw [Order.krullDim_eq_iSup_coheight (α := PrimeSpectrum B)]
  apply iSup_le
  intro b
  obtain ⟨a, rfl⟩ := onto b
  rw [← Order.coheight_eq_of_strictMono f hstrict lift a]
  exact Order.coheight_le_krullDim a

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.Components

/-- The integral polynomial normalization on one integer open is a finite
module extension, since the target remains of finite type over the integers. -/
theorem exists_integer_open_finite_normalization (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ n : ℕ,
      ∃ f : MvPolynomial (Fin n) (Localization.Away z) →+* Localization.Away (z : A),
        Function.Injective f ∧ RingHom.Finite
          (A := MvPolynomial (Fin n) (Localization.Away z))
          (B := Localization.Away (z : A)) f := by
  obtain ⟨z, hz, n, f, hf, hfi⟩ := exists_integer_open_normalization A
  let D := MvPolynomial (Fin n) (Localization.Away z)
  let T := Localization.Away (z : A)
  have hcomp : RingHom.FiniteType (A := ℤ) (B := T)
      (f.comp (algebraMap ℤ D)) := by
    rw [show f.comp (algebraMap ℤ D) = algebraMap ℤ T from Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hft : RingHom.FiniteType (A := D) (B := T) f :=
    RingHom.FiniteType.of_comp_finiteType (A := ℤ) (B := D) (C := T)
      (f := algebraMap ℤ D) (g := f) hcomp
  exact ⟨z, hz, n, f, hf, hfi.to_finite hft⟩

end ProfiniteDomain.Components

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.PointBounds

/-- Finite polynomial maps give uniform point bounds over every finite target
field; the coefficient ring need only be a commutative ring. -/
theorem finite_polynomial_map_bound_base {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (d : ℕ) (g : MvPolynomial (Fin d) k →ₐ[k] A) (hg : g.Finite) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Finite (A →ₐ[k] K) ∧ Nat.card (A →ₐ[k] K) ≤ m * Nat.card K ^ d := by
  classical
  let B := MvPolynomial (Fin d) k
  let : Algebra B A := g.toRingHom.toAlgebra
  let : Module.Finite B A := hg
  obtain ⟨m, t, ht⟩ := Module.Finite.exists_fin (R := B) (M := A)
  refine ⟨m, ?_⟩
  intro K _ _ _
  let := Fintype.ofFinite K
  let r : (A →ₐ[k] K) → (Fin d → K) := fun f i => f (g (MvPolynomial.X i))
  let fiber (v : Fin d → K) := {f : A →ₐ[k] K // r f = v}
  have hfiber (v : Fin d → K) : Finite (fiber v) ∧ Nat.card (fiber v) ≤ m := by
    let p : B →ₐ[k] K := MvPolynomial.aeval v
    let : Algebra B K := p.toRingHom.toAlgebra
    let lift : fiber v → (A →ₐ[B] K) := fun x =>
      { x.1.toRingHom with
        commutes' := fun b => by
          have he : x.1.comp g = p := MvPolynomial.algHom_ext fun i => by
            simpa [p, r] using congrFun x.2 i
          exact DFunLike.congr_fun he b }
    have hinj : Function.Injective lift := by
      intro x y h
      exact Subtype.ext (AlgHom.ext fun a => DFunLike.congr_fun h a)
    let : Finite (A →ₐ[B] K) := (independent_restrictions (K := K) t ht).finite
    exact ⟨Finite.of_injective lift hinj,
      (Nat.card_le_card_of_injective lift hinj).trans (pointFiber_card_le (K := K) t ht)⟩
  let (v : Fin d → K) : Finite (fiber v) := (hfiber v).1
  refine ⟨Finite.of_equiv ((v : Fin d → K) × fiber v) (Equiv.sigmaFiberEquiv r), ?_⟩
  calc
    Nat.card (A →ₐ[k] K) = Nat.card ((v : Fin d → K) × fiber v) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv r).symm
    _ = ∑ v : Fin d → K, Nat.card (fiber v) := Nat.card_sigma
    _ ≤ ∑ _v : Fin d → K, m := Finset.sum_le_sum fun v _ => (hfiber v).2
    _ = m * Nat.card K ^ d := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

/-- Ring maps out of a principal localization of the integers are unique. -/
theorem integerOpen_ringHom_unique (z : ℤ) (K : Type*) [CommRing K]
    (f g : Localization.Away z →+* K) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers z)
  exact Subsingleton.elim _ _

/-- A finite polynomial cover on an integer open bounds the points of the
original ring in every finite field in which the chosen integer is nonzero. -/
theorem integer_open_polynomial_map_bound {A : Type} [CommRing A] (z : ℤ) (d : ℕ)
    (f : MvPolynomial (Fin d) (Localization.Away z) →+* Localization.Away (z : A))
    (hf : RingHom.Finite
      (A := MvPolynomial (Fin d) (Localization.Away z))
      (B := Localization.Away (z : A)) f) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Finite K], (z : K) ≠ 0 →
      Finite (A →+* K) ∧ Nat.card (A →+* K) ≤ m * Nat.card K ^ d := by
  classical
  let C := Localization.Away z
  let T := Localization.Away (z : A)
  let D := MvPolynomial (Fin d) C
  let : Algebra C T := localizationAlgebra (Submonoid.powers z) A
  let g : D →ₐ[C] T :=
    { f with
      commutes' := fun c => DFunLike.congr_fun
        (integerOpen_ringHom_unique z T (f.comp (algebraMap C D)) (algebraMap C T)) c }
  obtain ⟨m, hm⟩ := finite_polynomial_map_bound_base d g hf
  refine ⟨m, ?_⟩
  intro K _ _ hz
  have hu : IsUnit ((Int.castRingHom K) z) := isUnit_iff_ne_zero.mpr hz
  let q : C →+* K := IsLocalization.Away.lift (S := C) (g := Int.castRingHom K) z hu
  let : Algebra C K := q.toAlgebra
  have hu' (h : A →+* K) : IsUnit (h (z : A)) := by
    rw [map_intCast]
    exact isUnit_iff_ne_zero.mpr hz
  let j (h : A →+* K) : T →+* K :=
    IsLocalization.Away.lift (S := T) (g := h) (z : A) (hu' h)
  let lift : (A →+* K) → (T →ₐ[C] K) := fun h =>
    { j h with
      commutes' := fun c => DFunLike.congr_fun
        (integerOpen_ringHom_unique z K ((j h).comp (algebraMap C T)) (algebraMap C K)) c }
  have hi : Function.Injective lift := by
    intro a b hab
    apply RingHom.ext
    intro x
    have he := DFunLike.congr_fun hab (algebraMap A T x)
    simpa [lift, j, IsLocalization.Away.lift_eq] using he
  have hpoints := hm K
  let : Finite (T →ₐ[C] K) := hpoints.1
  exact ⟨Finite.of_injective lift hi,
    (Nat.card_le_card_of_injective lift hi).trans hpoints.2⟩

/-- The principal open of the integers has Krull dimension one. -/
theorem integerOpen_ringKrullDim (z : ℤ) (hz : z ≠ 0) :
    ringKrullDim (Localization.Away z) = 1 := by
  let C := Localization.Away z
  let : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C
    (powers_le_nonZeroDivisors_of_noZeroDivisors hz)
  apply le_antisymm
  · apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
    intro P hP
    let : P.IsMaximal := hP
    simpa only [Components.height_maximal_integer_away z hz P, WithBot.coe_one] using
      (le_refl (1 : WithBot ℕ∞))
  · obtain ⟨P, hP, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal C) bot_ne_top
    let : P.IsMaximal := hP
    simpa only [Components.height_maximal_integer_away z hz P, WithBot.coe_one] using
      (Ideal.height_le_ringKrullDim_of_ne_top hP.ne_top)

/-- The normalization exponent is exactly one less than the absolute
Krull dimension of an arithmetic integer open. -/
theorem integer_open_polynomial_dimension (z : ℤ) (hz : z ≠ 0) (d : ℕ)
    (T : Type) [CommRing T]
    [Algebra (MvPolynomial (Fin d) (Localization.Away z)) T]
    [Algebra.IsIntegral (MvPolynomial (Fin d) (Localization.Away z)) T]
    (hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin d) (Localization.Away z)) T)) :
    ringKrullDim T = (d + 1 : ℕ) := by
  let C := Localization.Away z
  let : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing ℤ C
  have hC : ringKrullDim C = 1 := integerOpen_ringKrullDim z hz
  refine (ringKrullDim_eq_of_injective_integral
    (MvPolynomial (Fin d) C) T hinj).trans ?_
  simp only [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    hC, Nat.card_fin, Nat.cast_add, Nat.cast_one, add_comm]

/-- The actual integer open has a uniform point bound over all finite fields.
At the excluded characteristics the point set is empty. -/
theorem integer_open_all_field_point_bound {A : Type} [CommRing A] (z : ℤ) (d : ℕ)
    (f : MvPolynomial (Fin d) (Localization.Away z) →+* Localization.Away (z : A))
    (hf : RingHom.Finite
      (A := MvPolynomial (Fin d) (Localization.Away z))
      (B := Localization.Away (z : A)) f) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Finite K],
      Finite (Localization.Away (z : A) →+* K) ∧
        Nat.card (Localization.Away (z : A) →+* K) ≤ m * Nat.card K ^ d := by
  obtain ⟨m, hm⟩ := integer_open_polynomial_map_bound z d f hf
  refine ⟨m, ?_⟩
  intro K _ _
  let T := Localization.Away (z : A)
  by_cases hz : (z : K) ≠ 0
  · have hA := hm K hz
    let : Finite (A →+* K) := hA.1
    let restrict : (T →+* K) → (A →+* K) := fun h => h.comp (algebraMap A T)
    have hi : Function.Injective restrict := by
      intro u v huv
      apply IsLocalization.ringHom_ext (Submonoid.powers (z : A))
      exact huv
    exact ⟨Finite.of_injective restrict hi,
      (Nat.card_le_card_of_injective restrict hi).trans hA.2⟩
  · have hz0 : (z : K) = 0 := not_ne_iff.mp hz
    let : IsEmpty (T →+* K) := ⟨fun h => by
      have hu := (IsLocalization.Away.algebraMap_isUnit (S := T) (z : A)).map h
      apply hu.ne_zero
      simp [hz0]⟩
    exact ⟨inferInstance, by simp⟩

end ProfiniteDomain.PointBounds

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- If every nonzero integer acts regularly, every irreducible component
has characteristic zero. Minimal primes contain only zero divisors. -/
theorem minimalQuotient_charZero_of_regularIntegers {A : Type*} [CommRing A]
    (hreg : ∀ a : ℤ, a ≠ 0 → Function.Injective (fun x : A => (a : A) * x))
    (P : minimalPrimes A) : CharZero (A ⧸ P.1) := by
  let g : ℤ →+* A ⧸ P.1 := Int.castRingHom (A ⧸ P.1)
  have hk : RingHom.ker g = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro a ha
    change a = 0
    by_contra ha0
    have haP : (a : A) ∈ P.1 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change (a : A ⧸ P.1) = 0 at ha
      simpa only [map_intCast] using ha
    have hr : (a : A) ∈ nonZeroDivisors A :=
      isRegular_iff_mem_nonZeroDivisors.mp
        (isLeftRegular_iff_isRegular.mp (hreg a ha0))
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes haP P.property hr
  exact (RingHom.charZero_iff (R := ℤ) (S := A ⧸ P.1) (ϕ := g)
    ((RingHom.injective_iff_ker_eq_bot g).mpr hk)).mp inferInstance

/-- Integer regularity of the target survives every principal localization,
because a localization is flat over its source. -/
theorem target_integer_open_int_mul_injective {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (z a : ℤ) (ha : a ≠ 0) :
    Function.Injective
      (fun x : Localization.Away (z : S) => (a : Localization.Away (z : S)) * x) := by
  let T := Localization.Away (z : S)
  let : Module.Flat S T := IsLocalization.flat T (Submonoid.powers (z : S))
  have hr : IsRegular (a : S) :=
    isLeftRegular_iff_isRegular.mp (Reducedness.charZero_int_mul_injective e a ha)
  have hflat := Module.Flat.isSMulRegular_of_isRegular (M := T) hr
  intro x y hxy
  apply hflat
  simpa only [Algebra.smul_def, map_intCast] using hxy

/-- Every minimal-prime quotient of the target integer open has characteristic
zero, as forced by the actual profinite-completion equivalence. -/
theorem target_integer_open_component_charZero {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (z : ℤ)
    (P : minimalPrimes (Localization.Away (z : S))) :
    CharZero (Localization.Away (z : S) ⧸ P.1) :=
  minimalQuotient_charZero_of_regularIntegers
    (fun a ha => target_integer_open_int_mul_injective e z a ha) P

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.Decomposition

open OMA.S_mo_361229

/-- One principal integer open simultaneously carries the source's finite
normalization, its intrinsic point bound, and the common dimension of every
component of the target. -/
theorem exists_arithmetic_open_data {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ d m : ℕ,
      ringKrullDim (Localization.Away (z : R)) = (d + 1 : ℕ) ∧
      (∀ r : MaximalSpectrum (Localization.Away (z : R)),
        ringKrullDim (Stalk r) = ringKrullDim (Localization.Away (z : R))) ∧
      (∀ P : minimalPrimes (Localization.Away (z : S)),
        ringKrullDim (Localization.Away (z : S) ⧸ P.1) = (d + 1 : ℕ)) ∧
      ∀ (K : Type) [Field K] [Finite K],
        Finite (Localization.Away (z : R) →+* K) ∧
          Nat.card (Localization.Away (z : R) →+* K) ≤ m * Nat.card K ^ d := by
  obtain ⟨z, hz, d, f, hi, hf⟩ := Components.exists_integer_open_finite_normalization R
  obtain ⟨m, hm⟩ := PointBounds.integer_open_all_field_point_bound z d f hf
  let T := Localization.Away (z : R)
  let D := MvPolynomial (Fin d) (Localization.Away z)
  have hzR : (z : R) ≠ 0 := Int.cast_ne_zero.mpr hz
  let : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T
    (powers_le_nonZeroDivisors_of_noZeroDivisors hzR)
  let : Algebra D T := f.toAlgebra
  let : Module.Finite D T := hf
  let : FaithfulSMul D T := (faithfulSMul_iff_algebraMap_injective D T).mpr hi
  have hdim : ringKrullDim T = (d + 1 : ℕ) :=
    PointBounds.integer_open_polynomial_dimension z hz d T hi
  have hclosed (r : MaximalSpectrum T) :
      ringKrullDim (Stalk r) = ringKrullDim T :=
    Components.localDimension_eq_global_of_integer_open_normalization z hz d T r.1
  exact ⟨z, hz, d, m, hdim, hclosed,
    fun P => (localized_componentDimension_eq e z hclosed P).trans hdim, hm⟩

end ProfiniteDomain.Decomposition

namespace ProfiniteDomain.ArithmeticCoefficientFibers

open NumberField IsDedekindDomain

variable (K A : Type*) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

omit [NumberField K] in
/-- The contraction of a closed point to the coefficient ring is maximal. -/
theorem coefficientIdeal_isMaximal (m : MaximalSpectrum A) :
    (m.asIdeal.comap (algebraMap (RingOfIntegers K) A)).IsMaximal := by
  let : Finite (A ⧸ m.asIdeal) := Arithmetic.finite_closed_residue A m
  let : Finite (RingOfIntegers K ⧸
      m.asIdeal.comap (algebraMap (RingOfIntegers K) A)) :=
    Finite.of_injective
      (Ideal.quotientMap m.asIdeal (algebraMap (RingOfIntegers K) A) le_rfl)
      Ideal.quotientMap_injective
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

/-- Every closed point has an actual nonzero coefficient prime. -/
noncomputable def coefficientPrime (m : MaximalSpectrum A) :
    HeightOneSpectrum (RingOfIntegers K) :=
  ⟨m.asIdeal.comap (algebraMap (RingOfIntegers K) A),
    (coefficientIdeal_isMaximal K A m).isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField (coefficientIdeal_isMaximal K A m)
      (RingOfIntegers.not_isField K)⟩

@[simp]
theorem coefficientPrime_asIdeal (m : MaximalSpectrum A) :
    (coefficientPrime K A m).asIdeal =
      m.asIdeal.comap (algebraMap (RingOfIntegers K) A) := rfl

/-- The canonical embedding of the coefficient residue field into the closed residue field. -/
noncomputable def coefficientResidueMap (m : MaximalSpectrum A) :
    (RingOfIntegers K ⧸ (coefficientPrime K A m).asIdeal) →+* (A ⧸ m.asIdeal) :=
  Ideal.quotientMap m.asIdeal (algebraMap (RingOfIntegers K) A) le_rfl

@[simp]
theorem coefficientResidueMap_mk (m : MaximalSpectrum A) (x : RingOfIntegers K) :
    coefficientResidueMap K A m (Ideal.Quotient.mk (coefficientPrime K A m).asIdeal x) =
      Ideal.Quotient.mk m.asIdeal (algebraMap (RingOfIntegers K) A x) := rfl

end ProfiniteDomain.ArithmeticCoefficientFibers

namespace ProfiniteDomain.ArithmeticCoefficientFibers

open NumberField IsDedekindDomain

/-- Closed points of a quotient are exactly the closed points containing its defining ideal. -/
noncomputable def quotientClosedPointsEquiv (A : Type*) [CommRing A] (I : Ideal A) :
    MaximalSpectrum (A ⧸ I) ≃ {m : MaximalSpectrum A // I ≤ m.asIdeal} where
  toFun M :=
    ⟨⟨M.asIdeal.comap (Ideal.Quotient.mk I),
      Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective⟩, by
      intro x hx
      change Ideal.Quotient.mk I x ∈ M.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact M.asIdeal.zero_mem⟩
  invFun m :=
    ⟨m.1.asIdeal.map (Ideal.Quotient.mk I),
      Ideal.IsMaximal.map_of_surjective_of_ker_le
        (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
        (by simpa only [Ideal.mk_ker] using m.2)⟩
  left_inv M := by
    apply MaximalSpectrum.ext
    exact Ideal.map_comap_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective M.asIdeal
  right_inv m := by
    apply Subtype.ext
    apply MaximalSpectrum.ext
    exact Ideal.comap_map_mk m.2

variable (K A : Type*) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

/-- The finite-field fiber ring over the actual coefficient prime. -/
abbrev coefficientQuotientRing (p : HeightOneSpectrum (RingOfIntegers K)) :=
  A ⧸ p.asIdeal.map (algebraMap (RingOfIntegers K) A)

theorem coefficientPrime_eq_iff_map_le (p : HeightOneSpectrum (RingOfIntegers K))
    (m : MaximalSpectrum A) :
    coefficientPrime K A m = p ↔
      p.asIdeal.map (algebraMap (RingOfIntegers K) A) ≤ m.asIdeal := by
  constructor
  · intro h
    apply Ideal.map_le_iff_le_comap.mpr
    change p.asIdeal ≤ (coefficientPrime K A m).asIdeal
    rw [h]
  · intro h
    apply HeightOneSpectrum.ext
    exact (p.isMaximal.eq_of_le (coefficientPrime K A m).isPrime.ne_top
      (Ideal.map_le_iff_le_comap.mp h)).symm

abbrev CoefficientPrimeFiber (p : HeightOneSpectrum (RingOfIntegers K)) :=
  {m : MaximalSpectrum A // coefficientPrime K A m = p}

/-- The actual quotient spectrum coincides with the arithmetic coefficient-prime fiber. -/
noncomputable def coefficientQuotientEquiv (p : HeightOneSpectrum (RingOfIntegers K)) :
    MaximalSpectrum (coefficientQuotientRing K A p) ≃ CoefficientPrimeFiber K A p :=
  (quotientClosedPointsEquiv A (p.asIdeal.map (algebraMap (RingOfIntegers K) A))).trans
    { toFun := fun m => ⟨m.1, (coefficientPrime_eq_iff_map_le K A p m.1).mpr m.2⟩
      invFun := fun m => ⟨m.1, (coefficientPrime_eq_iff_map_le K A p m.1).mp m.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

@[simp]
theorem coefficientQuotientEquiv_asIdeal (p : HeightOneSpectrum (RingOfIntegers K))
    (M : MaximalSpectrum (coefficientQuotientRing K A p)) :
    (coefficientQuotientEquiv K A p M).1.asIdeal =
      M.asIdeal.comap (Ideal.Quotient.mk (p.asIdeal.map (algebraMap (RingOfIntegers K) A))) :=
  rfl

end ProfiniteDomain.ArithmeticCoefficientFibers

namespace ProfiniteDomain.ClosedPointDegree

end ProfiniteDomain.ClosedPointDegree

namespace ProfiniteDomain.ClosedPointCounts

open ProfiniteDomain.ClosedPointDegree

end ProfiniteDomain.ClosedPointCounts

/-
Adapted from AxiomMath/RiemannJensen, commit 99f4e82d63ea2decb9a671d7e49595b7f79dcee6.
Original file: RiemannJensen/Dedekind/EulerProductBridge.lean.
Released under Apache-2.0; full license and original source are preserved with this packet.
Changes: retain the Dirichlet-series Euler identity and prime-log summability only;
replace the newer finite norm-fiber API with the pinned Mathlib theorem.
-/

namespace RiemannJensen

noncomputable section

open NumberField Filter Complex
open scoped Topology Classical

namespace EulerProductBridge

namespace P6B

namespace ZetaNeZero

universe u

variable (K : Type u) [Field K] [NumberField K]

/-- The number of ideals of `𝓞 K` of absolute norm `n`. -/
def idealCount (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

/-- The Dedekind zeta function is the L-series of the ideal-counting function `idealCount K`. -/
theorem dedekindZeta_eq_LSeries (z : ℂ) :
    dedekindZeta K z = LSeries (fun n => (idealCount K n : ℂ)) z := rfl

/-- There are finitely many ideals of `𝓞 K` of a given absolute norm. -/
scoped instance finite_fiber (n : ℕ) : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
  (Ideal.finite_setOfPred_absNorm_eq n).to_subtype

/-- There is exactly one ideal of absolute norm `0`, the zero ideal. -/
@[simp]
theorem idealCount_zero : idealCount K 0 = 1 := by
  rw [idealCount]
  have : Unique {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} :=
    { default := ⟨⊥, Ideal.absNorm_eq_zero_iff.mpr rfl⟩
      uniq := fun I => Subtype.ext (Ideal.absNorm_eq_zero_iff.mp I.2) }
  exact Nat.card_unique

/-- The number of nonzero ideals of norm at most `n`, divided by `n`, tends to the residue
`dedekindZeta_residue K`. -/
theorem tendsto_sum_idealCount_div :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  rw [dedekindZeta_residue]
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
    fun n => ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = idealCount K 0 from (idealCount_zero K).symm,
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le)]
  simp only [idealCount]
  rw [← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

/-- The number of nonzero ideals of norm at most `n` is `O(n)`. -/
theorem isBigO_sum_idealCount :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) =O[atTop]
      fun n => (n : ℝ) ^ (1 : ℝ) := by
  have h1 : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) =O[atTop]
      fun n => (n : ℝ) := by
    refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ _ (tendsto_sum_idealCount_div K)
    filter_upwards [eventually_ne_atTop 0] with n hn h0
    exact absurd h0 (Nat.cast_ne_zero.mpr hn)
  exact h1.congr_right fun n => (Real.rpow_one _).symm

/-- The L-series of `idealCount K` converges absolutely for `Re z > 1`. -/
theorem LSeriesSummable_idealCount {z : ℂ} (hz : 1 < z.re) :
    LSeriesSummable (fun n => (idealCount K n : ℂ)) z := by
  simpa only [Complex.ofReal_natCast] using
    LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (idealCount K n : ℝ))
      (isBigO_sum_idealCount K) (fun n => Nat.cast_nonneg _) zero_le_one hz

/-- For real `σ > 1`, the series `∑ N(I)^(-σ)` over the ideals of `𝓞 K` converges. -/
theorem summable_absNorm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-σ) := by
  set e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ) with he
  rw [← e.summable_iff]
  have hnn : ∀ p, 0 ≤ ((fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-σ)) ∘ e) p := fun p =>
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hfib : ∀ (n : ℕ) (c : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}),
      ((fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-σ)) ∘ e) ⟨n, c⟩ = (n : ℝ) ^ (-σ) :=
    fun n c => by simp only [Function.comp_apply, he, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk, c.2]
  refine (summable_sigma_of_nonneg hnn).mpr ⟨fun _ => Summable.of_finite, ?_⟩
  simp_rw [hfib, tsum_const, nsmul_eq_mul]
  have hL : Summable fun n => ‖LSeries.term (fun n => (idealCount K n : ℂ)) σ n‖ :=
    summable_norm_iff.mpr (LSeriesSummable_idealCount K (z := σ) (by simpa using hσ))
  refine hL.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · rw [h0, Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr (by linarith : σ ≠ 0)), mul_zero]
  · rw [Complex.norm_natCast, Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n),
      div_eq_mul_inv]
    rfl

/-- For `Re z > 1`, the series `∑ N(I)^(-z)` over the ideals of `𝓞 K` converges absolutely. -/
theorem summable_norm_absNorm_cpow {z : ℂ} (hz : 1 < z.re) :
    Summable fun I : Ideal (𝓞 K) => ‖((Ideal.absNorm I : ℕ) : ℂ) ^ (-z)‖ := by
  have hz0 : -z ≠ 0 := neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hz)
  refine (summable_absNorm_rpow K hz).congr fun I => ?_
  rcases Nat.eq_zero_or_pos (Ideal.absNorm I) with h | h
  · rw [h, Nat.cast_zero, Nat.cast_zero, Complex.zero_cpow hz0, norm_zero,
      Real.zero_rpow (neg_ne_zero.mpr (by linarith : z.re ≠ 0))]
  · rw [Complex.norm_natCast_cpow_of_pos h, Complex.neg_re]

/-- For `Re z > 1`, the series `∑ N(I)^(-z)` over the ideals of `𝓞 K` is summable. -/
theorem summable_absNorm_cpow {z : ℂ} (hz : 1 < z.re) :
    Summable fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z) :=
  (summable_norm_absNorm_cpow K hz).of_norm

/-- For `Re z > 1`, `dedekindZeta K z` is the sum of `N(I)^(-z)` over the ideals `I` of `𝓞 K`. -/
theorem tsum_absNorm_cpow_eq_dedekindZeta {z : ℂ} (hz : 1 < z.re) :
    ∑' I : Ideal (𝓞 K), ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z) = dedekindZeta K z := by
  have hz0 : -z ≠ 0 := neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hz)
  set e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ) with he
  have hs : Summable ((fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z)) ∘ e) :=
    e.summable_iff.mpr (summable_absNorm_cpow K hz)
  have hfib : ∀ (n : ℕ) (c : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}),
      ((fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z)) ∘ e) ⟨n, c⟩ = (n : ℂ) ^ (-z) :=
    fun n c => by simp only [Function.comp_apply, he, Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk, c.2]
  rw [← e.tsum_eq, show (fun c => (fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z)) (e c))
      = (fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-z)) ∘ e from rfl, hs.tsum_sigma,
    dedekindZeta_eq_LSeries, LSeries]
  refine tsum_congr fun n => ?_
  simp_rw [hfib]
  rw [tsum_const, ← idealCount, nsmul_eq_mul, LSeries.term_def]
  split_ifs with h0
  · rw [h0, Nat.cast_zero, Complex.zero_cpow hz0, mul_zero]
  · rw [Complex.cpow_neg, div_eq_mul_inv]

/-- The prime ideals of `𝓞 K`. -/
abbrev Primes : Type u := {Q : Ideal (𝓞 K) // Prime Q}

/-- The nonzero ideals of `𝓞 K` all of whose prime divisors lie in the finite set `T`. -/
def primeSet (T : Finset (Primes K)) : Set (Ideal (𝓞 K)) :=
  {I | I ≠ 0 ∧ ∀ Q : Primes K, Q.1 ∣ I → Q ∈ T}

omit [NumberField K] in
/-- An ideal lies in `primeSet K T` iff it is nonzero and all its prime divisors lie in `T`. -/
@[simp]
theorem mem_primeSet_iff {T : Finset (Primes K)} {I : Ideal (𝓞 K)} :
    I ∈ primeSet K T ↔ I ≠ 0 ∧ ∀ Q : Primes K, Q.1 ∣ I → Q ∈ T := Iff.rfl

/-- The only nonzero ideal with no prime divisors is the unit ideal. -/
theorem primeSet_empty : primeSet K ∅ = {⊤} := by
  ext I
  simp only [primeSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hI0, hprime⟩
    by_contra hne
    have hnu : ¬IsUnit I := fun h => hne (Ideal.isUnit_iff.mp h)
    obtain ⟨P, hP⟩ := UniqueFactorizationMonoid.exists_mem_factors hI0 hnu
    exact absurd (hprime ⟨P, UniqueFactorizationMonoid.prime_of_factor P hP⟩
      (UniqueFactorizationMonoid.dvd_of_mem_factors hP)) (Finset.notMem_empty _)
  · rintro rfl
    exact ⟨Ideal.one_eq_top (R := 𝓞 K) ▸ one_ne_zero, fun Q hdvd =>
      absurd (Ideal.isUnit_iff.mpr (top_le_iff.mp (Ideal.dvd_iff_le.mp hdvd))) Q.2.not_isUnit⟩

/-- A prime ideal has absolute norm at least `2`. -/
theorem two_le_absNorm (Q : Primes K) : 2 ≤ Ideal.absNorm Q.1 := by
  have h0 : Ideal.absNorm Q.1 ≠ 0 := fun h =>
    Q.2.ne_zero (by rwa [Ideal.zero_eq_bot, ← Ideal.absNorm_eq_zero_iff])
  have h1 : Ideal.absNorm Q.1 ≠ 1 := fun h =>
    Q.2.not_isUnit (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))
  omega

/-- For a prime ideal `Q` and `Re s > 0`, `‖N(Q)^(-s)‖ < 1`. -/
theorem norm_absNorm_cpow_neg_lt_one {s : ℂ} (hs : 0 < s.re) (Q : Primes K) :
    ‖((Ideal.absNorm Q.1 : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  have h2 := two_le_absNorm K Q
  rw [Complex.norm_natCast_cpow_of_pos (by omega) (-s), Complex.neg_re]
  have h1 : (1 : ℝ) < (Ideal.absNorm Q.1 : ℕ) := by exact_mod_cast h2
  exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)

/-- For a prime ideal `Q` and `Re s > 0`, the Euler factor `1 - N(Q)^(-s)` is nonzero. -/
theorem one_sub_absNorm_cpow_ne_zero {s : ℂ} (hs : 0 < s.re) (Q : Primes K) :
    (1 : ℂ) - ((Ideal.absNorm Q.1 : ℕ) : ℂ) ^ (-s) ≠ 0 := fun h =>
  (norm_absNorm_cpow_neg_lt_one K hs Q).ne' (by rw [← sub_eq_zero.mp h, norm_one])

/-- For natural numbers `m`, `k` and complex `v`, `(m ^ k) ^ v = (m ^ v) ^ k`. -/
theorem cpow_pow_natCast (m k : ℕ) (v : ℂ) :
    ((m ^ k : ℕ) : ℂ) ^ v = ((m : ℂ) ^ v) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

/-- Multiplying an ideal of `primeSet K T` by a power of `P` gives an ideal of
`primeSet K (insert P T)`. -/
theorem pow_mul_mem_primeSet_insert (P : Primes K) {T : Finset (Primes K)} (k : ℕ)
    {c : Ideal (𝓞 K)} (hc : c ∈ primeSet K T) : P.1 ^ k * c ∈ primeSet K (insert P T) := by
  refine ⟨mul_ne_zero (pow_ne_zero k P.2.ne_zero) hc.1, fun Q hdvd => ?_⟩
  rcases (Prime.dvd_mul Q.2).mp hdvd with hQP | hQc
  · obtain rfl : Q = P := Subtype.ext
      (associated_iff_eq.mp (Prime.associated_of_dvd Q.2 P.2 (Q.2.dvd_of_dvd_pow hQP)))
    exact Finset.mem_insert_self _ T
  · exact Finset.mem_insert_of_mem (hc.2 Q hQc)

/-- For `P ∉ T` and `c ∈ primeSet K T`, `P ^ k * c = P ^ k' * c'` with `k ≤ k'` forces
`k = k'` and `c = c'`. -/
theorem eq_of_pow_mul_eq_pow_mul_primeSet (P : Primes K) {T : Finset (Primes K)} (hPT : P ∉ T)
    {k k' : ℕ} {c c' : Ideal (𝓞 K)} (hc : c ∈ primeSet K T) (hkk : k ≤ k')
    (h : P.1 ^ k * c = P.1 ^ k' * c') : k = k' ∧ c = c' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
  rw [pow_add, mul_assoc] at h
  have hcc : c = P.1 ^ d * c' := mul_left_cancel₀ (pow_ne_zero k P.2.ne_zero) h
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨rfl, by simpa using hcc⟩
  · exact (hPT (hc.2 P (hcc ▸ dvd_mul_of_dvd_left (dvd_pow_self P.1 hd.ne') c'))).elim

/-- For `P ∉ T`, the map `(k, c) ↦ P ^ k * c` is a bijection from `ℕ × primeSet K T` onto
`primeSet K (insert P T)`. -/
theorem bijective_pow_mul_primeSet (P : Primes K) {T : Finset (Primes K)} (hPT : P ∉ T) :
    Function.Bijective fun kc : ℕ × primeSet K T =>
      (⟨P.1 ^ kc.1 * kc.2.1, pow_mul_mem_primeSet_insert K P kc.1 kc.2.2⟩ :
        primeSet K (insert P T)) := by
  constructor
  · rintro ⟨k, c⟩ ⟨k', c'⟩ hab
    have hval : P.1 ^ k * c.1 = P.1 ^ k' * c'.1 := congrArg Subtype.val hab
    rcases le_total k k' with hkk | hkk
    · obtain ⟨h1, h2⟩ := eq_of_pow_mul_eq_pow_mul_primeSet K P hPT c.2 hkk hval
      exact Prod.ext h1 (Subtype.ext h2)
    · obtain ⟨h1, h2⟩ := eq_of_pow_mul_eq_pow_mul_primeSet K P hPT c'.2 hkk hval.symm
      exact Prod.ext h1.symm (Subtype.ext h2.symm)
  · rintro ⟨J, hJ0, hJmem⟩
    obtain ⟨c, hc, hPc⟩ :=
      (FiniteMultiplicity.of_not_isUnit P.2.not_isUnit hJ0).exists_eq_pow_mul_and_not_dvd
    have hc0 : c ≠ 0 := fun h => hJ0 (by rw [hc, h, mul_zero])
    have hcmem : c ∈ primeSet K T := by
      refine ⟨hc0, fun Q hQc => ?_⟩
      rcases Finset.mem_insert.mp (hJmem Q (hc ▸ dvd_mul_of_dvd_right hQc _)) with rfl | hQT
      · exact absurd hQc hPc
      · exact hQT
    exact ⟨⟨multiplicity P.1 J, ⟨c, hcmem⟩⟩, Subtype.ext hc.symm⟩

/-- For `Re s > 1` and a prime `P ∉ T`, adjoining `P` to `T` multiplies the sum of `N(I)^(-s)`
over `primeSet K T` by the Euler factor `(1 - N(P)^(-s))⁻¹`. -/
theorem tsum_primeSet_insert {s : ℂ} (hs : 1 < s.re) (P : Primes K)
    {T : Finset (Primes K)} (hPT : P ∉ T) :
    ∑' I : primeSet K (insert P T), ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
      = (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹
          * ∑' I : primeSet K T, ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  let e := Equiv.ofBijective _ (bijective_pow_mul_primeSet K P hPT)
  calc
    ∑' I : primeSet K (insert P T), ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
        = ∑' kc : ℕ × primeSet K T,
            ((Ideal.absNorm (e kc).1 : ℕ) : ℂ) ^ (-s) :=
      (e.tsum_eq _).symm
    _ = ∑' kc : ℕ × primeSet K T,
          ((((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s)) ^ kc.1
            * ((Ideal.absNorm kc.2.1 : ℕ) : ℂ) ^ (-s)) := by
      refine tsum_congr fun kc => ?_
      rw [show (e kc).1 = P.1 ^ kc.1 * kc.2.1 from rfl, map_mul, map_pow, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, cpow_pow_natCast]
    _ = (∑' k : ℕ, (((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s)) ^ k)
          * ∑' J : primeSet K T, ((Ideal.absNorm J.1 : ℕ) : ℂ) ^ (-s) :=
      (tsum_mul_tsum_of_summable_norm
        (summable_geometric_of_norm_lt_one (norm_absNorm_cpow_neg_lt_one K hs0 P)).norm
        ((summable_norm_absNorm_cpow K hs).subtype _)).symm
    _ = (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹
          * ∑' I : primeSet K T, ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s) := by
      rw [tsum_geometric_of_norm_lt_one (norm_absNorm_cpow_neg_lt_one K hs0 P)]

/-- For `Re s > 1` and a finite set `T` of primes, the sum of `N(I)^(-s)` over `primeSet K T` is
the product of the Euler factors `(1 - N(P)^(-s))⁻¹` over `P ∈ T`. -/
theorem tsum_primeSet_eq_prod {s : ℂ} (hs : 1 < s.re) (T : Finset (Primes K)) :
    ∑' I : primeSet K T, ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)
      = ∏ P ∈ T, (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹ := by
  induction T using Finset.induction_on with
  | empty =>
    rw [primeSet_empty,
      tsum_singleton ⊤ (fun J : Ideal (𝓞 K) => ((Ideal.absNorm J : ℕ) : ℂ) ^ (-s)),
      Finset.prod_empty, Ideal.absNorm_top, Nat.cast_one, Complex.one_cpow]
  | insert P T hPT ih =>
    rw [tsum_primeSet_insert K hs P hPT, Finset.prod_insert hPT, ih]

/-- A nonzero ideal whose prime factors all lie in `T` belongs to `primeSet K T`. -/
theorem mem_primeSet_of_factors {I : Ideal (𝓞 K)} (hI : I ≠ 0) {T : Finset (Primes K)}
    (hT : ∀ Q : Primes K, Q.1 ∈ UniqueFactorizationMonoid.factors I → Q ∈ T) :
    I ∈ primeSet K T := by
  refine ⟨hI, fun Q hdvd => ?_⟩
  obtain ⟨R, hR, hQR⟩ :=
    UniqueFactorizationMonoid.exists_mem_factors_of_dvd hI Q.2.irreducible hdvd
  exact hT Q (associated_iff_eq.mp hQR ▸ hR)

omit [NumberField K] in
/-- If every nonzero ideal of `F` lies in `S`, then for a nonnegative `g` with `g 0 = 0`, the
indicator of `g` on `Sᶜ` is bounded by its indicator on `Fᶜ`. -/
theorem indicator_compl_le_of_subset_ne_zero {S F : Set (Ideal (𝓞 K))} {g : Ideal (𝓞 K) → ℝ}
    (hg : ∀ I, 0 ≤ g I) (hg0 : g 0 = 0) (hin : ∀ I ∈ F, I ≠ 0 → I ∈ S) (I : Ideal (𝓞 K)) :
    Sᶜ.indicator g I ≤ Fᶜ.indicator g I := by
  by_cases hI0 : I = 0
  · calc Sᶜ.indicator g I ≤ g I := Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => hg I)
      _ = 0 := by rw [hI0, hg0]
      _ ≤ Fᶜ.indicator g I := Set.indicator_nonneg (fun _ _ => hg _) _
  · by_cases hmem : I ∈ S
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
      exact Set.indicator_nonneg (fun _ _ => hg _) _
    · rw [Set.indicator_of_mem (Set.mem_compl hmem),
        Set.indicator_of_mem (Set.mem_compl fun h => hmem (hin I h hI0))]

/-- For an absolutely summable `f` on ideals with `f 0 = 0`, the sums of `f` over `primeSet K T`
tend to the sum of `f` over all ideals as the finite set `T` of primes grows. -/
theorem tendsto_tsum_primeSet_of_summable {f : Ideal (𝓞 K) → ℂ}
    (hf : Summable fun I => ‖f I‖) (hf0 : f 0 = 0) :
    Tendsto (fun T : Finset (Primes K) => ∑' I : primeSet K T, f I) atTop (𝓝 (∑' I, f I)) := by
  have htail : Tendsto (fun F : Finset (Ideal (𝓞 K)) =>
      ∑' I, ((↑F : Set (Ideal (𝓞 K)))ᶜ).indicator (fun I => ‖f I‖) I) atTop (𝓝 0) :=
    (tendsto_tsum_compl_atTop_zero (fun I => ‖f I‖)).congr fun F =>
      tsum_subtype ((↑F : Set (Ideal (𝓞 K)))ᶜ) (fun I => ‖f I‖)
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp htail ε hε
  refine ⟨F₀.biUnion (fun I =>
      ((UniqueFactorizationMonoid.factors I).toFinset).subtype Prime), fun T hT => ?_⟩
  have hin : ∀ I ∈ F₀, I ≠ 0 → I ∈ primeSet K T := fun I hI hI0 =>
    mem_primeSet_of_factors K hI0 fun Q hQ => hT <|
      Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_subtype.mpr (Multiset.mem_toFinset.mpr hQ)⟩
  have hbound := hF₀ F₀ le_rfl
  rw [Real.dist_0_eq_abs, abs_of_nonneg (tsum_nonneg fun I =>
    Set.indicator_nonneg (fun _ _ => norm_nonneg _) I)] at hbound
  have hsplit := hf.of_norm.tsum_subtype_add_tsum_subtype_compl (primeSet K T)
  rw [dist_eq_norm, show (∑' I : primeSet K T, f I) - ∑' I, f I = -∑' I : ↥(primeSet K T)ᶜ, f I by
    rw [← hsplit, sub_add_cancel_left], norm_neg]
  calc ‖∑' I : ↥(primeSet K T)ᶜ, f I‖
      ≤ ∑' I : ↥(primeSet K T)ᶜ, ‖f I‖ := norm_tsum_le_tsum_norm (hf.subtype _)
    _ = ∑' I, ((primeSet K T)ᶜ).indicator (fun I => ‖f I‖) I :=
      tsum_subtype ((primeSet K T)ᶜ) (fun I => ‖f I‖)
    _ ≤ ∑' I, ((↑F₀ : Set (Ideal (𝓞 K)))ᶜ).indicator (fun I => ‖f I‖) I :=
      Summable.tsum_le_tsum
        (indicator_compl_le_of_subset_ne_zero K (g := fun I => ‖f I‖) (fun _ => norm_nonneg _)
          (by rw [hf0, norm_zero]) fun I hI => hin I (Finset.mem_coe.mp hI))
        (hf.indicator _) (hf.indicator _)
    _ < ε := hbound

/-- For `Re s > 1`, `dedekindZeta K s` is the exponential of the sum of `-log (1 - N(P)^(-s))`
over the prime ideals `P`. -/
theorem dedekindZeta_eq_exp_tsum_neg_log {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      cexp (∑' P : Primes K, -log (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))) := by
  have hsz : -s ≠ 0 := neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs)
  have hsum : Summable (fun P : Primes K => ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s)) :=
    (summable_absNorm_cpow K hs).comp_injective Subtype.val_injective
  have hlim1 : Tendsto (fun T : Finset (Primes K) =>
      ∏ P ∈ T, (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹) atTop
      (𝓝 (cexp (∑' P : Primes K, -log (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-s))))) := by
    refine ((Complex.continuous_exp.tendsto _).comp hsum.clog_one_sub.neg.hasSum).congr fun T => ?_
    simp only [Function.comp_apply]
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun P _ => by
      rw [exp_neg, exp_log (one_sub_absNorm_cpow_ne_zero K (zero_lt_one.trans hs) P)]
  have h := tendsto_tsum_primeSet_of_summable K
    (f := fun I : Ideal (𝓞 K) => ((Ideal.absNorm I : ℕ) : ℂ) ^ (-s))
    (summable_norm_absNorm_cpow K hs)
    (by simp [Complex.zero_cpow hsz])
  rw [tsum_absNorm_cpow_eq_dedekindZeta K hs] at h
  exact tendsto_nhds_unique (h.congr fun T => tsum_primeSet_eq_prod K hs T) hlim1

end P6B.ZetaNeZero

end EulerProductBridge

/-- The height-one primes of `𝓞 K` are equivalent to its prime ideals. -/
def dedekindPrimesEquiv (K : Type) [Field K] [NumberField K] :
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) ≃ EulerProductBridge.P6B.ZetaNeZero.Primes K where
  toFun v := ⟨v.asIdeal, v.prime⟩
  invFun Q := ⟨Q.1, Ideal.isPrime_of_prime Q.2, fun h =>
    Q.2.ne_zero (by rwa [Ideal.zero_eq_bot])⟩
  left_inv v := rfl
  right_inv Q := rfl

/-- The ideal underlying `dedekindPrimesEquiv K v` is `v.asIdeal`. -/
@[simp]
theorem dedekindPrimesEquiv_apply_coe (K : Type) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : (dedekindPrimesEquiv K v).1 = v.asIdeal :=
  rfl

/-- The ideal of the height-one prime `(dedekindPrimesEquiv K).symm Q` is `Q`. -/
@[simp]
theorem dedekindPrimesEquiv_symm_apply_asIdeal (K : Type) [Field K] [NumberField K]
    (Q : EulerProductBridge.P6B.ZetaNeZero.Primes K) :
    ((dedekindPrimesEquiv K).symm Q).asIdeal = Q.1 :=
  rfl

end

end RiemannJensen

namespace ProfiniteDomain.LogEulerTail

open Filter Topology

/-- Error when the logarithm of an Euler factor is replaced by its first term. -/
noncomputable def remainder (x : ℝ) : ℝ := -Real.log (1-x) - x

theorem remainder_bounds {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    0 ≤ remainder x ∧ remainder x ≤ 2*x^2 := by
  have hp : 0 < 1-x := by linarith
  have hlog := Real.log_le_sub_one_of_pos hp
  have hinv := Real.one_sub_inv_le_log_of_pos hp
  unfold remainder
  constructor
  · linarith
  · have hh : (1-x)⁻¹ ≤ 1+x+2*x^2 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      have := mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)
      nlinarith
    linarith

/-- A summable square majorant controls the entire infinite Euler-log tail by a fixed
constant, independently of the real parameter tending to the convergence boundary. -/
theorem tsum_remainder_bounds {ι : Type*} (x b : ι → ℝ)
    (hc : ∀ i, 0 ≤ x i ∧ x i ≤ 1/2) (hb : ∀ i, (x i)^2 ≤ b i) (h : Summable b) :
    0 ≤ ∑' i, remainder (x i) ∧ (∑' i, remainder (x i)) ≤ ∑' i, 2 * b i := by
  have h0 (i : ι) := (remainder_bounds (hc i).1 (hc i).2).1
  have h2 (i : ι) : remainder (x i) ≤ 2*b i :=
    ((remainder_bounds (hc i).1 (hc i).2).2).trans (by linarith [hb i])
  have hs : Summable (fun i => 2*b i) := h.mul_left 2
  have hr : Summable (fun i => remainder (x i)) := .of_nonneg_of_le h0 h2 hs
  exact ⟨tsum_nonneg h0, hr.tsum_le_tsum h2 hs⟩

/-- In particular these higher Euler-log terms contribute zero to logarithmic
component growth. One only needs a common summable square majorant. -/
theorem normalized_remainder_tendsto_zero {ι : Type*} (x : ℝ → ι → ℝ) (b : ι → ℝ)
    (hc : ∀ t > 0, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1/2)
    (hb : ∀ t > 0, ∀ i, (x t i)^2 ≤ b i) (h : Summable b) :
    Tendsto (fun t : ℝ => (∑' i, remainder (x t i)) / Real.log (1/t))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hl : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hd : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < Real.log (1/t) := hl.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun t : ℝ => (∑' i, 2*b i) / Real.log (1/t)) (𝓝[>] 0) (𝓝 0) from
      tendsto_const_nhds.div_atTop hl) ?_ ?_
  · filter_upwards [ht,hd] with t ht hd
    exact div_nonneg (tsum_remainder_bounds (x t) b (hc t ht) (hb t ht) h).1 hd.le
  · filter_upwards [ht,hd] with t ht hd
    exact div_le_div_of_nonneg_right (tsum_remainder_bounds (x t) b (hc t ht) (hb t ht) h).2 hd.le

end ProfiniteDomain.LogEulerTail

namespace ProfiniteDomain.LogEulerTail

open Filter Topology

/-- Only a real-axis leading term is required: t^k exp(L(t)) tending to a
positive constant forces L(t)/log(1/t) to tend to k. -/
theorem normalized_log_of_real_pole (L : ℝ → ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c)
    (pole : Tendsto (fun t : ℝ => t^k * Real.exp (L t)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ => L t / Real.log (1/t)) (𝓝[>] 0) (𝓝 (k:ℝ)) := by
  have hd : Tendsto (fun t : ℝ => Real.log (1/t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hlog := (Real.continuousAt_log hc.ne').tendsto.comp pole
  have hcorr : Tendsto (fun t : ℝ => Real.log (t^k * Real.exp (L t)) / Real.log (1/t))
      (𝓝[>] 0) (𝓝 0) := hlog.div_atTop hd
  have hconst : Tendsto (fun _ : ℝ => (k:ℝ)) (𝓝[>] 0) (𝓝 (k:ℝ)) := tendsto_const_nhds
  have hcomb := hconst.add hcorr
  rw [add_zero] at hcomb
  apply hcomb.congr'
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht,hd.eventually (eventually_gt_atTop 0)] with t ht htlog
  simp only [Pi.add_apply, Real.log_mul (pow_ne_zero _ ht.ne') (Real.exp_pos _).ne',
    Real.log_pow, Real.log_exp,one_div,Real.log_inv] at *
  have hn : Real.log t ≠ 0 := by linarith
  field_simp
  <;> ring

/-- A positive arithmetic Euler-product pole with summable first terms and a square
majorant gives the leading coefficient of the prime (closed-point) terms alone. -/
theorem first_terms_of_pole {ι : Type*} (x : ℝ → ι → ℝ) (b : ι → ℝ) (k : ℕ) {c : ℝ}
    (hc : 0 < c) (hb : Summable b)
    (small : ∀ t > 0, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1/2)
    (major : ∀ t > 0, ∀ i, (x t i)^2 ≤ b i)
    (sum : ∀ t > 0, Summable (x t))
    (pole : Tendsto (fun t : ℝ => t^k * Real.exp (∑' i, -Real.log (1-x t i)))
      (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ => (∑' i, x t i)/Real.log (1/t)) (𝓝[>] 0) (𝓝 (k:ℝ)) := by
  have full := normalized_log_of_real_pole (fun t => ∑' i, -Real.log (1-x t i)) k hc pole
  have er := normalized_remainder_tendsto_zero x b small major hb
  have h := full.sub er
  rw [sub_zero] at h
  apply h.congr'
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht] with t ht
  have hr : Summable (fun i => remainder (x t i)) := by
    apply Summable.of_nonneg_of_le (fun i => (remainder_bounds (small t ht i).1 (small t ht i).2).1)
      (fun i => ((remainder_bounds (small t ht i).1 (small t ht i).2).2).trans
        (show 2 * (x t i)^2 ≤ 2*b i by linarith [major t ht i])) (hb.mul_left 2)
  have heq : (fun i => -Real.log (1-x t i)) = fun i => x t i + remainder (x t i) := by
    funext i
    unfold remainder
    ring
  simp only [Pi.sub_apply,heq,(sum t ht).tsum_add hr,add_div,add_sub_cancel_right]

end ProfiniteDomain.LogEulerTail

namespace ProfiniteDomain.ArithmeticPole

open Filter Topology

noncomputable def shiftedDedekindReal (K : Type*) [Field K] [NumberField K] (t : ℝ) : ℝ :=
  (NumberField.dedekindZeta K ((t + 1 : ℝ) : ℂ)).re

/-- The existing class number formula gives a positive real-axis residue
after translating the pole from one to zero. -/
theorem dedekind_real_residue (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ => t * shiftedDedekindReal K t) (𝓝[>] 0)
      (𝓝 (NumberField.dedekindZeta_residue K)) := by
  have hshift : Tendsto (fun t : ℝ => t + 1) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous (fun t : ℝ => t + 1) := by fun_prop
      simpa using (h.tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 1 < t + 1
      change 0 < t at ht
      linarith
  have h := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp hshift
  have hr := (Complex.continuous_re.tendsto _).comp h
  simpa [Function.comp_def, shiftedDedekindReal, Complex.mul_re] using hr

end ProfiniteDomain.ArithmeticPole

namespace ProfiniteDomain.PrimeIdealMass

open Filter Topology IsDedekindDomain
open RiemannJensen.EulerProductBridge.P6B.ZetaNeZero

noncomputable def primeWeight (K : Type) [Field K] [NumberField K]
    (t : ℝ) (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) : ℝ :=
  (Ideal.absNorm p.asIdeal : ℝ) ^ (-(t + 1))

theorem primeIdeal_injective (K : Type) [Field K] [NumberField K] :
    Function.Injective
      (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) => p.asIdeal) := by
  intro p q h
  cases p
  cases q
  cases h
  rfl

theorem primeWeight_small (K : Type) [Field K] [NumberField K] (t : ℝ) (ht : 0 < t)
    (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    0 ≤ primeWeight K t p ∧ primeWeight K t p ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast two_le_absNorm K (RiemannJensen.dedekindPrimesEquiv K p)
  have hpos : 0 < (Ideal.absNorm p.asIdeal : ℝ) := by linarith
  refine ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩
  unfold primeWeight
  calc
    _ ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hpos).2 (by nlinarith)

theorem primeWeight_square_le (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t) (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (primeWeight K t p)^2 ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ) := by
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by
    exact_mod_cast two_le_absNorm K (RiemannJensen.dedekindPrimesEquiv K p)
  unfold primeWeight
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) (-(t + 1)) 2]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)

theorem primeWeight_summable (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t) : Summable (primeWeight K t) :=
  (summable_absNorm_rpow K (show 1 < t + 1 by linarith)).comp_injective
    (primeIdeal_injective K)

theorem primeSquareMajorant_summable (K : Type) [Field K] [NumberField K] :
    Summable (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) :=
  (summable_absNorm_rpow K (σ := 2) (by norm_num)).comp_injective
    (primeIdeal_injective K)

/-- The actual Dedekind function is the exponential of the real Euler logarithm. -/
theorem dedekind_real_euler (K : Type) [Field K] [NumberField K] (t : ℝ) (ht : 0 < t) :
    Real.exp (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
      -Real.log (1 - primeWeight K t p)) =
      ProfiniteDomain.ArithmeticPole.shiftedDedekindReal K t := by
  have hs : 1 < (((t + 1 : ℝ) : ℂ)).re := by simpa using (show 1 < t + 1 by linarith)
  have heuler :
      NumberField.dedekindZeta K ((t + 1 : ℝ) : ℂ) =
      Complex.exp (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
        -Complex.log (1 - ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ)))) := by
    rw [dedekindZeta_eq_exp_tsum_neg_log K hs]
    exact congrArg Complex.exp
      ((RiemannJensen.dedekindPrimesEquiv K).tsum_eq
        (fun P => -Complex.log
          (1 - ((Ideal.absNorm P.1 : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ))))).symm
  have hterm (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
      -Complex.log (1 - ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ))) =
        ((-Real.log (1 - primeWeight K t p) : ℝ) : ℂ) := by
    have hcp : ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ)) =
        (primeWeight K t p : ℂ) := by
      simpa only [primeWeight, Complex.ofReal_neg, Complex.ofReal_natCast] using
        (Complex.ofReal_cpow (Nat.cast_nonneg (Ideal.absNorm p.asIdeal)) (-(t + 1))).symm
    rw [hcp]
    have hnonneg : 0 ≤ 1 - primeWeight K t p := by
      have h := (primeWeight_small K t ht p).2
      linarith
    simpa only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one] using
      congrArg Neg.neg (Complex.ofReal_log hnonneg).symm
  have hsum :
      (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
        -Complex.log (1 - ((Ideal.absNorm p.asIdeal : ℕ) : ℂ) ^ (-((t + 1 : ℝ) : ℂ)))) =
      ((∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
        -Real.log (1 - primeWeight K t p) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr hterm
  rw [hsum, ← Complex.ofReal_exp] at heuler
  have hr := congrArg Complex.re heuler
  simpa only [Complex.ofReal_re, ProfiniteDomain.ArithmeticPole.shiftedDedekindReal] using hr.symm

/-- Each number field contributes exactly one logarithmic unit of prime-ideal mass. -/
theorem primeIdeal_mass_order_one (K : Type) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ =>
      (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K), primeWeight K t p) /
        Real.log (1 / t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hpole : Tendsto
      (fun t : ℝ => t ^ (1 : ℕ) * Real.exp
        (∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
          -Real.log (1 - primeWeight K t p))) (𝓝[>] 0)
      (𝓝 (NumberField.dedekindZeta_residue K)) := by
    apply (ProfiniteDomain.ArithmeticPole.dedekind_real_residue K).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [pow_one, dedekind_real_euler K t ht]
  simpa only [Nat.cast_one] using
    (ProfiniteDomain.LogEulerTail.first_terms_of_pole
      (primeWeight K)
      (fun p : HeightOneSpectrum (NumberField.RingOfIntegers K) =>
        (Ideal.absNorm p.asIdeal : ℝ) ^ (-2 : ℝ)) 1
      (NumberField.dedekindZeta_residue_pos K)
      (primeSquareMajorant_summable K) (primeWeight_small K)
      (primeWeight_square_le K) (primeWeight_summable K) hpole)

end ProfiniteDomain.PrimeIdealMass

namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField IsDedekindDomain Filter Topology
open ProfiniteDomain.ArithmeticCoefficientFibers
open ProfiniteDomain.PrimeIdealMass

noncomputable def pointWeight (A : Type) [CommRing A] (d : ℕ) (t : ℝ)
    (m : MaximalSpectrum A) : ℝ :=
  (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + t))

variable (K A : Type) [Field K] [NumberField K] [CommRing A]
variable [Algebra (RingOfIntegers K) A] [Algebra.FiniteType ℤ A]

end ProfiniteDomain.ArithmeticGlobalMass

namespace ProfiniteDomain.NumberFieldClosedPointMass

open Filter Topology IsDedekindDomain

/-- The height-one and maximal spectra of the ring of integers coincide. -/
noncomputable def heightOneEquivMaximal (K : Type) [Field K] [NumberField K] :
    HeightOneSpectrum (NumberField.RingOfIntegers K) ≃
      MaximalSpectrum (NumberField.RingOfIntegers K) :=
  HeightOneSpectrum.equivMaximalSpectrum (NumberField.RingOfIntegers.not_isField K)

/-- The actual finite residue-field cardinal is used in the closed-point weight.
At a maximal ideal, the residue field is the quotient ring itself. -/
noncomputable def residueWeight (K : Type) [Field K] [NumberField K]
    (t : ℝ) (p : MaximalSpectrum (NumberField.RingOfIntegers K)) : ℝ :=
  (Nat.card (NumberField.RingOfIntegers K ⧸ p.asIdeal) : ℝ) ^ (-(t + 1))

theorem residueWeight_heightOne (K : Type) [Field K] [NumberField K]
    (t : ℝ) (p : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    residueWeight K t (heightOneEquivMaximal K p) =
      ProfiniteDomain.PrimeIdealMass.primeWeight K t p := by
  rfl

theorem residueWeight_small (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t) (p : MaximalSpectrum (NumberField.RingOfIntegers K)) :
    0 ≤ residueWeight K t p ∧ residueWeight K t p ≤ 1 / 2 := by
  obtain ⟨v, rfl⟩ := (heightOneEquivMaximal K).surjective p
  simpa only [residueWeight_heightOne] using
    ProfiniteDomain.PrimeIdealMass.primeWeight_small K t ht v

theorem residueWeight_summable (K : Type) [Field K] [NumberField K]
    (t : ℝ) (ht : 0 < t) : Summable (residueWeight K t) := by
  apply (heightOneEquivMaximal K).summable_iff.mp
  simpa only [Function.comp_def, residueWeight_heightOne] using
    ProfiniteDomain.PrimeIdealMass.primeWeight_summable K t ht

theorem tsum_residueWeight_eq (K : Type) [Field K] [NumberField K] (t : ℝ) :
    (∑' p : MaximalSpectrum (NumberField.RingOfIntegers K), residueWeight K t p) =
      ∑' p : HeightOneSpectrum (NumberField.RingOfIntegers K),
        ProfiniteDomain.PrimeIdealMass.primeWeight K t p := by
  simpa only [residueWeight_heightOne] using
    ((heightOneEquivMaximal K).tsum_eq (residueWeight K t)).symm

/-- Every number field has logarithmic closed-point mass one, indexed by its actual
maximal ideals and weighted by cardinalities of their finite residue fields. -/
theorem maximal_mass_order_one (K : Type) [Field K] [NumberField K] :
    Tendsto (fun t : ℝ =>
      (∑' p : MaximalSpectrum (NumberField.RingOfIntegers K), residueWeight K t p) /
        Real.log (1 / t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  simpa only [tsum_residueWeight_eq] using
    ProfiniteDomain.PrimeIdealMass.primeIdeal_mass_order_one K

/-- Any fixed finite family of closed points has zero normalized logarithmic mass. -/
theorem finite_residue_mass_tendsto_zero (K : Type) [Field K] [NumberField K]
    (S : Finset (MaximalSpectrum (NumberField.RingOfIntegers K))) :
    Tendsto (fun t : ℝ =>
      (∑ p ∈ S, residueWeight K t p) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
  have hl : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Real.log_inv, Function.comp_def] using
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Real.log (1 / t) :=
    hl.eventually (eventually_gt_atTop 0)
  have hbound (t : ℝ) (ht : 0 < t) :
      (∑ p ∈ S, residueWeight K t p) ≤ (S.card : ℝ) * (1 / 2) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum fun p (_ : p ∈ S) => (residueWeight_small K t ht p).2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun t : ℝ => ((S.card : ℝ) * (1 / 2)) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 0) from tendsto_const_nhds.div_atTop hl) ?_ ?_
  · filter_upwards [ht, hd] with t ht hd
    exact div_nonneg (Finset.sum_nonneg fun p _ => (residueWeight_small K t ht p).1) hd.le
  · filter_upwards [ht, hd] with t ht hd
    exact div_le_div_of_nonneg_right (hbound t ht) hd.le

/-- Deleting finitely many maximal ideals does not change the logarithmic mass. -/
theorem maximal_mass_remove_finset (K : Type) [Field K] [NumberField K]
    (S : Finset (MaximalSpectrum (NumberField.RingOfIntegers K))) :
    Tendsto (fun t : ℝ =>
      (∑' p : {p : MaximalSpectrum (NumberField.RingOfIntegers K) // p ∉ S},
        residueWeight K t p.1) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have h := (maximal_mass_order_one K).sub (finite_residue_mass_tendsto_zero K S)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hsplit := (residueWeight_summable K t ht).sum_add_tsum_subtype_compl S
  simp only [Pi.sub_apply, ← hsplit, add_div, add_sub_cancel_left]

/-- The same finite-removal statement for an arbitrary finite set of closed points. -/
theorem maximal_mass_remove_finite (K : Type) [Field K] [NumberField K]
    (S : Set (MaximalSpectrum (NumberField.RingOfIntegers K))) (hS : S.Finite) :
    Tendsto (fun t : ℝ =>
      (∑' p : {p : MaximalSpectrum (NumberField.RingOfIntegers K) // p ∉ S},
        residueWeight K t p.1) / Real.log (1 / t))
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  classical
  rw [← hS.coe_toFinset]
  exact maximal_mass_remove_finset K hS.toFinset

end ProfiniteDomain.NumberFieldClosedPointMass

namespace ProfiniteDomain.NumberFieldClosedPointMass

open NumberField Filter Topology

/-- In a Noetherian ring of dimension at most one in which nonzero primes are
maximal, the vanishing set of a nonzero element has finitely many closed points.
This applies to arbitrary orders, including nonmaximal ones. -/
theorem finite_closed_points_of_dimension_one (A : Type) [CommRing A] [IsNoetherianRing A]
    [Ring.DimensionLEOne A] (a : A) (ha : a ≠ 0) :
    {m : MaximalSpectrum A | a ∈ m.asIdeal}.Finite := by
  let I : Ideal A := Ideal.span {a}
  have hI : I ≠ ⊥ := by
    intro hzero
    have hx : a ∈ I := Ideal.subset_span (by simp)
    rw [hzero] at hx
    exact ha (Ideal.mem_bot.mp hx)
  let f := fun m : MaximalSpectrum A => m.asIdeal
  have hi : Function.Injective f := fun _ _ h => MaximalSpectrum.ext h
  have hfin : (f ⁻¹' I.minimalPrimes).Finite :=
    Set.Finite.preimage hi.injOn (Ideal.finite_minimalPrimes_of_isNoetherianRing A I)
  apply hfin.subset
  intro m hm
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le
    (show I ≤ m.asIdeal from (Ideal.span_singleton_le_iff_mem _).mpr hm)
  have hn : P ≠ ⊥ := fun hz => hI (le_bot_iff.mp (hz ▸ hP.le))
  have he := (hP.isPrime.isMaximal hn).eq_of_le m.isMaximal.ne_top hPm
  change m.asIdeal ∈ I.minimalPrimes
  exact he ▸ hP

/-- Every principal localization of a number ring has leading closed-point mass
one. Its actual residue cardinalities agree with those away from the finite set
of primes dividing the localizing element. -/
theorem principal_open_mass_order_one (K : Type) [Field K] [NumberField K]
    (a : RingOfIntegers K) (ha : a ≠ 0) :
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum (Localization.Away a),
      (Nat.card ((Localization.Away a) ⧸ m.asIdeal) : ℝ) ^ (-(t + 1))) /
        Real.log (1 / t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  let O := RingOfIntegers K
  let s := {m : MaximalSpectrum O | a ∈ m.asIdeal}
  let e := Decomposition.closedPointsLocalizedEquiv O a
  have h := maximal_mass_remove_finite K s (finite_closed_points_of_dimension_one O a ha)
  apply h.congr
  intro t
  congr 1
  calc
    _ = ∑' m : MaximalSpectrum (Localization.Away a), residueWeight K t (e m).1 :=
      (e.tsum_eq (fun m => residueWeight K t m.1)).symm
    _ = _ := by
      apply tsum_congr
      intro m
      unfold residueWeight
      rw [Nat.card_congr (Decomposition.localizedResidueEquiv O a m).toEquiv]

end ProfiniteDomain.NumberFieldClosedPointMass

namespace ProfiniteDomain.FiniteProductMass

open Filter Topology

noncomputable def closedEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    MaximalSpectrum A ≃ MaximalSpectrum B where
  toFun m := ⟨m.asIdeal.map e, inferInstance⟩
  invFun n := ⟨n.asIdeal.map e.symm, inferInstance⟩
  left_inv m := MaximalSpectrum.ext (by
    simp only [Ideal.map_symm]
    exact Ideal.comap_map_of_bijective e e.bijective)
  right_inv n := MaximalSpectrum.ext (by
    simp only [Ideal.map_symm]
    exact Ideal.map_comap_of_surjective e e.surjective _)

variable {ι : Type} [Fintype ι] (A : ι → Type) [∀ i, CommRing (A i)]

private noncomputable def toProduct : (Σ i, MaximalSpectrum (A i)) → MaximalSpectrum (∀ i, A i)
  | ⟨i, m⟩ => ⟨m.asIdeal.comap (Pi.evalRingHom A i),
      Ideal.comap_isMaximal_of_surjective _ (Function.surjective_eval i)⟩

open NumberField ProfiniteDomain.NumberFieldClosedPointMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

end ProfiniteDomain.FiniteProductMass

namespace ProfiniteDomain.RealPointMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition Filter Topology

/-- The first-order terms of the Euler logarithm, evaluated on the real axis. -/
noncomputable def normalizedMass (A : Type) [CommRing A] (d : ℕ) (t : ℝ) : ℝ :=
  (∑' m : MaximalSpectrum A, (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + t))) /
    Real.log (1 / t)

variable {R S : Type} [CommRing R] [CommRing S]
  [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]

/-- A single minimal prime in a reduced ring is zero and is prime. -/
theorem isDomain_iff_reduced_one_component (A : Type) [CommRing A] :
    IsDomain A ↔ IsReduced A ∧ Nat.card (minimalPrimes A) = 1 := by
  classical
  constructor
  · intro hd
    let : IsDomain A := hd
    refine ⟨inferInstance, ?_⟩
    rw [IsDomain.minimalPrimes_eq_singleton_bot A]
    exact Nat.card_unique
  · rintro ⟨hr, h1⟩
    obtain ⟨P, hP⟩ := Nat.card_eq_one_iff_exists.mp h1
    have hs : minimalPrimes A = {P.1} := by
      ext I
      exact ⟨fun h => congrArg Subtype.val (hP ⟨I,h⟩),
        fun h => (Set.mem_singleton_iff.mp h) ▸ P.2⟩
    have hi : sInf (minimalPrimes A) = nilradical A :=
      Ideal.sInf_minimalPrimes (I := (⊥ : Ideal A))
    rw [hs, sInf_singleton, nilradical_eq_bot_iff.mpr hr] at hi
    have hp : (⊥ : Ideal A).IsPrime := hi ▸ P.2.1.1
    exact (RingEquiv.quotientBot A).isDomain_iff.mp ((Ideal.Quotient.isDomain_iff_prime _).mpr hp)

end ProfiniteDomain.RealPointMass

namespace ProfiniteDomain.TwoComponentMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition
open ProfiniteDomain.ArithmeticCoefficientFibers ProfiniteDomain.RealPointMass
open Filter Topology

noncomputable def pointWeight (A : Type) [CommRing A] (d : ℕ) (t : ℝ)
    (m : MaximalSpectrum A) : ℝ :=
  (Nat.card (A ⧸ m.asIdeal) : ℝ) ^ (-((d : ℝ) + t))

/-- Restriction of a closed point along a quotient preserves its residue field. -/
noncomputable def quotientPointResidue (A : Type) [CommRing A] (I : Ideal A)
    (m : MaximalSpectrum (A ⧸ I)) :
    (A ⧸ ((quotientClosedPointsEquiv A I m).1.asIdeal)) ≃+* ((A ⧸ I) ⧸ m.asIdeal) :=
  RingEquiv.ofBijective (Ideal.quotientMap m.asIdeal (Ideal.Quotient.mk I) le_rfl)
    ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective Ideal.Quotient.mk_surjective⟩

/-- A component and the part of a second component away from an element
vanishing on the first inject disjointly into the closed points. Both maps
preserve the actual residue fields and hence the Dirichlet weight. -/
theorem two_component_sum_le (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (P Q : Ideal A) (a : A) (ha : a ∈ P) (d : ℕ) (t : ℝ)
    (hs : Summable (pointWeight A d t)) :
    (∑' m, pointWeight (A ⧸ P) d t m) +
      (∑' m, pointWeight (Localization.Away (Ideal.Quotient.mk Q a)) d t m) ≤
      ∑' m, pointWeight A d t m := by
  let B := A ⧸ Q
  let b := Ideal.Quotient.mk Q a
  let C := Localization.Away b
  letI hftB : @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mk Q).toIntAlgHom Ideal.Quotient.mk_surjective
  let l := fun m : MaximalSpectrum (A ⧸ P) => (quotientClosedPointsEquiv A P m).1
  let u := @closedPointsLocalizedEquiv B _ hftB b
  let r := fun m : MaximalSpectrum C => (quotientClosedPointsEquiv A Q (u m).1).1
  have hl : Function.Injective l := Subtype.val_injective.comp (quotientClosedPointsEquiv A P).injective
  have hr : Function.Injective r :=
    (Subtype.val_injective.comp (quotientClosedPointsEquiv A Q).injective).comp
      (Subtype.val_injective.comp u.injective)
  have hsep (x : MaximalSpectrum (A ⧸ P)) (y : MaximalSpectrum C) : l x ≠ r y := by
    intro h
    have hx : a ∈ (l x).asIdeal := (quotientClosedPointsEquiv A P x).2 ha
    rw [h] at hx
    exact (u y).2 hx
  let j := Sum.elim l r
  have hj : Function.Injective j := by
    rintro (x | y) (x' | y') h
    · exact congrArg Sum.inl (hl h)
    · exact (hsep x y' h).elim
    · exact (hsep x' y h.symm).elim
    · exact congrArg Sum.inr (hr h)
  let w := pointWeight A d t
  have hle := tsum_comp_le_tsum_of_inj hs
    (fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _) hj
  have hsum : tsum (w ∘ j) = (∑' x, w (l x)) + ∑' y, w (r y) :=
    Summable.tsum_sum (f := w ∘ j) (hs.comp_injective hl) (hs.comp_injective hr)
  have hlw (x : MaximalSpectrum (A ⧸ P)) : w (l x) = pointWeight (A ⧸ P) d t x := by
    unfold w pointWeight
    rw [Nat.card_congr (quotientPointResidue A P x).toEquiv]
  have hrw (y : MaximalSpectrum C) : w (r y) = pointWeight C d t y := by
    unfold w pointWeight
    rw [Nat.card_congr ((quotientPointResidue A Q (u y).1).trans (@localizedResidueEquiv B _ hftB b y)).toEquiv]
  rw [tsum_congr hlw, tsum_congr hrw] at hsum
  exact hsum.symm.le.trans hle

/-- Matching on a common integer open preserves the whole real-axis family
at each exponent. -/
theorem normalizedMass_integer_open_eq {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S)
    (z : ℤ) (d : ℕ) :
    normalizedMass (Localization.Away (z : R)) d = normalizedMass (Localization.Away (z : S)) d := by
  obtain ⟨σ, hσ⟩ := exists_matching_away e z
  let a := closedPointsLocalizedEquiv R (z : R)
  let b := closedPointsLocalizedEquiv S (z : S)
  let τ := (a.trans σ).trans b.symm
  funext t
  change tsum (pointWeight _ d t) / _ = tsum (pointWeight _ d t) / _
  congr 1
  calc
    _ = ∑' r : MaximalSpectrum (Localization.Away (z : R)),
          pointWeight (Localization.Away (z : S)) d t (τ r) := by
      apply tsum_congr
      intro r
      obtain ⟨g⟩ := (hσ (a r)).2
      have hsrc := Nat.card_congr (localizedResidueEquiv R (z : R) r).toEquiv
      have htgt := Nat.card_congr (localizedResidueEquiv S (z : S) (τ r)).toEquiv
      have hm : Nat.card (R ⧸ (a r).1.1) = Nat.card (S ⧸ (b (τ r)).1.1) := by
        rw [show b (τ r) = σ (a r) from b.apply_symm_apply _]
        exact Nat.card_congr g.toEquiv
      unfold pointWeight
      rw [hsrc.symm.trans (hm.trans htgt)]
    _ = _ := τ.tsum_eq (pointWeight (Localization.Away (z : S)) d t)

/-- A positive leading mass already supplies the eventual convergence needed
for comparison of the series. -/
theorem eventually_summable_of_positive_mass (A : Type) [CommRing A] (d : ℕ)
    {c : ℝ} (hc : 0 < c) (h : Tendsto (normalizedMass A d) (𝓝[>] 0) (𝓝 c)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Summable (pointWeight A d t) := by
  filter_upwards [h.eventually (eventually_gt_nhds hc)] with t ht
  by_contra hn
  change 0 < tsum (pointWeight A d t) / _ at ht
  simp [tsum_eq_zero_of_not_summable hn] at ht

end ProfiniteDomain.TwoComponentMass

namespace ProfiniteDomainResearch

open OMA.S_mo_361229

def toCompletion (R : Type) [CommRing R] : R →+* profCompl R where
  toFun r := ⟨fun I => Ideal.Quotient.mk I.1 r, by
    intro I J h
    exact Ideal.Quotient.factor_mk h r⟩
  map_one' := by rfl
  map_mul' _ _ := by rfl
  map_zero' := by rfl
  map_add' _ _ := by rfl

/-- Projection to an actual finite quotient from the registered inverse limit. -/
def projection (R : Type) [CommRing R] (I : FinIdeal R) : profCompl R →+* R ⧸ I.1 where
  toFun f := f.1 I
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem toCompletion_injective_of_finite_residues (R : Type) [CommRing R] [IsNoetherianRing R]
    (residue : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1)) :
    Function.Injective (toCompletion R) := by
  intro x y hxy
  apply MaximalSpectrum.toPiLocalization_injective R
  funext m
  let A := Localization.AtPrime m.1
  let M := IsLocalRing.maximalIdeal A
  change algebraMap R A x = algebraMap R A y
  apply AdicCompletion.of_injective M A
  apply AdicCompletion.ext_evalₐ
  intro n
  simp only [AdicCompletion.evalₐ_of]
  let : Finite (R ⧸ m.1) := residue m
  let J : FinIdeal R := ⟨m.1 ^ n, Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n⟩
  have hJ : Ideal.Quotient.mk (m.1 ^ n) x = Ideal.Quotient.mk (m.1 ^ n) y :=
    congrArg (projection R J) hxy
  simpa only [IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk] using
    congrArg (IsLocalization.AtPrime.equivQuotMaximalIdealPow m.1 A n) hJ

/-- Finite-type integer algebras embed into their registered profinite completions. -/
theorem toCompletion_injective_of_finiteType (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] :
    Function.Injective (toCompletion R) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  exact toCompletion_injective_of_finite_residues R (ProfiniteDomain.Arithmetic.finite_closed_residue R)

end ProfiniteDomainResearch

namespace ProfiniteDomain.GenericSmoothOpen

/-- For a characteristic-zero affine integral arithmetic scheme, its function field
is formally smooth even as an integer algebra. This uses the perfect base field of
rationals and the localization from the integers to the rationals. -/
theorem fraction_formallySmooth_int (R : Type) [CommRing R] [IsDomain R]
    [CharZero R] [Algebra.FiniteType ℤ R] : Algebra.FormallySmooth ℤ (FractionRing R) := by
  let : Algebra.EssFiniteType R (FractionRing R) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors R)
  let : Algebra.EssFiniteType ℤ (FractionRing R) :=
    Algebra.EssFiniteType.comp ℤ R _
  letI := IsScalarTower.of_algebraMap_eq' (show algebraMap ℤ (FractionRing R) =
      (algebraMap ℚ (FractionRing R)).comp (algebraMap ℤ ℚ) from Subsingleton.elim _ _)
  let : Algebra.EssFiniteType ℚ (FractionRing R) :=
    Algebra.EssFiniteType.of_comp ℤ ℚ _
  let : Algebra.FormallySmooth ℤ ℚ :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors ℤ)
  exact Algebra.FormallySmooth.comp ℤ ℚ _

/-- There is a nonempty principal open that is smooth over the integers. No
geometric-reducedness spreading theorem is assumed in obtaining this open. -/
theorem exists_nonzero_smooth_open (R : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] : ∃ f : R, f ≠ 0 ∧ Algebra.Smooth ℤ (Localization.Away f) := by
  let : Algebra.FormallySmooth ℤ (FractionRing R) := fraction_formallySmooth_int R
  let : IsFractionRing R (Localization.AtPrime (⊥ : Ideal R)) := by
    change IsLocalization (nonZeroDivisors R) _
    rw [← Ideal.primeCompl_bot]
    infer_instance
  let : Algebra.IsSmoothAt ℤ (⊥ : Ideal R) := Algebra.FormallySmooth.of_equiv
    ((FractionRing.algEquiv R (Localization.AtPrime (⊥ : Ideal R))).restrictScalars ℤ)
  let : Algebra.FinitePresentation ℤ R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f,hf,s⟩ := Algebra.IsSmoothAt.exists_notMem_smooth ℤ (⊥ : Ideal R)
  exact ⟨f,fun h => hf (h ▸ (⊥ : Ideal R).zero_mem),s⟩

end ProfiniteDomain.GenericSmoothOpen

namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

/-- If a finite extension is injective, the contractions of extended powers of any ideal
are cofinal below that ideal. This is Artin–Rees applied to the embedded base ring. -/
theorem finite_injection_contracts_power {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A] (f : A →+* B) (hfin : f.Finite) (hinj : Function.Injective f)
    (I : Ideal A) : ∃ n : ℕ, ((I ^ n).map f).comap f ≤ I := by
  letI := f.toAlgebra
  letI : Module.Finite A B := hfin
  let g : A →ₗ[A] B := Algebra.linearMap A B
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range g)
  refine ⟨k + 1, ?_⟩
  intro x hx
  have hx' : g x ∈ I ^ (k + 1) • (⊤ : Submodule A B) ⊓ LinearMap.range g := by
    refine ⟨?_, ⟨x, rfl⟩⟩
    rw [Ideal.smul_top_eq_map]
    exact hx
  rw [hk (k + 1) (by omega), show k + 1 - k = 1 by omega, pow_one] at hx'
  have hle : I • (I ^ k • (⊤ : Submodule A B) ⊓ LinearMap.range g) ≤ I • LinearMap.range g :=
    smul_mono_right _ inf_le_right
  have hmem : g x ∈ I • LinearMap.range g := hle hx'
  have hm : Submodule.map g (I • (⊤ : Submodule A A)) = I • LinearMap.range g := by
    rw [Submodule.map_smul'', Submodule.map_top]
  rw [← hm, Ideal.smul_eq_mul, Ideal.mul_top] at hmem
  obtain ⟨a, ha, heq⟩ := hmem
  exact hinj heq ▸ ha

/-- Frobenius is finite for any finite-type integer algebra of positive prime
characteristic. Reducedness is unnecessary for finiteness. -/
theorem finite_frobenius (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    (p : ℕ) [Fact p.Prime] [CharP R p] : (frobenius R p).Finite := by
  let f := frobenius R p
  apply RingHom.IsIntegral.to_finite
  · intro x
    letI := f.toAlgebra
    change IsIntegral R x
    apply IsIntegral.of_pow (n := p) (Fact.out : p.Prime).pos
    exact f.isIntegralElem_map
  · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ R)
    rw [show (frobenius R p).comp (algebraMap ℤ R) = algebraMap ℤ R by
      exact Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- A finite-index topology that separates one fixed power from zero has reduced
inverse limit. The finite quotients themselves may contain nilpotents. -/
theorem reduced_completion_of_power_detection (R : Type) [CommRing R] (p : ℕ) (hp : 1 < p)
    (detect : ∀ I : FinIdeal R, ∃ J : FinIdeal R, J.1 ≤ I.1 ∧
      ∀ x : R, x ^ p ∈ J.1 → x ∈ I.1) : IsReduced (profCompl R) := by
  apply Ideal.isRadical_bot_iff.mp
  apply (Ideal.isRadical_iff_pow_one_lt (I := (⊥ : Ideal (profCompl R))) p hp).mpr
  intro x hx
  change x ^ p = 0 at hx
  change x = 0
  apply Subtype.ext
  funext I
  obtain ⟨J, hJI, hj⟩ := detect I
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val J)
  have hpJ : (x.val J) ^ p = 0 := congrArg (fun y : profCompl R ↦ y.val J) hx
  have hav : a ^ p ∈ J.1 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow, ha, hpJ]
  change x.val I = 0
  rw [← x.property J I hJI, ← ha]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hj a hav)

/-- Frobenius regularity, Artin–Rees, and finite-index ideal powers give power
detection at all cofinite ideals of a finite-type reduced ring in characteristic p. -/
theorem finite_ideal_frobenius_detection (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] (I : FinIdeal R) :
    ∃ J : FinIdeal R, J.1 ≤ I.1 ∧ ∀ x : R, x ^ p ∈ J.1 → x ∈ I.1 := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  letI : Finite (R ⧸ I.1) := I.2
  let f := frobenius R p
  have hi : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    apply IsReduced.eq_zero
    refine ⟨p, ?_⟩
    change f (x - y) = 0
    rw [map_sub, h, sub_self]
  obtain ⟨k, hk⟩ := finite_injection_contracts_power f (finite_frobenius R p) hi I.1
  have hr : I.1 ≤ ((I.1 ^ k).map f).radical := by
    intro a ha
    refine ⟨k * p, ?_⟩
    rw [pow_mul]
    exact Ideal.mem_map_of_mem f (Ideal.pow_mem_pow ha k)
  obtain ⟨u, hu⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)
  let J : FinIdeal R := ⟨I.1 ^ (u + 1), Ideal.finite_quotient_pow (IsNoetherian.noetherian _) _⟩
  refine ⟨J, Ideal.pow_le_self (Nat.succ_ne_zero u), ?_⟩
  intro x hx
  apply hk
  exact hu ((Ideal.pow_le_pow_right (Nat.le_succ u) : I.1 ^ (u + 1) ≤ I.1 ^ u) hx)

theorem reduced_completion_of_charP (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] : IsReduced (profCompl R) :=
  reduced_completion_of_power_detection R p (Fact.out : p.Prime).one_lt
    (finite_ideal_frobenius_detection R p)

/-- Reducedness descends under the exact registered completion isomorphism in
positive characteristic, even if the first ring has several minimal primes. -/
theorem reduced_of_completion_equiv_charP {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsReduced R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (e : profCompl R ≃+* profCompl S) :
    IsReduced S := by
  letI : IsReduced (profCompl R) := reduced_completion_of_charP R p
  exact isReduced_of_injective (e.symm.toRingHom.comp (faithfulCompletionMap S))
    (e.symm.injective.comp (faithfulCompletionMap_injective S))

end ProfiniteDomain.Reducedness

namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

variable {A B : Type} [CommRing A] [CommRing B]

/-- Finitely many finite-index ideals have a common finite-index refinement. -/
theorem finite_ideal_refinement (s : Finset (FinIdeal A)) :
    ∃ K : FinIdeal A, ∀ I ∈ s, K.1 ≤ I.1 := by
  classical
  let F (i : s) : Ideal A := i.val.1
  let (i : s) : Finite (A ⧸ F i) := i.val.2
  let K : FinIdeal A := ⟨⨅ i, F i,
    Finite.of_injective (Ideal.quotientInfToPiQuotient F) (Ideal.quotientInfToPiQuotient_inj F)⟩
  exact ⟨K, fun I hI ↦ iInf_le F ⟨I, hI⟩⟩

/-- A single principal divisibility problem on a registered profinite completion can
be solved simultaneously whenever each finite coordinate admits a solution. -/
theorem dvd_of_dvd_all_coordinates (z : ℤ) (x : profCompl A)
    (localSol : ∀ I : FinIdeal A, (z : A ⧸ I.1) ∣ x.val I) : (z : profCompl A) ∣ x := by
  classical
  have approx (s : Finset (FinIdeal A)) : ∃ a : A, ∀ I ∈ s,
      (z : A ⧸ I.1) * Ideal.Quotient.mk I.1 a = x.val I := by
    obtain ⟨K, hk⟩ := finite_ideal_refinement s
    obtain ⟨v, hv⟩ := localSol K
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective v
    refine ⟨a, ?_⟩
    intro I hi
    have heq : Ideal.Quotient.mk K.1 ((z : A) * a) = x.val K := by
      simpa only [map_mul, map_intCast, ha] using hv.symm
    have h := (congrArg (Ideal.Quotient.factor (hk I hi)) heq).trans (x.property K I (hk I hi))
    change Ideal.Quotient.mk I.1 ((z : A) * a) = x.val I at h
    simpa only [map_mul, map_intCast] using h
  choose a ha using approx
  let β (I : FinIdeal A) := A ⧸ I.1
  let (I : FinIdeal A) : Finite (β I) := I.2
  let g (s : Finset (FinIdeal A)) (I : FinIdeal A) : β I := Ideal.Quotient.mk I.1 (a s)
  obtain ⟨χ, hχ⟩ := Finset.rado_selection g
  have compat (I J : FinIdeal A) (hle : I.1 ≤ J.1) :
      Ideal.Quotient.factor hle (χ I) = χ J := by
    obtain ⟨t, _, ht⟩ := hχ {I, J}
    rw [ht I (by simp), ht J (by simp)]
    rfl
  refine ⟨⟨χ, compat⟩, ?_⟩
  apply Subtype.ext
  funext I
  change x.val I = (z : A ⧸ I.1) * χ I
  obtain ⟨t, hst, ht⟩ := hχ {I}
  rw [ht I (by simp)]
  exact (ha t I (hst (by simp))).symm

/-- Evaluation of a compatible family in any specified finite target ring. -/
def finiteTargetEval [Finite B] (f : A →+* B) : profCompl A →+* B :=
  f.kerLift.comp (readFinite ⟨RingHom.ker f, Finite.of_injective f.kerLift f.kerLift_injective⟩)

theorem finiteTargetEval_of_factor [Finite B] (J : FinIdeal A) (f : A →+* B)
    (g : (A ⧸ J.1) →+* B) (hg : g.comp (Ideal.Quotient.mk J.1) = f) (x : profCompl A) :
    finiteTargetEval f x = g (x.val J) := by
  let K : FinIdeal A := ⟨RingHom.ker f, Finite.of_injective f.kerLift f.kerLift_injective⟩
  have hjk : J.1 ≤ K.1 := by
    intro a ha
    change f a = 0
    rw [← hg, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  change f.kerLift (x.val K) = _
  rw [← x.property J K hjk]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val J)
  rw [← ha]
  change f a = g (Ideal.Quotient.mk J.1 a)
  exact (DFunLike.congr_fun hg a).symm

theorem finiteTargetEval_comp {C : Type} [CommRing C] [Finite B] [Finite C]
    (g : B →+* C) (f : A →+* B) (x : profCompl A) :
    finiteTargetEval (g.comp f) x = g (finiteTargetEval f x) := by
  let K : FinIdeal A := ⟨RingHom.ker f, Finite.of_injective f.kerLift f.kerLift_injective⟩
  apply finiteTargetEval_of_factor K (g.comp f) (g.comp f.kerLift)
  ext a
  rfl

/-- The map on the precise registered inverse limit induced by a ring homomorphism. -/
def mapCompletion (f : A →+* B) : profCompl A →+* profCompl B :=
  ((RingHom.pi fun J : FinIdeal B ↦
    letI : Finite (B ⧸ J.1) := J.2
    finiteTargetEval ((Ideal.Quotient.mk J.1).comp f))).codRestrict (profCompl B) (by
    intro x I J hIJ
    letI : Finite (B ⧸ I.1) := I.2
    letI : Finite (B ⧸ J.1) := J.2
    exact (finiteTargetEval_comp (Ideal.Quotient.factor hIJ) ((Ideal.Quotient.mk I.1).comp f) x).symm)

theorem finiteTargetEval_mapCompletion {C : Type} [CommRing C] [Finite C]
    (f : A →+* B) (g : B →+* C) (x : profCompl A) :
    finiteTargetEval g (mapCompletion f x) = finiteTargetEval (g.comp f) x := by
  let K : FinIdeal B := ⟨RingHom.ker g, Finite.of_injective g.kerLift g.kerLift_injective⟩
  letI : Finite (B ⧸ K.1) := K.2
  change g.kerLift (finiteTargetEval ((Ideal.Quotient.mk K.1).comp f) x) = _
  exact (finiteTargetEval_comp g.kerLift ((Ideal.Quotient.mk K.1).comp f) x).symm

theorem intCast_zero_in_completion (z : ℤ) (h : (z : A) = 0) :
    (z : profCompl A) = 0 := by
  apply Subtype.ext
  funext I
  change (z : A ⧸ I.1) = 0
  simpa only [map_intCast, map_zero] using congrArg (Ideal.Quotient.mk I.1) h

/-- For an integer-generated ideal, the kernel on registered completions is precisely
the ideal generated by the same integer in the completed ring. -/
theorem ker_mapCompletion_quotient_int (A : Type) [CommRing A] (z : ℤ) :
    RingHom.ker (mapCompletion (Ideal.Quotient.mk (Ideal.span {(z : A)}))) =
      Ideal.span {(z : profCompl A)} := by
  let q := Ideal.Quotient.mk (Ideal.span {(z : A)})
  apply le_antisymm
  · intro x hx
    apply Ideal.mem_span_singleton.mpr
    apply dvd_of_dvd_all_coordinates
    intro I
    letI : Finite (A ⧸ I.1) := I.2
    let H : Ideal (A ⧸ I.1) := Ideal.span {(z : A ⧸ I.1)}
    let b := Ideal.Quotient.mk H
    letI : Finite ((A ⧸ I.1) ⧸ H) := Finite.of_surjective b Ideal.Quotient.mk_surjective
    let u := b.comp (Ideal.Quotient.mk I.1)
    have hu : Ideal.span {(z : A)} ≤ RingHom.ker u := by
      apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      change b ((Ideal.Quotient.mk I.1) (z : A)) = 0
      rw [map_intCast]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    let t := Ideal.Quotient.lift (Ideal.span {(z : A)}) u (fun a ha ↦ hu ha)
    have hz : finiteTargetEval u x = 0 := by
      have eqf : t.comp q = u := by ext a; rfl
      rw [← eqf, ← finiteTargetEval_mapCompletion, show mapCompletion q x = 0 from hx, map_zero]
    have heval := finiteTargetEval_of_factor I u b rfl x
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (heval.symm.trans hz))
  · apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change (mapCompletion q) (z : profCompl A) = 0
    rw [map_intCast]
    apply intCast_zero_in_completion
    have hq : q (z : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    simpa only [map_intCast] using hq

/-- Reducedness of the completed finite-type special fiber implies reducedness
of the same fiber of the completion, without needing a comparison of local rings. -/
theorem reduced_completion_mod_int_of_reduced_fiber_completion (A : Type) [CommRing A]
    (z : ℤ) [IsReduced (profCompl (A ⧸ Ideal.span {(z : A)}))] :
    IsReduced ((profCompl A) ⧸ Ideal.span {(z : profCompl A)}) := by
  rw [← ker_mapCompletion_quotient_int A z]
  let f := mapCompletion (Ideal.Quotient.mk (Ideal.span {(z : A)}))
  exact isReduced_of_injective f.kerLift f.kerLift_injective

end ProfiniteDomain.Reducedness

namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomainResearch

theorem mapCompletion_diagonal {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : A) :
    mapCompletion f (toCompletion A a) = toCompletion B (f a) := by
  apply Subtype.ext
  funext J
  rfl

/-- A finite-type algebra's diagonal embedding reflects divisibility by any integer. -/
theorem diagonal_dvd_int_iff (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (z : ℤ) (a : A) : (z : profCompl A) ∣ toCompletion A a ↔ (z : A) ∣ a := by
  let I := Ideal.span {(z : A)}
  let q := Ideal.Quotient.mk I
  constructor
  · intro h
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply @toCompletion_injective_of_finiteType (A ⧸ I) _
      (Algebra.FiniteType.of_surjective q.toIntAlgHom Ideal.Quotient.mk_surjective)
    change toCompletion (A ⧸ I) (q a) = toCompletion (A ⧸ I) 0
    rw [map_zero, ← mapCompletion_diagonal q]
    have hker : toCompletion A a ∈ RingHom.ker (mapCompletion q) := by
      rw [ker_mapCompletion_quotient_int]
      exact Ideal.mem_span_singleton.mpr h
    exact hker
  · rintro ⟨b, hb⟩
    refine ⟨toCompletion A b, ?_⟩
    rw [hb, map_mul, map_intCast]

/-- Reducedness of the principal quotient of the completion descends to the
corresponding principal quotient of the original finite-type integer algebra. -/
theorem reduced_mod_int_of_reduced_completion_mod_int (A : Type) [CommRing A]
    [Algebra.FiniteType ℤ A] (z : ℤ) [IsReduced ((profCompl A) ⧸ Ideal.span {(z : profCompl A)})] :
    IsReduced (A ⧸ Ideal.span {(z : A)}) := by
  let I := Ideal.span {(z : A)}
  let J := Ideal.span {(z : profCompl A)}
  let f := (Ideal.Quotient.mk J).comp (toCompletion A)
  have ker : RingHom.ker f = I := by
    ext a
    change Ideal.Quotient.mk J (toCompletion A a) = 0 ↔ a ∈ Ideal.span {(z : A)}
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    exact diagonal_dvd_int_iff A z a
  change IsReduced (A ⧸ I)
  rw [← ker]
  exact isReduced_of_injective f.kerLift f.kerLift_injective

/-- For every rational prime, reducedness of the special fiber of a finite-type
integer algebra passes through an abstract isomorphism of the registered completions. -/
theorem reduced_special_fiber_of_equiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S)
    (p : ℕ) [Fact p.Prime] [IsReduced (R ⧸ Ideal.span {(p : R)})] :
    IsReduced (S ⧸ Ideal.span {(p : S)}) := by
  let I := Ideal.span {(p : R)}
  let CR := profCompl R
  let CS := profCompl S
  let J := Ideal.span {(p : CR)}
  let K := Ideal.span {(p : CS)}
  have hp0 : (p : R ⧸ I) = 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (p : R))
    simpa only [map_natCast] using h
  have hcompl : IsReduced (profCompl (R ⧸ I)) := by
    cases subsingleton_or_nontrivial (R ⧸ I) with
    | inl h =>
      letI : Subsingleton (R ⧸ I) := h
      constructor
      intro x _
      apply Subtype.ext
      funext J
      exact Subsingleton.elim _ _
    | inr h =>
      letI : Nontrivial (R ⧸ I) := h
      letI : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp0
      exact @reduced_completion_of_charP (R ⧸ I) _
        (Algebra.FiniteType.of_surjective (Ideal.Quotient.mk I).toIntAlgHom Ideal.Quotient.mk_surjective)
        inferInstance p inferInstance inferInstance
  have span_cast (T : Type) [CommRing T] :
      Ideal.span {((p : ℤ) : T)} = Ideal.span {(p : T)} :=
    congrArg (fun a : T ↦ Ideal.span {a}) (Int.cast_natCast p)
  letI : IsReduced (CR ⧸ J) := by
    have h : IsReduced (profCompl (R ⧸ Ideal.span {((p : ℤ) : R)})) :=
      (span_cast R).symm ▸ hcompl
    letI := h
    exact (congrArg (fun L : Ideal CR ↦ IsReduced (CR ⧸ L)) (span_cast CR)).mp
      (reduced_completion_mod_int_of_reduced_fiber_completion R (p : ℤ))
  let equiv : CR ⧸ J ≃+* CS ⧸ K :=
    Ideal.quotientEquiv J K e (by simp only [J, K, Ideal.map_span, Set.image_singleton, map_natCast])
  letI : IsReduced (CS ⧸ K) := isReduced_of_injective equiv.symm equiv.symm.injective
  have h : IsReduced ((profCompl S) ⧸ Ideal.span {((p : ℤ) : profCompl S)}) :=
    (span_cast CS).symm ▸ (inferInstance : IsReduced (CS ⧸ K))
  letI := h
  exact (congrArg (fun L : Ideal S ↦ IsReduced (S ⧸ L)) (span_cast S)).mp
    (reduced_mod_int_of_reduced_completion_mod_int S (p : ℤ))

end ProfiniteDomain.Reducedness

namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229

/-- When multiplication by p is regular and the p-fiber is reduced, every nilpotent
is p times another nilpotent. -/
theorem nilradical_le_integer_smul (A : Type) [CommRing A] (p : ℕ)
    (reg : Function.Injective (fun x : A ↦ (p : A) * x))
    [IsReduced (A ⧸ Ideal.span {(p : A)})] :
    nilradical A ≤ Ideal.span {(p : A)} • nilradical A := by
  intro x hx
  have hn := mem_nilradical.mp hx
  let q := Ideal.Quotient.mk (Ideal.span {(p : A)})
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hn.map q).eq_zero)
  have powreg (n : ℕ) : Function.Injective (fun a : A ↦ (p : A) ^ n * a) := by
    induction n with
    | zero => intro a b h; simpa only [pow_zero, one_mul] using h
    | succ n ih =>
      intro a b h
      exact ih (reg (by simpa only [pow_succ', mul_assoc] using h))
  obtain ⟨n, he⟩ := hn
  have hy0 : y ^ n = 0 := powreg n (by simpa only [hy, mul_pow, mul_zero] using he)
  rw [hy]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) (mem_nilradical.mpr ⟨n, hy0⟩)

/-- Over a finite-type integer algebra without additive integer torsion, a reduced
fiber at every prime outside one fixed integer suffices for reducedness of the ring.
The annihilator of the nilradical and Nakayama's determinant trick avoid any assertion
about formal fibers or the formal completion at an exceptional prime. -/
theorem reduced_of_good_special_fibers (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (reg : ∀ n : ℕ, n ≠ 0 → Function.Injective (fun x : A ↦ (n : A) * x))
    (d : ℕ) (hd : d ≠ 0)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ d → IsReduced (A ⧸ Ideal.span {(p : A)})) :
    IsReduced A := by
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  letI : IsJacobsonRing ℤ := ProfiniteDomain.Arithmetic.int_isJacobsonRing
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℤ)
  let N := nilradical A
  have jac : (d : A) ∈ N.annihilator.jacobson := by
    apply Ideal.mem_sInf.mpr
    rintro J ⟨hann, hmax⟩
    by_contra hbad
    let m : MaximalSpectrum A := ⟨J, hmax⟩
    letI := Ideal.Quotient.field m.1
    letI : Finite (A ⧸ m.1) := ProfiniteDomain.Arithmetic.finite_closed_residue A m
    let p := ringChar (A ⧸ m.1)
    have hp : p.Prime := CharP.prime_ringChar (A ⧸ m.1)
    have hpJ : (p : A) ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [map_natCast] using (CharP.cast_eq_zero (A ⧸ m.1) p)
    have hpd : ¬ p ∣ d := by
      rintro ⟨b, hb⟩
      apply hbad
      rw [hb, Nat.cast_mul]
      exact J.mul_mem_right _ hpJ
    letI : IsReduced (A ⧸ Ideal.span {(p : A)}) := good p hp hpd
    let I : Ideal A := Ideal.span {(p : A)}
    have hN : N ≤ I • N := nilradical_le_integer_smul A p (reg p hp.ne_zero)
    obtain ⟨r, hr, hmul⟩ :=
      Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I N (IsNoetherian.noetherian _) hN
    have hij : I ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpJ)
    have hrJ : r ∈ J := hij hr
    have ha : 1 - r ∈ N.annihilator := by
      apply Submodule.mem_annihilator.mpr
      intro x hx
      rw [sub_smul, one_smul, hmul x hx, sub_self]
    have h1 : (1 : A) ∈ J := by simpa only [sub_add_cancel] using J.add_mem (hann ha) hrJ
    exact hmax.ne_top ((Ideal.eq_top_iff_one J).mpr h1)
  rw [← Ideal.radical_eq_jacobson] at jac
  obtain ⟨k, hk⟩ := jac
  constructor
  intro x hx
  have h := Submodule.mem_annihilator.mp hk x (mem_nilradical.mpr hx)
  have hx0 : ((d ^ k : ℕ) : A) * x = 0 := by simpa only [Nat.cast_pow, smul_eq_mul] using h
  exact reg (d ^ k) (pow_ne_zero _ hd) (by simpa only [mul_zero] using hx0)

/-- Characteristic-zero reducedness descent is reduced to a good-fiber statement
on the source alone. Every subsequent descent step is expressed for the registered
profinite completion. -/
theorem reduced_of_source_good_fibers {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R] [CharZero R]
    (e : profCompl R ≃+* profCompl S) (d : ℕ) (hd : d ≠ 0)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ d → IsReduced (R ⧸ Ideal.span {(p : R)})) :
    IsReduced S := by
  refine reduced_of_good_special_fibers S ?_ d hd ?_
  · intro n hn
    simpa only [Int.cast_natCast] using
      (charZero_int_mul_injective e (n : ℤ) (Int.natCast_ne_zero.mpr hn))
  · intro p hp hpd
    letI : Fact p.Prime := ⟨hp⟩
    letI : IsReduced (R ⧸ Ideal.span {(p : R)}) := good p hp hpd
    exact reduced_special_fiber_of_equiv e p

end ProfiniteDomain.Reducedness

namespace ProfiniteDomain.Reducedness

/-- The ideal of elements killed by some nonzero rational integer. -/
def integerTorsion (A : Type*) [CommRing A] : Ideal A where
  carrier := {x | ∃ n : ℕ, n ≠ 0 ∧ (n : A) * x = 0}
  zero_mem' := ⟨1, one_ne_zero, mul_zero _⟩
  add_mem' := by
    rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
    refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
    calc
      ((m * n : ℕ) : A) * (a + b) = (n : A) * ((m : A) * a) + (m : A) * ((n : A) * b) := by
        rw [Nat.cast_mul]
        ring
      _ = 0 := by rw [ha, hb, mul_zero, mul_zero, zero_add]
  smul_mem' := by
    rintro a b ⟨n, hn, hb⟩
    refine ⟨n, hn, ?_⟩
    change (n : A) * (a * b) = 0
    rw [mul_left_comm, hb, mul_zero]

/-- A Noetherian ring has bounded additive integer torsion, even when its
underlying abelian group is infinitely generated. -/
theorem integer_torsion_bounded (A : Type*) [CommRing A] [IsNoetherianRing A] :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ integerTorsion A, (N : A) * x = 0 := by
  classical
  let T := integerTorsion A
  have finite_bound (s : Finset A) (h : ∀ x ∈ s, x ∈ T) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ s, (N : A) * x = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | @insert a s hs ih =>
      obtain ⟨m, hm, ham⟩ := h a (Finset.mem_insert_self _ _)
      obtain ⟨n, hn, hall⟩ := ih (fun x hx ↦ h x (Finset.mem_insert_of_mem hx))
      refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [Nat.cast_mul, mul_comm (m : A) n, mul_assoc, ham, mul_zero]
      · rw [Nat.cast_mul, mul_assoc, hall x hx, mul_zero]
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian T
  have hmem : ∀ x ∈ s, x ∈ T := fun x hx ↦ hs ▸ Submodule.subset_span hx
  obtain ⟨N, hN, hn⟩ := finite_bound s hmem
  refine ⟨N, hN, ?_⟩
  intro x hx
  change x ∈ T at hx
  rw [← hs] at hx
  induction hx using Submodule.span_induction with
  | mem a ha => exact hn a ha
  | zero => exact mul_zero _
  | add a b ha hb ha' hb' => rw [mul_add, ha', hb', zero_add]
  | smul a b hb hb' =>
    change (N : A) * (a * b) = 0
    rw [mul_left_comm, hb', mul_zero]

/-- At all but finitely many rational primes, integer multiplication acts regularly
on an arbitrary Noetherian ring. -/
theorem integer_regular_away (A : Type*) [CommRing A] [IsNoetherianRing A] :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      Function.Injective (fun x : A ↦ (p : A) * x) := by
  obtain ⟨N, hN, hann⟩ := integer_torsion_bounded A
  refine ⟨N, hN, ?_⟩
  intro p hp hpd a b hab
  let x := a - b
  change (p : A) * a = (p : A) * b at hab
  have hp0 : (p : A) * x = 0 := by
    change (p : A) * (a - b) = 0
    rw [mul_sub, hab, sub_self]
  have hN0 := hann x ⟨p, hp.ne_zero, hp0⟩
  have hg : p.gcd N = 1 := (hp.coprime_iff_not_dvd.mpr hpd).gcd_eq_one
  have hz := Nat.gcd_eq_gcd_ab p N
  rw [hg, Nat.cast_one] at hz
  have he : (1 : A) = (p : A) * (p.gcdA N : ℤ) + (N : A) * (p.gcdB N : ℤ) := by
    simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      congrArg (fun i : ℤ ↦ (i : A)) hz
  apply sub_eq_zero.mp
  change x = 0
  calc
    x = (1 : A) * x := (one_mul _).symm
    _ = ((p : A) * (p.gcdA N : ℤ) + (N : A) * (p.gcdB N : ℤ)) * x := by rw [← he]
    _ = (p.gcdA N : ℤ) * ((p : A) * x) + (p.gcdB N : ℤ) * ((N : A) * x) := by ring
    _ = 0 := by rw [hp0, hN0, mul_zero, mul_zero, zero_add]

/-- The reduction of a regular element stays regular outside a finite set of
rational primes. Apply the preceding torsion bound to the quotient by that element. -/
theorem regular_element_spreads (A : Type*) [CommRing A] [IsNoetherianRing A]
    (h : A) (reg : Function.Injective (fun x : A ↦ h * x)) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      Function.Injective (fun x : A ⧸ Ideal.span {(p : A)} ↦ Ideal.Quotient.mk _ h * x) := by
  let J := Ideal.span {h}
  let q := Ideal.Quotient.mk J
  obtain ⟨N, hN, hgood⟩ := integer_regular_away (A ⧸ J)
  refine ⟨N, hN, ?_⟩
  intro p hp hpd a b hab
  let I := Ideal.span {(p : A)}
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  change Ideal.Quotient.mk I h * Ideal.Quotient.mk I x =
    Ideal.Quotient.mk I h * Ideal.Quotient.mk I y at hab
  have hm : h * (x - y) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_sub, mul_sub, hab, sub_self]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hm
  have ht0 : q t = 0 := by
    apply hgood p hp hpd
    have hq : q h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have he := congrArg q ht
    simpa only [map_mul, map_natCast, hq, zero_mul, mul_zero] using he.symm
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht0)
  have hxy : x - y = (p : A) * v := by
    apply reg
    change h * (x - y) = h * ((p : A) * v)
    rw [ht, hv, mul_left_comm]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨v, hxy⟩)

end ProfiniteDomain.Reducedness

namespace ProfiniteDomain.Reducedness

/-- Frobenius-root detection at an arbitrary ideal of a reduced finite-type
integer algebra of prime characteristic. No finite-index condition is needed here. -/
theorem frobenius_root_bound (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] (I : Ideal R) :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ a : R, a ^ p ∈ I ^ k → a ∈ I := by
  letI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let f := frobenius R p
  have hi : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    apply IsReduced.eq_zero
    refine ⟨p, ?_⟩
    change f (x - y) = 0
    rw [map_sub, h, sub_self]
  obtain ⟨k, hk⟩ := finite_injection_contracts_power f (finite_frobenius R p) hi I
  have hr : I ≤ ((I ^ k).map f).radical := by
    intro a ha
    refine ⟨k * p, ?_⟩
    rw [pow_mul]
    exact Ideal.mem_map_of_mem f (Ideal.pow_mem_pow ha k)
  obtain ⟨u, hu⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)
  refine ⟨u + 1, Nat.succ_ne_zero _, fun a ha ↦ hk ?_⟩
  exact hu ((Ideal.pow_le_pow_right (Nat.le_succ u) : I ^ (u + 1) ≤ I ^ u) ha)

/-- A formally smooth quotient of an F-finite reduced algebra is reduced in
characteristic p. Lift the identity through a high nilpotent thickening and use
Frobenius-root detection in the presenting algebra. -/
theorem reduced_of_formallySmooth_presentation {K P A : Type}
    [CommRing K] [CommRing P] [CommRing A] [Algebra K P] [Algebra K A]
    [Algebra.FormallySmooth K A] [Algebra.FiniteType ℤ P] [IsReduced P]
    (p : ℕ) [Fact p.Prime] [CharP P p]
    (f : P →ₐ[K] A) (surj : Function.Surjective f) : IsReduced A := by
  let I := RingHom.ker (f : P →+* A)
  obtain ⟨k, hk, root⟩ := frobenius_root_bound P p I
  have hle : I ^ k ≤ I := Ideal.pow_le_self hk
  let J := I ^ k
  let g := Ideal.Quotient.liftₐ J f (fun x hx ↦ hle hx)
  have gsurj : Function.Surjective g := by
    intro a
    obtain ⟨b, hb⟩ := surj a
    exact ⟨Ideal.Quotient.mk J b, hb⟩
  have hker : RingHom.ker (g : P ⧸ J →+* A) = I.map (Ideal.Quotient.mk J) :=
    Ideal.ker_quotient_lift (I := J) (f : P →+* A) hle
  have nil : IsNilpotent (RingHom.ker (g : P ⧸ J →+* A)) := by
    refine ⟨k, ?_⟩
    rw [hker, ← Ideal.map_pow]
    exact (Ideal.map_eq_bot_iff_le_ker _).mpr (by rw [Ideal.mk_ker])
  let L := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K A) g gsurj nil
  apply Ideal.isRadical_bot_iff.mp
  apply (Ideal.isRadical_iff_pow_one_lt (I := (⊥ : Ideal A)) p (Fact.out : p.Prime).one_lt).mpr
  intro a ha
  change a ^ p = 0 at ha
  change a = 0
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (L a)
  have hbp : b ^ p ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow, hb, ← map_pow, ha, map_zero]
  have hba : f b = a := by
    change g (Ideal.Quotient.mk J b) = a
    rw [hb]
    exact Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K A) g gsurj nil a
  exact hba.symm.trans (root b hbp)

/-- Every smooth algebra over the prime field is reduced. -/
theorem reduced_of_smooth_prime_field (p : ℕ) [Fact p.Prime] (A : Type)
    [CommRing A] [Algebra (ZMod p) A] [Algebra.Smooth (ZMod p) A] : IsReduced A := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType (ZMod p) A)
  let P := MvPolynomial (Fin n) (ZMod p)
  have ft : Algebra.FiniteType ℤ P :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℤ (ZMod p))
      (inferInstance : Algebra.FiniteType (ZMod p) P)
  letI : @Algebra.FiniteType ℤ P _ _ (Ring.toIntAlgebra P) :=
    (congrArg (fun b : Algebra ℤ P ↦ @Algebra.FiniteType ℤ P _ _ b)
      (Subsingleton.elim (inferInstance : Algebra ℤ P) (Ring.toIntAlgebra P))).mp ft
  exact reduced_of_formallySmooth_presentation p f hf

end ProfiniteDomain.Reducedness

namespace ProfiniteDomain.Reducedness

open scoped TensorProduct

/-- The special fiber of a smooth integer algebra at a rational prime is reduced. -/
theorem reduced_mod_prime_of_smooth_int (A : Type) [CommRing A] [Algebra.Smooth ℤ A]
    (p : ℕ) [Fact p.Prime] : IsReduced (A ⧸ Ideal.span {(p : A)}) := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  let e : (ℤ ⧸ I) ≃ₐ[ℤ] ZMod p :=
    { __ := Int.quotientSpanNatEquivZMod p
      commutes' := fun x ↦ by simp }
  let T := (ZMod p) ⊗[ℤ] A
  letI : IsReduced T := reduced_of_smooth_prime_field p T
  let eqv := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).toRingEquiv.trans
    (Algebra.TensorProduct.congr e (AlgEquiv.refl : A ≃ₐ[ℤ] A)).toRingEquiv
  have hI : I.map (algebraMap ℤ A) = Ideal.span {(p : A)} := by simp [I, Ideal.map_span]
  rw [← hI]
  exact isReduced_of_injective eqv eqv.injective

/-- If h remains regular on the fiber A/p, then A/p embeds into the fiber of
the principal open A[1/h]. This proof clears a single denominator in the domain A. -/
theorem reduced_mod_prime_of_regular_away (A : Type) [CommRing A] [IsDomain A]
    (h : A) (h0 : h ≠ 0) (p : ℕ)
    (hreg : Function.Injective (fun x : A ⧸ Ideal.span {(p : A)} ↦ Ideal.Quotient.mk _ h * x))
    [IsReduced (Localization.Away h ⧸ Ideal.span {(p : Localization.Away h)})] :
    IsReduced (A ⧸ Ideal.span {(p : A)}) := by
  let B := Localization.Away h
  let g := algebraMap A B
  let I := Ideal.span {(p : A)}
  let q := Ideal.Quotient.mk I
  let J := Ideal.span {(p : B)}
  let f := (Ideal.Quotient.mk J).comp g
  have hginj : Function.Injective g :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  have ker : RingHom.ker f = I := by
    ext a
    constructor
    · intro ha
      change Ideal.Quotient.mk J (g a) = 0 at ha
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
      obtain ⟨k, b, hb⟩ := IsLocalization.Away.surj h t
      have hab : a * h ^ k = (p : A) * b := by
        apply hginj
        rw [map_mul, map_pow, ht, mul_assoc, hb, map_mul, map_natCast]
      have hq : q (p : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      have hq0 : q h ^ k * q a = 0 := by
        have he := congrArg q hab
        rwa [map_mul, map_pow, map_mul, hq, zero_mul, mul_comm] at he
      have powreg (n : ℕ) : Function.Injective (fun x : A ⧸ I ↦ q h ^ n * x) := by
        induction n with
        | zero => intro x y hh; simpa only [pow_zero, one_mul] using hh
        | succ n ih =>
          intro x y hh
          exact ih (hreg (by simpa only [pow_succ', mul_assoc] using hh))
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact powreg k (by simpa only [mul_zero] using hq0)
    · intro ha
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
      change Ideal.Quotient.mk J (g a) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_span_singleton.mpr
      exact ⟨g b, by rw [hb, map_mul, map_natCast]⟩
  change IsReduced (A ⧸ I)
  rw [← ker]
  exact isReduced_of_injective f.kerLift f.kerLift_injective

/-- A nonempty smooth principal open in a finite-type integer domain gives
reduced special fibers at all rational primes outside one integer. -/
theorem good_fibers_of_smooth_principal_open (A : Type) [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] (h : A) (h0 : h ≠ 0) [hs : Algebra.Smooth ℤ (Localization.Away h)] :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → IsReduced (A ⧸ Ideal.span {(p : A)}) := by
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  obtain ⟨N, hN, hgood⟩ := regular_element_spreads A h (fun _ _ hh ↦ mul_left_cancel₀ h0 hh)
  refine ⟨N, hN, ?_⟩
  intro p hp hpd
  letI : Fact p.Prime := ⟨hp⟩
  let B := Localization.Away h
  have canon : @Algebra.Smooth ℤ _ B _ (Ring.toIntAlgebra B) :=
    (congrArg (fun a : Algebra ℤ B ↦ @Algebra.Smooth ℤ _ B _ a)
      (Subsingleton.elim (inferInstance : Algebra ℤ B) (Ring.toIntAlgebra B))).mp hs
  letI := @reduced_mod_prime_of_smooth_int B _ canon p inferInstance
  exact reduced_mod_prime_of_regular_away A h h0 p (hgood p hp hpd)

end ProfiniteDomain.Reducedness

namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229

/-- Under the hypotheses of the registered domain-transfer problem, the second
ring is reduced in every characteristic. -/
theorem reduced_of_exact_completion_equiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R]
    (e : profCompl R ≃+* profCompl S) : IsReduced S := by
  rcases CharP.exists' R with hchar | ⟨p, hprime, hchar⟩
  · letI : CharZero R := hchar
    obtain ⟨h, h0, hs⟩ := ProfiniteDomain.GenericSmoothOpen.exists_nonzero_smooth_open R
    letI : Algebra.Smooth ℤ (Localization.Away h) := hs
    obtain ⟨N, hN, hgood⟩ := good_fibers_of_smooth_principal_open R h h0
    exact reduced_of_source_good_fibers e N hN hgood
  · letI : Fact p.Prime := hprime
    letI : CharP R p := hchar
    exact reduced_of_completion_equiv_charP p e

end ProfiniteDomain.Reducedness

namespace ProfiniteDomain.TwoComponentMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition ProfiniteDomain.Components
open ProfiniteDomain.ArithmeticCoefficientFibers ProfiniteDomain.RealPointMass
open Filter Topology

/-- Integer algebra structures are unique; finite generation can be transported to
the canonical structure used in a theorem quantified over arbitrary rings. -/
theorem canonical_int_finiteType (A : Type) [CommRing A] (u : Algebra ℤ A)
    (h : @Algebra.FiniteType ℤ A _ _ u) :
    @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra A) :=
  (Subsingleton.elim u (Ring.toIntAlgebra A)) ▸ h

/-- A quotient of a finite-type integer algebra is finite type for its unique
integer algebra structure, including localized models with multiple instances. -/
theorem quotient_int_finiteType (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (I : Ideal A) (u : Algebra ℤ (A ⧸ I)) : @Algebra.FiniteType ℤ (A ⧸ I) _ _ u := by
  let v : Algebra ℤ (A ⧸ I) := Ring.toIntAlgebra (A ⧸ I)
  have h : @Algebra.FiniteType ℤ (A ⧸ I) _ _ v :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mk I).toIntAlgHom Ideal.Quotient.mk_surjective
  exact (Subsingleton.elim v u) ▸ h

end ProfiniteDomain.TwoComponentMass

namespace ProfiniteDomain.Spreading

noncomputable def iteratedIntegerOpenEquiv (A : Type) [CommRing A] (z w : ℤ) :
    Localization.Away ((z * w : ℤ) : A) ≃+*
      Localization.Away (w : Localization.Away (z : A)) := by
  let B := Localization.Away (z : A)
  let C := Localization.Away (w : B)
  letI : IsLocalization.Away (algebraMap A B (w : A)) C := by
    rw [map_intCast]
    infer_instance
  letI : IsLocalization.Away ((z * w : ℤ) : A) C := by
    rw [Int.cast_mul]
    exact IsLocalization.Away.mul' B C (z : A) (w : A)
  exact (IsLocalization.algEquiv (Submonoid.powers ((z * w : ℤ) : A)) _ C).toRingEquiv

end ProfiniteDomain.Spreading

namespace ProfiniteDomain.TwoComponentMass

open ProfiniteDomain.Decomposition ProfiniteDomain.RealPointMass
open ProfiniteDomain.ArithmeticCoefficientFibers ProfiniteDomain.FiniteProductMass
open OMA.S_mo_361229 Filter Topology

/-- Closed-point mass at every exponent is preserved by an abstract ring equivalence. -/
theorem normalizedMass_congr {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) (d : ℕ) :
    normalizedMass A d = normalizedMass B d := by
  funext t
  change tsum (pointWeight A d t) / _ = tsum (pointWeight B d t) / _
  congr 1
  calc
    _ = ∑' m : MaximalSpectrum A, pointWeight B d t (closedEquiv e m) := by
      apply tsum_congr
      intro m
      unfold pointWeight
      rw [Nat.card_congr (Ideal.quotientEquiv m.asIdeal (closedEquiv e m).asIdeal e rfl).toEquiv]
    _ = _ := (closedEquiv e).tsum_eq (pointWeight B d t)

private theorem summable_quotient (A : Type) [CommRing A] (Q : Ideal A) (d : ℕ) (t : ℝ)
    (hs : Summable (pointWeight A d t)) : Summable (pointWeight (A ⧸ Q) d t) := by
  let j := fun m : MaximalSpectrum (A ⧸ Q) => (quotientClosedPointsEquiv A Q m).1
  have hj : Function.Injective j := Subtype.val_injective.comp (quotientClosedPointsEquiv A Q).injective
  apply (hs.comp_injective hj).congr
  intro m
  change (Nat.card (A ⧸ (j m).asIdeal) : ℝ) ^ _ = _
  rw [Nat.card_congr (quotientPointResidue A Q m).toEquiv]
  rfl

/-- On the positive series the weight of any principal open is bounded by
the weight of the original ring, including opens in an already punctured
component. -/
theorem open_weight_le (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (a : A) (d : ℕ) (t : ℝ) (hs : Summable (pointWeight A d t)) :
    Summable (pointWeight (Localization.Away a) d t) ∧
      tsum (pointWeight (Localization.Away a) d t) ≤ tsum (pointWeight A d t) := by
  let u := closedPointsLocalizedEquiv A a
  let j := fun m : MaximalSpectrum (Localization.Away a) => (u m).1
  have hj : Function.Injective j := Subtype.val_injective.comp u.injective
  have hw (m : MaximalSpectrum (Localization.Away a)) :
      (pointWeight A d t ∘ j) m = pointWeight (Localization.Away a) d t m := by
    change (Nat.card (A ⧸ (j m).asIdeal) : ℝ) ^ _ = _
    rw [Nat.card_congr (localizedResidueEquiv A a m).toEquiv]
    rfl
  refine ⟨(hs.comp_injective hj).congr hw, ?_⟩
  exact (tsum_congr hw).symm.le.trans (tsum_comp_le_tsum_of_inj hs
    (fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _) hj)

/-- The two disjoint components may independently discard additional closed
subsets before their order-one estimates are applied. -/
theorem domain_of_component_subopen_masses (A : Type) [CommRing A] [Nontrivial A]
    [Algebra.FiniteType ℤ A] [IsReduced A] (d : ℕ)
    (hA : Tendsto (normalizedMass A d) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hclosed : ∀ P : minimalPrimes A, ∃ b : A ⧸ P.1,
      Tendsto (normalizedMass (Localization.Away b) d) (𝓝[>] 0) (𝓝 1))
    (hopen : ∀ (Q : minimalPrimes A) (a : A), a ∉ Q.1 →
      ∃ c : Localization.Away (Ideal.Quotient.mk Q.1 a),
        Tendsto (normalizedMass (Localization.Away c) d) (𝓝[>] 0) (𝓝 1)) :
    IsDomain A := by
  classical
  obtain ⟨Q⟩ := Ideal.nonempty_minimalPrimes (show (⊥ : Ideal A) ≠ ⊤ from bot_ne_top)
  apply (isDomain_iff_reduced_one_component A).2
  refine ⟨inferInstance, Nat.card_eq_one_iff_exists.mpr ⟨Q, fun P => ?_⟩⟩
  by_contra hPQ
  have hn : ¬ P.1 ≤ Q.1 := fun hle => hPQ (Subtype.ext
    (le_antisymm hle (Q.property.2 ⟨P.property.1.1, bot_le⟩ hle)))
  obtain ⟨a, haP, haQ⟩ : ∃ a : A, a ∈ P.1 ∧ a ∉ Q.1 := by
    by_contra! h
    exact hn fun a ha => h a ha
  let B := A ⧸ P.1
  let E := A ⧸ Q.1
  let x := Ideal.Quotient.mk Q.1 a
  let C := Localization.Away x
  letI ftB : Algebra.FiniteType ℤ B := quotient_int_finiteType A P.1 _
  letI : @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) := canonical_int_finiteType B _ ftB
  letI ftE : Algebra.FiniteType ℤ E := quotient_int_finiteType A Q.1 _
  letI : @Algebra.FiniteType ℤ E _ _ (Ring.toIntAlgebra E) := canonical_int_finiteType E _ ftE
  letI ftC : Algebra.FiniteType ℤ C := Algebra.FiniteType.trans (S := E) inferInstance inferInstance
  letI : @Algebra.FiniteType ℤ C _ _ (Ring.toIntAlgebra C) := canonical_int_finiteType C _ ftC
  obtain ⟨b, hb⟩ := hclosed P
  obtain ⟨c, hc⟩ := hopen Q a haQ
  have hpos := (hb.add hc).eventually (eventually_gt_nhds (show (3 : ℝ) / 2 < 1 + 1 by norm_num))
  have hsmall := hA.eventually (eventually_lt_nhds (show (1 : ℝ) < 3 / 2 by norm_num))
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      normalizedMass (Localization.Away b) d t + normalizedMass (Localization.Away c) d t ≤
        normalizedMass A d t := by
    filter_upwards [eventually_summable_of_positive_mass A d zero_lt_one hA, self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with t hs h0 h1
    have hlog : 0 ≤ Real.log (1 / t) := Real.log_nonneg ((one_le_div (show 0 < t from h0)).mpr h1.le)
    have hB := summable_quotient A P.1 d t hs
    have hC := (open_weight_le E x d t (summable_quotient A Q.1 d t hs)).1
    change tsum (pointWeight _ d t) / _ + tsum (pointWeight _ d t) / _ ≤ tsum (pointWeight _ d t) / _
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hlog
    exact (add_le_add (open_weight_le B b d t hB).2 (open_weight_le C c d t hC).2).trans
      (two_component_sum_le A P.1 Q.1 a haP d t hs)
  obtain ⟨t, hlarge, ht, hcomparison⟩ := (hpos.and (hsmall.and hbound)).exists
  exact (not_lt_of_ge hcomparison) (ht.trans hlarge)

/-- Closed points of D(zw) have the same local dimensions as their
contractions to D(z). -/
theorem uniform_stalk_on_smaller_open (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    (z w : ℤ) (D : WithBot ℕ∞)
    (h : ∀ m : MaximalSpectrum (Localization.Away (z : R)), ringKrullDim (Stalk m) = D)
    (r : MaximalSpectrum (Localization.Away ((z * w : ℤ) : R))) : ringKrullDim (Stalk r) = D := by
  let u := closedPointsLocalizedEquiv R (z : R)
  let v := closedPointsLocalizedEquiv R ((z * w : ℤ) : R)
  have hz : (z : R) ∉ (v r).1.asIdeal := by
    intro hs
    apply (v r).2
    simpa only [Int.cast_mul] using (v r).1.asIdeal.mul_mem_right (w : R) hs
  let m := u.symm ⟨(v r).1, hz⟩
  have he : (u m).1 = (v r).1 := congrArg Subtype.val (u.apply_symm_apply ⟨(v r).1, hz⟩)
  calc
    _ = ringKrullDim (Stalk (v r).1) := localizedClosedDimension _ _ _
    _ = ringKrullDim (Stalk (u m).1) := congrArg (fun s : MaximalSpectrum R => ringKrullDim (Stalk s)) he.symm
    _ = ringKrullDim (Stalk m) := (localizedClosedDimension R (z : R) m).symm
    _ = D := h m

end ProfiniteDomain.TwoComponentMass

namespace ProfiniteDomain.Spreading

variable (A Q : Type*) [CommRing A] [CommRing Q] [Algebra A Q]
variable [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) Q]

/-- Nonzero integer scalars become units in the generic localization. -/
theorem integer_generic_image_isUnit (z : ℤ) (hz : z ≠ 0) :
    IsUnit (algebraMap A Q (z : A)) :=
  IsLocalization.map_units Q
    (⟨(z : A), ⟨z, mem_nonZeroDivisors_of_ne_zero hz, rfl⟩⟩ :
      Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ))

/-- The canonical map from one integer open to the generic localization,
viewed as an integer-algebra map. -/
noncomputable def integerOpenToGeneric (z : ℤ) (hz : z ≠ 0) :
    Localization.Away (z : A) →ₐ[ℤ] Q := by
  let L := Localization.Away (z : A)
  let f : L →+* Q := IsLocalization.Away.lift (S := L)
    (g := algebraMap A Q) (z : A) (integer_generic_image_isUnit A Q z hz)
  exact { f with
    commutes' := fun n => DFunLike.congr_fun
      (Subsingleton.elim (f.comp (algebraMap ℤ L)) (algebraMap ℤ Q)) n }

@[simp]
theorem integerOpenToGeneric_algebraMap (z : ℤ) (hz : z ≠ 0) (a : A) :
    integerOpenToGeneric A Q z hz (algebraMap A (Localization.Away (z : A)) a) =
      algebraMap A Q a :=
  IsLocalization.Away.lift_eq (S := Localization.Away (z : A))
    (g := algebraMap A Q) (z : A) (integer_generic_image_isUnit A Q z hz) a

/-- Every finitely generated integer subalgebra of the generic localization
is contained in the image of one principal integer open. One common integer
clears all generators, and the algebraic range then contains their whole algebra. -/
theorem exists_integer_open_contains_fg_subalgebra (B : Subalgebra ℤ Q) (hB : B.FG) :
    ∃ (z : ℤ) (hz : z ≠ 0), B ≤ (integerOpenToGeneric A Q z hz).range := by
  classical
  obtain ⟨s, hs⟩ := hB
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finset
    (R := A) (S := Q) M s
  obtain ⟨z, hz, hzc⟩ := c.property
  have hz0 : z ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hz
  have hcZ : (c : A) = (z : A) := hzc.symm
  let L := Localization.Away (z : A)
  let f := integerOpenToGeneric A Q z hz0
  have hfmap (a : A) : f (algebraMap A L a) = algebraMap A Q a :=
    integerOpenToGeneric_algebraMap A Q z hz0 a
  refine ⟨z, hz0, ?_⟩
  rw [← hs]
  apply Algebra.adjoin_le
  intro x hx
  obtain ⟨a, ha⟩ := hc x hx
  have hnum : algebraMap A Q a = algebraMap A Q (z : A) * x := by
    simpa only [Algebra.smul_def, hcZ] using ha
  let d : Submonoid.powers (z : A) := ⟨(z : A), Submonoid.mem_powers _⟩
  refine ⟨IsLocalization.mk' L a d, ?_⟩
  apply (integer_generic_image_isUnit A Q z hz0).mul_left_injective
  change f (IsLocalization.mk' L a d) * algebraMap A Q (z : A) =
    x * algebraMap A Q (z : A)
  calc
    f (IsLocalization.mk' L a d) * algebraMap A Q (z : A) =
        f (IsLocalization.mk' L a d * algebraMap A L (z : A)) := by
      rw [map_mul, hfmap]
    _ = f (algebraMap A L a) := congrArg f (IsLocalization.mk'_spec L a d)
    _ = algebraMap A Q a := hfmap a
    _ = x * algebraMap A Q (z : A) := hnum.trans (mul_comm _ _)

end ProfiniteDomain.Spreading

namespace ProfiniteDomain.Spreading

variable (A T : Type*) [CommRing A] [CommRing T] [Algebra A T]
  [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) T]

/-- A principal integer open embeds in the common generic algebra whenever the
original model does. This allows products of fields in the generic algebra. -/
theorem integerOpen_injective_of_model_injective (hA : Function.Injective (algebraMap A T))
    (z : ℤ) (hz : z ≠ 0) : Function.Injective (integerOpenToGeneric A T z hz) := by
  let L := Localization.Away (z : A)
  let f := integerOpenToGeneric A T z hz
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (z : A)) f.toRingHom).mpr
  intro x y
  change algebraMap A L x = algebraMap A L y ↔ f (algebraMap A L x) = f (algebraMap A L y)
  constructor
  · exact congrArg f
  · intro h
    apply congrArg (algebraMap A L)
    apply hA
    simpa only [f, L, integerOpenToGeneric_algebraMap] using h

/-- A subalgebra containing a model and the inverse of z contains its full integer open. -/
theorem integerOpen_range_le (z : ℤ) (hz : z ≠ 0) (U : Subalgebra ℤ T)
    (hm : ∀ x : A, algebraMap A T x ∈ U) (hu : IsUnit (z : U)) :
    (integerOpenToGeneric A T z hz).range ≤ U := by
  let L := Localization.Away (z : A)
  let f : A →+* U := (algebraMap A T).codRestrict U.toSubring hm
  have hunit : IsUnit (f (z : A)) := by simpa only [map_intCast] using hu
  let g : L →+* U := IsLocalization.Away.lift (z : A) hunit
  have hg (x : A) : g (algebraMap A L x) = f x := IsLocalization.Away.lift_eq _ _ x
  have he : U.val.toRingHom.comp g = (integerOpenToGeneric A T z hz).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (z : A))
    apply RingHom.ext
    intro x
    change U.val (g (algebraMap A L x)) = integerOpenToGeneric A T z hz (algebraMap A L x)
    rw [hg, integerOpenToGeneric_algebraMap]
    rfl
  rintro _ ⟨x, rfl⟩
  exact (RingHom.congr_fun he x) ▸ (g x).property

/-- Divisors of a principal integer open's denominator are units in its image. -/
theorem integerOpen_range_unit_of_dvd {z w : ℤ} (hw : w ≠ 0) (hd : z ∣ w) :
    IsUnit (z : (integerOpenToGeneric A T w hw).range) := by
  let L := Localization.Away (w : A)
  have h : IsUnit (algebraMap A L (z : A)) :=
    IsLocalization.Away.isUnit_of_dvd (w : A) (map_dvd (Int.castRingHom A) hd)
  have hh := h.map (integerOpenToGeneric A T w hw).rangeRestrict
  simpa only [map_intCast] using hh

theorem integerOpen_range_mono {z w : ℤ} (hz : z ≠ 0) (hw : w ≠ 0) (hd : z ∣ w) :
    (integerOpenToGeneric A T z hz).range ≤ (integerOpenToGeneric A T w hw).range :=
  integerOpen_range_le A T z hz _
    (fun x => ⟨algebraMap A _ x, integerOpenToGeneric_algebraMap A T w hw x⟩)
    (integerOpen_range_unit_of_dvd A T hw hd)

/-- Two finite-type integer models of the same generic algebra, both embedded in it,
agree after inverting one nonzero integer. The conclusion identifies the entire models
on the open, including all generic components at once. -/
theorem exists_common_integer_open (B : Type*) [CommRing B] [Algebra B T]
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) T]
    [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B]
    (hA : Function.Injective (algebraMap A T)) (hB : Function.Injective (algebraMap B T)) :
    ∃ z : ℤ, z ≠ 0 ∧ Nonempty (Localization.Away (z : A) ≃+* Localization.Away (z : B)) := by
  let f := (algebraMap A T).toIntAlgHom
  let g := (algebraMap B T).toIntAlgHom
  have fgA : f.range.FG := by
    simpa using (Subalgebra.FG.map f (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ A).FG))
  have fgB : g.range.FG := by
    simpa using (Subalgebra.FG.map g (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ B).FG))
  obtain ⟨u, hu, hBu⟩ := exists_integer_open_contains_fg_subalgebra A T g.range fgB
  obtain ⟨v, hv, hAv⟩ := exists_integer_open_contains_fg_subalgebra B T f.range fgA
  let z := u * v
  have hz : z ≠ 0 := mul_ne_zero hu hv
  have huz : u ∣ z := dvd_mul_right _ _
  have hvz : v ∣ z := dvd_mul_left _ _
  let F := integerOpenToGeneric A T z hz
  let G := integerOpenToGeneric B T z hz
  have he : F.range = G.range := le_antisymm
    (integerOpen_range_le A T z hz G.range (fun a =>
      integerOpen_range_mono B T hv hz hvz (hAv ⟨a, rfl⟩))
      (integerOpen_range_unit_of_dvd B T hz dvd_rfl))
    (integerOpen_range_le B T z hz F.range (fun b =>
      integerOpen_range_mono A T hu hz huz (hBu ⟨b, rfl⟩))
      (integerOpen_range_unit_of_dvd A T hz dvd_rfl))
  let eA := AlgEquiv.ofInjective F (integerOpen_injective_of_model_injective A T hA z hz)
  let eB := AlgEquiv.ofInjective G (integerOpen_injective_of_model_injective B T hB z hz)
  exact ⟨z, hz, ⟨(eA.trans ((Subalgebra.equivOfEq _ _ he).trans eB.symm)).toRingEquiv⟩⟩

end ProfiniteDomain.Spreading

namespace ProfiniteDomain.Spreading

/-- In a subring whose fraction field is a number field, inverting the nonzero
integers already gives the entire fraction field. -/
theorem numberField_fraction_isIntegerGeneric (A K : Type*) [CommRing A] [IsDomain A]
    [Field K] [NumberField K] [Algebra A K] [IsFractionRing A K] :
    IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) K := by
  letI : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  letI : Algebra.IsAlgebraic ℤ K := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).restrictScalars ℤ⟩
  letI : Algebra.IsAlgebraic ℤ A := Algebra.IsAlgebraic.of_injective
    (algebraMap A K).toIntAlgHom (IsFractionRing.injective A K)
  apply (isLocalization_iff _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, hn, rfl⟩
    change IsUnit (algebraMap A K (n : A))
    rw [map_intCast, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hn)
  · intro x
    obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors A) x
    obtain ⟨n, hn, c, hc⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) (b : A)).exists_nonzero_dvd b.property
    let d : Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ) :=
      ⟨algebraMap ℤ A n, ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩⟩
    refine ⟨⟨a * c, d⟩, ?_⟩
    change x * algebraMap A K (algebraMap ℤ A n) = algebraMap A K (a * c)
    rw [hc, map_mul, ← mul_assoc, hb, map_mul]
  · intro a b h
    obtain rfl := (IsFractionRing.injective A K) h
    exact ⟨1, rfl⟩

/-- A finite-type subring of a number field with that fraction field agrees with its
ring of integers after a single nonzero rational integer is inverted. -/
theorem exists_numberRing_integer_open (A K : Type*) [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] [Field K] [NumberField K] [Algebra A K] [IsFractionRing A K] :
    ∃ n : ℤ, n ≠ 0 ∧ Nonempty (Localization.Away (n : A) ≃+*
      Localization.Away (n : NumberField.RingOfIntegers K)) := by
  letI := numberField_fraction_isIntegerGeneric A K
  exact exists_common_integer_open A K (NumberField.RingOfIntegers K)
    (IsFractionRing.injective A K) (IsFractionRing.injective (NumberField.RingOfIntegers K) K)

end ProfiniteDomain.Spreading

namespace ProfiniteDomain.Spreading

/-- Every nonzero prime of a one-dimensional affine characteristic-zero integer
domain is maximal with finite residue. Thus the rational generic fiber is a field. -/
theorem isField_integer_generic_of_dimension_one (A B : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] [Ring.KrullDimLE 1 A]
    [CommRing B] [Nontrivial B] [Algebra A B] [Algebra ℚ B]
    [IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) B] : IsField B := by
  classical
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (α := B)
  letI : M.IsMaximal := hM
  let P := M.under A
  have hP : P.IsPrime := Ideal.comap_isPrime (algebraMap A B) M
  have hz : P = ⊥ := by
    by_contra hne
    letI : P.IsMaximal := hP.isMaximal_of_ne_bot hne
    letI : Finite (A ⧸ P) := ProfiniteDomain.Arithmetic.finite_closed_residue A ⟨P, inferInstance⟩
    letI := Ideal.Quotient.field M
    letI : CharZero (B ⧸ M) := charZero_of_injective_ringHom (algebraMap ℚ (B ⧸ M)).injective
    let f : A →+* B ⧸ M := (Ideal.Quotient.mk M).comp (algebraMap A B)
    let g : A ⧸ P →+* B ⧸ M := Ideal.Quotient.lift P f (fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    have hinj : Function.Injective (fun n : ℕ => (n : A ⧸ P)) := by
      intro m n h
      exact Nat.cast_injective (R := B ⧸ M) (by simpa only [map_natCast] using congrArg g h)
    letI : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  have ht : M = ⊥ := by
    rw [← IsLocalization.map_under (Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)) B M]
    change Ideal.map _ P = ⊥
    rw [hz, Ideal.map_bot]
  exact Ring.isField_iff_maximal_bot.mpr (ht ▸ hM)

private theorem finite_rat_module_of_finite (E : Type*) [AddCommGroup E]
    {m n : Module ℚ E} (h : @Module.Finite ℚ E _ _ m) : @Module.Finite ℚ E _ _ n :=
  (Subsingleton.elim m n) ▸ h

open scoped TensorProduct
/-- Each characteristic-zero, dimension-at-most-one affine integer domain has a number
field as fraction field. This applies separately to the horizontal components. -/
theorem fraction_numberField_of_dimension_one (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] [Ring.KrullDimLE 1 A] : NumberField (FractionRing A) := by
  classical
  letI : Algebra A (ℚ ⊗[ℤ] A) := Algebra.TensorProduct.rightAlgebra
  let B := ℚ ⊗[ℤ] A
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors ℤ)
  have hm : M ≤ nonZeroDivisors A := by
    rintro r ⟨z, hz, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz))
  letI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hm
  have hb := isField_integer_generic_of_dimension_one A B
  letI := hb.toField
  letI : IsFractionRing A B := IsLocalization.of_le M (nonZeroDivisors A) hm fun a ha =>
    isUnit_iff_ne_zero.mpr (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp ha)
      ((IsLocalization.injective B hm) (h.trans (map_zero _).symm)))
  have hf := finite_of_finite_type_of_isJacobsonRing ℚ B
  letI : CharZero B := charZero_of_injective_ringHom (algebraMap ℚ B).injective
  letI : NumberField B := {
    to_charZero := inferInstance
    to_finiteDimensional := finite_rat_module_of_finite B hf }
  exact NumberField.of_ringEquiv B (FractionRing A) (FractionRing.algEquiv A B).symm.toRingEquiv

end ProfiniteDomain.Spreading

namespace ProfiniteDomain.TwoComponentMass

open NumberField ProfiniteDomain.RealPointMass ProfiniteDomain.Spreading
open OMA.S_mo_361229 Filter Topology

/-- The relative-dimension-zero arithmetic leading coefficient follows
unconditionally from the Dedekind zeta pole of the fraction number field. -/
theorem mass_one_integer_open_of_dimension_one (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] [Algebra.FiniteType ℤ A] (hd : ringKrullDim A = (1 : WithBot ℕ∞)) :
    ∃ z : ℤ, z ≠ 0 ∧ Tendsto (normalizedMass (Localization.Away (z : A)) 1)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  letI : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr hd.le
  let K := FractionRing A
  letI : NumberField K := fraction_numberField_of_dimension_one A
  obtain ⟨z, hz, ⟨e⟩⟩ := exists_numberRing_integer_open A K
  refine ⟨z, hz, ?_⟩
  rw [normalizedMass_congr e 1]
  have h := NumberFieldClosedPointMass.principal_open_mass_order_one K (z : RingOfIntegers K)
    (Int.cast_ne_zero.mpr hz)
  apply h.congr
  intro t
  unfold normalizedMass
  simp only [Nat.cast_one, add_comm (1 : ℝ)]

end ProfiniteDomain.TwoComponentMass

namespace ProfiniteDomain.TwoComponentMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition ProfiniteDomain.Components
open ProfiniteDomain.RealPointMass ProfiniteDomain.ArithmeticCoefficientFibers Filter Topology

/-- A single function separates one minimal component from all the others. -/
theorem exists_private_function (A : Type) [CommRing A] [IsNoetherianRing A]
    (Q : minimalPrimes A) :
    ∃ x : A, x ∉ Q.1 ∧ ∀ P : minimalPrimes A, P ≠ Q → x ∈ P.1 := by
  classical
  letI := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  letI : Q.1.IsPrime := Q.property.1.1
  have choose_factor (P : minimalPrimes A) : ∃ x : A, x ∉ Q.1 ∧ (P ≠ Q → x ∈ P.1) := by
    by_cases heq : P = Q
    · exact ⟨1, fun h => Q.property.1.1.ne_top ((Ideal.eq_top_iff_one _).mpr h), fun h => (h heq).elim⟩
    · have hn : ¬ P.1 ≤ Q.1 := fun hle => heq (Subtype.ext
        (le_antisymm hle (Q.property.2 ⟨P.property.1.1, bot_le⟩ hle)))
      obtain ⟨x, hxP, hxQ⟩ : ∃ x : A, x ∈ P.1 ∧ x ∉ Q.1 := by
        by_contra! h
        exact hn fun a ha => h a ha
      exact ⟨x, hxQ, fun _ => hxP⟩
  choose f hQ hP using choose_factor
  refine ⟨∏ P, f P, fun h => ?_, fun P hne => ?_⟩
  · obtain ⟨i, _, hmem⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hQ i hmem
  · exact P.1.mem_of_dvd (Finset.dvd_prod_of_mem f (Finset.mem_univ P)) (hP P hne)

/-- At every closed point of the private open the local prime interval in
the minimal quotient agrees with the ambient interval. -/
theorem private_open_uniform_dimension (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (D : WithBot ℕ∞) (hD : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = D)
    (Q : minimalPrimes A) (f : A) (hpriv : ∀ P : minimalPrimes A, P ≠ Q → f ∈ P.1)
    (r : MaximalSpectrum (Localization.Away (Ideal.Quotient.mk Q.1 f))) :
    ringKrullDim (Stalk r) = D := by
  let B := A ⧸ Q.1
  let b := Ideal.Quotient.mk Q.1 f
  letI hftB : @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) := quotient_int_finiteType A Q.1 _
  let u := @closedPointsLocalizedEquiv B _ hftB b
  let q := quotientClosedPointsEquiv A Q.1
  let t := (u r).1
  let s := (q t).1
  have hs : Q.1 ≤ s.asIdeal := (q t).2
  have hfs : f ∉ s.asIdeal := (u r).2
  have only (P : minimalPrimes A) (hP : P.1 ≤ s.asIdeal) : P = Q := by
    by_contra hn
    exact hfs (hP (hpriv P hn))
  have he := localDimension_eq_quotient Q.1 s.toPrimeSpectrum (fun J hJ =>
    le_every_prime_below_private_closedPoint Q s only J.asIdeal J.isPrime hJ)
  let t' := q.symm ⟨s, hs⟩
  have ht : t' = t := q.symm_apply_apply t
  calc
    _ = ringKrullDim (Stalk t) := @localizedClosedDimension B _ hftB b r
    _ = ringKrullDim (Stalk t') := congrArg (fun m : MaximalSpectrum B => ringKrullDim (Stalk m)) ht.symm
    _ = ringKrullDim (Stalk s) := he.symm
    _ = D := hD s

theorem dimension_of_uniform_stalks (A : Type) [CommRing A] [Nontrivial A]
    (D : WithBot ℕ∞) (h : ∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = D) :
    ringKrullDim A = D := by
  apply le_antisymm
  · apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
    intro I hI
    letI : I.IsPrime := hI.isPrime
    let m : MaximalSpectrum A := ⟨I,hI⟩
    exact ((IsLocalization.AtPrime.ringKrullDim_eq_height I (Stalk m)).symm.trans (h m)).le
  · obtain ⟨I, hI, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal A) bot_ne_top
    let m : MaximalSpectrum A := ⟨I,hI⟩
    exact (h m).symm.le.trans ((IsLocalization.AtPrime.ringKrullDim_eq_height m.asIdeal (Stalk m)).le.trans
      (Ideal.height_le_ringKrullDim_of_ne_top m.isMaximal.ne_top))

/-- Combining a principal open with another principal open of the base ring
amounts to inverting the product. -/
noncomputable def twoPrincipalOpenEquiv (A : Type) [CommRing A] (x y : A) :
    Localization.Away (x * y) ≃+* Localization.Away (algebraMap A (Localization.Away x) y) := by
  let B := Localization.Away x
  let C := Localization.Away (algebraMap A B y)
  letI : IsLocalization.Away (x * y) C := IsLocalization.Away.mul' B C x y
  exact (IsLocalization.algEquiv (Submonoid.powers (x*y)) _ C).toRingEquiv

noncomputable def principalIntegerOpenEquiv (A : Type) [CommRing A] (x : A) (w : ℤ) :
    Localization.Away (x * (w : A)) ≃+* Localization.Away (w : Localization.Away x) := by
  let B := Localization.Away x
  let C := Localization.Away (w : B)
  letI : IsLocalization.Away (algebraMap A B (w : A)) C := by
    rw [map_intCast]
    infer_instance
  letI : IsLocalization.Away (x * (w : A)) C := IsLocalization.Away.mul' B C x (w : A)
  exact (IsLocalization.algEquiv (Submonoid.powers (x * (w : A))) _ C).toRingEquiv

end ProfiniteDomain.TwoComponentMass

namespace ProfiniteDomain.TwoComponentMass

open OMA.S_mo_361229 ProfiniteDomain.Decomposition ProfiniteDomain.Components
open ProfiniteDomain.RealPointMass ProfiniteDomain.ArithmeticCoefficientFibers Filter Topology

theorem charZero_domain_of_local_component_mass
    {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] (e : profCompl R ≃+* profCompl S)
    (massOpen : ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
,
      ((∃ n : ℤ, Nonempty (A ≃+* Localization.Away (n : R))) ∨
      (∃ (n : ℤ) (P : minimalPrimes (Localization.Away (n : S)))
        (a : (Localization.Away (n : S)) ⧸ P.1), Nonempty (A ≃+* Localization.Away a))) →
      ∀ (d : ℕ), ringKrullDim A = (d + 1 : ℕ) →
        (∀ m : MaximalSpectrum A, ringKrullDim (Stalk m) = (d + 1 : ℕ)) →
        ∃ w : ℤ, w ≠ 0 ∧ Tendsto (normalizedMass (Localization.Away (w : A)) (d + 1)) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    IsDomain S := by
  obtain ⟨z, hz, d, _, hdim, hlocal, _, _⟩ := exists_arithmetic_open_data e
  let T := Localization.Away (z : R)
  have hzR : (z : R) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hpow := powers_le_nonZeroDivisors_of_noZeroDivisors hzR
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hpow
  letI : CharZero T := (RingHom.charZero_iff (ϕ := algebraMap R T) (IsLocalization.injective T hpow)).mp inferInstance
  letI ftT : Algebra.FiniteType ℤ T := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  letI : @Algebra.FiniteType ℤ T _ _ (Ring.toIntAlgebra T) := canonical_int_finiteType T _ ftT
  obtain ⟨w, hw, hmass⟩ := massOpen T (Or.inl ⟨z, ⟨RingEquiv.refl T⟩⟩) d hdim (fun m => (hlocal m).trans hdim)
  let n := z * w
  let V := Localization.Away (n : R)
  let A := Localization.Away (n : S)
  have hnR : (n : R) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero hz hw)
  letI : IsDomain V := IsLocalization.isDomain_of_le_nonZeroDivisors V
    (powers_le_nonZeroDivisors_of_noZeroDivisors hnR)
  letI ftA : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  letI : @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra A) := canonical_int_finiteType A _ ftA
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  letI : IsReduced S := Reducedness.reduced_of_exact_completion_equiv e
  have hmassV : Tendsto (normalizedMass V (d + 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [normalizedMass_congr (Spreading.iteratedIntegerOpenEquiv R z w) (d + 1)]
    exact hmass
  rw [normalizedMass_integer_open_eq e n (d + 1)] at hmassV
  obtain ⟨σ, hσ⟩ := exists_localized_matching_dimensions e n
  obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal V) bot_ne_top
  letI : Nontrivial A := (σ ⟨M, hM⟩).toPrimeSpectrum.nontrivial
  have uniform (s : MaximalSpectrum A) : ringKrullDim (Stalk s) = (d + 1 : ℕ) := by
    obtain ⟨r, rfl⟩ := σ.surjective s
    exact (hσ r).symm.trans (uniform_stalk_on_smaller_open R z w _ (fun m => (hlocal m).trans hdim) r)
  have privateMass (Q : minimalPrimes A) (f : A) (hf : f ∉ Q.1)
      (hpriv : ∀ P : minimalPrimes A, P ≠ Q → f ∈ P.1) :
      ∃ w : ℤ, Tendsto (normalizedMass
        (Localization.Away (w : Localization.Away (Ideal.Quotient.mk Q.1 f))) (d+1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    let B := A ⧸ Q.1
    let b := Ideal.Quotient.mk Q.1 f
    let C := Localization.Away b
    letI : Q.1.IsPrime := Q.property.1.1
    letI : CharZero B := target_integer_open_component_charZero e n Q
    letI ftB : Algebra.FiniteType ℤ B := quotient_int_finiteType A Q.1 _
    letI : @Algebra.FiniteType ℤ B _ _ (Ring.toIntAlgebra B) := canonical_int_finiteType B _ ftB
    have hb : b ≠ 0 := fun h => hf (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hbp := powers_le_nonZeroDivisors_of_noZeroDivisors hb
    letI : IsDomain C := IsLocalization.isDomain_of_le_nonZeroDivisors C hbp
    letI : CharZero C := (RingHom.charZero_iff (ϕ := algebraMap B C) (IsLocalization.injective C hbp)).mp inferInstance
    letI ftC : Algebra.FiniteType ℤ C := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
    letI : @Algebra.FiniteType ℤ C _ _ (Ring.toIntAlgebra C) := canonical_int_finiteType C _ ftC
    have hu := private_open_uniform_dimension A _ uniform Q f hpriv
    obtain ⟨k, _, hk⟩ := massOpen C (Or.inr ⟨n, Q, b, ⟨RingEquiv.refl C⟩⟩) d (dimension_of_uniform_stalks C _ hu) hu
    exact ⟨k, hk⟩
  apply domain_of_target_integer_open e n hnR
  apply domain_of_component_subopen_masses A (d + 1) hmassV
  · intro Q
    obtain ⟨x, hx, hp⟩ := exists_private_function A Q
    obtain ⟨k, hk⟩ := privateMass Q x hx hp
    let x' := Ideal.Quotient.mk Q.1 x
    refine ⟨x' * (k : A ⧸ Q.1), ?_⟩
    rw [normalizedMass_congr (principalIntegerOpenEquiv (A ⧸ Q.1) x' k) _]
    exact hk
  · intro Q a ha
    obtain ⟨x, hx, hp⟩ := exists_private_function A Q
    have hax : a * x ∉ Q.1 := fun hm => (Q.property.1.1.mem_or_mem hm).elim ha hx
    obtain ⟨k, hk⟩ := privateMass Q (a*x) hax (fun P hP => P.1.mul_mem_left a (hp P hP))
    let B := A ⧸ Q.1
    let a' := Ideal.Quotient.mk Q.1 a
    let x' := Ideal.Quotient.mk Q.1 x
    let C := Localization.Away a'
    have e₁ := twoPrincipalOpenEquiv B a' (x' * (k : B))
    rw [← mul_assoc] at e₁
    let e₂ := principalIntegerOpenEquiv B (a' * x') k
    refine ⟨algebraMap B C (x' * (k : B)), ?_⟩
    rw [normalizedMass_congr (e₁.symm.trans e₂) _]
    have hval : Ideal.Quotient.mk Q.1 (a * x) = a' * x' := map_mul _ _ _
    exact (congrArg (fun b : B => Tendsto
      (normalizedMass (Localization.Away (k : Localization.Away b)) (d + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 1)) hval).mp hk

end ProfiniteDomain.TwoComponentMass

theorem OMA.solution : OMA.R_mo_361229_R1_H3_R1.H2 := by
  intro R S _ _ _ _ _ _ e localMass
  suffices hs : IsDomain S from ((OMA.R_mo_361229_R1.isDomain_iff_reduced_one_component S).mp hs).2
  apply ProfiniteDomain.TwoComponentMass.charZero_domain_of_local_component_mass e
  intro A _ _ _ _ allowed d hd hu
  cases d with
  | zero => exact ProfiniteDomain.TwoComponentMass.mass_one_integer_open_of_dimension_one A (by simpa using hd)
  | succ k => exact localMass A allowed k hd hu

end
