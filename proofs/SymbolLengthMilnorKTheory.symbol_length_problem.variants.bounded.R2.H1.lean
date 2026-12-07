-- Credit: @longvvy
import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R2
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
Proof of `SymbolLengthMilnorKTheory.symbol_length_problem.variants.bounded.R2.H1`:
descending along a coordinate valuation transfers a symbol length bound `B` on
`K^M_{n+1}(ℂ(x_0, ..., x_m))/p` to `(n + 1) * B` on `K^M_n(ℂ(x_0, ..., x_{m-1}))/p`
for `n > 0` and prime `p`.
-/

namespace OMA.SymbolLengthMilnorKTheoryR2H1

open MilnorK TensorAlgebra

/- ### Section 1: Basic identities and functoriality for `MilnorK` -/

section BasicMilnorK

variable {F E : Type*} [Field F] [Field E]

private theorem mk_neg_mul {ℓ : ℕ} (x y : MilnorK F ℓ) : (-x) * y = -(x * y) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_mul, neg_add_cancel, zero_mul])

private theorem mk_mul_neg {ℓ : ℕ} (x y : MilnorK F ℓ) : x * (-y) = -(x * y) :=
  eq_neg_of_add_eq_zero_left (by rw [← mul_add, neg_add_cancel, mul_zero])

private theorem of_zpow (ℓ : ℕ) (a : Fˣ) (z : ℤ) :
    MilnorK.of ℓ (a ^ z) = z • MilnorK.of ℓ a := by
  simpa [MilnorK.ofHom_apply] using map_zsmul (MilnorK.ofHom (F := F) ℓ) z (Additive.ofMul a)

/-- Standard Steinberg identity `{a} * {-a} = 0` in `K^M_*(F)/ℓ`. -/
private theorem of_mul_of_neg (ℓ : ℕ) (a : Fˣ) :
    MilnorK.of ℓ a * MilnorK.of ℓ (-a) = 0 := by
  by_cases ha : (a : F) = 1
  · have ha1 : a = 1 := Units.ext ha
    rw [ha1, MilnorK.of_one, zero_mul]
  · have h1a : (1 : F) - (a : F) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
    let b : Fˣ := Units.mk0 ((1 : F) - (a : F)) h1a
    have hab : (a : F) + (b : F) = 1 := by simp [b]
    have hst1 : MilnorK.of ℓ a * MilnorK.of ℓ b = 0 :=
      MilnorK.of_mul_of_eq_zero ℓ a b hab
    have h1ainv : (1 : F) - ((a⁻¹ : Fˣ) : F) ≠ 0 := by
      have : (1 : F) - ((a⁻¹ : Fˣ) : F) = -(((1 : F) - (a : F)) * (a : F)⁻¹) := by
        simp only [Units.val_inv_eq_inv_val]
        field_simp [a.ne_zero]
        ring
      rw [this]
      exact neg_ne_zero.mpr (mul_ne_zero h1a (inv_ne_zero a.ne_zero))
    let c : Fˣ := Units.mk0 ((1 : F) - ((a⁻¹ : Fˣ) : F)) h1ainv
    have hac : ((a⁻¹ : Fˣ) : F) + (c : F) = 1 := by simp [c]
    have hst2 : MilnorK.of ℓ a⁻¹ * MilnorK.of ℓ c = 0 :=
      MilnorK.of_mul_of_eq_zero ℓ a⁻¹ c hac
    have hc_eq : c = (-a)⁻¹ * b := by
      apply Units.ext
      simp only [c, b, Units.val_mk0, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_neg]
      rw [inv_neg, neg_mul, mul_sub, mul_one, inv_mul_cancel₀ a.ne_zero]
      ring
    rw [hc_eq, MilnorK.of_inv, MilnorK.of_mul, MilnorK.of_inv, mk_neg_mul, neg_eq_zero,
      mul_add, mk_mul_neg, hst1, add_zero, neg_eq_zero] at hst2
    exact hst2

/-- In `K^M_*(F)/ℓ` for a field `F` containing `ℂ` (with `ℓ > 0`), `{-1} = 0`. -/
private theorem of_neg_one_eq_zero_of_complex (F : Type*) [Field F] [Algebra ℂ F]
    {ℓ : ℕ} (hℓ : 0 < ℓ) : MilnorK.of ℓ (-1 : Fˣ) = 0 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hℓ
  have hζ0 : algebraMap ℂ F ζ ≠ 0 := by
    intro h
    have : algebraMap ℂ F (ζ ^ ℓ) = 0 := by rw [map_pow, h, zero_pow hℓ.ne']
    rw [hζ, map_neg, map_one] at this
    exact neg_ne_zero.mpr one_ne_zero this
  let u : Fˣ := Units.mk0 (algebraMap ℂ F ζ) hζ0
  have hu : u ^ ℓ = (-1 : Fˣ) := by
    apply Units.ext
    simp [u, ← map_pow, hζ]
  rw [← hu, MilnorK.of_pow, nsmul_eq_mul, MilnorK.natCast_eq_zero, zero_mul]

/-- Functoriality of `MilnorK` with respect to a field homomorphism `φ : F →+* E`. -/
private noncomputable def mapGenHom (φ : F →+* E) (ℓ : ℕ) :
    Additive Fˣ →+ MilnorK E ℓ where
  toFun a := MilnorK.of ℓ (Units.map φ.toMonoidHom a.toMul)
  map_zero' := by simp
  map_add' a b := by
    change MilnorK.of ℓ (Units.map φ.toMonoidHom (a.toMul * b.toMul)) = _
    rw [map_mul, MilnorK.of_mul]

private noncomputable def mapRingHom (φ : F →+* E) (ℓ : ℕ) :
    MilnorK F ℓ →+* MilnorK E ℓ :=
  RingQuot.lift
    ⟨(TensorAlgebra.lift ℤ (mapGenHom φ ℓ).toIntLinearMap).toRingHom, by
      intro x y h
      cases h with
      | steinberg a b hab =>
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, lift_ι_apply,
          AddMonoidHom.coe_toIntLinearMap, map_zero]
        change MilnorK.of ℓ (Units.map φ.toMonoidHom a) *
          MilnorK.of ℓ (Units.map φ.toMonoidHom b) = 0
        apply MilnorK.of_mul_of_eq_zero
        change φ (a : F) + φ (b : F) = 1
        rw [← map_add, hab, map_one]
      | natCast =>
        simp only [AlgHom.toRingHom_eq_coe, map_natCast, map_zero, MilnorK.natCast_eq_zero]⟩

@[simp]
private theorem mapRingHom_of (φ : F →+* E) (ℓ : ℕ) (a : Fˣ) :
    mapRingHom φ ℓ (MilnorK.of ℓ a) = MilnorK.of ℓ (Units.map φ.toMonoidHom a) := by
  simp [mapRingHom, mapGenHom, MilnorK.of, RingQuot.lift_mkRingHom_apply]

private theorem mapRingHom_symbol (φ : F →+* E) (ℓ : ℕ) {n : ℕ} (s : Fin n → Fˣ) :
    mapRingHom φ ℓ (MilnorK.symbol ℓ s) =
      MilnorK.symbol ℓ (fun i => Units.map φ.toMonoidHom (s i)) := by
  simp only [MilnorK.symbol, map_list_prod, List.map_ofFn, Function.comp_def, mapRingHom_of]

private theorem mapRingHom_mem_grade (φ : F →+* E) (ℓ : ℕ) {n : ℕ} {x : MilnorK F ℓ}
    (hx : x ∈ MilnorK.grade F ℓ n) :
    mapRingHom φ ℓ x ∈ MilnorK.grade E ℓ n := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, rfl⟩
    rw [mapRingHom_symbol]
    exact MilnorK.symbol_mem_grade E ℓ _
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a _ ha
    rw [map_neg]
    exact neg_mem ha

private theorem milnorK_hom_ext {R : Type*} [Ring R] {ℓ : ℕ} (f g : MilnorK F ℓ →+* R)
    (h : ∀ a : Fˣ, f (MilnorK.of ℓ a) = g (MilnorK.of ℓ a)) (x : MilnorK F ℓ) :
    f x = g x := by
  obtain ⟨t, rfl⟩ := RingQuot.mkRingHom_surjective (MilnorK.Rel F ℓ) x
  induction t using TensorAlgebra.induction with
  | algebraMap z =>
    simp only [Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one, map_intCast]
  | ι a =>
    exact h a.toMul
  | mul a b ha hb =>
    simp only [map_mul, ha, hb]
  | add a b ha hb =>
    simp only [map_add, ha, hb]

private theorem mapRingHom_comp (φ : F →+* E) {G : Type*} [Field G] (ψ : E →+* G) (ℓ : ℕ)
    (x : MilnorK F ℓ) :
    mapRingHom ψ ℓ (mapRingHom φ ℓ x) = mapRingHom (ψ.comp φ) ℓ x := by
  change ((mapRingHom ψ ℓ).comp (mapRingHom φ ℓ)) x = mapRingHom (ψ.comp φ) ℓ x
  refine milnorK_hom_ext _ _ (fun a => ?_) x
  simp only [RingHom.comp_apply, mapRingHom_of]
  congr 1

private theorem mapRingHom_id (ℓ : ℕ) (x : MilnorK F ℓ) :
    mapRingHom (RingHom.id F) ℓ x = x := by
  change mapRingHom (RingHom.id F) ℓ x = (RingHom.id (MilnorK F ℓ)) x
  refine milnorK_hom_ext _ _ (fun a => ?_) x
  simp only [RingHom.id_apply, mapRingHom_of]
  rfl

private theorem symbolLengthBounds_of_ringEquiv (e : F ≃+* E) {ℓ n B : ℕ}
    (hB : B ∈ MilnorK.symbolLengthBounds F ℓ n) :
    B ∈ MilnorK.symbolLengthBounds E ℓ n := by
  intro y hy
  have hx : mapRingHom e.symm.toRingHom ℓ y ∈ MilnorK.grade F ℓ n :=
    mapRingHom_mem_grade e.symm.toRingHom ℓ hy
  obtain ⟨k, hk, s, hs⟩ := hB _ hx
  refine ⟨k, hk, fun i j => Units.map e.toRingHom.toMonoidHom (s i j), ?_⟩
  have h1 := congrArg (mapRingHom e.toRingHom ℓ) hs
  rw [mapRingHom_comp, show e.toRingHom.comp e.symm.toRingHom = RingHom.id E by
        ext z; simp, mapRingHom_id, map_sum] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mapRingHom_symbol]

/-- The grading sign automorphism `σ : K^M_*(F)/ℓ →+* K^M_*(F)/ℓ` sending `{a} ↦ -{a}`. -/
private noncomputable def signAut (F : Type*) [Field F] (ℓ : ℕ) :
    MilnorK F ℓ →+* MilnorK F ℓ :=
  RingQuot.lift
    ⟨(TensorAlgebra.lift ℤ (-(MilnorK.ofHom (F := F) ℓ).toIntLinearMap)).toRingHom, by
      intro x y h
      cases h with
      | steinberg a b hab =>
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, lift_ι_apply,
          LinearMap.neg_apply, AddMonoidHom.coe_toIntLinearMap, map_zero]
        change (-MilnorK.of ℓ a) * (-MilnorK.of ℓ b) = 0
        rw [mk_neg_mul, mk_mul_neg, neg_neg]
        exact MilnorK.of_mul_of_eq_zero ℓ a b hab
      | natCast =>
        simp only [AlgHom.toRingHom_eq_coe, map_natCast, map_zero, MilnorK.natCast_eq_zero]⟩

@[simp]
private theorem signAut_of (ℓ : ℕ) (a : Fˣ) :
    signAut F ℓ (MilnorK.of ℓ a) = -MilnorK.of ℓ a := by
  simp [signAut, MilnorK.of, RingQuot.lift_mkRingHom_apply]

private theorem signAut_symbol (ℓ : ℕ) :
    ∀ {n : ℕ} (s : Fin n → Fˣ),
      signAut F ℓ (MilnorK.symbol ℓ s) = ((-1 : ℤ) ^ n) • MilnorK.symbol ℓ s
  | 0, s => by simp
  | n + 1, s => by
    rw [MilnorK.symbol_succ, map_mul, signAut_of, signAut_symbol ℓ (fun i => s i.succ),
      mk_neg_mul, zsmul_eq_mul', zsmul_eq_mul', ← mul_assoc, ← mk_mul_neg]
    congr 1
    rw [pow_succ', Int.cast_mul, Int.cast_neg, Int.cast_one, mk_neg_mul, one_mul]

private theorem symbol_snoc (ℓ : ℕ) {n : ℕ} (s : Fin n → Fˣ) (u : Fˣ) :
    MilnorK.symbol ℓ (Fin.snoc s u) = MilnorK.symbol ℓ s * MilnorK.of ℓ u := by
  simp only [MilnorK.symbol, List.ofFn_succ', List.prod_concat, Fin.snoc_last,
    Fin.snoc_castSucc]

end BasicMilnorK

/- ### Section 2: Skew dual numbers over a ring with an endomorphism `σ` -/

section SkewDual

private structure SkewDual {A : Type*} [Ring A] (σ : A →+* A) where
  fst : A
  snd : A

namespace SkewDual

variable {A : Type*} [Ring A] {σ : A →+* A}

private theorem ext {x y : SkewDual σ} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

private instance : Zero (SkewDual σ) := ⟨⟨0, 0⟩⟩
private instance : One (SkewDual σ) := ⟨⟨1, 0⟩⟩
private instance : Add (SkewDual σ) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private instance : Neg (SkewDual σ) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
private instance : Sub (SkewDual σ) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
private instance : Mul (SkewDual σ) :=
  ⟨fun x y => ⟨x.fst * y.fst, x.fst * y.snd + x.snd * σ y.fst⟩⟩
private instance : NatCast (SkewDual σ) := ⟨fun n => ⟨n, 0⟩⟩
private instance : IntCast (SkewDual σ) := ⟨fun z => ⟨z, 0⟩⟩

@[simp] private theorem zero_fst : (0 : SkewDual σ).fst = 0 := rfl
@[simp] private theorem zero_snd : (0 : SkewDual σ).snd = 0 := rfl
@[simp] private theorem one_fst : (1 : SkewDual σ).fst = 1 := rfl
@[simp] private theorem one_snd : (1 : SkewDual σ).snd = 0 := rfl
@[simp] private theorem add_fst (x y : SkewDual σ) : (x + y).fst = x.fst + y.fst := rfl
@[simp] private theorem add_snd (x y : SkewDual σ) : (x + y).snd = x.snd + y.snd := rfl
@[simp] private theorem neg_fst (x : SkewDual σ) : (-x).fst = -x.fst := rfl
@[simp] private theorem neg_snd (x : SkewDual σ) : (-x).snd = -x.snd := rfl
@[simp] private theorem sub_fst (x y : SkewDual σ) : (x - y).fst = x.fst - y.fst := rfl
@[simp] private theorem sub_snd (x y : SkewDual σ) : (x - y).snd = x.snd - y.snd := rfl
@[simp] private theorem mul_fst (x y : SkewDual σ) : (x * y).fst = x.fst * y.fst := rfl
@[simp] private theorem mul_snd (x y : SkewDual σ) :
    (x * y).snd = x.fst * y.snd + x.snd * σ y.fst := rfl
@[simp] private theorem natCast_fst (n : ℕ) : (n : SkewDual σ).fst = n := rfl
@[simp] private theorem natCast_snd (n : ℕ) : (n : SkewDual σ).snd = 0 := rfl
@[simp] private theorem intCast_fst (z : ℤ) : (z : SkewDual σ).fst = z := rfl
@[simp] private theorem intCast_snd (z : ℤ) : (z : SkewDual σ).snd = 0 := rfl

private instance : Ring (SkewDual σ) where
  add_assoc a b c := by apply SkewDual.ext <;> simp [add_assoc]
  zero_add a := by apply SkewDual.ext <;> simp
  add_zero a := by apply SkewDual.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply SkewDual.ext <;> simp
  sub_eq_add_neg a b := by apply SkewDual.ext <;> simp [sub_eq_add_neg]
  add_comm a b := by apply SkewDual.ext <;> simp [add_comm]
  left_distrib a b c := by
    apply SkewDual.ext
    · simp [mul_add]
    · simp [mul_add, map_add, add_assoc, add_left_comm]
  right_distrib a b c := by
    apply SkewDual.ext
    · simp [add_mul]
    · simp [add_mul, add_assoc, add_left_comm]
  zero_mul a := by apply SkewDual.ext <;> simp
  mul_zero a := by apply SkewDual.ext <;> simp
  mul_assoc a b c := by
    apply SkewDual.ext
    · simp [mul_assoc]
    · simp [mul_add, add_mul, mul_assoc, map_mul, add_assoc]
  one_mul a := by apply SkewDual.ext <;> simp
  mul_one a := by apply SkewDual.ext <;> simp
  natCast_zero := by apply SkewDual.ext <;> simp
  natCast_succ n := by apply SkewDual.ext <;> simp
  intCast_ofNat n := by apply SkewDual.ext <;> simp
  intCast_negSucc n := by apply SkewDual.ext <;> simp [Int.cast_negSucc]

private def inlRingHom (σ : A →+* A) : A →+* SkewDual σ where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by apply SkewDual.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply SkewDual.ext <;> simp

private def sndAddHom (σ : A →+* A) : SkewDual σ →+ A where
  toFun x := x.snd
  map_zero' := rfl
  map_add' _ _ := rfl

end SkewDual
end SkewDual

/- ### Section 3: The `t`-adic valuation and leading coefficient on `FractionRing (Polynomial F)` -/

section TAdic

variable (F : Type*) [Field F]

private abbrev RatPoly (F : Type*) [Field F] := FractionRing (Polynomial F)

private noncomputable def constHom : F →+* RatPoly F :=
  (algebraMap (Polynomial F) (RatPoly F)).comp Polynomial.C

private noncomputable def varX : RatPoly F :=
  algebraMap (Polynomial F) (RatPoly F) Polynomial.X

private theorem varX_ne_zero : varX F ≠ 0 := by
  intro h
  have hinj := IsFractionRing.injective (Polynomial F) (RatPoly F)
  have h0 : algebraMap (Polynomial F) (RatPoly F) Polynomial.X =
      algebraMap (Polynomial F) (RatPoly F) 0 := by
    rw [map_zero]
    exact h
  exact Polynomial.X_ne_zero (hinj h0)

private noncomputable def varXUnit : (RatPoly F)ˣ :=
  Units.mk0 (varX F) (varX_ne_zero F)

variable {F}

private theorem exists_poly_div (x : (RatPoly F)ˣ) :
    ∃ P Q : Polynomial F, P ≠ 0 ∧ Q ≠ 0 ∧
      (x : RatPoly F) = algebraMap (Polynomial F) (RatPoly F) P /
        algebraMap (Polynomial F) (RatPoly F) Q := by
  obtain ⟨P, Q, hQ, hPQ⟩ := IsFractionRing.div_surjective (A := Polynomial F) (x : RatPoly F)
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  have hP0 : P ≠ 0 := by
    intro hP
    rw [hP, map_zero, zero_div] at hPQ
    exact x.ne_zero hPQ.symm
  exact ⟨P, Q, hP0, hQ0, hPQ.symm⟩

private noncomputable def tVal (x : (RatPoly F)ˣ) : ℤ :=
  let P := (exists_poly_div x).choose
  let Q := (exists_poly_div x).choose_spec.choose
  (P.natTrailingDegree : ℤ) - (Q.natTrailingDegree : ℤ)

private noncomputable def tRes (x : (RatPoly F)ˣ) : Fˣ :=
  let h := exists_poly_div x
  let P := h.choose
  let Q := h.choose_spec.choose
  let hP := h.choose_spec.choose_spec.1
  let hQ := h.choose_spec.choose_spec.2.1
  Units.mk0 (P.trailingCoeff / Q.trailingCoeff)
    (div_ne_zero (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP)
      (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hQ))

private theorem tVal_eq_of_div {x : (RatPoly F)ˣ} {P Q : Polynomial F}
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : (x : RatPoly F) = algebraMap (Polynomial F) (RatPoly F) P /
      algebraMap (Polynomial F) (RatPoly F) Q) :
    tVal x = (P.natTrailingDegree : ℤ) - (Q.natTrailingDegree : ℤ) := by
  unfold tVal
  dsimp only
  set P₀ := (exists_poly_div x).choose
  set Q₀ := (exists_poly_div x).choose_spec.choose
  have hspec := (exists_poly_div x).choose_spec.choose_spec
  have hP₀ : P₀ ≠ 0 := hspec.1
  have hQ₀ : Q₀ ≠ 0 := hspec.2.1
  have hx₀ : (x : RatPoly F) = algebraMap (Polynomial F) (RatPoly F) P₀ /
      algebraMap (Polynomial F) (RatPoly F) Q₀ := hspec.2.2
  have hinj := IsFractionRing.injective (Polynomial F) (RatPoly F)
  have hQ0' : algebraMap (Polynomial F) (RatPoly F) Q ≠ 0 := fun h => hQ (hinj (by simpa using h))
  have hQ₀' : algebraMap (Polynomial F) (RatPoly F) Q₀ ≠ 0 := fun h => hQ₀ (hinj (by simpa using h))
  have heq : P₀ * Q = P * Q₀ := by
    apply hinj
    rw [map_mul, map_mul]
    have hdiv : algebraMap (Polynomial F) (RatPoly F) P₀ / algebraMap (Polynomial F) (RatPoly F) Q₀ =
        algebraMap (Polynomial F) (RatPoly F) P / algebraMap (Polynomial F) (RatPoly F) Q :=
      hx₀.symm.trans hx
    rwa [div_eq_div_iff hQ₀' hQ0'] at hdiv
  have hdeg := congrArg Polynomial.natTrailingDegree heq
  rw [Polynomial.natTrailingDegree_mul hP₀ hQ, Polynomial.natTrailingDegree_mul hP hQ₀] at hdeg
  change (P₀.natTrailingDegree : ℤ) - (Q₀.natTrailingDegree : ℤ) =
    (P.natTrailingDegree : ℤ) - (Q.natTrailingDegree : ℤ)
  omega

private theorem tRes_eq_of_div {x : (RatPoly F)ˣ} {P Q : Polynomial F}
    (_hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : (x : RatPoly F) = algebraMap (Polynomial F) (RatPoly F) P /
      algebraMap (Polynomial F) (RatPoly F) Q) :
    (tRes x : F) = P.trailingCoeff / Q.trailingCoeff := by
  unfold tRes
  simp only [Units.val_mk0]
  set P₀ := (exists_poly_div x).choose
  set Q₀ := (exists_poly_div x).choose_spec.choose
  have hspec := (exists_poly_div x).choose_spec.choose_spec
  have hQ₀ : Q₀ ≠ 0 := hspec.2.1
  have hx₀ : (x : RatPoly F) = algebraMap (Polynomial F) (RatPoly F) P₀ /
      algebraMap (Polynomial F) (RatPoly F) Q₀ := hspec.2.2
  have hinj := IsFractionRing.injective (Polynomial F) (RatPoly F)
  have hQ0' : algebraMap (Polynomial F) (RatPoly F) Q ≠ 0 := fun h => hQ (hinj (by simpa using h))
  have hQ₀' : algebraMap (Polynomial F) (RatPoly F) Q₀ ≠ 0 := fun h => hQ₀ (hinj (by simpa using h))
  have heq : P₀ * Q = P * Q₀ := by
    apply hinj
    rw [map_mul, map_mul]
    have hdiv : algebraMap (Polynomial F) (RatPoly F) P₀ / algebraMap (Polynomial F) (RatPoly F) Q₀ =
        algebraMap (Polynomial F) (RatPoly F) P / algebraMap (Polynomial F) (RatPoly F) Q :=
      hx₀.symm.trans hx
    rwa [div_eq_div_iff hQ₀' hQ0'] at hdiv
  have htc := congrArg Polynomial.trailingCoeff heq
  rw [Polynomial.trailingCoeff_mul, Polynomial.trailingCoeff_mul] at htc
  rw [div_eq_div_iff (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hQ₀)
    (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hQ)]
  exact htc

private theorem tVal_mul (x y : (RatPoly F)ˣ) : tVal (x * y) = tVal x + tVal y := by
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hx⟩ := exists_poly_div x
  obtain ⟨P₂, Q₂, hP₂, hQ₂, hy⟩ := exists_poly_div y
  have hxy : ((x * y : (RatPoly F)ˣ) : RatPoly F) =
      algebraMap (Polynomial F) (RatPoly F) (P₁ * P₂) /
        algebraMap (Polynomial F) (RatPoly F) (Q₁ * Q₂) := by
    rw [Units.val_mul, hx, hy, map_mul, map_mul, div_mul_div_comm]
  rw [tVal_eq_of_div (mul_ne_zero hP₁ hP₂) (mul_ne_zero hQ₁ hQ₂) hxy,
    tVal_eq_of_div hP₁ hQ₁ hx, tVal_eq_of_div hP₂ hQ₂ hy,
    Polynomial.natTrailingDegree_mul hP₁ hP₂, Polynomial.natTrailingDegree_mul hQ₁ hQ₂]
  push_cast
  ring

private theorem tRes_mul (x y : (RatPoly F)ˣ) : tRes (x * y) = tRes x * tRes y := by
  apply Units.ext
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hx⟩ := exists_poly_div x
  obtain ⟨P₂, Q₂, hP₂, hQ₂, hy⟩ := exists_poly_div y
  have hxy : ((x * y : (RatPoly F)ˣ) : RatPoly F) =
      algebraMap (Polynomial F) (RatPoly F) (P₁ * P₂) /
        algebraMap (Polynomial F) (RatPoly F) (Q₁ * Q₂) := by
    rw [Units.val_mul, hx, hy, map_mul, map_mul, div_mul_div_comm]
  rw [Units.val_mul, tRes_eq_of_div (mul_ne_zero hP₁ hP₂) (mul_ne_zero hQ₁ hQ₂) hxy,
    tRes_eq_of_div hP₁ hQ₁ hx, tRes_eq_of_div hP₂ hQ₂ hy,
    Polynomial.trailingCoeff_mul, Polynomial.trailingCoeff_mul, div_mul_div_comm]

private theorem tVal_const (c : Fˣ) :
    tVal (Units.map (constHom F).toMonoidHom c) = 0 := by
  have hC : Polynomial.C (c : F) ≠ 0 := Polynomial.C_ne_zero.mpr c.ne_zero
  have hdiv : ((Units.map (constHom F).toMonoidHom c : (RatPoly F)ˣ) : RatPoly F) =
      algebraMap (Polynomial F) (RatPoly F) (Polynomial.C (c : F)) /
        algebraMap (Polynomial F) (RatPoly F) 1 := by
    simp [constHom]
  rw [tVal_eq_of_div hC one_ne_zero hdiv]
  simp

private theorem tRes_const (c : Fˣ) :
    tRes (Units.map (constHom F).toMonoidHom c) = c := by
  apply Units.ext
  have hC : Polynomial.C (c : F) ≠ 0 := Polynomial.C_ne_zero.mpr c.ne_zero
  have hdiv : ((Units.map (constHom F).toMonoidHom c : (RatPoly F)ˣ) : RatPoly F) =
      algebraMap (Polynomial F) (RatPoly F) (Polynomial.C (c : F)) /
        algebraMap (Polynomial F) (RatPoly F) 1 := by
    simp [constHom]
  rw [tRes_eq_of_div hC one_ne_zero hdiv, Polynomial.trailingCoeff,
    Polynomial.natTrailingDegree_C, Polynomial.coeff_C_zero, Polynomial.trailingCoeff,
    Polynomial.natTrailingDegree_one, Polynomial.coeff_one_zero, div_one]

private theorem tVal_varX : tVal (varXUnit F) = 1 := by
  have hdiv : ((varXUnit F : (RatPoly F)ˣ) : RatPoly F) =
      algebraMap (Polynomial F) (RatPoly F) Polynomial.X /
        algebraMap (Polynomial F) (RatPoly F) 1 := by
    simp [varXUnit, varX]
  rw [tVal_eq_of_div Polynomial.X_ne_zero one_ne_zero hdiv,
    Polynomial.natTrailingDegree_X, Polynomial.natTrailingDegree_one]
  norm_num

private theorem tRes_varX : tRes (varXUnit F) = 1 := by
  apply Units.ext
  have hdiv : ((varXUnit F : (RatPoly F)ˣ) : RatPoly F) =
      algebraMap (Polynomial F) (RatPoly F) Polynomial.X /
        algebraMap (Polynomial F) (RatPoly F) 1 := by
    simp [varXUnit, varX]
  rw [tRes_eq_of_div Polynomial.X_ne_zero one_ne_zero hdiv, Polynomial.trailingCoeff,
    Polynomial.natTrailingDegree_X, Polynomial.coeff_X_one, Polynomial.trailingCoeff,
    Polynomial.natTrailingDegree_one, Polynomial.coeff_one_zero, div_one, Units.val_one]

/-- Case split for `tVal` and `tRes` under the Steinberg condition `x + y = 1`. -/
private theorem steinberg_cases (x y : (RatPoly F)ˣ) (hxy : (x : RatPoly F) + (y : RatPoly F) = 1) :
    (tVal y = 0 ∧ tRes y = 1) ∨
    (tVal x = 0 ∧ tRes x = 1) ∨
    (tVal x = 0 ∧ tVal y = 0 ∧ (tRes x : F) + (tRes y : F) = 1) ∨
    (tVal x = tVal y ∧ tRes y = -tRes x) := by
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hx⟩ := exists_poly_div x
  obtain ⟨P₂, Q₂, hP₂, hQ₂, hy⟩ := exists_poly_div y
  let A := P₁ * Q₂
  let B := P₂ * Q₁
  let Q := Q₁ * Q₂
  have hA : A ≠ 0 := mul_ne_zero hP₁ hQ₂
  have hB : B ≠ 0 := mul_ne_zero hP₂ hQ₁
  have hQ : Q ≠ 0 := mul_ne_zero hQ₁ hQ₂
  have hinj := IsFractionRing.injective (Polynomial F) (RatPoly F)
  have hQ₁' : algebraMap (Polynomial F) (RatPoly F) Q₁ ≠ 0 := fun h => hQ₁ (hinj (by simpa using h))
  have hQ₂' : algebraMap (Polynomial F) (RatPoly F) Q₂ ≠ 0 := fun h => hQ₂ (hinj (by simpa using h))
  have hQ' : algebraMap (Polynomial F) (RatPoly F) Q ≠ 0 := fun h => hQ (hinj (by simpa using h))
  have hx' : (x : RatPoly F) =
      algebraMap (Polynomial F) (RatPoly F) A / algebraMap (Polynomial F) (RatPoly F) Q := by
    rw [hx]
    simp only [A, Q, map_mul]
    rw [mul_div_mul_right _ _ hQ₂']
  have hy' : (y : RatPoly F) =
      algebraMap (Polynomial F) (RatPoly F) B / algebraMap (Polynomial F) (RatPoly F) Q := by
    rw [hy]
    simp only [B, Q, map_mul]
    rw [mul_comm (algebraMap (Polynomial F) (RatPoly F) Q₁), mul_div_mul_right _ _ hQ₁']
  have hABQ : A + B = Q := by
    apply hinj
    rw [map_add]
    have hsum : (algebraMap (Polynomial F) (RatPoly F) A +
        algebraMap (Polynomial F) (RatPoly F) B) /
        algebraMap (Polynomial F) (RatPoly F) Q = 1 := by
      rw [add_div, ← hx', ← hy', hxy]
    rwa [div_eq_one_iff_eq hQ'] at hsum
  have hvx := tVal_eq_of_div hA hQ hx'
  have hvy := tVal_eq_of_div hB hQ hy'
  have hrx := tRes_eq_of_div hA hQ hx'
  have hry := tRes_eq_of_div hB hQ hy'
  have htcQ : Q.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hQ
  have case_gt : ∀ (U V : Polynomial F), U ≠ 0 → V ≠ 0 → U + V = Q →
      Q.natTrailingDegree < U.natTrailingDegree →
      V.natTrailingDegree = Q.natTrailingDegree ∧ V.trailingCoeff = Q.trailingCoeff := by
    intro U V _ hV hUV hlt
    have hVcoeff : ∀ k < Q.natTrailingDegree, V.coeff k = 0 := by
      intro k hk
      have hQ0 := Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk
      have hU0 := Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk.trans hlt)
      have hc := congrArg (fun p : Polynomial F => p.coeff k) hUV
      rw [Polynomial.coeff_add, hU0, zero_add] at hc
      exact hc.trans hQ0
    have hVeq : V.coeff Q.natTrailingDegree = Q.trailingCoeff := by
      have hU0 := Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt
      have hc := congrArg (fun p : Polynomial F => p.coeff Q.natTrailingDegree) hUV
      rw [Polynomial.coeff_add, hU0, zero_add] at hc
      exact hc
    have hVdeg : V.natTrailingDegree = Q.natTrailingDegree := by
      apply le_antisymm
      · exact Polynomial.natTrailingDegree_le_of_ne_zero (hVeq.symm ▸ htcQ)
      · by_contra hlt'
        push Not at hlt'
        exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hV
          (hVcoeff V.natTrailingDegree hlt')
    refine ⟨hVdeg, ?_⟩
    rw [Polynomial.trailingCoeff, hVdeg]
    exact hVeq
  by_cases h1 : Q.natTrailingDegree < A.natTrailingDegree
  · obtain ⟨hdB, htcB⟩ := case_gt A B hA hB hABQ h1
    left
    refine ⟨by omega, Units.ext ?_⟩
    rw [hry, htcB, div_self htcQ, Units.val_one]
  by_cases h2 : Q.natTrailingDegree < B.natTrailingDegree
  · obtain ⟨hdA, htcA⟩ := case_gt B A hB hA (add_comm A B ▸ hABQ) h2
    right; left
    refine ⟨by omega, Units.ext ?_⟩
    rw [hrx, htcA, div_self htcQ, Units.val_one]
  by_cases h3 : A.natTrailingDegree = Q.natTrailingDegree ∧ B.natTrailingDegree = Q.natTrailingDegree
  · right; right; left
    refine ⟨by omega, by omega, ?_⟩
    rw [hrx, hry, ← add_div]
    have hc := congrArg (fun p : Polynomial F => p.coeff Q.natTrailingDegree) hABQ
    rw [Polynomial.coeff_add] at hc
    have hAc : A.coeff Q.natTrailingDegree = A.trailingCoeff := by
      rw [Polynomial.trailingCoeff, h3.1]
    have hBc : B.coeff Q.natTrailingDegree = B.trailingCoeff := by
      rw [Polynomial.trailingCoeff, h3.2]
    rw [hAc, hBc] at hc
    rw [hc, ← Polynomial.trailingCoeff, div_self htcQ]
  · right; right; right
    have hmin_lt : min A.natTrailingDegree B.natTrailingDegree < Q.natTrailingDegree := by
      omega
    set d := min A.natTrailingDegree B.natTrailingDegree
    have hQd0 : Q.coeff d = 0 := Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hmin_lt
    have hcd := congrArg (fun p : Polynomial F => p.coeff d) hABQ
    rw [Polynomial.coeff_add, hQd0] at hcd
    have hdA : A.natTrailingDegree = d := by
      rcases le_total A.natTrailingDegree B.natTrailingDegree with hle | hle
      · exact (min_eq_left hle).symm
      · have hdB : B.natTrailingDegree = d := (min_eq_right hle).symm
        have hBd : B.coeff d ≠ 0 := by
          rw [← hdB]
          exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hB
        have hAd : A.coeff d ≠ 0 := by
          intro h0
          rw [h0, zero_add] at hcd
          exact hBd hcd
        exact le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hAd) (min_le_left _ _)
    have hdB : B.natTrailingDegree = d := by
      rcases le_total B.natTrailingDegree A.natTrailingDegree with hle | hle
      · exact (min_eq_right hle).symm
      · have hAd : A.coeff d ≠ 0 := by
          rw [← hdA]
          exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hA
        have hBd : B.coeff d ≠ 0 := by
          intro h0
          rw [h0, add_zero] at hcd
          exact hAd hcd
        exact le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hBd) (min_le_right _ _)
    refine ⟨by omega, Units.ext ?_⟩
    rw [Units.val_neg, hrx, hry, ← neg_div]
    congr 1
    have hAc : A.coeff d = A.trailingCoeff := by rw [Polynomial.trailingCoeff, hdA]
    have hBc : B.coeff d = B.trailingCoeff := by rw [Polynomial.trailingCoeff, hdB]
    rw [hAc, hBc] at hcd
    exact eq_neg_of_add_eq_zero_right hcd

end TAdic

/- ### Section 4: The Milnor residue ring homomorphism `K^M_*(F(t))/p → SkewDual (signAut F p)` -/

section ResidueMap

variable (F : Type*) [Field F] (p : ℕ)

private noncomputable def residGenHom :
    Additive (RatPoly F)ˣ →+ SkewDual (signAut F p) where
  toFun x := ⟨MilnorK.of p (tRes x.toMul), (tVal x.toMul : MilnorK F p)⟩
  map_zero' := by
    apply SkewDual.ext
    · change MilnorK.of p (tRes (1 : (RatPoly F)ˣ)) = 0
      have h1 : tRes (1 : (RatPoly F)ˣ) = 1 := by
        have := tRes_mul (1 : (RatPoly F)ˣ) 1
        simpa using this.symm
      rw [h1, MilnorK.of_one]
    · change (tVal (1 : (RatPoly F)ˣ) : MilnorK F p) = 0
      have h1 : tVal (1 : (RatPoly F)ˣ) = 0 := by
        have hmul := tVal_mul (1 : (RatPoly F)ˣ) 1
        rw [mul_one] at hmul
        omega
      rw [h1, Int.cast_zero]
  map_add' x y := by
    apply SkewDual.ext
    · change MilnorK.of p (tRes (x.toMul * y.toMul)) =
        MilnorK.of p (tRes x.toMul) + MilnorK.of p (tRes y.toMul)
      rw [tRes_mul, MilnorK.of_mul]
    · change (tVal (x.toMul * y.toMul) : MilnorK F p) =
        (tVal x.toMul : MilnorK F p) + (tVal y.toMul : MilnorK F p)
      rw [tVal_mul, Int.cast_add]

private noncomputable def residRingHom (hneg : MilnorK.of p (-1 : Fˣ) = 0) :
    MilnorK (RatPoly F) p →+* SkewDual (signAut F p) :=
  RingQuot.lift
    ⟨(TensorAlgebra.lift ℤ (residGenHom F p).toIntLinearMap).toRingHom, by
      intro x y h
      cases h with
      | steinberg a b hab =>
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, lift_ι_apply,
          AddMonoidHom.coe_toIntLinearMap, map_zero]
        change (⟨MilnorK.of p (tRes a), (tVal a : MilnorK F p)⟩ : SkewDual (signAut F p)) *
          ⟨MilnorK.of p (tRes b), (tVal b : MilnorK F p)⟩ = 0
        rcases steinberg_cases a b hab with ⟨hvb, hrb⟩ | ⟨hva, hra⟩ | ⟨hva, hvb, hrab⟩ | ⟨hvab, hrab⟩
        · apply SkewDual.ext
          · simp [hrb]
          · simp [hvb, hrb]
        · apply SkewDual.ext
          · simp [hra]
          · simp [hva, hra]
        · apply SkewDual.ext
          · simp [MilnorK.of_mul_of_eq_zero p (tRes a) (tRes b) hrab]
          · simp [hva, hvb]
        · apply SkewDual.ext
          · simp [hrab, of_mul_of_neg]
          · simp only [SkewDual.mul_snd, signAut_of, SkewDual.zero_snd, hvab, hrab]
            have hneg_res : MilnorK.of p (-tRes a) = MilnorK.of p (tRes a) := by
              rw [show -tRes a = (-1 : Fˣ) * tRes a by simp, MilnorK.of_mul, hneg, zero_add]
            rw [hneg_res, ← zsmul_eq_mul', ← zsmul_eq_mul, smul_neg, add_neg_cancel]
      | natCast =>
        simp only [AlgHom.toRingHom_eq_coe, map_natCast, map_zero]
        apply SkewDual.ext <;> simp⟩

@[simp]
private theorem residRingHom_of (hneg : MilnorK.of p (-1 : Fˣ) = 0) (a : (RatPoly F)ˣ) :
    residRingHom F p hneg (MilnorK.of p a) = ⟨MilnorK.of p (tRes a), (tVal a : MilnorK F p)⟩ := by
  simp [residRingHom, residGenHom, MilnorK.of, RingQuot.lift_mkRingHom_apply]

private theorem residRingHom_mapConst (hneg : MilnorK.of p (-1 : Fˣ) = 0) (x : MilnorK F p) :
    residRingHom F p hneg (mapRingHom (constHom F) p x) = SkewDual.inlRingHom (signAut F p) x := by
  change ((residRingHom F p hneg).comp (mapRingHom (constHom F) p)) x =
    SkewDual.inlRingHom (signAut F p) x
  refine milnorK_hom_ext _ _ (fun a => ?_) x
  simp only [RingHom.comp_apply, mapRingHom_of, residRingHom_of,
    tRes_const, tVal_const, Int.cast_zero]
  rfl

private theorem residRingHom_varX (hneg : MilnorK.of p (-1 : Fˣ) = 0) :
    residRingHom F p hneg (MilnorK.of p (varXUnit F)) = ⟨0, 1⟩ := by
  rw [residRingHom_of, tRes_varX, tVal_varX, MilnorK.of_one, Int.cast_one]

private theorem residRingHom_lift_snd (hneg : MilnorK.of p (-1 : Fˣ) = 0) (x : MilnorK F p) :
    (residRingHom F p hneg (mapRingHom (constHom F) p x * MilnorK.of p (varXUnit F))).snd = x := by
  rw [map_mul, residRingHom_mapConst, residRingHom_varX]
  simp [SkewDual.inlRingHom]

private theorem lift_mem_grade {n : ℕ} {x : MilnorK F p} (hx : x ∈ MilnorK.grade F p n) :
    mapRingHom (constHom F) p x * MilnorK.of p (varXUnit F) ∈
      MilnorK.grade (RatPoly F) p (n + 1) := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, rfl⟩
    rw [mapRingHom_symbol, ← symbol_snoc]
    exact MilnorK.symbol_mem_grade (RatPoly F) p _
  · simp
  · intro a b _ _ ha hb
    rw [map_add, add_mul]
    exact add_mem ha hb
  · intro a _ ha
    rw [map_neg, mk_neg_mul]
    exact neg_mem ha

private theorem residRingHom_symbol_fst (hneg : MilnorK.of p (-1 : Fˣ) = 0) :
    ∀ {m : ℕ} (f : Fin m → (RatPoly F)ˣ),
      (residRingHom F p hneg (MilnorK.symbol p f)).fst =
        MilnorK.symbol p (fun i => tRes (f i))
  | 0, f => by simp
  | m + 1, f => by
    rw [MilnorK.symbol_succ, map_mul, SkewDual.mul_fst, residRingHom_of,
      residRingHom_symbol_fst hneg (fun i => f i.succ), MilnorK.symbol_succ]

private theorem residRingHom_symbol_snd (hneg : MilnorK.of p (-1 : Fˣ) = 0) :
    ∀ (m : ℕ) (f : Fin (m + 1) → (RatPoly F)ˣ),
      ∃ (c : Fin (m + 1) → ℤ) (b : Fin (m + 1) → Fin m → Fˣ),
        (residRingHom F p hneg (MilnorK.symbol p f)).snd =
          ∑ r : Fin (m + 1), c r • MilnorK.symbol p (b r)
  | 0, f => by
    refine ⟨fun _ => tVal (f 0), fun _ => Fin.elim0, ?_⟩
    simp [MilnorK.symbol_one, zsmul_eq_mul]
  | m + 1, f => by
    obtain ⟨c, b, hcb⟩ := residRingHom_symbol_snd hneg m (fun i => f i.succ)
    refine ⟨Fin.cons (tVal (f 0) * (-1 : ℤ) ^ (m + 1)) c,
      Fin.cons (fun i => tRes (f i.succ)) (fun r => Fin.cons (tRes (f 0)) (b r)), ?_⟩
    rw [MilnorK.symbol_succ, map_mul, SkewDual.mul_snd, residRingHom_of, hcb,
      residRingHom_symbol_fst, signAut_symbol, Finset.mul_sum, add_comm]
    symm
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    congr 1
    · rw [← zsmul_eq_mul, smul_smul]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [MilnorK.symbol_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [zsmul_eq_mul', zsmul_eq_mul', mul_assoc]

private theorem zsmul_symbol_eq_symbol {n : ℕ} (hn : 0 < n) (c : ℤ) (b : Fin n → Fˣ) :
    ∃ b' : Fin n → Fˣ, c • MilnorK.symbol p b = MilnorK.symbol p b' := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  refine ⟨Fin.cons (b 0 ^ c) (fun i => b i.succ), ?_⟩
  rw [MilnorK.symbol_succ p b, MilnorK.symbol_succ p (Fin.cons _ _)]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [of_zpow, zsmul_eq_mul, zsmul_eq_mul, mul_assoc]

/-- Descent of symbol length bounds from `F(t)` in degree `n + 1` to `F` in degree `n`. -/
private theorem descent_ratPoly {n B : ℕ} (hn : 0 < n) (hneg : MilnorK.of p (-1 : Fˣ) = 0)
    (hB : B ∈ MilnorK.symbolLengthBounds (RatPoly F) p (n + 1)) :
    (n + 1) * B ∈ MilnorK.symbolLengthBounds F p n := by
  intro x hx
  have hy : mapRingHom (constHom F) p x * MilnorK.of p (varXUnit F) ∈
      MilnorK.grade (RatPoly F) p (n + 1) := lift_mem_grade F p hx
  obtain ⟨k, hk, s, hs⟩ := hB _ hy
  have hx_eq : x = ∑ j : Fin k, (residRingHom F p hneg (MilnorK.symbol p (s j))).snd := by
    have h1 := congrArg (SkewDual.sndAddHom (signAut F p) ∘ residRingHom F p hneg) hs
    simp only [Function.comp_apply] at h1
    change (residRingHom F p hneg (mapRingHom (constHom F) p x * MilnorK.of p (varXUnit F))).snd =
      SkewDual.sndAddHom (signAut F p) (residRingHom F p hneg (∑ i, MilnorK.symbol p (s i))) at h1
    rw [residRingHom_lift_snd, map_sum, map_sum] at h1
    exact h1
  have hterm : ∀ j : Fin k, ∃ g : Fin (n + 1) → Fin n → Fˣ,
      (residRingHom F p hneg (MilnorK.symbol p (s j))).snd =
        ∑ r : Fin (n + 1), MilnorK.symbol p (g r) := by
    intro j
    obtain ⟨c, b, hcb⟩ := residRingHom_symbol_snd F p hneg n (s j)
    choose b' hb' using fun r => zsmul_symbol_eq_symbol F p hn (c r) (b r)
    refine ⟨b', hcb.trans (Finset.sum_congr rfl fun r _ => hb' r)⟩
  choose g hg using hterm
  let e : Fin k × Fin (n + 1) ≃ Fin (k * (n + 1)) := finProdFinEquiv
  refine ⟨k * (n + 1), ?_, fun idx => g (e.symm idx).1 (e.symm idx).2, ?_⟩
  · calc k * (n + 1) ≤ B * (n + 1) := Nat.mul_le_mul_right _ hk
      _ = (n + 1) * B := Nat.mul_comm _ _
  · rw [hx_eq]
    calc ∑ j : Fin k, (residRingHom F p hneg (MilnorK.symbol p (s j))).snd
        = ∑ j : Fin k, ∑ r : Fin (n + 1), MilnorK.symbol p (g j r) :=
          Finset.sum_congr rfl fun j _ => hg j
      _ = ∑ q : Fin k × Fin (n + 1), MilnorK.symbol p (g q.1 q.2) :=
          (Fintype.sum_prod_type (fun q : Fin k × Fin (n + 1) => MilnorK.symbol p (g q.1 q.2))).symm
      _ = ∑ idx : Fin (k * (n + 1)), MilnorK.symbol p (g (e.symm idx).1 (e.symm idx).2) := by
          refine Fintype.sum_equiv e _ _ fun q => ?_
          simp

end ResidueMap

/- ### Section 5: Field isomorphism `MvRatFunc (Fin (m + 1)) ℂ ≃+* RatPoly (MvRatFunc (Fin m) ℂ)` -/

section MvRatFuncIso

private noncomputable def mvRatFuncSuccEquiv (m : ℕ) :
    MvRatFunc (Fin (m + 1)) ℂ ≃+* RatPoly (MvRatFunc (Fin m) ℂ) := by
  let R0 := MvPolynomial (Fin m) ℂ
  let R1 := MvPolynomial (Fin (m + 1)) ℂ
  let F := MvRatFunc (Fin m) ℂ
  let E := MvRatFunc (Fin (m + 1)) ℂ
  let K := RatPoly F
  let fwdBase : R1 →+* K :=
    (algebraMap (Polynomial F) K).comp
      ((Polynomial.mapRingHom (algebraMap R0 F)).comp (MvPolynomial.finSuccEquiv ℂ m).toRingHom)
  have hfwdBase_inj : Function.Injective fwdBase :=
    (IsFractionRing.injective (Polynomial F) K).comp
      ((Polynomial.map_injective _ (IsFractionRing.injective R0 F)).comp
        (MvPolynomial.finSuccEquiv ℂ m).injective)
  let fwd : E →+* K := IsFractionRing.lift hfwdBase_inj
  let incR : R0 →+* E :=
    (algebraMap R1 E).comp (MvPolynomial.rename Fin.succ).toRingHom
  have hincR_inj : Function.Injective incR :=
    (IsFractionRing.injective R1 E).comp (MvPolynomial.rename_injective _ (Fin.succ_injective m))
  let incF : F →+* E := IsFractionRing.lift hincR_inj
  let x0 : E := algebraMap R1 E (MvPolynomial.X 0)
  let bwdPoly : Polynomial F →+* E := Polynomial.eval₂RingHom incF x0
  have hfin_C : ∀ c : ℂ, MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.C c) =
      Polynomial.C (MvPolynomial.C c) := fun c => by
    have h : (MvPolynomial.finSuccEquiv ℂ m).symm (Polynomial.C (MvPolynomial.C c)) =
        MvPolynomial.C c := by
      simpa [RingHom.comp_apply] using
        RingHom.congr_fun (MvPolynomial.finSuccEquiv_comp_C_eq_C (R := ℂ) m) c
    simpa using (congrArg (MvPolynomial.finSuccEquiv ℂ m) h).symm
  have hfin_rename : ∀ p : R0,
      MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
    have hhom : ((MvPolynomial.finSuccEquiv ℂ m).toRingHom.comp
        (MvPolynomial.rename Fin.succ).toRingHom) = (Polynomial.C : R0 →+* Polynomial R0) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simpa [RingHom.comp_apply] using hfin_C c
      · intro j
        change (MvPolynomial.finSuccEquiv ℂ m) (MvPolynomial.rename Fin.succ (MvPolynomial.X j)) =
          Polynomial.C (MvPolynomial.X j)
        rw [MvPolynomial.rename_X]
        exact MvPolynomial.finSuccEquiv_X_succ
    intro p
    exact RingHom.congr_fun hhom p
  have hfwd_incF : fwd.comp incF = constHom F := by
    apply IsFractionRing.ringHom_ext (A := R0)
    intro p
    have h1 : incF (algebraMap R0 F p) = algebraMap R1 E (MvPolynomial.rename Fin.succ p) :=
      IsFractionRing.lift_algebraMap hincR_inj p
    simp only [RingHom.comp_apply, h1, constHom]
    have h2 : fwd (algebraMap R1 E (MvPolynomial.rename Fin.succ p)) =
        fwdBase (MvPolynomial.rename Fin.succ p) :=
      IsFractionRing.lift_algebraMap hfwdBase_inj _
    rw [h2]
    change algebraMap (Polynomial F) K
        (Polynomial.map (algebraMap R0 F) (MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.rename Fin.succ p))) =
      algebraMap (Polynomial F) K (Polynomial.C (algebraMap R0 F p))
    rw [hfin_rename, Polynomial.map_C]
  have hfwd_x0 : fwd x0 = varX F := by
    change fwd (algebraMap R1 E (MvPolynomial.X 0)) = _
    rw [IsFractionRing.lift_algebraMap hfwdBase_inj]
    change algebraMap (Polynomial F) K
        (Polynomial.map (algebraMap R0 F) (MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.X 0))) =
      algebraMap (Polynomial F) K Polynomial.X
    rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
  have hfwd_bwdPoly : fwd.comp bwdPoly = algebraMap (Polynomial F) K := by
    apply Polynomial.ringHom_ext
    · intro a
      have := RingHom.congr_fun hfwd_incF a
      simpa [bwdPoly, constHom] using this
    · simpa [bwdPoly, varX] using hfwd_x0
  have hbwdPoly_inj : Function.Injective bwdPoly := by
    have hinj : Function.Injective (fwd ∘ bwdPoly) := by
      change Function.Injective (fwd.comp bwdPoly)
      rw [hfwd_bwdPoly]
      exact IsFractionRing.injective (Polynomial F) K
    exact Function.Injective.of_comp hinj
  let bwd : K →+* E := IsFractionRing.lift hbwdPoly_inj
  have hfwd_bwd : fwd.comp bwd = RingHom.id K := by
    apply IsFractionRing.ringHom_ext (A := Polynomial F)
    intro q
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [IsFractionRing.lift_algebraMap hbwdPoly_inj]
    exact RingHom.congr_fun hfwd_bwdPoly q
  have hbwd_fwd : bwd.comp fwd = RingHom.id E := by
    apply IsFractionRing.ringHom_ext (A := R1)
    have hhom : ((bwd.comp fwd).comp (algebraMap R1 E)) =
        ((RingHom.id E).comp (algebraMap R1 E)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [IsFractionRing.lift_algebraMap hfwdBase_inj]
        have hC : fwdBase (MvPolynomial.C c) =
            algebraMap (Polynomial F) K (Polynomial.C (algebraMap R0 F (MvPolynomial.C c))) := by
          change algebraMap (Polynomial F) K
              (Polynomial.map (algebraMap R0 F) (MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.C c))) = _
          rw [hfin_C, Polynomial.map_C]
        rw [hC, IsFractionRing.lift_algebraMap hbwdPoly_inj]
        change Polynomial.eval₂ incF x0 (Polynomial.C (algebraMap R0 F (MvPolynomial.C c))) = _
        rw [Polynomial.eval₂_C, IsFractionRing.lift_algebraMap hincR_inj]
        change algebraMap R1 E (MvPolynomial.rename Fin.succ (MvPolynomial.C c)) =
          algebraMap R1 E (MvPolynomial.C c)
        rw [MvPolynomial.rename_C]
      · intro i
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [IsFractionRing.lift_algebraMap hfwdBase_inj]
        refine Fin.cases ?_ ?_ i
        · have hX0 : fwdBase (MvPolynomial.X 0) =
              algebraMap (Polynomial F) K Polynomial.X := by
            change algebraMap (Polynomial F) K
                (Polynomial.map (algebraMap R0 F) (MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.X 0))) = _
            rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
          rw [hX0, IsFractionRing.lift_algebraMap hbwdPoly_inj]
          simp [bwdPoly, x0]
        · intro j
          have hXj : fwdBase (MvPolynomial.X j.succ) =
              algebraMap (Polynomial F) K (Polynomial.C (algebraMap R0 F (MvPolynomial.X j))) := by
            change algebraMap (Polynomial F) K
                (Polynomial.map (algebraMap R0 F) (MvPolynomial.finSuccEquiv ℂ m (MvPolynomial.X j.succ))) = _
            rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
          rw [hXj, IsFractionRing.lift_algebraMap hbwdPoly_inj]
          change Polynomial.eval₂ incF x0 (Polynomial.C (algebraMap R0 F (MvPolynomial.X j))) = _
          rw [Polynomial.eval₂_C, IsFractionRing.lift_algebraMap hincR_inj]
          change algebraMap R1 E (MvPolynomial.rename Fin.succ (MvPolynomial.X j)) =
            algebraMap R1 E (MvPolynomial.X j.succ)
          rw [MvPolynomial.rename_X]
    intro x
    exact RingHom.congr_fun hhom x
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := RingHom.congr_fun hbwd_fwd
      right_inv := RingHom.congr_fun hfwd_bwd
      map_mul' := fwd.map_mul
      map_add' := fwd.map_add }

end MvRatFuncIso

end OMA.SymbolLengthMilnorKTheoryR2H1

theorem OMA.solution :
    OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R2.H1 := by
  intro m n p B hn hp hB
  let e := OMA.SymbolLengthMilnorKTheoryR2H1.mvRatFuncSuccEquiv m
  have hB' : B ∈ MilnorK.symbolLengthBounds
      (OMA.SymbolLengthMilnorKTheoryR2H1.RatPoly (MvRatFunc (Fin m) ℂ)) p (n + 1) :=
    OMA.SymbolLengthMilnorKTheoryR2H1.symbolLengthBounds_of_ringEquiv e hB
  have hneg : MilnorK.of p (-1 : (MvRatFunc (Fin m) ℂ)ˣ) = 0 :=
    OMA.SymbolLengthMilnorKTheoryR2H1.of_neg_one_eq_zero_of_complex (MvRatFunc (Fin m) ℂ) hp.pos
  exact OMA.SymbolLengthMilnorKTheoryR2H1.descent_ratPoly (MvRatFunc (Fin m) ℂ) p hn hneg hB'
