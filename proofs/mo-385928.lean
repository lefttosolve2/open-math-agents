import OMAStatements.S_mo_385928

/-!
# Disproof of MathOverflow 385928

We refute the claimed isomorphism `Ω[B⁄k]⋆ ≃ₗ[B] (B ⊗[k] K) ⊗[A] Ω[A⁄k]⋆` for `k = ℚ`,
`A = DualNumber ℚ = ℚ[X]/(X²)`, `K = DualNumber ℚ = ℚ[ε]/(ε²)`, and Weil restriction
`B = ℚ[u, v]/(u², u v)` (realized concretely as `Polynomial ℚ × ℚ` with `u = (0, 1)`, `v = (X, 0)`)
with universal map `ι(ε) = u ⊗ 1 + v ⊗ ε`.

Every `ℚ`-derivation `D : B → B` satisfies `u * D(u) = 0` (from `D(u²) = 0`) and `u * D(v) = 0`
(from the `u`-component of `D(u v) = 0`), hence `u` annihilates all of `Ω[B⁄ℚ]⋆`. In contrast, the
`A`-bilinear pairing `ψ(t, φ) = λ(t) * (φ (d ε)).snd` (with `λ(f + g ε) = coeff_u(f) - coeff_v(g)`)
descends to `(B ⊗[ℚ] K) ⊗[A] Ω[A⁄ℚ]⋆ →ₗ[A] ℚ` and evaluates to `1 ≠ 0` on `u • (1 ⊗ₜ φ₀)`.
-/

open scoped TensorProduct

namespace MO385928Disproof

noncomputable section

open Polynomial

/-- Concrete realization of `ℚ[u, v] / (u², u v)` as pairs `(p(v), c)` representing
`p(v) + c u`. -/
structure BRing where
  p : Polynomial ℚ
  u : ℚ

lemma BRing.ext {x y : BRing} (hp : x.p = y.p) (hu : x.u = y.u) : x = y := by
  cases x; cases y; cases hp; cases hu; rfl

instance : Zero BRing := ⟨⟨0, 0⟩⟩
instance : One BRing := ⟨⟨1, 0⟩⟩
instance : Add BRing := ⟨fun x y => ⟨x.p + y.p, x.u + y.u⟩⟩
instance : Neg BRing := ⟨fun x => ⟨-x.p, -x.u⟩⟩
instance : Sub BRing := ⟨fun x y => ⟨x.p - y.p, x.u - y.u⟩⟩
instance : Mul BRing := ⟨fun x y => ⟨x.p * y.p, x.p.coeff 0 * y.u + y.p.coeff 0 * x.u⟩⟩
instance : SMul ℚ BRing := ⟨fun q x => ⟨q • x.p, q * x.u⟩⟩

@[simp] lemma zero_p : (0 : BRing).p = 0 := rfl
@[simp] lemma zero_u : (0 : BRing).u = 0 := rfl
@[simp] lemma one_p : (1 : BRing).p = 1 := rfl
@[simp] lemma one_u : (1 : BRing).u = 0 := rfl
@[simp] lemma add_p (x y : BRing) : (x + y).p = x.p + y.p := rfl
@[simp] lemma add_u (x y : BRing) : (x + y).u = x.u + y.u := rfl
@[simp] lemma neg_p (x : BRing) : (-x).p = -x.p := rfl
@[simp] lemma neg_u (x : BRing) : (-x).u = -x.u := rfl
@[simp] lemma sub_p (x y : BRing) : (x - y).p = x.p - y.p := rfl
@[simp] lemma sub_u (x y : BRing) : (x - y).u = x.u - y.u := rfl
@[simp] lemma mul_p (x y : BRing) : (x * y).p = x.p * y.p := rfl
@[simp] lemma mul_u (x y : BRing) :
    (x * y).u = x.p.coeff 0 * y.u + y.p.coeff 0 * x.u := rfl
@[simp] lemma smul_q_p (q : ℚ) (x : BRing) : (q • x).p = q • x.p := rfl
@[simp] lemma smul_q_u (q : ℚ) (x : BRing) : (q • x).u = q * x.u := rfl

instance : CommRing BRing where
  add_assoc a b c := BRing.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := BRing.ext (zero_add _) (zero_add _)
  add_zero a := BRing.ext (add_zero _) (add_zero _)
  add_comm a b := BRing.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := BRing.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := BRing.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := BRing.ext (mul_assoc _ _ _) (by
    simp only [mul_p, mul_u, Polynomial.mul_coeff_zero]; ring)
  one_mul a := BRing.ext (one_mul _) (by simp [mul_u])
  mul_one a := BRing.ext (mul_one _) (by simp [mul_u])
  zero_mul a := BRing.ext (zero_mul _) (by simp [mul_u])
  mul_zero a := BRing.ext (mul_zero _) (by simp [mul_u])
  left_distrib a b c := BRing.ext (left_distrib _ _ _) (by
    simp only [mul_u, add_p, add_u, Polynomial.coeff_add]; ring)
  right_distrib a b c := BRing.ext (right_distrib _ _ _) (by
    simp only [mul_u, add_p, add_u, Polynomial.coeff_add]; ring)
  mul_comm a b := BRing.ext (mul_comm _ _) (by simp only [mul_u]; ring)

def qToBRing : ℚ →+* BRing where
  toFun q := ⟨Polynomial.C q, 0⟩
  map_one' := BRing.ext (by simp) rfl
  map_mul' a b := BRing.ext (by simp) (by simp [mul_u])
  map_zero' := BRing.ext (by simp) rfl
  map_add' a b := BRing.ext (by simp) (by simp)

instance : Algebra ℚ BRing where
  algebraMap := qToBRing
  smul q x := q • x
  commutes' _ _ := mul_comm _ _
  smul_def' q x := BRing.ext (by simp [qToBRing, Polynomial.smul_eq_C_mul])
    (by simp [qToBRing, mul_u])

@[simp] lemma algebraMap_p (q : ℚ) : (algebraMap ℚ BRing q).p = Polynomial.C q := rfl
@[simp] lemma algebraMap_u (q : ℚ) : (algebraMap ℚ BRing q).u = 0 := rfl

def uEl : BRing := ⟨0, 1⟩
def vEl : BRing := ⟨Polynomial.X, 0⟩

@[simp] lemma uEl_p : uEl.p = 0 := rfl
@[simp] lemma uEl_u : uEl.u = 1 := rfl
@[simp] lemma vEl_p : vEl.p = Polynomial.X := rfl
@[simp] lemma vEl_u : vEl.u = 0 := rfl

lemma uEl_mul (b : BRing) : uEl * b = ⟨0, b.p.coeff 0⟩ :=
  BRing.ext (by simp) (by simp)

lemma uEl_mul_uEl : uEl * uEl = 0 :=
  BRing.ext (by simp) (by simp)

lemma uEl_mul_vEl : uEl * vEl = 0 :=
  BRing.ext (by simp) (by simp)

lemma aeval_vEl (p : Polynomial ℚ) : Polynomial.aeval vEl p = ⟨p, 0⟩ := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, hf, hg]
    exact BRing.ext rfl (by simp)
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    have hpow : ∀ m : ℕ, vEl ^ m = ⟨Polynomial.X ^ m, 0⟩ := by
      intro m
      induction m with
      | zero => exact BRing.ext (by simp) rfl
      | succ m ih =>
        rw [pow_succ, ih]
        exact BRing.ext (by simp [pow_succ]) (by simp [mul_u])
    rw [hpow n]
    exact BRing.ext (by simp [Polynomial.C_mul_X_pow_eq_monomial]) (by simp [mul_u])

lemma bring_decomp (b : BRing) : b = Polynomial.aeval vEl b.p + b.u • uEl := by
  rw [aeval_vEl]
  exact BRing.ext (by simp) (by simp)

/-- `DualNumber ℚ` is finite and free over `ℚ` (rank 2). -/
def dualEquivFin2 : DualNumber ℚ ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun d := ![d.fst, d.snd]
  invFun v := TrivSqZeroExt.inr (v 1) + TrivSqZeroExt.inl (v 0)
  map_add' x y := by
    ext i; fin_cases i <;> simp
  map_smul' q x := by
    ext i; fin_cases i <;> simp
  left_inv x := by
    apply TrivSqZeroExt.ext <;> simp
  right_inv v := by
    ext i; fin_cases i <;> simp

lemma dual_free : Module.Free ℚ (DualNumber ℚ) :=
  Module.Free.of_equiv dualEquivFin2.symm

lemma dual_finite : Module.Finite ℚ (DualNumber ℚ) :=
  Module.Finite.equiv dualEquivFin2.symm

lemma dual_fp : Algebra.FinitePresentation ℚ (DualNumber ℚ) := by
  have : Module.Finite ℚ (DualNumber ℚ) := dual_finite
  have : Algebra.FiniteType ℚ (DualNumber ℚ) := Module.Finite.finiteType (R := ℚ) (DualNumber ℚ)
  exact Algebra.FinitePresentation.of_finiteType.mp this

def iotaGen : BRing ⊗[ℚ] DualNumber ℚ :=
  uEl ⊗ₜ[ℚ] (1 : DualNumber ℚ) + vEl ⊗ₜ[ℚ] DualNumber.eps

lemma iotaGen_sq : iotaGen * iotaGen = 0 := by
  have h1 : iotaGen * iotaGen =
      (uEl * uEl) ⊗ₜ[ℚ] ((1 : DualNumber ℚ) * 1) +
      (uEl * vEl) ⊗ₜ[ℚ] ((1 : DualNumber ℚ) * DualNumber.eps) +
      (vEl * uEl) ⊗ₜ[ℚ] (DualNumber.eps * (1 : DualNumber ℚ)) +
      (vEl * vEl) ⊗ₜ[ℚ] (DualNumber.eps * DualNumber.eps) := by
    simp only [iotaGen, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul]
    abel
  rw [h1, uEl_mul_uEl, uEl_mul_vEl, mul_comm vEl uEl, uEl_mul_vEl, DualNumber.eps_mul_eps]
  simp

/-- Universal map `ι : DualNumber ℚ →ₐ[ℚ] BRing ⊗[ℚ] DualNumber ℚ` sending
`ε ↦ u ⊗ 1 + v ⊗ ε`. -/
def iotaMap : DualNumber ℚ →ₐ[ℚ] BRing ⊗[ℚ] DualNumber ℚ where
  toFun d := d.fst • (1 : BRing ⊗[ℚ] DualNumber ℚ) + d.snd • iotaGen
  map_one' := by simp
  map_mul' x y := by
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, add_mul, mul_add,
      smul_mul_smul_comm, one_mul, mul_one, iotaGen_sq, smul_zero, add_zero, add_smul,
      smul_eq_mul, op_smul_eq_mul]
    abel
  map_zero' := by simp
  map_add' x y := by
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, add_smul]
    abel
  commutes' q := by
    simp [Algebra.algebraMap_eq_smul_one]

lemma iotaMap_eps :
    iotaMap DualNumber.eps =
      uEl ⊗ₜ[ℚ] (1 : DualNumber ℚ) + vEl ⊗ₜ[ℚ] DualNumber.eps := by
  simp [iotaMap, iotaGen, DualNumber.fst_eps, DualNumber.snd_eps]

/-- Coordinate projections on `R ⊗[ℚ] DualNumber ℚ`. -/
def proj0 (R : Type) [CommRing R] [Algebra ℚ R] :
    R ⊗[ℚ] DualNumber ℚ →ₗ[ℚ] R :=
  TensorProduct.lift
    { toFun := fun r =>
        { toFun := fun d => d.fst • r
          map_add' := fun d₁ d₂ => by simp [add_smul]
          map_smul' := fun q d => by simp [mul_smul] }
      map_add' := fun r₁ r₂ => by ext d; simp [smul_add]
      map_smul' := fun q r => by
        ext d
        change d.fst • (q • r) = q • (d.fst • r)
        rw [smul_comm] }

def proj1 (R : Type) [CommRing R] [Algebra ℚ R] :
    R ⊗[ℚ] DualNumber ℚ →ₗ[ℚ] R :=
  TensorProduct.lift
    { toFun := fun r =>
        { toFun := fun d => d.snd • r
          map_add' := fun d₁ d₂ => by simp [add_smul]
          map_smul' := fun q d => by simp [mul_smul] }
      map_add' := fun r₁ r₂ => by ext d; simp [smul_add]
      map_smul' := fun q r => by
        ext d
        change d.snd • (q • r) = q • (d.snd • r)
        rw [smul_comm] }

@[simp] lemma proj0_tmul {R : Type} [CommRing R] [Algebra ℚ R] (r : R) (d : DualNumber ℚ) :
    proj0 R (r ⊗ₜ[ℚ] d) = d.fst • r := rfl

@[simp] lemma proj1_tmul {R : Type} [CommRing R] [Algebra ℚ R] (r : R) (d : DualNumber ℚ) :
    proj1 R (r ⊗ₜ[ℚ] d) = d.snd • r := rfl

lemma dual_decomp (d : DualNumber ℚ) :
    d = d.fst • (1 : DualNumber ℚ) + d.snd • DualNumber.eps := by
  apply TrivSqZeroExt.ext <;> simp

lemma tensor_decomp {R : Type} [CommRing R] [Algebra ℚ R] (t : R ⊗[ℚ] DualNumber ℚ) :
    t = (proj0 R t) ⊗ₜ[ℚ] (1 : DualNumber ℚ) + (proj1 R t) ⊗ₜ[ℚ] DualNumber.eps := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul r d =>
    conv_lhs => rw [dual_decomp d]
    rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    simp
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul]
    conv_lhs => rw [hx, hy]
    abel

lemma proj0_mul {R : Type} [CommRing R] [Algebra ℚ R] (t s : R ⊗[ℚ] DualNumber ℚ) :
    proj0 R (t * s) = proj0 R t * proj0 R s := by
  conv_lhs => rw [tensor_decomp t, tensor_decomp s]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, map_add,
    DualNumber.eps_mul_eps, one_mul, mul_one, proj0_tmul, TrivSqZeroExt.fst_one,
    DualNumber.fst_eps, one_smul, zero_smul, add_zero, TensorProduct.tmul_zero]

lemma proj1_mul {R : Type} [CommRing R] [Algebra ℚ R] (t s : R ⊗[ℚ] DualNumber ℚ) :
    proj1 R (t * s) = proj0 R t * proj1 R s + proj1 R t * proj0 R s := by
  conv_lhs => rw [tensor_decomp t, tensor_decomp s]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, map_add,
    DualNumber.eps_mul_eps, one_mul, mul_one, proj1_tmul, TrivSqZeroExt.snd_one,
    DualNumber.snd_eps, one_smul, zero_smul, zero_add, add_zero, TensorProduct.tmul_zero]
  rw [add_comm]

lemma aeval_mul_ann {R : Type} [CommRing R] [Algebra ℚ R]
    {r₀ r₁ : R} (h01 : r₀ * r₁ = 0) (p : Polynomial ℚ) :
    Polynomial.aeval r₁ p * r₀ = p.coeff 0 • r₀ := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, add_mul, hf, hg, Polynomial.coeff_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial]
    cases n with
    | zero =>
      simp [Algebra.smul_def]
    | succ m =>
      simp only [pow_succ', mul_assoc, Nat.succ_ne_zero, ↓reduceIte, zero_smul]
      have hkill : r₁ * (r₁ ^ m * r₀) = r₁ ^ m * (r₀ * r₁) := by ring
      rw [hkill, h01, mul_zero, mul_zero]

lemma isWeilRestriction_BRing :
    OMA.S_mo_385928.IsWeilRestriction ℚ (DualNumber ℚ) (DualNumber ℚ) BRing iotaMap := by
  intro R _ _
  constructor
  · intro f₁ f₂ h
    have heps := congrArg (fun φ : DualNumber ℚ →ₐ[ℚ] R ⊗[ℚ] DualNumber ℚ => φ DualNumber.eps) h
    simp only [AlgHom.comp_apply, iotaMap_eps, map_add, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply] at heps
    have hu : f₁ uEl = f₂ uEl := by
      have := congrArg (proj0 R) heps
      simpa [DualNumber.fst_eps] using this
    have hv : f₁ vEl = f₂ vEl := by
      have := congrArg (proj1 R) heps
      simpa [DualNumber.snd_eps] using this
    ext b
    rw [bring_decomp b, map_add, map_add, map_smul, map_smul, hu]
    have hpoly : ∀ p : Polynomial ℚ,
        f₁ (Polynomial.aeval vEl p) = f₂ (Polynomial.aeval vEl p) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add x y hx hy => simp [map_add, hx, hy]
      | monomial n a => simp [Polynomial.aeval_monomial, hv]
    rw [hpoly]
  · intro g
    let r₀ : R := proj0 R (g DualNumber.eps)
    let r₁ : R := proj1 R (g DualNumber.eps)
    have hsq : g DualNumber.eps * g DualNumber.eps = 0 := by
      rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    have hr0 : r₀ * r₀ = 0 := by
      have := congrArg (proj0 R) hsq
      simpa [r₀, proj0_mul] using this
    have hr01 : r₀ * r₁ = 0 := by
      have h2 := congrArg (proj1 R) hsq
      simp only [proj1_mul, map_zero] at h2
      have h2' : (2 : ℚ) • (r₀ * r₁) = 0 := by
        have : r₀ * r₁ + r₁ * r₀ = (2 : ℚ) • (r₀ * r₁) := by
          rw [mul_comm r₁ r₀, two_smul]
        rwa [← this]
      have := congrArg (fun z : R => (2⁻¹ : ℚ) • z) h2'
      simpa [smul_smul] using this
    let f : BRing →ₐ[ℚ] R :=
      { toFun := fun b => Polynomial.aeval r₁ b.p + b.u • r₀
        map_one' := by simp
        map_mul' := fun x y => by
          simp only [mul_p, mul_u, map_mul, add_mul, mul_add]
          rw [smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm, hr0, smul_zero, add_zero]
          rw [aeval_mul_ann hr01 x.p, mul_comm r₀ (Polynomial.aeval r₁ y.p),
            aeval_mul_ann hr01 y.p, smul_smul, smul_smul, add_smul, mul_comm (x.p.coeff 0) y.u,
            mul_comm (y.p.coeff 0) x.u]
          abel
        map_zero' := by simp
        map_add' := fun x y => by
          simp only [add_p, add_u, map_add, add_smul]
          abel
        commutes' := fun q => by simp }
    refine ⟨f, ?_⟩
    apply DualNumber.algHom_ext
    simp only [AlgHom.comp_apply, iotaMap_eps, map_add, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply]
    have hfu : f uEl = r₀ := by simp [f]
    have hfv : f vEl = r₁ := by simp [f]
    rw [hfu, hfv, ← tensor_decomp (g DualNumber.eps)]

/-- `uEl` annihilates every `BRing`-linear functional on `Ω[BRing⁄ℚ]`. -/
lemma uEl_smul_lhs_eq_zero (ψ : Module.Dual BRing (Ω[BRing⁄ℚ])) : uEl • ψ = 0 := by
  let D : Derivation ℚ BRing BRing := ψ.compDer (KaehlerDifferential.D ℚ BRing)
  have hDu : uEl * D uEl = 0 := by
    have h0 : D (uEl * uEl) = 0 := by rw [uEl_mul_uEl, map_zero]
    rw [D.leibniz, smul_eq_mul] at h0
    have h2 : (2 : ℚ) • (uEl * D uEl) = 0 := by rwa [two_smul]
    have := congrArg (fun z : BRing => (2⁻¹ : ℚ) • z) h2
    simpa [smul_smul] using this
  have hDv : uEl * D vEl = 0 := by
    have h0 : D (uEl * vEl) = 0 := by rw [uEl_mul_vEl, map_zero]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul] at h0
    have hu0 := congrArg BRing.u h0
    simp only [add_u, uEl_mul, mul_u, vEl_p, vEl_u, Polynomial.coeff_X_zero, zero_mul,
      mul_zero, add_zero, zero_u] at hu0
    rw [uEl_mul, hu0]
    rfl
  have hDp : ∀ p : Polynomial ℚ, uEl * D (Polynomial.aeval vEl p) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add x y hx hy =>
      rw [map_add, map_add, mul_add, hx, hy, add_zero]
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      have hpow : ∀ m : ℕ, uEl * D (vEl ^ m) = 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, D.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
          have h1 : uEl * (vEl ^ m * D vEl) = vEl ^ m * (uEl * D vEl) := by ring
          have h2 : uEl * (vEl * D (vEl ^ m)) = vEl * (uEl * D (vEl ^ m)) := by ring
          rw [h1, h2, hDv, ih, mul_zero, mul_zero, add_zero]
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, D.map_algebraMap, mul_zero, add_zero]
      have : uEl * (algebraMap ℚ BRing a * D (vEl ^ n)) =
          algebraMap ℚ BRing a * (uEl * D (vEl ^ n)) := by ring
      rw [this, hpow n, mul_zero]
  have hDb : ∀ b : BRing, uEl * D b = 0 := by
    intro b
    conv_lhs => rw [bring_decomp b]
    rw [map_add, D.map_smul, mul_add, mul_smul_comm, hDp b.p, hDu, smul_zero, add_zero]
  apply (KaehlerDifferential.linearMapEquivDerivation (R := ℚ) (S := BRing) (M := BRing)).injective
  ext b
  simpa [D] using hDb b

/-- Explicit `ℚ`-derivation on `DualNumber ℚ` sending `ε ↦ ε`. -/
def dualDeriv : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ) where
  toFun d := TrivSqZeroExt.inr d.snd
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp
  map_smul' q x := by apply TrivSqZeroExt.ext <;> simp
  map_one_eq_zero' := by apply TrivSqZeroExt.ext <;> simp
  leibniz' x y := by
    apply TrivSqZeroExt.ext
    · simp
    · simp [smul_eq_mul]; ring

def phi0 : Module.Dual (DualNumber ℚ) (Ω[DualNumber ℚ⁄ℚ]) :=
  dualDeriv.liftKaehlerDifferential

lemma phi0_eps_snd :
    (phi0 (KaehlerDifferential.D ℚ (DualNumber ℚ) DualNumber.eps)).snd = 1 := by
  have h : phi0 (KaehlerDifferential.D ℚ (DualNumber ℚ) DualNumber.eps) =
      dualDeriv DualNumber.eps :=
    congrArg (fun d : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ) => d DualNumber.eps)
      dualDeriv.liftKaehlerDifferential_comp
  rw [h]
  simp [dualDeriv, DualNumber.snd_eps]

lemma dual_functional_fst_zero (φ : Module.Dual (DualNumber ℚ) (Ω[DualNumber ℚ⁄ℚ])) :
    (φ (KaehlerDifferential.D ℚ (DualNumber ℚ) DualNumber.eps)).fst = 0 := by
  let D : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ) :=
    φ.compDer (KaehlerDifferential.D ℚ (DualNumber ℚ))
  have h0 : D (DualNumber.eps * DualNumber.eps) = 0 := by
    rw [DualNumber.eps_mul_eps, map_zero]
  rw [D.leibniz, smul_eq_mul] at h0
  have hsnd := congrArg TrivSqZeroExt.snd h0
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, DualNumber.fst_eps,
    DualNumber.snd_eps, zero_smul, zero_add, one_mul, TrivSqZeroExt.snd_zero,
    op_smul_eq_mul] at hsnd
  change (D DualNumber.eps).fst = 0
  linarith

/-- The `ℚ`-linear functional `λ(f + g ε) = coeff_u(f) - coeff_v(g)` on
`BRing ⊗[ℚ] DualNumber ℚ`. -/
def lamFun : BRing ⊗[ℚ] DualNumber ℚ →ₗ[ℚ] ℚ :=
  TensorProduct.lift
    { toFun := fun b =>
        { toFun := fun d => d.fst * b.u - d.snd * b.p.coeff 1
          map_add' := fun d₁ d₂ => by simp; ring
          map_smul' := fun q d => by simp; ring }
      map_add' := fun b₁ b₂ => by ext d; simp [Polynomial.coeff_add]; ring
      map_smul' := fun q b => by ext d; simp; ring }

@[simp] lemma lamFun_tmul (b : BRing) (d : DualNumber ℚ) :
    lamFun (b ⊗ₜ[ℚ] d) = d.fst * b.u - d.snd * b.p.coeff 1 := rfl

lemma lamFun_mul_iota (a : DualNumber ℚ) (t : BRing ⊗[ℚ] DualNumber ℚ) :
    lamFun (iotaMap a * t) = a.fst * lamFun t := by
  have heps : ∀ s : BRing ⊗[ℚ] DualNumber ℚ, lamFun (iotaMap DualNumber.eps * s) = 0 := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul b d =>
      rw [iotaMap_eps, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, map_add, lamFun_tmul, lamFun_tmul]
      simp [uEl_mul, mul_p, mul_u, vEl_p, vEl_u, Polynomial.coeff_X_mul,
        DualNumber.fst_eps, DualNumber.snd_eps]
    | add x y hx hy =>
      rw [mul_add, map_add, hx, hy, add_zero]
  conv_lhs => rw [dual_decomp a]
  rw [map_add, map_smul, map_one, map_smul, add_mul, smul_mul_assoc, one_mul,
    smul_mul_assoc, map_add, map_smul, map_smul, heps t, smul_zero, add_zero, smul_eq_mul]

end

end MO385928Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385928.main) := by
  open MO385928Disproof in
  intro H
  have : Module.Free ℚ (DualNumber ℚ) := dual_free
  have : Module.Finite ℚ (DualNumber ℚ) := dual_finite
  have : Algebra.FinitePresentation ℚ (DualNumber ℚ) := dual_fp
  let : Algebra (DualNumber ℚ) (BRing ⊗[ℚ] DualNumber ℚ) :=
    RingHom.toAlgebra (R := DualNumber ℚ) (S := BRing ⊗[ℚ] DualNumber ℚ) iotaMap.toRingHom
  obtain ⟨e⟩ := H ℚ (DualNumber ℚ) (DualNumber ℚ) BRing iotaMap isWeilRestriction_BRing
  let : Module (DualNumber ℚ) ℚ :=
    Module.compHom ℚ (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom
  let psi : (BRing ⊗[ℚ] DualNumber ℚ) ⊗[DualNumber ℚ]
      Module.Dual (DualNumber ℚ) (Ω[DualNumber ℚ⁄ℚ]) →ₗ[DualNumber ℚ] ℚ :=
    TensorProduct.lift
      { toFun := fun t =>
          { toFun := fun φ =>
              lamFun t * (φ (KaehlerDifferential.D ℚ (DualNumber ℚ) DualNumber.eps)).snd
            map_add' := fun φ₁ φ₂ => by simp [mul_add]
            map_smul' := fun a φ => by
              change lamFun t *
                (a * φ (KaehlerDifferential.D ℚ (DualNumber ℚ) DualNumber.eps)).snd =
                a.fst * (lamFun t *
                  (φ (KaehlerDifferential.D ℚ (DualNumber ℚ) DualNumber.eps)).snd)
              rw [TrivSqZeroExt.snd_mul, dual_functional_fst_zero φ, smul_eq_mul,
                op_smul_eq_mul, mul_zero, add_zero]
              ring }
        map_add' := fun t₁ t₂ => by ext φ; simp [add_mul]
        map_smul' := fun a t => by
          ext φ
          change lamFun (iotaMap a * t) *
              (φ (KaehlerDifferential.D ℚ (DualNumber ℚ) DualNumber.eps)).snd =
            a.fst * (lamFun t *
              (φ (KaehlerDifferential.D ℚ (DualNumber ℚ) DualNumber.eps)).snd)
          rw [lamFun_mul_iota, mul_assoc] }
  let z : (BRing ⊗[ℚ] DualNumber ℚ) ⊗[DualNumber ℚ]
      Module.Dual (DualNumber ℚ) (Ω[DualNumber ℚ⁄ℚ]) :=
    (1 : BRing ⊗[ℚ] DualNumber ℚ) ⊗ₜ[DualNumber ℚ] phi0
  have huz : uEl • z = 0 := by
    calc uEl • z = uEl • e (e.symm z) := by rw [e.apply_symm_apply]
      _ = e (uEl • e.symm z) := (e.map_smul uEl (e.symm z)).symm
      _ = e 0 := by rw [uEl_smul_lhs_eq_zero]
      _ = 0 := e.map_zero
  have h1 : psi (uEl • z) = 1 := by
    have hsmul : uEl • z = (uEl ⊗ₜ[ℚ] (1 : DualNumber ℚ)) ⊗ₜ[DualNumber ℚ] phi0 := by
      dsimp only [z]
      rw [TensorProduct.smul_tmul', Algebra.TensorProduct.one_def, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    rw [hsmul]
    change lamFun (uEl ⊗ₜ[ℚ] (1 : DualNumber ℚ)) *
      (phi0 (KaehlerDifferential.D ℚ (DualNumber ℚ) DualNumber.eps)).snd = 1
    rw [lamFun_tmul, phi0_eps_snd]
    simp
  rw [huz, map_zero] at h1
  norm_num at h1
