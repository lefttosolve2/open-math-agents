import OMAStatements.S_mo_376879

open Polynomial
open scoped TensorProduct
open OMA.S_mo_376879

namespace MO376879Disproof

noncomputable section

-- Counterexample:
-- R = ℂ[X]
-- N₁ = ℂ[X] × ℂ where f ∈ ℂ[X] acts by (f * p, f.eval 0 * c)
-- N₂ = ℂ where f ∈ ℂ[X] acts by f.eval 0 * c
-- Every d ∈ diffOp R N₁ satisfies (d (0, 1)).1 = 0, giving an algebra hom π : diffOp R N₁ →ₐ[ℂ] ℂ
-- So M₁ = ℂ (via π) and M₂ = ℂ (via N₂) satisfy M₁ ⊗_R M₂ ≅ ℂ (1-dimensional over ℂ),
-- whereas N₁ ⊗_R N₂ ≅ ℂ² with X acting as 0, so diffOp R (N₁ ⊗_R N₂) = End_ℂ(N₁ ⊗_R N₂) ≅ M₂(ℂ),
-- which has no ℂ-linear action on a 1-dimensional ℂ-vector space.

abbrev R0 := Polynomial ℂ

-- Wrapper types so Module R0 instances have zero diamond with standard instances.
structure N1Type where
  p : R0
  c : ℂ

lemma N1Type.ext {x y : N1Type} (hp : x.p = y.p) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

instance : AddCommGroup N1Type where
  add x y := ⟨x.p + y.p, x.c + y.c⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.p, -x.c⟩
  add_assoc x y z := N1Type.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := N1Type.ext (zero_add _) (zero_add _)
  add_zero x := N1Type.ext (add_zero _) (add_zero _)
  neg_add_cancel x := N1Type.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := N1Type.ext (add_comm _ _) (add_comm _ _)
  nsmul n x := ⟨n • x.p, n • x.c⟩
  nsmul_zero x := N1Type.ext (zero_nsmul x.p) (zero_nsmul x.c)
  nsmul_succ n x := N1Type.ext (succ_nsmul x.p n) (succ_nsmul x.c n)
  zsmul n x := ⟨n • x.p, n • x.c⟩
  zsmul_zero' x := N1Type.ext (zero_zsmul x.p) (zero_zsmul x.c)
  zsmul_succ' n x := N1Type.ext
    (by change ((n.succ : ℕ) : ℤ) • x.p = (n : ℤ) • x.p + x.p; rw [Nat.cast_succ, add_zsmul, one_zsmul])
    (by change ((n.succ : ℕ) : ℤ) • x.c = (n : ℤ) • x.c + x.c; rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := N1Type.ext
    (by change (Int.negSucc n) • x.p = -(((n.succ : ℕ) : ℤ) • x.p); rw [Int.negSucc_eq, neg_zsmul]; rfl)
    (by change (Int.negSucc n) • x.c = -(((n.succ : ℕ) : ℤ) • x.c); rw [Int.negSucc_eq, neg_zsmul]; rfl)

@[simp] lemma N1Type.add_p (x y : N1Type) : (x + y).p = x.p + y.p := rfl
@[simp] lemma N1Type.add_c (x y : N1Type) : (x + y).c = x.c + y.c := rfl
@[simp] lemma N1Type.zero_p : (0 : N1Type).p = 0 := rfl
@[simp] lemma N1Type.zero_c : (0 : N1Type).c = 0 := rfl
@[simp] lemma N1Type.neg_p (x : N1Type) : (-x).p = -x.p := rfl
@[simp] lemma N1Type.neg_c (x : N1Type) : (-x).c = -x.c := rfl

instance : Module ℂ N1Type where
  smul a x := ⟨C a * x.p, a * x.c⟩
  one_smul x := N1Type.ext (by change C 1 * x.p = x.p; simp) (one_mul _)
  mul_smul a b x := N1Type.ext (by change C (a * b) * x.p = C a * (C b * x.p); simp [mul_assoc]) (mul_assoc _ _ _)
  smul_zero a := N1Type.ext (by change C a * 0 = 0; simp) (mul_zero _)
  smul_add a x y := N1Type.ext (by change C a * (x.p + y.p) = C a * x.p + C a * y.p; rw [mul_add]) (mul_add _ _ _)
  add_smul a b x := N1Type.ext (by change C (a + b) * x.p = C a * x.p + C b * x.p; simp [add_mul]) (add_mul _ _ _)
  zero_smul x := N1Type.ext (by change C 0 * x.p = 0; simp) (zero_mul _)

@[simp] lemma N1Type.smulC_p (a : ℂ) (x : N1Type) : (a • x).p = C a * x.p := rfl
@[simp] lemma N1Type.smulC_c (a : ℂ) (x : N1Type) : (a • x).c = a * x.c := rfl

instance : Module R0 N1Type where
  smul f x := ⟨f * x.p, f.eval 0 * x.c⟩
  one_smul x := N1Type.ext (one_mul _) (by change (1 : R0).eval 0 * x.c = x.c; simp)
  mul_smul f g x := N1Type.ext (mul_assoc _ _ _) (by
    change (f * g).eval 0 * x.c = f.eval 0 * (g.eval 0 * x.c); simp [mul_assoc])
  smul_zero f := N1Type.ext (mul_zero _) (mul_zero _)
  smul_add f x y := N1Type.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul f g x := N1Type.ext (add_mul _ _ _) (by
    change (f + g).eval 0 * x.c = f.eval 0 * x.c + g.eval 0 * x.c; simp [add_mul])
  zero_smul x := N1Type.ext (zero_mul _) (by change (0 : R0).eval 0 * x.c = 0; simp)

@[simp] lemma N1Type.smulR_p (f : R0) (x : N1Type) : (f • x).p = f * x.p := rfl
@[simp] lemma N1Type.smulR_c (f : R0) (x : N1Type) : (f • x).c = f.eval 0 * x.c := rfl

instance : IsScalarTower ℂ R0 N1Type where
  smul_assoc a f x := by
    apply N1Type.ext
    · change (a • f) * x.p = C a * (f * x.p)
      rw [Polynomial.smul_eq_C_mul]; ring
    · change (a • f).eval 0 * x.c = a * (f.eval 0 * x.c)
      rw [Polynomial.smul_eq_C_mul]; simp [mul_assoc]

-- Skyscraper module ℂ = ℂ[X]/(X)
structure Sky where
  val : ℂ

lemma Sky.ext {x y : Sky} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

instance : AddCommGroup Sky where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  add_assoc x y z := Sky.ext (add_assoc _ _ _)
  zero_add x := Sky.ext (zero_add _)
  add_zero x := Sky.ext (add_zero _)
  neg_add_cancel x := Sky.ext (neg_add_cancel _)
  add_comm x y := Sky.ext (add_comm _ _ )
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := Sky.ext (zero_nsmul x.val)
  nsmul_succ n x := Sky.ext (succ_nsmul x.val n)
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := Sky.ext (zero_zsmul x.val)
  zsmul_succ' n x := Sky.ext
    (by change ((n.succ : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val; rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := Sky.ext
    (by change (Int.negSucc n) • x.val = -(((n.succ : ℕ) : ℤ) • x.val); rw [Int.negSucc_eq, neg_zsmul]; rfl)

@[simp] lemma Sky.add_val (x y : Sky) : (x + y).val = x.val + y.val := rfl
@[simp] lemma Sky.zero_val : (0 : Sky).val = 0 := rfl
@[simp] lemma Sky.neg_val (x : Sky) : (-x).val = -x.val := rfl

instance : Module ℂ Sky where
  smul a x := ⟨a * x.val⟩
  one_smul x := Sky.ext (one_mul _)
  mul_smul a b x := Sky.ext (mul_assoc _ _ _)
  smul_zero a := Sky.ext (mul_zero _)
  smul_add a x y := Sky.ext (mul_add _ _ _)
  add_smul a b x := Sky.ext (add_mul _ _ _)
  zero_smul x := Sky.ext (zero_mul _)

@[simp] lemma Sky.smulC_val (a : ℂ) (x : Sky) : (a • x).val = a * x.val := rfl

instance : Module R0 Sky where
  smul f x := ⟨f.eval 0 * x.val⟩
  one_smul x := Sky.ext (by change (1 : R0).eval 0 * x.val = x.val; simp)
  mul_smul f g x := Sky.ext (by
    change (f * g).eval 0 * x.val = f.eval 0 * (g.eval 0 * x.val)
    simp [mul_assoc])
  smul_zero f := Sky.ext (mul_zero _)
  smul_add f x y := Sky.ext (mul_add _ _ _)
  add_smul f g x := Sky.ext (by
    change (f + g).eval 0 * x.val = f.eval 0 * x.val + g.eval 0 * x.val
    simp [add_mul])
  zero_smul x := Sky.ext (by change (0 : R0).eval 0 * x.val = 0; simp)

@[simp] lemma Sky.smulR_val (f : R0) (x : Sky) : (f • x).val = f.eval 0 * x.val := rfl

instance : IsScalarTower ℂ R0 Sky where
  smul_assoc a f x := by
    apply Sky.ext
    change (a • f).eval 0 * x.val = a * (f.eval 0 * x.val)
    rw [Polynomial.smul_eq_C_mul]
    simp [mul_assoc]

-- Key lemma: every differential operator on N1Type has vanishing (0, 1) -> polynomial component!
lemma diffOp_N1_p_eq_zero : ∀ (n : ℕ) (d : Module.End ℂ N1Type),
    IsDiffOpLe R0 n d → (d ⟨0, 1⟩).p = 0 := by
  have hX : (X : R0) • (⟨0, 1⟩ : N1Type) = 0 := by
    apply N1Type.ext <;> simp
  have hop : ∀ d : Module.End ℂ N1Type,
      (opComm R0 d X ⟨0, 1⟩).p = - (X * (d ⟨0, 1⟩).p) := fun d => by
    change (d ((X : R0) • ⟨0, 1⟩) - (X : R0) • d ⟨0, 1⟩).p = _
    rw [hX, map_zero, zero_sub]
    rfl
  intro n
  induction n with
  | zero =>
    intro d hd
    have h0 := congrArg (fun T : Module.End ℂ N1Type => (T ⟨0, 1⟩).p) (hd X)
    rw [hop d] at h0
    simp only [LinearMap.zero_apply, N1Type.zero_p, neg_eq_zero, mul_eq_zero] at h0
    exact h0.resolve_left X_ne_zero
  | succ k ih =>
    intro d hd
    have h0 := ih (opComm R0 d X) (hd X)
    rw [hop d, neg_eq_zero, mul_eq_zero] at h0
    exact h0.resolve_left X_ne_zero

lemma diffOp_N1_apply_e2 (d : diffOp R0 N1Type) :
    d.1 ⟨0, 1⟩ = (d.1 ⟨0, 1⟩).c • (⟨0, 1⟩ : N1Type) := by
  obtain ⟨n, hn⟩ := d.2
  apply N1Type.ext
  · simp [diffOp_N1_p_eq_zero n d.1 hn]
  · simp

-- Algebra homomorphism π : diffOp R0 N1Type →ₐ[ℂ] ℂ
def piN1 : diffOp R0 N1Type →ₐ[ℂ] ℂ where
  toFun d := (d.1 ⟨0, 1⟩).c
  map_one' := rfl
  map_mul' d₁ d₂ := by
    change (d₁.1 (d₂.1 ⟨0, 1⟩)).c = (d₁.1 ⟨0, 1⟩).c * (d₂.1 ⟨0, 1⟩).c
    rw [diffOp_N1_apply_e2 d₂, map_smul]
    simp [mul_comm]
  map_zero' := rfl
  map_add' d₁ d₂ := rfl
  commutes' a := by
    change ((a • (1 : Module.End ℂ N1Type)) ⟨0, 1⟩).c = a
    simp

-- M₁ = Sky with diffOp R0 N1Type acting via piN1
instance instModD1Sky : Module (diffOp R0 N1Type) Sky where
  smul d x := ⟨piN1 d * x.val⟩
  one_smul x := Sky.ext (by change piN1 1 * x.val = x.val; rw [map_one, one_mul])
  mul_smul d₁ d₂ x := Sky.ext (by change piN1 (d₁ * d₂) * x.val = piN1 d₁ * (piN1 d₂ * x.val); rw [map_mul, mul_assoc])
  smul_zero d := Sky.ext (mul_zero _)
  smul_add d x y := Sky.ext (mul_add _ _ _)
  add_smul d₁ d₂ x := Sky.ext (by change piN1 (d₁ + d₂) * x.val = piN1 d₁ * x.val + piN1 d₂ * x.val; rw [map_add, add_mul])
  zero_smul x := Sky.ext (by change piN1 0 * x.val = 0; rw [map_zero, zero_mul])

instance : IsScalarTower ℂ (diffOp R0 N1Type) Sky where
  smul_assoc a d x := by
    apply Sky.ext
    change piN1 (a • d) * x.val = a * (piN1 d * x.val)
    rw [map_smul]
    simp [mul_assoc]

lemma hM1_compat (f : R0) (m : Sky) : f • m = toDiffOp R0 N1Type f • m := by
  apply Sky.ext
  change f.eval 0 * m.val = piN1 (toDiffOp R0 N1Type f) * m.val
  have hpi : piN1 (toDiffOp R0 N1Type f) = f.eval 0 := by
    change (mulBy R0 N1Type f ⟨0, 1⟩).c = f.eval 0
    simp [mulBy]
  rw [hpi]

-- M₂ = Sky with diffOp R0 Sky acting naturally (since Sky = N₂)
instance instModD2Sky : Module (diffOp R0 Sky) Sky where
  smul d x := d.1 x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero d := map_zero d.1
  smul_add d x y := map_add d.1 x y
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

instance : IsScalarTower ℂ (diffOp R0 Sky) Sky where
  smul_assoc a d x := rfl

lemma hM2_compat (f : R0) (m : Sky) : f • m = toDiffOp R0 Sky f • m := rfl

-- Structure of N1Type ⊗[R0] Sky: 2-dimensional ℂ-space with X acting as 0!
lemma smulC_tmul {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℂ M] [Module ℂ N] [Module R0 M] [Module R0 N]
    [IsScalarTower ℂ R0 M] [IsScalarTower ℂ R0 N]
    (a : ℂ) (m : M) (n : N) : (a • m) ⊗ₜ[R0] n = a • (m ⊗ₜ[R0] n) := by
  rw [← algebraMap_smul R0 a m, TensorProduct.smul_tmul', algebraMap_smul]

lemma tmul_smulC {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℂ M] [Module ℂ N] [Module R0 M] [Module R0 N]
    [IsScalarTower ℂ R0 M] [IsScalarTower ℂ R0 N]
    (a : ℂ) (m : M) (n : N) : m ⊗ₜ[R0] (a • n) = a • (m ⊗ₜ[R0] n) := by
  rw [← algebraMap_smul R0 a n, TensorProduct.tmul_smul, algebraMap_smul]

def L1_bilin : N1Type →ₗ[R0] Sky →ₗ[R0] Sky where
  toFun x :=
    { toFun := fun y => ⟨x.p.eval 0 * y.val⟩
      map_add' := fun y₁ y₂ => Sky.ext (mul_add _ _ _)
      map_smul' := fun f y => Sky.ext (by
        change x.p.eval 0 * (f.eval 0 * y.val) = f.eval 0 * (x.p.eval 0 * y.val)
        ring) }
  map_add' x₁ x₂ := by
    ext y; apply Sky.ext
    change (x₁.p + x₂.p).eval 0 * y.val = x₁.p.eval 0 * y.val + x₂.p.eval 0 * y.val
    simp [add_mul]
  map_smul' f x := by
    ext y; apply Sky.ext
    change (f * x.p).eval 0 * y.val = f.eval 0 * (x.p.eval 0 * y.val)
    simp [mul_assoc]

def L2_bilin : N1Type →ₗ[R0] Sky →ₗ[R0] Sky where
  toFun x :=
    { toFun := fun y => ⟨x.c * y.val⟩
      map_add' := fun y₁ y₂ => Sky.ext (mul_add _ _ _)
      map_smul' := fun f y => Sky.ext (by
        change x.c * (f.eval 0 * y.val) = f.eval 0 * (x.c * y.val)
        ring) }
  map_add' x₁ x₂ := by
    ext y; apply Sky.ext
    change (x₁.c + x₂.c) * y.val = x₁.c * y.val + x₂.c * y.val
    ring
  map_smul' f x := by
    ext y; apply Sky.ext
    change (f.eval 0 * x.c) * y.val = f.eval 0 * (x.c * y.val)
    ring

noncomputable def L1 : N1Type ⊗[R0] Sky →ₗ[ℂ] ℂ :=
  { toFun := fun t => (TensorProduct.lift L1_bilin t).val
    map_add' := fun t₁ t₂ => by simp
    map_smul' := fun a t => by
      have h := (TensorProduct.lift L1_bilin).map_smul (C a) t
      have h1 : (C a : R0) • t = a • t := algebraMap_smul R0 a t
      rw [h1] at h
      simpa using congrArg Sky.val h }

noncomputable def L2 : N1Type ⊗[R0] Sky →ₗ[ℂ] ℂ :=
  { toFun := fun t => (TensorProduct.lift L2_bilin t).val
    map_add' := fun t₁ t₂ => by simp
    map_smul' := fun a t => by
      have h := (TensorProduct.lift L2_bilin).map_smul (C a) t
      have h1 : (C a : R0) • t = a • t := algebraMap_smul R0 a t
      rw [h1] at h
      simpa using congrArg Sky.val h }

noncomputable def e1 : N1Type ⊗[R0] Sky := (⟨1, 0⟩ : N1Type) ⊗ₜ[R0] (⟨1⟩ : Sky)
noncomputable def e2 : N1Type ⊗[R0] Sky := (⟨0, 1⟩ : N1Type) ⊗ₜ[R0] (⟨1⟩ : Sky)

lemma L1_e1 : L1 e1 = 1 := by simp [L1, e1, L1_bilin]
lemma L1_e2 : L1 e2 = 0 := by simp [L1, e2, L1_bilin]
lemma L2_e1 : L2 e1 = 0 := by simp [L2, e1, L2_bilin]
lemma L2_e2 : L2 e2 = 1 := by simp [L2, e2, L2_bilin]

lemma tensor_decomp (t : N1Type ⊗[R0] Sky) : t = L1 t • e1 + L2 t • e2 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, add_smul]
    conv_lhs => rw [hx, hy]
    abel
  | tmul x y =>
    -- Decompose x.p = C (x.p.eval 0) + X * q
    have hdiv0 : X - C (0 : ℂ) ∣ x.p - C (x.p.eval 0) := by
      rw [dvd_iff_isRoot, IsRoot.def]
      simp
    have hdiv : X ∣ x.p - C (x.p.eval 0) := by simpa using hdiv0
    obtain ⟨q, hq⟩ := hdiv
    have hxp : x.p = C (x.p.eval 0) + X * q := by
      linear_combination hq
    have hx_split : x = (x.p.eval 0) • (⟨1, 0⟩ : N1Type) + x.c • (⟨0, 1⟩ : N1Type) + (X : R0) • (⟨q, 0⟩ : N1Type) := by
      apply N1Type.ext
      · change x.p = C (x.p.eval 0) * 1 + C x.c * 0 + X * q
        rw [mul_one, mul_zero, add_zero]
        exact hxp
      · change x.c = x.p.eval 0 * 0 + x.c * 1 + X.eval 0 * 0
        simp
    have hy_eq : y = y.val • (⟨1⟩ : Sky) := Sky.ext (by simp)
    have hXzero : ((X : R0) • (⟨q, 0⟩ : N1Type)) ⊗ₜ[R0] y = 0 := by
      rw [TensorProduct.smul_tmul]
      have : (X : R0) • y = 0 := Sky.ext (by simp)
      rw [this, TensorProduct.tmul_zero]
    have hL1 : L1 (x ⊗ₜ[R0] y) = x.p.eval 0 * y.val := by simp [L1, L1_bilin]
    have hL2 : L2 (x ⊗ₜ[R0] y) = x.c * y.val := by simp [L2, L2_bilin]
    rw [hL1, hL2]
    conv_lhs => rw [hx_split]
    rw [TensorProduct.add_tmul, hXzero, add_zero, TensorProduct.add_tmul]
    conv_lhs => rw [hy_eq]
    rw [smulC_tmul, tmul_smulC, smulC_tmul, tmul_smulC]
    simp only [smul_smul, e1, e2, mul_comm]

-- Every f ∈ R0 acts as scalar f.eval 0 on N1Type ⊗[R0] Sky!
lemma smul_R0_tensor (f : R0) (t : N1Type ⊗[R0] Sky) : f • t = f.eval 0 • t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, smul_add, hx, hy]
  | tmul x y =>
    rw [← TensorProduct.tmul_smul]
    have hy : f • y = f.eval 0 • y := Sky.ext rfl
    rw [hy, tmul_smulC]

-- Therefore EVERY ℂ-linear endomorphism of N1Type ⊗[R0] Sky is a differential operator of order 0!
lemma mem_diffOp_tensor (T : Module.End ℂ (N1Type ⊗[R0] Sky)) :
    T ∈ diffOp R0 (N1Type ⊗[R0] Sky) := by
  refine ⟨0, fun f => ?_⟩
  ext t
  simp only [opComm, LinearMap.sub_apply, Module.End.mul_apply, mulBy, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.zero_apply, smul_R0_tensor, map_smul, sub_self]

noncomputable def E11 : diffOp R0 (N1Type ⊗[R0] Sky) :=
  ⟨{ toFun := fun t => L1 t • e1
     map_add' := fun x y => by simp [add_smul]
     map_smul' := fun a x => by simp [smul_smul] }, mem_diffOp_tensor _⟩

noncomputable def E12 : diffOp R0 (N1Type ⊗[R0] Sky) :=
  ⟨{ toFun := fun t => L2 t • e1
     map_add' := fun x y => by simp [add_smul]
     map_smul' := fun a x => by simp [smul_smul] }, mem_diffOp_tensor _⟩

noncomputable def E21 : diffOp R0 (N1Type ⊗[R0] Sky) :=
  ⟨{ toFun := fun t => L1 t • e2
     map_add' := fun x y => by simp [add_smul]
     map_smul' := fun a x => by simp [smul_smul] }, mem_diffOp_tensor _⟩

lemma E_comm : E11 * E12 = E12 * E11 + E12 := by
  apply Subtype.ext; ext t
  simp [E11, E12, L1_e1, L2_e1]

lemma E_unit : E12 * E21 + E21 * E12 = 1 := by
  apply Subtype.ext; ext t
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, OneMemClass.coe_one, LinearMap.add_apply,
    Module.End.mul_apply, Module.End.one_apply, E12, E21, LinearMap.coe_mk, AddHom.coe_mk,
    map_smul, L2_e2, L1_e1, one_smul]
  exact (tensor_decomp t).symm

-- Structure of Sky ⊗[R0] Sky: 1-dimensional over ℂ!
def mulSky_bilin : Sky →ₗ[R0] Sky →ₗ[R0] Sky where
  toFun x :=
    { toFun := fun y => ⟨x.val * y.val⟩
      map_add' := fun y₁ y₂ => Sky.ext (mul_add _ _ _)
      map_smul' := fun f y => Sky.ext (by
        change x.val * (f.eval 0 * y.val) = f.eval 0 * (x.val * y.val); ring) }
  map_add' x₁ x₂ := by
    ext y; apply Sky.ext
    change (x₁.val + x₂.val) * y.val = x₁.val * y.val + x₂.val * y.val; ring
  map_smul' f x := by
    ext y; apply Sky.ext
    change (f.eval 0 * x.val) * y.val = f.eval 0 * (x.val * y.val); ring

noncomputable def muSky : Sky ⊗[R0] Sky →ₗ[ℂ] ℂ :=
  { toFun := fun t => (TensorProduct.lift mulSky_bilin t).val
    map_add' := fun t₁ t₂ => by simp
    map_smul' := fun a t => by
      have h := (TensorProduct.lift mulSky_bilin).map_smul (C a) t
      have h1 : (C a : R0) • t = a • t := algebraMap_smul R0 a t
      rw [h1] at h
      simpa using congrArg Sky.val h }

noncomputable def u0 : Sky ⊗[R0] Sky := (⟨1⟩ : Sky) ⊗ₜ[R0] (⟨1⟩ : Sky)

lemma muSky_u0 : muSky u0 = 1 := by simp [muSky, u0, mulSky_bilin]

lemma sky_tensor_decomp (t : Sky ⊗[R0] Sky) : t = muSky t • u0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, add_smul]
    conv_lhs => rw [hx, hy]
  | tmul x y =>
    have hmu : muSky (x ⊗ₜ[R0] y) = x.val * y.val := by simp [muSky, mulSky_bilin]
    rw [hmu]
    have hx : x = x.val • (⟨1⟩ : Sky) := Sky.ext (by simp)
    have hy : y = y.val • (⟨1⟩ : Sky) := Sky.ext (by simp)
    conv_lhs => rw [hx, hy]
    rw [smulC_tmul, tmul_smulC, smul_smul]
    rfl

end

end MO376879Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376879.main) := by
  intro hmain
  obtain ⟨inst, hst⟩ :=
    hmain MO376879Disproof.R0 MO376879Disproof.N1Type MO376879Disproof.Sky
      MO376879Disproof.Sky MO376879Disproof.hM1_compat
      MO376879Disproof.Sky MO376879Disproof.hM2_compat
  let D := diffOp MO376879Disproof.R0 (MO376879Disproof.N1Type ⊗[MO376879Disproof.R0] MO376879Disproof.Sky)
  let S := MO376879Disproof.Sky ⊗[MO376879Disproof.R0] MO376879Disproof.Sky
  let act : D → S → S := inst.smul
  let chi : D → ℂ := fun T => MO376879Disproof.muSky (act T MO376879Disproof.u0)
  have hact : ∀ T : D, act T MO376879Disproof.u0 = chi T • MO376879Disproof.u0 := fun T =>
    MO376879Disproof.sky_tensor_decomp (act T MO376879Disproof.u0)
  have h_act_one : ∀ v : S, act 1 v = v := inst.one_smul
  have h_act_mul : ∀ (A B : D) (v : S), act (A * B) v = act A (act B v) := inst.mul_smul
  have h_act_add : ∀ (A B : D) (v : S), act (A + B) v = act A v + act B v := inst.add_smul
  have h_smul_act : ∀ (a : ℂ) (T : D) (v : S), act (a • T) v = a • act T v := hst.smul_assoc
  have h_comm : ∀ (a : ℂ) (T : D), (a • (1 : D)) * T = T * (a • (1 : D)) := fun a T => by
    rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have hchi_one : chi 1 = 1 := by
    change MO376879Disproof.muSky (act 1 MO376879Disproof.u0) = 1
    rw [h_act_one, MO376879Disproof.muSky_u0]
  have hchi_add : ∀ A B : D, chi (A + B) = chi A + chi B := fun A B => by
    change MO376879Disproof.muSky (act (A + B) MO376879Disproof.u0) = _
    rw [h_act_add, map_add]
  have hchi_mul : ∀ A B : D, chi (A * B) = chi A * chi B := fun A B => by
    have h1 : act (A * B) MO376879Disproof.u0 = (chi B * chi A) • MO376879Disproof.u0 := by
      calc act (A * B) MO376879Disproof.u0
          = act A (act B MO376879Disproof.u0) := h_act_mul A B _
        _ = act A (chi B • MO376879Disproof.u0) := by rw [← hact B]
        _ = act A (chi B • act 1 MO376879Disproof.u0) := by rw [h_act_one]
        _ = act A (act (chi B • 1) MO376879Disproof.u0) := by rw [← h_smul_act]
        _ = act (A * (chi B • 1)) MO376879Disproof.u0 := (h_act_mul A (chi B • 1) _).symm
        _ = act ((chi B • 1) * A) MO376879Disproof.u0 := by rw [← h_comm (chi B) A]
        _ = act (chi B • 1) (act A MO376879Disproof.u0) := h_act_mul (chi B • 1) A _
        _ = chi B • act 1 (act A MO376879Disproof.u0) := h_smul_act (chi B) 1 _
        _ = chi B • act A MO376879Disproof.u0 := by rw [h_act_one]
        _ = chi B • (chi A • MO376879Disproof.u0) := by rw [← hact A]
        _ = (chi B * chi A) • MO376879Disproof.u0 := smul_smul (chi B) (chi A) _
    have h2 := congrArg MO376879Disproof.muSky h1
    simp only [map_smul, smul_eq_mul, MO376879Disproof.muSky_u0, mul_one] at h2
    change chi (A * B) = chi B * chi A at h2
    rw [h2, mul_comm]
  have hE12 : chi MO376879Disproof.E12 = 0 := by
    have h := congrArg chi MO376879Disproof.E_comm
    rw [hchi_mul, hchi_add, hchi_mul] at h
    linear_combination -h
  have h10 : (1 : ℂ) = 0 := by
    have h := congrArg chi MO376879Disproof.E_unit
    rw [hchi_add, hchi_mul, hchi_mul, hE12, zero_mul, mul_zero, add_zero, hchi_one] at h
    exact h.symm
  exact one_ne_zero h10
