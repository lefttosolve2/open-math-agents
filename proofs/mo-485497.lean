import OMAStatements.S_mo_485497
import Mathlib

/-!
# Disproof of MathOverflow 485497

We disprove the claim using the affine cuspidal cubic curve `X = Spec A` over `ℂ`, where
`A = ℂ[t², t³] = { p ∈ ℂ[t] | p.coeff 1 = 0 } ⊂ B = ℂ[t]`, acted on trivially by the trivial
algebraic group `H = Spec ℂ`, together with the commuting contracting `ℂˣ`-action
`T · (x, y) = (T² x, T³ y)` (given on `A` by `t^n ↦ T^n ⊗ t^n`, extending to `𝔸¹` and contracting
`X` to the cusp origin `p ↦ p(0)` as `T → 0`).

While `K^H(pt) = K^0(pt)_ℂ ≅ ℂ`, the complexified Grothendieck ring `K^H(X) = K^0(X)_ℂ` fails to
be spanned by classes pulled back from `pt` because `Pic(X) ≅ (ℂ, +)` is torsion-free and nonzero.
Concretely:
1. We construct the canonical `ℂ`-algebra pullback homomorphism `π* : K^H(pt) →ₐ[ℂ] K^H(X)` sending
   `1 ⊗ [V]` to `1 ⊗ [A ⊗_ℂ V]` and verify `IsPullbackHom`.
2. Using the logarithmic derivative `logD : ℂ(t)ˣ →+ ℂ` at `t = 0` (which vanishes on both `Bˣ`
   and `A_{𝔪₀}ˣ`, where `𝔪₀ = ker(p ↦ p(0))`), we associate to every finitely generated projective
   `A`-module `P` its rank `r` and first-order cusp invariant `c₁(P) ∈ ℂ` (computed from the
   transition determinant between a free `A_{𝔪₀}`-basis of `A_{𝔪₀} ⊗_A P` and a free `B`-basis of
   `B ⊗_A P` inside `ℂ(t) ⊗_A P`), yielding a truncated Chern character ring homomorphism
   `K_0^H(X) →+* ℤ[ε]/(ε²) ⊗_ℤ ...` into the dual ring `ℤ ⋉ ℂ`.
3. Extending `c₁` `ℂ`-linearly to `K^H(X) → ℂ`, it vanishes on `range(π*)`, whereas on the
   nontrivial rank-one projective `A`-module `I₁ = { f ∈ ℂ[t] | f.coeff 1 = f.coeff 0 }` it takes
   value `logD(1 + t) = 1 ≠ 0`. Hence `π*` is not surjective, and therefore not an isomorphism.
-/

namespace OMA.P_mo_485497

open scoped TensorProduct
open Polynomial OMA.S_mo_485497

/-! ## 1. Truncated Chern-character target ring `ℤ ⋉ ℂ` -/

/-- The commutative ring `ℤ × ℂ` with multiplication `(r₁, c₁)(r₂, c₂) = (r₁ r₂, r₁ c₂ + r₂ c₁)`,
modeling the degree-`≤ 1` truncation `H⁰ ⊕ H²` of a Chern character `(rk, c₁)`. -/
structure DualIntC where
  rk : ℤ
  c1 : ℂ

lemma DualIntC.ext {x y : DualIntC} (hr : x.rk = y.rk) (hc : x.c1 = y.c1) : x = y := by
  cases x; cases y; simp_all

noncomputable instance : CommRing DualIntC where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.rk + y.rk, x.c1 + y.c1⟩
  neg x := ⟨-x.rk, -x.c1⟩
  sub x y := ⟨x.rk - y.rk, x.c1 - y.c1⟩
  mul x y := ⟨x.rk * y.rk, (x.rk : ℂ) * y.c1 + (y.rk : ℂ) * x.c1⟩
  nsmul n x := ⟨n • x.rk, n • x.c1⟩
  zsmul z x := ⟨z • x.rk, z • x.c1⟩
  natCast n := ⟨n, 0⟩
  intCast z := ⟨z, 0⟩
  add_assoc a b c := DualIntC.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := DualIntC.ext (zero_add _) (zero_add _)
  add_zero a := DualIntC.ext (add_zero _) (add_zero _)
  add_comm a b := DualIntC.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := DualIntC.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := DualIntC.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero a := DualIntC.ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ n a := DualIntC.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := DualIntC.ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' n a := DualIntC.ext (SubNegMonoid.zsmul_succ' n a.rk)
    (SubNegMonoid.zsmul_succ' n a.c1)
  zsmul_neg' n a := DualIntC.ext (SubNegMonoid.zsmul_neg' n a.rk)
    (SubNegMonoid.zsmul_neg' n a.c1)
  natCast_zero := DualIntC.ext rfl rfl
  natCast_succ n := DualIntC.ext rfl (add_zero 0).symm
  intCast_ofNat n := DualIntC.ext rfl rfl
  intCast_negSucc n := DualIntC.ext rfl neg_zero.symm
  mul_assoc a b c := DualIntC.ext (mul_assoc _ _ _) (by
    change (a.rk * b.rk : ℤ) * c.c1 + c.rk * (a.rk * b.c1 + b.rk * a.c1) =
      a.rk * (b.rk * c.c1 + c.rk * b.c1) + (b.rk * c.rk : ℤ) * a.c1; push_cast; ring)
  one_mul a := DualIntC.ext (one_mul _) (by
    change ((1 : ℤ) : ℂ) * a.c1 + a.rk * 0 = a.c1; push_cast; ring)
  mul_one a := DualIntC.ext (mul_one _) (by
    change (a.rk : ℂ) * 0 + ((1 : ℤ) : ℂ) * a.c1 = a.c1; push_cast; ring)
  zero_mul a := DualIntC.ext (zero_mul _) (by
    change ((0 : ℤ) : ℂ) * a.c1 + a.rk * 0 = 0; push_cast; ring)
  mul_zero a := DualIntC.ext (mul_zero _) (by
    change (a.rk : ℂ) * 0 + ((0 : ℤ) : ℂ) * a.c1 = 0; push_cast; ring)
  left_distrib a b c := DualIntC.ext (mul_add _ _ _) (by
    change (a.rk : ℂ) * (b.c1 + c.c1) + (b.rk + c.rk : ℤ) * a.c1 =
      (a.rk * b.c1 + b.rk * a.c1) + (a.rk * c.c1 + c.rk * a.c1); push_cast; ring)
  right_distrib a b c := DualIntC.ext (add_mul _ _ _) (by
    change (a.rk + b.rk : ℤ) * c.c1 + c.rk * (a.c1 + b.c1) =
      (a.rk * c.c1 + c.rk * a.c1) + (b.rk * c.c1 + c.rk * b.c1); push_cast; ring)
  mul_comm a b := DualIntC.ext (mul_comm _ _) (by
    change (a.rk : ℂ) * b.c1 + b.rk * a.c1 = b.rk * a.c1 + a.rk * b.c1; ring)

@[simp] lemma DualIntC.zero_c1 : (0 : DualIntC).c1 = 0 := rfl
@[simp] lemma DualIntC.one_rk : (1 : DualIntC).rk = 1 := rfl
@[simp] lemma DualIntC.one_c1 : (1 : DualIntC).c1 = 0 := rfl
@[simp] lemma DualIntC.add_c1 (x y : DualIntC) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma DualIntC.mul_c1 (x y : DualIntC) :
    (x * y).c1 = (x.rk : ℂ) * y.c1 + (y.rk : ℂ) * x.c1 := rfl
@[simp] lemma DualIntC.intCast_rk (z : ℤ) : (z : DualIntC).rk = z := rfl
@[simp] lemma DualIntC.intCast_c1 (z : ℤ) : (z : DualIntC).c1 = 0 := rfl

/-! ## 2. The cuspidal cubic ring `A = ℂ[t², t³]` and its normalization `B = ℂ[t]` -/

abbrev B : Type := Polynomial ℂ
abbrev K : Type := FractionRing B

@[simp] lemma coeff_one_one : (1 : B).coeff 1 = 0 := Polynomial.coeff_C_succ

/-- Coordinate ring `A = ℂ[t², t³] = { p ∈ ℂ[t] | p.coeff 1 = 0 }` of the cuspidal cubic. -/
noncomputable def cuspSubalg : Subalgebra ℂ B where
  carrier := { p : B | p.coeff 1 = 0 }
  mul_mem' {p q} hp hq := by
    have hp' : p.coeff 1 = 0 := hp
    have hq' : q.coeff 1 = 0 := hq
    change (p * q).coeff 1 = 0
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, hp', hq']
  one_mem' := coeff_one_one
  add_mem' {p q} hp hq := by
    have hp' : p.coeff 1 = 0 := hp
    have hq' : q.coeff 1 = 0 := hq
    change (p + q).coeff 1 = 0
    rw [Polynomial.coeff_add, hp', hq', add_zero]
  zero_mem' := by change (0 : B).coeff 1 = 0; simp
  algebraMap_mem' c := Polynomial.coeff_C_succ

abbrev A : Type := cuspSubalg

lemma coeff_one_eq_zero (a : A) : a.1.coeff 1 = 0 := a.2

lemma ne_one_of_mem_support (a : A) {n : ℕ} (hn : n ∈ a.1.support) : n ≠ 1 := by
  rintro rfl
  exact (Polynomial.mem_support_iff.mp hn) (coeff_one_eq_zero a)

lemma mem_cuspSubalg_monomial {n : ℕ} (hn : n ≠ 1) (c : ℂ) :
    Polynomial.monomial n c ∈ cuspSubalg := by
  change (Polynomial.monomial n c).coeff 1 = 0
  simp [Polynomial.coeff_monomial, hn]

lemma x_pow_mem_cusp {n : ℕ} (hn : n ≠ 1) : (X ^ n : B) ∈ cuspSubalg := by
  change (X ^ n : B).coeff 1 = 0
  simp [Polynomial.coeff_X_pow, hn.symm]

lemma cusp_gen_x2_mem : (X ^ 2 : B) ∈ cuspSubalg := x_pow_mem_cusp (by omega)
lemma cusp_gen_x3_mem : (X ^ 3 : B) ∈ cuspSubalg := x_pow_mem_cusp (by omega)

lemma x_pow_mem_adjoin (n : ℕ) (hn : n ≠ 1) :
    (⟨X ^ n, x_pow_mem_cusp hn⟩ : A) ∈
      Algebra.adjoin ℂ ({⟨X ^ 2, cusp_gen_x2_mem⟩, ⟨X ^ 3, cusp_gen_x3_mem⟩} : Set A) := by
  let S := Algebra.adjoin ℂ ({⟨X ^ 2, cusp_gen_x2_mem⟩, ⟨X ^ 3, cusp_gen_x3_mem⟩} : Set A)
  have hx2 : (⟨X ^ 2, cusp_gen_x2_mem⟩ : A) ∈ S := Algebra.subset_adjoin (by simp)
  have hx3 : (⟨X ^ 3, cusp_gen_x3_mem⟩ : A) ∈ S := Algebra.subset_adjoin (by simp)
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hpow : (⟨X ^ 2, cusp_gen_x2_mem⟩ : A) ^ k ∈ S := Subalgebra.pow_mem S hx2 k
    have heq : (⟨X ^ (2 * k), x_pow_mem_cusp hn⟩ : A) = (⟨X ^ 2, cusp_gen_x2_mem⟩ : A) ^ k := by
      apply Subtype.ext
      change X ^ (2 * k) = (X ^ 2) ^ k
      rw [pow_mul]
    rwa [heq]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hpow : (⟨X ^ 2, cusp_gen_x2_mem⟩ : A) ^ m * ⟨X ^ 3, cusp_gen_x3_mem⟩ ∈ S :=
      Subalgebra.mul_mem S (Subalgebra.pow_mem S hx2 m) hx3
    have heq : (⟨X ^ (2 * (m + 1) + 1), x_pow_mem_cusp hn⟩ : A) =
        (⟨X ^ 2, cusp_gen_x2_mem⟩ : A) ^ m * ⟨X ^ 3, cusp_gen_x3_mem⟩ := by
      apply Subtype.ext
      change X ^ (2 * m + 3) = (X ^ 2) ^ m * X ^ 3
      rw [pow_add, pow_mul]
    rwa [heq]

lemma mem_adjoin_cusp_aux (k : ℕ) :
    ∀ (p : B), (∀ m ≥ k, p.coeff m = 0) →
      ∀ hp : p.coeff 1 = 0,
        (⟨p, hp⟩ : A) ∈
          Algebra.adjoin ℂ ({⟨X ^ 2, cusp_gen_x2_mem⟩, ⟨X ^ 3, cusp_gen_x3_mem⟩} : Set A) := by
  induction k with
  | zero =>
    intro p hk hp
    have hp0 : (⟨p, hp⟩ : A) = 0 := by
      apply Subtype.ext; ext m; simp [hk m (Nat.zero_le m)]
    rw [hp0]; exact Subalgebra.zero_mem _
  | succ k ih =>
    intro p hk hp
    by_cases hk1 : k = 1
    · exact ih p (fun m hm => by
        rcases eq_or_lt_of_le hm with rfl | hlt
        · rwa [hk1]
        · exact hk m hlt) hp
    · let q : B := p - Polynomial.C (p.coeff k) * X ^ k
      have hq1 : q.coeff 1 = 0 := by
        simp [q, hp, Polynomial.coeff_X_pow, Ne.symm hk1]
      have hqk : ∀ m ≥ k, q.coeff m = 0 := fun m hm => by
        rcases eq_or_lt_of_le hm with rfl | hlt
        · simp [q, Polynomial.coeff_X_pow]
        · rw [Polynomial.coeff_sub, hk m hlt, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            if_neg (Nat.ne_of_gt hlt), mul_zero, sub_zero]
      have hqmem := ih q hqk hq1
      have hxk := x_pow_mem_adjoin k hk1
      have hcmem : algebraMap ℂ A (p.coeff k) ∈
          Algebra.adjoin ℂ ({⟨X ^ 2, cusp_gen_x2_mem⟩, ⟨X ^ 3, cusp_gen_x3_mem⟩} : Set A) :=
        Subalgebra.algebraMap_mem _ (p.coeff k)
      have hdecomp : (⟨p, hp⟩ : A) =
          ⟨q, hq1⟩ + algebraMap ℂ A (p.coeff k) * ⟨X ^ k, x_pow_mem_cusp hk1⟩ := by
        apply Subtype.ext
        change p = q + Polynomial.C (p.coeff k) * X ^ k
        simp [q]
      rw [hdecomp]
      exact add_mem hqmem (mul_mem hcmem hxk)

instance instFiniteTypeA : Algebra.FiniteType ℂ A :=
  ⟨⟨({⟨X ^ 2, cusp_gen_x2_mem⟩, ⟨X ^ 3, cusp_gen_x3_mem⟩} : Finset A),
    top_unique fun ⟨p, hp⟩ _ => by
      simpa only [Finset.coe_insert, Finset.coe_singleton] using
        mem_adjoin_cusp_aux (p.natDegree + 1) p
          (fun _ hm => Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hm)) hp⟩⟩

/-- Evaluation at the cusp origin `0`, `A →ₐ[ℂ] ℂ`. -/
noncomputable def evalZeroAlg : A →ₐ[ℂ] ℂ :=
  (Polynomial.aeval (0 : ℂ)).comp cuspSubalg.val

lemma evalZeroAlg_apply (a : A) : evalZeroAlg a = a.1.coeff 0 := by
  change Polynomial.aeval (0 : ℂ) a.1 = a.1.coeff 0
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
  simp

/-- Maximal ideal `𝔪₀ = { a ∈ A | a(0) = 0 }` of the cusp point in `A`. -/
noncomputable def m0 : Ideal A := RingHom.ker evalZeroAlg.toRingHom

lemma mem_m0_iff (a : A) : a ∈ m0 ↔ a.1.coeff 0 = 0 := by
  simp [m0, evalZeroAlg_apply]

instance instMaximalM0 : m0.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective evalZeroAlg.toRingHom fun z =>
    ⟨algebraMap ℂ A z, evalZeroAlg.commutes z⟩

/-- Stalk `A₀ = A_{𝔪₀}` of the cuspidal cubic at the cusp point. -/
abbrev A0 : Type := Localization.AtPrime m0

lemma algebraMap_AK_apply (a : A) : algebraMap A K a = algebraMap B K a.1 := rfl

lemma algebraMap_AK_ne_zero_of_primeCompl (s : m0.primeCompl) : algebraMap A K s.1 ≠ 0 := by
  have hs0 : s.1.1 ≠ 0 := fun h => s.2 ((mem_m0_iff s.1).mpr (by simp [h]))
  intro h
  exact hs0 (IsFractionRing.injective B K (by simpa [algebraMap_AK_apply] using h))

/-- Canonical embedding `A₀ →ₐ[A] K` of the cusp local ring into `ℂ(t)`. -/
noncomputable def a0ToK : A0 →ₐ[A] K :=
  IsLocalization.liftAlgHom (M := m0.primeCompl) (f := Algebra.ofId A K) fun s =>
    Ne.isUnit (algebraMap_AK_ne_zero_of_primeCompl s)

noncomputable instance instAlgebraA0K : Algebra A0 K :=
  a0ToK.toRingHom.toAlgebra

instance instScalarTowerAA0K : IsScalarTower A A0 K :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a => (a0ToK.commutes a).symm)

/-! ## 3. Trivial group `H = Spec ℂ`, trivial action, and contracting `ℂˣ`-action -/

/-- The trivial affine algebraic group `H = Spec ℂ`. -/
noncomputable def Htriv : AlgebraicGroupStruct ℂ where
  comul := (Algebra.TensorProduct.lid ℂ ℂ).symm.toAlgHom
  counit := AlgHom.id ℂ ℂ
  antipode := AlgHom.id ℂ ℂ
  coassoc r := by simp
  left_counit r := by simp
  right_counit r := by simp
  left_antipode r := by simp
  right_antipode r := by simp

/-- The trivial action of `H = Spec ℂ` on the cuspidal cubic `X = Spec A`. -/
noncomputable def actTriv : GroupCoaction Htriv A where
  coact := (Algebra.TensorProduct.lid ℂ A).symm.toAlgHom
  counit_coact a := by simp [Htriv]
  coassoc_coact a := by simp [Htriv]

lemma coact_eq_one_tmul {S : Type} [CommRing S] [Algebra ℂ S] {act : GroupCoaction Htriv S}
    (E : EquivVectorBundle Htriv act) (v : E.Carrier) :
    E.coact v = 1 ⊗ₜ[ℂ] v := by
  have h := E.counit_coact v
  have hmap : TensorProduct.map Htriv.counit.toLinearMap
      (LinearMap.id : E.Carrier →ₗ[ℂ] E.Carrier) = LinearMap.id := by
    ext x; simp [Htriv]
  rw [hmap, LinearMap.id_apply] at h
  simpa using congrArg (TensorProduct.lid ℂ E.Carrier).symm h

/-- Build an `Htriv`-equivariant bundle on `Spec A` from any f.g. projective `A`-module. -/
noncomputable def mkTrivBundle (P : Type) [AddCommGroup P] [Module ℂ P] [Module A P]
    [IsScalarTower ℂ A P] [Module.Finite A P] [Module.Projective A P] :
    EquivVectorBundle Htriv actTriv where
  Carrier := P
  coact := (TensorProduct.lid ℂ P).symm.toLinearMap
  counit_coact v := by simp [Htriv]
  coassoc_coact v := by simp [Htriv]
  smul_coact a v := by simp [actTriv, tensorScalarAction]

/-- Build an `Htriv`-equivariant morphism from any `A`-linear map. -/
def mkTrivHom {S : Type} [CommRing S] [Algebra ℂ S] {act : GroupCoaction Htriv S}
    {E F : EquivVectorBundle Htriv act} (f : E.Carrier →ₗ[S] F.Carrier) : EquivHom E F where
  toLinearMap := f
  equivariant v := by rw [coact_eq_one_tmul, coact_eq_one_tmul]; rfl

/-- Ambient `𝔸¹`-contraction `B →ₐ[ℂ] ℂ[T] ⊗[ℂ] B` sending `t ↦ T ⊗ t`. -/
noncomputable def ambientContract : B →ₐ[ℂ] Polynomial ℂ ⊗[ℂ] B :=
  Polynomial.aeval ((X : Polynomial ℂ) ⊗ₜ[ℂ] (X : B))

/-- Underlying `ℂ`-linear map of the `𝔸¹`-contraction on `A`: `∑ c_n t^n ↦ ∑ T^n ⊗ (c_n t^n)`. -/
noncomputable def cuspContractFun (a : A) : Polynomial ℂ ⊗[ℂ] A :=
  ∑ n ∈ a.1.support.attach,
    (X ^ n.1 : Polynomial ℂ) ⊗ₜ[ℂ]
      (⟨Polynomial.monomial n.1 (a.1.coeff n.1),
        mem_cuspSubalg_monomial (ne_one_of_mem_support a n.2) _⟩ : A)

lemma map_cuspContractFun (a : A) :
    Algebra.TensorProduct.map (AlgHom.id ℂ (Polynomial ℂ)) cuspSubalg.val (cuspContractFun a) =
      ambientContract a.1 := by
  unfold cuspContractFun
  rw [map_sum]
  have h1 : (∑ x ∈ a.1.support.attach,
      (X ^ x.1 : Polynomial ℂ) ⊗ₜ[ℂ] Polynomial.monomial x.1 (a.1.coeff x.1)) =
      ∑ n ∈ a.1.support,
        (X ^ n : Polynomial ℂ) ⊗ₜ[ℂ] Polynomial.monomial n (a.1.coeff n) :=
    Finset.sum_attach a.1.support
      (fun n => (X ^ n : Polynomial ℂ) ⊗ₜ[ℂ] Polynomial.monomial n (a.1.coeff n))
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.coe_val]
  rw [h1]
  have hasum : ambientContract a.1 =
      ∑ n ∈ a.1.support, ambientContract (Polynomial.C (a.1.coeff n) * X ^ n) := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow a.1]
    rw [map_sum]
  rw [hasum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ambientContract,
    Polynomial.aeval_C, Polynomial.aeval_X]
  have hpow : ∀ m : ℕ, ((X : Polynomial ℂ) ⊗ₜ[ℂ] (X : B)) ^ m = (X ^ m) ⊗ₜ[ℂ] (X ^ m) := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, ← pow_succ]
  rw [hpow n, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    ← TensorProduct.tmul_smul, Polynomial.smul_eq_C_mul]

lemma lTensor_cuspVal_injective (S : Type) [CommRing S] [Algebra ℂ S] :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id ℂ S) cuspSubalg.val) := by
  have hinj : Function.Injective (cuspSubalg.val.toLinearMap) := Subtype.val_injective
  have heq : (Algebra.TensorProduct.map (AlgHom.id ℂ S) cuspSubalg.val).toLinearMap =
      cuspSubalg.val.toLinearMap.lTensor S := by
    ext s a; rfl
  intro x y hxy
  have hxy' : cuspSubalg.val.toLinearMap.lTensor S x = cuspSubalg.val.toLinearMap.lTensor S y := by
    rw [← heq]; exact hxy
  exact Module.Flat.lTensor_preserves_injective_linearMap cuspSubalg.val.toLinearMap hinj hxy'

/-- The `𝔸¹`-contraction `A →ₐ[ℂ] ℂ[T] ⊗[ℂ] A` restricting `ambientContract`. -/
noncomputable def cuspContractExt : A →ₐ[ℂ] Polynomial ℂ ⊗[ℂ] A where
  toFun := cuspContractFun
  map_one' := lTensor_cuspVal_injective (Polynomial ℂ) (by simp [map_cuspContractFun])
  map_mul' a b := lTensor_cuspVal_injective (Polynomial ℂ)
    (by simp [map_cuspContractFun, map_mul])
  map_zero' := lTensor_cuspVal_injective (Polynomial ℂ) (by simp [map_cuspContractFun])
  map_add' a b := lTensor_cuspVal_injective (Polynomial ℂ)
    (by simp [map_cuspContractFun, map_add])
  commutes' c := lTensor_cuspVal_injective (Polynomial ℂ) (by
    change Algebra.TensorProduct.map (AlgHom.id ℂ (Polynomial ℂ)) cuspSubalg.val
        (cuspContractFun (algebraMap ℂ A c)) = _
    rw [map_cuspContractFun]
    exact (ambientContract.commutes c).trans (AlgHom.commutes
      (Algebra.TensorProduct.map (AlgHom.id ℂ (Polynomial ℂ)) cuspSubalg.val) c).symm)

lemma tensor_map_comp_apply {S₁ S₂ S₃ T₁ T₂ T₃ : Type}
    [CommRing S₁] [CommRing S₂] [CommRing S₃] [CommRing T₁] [CommRing T₂] [CommRing T₃]
    [Algebra ℂ S₁] [Algebra ℂ S₂] [Algebra ℂ S₃] [Algebra ℂ T₁] [Algebra ℂ T₂] [Algebra ℂ T₃]
    (f₂ : S₂ →ₐ[ℂ] S₃) (g₂ : T₂ →ₐ[ℂ] T₃) (f₁ : S₁ →ₐ[ℂ] S₂) (g₁ : T₁ →ₐ[ℂ] T₂)
    (x : S₁ ⊗[ℂ] T₁) :
    Algebra.TensorProduct.map f₂ g₂ (Algebra.TensorProduct.map f₁ g₁ x) =
      Algebra.TensorProduct.map (f₂.comp f₁) (g₂.comp g₁) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s t => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

lemma lid_map_cuspVal (w : ℂ ⊗[ℂ] A) :
    cuspSubalg.val (Algebra.TensorProduct.lid ℂ A w) =
      Algebra.TensorProduct.lid ℂ B
        (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) cuspSubalg.val w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The commuting `ℂˣ`-action on `Spec A` contracting `X` to the cusp origin. -/
noncomputable def cuspGmAction : ContractingGmAction Htriv actTriv :=
  let gmCoact : A →ₐ[ℂ] GmCoord ⊗[ℂ] A :=
    (Algebra.TensorProduct.map polyToGmCoord (AlgHom.id ℂ A)).comp cuspContractExt
  have hgmMap : ∀ a : A,
      Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) cuspSubalg.val (gmCoact a) =
        Algebra.TensorProduct.map polyToGmCoord (AlgHom.id ℂ B) (ambientContract a.1) := by
    intro a
    change Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) cuspSubalg.val
        (Algebra.TensorProduct.map polyToGmCoord (AlgHom.id ℂ A) (cuspContractFun a)) = _
    rw [tensor_map_comp_apply, ← map_cuspContractFun, tensor_map_comp_apply]
    rfl
  { coact := gmCoact
    counit_coact := fun a => Subtype.ext <| by
      have hf :
          ((Algebra.TensorProduct.lid ℂ B).toAlgHom.comp
            ((Algebra.TensorProduct.map gmCounit (AlgHom.id ℂ B)).comp
              ((Algebra.TensorProduct.map polyToGmCoord (AlgHom.id ℂ B)).comp
                ambientContract))) = AlgHom.id ℂ B := by
        apply Polynomial.algHom_ext
        have h1 : gmCounit (polyToGmCoord X) = 1 := by
          have hp : polyToGmCoord X = AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) :=
            Polynomial.aeval_X _
          rw [hp]
          exact (AddMonoidAlgebra.liftNC_single _ _ (1 : ℤ) (1 : ℂ)).trans (by simp)
        simp [ambientContract, h1]
      change cuspSubalg.val (Algebra.TensorProduct.lid ℂ A
        (Algebra.TensorProduct.map gmCounit (AlgHom.id ℂ A) (gmCoact a))) = a.1
      rw [lid_map_cuspVal, tensor_map_comp_apply]
      have hswap : Algebra.TensorProduct.map ((AlgHom.id ℂ ℂ).comp gmCounit)
          (cuspSubalg.val.comp (AlgHom.id ℂ A)) (gmCoact a) =
          Algebra.TensorProduct.map gmCounit (AlgHom.id ℂ B)
            (Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) cuspSubalg.val (gmCoact a)) := by
        rw [tensor_map_comp_apply]; rfl
      rw [hswap, hgmMap]
      exact AlgHom.congr_fun hf a.1
    coassoc_coact := fun a => by
      let m1 := Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) cuspSubalg.val
      have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) m1) := by
        intro x y hxy
        have hf1 : Function.Injective m1.toLinearMap := lTensor_cuspVal_injective GmCoord
        have hlin : (Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) m1).toLinearMap =
            m1.toLinearMap.lTensor GmCoord := by ext g w; rfl
        have hxy' : m1.toLinearMap.lTensor GmCoord x = m1.toLinearMap.lTensor GmCoord y := by
          rw [← hlin]; exact hxy
        exact Module.Flat.lTensor_preserves_injective_linearMap _ hf1 hxy'
      apply hinj
      let ambGm : B →ₐ[ℂ] GmCoord ⊗[ℂ] B :=
        (Algebra.TensorProduct.map polyToGmCoord (AlgHom.id ℂ B)).comp ambientContract
      have hlhs :
          Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) m1
            (Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) gmCoact (gmCoact a)) =
          Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) ambGm (ambGm a.1) := by
        have h1 : m1.comp gmCoact = ambGm.comp cuspSubalg.val := AlgHom.ext hgmMap
        rw [tensor_map_comp_apply, h1]
        have h2 : Algebra.TensorProduct.map ((AlgHom.id ℂ GmCoord).comp (AlgHom.id ℂ GmCoord))
            (ambGm.comp cuspSubalg.val) (gmCoact a) =
            Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) ambGm (m1 (gmCoact a)) := by
          rw [tensor_map_comp_apply]
        exact h2.trans (congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) ambGm)
          (hgmMap a))
      have hrhs :
          Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) m1
            (Algebra.TensorProduct.assoc ℂ ℂ ℂ GmCoord GmCoord A
              (Algebra.TensorProduct.map gmComul (AlgHom.id ℂ A) (gmCoact a))) =
          Algebra.TensorProduct.assoc ℂ ℂ ℂ GmCoord GmCoord B
            (Algebra.TensorProduct.map gmComul (AlgHom.id ℂ B) (ambGm a.1)) := by
        have hassoc : ∀ z : (GmCoord ⊗[ℂ] GmCoord) ⊗[ℂ] A,
            Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) m1
              (Algebra.TensorProduct.assoc ℂ ℂ ℂ GmCoord GmCoord A z) =
            Algebra.TensorProduct.assoc ℂ ℂ ℂ GmCoord GmCoord B
              (Algebra.TensorProduct.map (AlgHom.id ℂ (GmCoord ⊗[ℂ] GmCoord))
                cuspSubalg.val z) := by
          intro z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul uv x =>
            induction uv using TensorProduct.induction_on with
            | zero => simp
            | tmul u v => rfl
            | add p q hp hq => rw [TensorProduct.add_tmul, map_add, map_add, hp, hq,
                ← map_add, ← map_add, ← TensorProduct.add_tmul]
          | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
        rw [hassoc, tensor_map_comp_apply]
        change Algebra.TensorProduct.assoc ℂ ℂ ℂ GmCoord GmCoord B
            (Algebra.TensorProduct.map ((AlgHom.id ℂ _).comp gmComul)
              (cuspSubalg.val.comp (AlgHom.id ℂ A)) (gmCoact a)) = _
        have h2 : Algebra.TensorProduct.map ((AlgHom.id ℂ _).comp gmComul)
            (cuspSubalg.val.comp (AlgHom.id ℂ A)) (gmCoact a) =
            Algebra.TensorProduct.map gmComul (AlgHom.id ℂ B) (m1 (gmCoact a)) := by
          rw [tensor_map_comp_apply]; rfl
        rw [h2, hgmMap]; rfl
      rw [hlhs, hrhs]
      have hpoly :
          (Algebra.TensorProduct.map (AlgHom.id ℂ GmCoord) ambGm).comp ambGm =
          (Algebra.TensorProduct.assoc ℂ ℂ ℂ GmCoord GmCoord B).toAlgHom.comp
            ((Algebra.TensorProduct.map gmComul (AlgHom.id ℂ B)).comp ambGm) := by
        apply Polynomial.algHom_ext
        have h1 : gmComul (polyToGmCoord X) = polyToGmCoord X ⊗ₜ[ℂ] polyToGmCoord X := by
          have hp : polyToGmCoord X = AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) :=
            Polynomial.aeval_X _
          rw [hp]
          exact (AddMonoidAlgebra.liftNC_single _ _ (1 : ℤ) (1 : ℂ)).trans (by simp)
        simp [ambGm, ambientContract, h1]
      exact AlgHom.congr_fun hpoly a.1
    commutes := fun a => by
      have hact : ∀ x : A, actTriv.coact x = (1 : ℂ) ⊗ₜ[ℂ] x := fun _ => rfl
      rw [hact a, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      generalize gmCoact a = w
      induction w using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, map_zero]
      | tmul g x => rfl
      | add x y hx hy =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, ← hx, ← hy]
    basepoint := evalZeroAlg
    contractExt := cuspContractExt
    restrict_eq := Or.inl fun _ => rfl
    at_zero := fun a => Subtype.ext <| by
      have hf :
          ((Algebra.TensorProduct.lid ℂ B).toAlgHom.comp
            ((Algebra.TensorProduct.map polyEvalZero (AlgHom.id ℂ B)).comp ambientContract)) =
          (Algebra.ofId ℂ B).comp (Polynomial.aeval (0 : ℂ)) := by
        apply Polynomial.algHom_ext
        simp [ambientContract, polyEvalZero]
      change cuspSubalg.val (Algebra.TensorProduct.lid ℂ A
        (Algebra.TensorProduct.map polyEvalZero (AlgHom.id ℂ A) (cuspContractFun a))) =
        (algebraMap ℂ A (evalZeroAlg a)).1
      rw [lid_map_cuspVal, tensor_map_comp_apply]
      have hswap : Algebra.TensorProduct.map ((AlgHom.id ℂ ℂ).comp polyEvalZero)
          (cuspSubalg.val.comp (AlgHom.id ℂ A)) (cuspContractFun a) =
          Algebra.TensorProduct.map polyEvalZero (AlgHom.id ℂ B)
            (Algebra.TensorProduct.map (AlgHom.id ℂ (Polynomial ℂ)) cuspSubalg.val
              (cuspContractFun a)) := by
        rw [tensor_map_comp_apply]; rfl
      rw [hswap, map_cuspContractFun]
      exact AlgHom.congr_fun hf a.1 }

/-! ## 4. Canonical pullback homomorphism `π* : K^H(pt) →ₐ[ℂ] K^H(X)` -/

lemma k0Class_zero :
    k0Class (mkTrivBundle (Fin 0 → A)) = (0 : K0 Htriv actTriv) := by
  let Z := mkTrivBundle (Fin 0 → A)
  have hsub : Subsingleton Z.Carrier := inferInstanceAs (Subsingleton (Fin 0 → A))
  have hses : IsEquivShortExact Z Z Z :=
    ⟨mkTrivHom 0, mkTrivHom 0, fun _ _ _ => hsub.elim _ _,
      fun _ => ⟨0, hsub.elim _ _⟩,
      fun _ => ⟨fun _ => ⟨0, hsub.elim _ _⟩, fun _ => hsub.elim _ _⟩⟩
  have hmem : MvPolynomial.X Z - MvPolynomial.X Z - MvPolynomial.X Z ∈ k0RelIdeal Htriv actTriv :=
    Ideal.subset_span (Or.inl (Or.inl ⟨Z, Z, Z, hses, rfl⟩))
  have hq : k0Class Z - k0Class Z - k0Class Z = 0 := by
    simpa [k0Class, map_sub] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [sub_self, zero_sub, neg_eq_zero] at hq
  exact hq

lemma k0Class_eq_of_linearEquiv {E F : EquivVectorBundle Htriv actTriv}
    (e : E.Carrier ≃ₗ[A] F.Carrier) : k0Class E = k0Class F := by
  let Z := mkTrivBundle (Fin 0 → A)
  have hsub : Subsingleton Z.Carrier := inferInstanceAs (Subsingleton (Fin 0 → A))
  have hses : IsEquivShortExact Z E F :=
    ⟨mkTrivHom 0, mkTrivHom e.toLinearMap, fun _ _ _ => hsub.elim _ _,
      e.surjective, fun x =>
        ⟨fun hx => ⟨0, (e.map_eq_zero_iff.mp hx).symm⟩, by rintro ⟨_, rfl⟩; exact e.map_zero⟩⟩
  have hmem : MvPolynomial.X E - MvPolynomial.X Z - MvPolynomial.X F ∈ k0RelIdeal Htriv actTriv :=
    Ideal.subset_span (Or.inl (Or.inl ⟨Z, E, F, hses, rfl⟩))
  have hq : k0Class E - k0Class Z - k0Class F = 0 := by
    simpa [k0Class, map_sub] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [k0Class_zero, sub_zero, sub_eq_zero] at hq
  exact hq

lemma k0Class_unit : k0Class (unitBundle Htriv actTriv) = 1 := by
  have hmem : 1 - MvPolynomial.X (unitBundle Htriv actTriv) ∈ k0RelIdeal Htriv actTriv :=
    Ideal.subset_span (Or.inr rfl)
  have hq : (1 : K0 Htriv actTriv) - k0Class (unitBundle Htriv actTriv) = 0 := by
    simpa [k0Class, map_sub] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  exact (sub_eq_zero.mp hq).symm

lemma pointBundle_module_eq (V : EquivVectorBundle Htriv (pointCoaction Htriv)) :
    V.moduleA = V.moduleC := by
  apply Module.ext' V.moduleA V.moduleC
  intro c v
  have h : @SMul.smul ℂ V.Carrier V.moduleA.toSMul (c • (1 : ℂ)) v =
      @SMul.smul ℂ V.Carrier V.moduleC.toSMul c
        (@SMul.smul ℂ V.Carrier V.moduleA.toSMul (1 : ℂ) v) :=
    @IsScalarTower.smul_assoc ℂ ℂ V.Carrier _ _ _ V.scalarTower c (1 : ℂ) v
  have hone : @SMul.smul ℂ V.Carrier V.moduleA.toSMul (1 : ℂ) v = v :=
    @one_smul ℂ V.Carrier _ V.moduleA.toMulAction v
  rw [smul_eq_mul, mul_one, hone] at h
  exact h

lemma pointBundle_finiteC (V : EquivVectorBundle Htriv (pointCoaction Htriv)) :
    @Module.Finite ℂ V.Carrier _ V.addCommGroup.toAddCommMonoid V.moduleC := by
  have h := V.finite
  rwa [pointBundle_module_eq V] at h

/-- Canonical pullback bundle `A ⊗[ℂ] V` on `Spec A` of a point bundle `V`. -/
noncomputable def pullbackObj (V : EquivVectorBundle Htriv (pointCoaction Htriv)) :
    EquivVectorBundle Htriv actTriv :=
  letI : Module ℂ V.Carrier := V.moduleC
  haveI : Module.Finite ℂ V.Carrier := pointBundle_finiteC V
  mkTrivBundle (A ⊗[ℂ] V.Carrier)

lemma pointBundle_smul_eq (U : EquivVectorBundle Htriv (pointCoaction Htriv))
    (c : ℂ) (x : U.Carrier) :
    @SMul.smul ℂ U.Carrier U.moduleC.toSMul c x =
      @SMul.smul ℂ U.Carrier U.moduleA.toSMul c x := by
  have h : @SMul.smul ℂ U.Carrier U.moduleA.toSMul (c • (1 : ℂ)) x =
      @SMul.smul ℂ U.Carrier U.moduleC.toSMul c
        (@SMul.smul ℂ U.Carrier U.moduleA.toSMul (1 : ℂ) x) :=
    @IsScalarTower.smul_assoc ℂ ℂ U.Carrier _ _ _ U.scalarTower c (1 : ℂ) x
  have hone : @SMul.smul ℂ U.Carrier U.moduleA.toSMul (1 : ℂ) x = x :=
    @one_smul ℂ U.Carrier _ U.moduleA.toMulAction x
  rw [smul_eq_mul, mul_one, hone] at h
  exact h.symm

/-- Transport a `ℂ`-linear map across equal `Module ℂ` structures. -/
lemma pointLinMap_cast {X₁ X₂ : Type} [AddCommGroup X₁] [AddCommGroup X₂]
    (mA₁ mC₁ : Module ℂ X₁) (mA₂ mC₂ : Module ℂ X₂) (h₁ : mA₁ = mC₁) (h₂ : mA₂ = mC₂)
    (f : @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) X₁ X₂ _ _ mA₁ mA₂) :
    ∃ f' : @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) X₁ X₂ _ _ mC₁ mC₂,
      (f' : X₁ → X₂) = (f : X₁ → X₂) := by
  subst h₁; subst h₂; exact ⟨f, rfl⟩

/-- Transport a `ℂ`-tensor equivalence `(X₁ ⊗ X₂) ≃ X₃` across equal `Module ℂ` structures. -/
lemma pointTensorEquiv_cast {X₁ X₂ X₃ : Type} [AddCommGroup X₁] [AddCommGroup X₂]
    [AddCommGroup X₃] (mA₁ mC₁ : Module ℂ X₁) (mA₂ mC₂ : Module ℂ X₂) (mA₃ mC₃ : Module ℂ X₃)
    (h₁ : mA₁ = mC₁) (h₂ : mA₂ = mC₂) (h₃ : mA₃ = mC₃) :
    (letI := mA₁; letI := mA₂; letI := mA₃; (X₁ ⊗[ℂ] X₂) ≃ₗ[ℂ] X₃) →
      Nonempty (letI := mC₁; letI := mC₂; letI := mC₃; (X₁ ⊗[ℂ] X₂) ≃ₗ[ℂ] X₃) := by
  subst h₁; subst h₂; subst h₃; exact fun eqv => ⟨eqv⟩

/-- Base change `A ⊗[ℂ] -` preserves short exact sequences of `ℂ`-vector spaces. -/
lemma split_exact_lTensor {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W] (f : U →ₗ[ℂ] V) (g : V →ₗ[ℂ] W)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Function.Injective (f.lTensor A) ∧ Function.Surjective (g.lTensor A) ∧
      Function.Exact (f.lTensor A) (g.lTensor A) := by
  refine ⟨Module.Flat.lTensor_preserves_injective_linearMap f hf,
    LinearMap.lTensor_surjective A hg, ?_⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have hgs : ∀ w, g (s w) = w := fun w => LinearMap.congr_fun hs w
  have hex : ∀ v : V, ∃ u : U, f u = v - s (g v) := fun v =>
    (hfg (v - s (g v))).mp (by rw [map_sub, hgs, sub_self])
  let rFun (v : V) : U := (hex v).choose
  have hrFun (v : V) : f (rFun v) = v - s (g v) := (hex v).choose_spec
  let r : V →ₗ[ℂ] U :=
    { toFun := rFun
      map_add' := fun v₁ v₂ => hf (by
        rw [map_add, hrFun, hrFun, hrFun, map_add, map_add]; abel)
      map_smul' := fun c v => hf (by
        rw [RingHom.id_apply, map_smul, hrFun, hrFun, map_smul, map_smul, smul_sub]) }
  have hfr : f.comp r = LinearMap.id - s.comp g := LinearMap.ext hrFun
  have hgf : g.comp f = 0 := LinearMap.ext fun u => hfg.apply_apply_eq_zero u
  intro y
  refine ⟨fun hy => ⟨r.lTensor A y, ?_⟩, ?_⟩
  · have hstep : (f.lTensor A) ((r.lTensor A) y) = y - (s.lTensor A) ((g.lTensor A) y) := by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hfr, LinearMap.lTensor_sub]
      change (LinearMap.lTensor A LinearMap.id) y - (LinearMap.lTensor A (s.comp g)) y = _
      rw [LinearMap.lTensor_id, LinearMap.id_apply, LinearMap.lTensor_comp, LinearMap.comp_apply]
    rw [hstep, hy, map_zero]; exact sub_zero y
  · rintro ⟨x, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hgf, LinearMap.lTensor_zero,
      LinearMap.zero_apply]

/-- The `ℤ`-ring homomorphism `π₀* : K_0^H(pt) →+* K_0^H(X)`. -/
noncomputable def piStarK0 : K0 Htriv (pointCoaction Htriv) →+* K0 Htriv actTriv :=
  Ideal.Quotient.lift (k0RelIdeal Htriv (pointCoaction Htriv))
    (MvPolynomial.eval₂Hom (Int.castRingHom _) fun V => k0Class (pullbackObj V))
    (by
      suffices h : k0RelIdeal Htriv (pointCoaction Htriv) ≤
          RingHom.ker (MvPolynomial.eval₂Hom (Int.castRingHom _)
            fun V => k0Class (pullbackObj V)) from
        fun p hp => RingHom.mem_ker.mp (h hp)
      rw [k0RelIdeal, Ideal.span_le]
      rintro p ((⟨V', V, V'', ⟨f, g, hf, hg, hfg⟩, rfl⟩ | ⟨V, W, T, ⟨e, _⟩, rfl⟩) | hp)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, MvPolynomial.eval₂Hom_X']
        have ⟨f', hf'eq⟩ := pointLinMap_cast V'.moduleA V'.moduleC V.moduleA V.moduleC
          (pointBundle_module_eq V') (pointBundle_module_eq V) f.toLinearMap
        have ⟨g', hg'eq⟩ := pointLinMap_cast V.moduleA V.moduleC V''.moduleA V''.moduleC
          (pointBundle_module_eq V) (pointBundle_module_eq V'') g.toLinearMap
        let _ : Module ℂ V'.Carrier := V'.moduleC
        let _ : Module ℂ V.Carrier := V.moduleC
        let _ : Module ℂ V''.Carrier := V''.moduleC
        have hexact := split_exact_lTensor f' g' (hf'eq.symm ▸ hf) (hg'eq.symm ▸ hg)
          (hf'eq.symm ▸ hg'eq.symm ▸ hfg)
        let fA : (A ⊗[ℂ] V'.Carrier) →ₗ[A] (A ⊗[ℂ] V.Carrier) :=
          LinearMap.baseChange A f'
        let gA : (A ⊗[ℂ] V.Carrier) →ₗ[A] (A ⊗[ℂ] V''.Carrier) :=
          LinearMap.baseChange A g'
        have hfA : (fA : (A ⊗[ℂ] V'.Carrier) → (A ⊗[ℂ] V.Carrier)) = f'.lTensor A := by
          funext x; induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul a v => rfl
          | add x y hx hy => simp [hx, hy]
        have hgA : (gA : (A ⊗[ℂ] V.Carrier) → (A ⊗[ℂ] V''.Carrier)) = g'.lTensor A := by
          funext x; induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul a v => rfl
          | add x y hx hy => simp [hx, hy]
        have hses : IsEquivShortExact (pullbackObj V') (pullbackObj V) (pullbackObj V'') :=
          ⟨mkTrivHom fA, mkTrivHom gA, hfA.symm ▸ hexact.1, hgA.symm ▸ hexact.2.1,
            by
              change Function.Exact (fA : _ → _) (gA : _ → _)
              rw [hfA, hgA]; exact hexact.2.2⟩
        have hmem : MvPolynomial.X (pullbackObj V) - MvPolynomial.X (pullbackObj V') -
            MvPolynomial.X (pullbackObj V'') ∈ k0RelIdeal Htriv actTriv :=
          Ideal.subset_span (Or.inl (Or.inl ⟨_, _, _, hses, rfl⟩))
        simpa [k0Class, map_sub] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, MvPolynomial.eval₂Hom_X']
        let eC := (pointTensorEquiv_cast V.moduleA V.moduleC W.moduleA W.moduleC
          T.moduleA T.moduleC (pointBundle_module_eq V) (pointBundle_module_eq W)
          (pointBundle_module_eq T) e).some
        let _ : Module ℂ V.Carrier := V.moduleC
        let _ : Module ℂ W.Carrier := W.moduleC
        let _ : Module ℂ T.Carrier := T.moduleC
        let eA : ((A ⊗[ℂ] V.Carrier) ⊗[A] (A ⊗[ℂ] W.Carrier)) ≃ₗ[A] (A ⊗[ℂ] T.Carrier) :=
          (TensorProduct.AlgebraTensorModule.distribBaseChange ℂ A V.Carrier W.Carrier).symm.trans
            (eC.baseChange ℂ A (V.Carrier ⊗[ℂ] W.Carrier) T.Carrier)
        have hten : IsEquivTensor (pullbackObj V) (pullbackObj W) (pullbackObj T) :=
          ⟨eA, fun v w => by
            rw [coact_eq_one_tmul, coact_eq_one_tmul, coact_eq_one_tmul]
            change (1 : ℂ) ⊗ₜ[ℂ] eA (v ⊗ₜ[A] w) = ((1 : ℂ) * 1) ⊗ₜ[ℂ] eA (v ⊗ₜ[A] w)
            rw [one_mul]⟩
        have hmem : MvPolynomial.X (pullbackObj V) * MvPolynomial.X (pullbackObj W) -
            MvPolynomial.X (pullbackObj T) ∈ k0RelIdeal Htriv actTriv :=
          Ideal.subset_span (Or.inl (Or.inr ⟨_, _, _, hten, rfl⟩))
        simpa [k0Class, map_sub, map_mul] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      · rw [Set.mem_singleton_iff] at hp; subst hp
        simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, MvPolynomial.eval₂Hom_X']
        have heq : k0Class (pullbackObj (unitBundle Htriv (pointCoaction Htriv))) =
            k0Class (unitBundle Htriv actTriv) :=
          k0Class_eq_of_linearEquiv (Algebra.TensorProduct.rid ℂ A A).toLinearEquiv
        rw [heq, k0Class_unit, sub_self])

/-- The complexified `ℂ`-algebra pullback homomorphism `π* : K^H(pt) →ₐ[ℂ] K^H(X)`. -/
noncomputable def piStarKH : KH Htriv (pointCoaction Htriv) →ₐ[ℂ] KH Htriv actTriv :=
  Algebra.TensorProduct.map (AlgHom.id ℂ ℂ)
    (AlgHom.ofLinearMap piStarK0.toIntLinearMap piStarK0.map_one piStarK0.map_mul)

lemma isPullbackHom_piStarKH : IsPullbackHom Htriv actTriv piStarKH := by
  intro V P ⟨e, _⟩
  have h1 : piStarKH ((1 : ℂ) ⊗ₜ[ℤ] k0Class V) = (1 : ℂ) ⊗ₜ[ℤ] k0Class (pullbackObj V) := by
    rw [piStarKH, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact congrArg (fun q => (1 : ℂ) ⊗ₜ[ℤ] q) (MvPolynomial.eval₂Hom_X' _ _ V)
  rw [h1]
  exact congrArg (fun q => (1 : ℂ) ⊗ₜ[ℤ] q)
    (k0Class_eq_of_linearEquiv (E := pullbackObj V) (F := P) e)

/-! ## 5. Logarithmic derivative `logD : ℂ(t)ˣ →+ ℂ` at `t = 0` -/

/-- Logarithmic residue `(t^{-k} p)'(0) / (t^{-k} p)(0)` of a polynomial `p ∈ ℂ[t]`. -/
noncomputable def logDPoly (p : B) : ℂ :=
  p.coeff (p.natTrailingDegree + 1) / p.coeff p.natTrailingDegree

lemma logDPoly_of_coeff_zero_ne {p : B} (hp : p.coeff 0 ≠ 0) :
    logDPoly p = p.coeff 1 / p.coeff 0 := by
  have hd : p.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hp
  simp [logDPoly, hd]

lemma logDPoly_one : logDPoly 1 = 0 := by
  rw [logDPoly_of_coeff_zero_ne (by simp), Polynomial.coeff_one]; simp

lemma logDPoly_mul {p q : B} (hp : p ≠ 0) (hq : q ≠ 0) :
    logDPoly (p * q) = logDPoly p + logDPoly q := by
  set a := p.natTrailingDegree
  set b := q.natTrailingDegree
  have hpa : p.coeff a ≠ 0 := by
    simpa [Polynomial.trailingCoeff, a] using Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp
  have hqb : q.coeff b ≠ 0 := by
    simpa [Polynomial.trailingCoeff, b] using Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hq
  have hd : (p * q).natTrailingDegree = a + b := Polynomial.natTrailingDegree_mul hp hq
  have hc0 : (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hs : ∑ i ∈ Finset.range (a + b + 1), p.coeff i * q.coeff (a + b - i) =
        p.coeff a * q.coeff (a + b - a) := by
      refine Finset.sum_eq_single a (fun i hi hne => ?_) (fun habs => ?_)
      · have hle : i ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hia : i < a
        · simp [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hia]
        · have hjb : a + b - i < b := by omega
          simp [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hjb]
      · exact absurd (Finset.mem_range.mpr (by omega)) habs
    rw [hs, Nat.add_sub_cancel_left]
  have hc1 : (p * q).coeff (a + b + 1) =
      p.coeff a * q.coeff (b + 1) + p.coeff (a + 1) * q.coeff b := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    let pair : Finset ℕ := {a, a + 1}
    have hsub : ∀ i ∈ Finset.range (a + b + 2),
        i ∉ pair → p.coeff i * q.coeff (a + b + 1 - i) = 0 := by
      intro i hi hnot
      have hle : i ≤ a + b + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases hia : i < a
      · simp [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hia]
      · have hjb : a + b + 1 - i < b := by omega
        simp [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hjb]
    rw [← Finset.sum_subset (s₁ := pair)
      (by intro i hi; simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> exact Finset.mem_range.mpr (by omega))
      hsub, Finset.sum_pair (by omega)]
    have h1 : a + b + 1 - a = b + 1 := by omega
    have h2 : a + b + 1 - (a + 1) = b := by omega
    rw [h1, h2]
  unfold logDPoly
  rw [hd, hc0, hc1]
  change (p.coeff a * q.coeff (b + 1) + p.coeff (a + 1) * q.coeff b) / (p.coeff a * q.coeff b) =
    p.coeff (a + 1) / p.coeff a + q.coeff (b + 1) / q.coeff b
  field_simp [hpa, hqb]
  ring

lemma logD_wellDef {u : Kˣ} {p s p' s' : B} (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h1 : u.val * algebraMap B K s = algebraMap B K p)
    (h2 : u.val * algebraMap B K s' = algebraMap B K p') :
    logDPoly p - logDPoly s = logDPoly p' - logDPoly s' := by
  have hp : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    rcases mul_eq_zero.mp h1 with hu | hs0
    · exact u.ne_zero hu
    · exact hs (IsFractionRing.injective B K (by simpa using hs0))
  have hp' : p' ≠ 0 := by
    rintro rfl
    rw [map_zero] at h2
    rcases mul_eq_zero.mp h2 with hu | hs0
    · exact u.ne_zero hu
    · exact hs' (IsFractionRing.injective B K (by simpa using hs0))
  have heq : p * s' = p' * s := IsFractionRing.injective B K <| by
    rw [map_mul, map_mul, ← h1, ← h2]; ring
  have hlog := congrArg logDPoly heq
  rw [logDPoly_mul hp hs', logDPoly_mul hp' hs] at hlog
  linear_combination hlog

/-- Additive logarithmic-derivative homomorphism `logDFun : ℂ(t)ˣ → ℂ`. -/
noncomputable def logDFun (u : Kˣ) : ℂ :=
  let rep := (IsLocalization.surj (nonZeroDivisors B) u.val).choose
  logDPoly rep.1 - logDPoly rep.2.1

lemma logDFun_eq {u : Kˣ} {p s : B} (hs : s ≠ 0)
    (h : u.val * algebraMap B K s = algebraMap B K p) :
    logDFun u = logDPoly p - logDPoly s :=
  logD_wellDef
    (mem_nonZeroDivisors_iff_ne_zero.mp (IsLocalization.surj (nonZeroDivisors B) u.val).choose.2.2)
    hs (IsLocalization.surj (nonZeroDivisors B) u.val).choose_spec h

lemma logDFun_one : logDFun 1 = 0 := by
  simpa using logDFun_eq (u := 1) (p := 1) (s := 1) one_ne_zero (by simp)

lemma logDFun_mul (u v : Kˣ) : logDFun (u * v) = logDFun u + logDFun v := by
  obtain ⟨⟨pu, su⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors B) u.val
  obtain ⟨⟨pv, sv⟩, hv⟩ := IsLocalization.surj (nonZeroDivisors B) v.val
  have hsu : su.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp su.2
  have hsv : sv.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp sv.2
  have hpu : pu ≠ 0 := fun h => by
    rw [h, map_zero] at hu
    exact (mul_ne_zero u.ne_zero
      (fun hs0 => hsu (IsFractionRing.injective B K (by rwa [map_zero])))) hu
  have hpv : pv ≠ 0 := fun h => by
    rw [h, map_zero] at hv
    exact (mul_ne_zero v.ne_zero
      (fun hs0 => hsv (IsFractionRing.injective B K (by rwa [map_zero])))) hv
  have hprod : (u * v).val * algebraMap B K (su.1 * sv.1) = algebraMap B K (pu * pv) := by
    rw [Units.val_mul, map_mul, map_mul]
    calc u.val * v.val * (algebraMap B K su.1 * algebraMap B K sv.1)
        = (u.val * algebraMap B K su.1) * (v.val * algebraMap B K sv.1) := by ring
      _ = algebraMap B K pu * algebraMap B K pv := by rw [hu, hv]
  rw [logDFun_eq hsu hu, logDFun_eq hsv hv, logDFun_eq (mul_ne_zero hsu hsv) hprod,
    logDPoly_mul hpu hpv, logDPoly_mul hsu hsv]
  ring

lemma logDFun_pow (u : Kˣ) (n : ℕ) : logDFun (u ^ n) = (n : ℂ) * logDFun u := by
  induction n with
  | zero => simp [logDFun_one]
  | succ k ih => rw [pow_succ, logDFun_mul, ih]; push_cast; ring

lemma logDFun_of_poly (u : Kˣ) (p : B) (hu : u.val = algebraMap B K p) :
    logDFun u = logDPoly p := by
  simpa [logDPoly_one] using logDFun_eq (u := u) (p := p) (s := 1) one_ne_zero (by simp [hu])

lemma logDFun_unit_B (u : Bˣ) : logDFun (Units.map (algebraMap B K).toMonoidHom u) = 0 := by
  rw [logDFun_of_poly _ u.val rfl]
  rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨c, hc, hcu⟩
  rw [← hcu, logDPoly_of_coeff_zero_ne (by simpa using hc.ne_zero), Polynomial.coeff_C_succ,
    zero_div]

lemma logDFun_unit_A0 (u : A0ˣ) : logDFun (Units.map (algebraMap A0 K).toMonoidHom u) = 0 := by
  obtain ⟨⟨a, s⟩, hus⟩ := IsLocalization.surj m0.primeCompl u.val
  obtain ⟨⟨b, t⟩, hut⟩ := IsLocalization.surj m0.primeCompl u.inv
  have hs0 : s.1.1.coeff 0 ≠ 0 := fun hs => s.2 ((mem_m0_iff s.1).mpr hs)
  have ht0 : t.1.1.coeff 0 ≠ 0 := fun ht => t.2 ((mem_m0_iff t.1).mpr ht)
  have ha0 : a.1.coeff 0 ≠ 0 := by
    have hab : algebraMap A A0 (a * b) = algebraMap A A0 (s.1 * t.1) := by
      rw [map_mul, map_mul, ← hus, ← hut]
      calc u.val * algebraMap A A0 s.1 * (u.inv * algebraMap A A0 t.1)
          = (u.val * u.inv) * (algebraMap A A0 s.1 * algebraMap A A0 t.1) := by ring
        _ = algebraMap A A0 s.1 * algebraMap A A0 t.1 := by rw [u.val_inv, one_mul]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists m0.primeCompl A0).mp hab
    have hc0 : c.1.1.coeff 0 ≠ 0 := fun h => c.2 ((mem_m0_iff c.1).mpr h)
    have hev := congrArg evalZeroAlg hc
    simp only [map_mul, evalZeroAlg_apply] at hev
    intro ha
    rw [ha, zero_mul, mul_zero] at hev
    exact mul_ne_zero hc0 (mul_ne_zero hs0 ht0) hev.symm
  have hsne : s.1.1 ≠ 0 := fun h => hs0 (by simp [h])
  have hmul : (Units.map (algebraMap A0 K).toMonoidHom u).val * algebraMap B K s.1.1 =
      algebraMap B K a.1 := by
    change algebraMap A0 K u.val * algebraMap A K s.1 = algebraMap A K a
    rw [IsScalarTower.algebraMap_apply A A0 K s.1, ← map_mul, hus,
      ← IsScalarTower.algebraMap_apply A A0 K a]
  rw [logDFun_eq hsne hmul, logDPoly_of_coeff_zero_ne ha0, logDPoly_of_coeff_zero_ne hs0,
    coeff_one_eq_zero a, coeff_one_eq_zero s.1]
  simp

/-! ## 6. Truncated Chern character `chMod` on f.g. projective `A`-modules -/

/-- Lift an `A₀`-basis of `A₀ ⊗_A P` to a `K`-basis of `K ⊗_A P`. -/
noncomputable def liftBasisA0 {P ι : Type} [AddCommGroup P] [Module A P]
    (b0 : Module.Basis ι A0 (A0 ⊗[A] P)) : Module.Basis ι K (K ⊗[A] P) :=
  (b0.baseChange K).map (TensorProduct.AlgebraTensorModule.cancelBaseChange A A0 K K P)

/-- Lift a `B`-basis of `B ⊗_A P` to a `K`-basis of `K ⊗_A P`. -/
noncomputable def liftBasisB {P ι : Type} [AddCommGroup P] [Module A P]
    (bB : Module.Basis ι B (B ⊗[A] P)) : Module.Basis ι K (K ⊗[A] P) :=
  (bB.baseChange K).map (TensorProduct.AlgebraTensorModule.cancelBaseChange A B K K P)

lemma cancelBaseChange_one_tmul_smul (S P : Type)
    [CommSemiring S] [Algebra A S] [Algebra S K] [IsScalarTower A S K]
    [AddCommGroup P] [Module A P] (r : S) (w : S ⊗[A] P) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K P (1 ⊗ₜ[S] (r • w)) =
      algebraMap S K r •
        TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K P (1 ⊗ₜ[S] w) := by
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

lemma toMatrix_liftBasisA0 {P ι : Type} [AddCommGroup P] [Module A P] [Fintype ι] [DecidableEq ι]
    (b0 b0' : Module.Basis ι A0 (A0 ⊗[A] P)) :
    (liftBasisA0 b0).toMatrix (liftBasisA0 b0') =
      (algebraMap A0 K).mapMatrix (b0.toMatrix b0') := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Module.Basis.toMatrix_apply,
    Module.Basis.toMatrix_apply]
  have hexp : liftBasisA0 b0' j =
      ∑ k : ι, algebraMap A0 K ((b0.repr (b0' j)) k) • liftBasisA0 b0 k := by
    let cancel := TensorProduct.AlgebraTensorModule.cancelBaseChange A A0 K K P
    have hdef : ∀ (x : Module.Basis ι A0 (A0 ⊗[A] P)) (m : ι),
        liftBasisA0 x m = cancel (1 ⊗ₜ[A0] x m) := fun x m => by
      simp [liftBasisA0, cancel]
    let c := b0.repr (b0' j)
    have hsum : b0' j = ∑ k : ι, c k • b0 k := (b0.sum_repr (b0' j)).symm
    change liftBasisA0 b0' j = ∑ k : ι, algebraMap A0 K (c k) • liftBasisA0 b0 k
    rw [hdef b0' j, hsum, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hdef b0 k]
    exact cancelBaseChange_one_tmul_smul A0 P (c k) (b0 k)
  rw [hexp, map_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ k : ι,
      ((liftBasisA0 b0).repr (algebraMap A0 K ((b0.repr (b0' j)) k) • liftBasisA0 b0 k)) i =
        if k = i then algebraMap A0 K ((b0.repr (b0' j)) k) else 0 := fun k => by
    rw [LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_apply]
  simp_rw [hterm]
  simp

lemma toMatrix_liftBasisB {P ι : Type} [AddCommGroup P] [Module A P] [Fintype ι] [DecidableEq ι]
    (bB bB' : Module.Basis ι B (B ⊗[A] P)) :
    (liftBasisB bB).toMatrix (liftBasisB bB') =
      (algebraMap B K).mapMatrix (bB.toMatrix bB') := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Module.Basis.toMatrix_apply,
    Module.Basis.toMatrix_apply]
  have hexp : liftBasisB bB' j =
      ∑ k : ι, algebraMap B K ((bB.repr (bB' j)) k) • liftBasisB bB k := by
    let cancel := TensorProduct.AlgebraTensorModule.cancelBaseChange A B K K P
    have hdef : ∀ (x : Module.Basis ι B (B ⊗[A] P)) (m : ι),
        liftBasisB x m = cancel (1 ⊗ₜ[B] x m) := fun x m => by
      simp [liftBasisB, cancel]
    let c := bB.repr (bB' j)
    have hsum : bB' j = ∑ k : ι, c k • bB k := (bB.sum_repr (bB' j)).symm
    change liftBasisB bB' j = ∑ k : ι, algebraMap B K (c k) • liftBasisB bB k
    rw [hdef bB' j, hsum, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hdef bB k]
    exact cancelBaseChange_one_tmul_smul B P (c k) (bB k)
  rw [hexp, map_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ k : ι,
      ((liftBasisB bB).repr (algebraMap B K ((bB.repr (bB' j)) k) • liftBasisB bB k)) i =
        if k = i then algebraMap B K ((bB.repr (bB' j)) k) else 0 := fun k => by
    rw [LinearEquiv.map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_apply]
  simp_rw [hterm]
  simp

/-- Invertible transition determinant unit in `Sˣ` between two finite `S`-bases. -/
noncomputable def basisDetUnit {S M ι : Type} [CommRing S] [AddCommMonoid M] [Module S M]
    [Fintype ι] [DecidableEq ι] (b₁ b₂ : Module.Basis ι S M) : Sˣ where
  val := (b₁.toMatrix b₂).det
  inv := (b₂.toMatrix b₁).det
  val_inv := by rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
  inv_val := by rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]

/-- Transition-determinant unit in `Kˣ` comparing `b0` on `A₀ ⊗_A P` and `bB` on `B ⊗_A P`. -/
noncomputable def transDet {P ι : Type} [AddCommGroup P] [Module A P] [Fintype ι] [DecidableEq ι]
    (b0 : Module.Basis ι A0 (A0 ⊗[A] P)) (bB : Module.Basis ι B (B ⊗[A] P)) : Kˣ :=
  basisDetUnit (liftBasisB bB) (liftBasisA0 b0)

/-- First-order cusp invariant computed from chosen bases `b0` and `bB`. -/
noncomputable def basisInv {P ι : Type} [AddCommGroup P] [Module A P] [Fintype ι] [DecidableEq ι]
    (b0 : Module.Basis ι A0 (A0 ⊗[A] P)) (bB : Module.Basis ι B (B ⊗[A] P)) : ℂ :=
  logDFun (transDet b0 bB)

lemma map_det_ringHom {R₁ R₂ ι : Type} [CommRing R₁] [CommRing R₂] [Fintype ι] [DecidableEq ι]
    (f : R₁ →+* R₂) (M : Matrix ι ι R₁) :
    (f.mapMatrix M).det = f M.det := by
  simp only [Matrix.det_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, map_prod]

lemma basisInv_indep_same {P ι : Type} [AddCommGroup P] [Module A P] [Fintype ι] [DecidableEq ι]
    (b0 b0' : Module.Basis ι A0 (A0 ⊗[A] P)) (bB bB' : Module.Basis ι B (B ⊗[A] P)) :
    basisInv b0' bB' = basisInv b0 bB := by
  let uB : Bˣ := basisDetUnit bB' bB
  let u0 : A0ˣ :=
    { val := (b0.toMatrix b0').det
      inv := (b0'.toMatrix b0).det
      val_inv := by rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
      inv_val := by rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one] }
  have hdet : transDet b0' bB' =
      Units.map (algebraMap B K).toMonoidHom uB * transDet b0 bB *
        Units.map (algebraMap A0 K).toMonoidHom u0 := by
    ext
    simp only [transDet, basisDetUnit, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe]
    have hmul : (liftBasisB bB').toMatrix (liftBasisA0 b0') =
        (liftBasisB bB').toMatrix (liftBasisB bB) *
          (liftBasisB bB).toMatrix (liftBasisA0 b0) *
          (liftBasisA0 b0).toMatrix (liftBasisA0 b0') := by
      rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_mul_toMatrix]
    have hdB : ((algebraMap B K).mapMatrix (bB'.toMatrix bB)).det = algebraMap B K uB.val :=
      map_det_ringHom (algebraMap B K) (bB'.toMatrix bB)
    have hd0 : ((algebraMap A0 K).mapMatrix (b0.toMatrix b0')).det = algebraMap A0 K u0.val :=
      map_det_ringHom (algebraMap A0 K) (b0.toMatrix b0')
    rw [hmul, Matrix.det_mul, Matrix.det_mul, toMatrix_liftBasisB, toMatrix_liftBasisA0, hdB, hd0]
  unfold basisInv
  rw [hdet, logDFun_mul, logDFun_mul, logDFun_unit_B, logDFun_unit_A0, zero_add, add_zero]

lemma basisInv_indep {P ι κ : Type} [AddCommGroup P] [Module A P]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b0 : Module.Basis ι A0 (A0 ⊗[A] P)) (bB : Module.Basis ι B (B ⊗[A] P))
    (b0' : Module.Basis κ A0 (A0 ⊗[A] P)) (bB' : Module.Basis κ B (B ⊗[A] P)) :
    basisInv b0' bB' = basisInv b0 bB := by
  have hcard : Fintype.card κ = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis (liftBasisA0 b0'),
      ← Module.finrank_eq_card_basis (liftBasisA0 b0)]
  let e : κ ≃ ι := Fintype.equivOfCardEq hcard
  have hre : basisInv (b0'.reindex e) (bB'.reindex e) = basisInv b0' bB' := by
    unfold basisInv
    congr 1; apply Units.ext
    change ((liftBasisB (bB'.reindex e)).toMatrix (liftBasisA0 (b0'.reindex e))).det =
      ((liftBasisB bB').toMatrix (liftBasisA0 b0')).det
    have hmat : (liftBasisB (bB'.reindex e)).toMatrix (liftBasisA0 (b0'.reindex e)) =
        Matrix.reindex e e ((liftBasisB bB').toMatrix (liftBasisA0 b0')) := by
      ext i j
      change ((liftBasisB (bB'.reindex e)).repr (liftBasisA0 (b0'.reindex e) j)) i =
        ((liftBasisB bB').repr (liftBasisA0 b0' (e.symm j))) (e.symm i)
      have h0 : liftBasisA0 (b0'.reindex e) = (liftBasisA0 b0').reindex e := by
        ext k; simp [liftBasisA0]
      have hB : liftBasisB (bB'.reindex e) = (liftBasisB bB').reindex e := by
        ext k; simp [liftBasisB]
      rw [h0, hB, Module.Basis.reindex_apply, Module.Basis.repr_reindex,
        Finsupp.mapDomain_equiv_apply]
    rw [hmat, Matrix.det_reindex_self]
  rw [← hre, basisInv_indep_same b0 (b0'.reindex e) bB (bB'.reindex e)]

/-- Generic rank of `P` over `K = ℂ(t)`. -/
noncomputable def rkNat (P : Type) [AddCommGroup P] [Module A P] : ℕ :=
  Module.finrank K (K ⊗[A] P)

lemma exists_fin_basis_A0 (P : Type) [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] :
    Nonempty (Module.Basis (Fin (rkNat P)) A0 (A0 ⊗[A] P)) := by
  have : Module.Free A0 (A0 ⊗[A] P) :=
    @Module.free_of_flat_of_isLocalRing A0 (A0 ⊗[A] P) _
      (@TensorProduct.addCommGroup A _ A0 P _ _ _ _) _ _ _ _
  let b := Module.Free.chooseBasis A0 (A0 ⊗[A] P)
  let _ : Fintype (Module.Free.ChooseBasisIndex A0 (A0 ⊗[A] P)) :=
    Module.Free.ChooseBasisIndex.fintype A0 (A0 ⊗[A] P)
  have hc : Fintype.card (Module.Free.ChooseBasisIndex A0 (A0 ⊗[A] P)) = rkNat P :=
    (Module.finrank_eq_card_basis (liftBasisA0 b)).symm
  exact ⟨b.reindex (Fintype.equivFinOfCardEq hc)⟩

lemma exists_fin_basis_B (P : Type) [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] :
    Nonempty (Module.Basis (Fin (rkNat P)) B (B ⊗[A] P)) := by
  have : Module.IsTorsionFree B (B ⊗[A] P) := by
    obtain ⟨f, hf⟩ := Module.projective_def'.mp
      (inferInstance : Module.Projective B (B ⊗[A] P))
    have hinj : Function.Injective f := fun x y hxy => by
      have hx : Finsupp.linearCombination B id (f x) = x := LinearMap.congr_fun hf x
      have hy : Finsupp.linearCombination B id (f y) = y := LinearMap.congr_fun hf y
      rw [← hx, ← hy, hxy]
    exact Function.Injective.moduleIsTorsionFree (R := B) f hinj fun r m => f.map_smul r m
  have : Module.Free B (B ⊗[A] P) := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis B (B ⊗[A] P)
  let _ : Fintype (Module.Free.ChooseBasisIndex B (B ⊗[A] P)) :=
    Module.Free.ChooseBasisIndex.fintype B (B ⊗[A] P)
  have hc : Fintype.card (Module.Free.ChooseBasisIndex B (B ⊗[A] P)) = rkNat P :=
    (Module.finrank_eq_card_basis (liftBasisB b)).symm
  exact ⟨b.reindex (Fintype.equivFinOfCardEq hc)⟩

/-- Truncated Chern character `(rk(P), c₁(P)) ∈ ℤ ⋉ ℂ` of a f.g. projective `A`-module `P`. -/
noncomputable def chMod (P : Type) [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] : DualIntC :=
  ⟨(rkNat P : ℤ), basisInv (exists_fin_basis_A0 P).some (exists_fin_basis_B P).some⟩

lemma chMod_eq {P ι : Type} [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] [Fintype ι] [DecidableEq ι]
    (b0 : Module.Basis ι A0 (A0 ⊗[A] P)) (bB : Module.Basis ι B (B ⊗[A] P)) :
    chMod P = ⟨(Fintype.card ι : ℤ), basisInv b0 bB⟩ := by
  apply DualIntC.ext
  · change (rkNat P : ℤ) = (Fintype.card ι : ℤ)
    exact congrArg Nat.cast (Module.finrank_eq_card_basis (liftBasisA0 b0))
  · exact (basisInv_indep (exists_fin_basis_A0 P).some (exists_fin_basis_B P).some b0 bB).symm

lemma chMod_congr {P Q : Type} [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P] [AddCommGroup Q] [Module A Q] [Module.Finite A Q]
    [Module.Projective A Q] (e : P ≃ₗ[A] Q) :
    chMod P = chMod Q := by
  let b0 := (exists_fin_basis_A0 P).some
  let bB := (exists_fin_basis_B P).some
  let b0Q := b0.map (e.baseChange A A0 P Q)
  let bBQ := bB.map (e.baseChange A B P Q)
  rw [chMod_eq b0 bB, chMod_eq b0Q bBQ]
  apply DualIntC.ext
  · rfl
  change logDFun (transDet b0 bB) = logDFun (transDet b0Q bBQ)
  congr 1; apply Units.ext
  change ((liftBasisB bB).toMatrix (liftBasisA0 b0)).det =
    ((liftBasisB bBQ).toMatrix (liftBasisA0 b0Q)).det
  have hmat : (liftBasisB bBQ).toMatrix (liftBasisA0 b0Q) =
      (liftBasisB bB).toMatrix (liftBasisA0 b0) := by
    have hcomm : ∀ (S : Type) [CommSemiring S] [Algebra A S] [Algebra S K] [IsScalarTower A S K]
        (w : S ⊗[A] P),
        TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K Q
          (1 ⊗ₜ[S] (e.baseChange A S P Q) w) =
        (e.baseChange A K P Q)
          (TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K P (1 ⊗ₜ[S] w)) := by
      intro S _ _ _ _ w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul r p => rfl
      | add x y hx hy =>
        rw [map_add, TensorProduct.tmul_add, map_add, hx, hy, ← map_add, ← map_add,
          ← TensorProduct.tmul_add]
    have h0 : liftBasisA0 b0Q = (liftBasisA0 b0).map (e.baseChange A K P Q) := by
      ext i
      simp only [liftBasisA0, b0Q, Module.Basis.map_apply, Module.Basis.baseChange_apply]
      exact hcomm A0 (b0 i)
    have hB : liftBasisB bBQ = (liftBasisB bB).map (e.baseChange A K P Q) := by
      ext i
      simp only [liftBasisB, bBQ, Module.Basis.map_apply, Module.Basis.baseChange_apply]
      exact hcomm B (bB i)
    rw [h0, hB]
    ext i j
    simp [Module.Basis.toMatrix_apply]
  rw [hmat]

lemma cancelBaseChange_prodRight_symm (S P Q : Type)
    [CommSemiring S] [Algebra A S] [Algebra S K] [IsScalarTower A S K]
    [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (u : S ⊗[A] P) (v : S ⊗[A] Q) :
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K (P × Q))
      (1 ⊗ₜ[S] (TensorProduct.prodRight A S S P Q).symm (u, v)) =
    (TensorProduct.prodRight A K K P Q).symm
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K P (1 ⊗ₜ[S] u),
       TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K Q (1 ⊗ₜ[S] v)) := by
  let cPQ := TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K (P × Q)
  let cP := TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K P
  let cQ := TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K Q
  let pS := (TensorProduct.prodRight A S S P Q).symm
  let pK := (TensorProduct.prodRight A K K P Q).symm
  have hl : ∀ x : S ⊗[A] P, cPQ (1 ⊗ₜ[S] pS (x, 0)) = pK (cP (1 ⊗ₜ[S] x), 0) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero =>
      have h0S : ((0 : S ⊗[A] P), (0 : S ⊗[A] Q)) = 0 := rfl
      have h0K : ((0 : K ⊗[A] P), (0 : K ⊗[A] Q)) = 0 := rfl
      rw [h0S, map_zero, TensorProduct.tmul_zero, map_zero, TensorProduct.tmul_zero,
        map_zero, h0K, map_zero]
    | tmul r p => rfl
    | add x y hx hy =>
      have haS : (x + y, (0 : S ⊗[A] Q)) = (x, 0) + (y, 0) := by ext <;> simp
      rw [haS, map_add, TensorProduct.tmul_add, map_add, hx, hy, ← map_add, Prod.mk_add_mk,
        add_zero, ← map_add, ← TensorProduct.tmul_add]
  have hr : ∀ y : S ⊗[A] Q, cPQ (1 ⊗ₜ[S] pS (0, y)) = pK (0, cQ (1 ⊗ₜ[S] y)) := fun y => by
    induction y using TensorProduct.induction_on with
    | zero =>
      have h0S : ((0 : S ⊗[A] P), (0 : S ⊗[A] Q)) = 0 := rfl
      have h0K : ((0 : K ⊗[A] P), (0 : K ⊗[A] Q)) = 0 := rfl
      rw [h0S, map_zero, TensorProduct.tmul_zero, map_zero, TensorProduct.tmul_zero,
        map_zero, h0K, map_zero]
    | tmul r q => rfl
    | add x y hx hy =>
      have haS : ((0 : S ⊗[A] P), x + y) = (0, x) + (0, y) := by ext <;> simp
      rw [haS, map_add, TensorProduct.tmul_add, map_add, hx, hy, ← map_add, Prod.mk_add_mk,
        zero_add, ← map_add, ← TensorProduct.tmul_add]
  have huv : (u, v) = (u, 0) + (0, v) := by ext <;> simp
  rw [huv, map_add, TensorProduct.tmul_add, map_add, hl u, hr v, ← map_add, Prod.mk_add_mk,
    add_zero, zero_add]

lemma liftBasis_prod {S P Q ι κ : Type}
    [CommSemiring S] [Algebra A S] [Algebra S K] [IsScalarTower A S K]
    [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (bP : Module.Basis ι S (S ⊗[A] P)) (bQ : Module.Basis κ S (S ⊗[A] Q)) :
    (((bP.prod bQ).map (TensorProduct.prodRight A S S P Q).symm).baseChange K).map
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K (P × Q)) =
      (((bP.baseChange K).map (TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K P)).prod
        ((bQ.baseChange K).map
          (TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K Q))).map
        (TensorProduct.prodRight A K K P Q).symm := by
  ext (i | j)
  · simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply, Module.Basis.prod_apply,
      LinearMap.coe_inl, Function.comp_apply, Sum.elim_inl]
    exact (cancelBaseChange_prodRight_symm S P Q (bP i) 0).trans (by
      rw [TensorProduct.tmul_zero, map_zero])
  · simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply, Module.Basis.prod_apply,
      LinearMap.coe_inr, Function.comp_apply, Sum.elim_inr]
    exact (cancelBaseChange_prodRight_symm S P Q 0 (bQ j)).trans (by
      rw [TensorProduct.tmul_zero, map_zero])

lemma chMod_prod (P Q : Type) [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P] [AddCommGroup Q] [Module A Q] [Module.Finite A Q]
    [Module.Projective A Q] :
    chMod (P × Q) = chMod P + chMod Q := by
  let b0P := (exists_fin_basis_A0 P).some
  let bBP := (exists_fin_basis_B P).some
  let b0Q := (exists_fin_basis_A0 Q).some
  let bBQ := (exists_fin_basis_B Q).some
  let b0 : Module.Basis (Fin (rkNat P) ⊕ Fin (rkNat Q)) A0 (A0 ⊗[A] (P × Q)) :=
    (b0P.prod b0Q).map (TensorProduct.prodRight A A0 A0 P Q).symm
  let bB : Module.Basis (Fin (rkNat P) ⊕ Fin (rkNat Q)) B (B ⊗[A] (P × Q)) :=
    (bBP.prod bBQ).map (TensorProduct.prodRight A B B P Q).symm
  rw [chMod_eq b0 bB, chMod_eq b0P bBP, chMod_eq b0Q bBQ]
  apply DualIntC.ext
  · change ((Fintype.card (Fin (rkNat P) ⊕ Fin (rkNat Q)) : ℕ) : ℤ) =
      ((Fintype.card (Fin (rkNat P)) : ℕ) : ℤ) + ((Fintype.card (Fin (rkNat Q)) : ℕ) : ℤ)
    rw [Fintype.card_sum, Nat.cast_add]
  · change basisInv b0 bB = basisInv b0P bBP + basisInv b0Q bBQ
    have h0 : liftBasisA0 b0 =
        ((liftBasisA0 b0P).prod (liftBasisA0 b0Q)).map
          (TensorProduct.prodRight A K K P Q).symm := liftBasis_prod b0P b0Q
    have hB : liftBasisB bB =
        ((liftBasisB bBP).prod (liftBasisB bBQ)).map
          (TensorProduct.prodRight A K K P Q).symm := liftBasis_prod bBP bBQ
    have hmat : (liftBasisB bB).toMatrix (liftBasisA0 b0) =
        Matrix.fromBlocks ((liftBasisB bBP).toMatrix (liftBasisA0 b0P)) 0 0
          ((liftBasisB bBQ).toMatrix (liftBasisA0 b0Q)) := by
      rw [h0, hB]
      ext (i | i) (j | j) <;> simp [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inl,
        Module.Basis.prod_repr_inr]
    have hunit : transDet b0 bB = transDet b0P bBP * transDet b0Q bBQ := by
      ext
      change ((liftBasisB bB).toMatrix (liftBasisA0 b0)).det = _
      rw [hmat, Matrix.det_fromBlocks_zero₂₁]; rfl
    unfold basisInv
    rw [hunit, logDFun_mul]

lemma chMod_shortExact {P' P P'' : Type} [AddCommGroup P'] [Module A P'] [Module.Finite A P']
    [Module.Projective A P'] [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P] [AddCommGroup P''] [Module A P''] [Module.Finite A P'']
    [Module.Projective A P''] (f : P' →ₗ[A] P) (g : P →ₗ[A] P'')
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    chMod P = chMod P' + chMod P'' := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have hgs : ∀ z, g (s z) = z := fun z => LinearMap.congr_fun hs z
  let φ : (P' × P'') →ₗ[A] P := f.coprod s
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ h
      simp only [φ, LinearMap.coprod_apply] at h
      have hz : z₁ = z₂ := by
        have hg_eq := congrArg g h
        simp only [map_add, hfg.apply_apply_eq_zero, zero_add, hgs] at hg_eq
        exact hg_eq
      subst hz
      exact Prod.ext (hf (add_right_cancel h)) rfl
    · intro y
      obtain ⟨x, hx⟩ := (hfg (y - s (g y))).mp (by simp [hgs])
      exact ⟨(x, g y), by simp [φ, hx]⟩
  rw [← chMod_congr (LinearEquiv.ofBijective φ hbij), chMod_prod]

lemma distribBaseChange_symm_tmul (S P Q : Type) [CommSemiring S] [Algebra A S]
    [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (r s : S) (p : P) (q : Q) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange A S P Q).symm
        ((r ⊗ₜ[A] p) ⊗ₜ[S] (s ⊗ₜ[A] q)) =
      (r * s) ⊗ₜ[A] (p ⊗ₜ[A] q) := by
  let d := TensorProduct.AlgebraTensorModule.distribBaseChange A S P Q
  apply d.injective
  rw [d.apply_symm_apply]
  have h1 : (r * s) ⊗ₜ[A] (p ⊗ₜ[A] q) = (r * s) • ((1 : S) ⊗ₜ[A] (p ⊗ₜ[A] q)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hd1 : d ((1 : S) ⊗ₜ[A] (p ⊗ₜ[A] q)) = ((1 : S) ⊗ₜ[A] p) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] q) := rfl
  have hr : r • ((1 : S) ⊗ₜ[A] p) = r ⊗ₜ[A] p := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hs : s • ((1 : S) ⊗ₜ[A] q) = s ⊗ₜ[A] q := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  calc (r ⊗ₜ[A] p) ⊗ₜ[S] (s ⊗ₜ[A] q)
      = (r • ((1 : S) ⊗ₜ[A] p)) ⊗ₜ[S] (s • ((1 : S) ⊗ₜ[A] q)) := by rw [hr, hs]
    _ = r • (((1 : S) ⊗ₜ[A] p) ⊗ₜ[S] (s • ((1 : S) ⊗ₜ[A] q))) :=
          (TensorProduct.smul_tmul' r _ _).symm
    _ = r • (s • (((1 : S) ⊗ₜ[A] p) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] q))) := by
          rw [TensorProduct.tmul_smul]
    _ = (r * s) • d ((1 : S) ⊗ₜ[A] (p ⊗ₜ[A] q)) := by rw [smul_smul, hd1]
    _ = d ((r * s) ⊗ₜ[A] (p ⊗ₜ[A] q)) := by rw [h1, map_smul]

lemma liftBasis_tensor {S P Q ι κ : Type}
    [CommSemiring S] [Algebra A S] [Algebra S K] [IsScalarTower A S K]
    [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (bP : Module.Basis ι S (S ⊗[A] P)) (bQ : Module.Basis κ S (S ⊗[A] Q)) :
    (((bP.tensorProduct bQ).map
        (TensorProduct.AlgebraTensorModule.distribBaseChange A S P Q).symm).baseChange K).map
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K (P ⊗[A] Q)) =
      (((bP.baseChange K).map
          (TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K P)).tensorProduct
        ((bQ.baseChange K).map
          (TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K Q))).map
        (TensorProduct.AlgebraTensorModule.distribBaseChange A K P Q).symm := by
  let dS := TensorProduct.AlgebraTensorModule.distribBaseChange A S P Q
  let dK := TensorProduct.AlgebraTensorModule.distribBaseChange A K P Q
  have hcomm : ∀ (u : S ⊗[A] P) (v : S ⊗[A] Q),
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K (P ⊗[A] Q))
        (1 ⊗ₜ[S] dS.symm (u ⊗ₜ[S] v)) =
      dK.symm
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K P (1 ⊗ₜ[S] u)) ⊗ₜ[K]
          (TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K Q (1 ⊗ₜ[S] v))) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul r p =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul s q =>
        rw [distribBaseChange_symm_tmul S P Q r s p q,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
          distribBaseChange_symm_tmul K P Q,
          Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
          mul_one, mul_one, mul_one, map_mul]
      | add x y hx hy =>
        rw [TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add, hx, hy,
          ← map_add, ← TensorProduct.tmul_add, ← map_add, ← TensorProduct.tmul_add]
    | add x y hx hy =>
      rw [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, map_add, hx, hy,
        ← map_add, ← TensorProduct.add_tmul, ← map_add, ← TensorProduct.tmul_add]
  ext ⟨i, j⟩
  simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    Module.Basis.tensorProduct_apply]
  exact hcomm (bP i) (bQ j)

lemma chMod_tensor (P Q : Type) [AddCommGroup P] [Module A P] [Module.Finite A P]
    [Module.Projective A P] [AddCommGroup Q] [Module A Q] [Module.Finite A Q]
    [Module.Projective A Q] :
    chMod (P ⊗[A] Q) = chMod P * chMod Q := by
  let b0P := (exists_fin_basis_A0 P).some
  let bBP := (exists_fin_basis_B P).some
  let b0Q := (exists_fin_basis_A0 Q).some
  let bBQ := (exists_fin_basis_B Q).some
  let dA0 := TensorProduct.AlgebraTensorModule.distribBaseChange A A0 P Q
  let dB := TensorProduct.AlgebraTensorModule.distribBaseChange A B P Q
  let dK := TensorProduct.AlgebraTensorModule.distribBaseChange A K P Q
  let b0 : Module.Basis (Fin (rkNat P) × Fin (rkNat Q)) A0 (A0 ⊗[A] (P ⊗[A] Q)) :=
    (b0P.tensorProduct b0Q).map dA0.symm
  let bB : Module.Basis (Fin (rkNat P) × Fin (rkNat Q)) B (B ⊗[A] (P ⊗[A] Q)) :=
    (bBP.tensorProduct bBQ).map dB.symm
  rw [chMod_eq b0 bB, chMod_eq b0P bBP, chMod_eq b0Q bBQ]
  apply DualIntC.ext
  · change (Fintype.card (Fin (rkNat P) × Fin (rkNat Q)) : ℤ) =
      (Fintype.card (Fin (rkNat P)) : ℤ) * (Fintype.card (Fin (rkNat Q)) : ℤ)
    simp [Fintype.card_prod]
  · have h0 : liftBasisA0 b0 =
        ((liftBasisA0 b0P).tensorProduct (liftBasisA0 b0Q)).map dK.symm :=
      liftBasis_tensor b0P b0Q
    have hB : liftBasisB bB =
        ((liftBasisB bBP).tensorProduct (liftBasisB bBQ)).map dK.symm :=
      liftBasis_tensor bBP bBQ
    have hmat : (liftBasisB bB).toMatrix (liftBasisA0 b0) =
        Matrix.kroneckerMap (· * ·) ((liftBasisB bBP).toMatrix (liftBasisA0 b0P))
          ((liftBasisB bBQ).toMatrix (liftBasisA0 b0Q)) := by
      rw [h0, hB]
      ext ⟨i, j⟩ ⟨i', j'⟩
      simp [Module.Basis.toMatrix_apply, Module.Basis.tensorProduct_apply,
        Module.Basis.tensorProduct_repr_tmul_apply, Matrix.kroneckerMap_apply, mul_comm]
    have hunit : transDet b0 bB =
        transDet b0P bBP ^ rkNat Q * transDet b0Q bBQ ^ rkNat P := by
      ext
      change ((liftBasisB bB).toMatrix (liftBasisA0 b0)).det = _
      rw [hmat, Matrix.det_kronecker]
      simp [transDet, basisDetUnit]
    change basisInv b0 bB =
      ((Fintype.card (Fin (rkNat P)) : ℤ) : ℂ) * basisInv b0Q bBQ +
        ((Fintype.card (Fin (rkNat Q)) : ℤ) : ℂ) * basisInv b0P bBP
    unfold basisInv
    rw [hunit, logDFun_mul, logDFun_pow, logDFun_pow]
    simp [add_comm]

lemma chMod_unit : chMod A = 1 := by
  let b0 : Module.Basis Unit A0 (A0 ⊗[A] A) :=
    (Module.Basis.singleton Unit A0).map (Algebra.TensorProduct.rid A A0 A0).toLinearEquiv.symm
  let bB : Module.Basis Unit B (B ⊗[A] A) :=
    (Module.Basis.singleton Unit B).map (Algebra.TensorProduct.rid A B B).toLinearEquiv.symm
  rw [chMod_eq b0 bB]
  apply DualIntC.ext (by simp)
  have heq : liftBasisA0 b0 = liftBasisB bB := by
    ext ⟨⟩
    simp [liftBasisA0, liftBasisB, b0, bB]
  have h1 : transDet b0 bB = 1 := by
    apply Units.ext
    rw [show (transDet b0 bB).val = ((liftBasisB bB).toMatrix (liftBasisA0 b0)).det from rfl,
      heq, Module.Basis.toMatrix_self, Matrix.det_one, Units.val_one]
  change logDFun (transDet b0 bB) = 0
  rw [h1, logDFun_one]

lemma chMod_pi_c1 : ∀ d : ℕ, (chMod (Fin d → A)).c1 = 0
  | 0 => by
    let b0 : Module.Basis Empty A0 (A0 ⊗[A] (Fin 0 → A)) :=
      Module.Basis.empty (A0 ⊗[A] (Fin 0 → A))
    let bB : Module.Basis Empty B (B ⊗[A] (Fin 0 → A)) :=
      Module.Basis.empty (B ⊗[A] (Fin 0 → A))
    rw [chMod_eq b0 bB]
    have h1 : transDet b0 bB = 1 := by
      apply Units.ext
      rw [show (transDet b0 bB).val = ((liftBasisB bB).toMatrix (liftBasisA0 b0)).det from rfl]
      simp
    change logDFun (transDet b0 bB) = 0
    rw [h1, logDFun_one]
  | d + 1 => by
    let e : (Fin (d + 1) → A) ≃ₗ[A] A × (Fin d → A) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun _ => rfl }
    rw [chMod_congr e, chMod_prod, chMod_unit, DualIntC.add_c1, DualIntC.one_c1,
      chMod_pi_c1 d, add_zero]

lemma chMod_pullback_c1 (V : EquivVectorBundle Htriv (pointCoaction Htriv)) :
    (chMod (pullbackObj V).Carrier).c1 = 0 := by
  let _ : Module ℂ V.Carrier := V.moduleC
  have : Module.Finite ℂ V.Carrier := pointBundle_finiteC V
  let d := Module.finrank ℂ V.Carrier
  let bV : Module.Basis (Fin d) ℂ V.Carrier := Module.finBasis ℂ V.Carrier
  let fwd : (A ⊗[ℂ] (Fin d → ℂ)) →ₗ[A] (Fin d → A) :=
    LinearMap.pi fun i =>
      (Algebra.TensorProduct.rid ℂ A A).toLinearMap.comp
        (LinearMap.baseChange A (LinearMap.proj i : (Fin d → ℂ) →ₗ[ℂ] ℂ))
  let bwd : (Fin d → A) →ₗ[A] (A ⊗[ℂ] (Fin d → ℂ)) :=
    { toFun := fun f => ∑ i : Fin d, f i ⊗ₜ[ℂ] Pi.single i (1 : ℂ)
      map_add' := fun f g => by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun a f => by simp [Finset.smul_sum, TensorProduct.smul_tmul'] }
  let eFin : (A ⊗[ℂ] (Fin d → ℂ)) ≃ₗ[A] (Fin d → A) :=
    LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun f => by
        ext i; simp [fwd, bwd, map_sum, Pi.single_apply])
      (LinearMap.ext fun x => by
        induction x using TensorProduct.induction_on with
        | zero => rw [map_zero, LinearMap.id_apply]
        | tmul r g =>
          change ∑ i : Fin d, (g i • r) ⊗ₜ[ℂ] Pi.single i (1 : ℂ) = r ⊗ₜ[ℂ] g
          have hg : g = ∑ i : Fin d, g i • Pi.single i (1 : ℂ) := by
            ext j; simp [Pi.single_apply]
          conv_rhs => rw [hg, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]
        | add x y hx hy =>
          rw [LinearMap.comp_apply, map_add, map_add]
          exact congrArg₂ (· + ·) hx hy)
  let e : (A ⊗[ℂ] V.Carrier) ≃ₗ[A] (Fin d → A) :=
    (bV.equivFun.baseChange ℂ A V.Carrier (Fin d → ℂ)).trans eFin
  change (chMod (A ⊗[ℂ] V.Carrier)).c1 = 0
  rw [chMod_congr e, chMod_pi_c1]

/-- Ring homomorphism `chK0 : K_0^H(X) →+* DualIntC` extending `chMod`. -/
noncomputable def chK0 : K0 Htriv actTriv →+* DualIntC :=
  Ideal.Quotient.lift (k0RelIdeal Htriv actTriv)
    (MvPolynomial.eval₂Hom (Int.castRingHom DualIntC) fun E => chMod E.Carrier)
    (by
      suffices h : k0RelIdeal Htriv actTriv ≤
          RingHom.ker (MvPolynomial.eval₂Hom (Int.castRingHom DualIntC) fun E => chMod E.Carrier)
        from fun p hp => RingHom.mem_ker.mp (h hp)
      rw [k0RelIdeal, Ideal.span_le]
      rintro p ((⟨E', E, E'', ⟨f, g, hf, hg, hfg⟩, rfl⟩ | ⟨E, F, T, ⟨e, _⟩, rfl⟩) | hp)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, MvPolynomial.eval₂Hom_X']
        rw [chMod_shortExact f.toLinearMap g.toLinearMap hf hg hfg]
        ring
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, MvPolynomial.eval₂Hom_X']
        rw [← chMod_congr e, chMod_tensor, sub_self]
      · rw [Set.mem_singleton_iff] at hp; subst hp
        simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, MvPolynomial.eval₂Hom_X']
        change 1 - chMod A = 0
        rw [chMod_unit, sub_self])

/-- Additive (`ℤ`-linear) first Chern functional `c₁ : K^H(X) →ₗ[ℤ] ℂ`. -/
noncomputable def c1KH : KH Htriv actTriv →ₗ[ℤ] ℂ :=
  TensorProduct.lift
    { toFun := fun z =>
        { toFun := fun q => z * (chK0 q).c1
          map_add' := fun q₁ q₂ => by simp [map_add, mul_add]
          map_smul' := fun n q => by
            simp only [RingHom.id_apply, zsmul_eq_mul, map_mul, map_intCast, DualIntC.mul_c1,
              DualIntC.intCast_rk, DualIntC.intCast_c1, mul_zero, add_zero]
            ring }
      map_add' := fun z₁ z₂ => LinearMap.ext fun q => by simp [add_mul]
      map_smul' := fun n z => LinearMap.ext fun q => by
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          zsmul_eq_mul, mul_assoc] }

lemma chK0_k0Class (E : EquivVectorBundle Htriv actTriv) :
    chK0 (k0Class E) = chMod E.Carrier :=
  MvPolynomial.eval₂Hom_X' _ _ E

lemma piStarK0_k0Class (V : EquivVectorBundle Htriv (pointCoaction Htriv)) :
    piStarK0 (k0Class V) = k0Class (pullbackObj V) :=
  MvPolynomial.eval₂Hom_X' _ _ V

lemma c1KH_piStarKH_eq_zero (y : KH Htriv (pointCoaction Htriv)) :
    c1KH (piStarKH y) = 0 := by
  have hk0 : ∀ q : K0 Htriv (pointCoaction Htriv), (chK0 (piStarK0 q)).c1 = 0 := by
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction p using MvPolynomial.induction_on with
    | C n => simp
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X p V hp =>
      simp only [map_mul, DualIntC.mul_c1, hp, mul_zero, add_zero]
      have hv : (chK0 (piStarK0 (k0Class V))).c1 = 0 := by
        rw [piStarK0_k0Class, chK0_k0Class]; exact chMod_pullback_c1 V
      rw [show Ideal.Quotient.mk (k0RelIdeal Htriv (pointCoaction Htriv)) (MvPolynomial.X V) =
        k0Class V from rfl, hv, mul_zero]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul z q =>
    change z * (chK0 (piStarK0 q)).c1 = 0
    rw [hk0 q, mul_zero]
  | add y₁ y₂ h₁ h₂ => simp [map_add, h₁, h₂]

/-! ## 7. Nontrivial rank-one bundle `I₁` on the cuspidal cubic with `c₁(I₁) = 1` -/

/-- The fractional `A`-submodule `I₁ = { f ∈ ℂ[t] | f.coeff 1 = f.coeff 0 } ⊂ B`. -/
noncomputable def cuspMod : Submodule A B where
  carrier := { f : B | f.coeff 1 = f.coeff 0 }
  add_mem' {f g} hf hg := by
    change (f + g).coeff 1 = (f + g).coeff 0
    simp [show f.coeff 1 = f.coeff 0 from hf, show g.coeff 1 = g.coeff 0 from hg]
  zero_mem' := by change (0 : B).coeff 1 = (0 : B).coeff 0; simp
  smul_mem' a {f} hf := by
    change (a.1 * f).coeff 1 = (a.1 * f).coeff 0
    have hf' : f.coeff 1 = f.coeff 0 := hf
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, coeff_one_eq_zero a, hf']

noncomputable def uGen : Fin 3 → cuspMod
  | 0 => ⟨1 + X, by change (1 + X : B).coeff 1 = (1 + X : B).coeff 0; simp⟩
  | 1 => ⟨-X ^ 3, by
      change (-X ^ 3 : B).coeff 1 = (-X ^ 3 : B).coeff 0; simp [Polynomial.coeff_X_pow]⟩
  | 2 => ⟨-X ^ 2, by
      change (-X ^ 2 : B).coeff 1 = (-X ^ 2 : B).coeff 0; simp [Polynomial.coeff_X_pow]⟩

noncomputable def vDual : Fin 3 → B
  | 0 => 1 - X + X ^ 2
  | 1 => 1 - X
  | 2 => X ^ 2

lemma mul_vDual_mem_A (f : cuspMod) (i : Fin 3) : f.1 * vDual i ∈ cuspSubalg := by
  have hf : f.1.coeff 1 = f.1.coeff 0 := f.2
  have hv : (vDual i).coeff 1 = -(vDual i).coeff 0 := by
    fin_cases i <;> simp [vDual, Polynomial.coeff_X_pow]
  change (f.1 * vDual i).coeff 1 = 0
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.reduceSub, hf, hv]
  ring

lemma sum_vDual_mul_uGen : ∑ i : Fin 3, vDual i * (uGen i).1 = 1 := by
  simp only [Fin.sum_univ_three, vDual, uGen]
  ring

/-- Surjection `A³ →ₗ[A] I₁` from the three generators `1 + t, -t³, -t²`. -/
noncomputable def cuspProj : (Fin 3 → A) →ₗ[A] cuspMod where
  toFun g := ∑ i : Fin 3, g i • uGen i
  map_add' g₁ g₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a g := by simp [Finset.smul_sum, mul_smul]

/-- Splitting `I₁ →ₗ[A] A³` of `cuspProj` using the dual elements `vDual`. -/
noncomputable def cuspSec : cuspMod →ₗ[A] (Fin 3 → A) where
  toFun f i := ⟨f.1 * vDual i, mul_vDual_mem_A f i⟩
  map_add' f g := by ext i; simp [add_mul]
  map_smul' a f := by
    ext i : 1; apply Subtype.ext
    change (a.1 * f.1) * vDual i = a.1 * (f.1 * vDual i); ring

lemma cuspProj_comp_cuspSec : cuspProj.comp cuspSec = LinearMap.id := by
  ext f : 1
  apply Subtype.ext
  change (∑ i : Fin 3, (f.1 * vDual i) * (uGen i).1) = f.1
  calc ∑ i : Fin 3, (f.1 * vDual i) * (uGen i).1
      = f.1 * ∑ i : Fin 3, vDual i * (uGen i).1 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = f.1 := by rw [sum_vDual_mul_uGen, mul_one]

instance instFiniteCuspMod : Module.Finite A cuspMod :=
  Module.Finite.of_surjective cuspProj fun f =>
    ⟨cuspSec f, LinearMap.congr_fun cuspProj_comp_cuspSec f⟩

instance instProjectiveCuspMod : Module.Projective A cuspMod :=
  Module.Projective.of_split cuspSec cuspProj cuspProj_comp_cuspSec

lemma one_sub_X_mul_mem (f : cuspMod) : (1 - X) * f.1 ∈ cuspSubalg := by
  have hf : f.1.coeff 1 = f.1.coeff 0 := f.2
  change ((1 - X) * f.1).coeff 1 = 0
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.reduceSub, hf, coeff_sub, coeff_one_zero, coeff_X_zero,
    coeff_one_one, coeff_X_one]
  ring

lemma one_sub_X2_mem : (1 - X ^ 2 : B) ∈ cuspSubalg := by
  change (1 - X ^ 2 : B).coeff 1 = 0; simp [Polynomial.coeff_X_pow]

noncomputable def denomS : m0.primeCompl :=
  ⟨⟨1 - X ^ 2, one_sub_X2_mem⟩, fun h => by
    have h0 := (mem_m0_iff ⟨1 - X ^ 2, one_sub_X2_mem⟩).mp h
    simp [Polynomial.coeff_X_pow] at h0⟩

/-- `A`-linear map `I₁ →ₗ[A] A₀` sending `f ↦ ((1 - t) f) / (1 - t²)`. -/
noncomputable def cuspInvA0Lin : cuspMod →ₗ[A] A0 where
  toFun f := IsLocalization.mk' A0 ⟨(1 - X) * f.1, one_sub_X_mul_mem f⟩ denomS
  map_add' f g := by
    apply (IsLocalization.map_units A0 denomS).mul_left_cancel
    rw [mul_add, IsLocalization.mk'_spec', IsLocalization.mk'_spec', IsLocalization.mk'_spec',
      ← map_add]
    congr 1; apply Subtype.ext
    change (1 - X) * (f.1 + g.1) = (1 - X) * f.1 + (1 - X) * g.1; ring
  map_smul' a f := by
    simp only [RingHom.id_apply, Algebra.smul_def, IsLocalization.mul_mk'_eq_mk'_of_mul]
    congr 1; apply Subtype.ext
    change (1 - X) * (a.1 * f.1) = a.1 * ((1 - X) * f.1); ring

/-- Generic rank-one trivialization helper `S ≃ₗ[S] S ⊗_A P` from a generator and linear form. -/
noncomputable def rankOneTrivOfInv (S P : Type) [CommSemiring S] [Algebra A S]
    [AddCommGroup P] [Module A P] (gen : S ⊗[A] P) (φ : P →ₗ[A] S)
    (hgen : LinearMap.liftBaseChange S φ gen = 1)
    (hspan : ∀ p : P, φ p • gen = (1 : S) ⊗ₜ[A] p) :
    S ≃ₗ[S] S ⊗[A] P :=
  let fwd : S →ₗ[S] S ⊗[A] P := (LinearMap.id : S →ₗ[S] S).smulRight gen
  let inv : (S ⊗[A] P) →ₗ[S] S := LinearMap.liftBaseChange S φ
  LinearEquiv.ofLinearMap fwd inv
    (LinearMap.ext fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, LinearMap.id_apply]
      | tmul s p =>
        change (inv (s ⊗ₜ[A] p)) • gen = s ⊗ₜ[A] p
        rw [LinearMap.liftBaseChange_tmul, smul_eq_mul, mul_smul, hspan p,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add x y hx hy =>
        rw [LinearMap.comp_apply, map_add, map_add]
        exact congrArg₂ (· + ·) hx hy)
    (LinearMap.ext fun s => by
      change inv (s • gen) = s
      rw [map_smul, hgen, smul_eq_mul, mul_one])

lemma algebraMap_denomS_mul_cuspInvA0Lin (f : cuspMod) :
    algebraMap A A0 denomS.1 * cuspInvA0Lin f =
      algebraMap A A0 ⟨(1 - X) * f.1, one_sub_X_mul_mem f⟩ :=
  @IsLocalization.mk'_spec' A _ m0.primeCompl A0 _ _ _
    ⟨(1 - X) * f.1, one_sub_X_mul_mem f⟩ denomS

lemma cuspInvA0Lin_uGen0 : cuspInvA0Lin (uGen 0) = 1 := by
  apply (IsLocalization.map_units A0 denomS).mul_left_cancel
  rw [algebraMap_denomS_mul_cuspInvA0Lin, mul_one]
  congr 1; apply Subtype.ext
  change (1 - X) * (1 + X) = 1 - X ^ 2; ring

lemma smul_one_tmul_alg (S P : Type) [CommSemiring S] [Algebra A S] [AddCommGroup P] [Module A P]
    (a : A) (p : P) :
    algebraMap A S a • ((1 : S) ⊗ₜ[A] p) = (1 : S) ⊗ₜ[A] (a • p) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
    Algebra.smul_def, mul_one]

/-- Local trivialization `A₀ ≃ₗ[A₀] A₀ ⊗_A I₁` sending `1 ↦ 1 ⊗ (1 + t)`. -/
noncomputable def cuspTrivA0 : A0 ≃ₗ[A0] A0 ⊗[A] cuspMod :=
  rankOneTrivOfInv A0 cuspMod ((1 : A0) ⊗ₜ[A] uGen 0) cuspInvA0Lin
    (by rw [LinearMap.liftBaseChange_tmul, cuspInvA0Lin_uGen0, smul_eq_mul, mul_one])
    (fun f => by
      have hu : IsUnit (algebraMap A A0 denomS.1) := IsLocalization.map_units A0 denomS
      apply hu.smul_left_cancel.mp
      rw [smul_smul, algebraMap_denomS_mul_cuspInvA0Lin,
        smul_one_tmul_alg A0 cuspMod _ (uGen 0), smul_one_tmul_alg A0 cuspMod denomS.1 f]
      congr 1; apply Subtype.ext
      change ((1 - X) * f.1) * (1 + X) = (1 - X ^ 2) * f.1; ring)

/-- Normalization trivialization `B ≃ₗ[B] B ⊗_A I₁` inverse to `b ⊗ f ↦ b * f`. -/
noncomputable def cuspTrivB : B ≃ₗ[B] B ⊗[A] cuspMod :=
  let gen : B ⊗[A] cuspMod := ∑ i : Fin 3, vDual i ⊗ₜ[A] uGen i
  rankOneTrivOfInv B cuspMod gen cuspMod.subtype
    (by
      rw [map_sum]
      have ht : ∀ i : Fin 3,
          LinearMap.liftBaseChange B cuspMod.subtype (vDual i ⊗ₜ[A] uGen i) =
            vDual i * (uGen i).1 := fun i => by
        rw [LinearMap.liftBaseChange_tmul, smul_eq_mul]; rfl
      simp_rw [ht]
      exact sum_vDual_mul_uGen)
    (fun f => by
      change f.1 • gen = (1 : B) ⊗ₜ[A] f
      simp only [gen, Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul]
      have hterm : ∀ i : Fin 3,
          (f.1 * vDual i) ⊗ₜ[A] uGen i =
            (1 : B) ⊗ₜ[A] ((⟨f.1 * vDual i, mul_vDual_mem_A f i⟩ : A) • uGen i) := fun i => by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]; rfl
      simp_rw [hterm, ← TensorProduct.tmul_sum]
      exact congrArg (TensorProduct.tmul A (1 : B))
        (LinearMap.congr_fun cuspProj_comp_cuspSec f))

lemma cancelBaseChange_one_tmul_one_tmul (S P : Type)
    [CommSemiring S] [Algebra A S] [Algebra S K] [IsScalarTower A S K]
    [AddCommGroup P] [Module A P] (p : P) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K P (1 ⊗ₜ[S] ((1 : S) ⊗ₜ[A] p)) =
      (1 : K) ⊗ₜ[A] p := by
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

lemma cancelBaseChange_smul_gen (S P : Type)
    [CommSemiring S] [Algebra A S] [Algebra S K] [IsScalarTower A S K]
    [AddCommGroup P] [Module A P] (s : S) (w : S ⊗[A] P) :
    algebraMap S K s •
        TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K P (1 ⊗ₜ[S] w) =
      TensorProduct.AlgebraTensorModule.cancelBaseChange A S K K P (1 ⊗ₜ[S] (s • w)) := by
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

lemma chMod_cuspMod : chMod cuspMod = ⟨1, 1⟩ := by
  let b0 : Module.Basis Unit A0 (A0 ⊗[A] cuspMod) :=
    (Module.Basis.singleton Unit A0).map cuspTrivA0
  let bB : Module.Basis Unit B (B ⊗[A] cuspMod) :=
    (Module.Basis.singleton Unit B).map cuspTrivB
  rw [chMod_eq (P := cuspMod) b0 bB]
  apply DualIntC.ext (by simp)
  have hrelB : (1 + X : B) • bB () = (1 : B) ⊗ₜ[A] uGen 0 := by
    have hbB : bB () = cuspTrivB 1 := by simp [bB]
    rw [hbB, ← map_smul, smul_eq_mul, mul_one]
    apply cuspTrivB.symm.injective
    rw [cuspTrivB.symm_apply_apply]
    exact ((LinearMap.liftBaseChange_tmul B cuspMod.subtype (1 : B) (uGen 0)).trans
      (one_smul B _)).symm
  have hrelK : liftBasisA0 (P := cuspMod) b0 () =
      algebraMap B K (1 + X) • liftBasisB (P := cuspMod) bB () := by
    have hb0 : b0 () = (1 : A0) ⊗ₜ[A] uGen 0 := by
      change cuspTrivA0 (Module.Basis.singleton Unit A0 ()) = _
      rw [Module.Basis.singleton_apply]
      exact one_smul A0 ((1 : A0) ⊗ₜ[A] uGen 0)
    have h0 : liftBasisA0 (P := cuspMod) b0 () = (1 : K) ⊗ₜ[A] uGen 0 := by
      have hd : liftBasisA0 (P := cuspMod) b0 () =
          TensorProduct.AlgebraTensorModule.cancelBaseChange A A0 K K cuspMod
            (1 ⊗ₜ[A0] b0 ()) := by simp [liftBasisA0]
      rw [hd, hb0, cancelBaseChange_one_tmul_one_tmul A0 cuspMod]
    have hB : algebraMap B K (1 + X) • liftBasisB (P := cuspMod) bB () =
        (1 : K) ⊗ₜ[A] uGen 0 := by
      have hd : liftBasisB (P := cuspMod) bB () =
          TensorProduct.AlgebraTensorModule.cancelBaseChange A B K K cuspMod
            (1 ⊗ₜ[B] bB ()) := by simp [liftBasisB]
      rw [hd, cancelBaseChange_smul_gen B cuspMod (1 + X) (bB ()), hrelB,
        cancelBaseChange_one_tmul_one_tmul B cuspMod]
    rw [h0, hB]
  have hdet : (transDet (P := cuspMod) b0 bB).val = algebraMap B K (1 + X) := by
    have hd : (transDet (P := cuspMod) b0 bB).val =
        ((liftBasisB (P := cuspMod) bB).toMatrix (liftBasisA0 (P := cuspMod) b0)).det := rfl
    rw [hd, Matrix.det_unique, Module.Basis.toMatrix_apply, hrelK, LinearEquiv.map_smul,
      Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same]
  have hinv : basisInv (P := cuspMod) b0 bB = logDFun (transDet (P := cuspMod) b0 bB) := rfl
  rw [hinv, logDFun_of_poly _ (1 + X) hdet, logDPoly_of_coeff_zero_ne (by simp)]
  simp

/-- The nontrivial rank-one `H`-equivariant vector bundle on `Spec A`. -/
noncomputable def cuspBundle : EquivVectorBundle Htriv actTriv :=
  mkTrivBundle cuspMod

/-! ## 8. Refutation of `main` -/

theorem not_main : ¬ (type_of% @OMA.S_mo_485497.main) := by
  intro hmain
  have hft : Algebra.FiniteType ℂ A := instFiniteTypeA
  have hbij : Function.Bijective piStarKH :=
    @hmain ℂ _ _ _ _ Htriv A _ _ _ hft actTriv ⟨cuspGmAction⟩ piStarKH isPullbackHom_piStarKH
  obtain ⟨y, hy⟩ := hbij.2 ((1 : ℂ) ⊗ₜ[ℤ] k0Class cuspBundle)
  have h0 : c1KH (piStarKH y) = 0 := c1KH_piStarKH_eq_zero y
  have h1 : c1KH ((1 : ℂ) ⊗ₜ[ℤ] k0Class cuspBundle) = 1 := by
    change (1 : ℂ) * (chK0 (k0Class cuspBundle)).c1 = 1
    rw [chK0_k0Class]
    change (1 : ℂ) * (chMod cuspMod).c1 = 1
    rw [chMod_cuspMod, one_mul]
  rw [hy, h1] at h0
  exact one_ne_zero h0

end OMA.P_mo_485497

/-- Disproof of MathOverflow 485497. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485497.main) :=
  OMA.P_mo_485497.not_main
