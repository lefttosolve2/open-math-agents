import OMAStatements.S_mo_405149
import Mathlib.LinearAlgebra.Basis.VectorSpace

open scoped TensorProduct DirectSum
open OMA.S_mo_405149

/-! ### Part 1: Parity involution, Koszul differential, and canonical Kunneth map -/

private lemma neg_one_pow_natAbs_add_one {R : Type*} [CommRing R] (n : ℤ) :
    (-1 : R) ^ (n + 1).natAbs = -((-1 : R) ^ n.natAbs) := by
  cases n with
  | ofNat k =>
    change (-1 : R) ^ (k + 1) = -((-1 : R) ^ k)
    rw [pow_succ, mul_neg_one]
  | negSucc k =>
    have h : (Int.negSucc k + 1).natAbs = k := by
      cases k with
      | zero => rfl
      | succ m => rfl
    rw [h]
    change (-1 : R) ^ k = -((-1 : R) ^ (k + 1))
    rw [pow_succ, mul_neg_one, neg_neg]

private lemma neg_one_pow_natAbs_mul_self {R : Type*} [CommRing R] (n : ℤ) :
    (-1 : R) ^ n.natAbs * (-1 : R) ^ n.natAbs = 1 := by
  rw [← mul_pow]
  simp

private lemma toModule_of_eq {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {N : Type*} [AddCommMonoid N] [Module R N]
    (φ : ∀ i, M i →ₗ[R] N) (i : ι) (x : M i) :
    DirectSum.toModule R ι N φ (DirectSum.of M i x) = φ i x :=
  DirectSum.toModule_lof R i x

private lemma signMap_apply_mem {R : Type*} [CommRing R] (A : CochainComplex R)
    {n : ℤ} {x : A.carrier} (hx : x ∈ A.deg n) :
    signMap A x = ((-1 : R) ^ n.natAbs) • x := by
  unfold signMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change DirectSum.toModule R ℤ A.carrier
      (fun m => ((-1 : R) ^ m.natAbs) • (A.deg m).subtype)
      (DirectSum.decompose A.deg x) = ((-1 : R) ^ n.natAbs) • x
  rw [DirectSum.decompose_of_mem A.deg hx, toModule_of_eq]
  rfl

private lemma signMap_deg {R : Type*} [CommRing R] (A : CochainComplex R)
    {n : ℤ} {x : A.carrier} (hx : x ∈ A.deg n) :
    signMap A x ∈ A.deg n := by
  rw [signMap_apply_mem A hx]
  exact Submodule.smul_mem _ _ hx

private lemma signMap_comp_signMap {R : Type*} [CommRing R] (A : CochainComplex R)
    (x : A.carrier) : signMap A (signMap A x) = x := by
  refine DirectSum.Decomposition.inductionOn A.deg ?_ ?_ ?_ x
  · simp
  · intro n y
    rw [signMap_apply_mem A y.2, map_smul, signMap_apply_mem A y.2, smul_smul,
      neg_one_pow_natAbs_mul_self, one_smul]
  · intro y z hy hz
    rw [map_add, map_add, hy, hz]

private lemma signMap_comp_d {R : Type*} [CommRing R] (A : CochainComplex R)
    (x : A.carrier) : signMap A (A.d x) = -(A.d (signMap A x)) := by
  refine DirectSum.Decomposition.inductionOn A.deg ?_ ?_ ?_ x
  · simp
  · intro n y
    rw [signMap_apply_mem A (A.d_deg n y.1 y.2), signMap_apply_mem A y.2, map_smul,
      neg_one_pow_natAbs_add_one, neg_smul]
  · intro y z hy hz
    rw [map_add, map_add, map_add, map_add, hy, hz, neg_add]

private lemma tmul_mem_tensorDeg {R : Type*} [CommRing R] (A B : CochainComplex R)
    {n j : ℤ} {a : A.carrier} {b : B.carrier}
    (ha : a ∈ A.deg j) (hb : b ∈ B.deg (n - j)) :
    a ⊗ₜ[R] b ∈ tensorDeg A B n := by
  refine Submodule.mem_iSup_of_mem j ?_
  exact ⟨⟨a, ha⟩ ⊗ₜ[R] ⟨b, hb⟩, rfl⟩

private lemma tensorDiff_deg_proof {R : Type*} [CommRing R] (A B : CochainComplex R)
    (n : ℤ) (x : A.carrier ⊗[R] B.carrier) (hx : x ∈ tensorDeg A B n) :
    tensorDiff A B x ∈ tensorDeg A B (n + 1) := by
  have hle : tensorDeg A B n ≤ (tensorDeg A B (n + 1)).comap (tensorDiff A B) := by
    refine iSup_le fun j => ?_
    rintro _ ⟨t, rfl⟩
    change tensorDiff A B (TensorProduct.map (A.deg j).subtype (B.deg (n - j)).subtype t) ∈
      tensorDeg A B (n + 1)
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · simp
    · intro a b
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype, tensorDiff,
        LinearMap.add_apply, LinearMap.id_apply]
      apply Submodule.add_mem
      · have h1 : A.d a.1 ∈ A.deg (j + 1) := A.d_deg j a.1 a.2
        have h2 : b.1 ∈ B.deg ((n + 1) - (j + 1)) := by
          have heq : (n + 1) - (j + 1) = n - j := by ring
          rw [heq]
          exact b.2
        exact tmul_mem_tensorDeg A B h1 h2
      · have h1 : signMap A a.1 ∈ A.deg j := signMap_deg A a.2
        have h2 : B.d b.1 ∈ B.deg ((n + 1) - j) := by
          have heq : (n + 1) - j = (n - j) + 1 := by ring
          rw [heq]
          exact B.d_deg (n - j) b.1 b.2
        exact tmul_mem_tensorDeg A B h1 h2
    · intro t₁ t₂ ht₁ ht₂
      rw [map_add, map_add]
      exact Submodule.add_mem _ ht₁ ht₂
  exact hle hx

private lemma tensorDiff_comp_tensorDiff_proof {R : Type*} [CommRing R] (A B : CochainComplex R)
    (x : A.carrier ⊗[R] B.carrier) :
    tensorDiff A B (tensorDiff A B x) = 0 := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp
  · intro a b
    simp only [tensorDiff, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      map_add, A.d_comp_d, B.d_comp_d, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      zero_add, add_zero, signMap_comp_d]
    rw [TensorProduct.neg_tmul, neg_add_cancel]
  · intro y z hy hz
    rw [map_add, map_add, hy, hz, add_zero]

private lemma tmul_mem_tensorCycles_proof {R : Type*} [CommRing R] (A B : CochainComplex R)
    (n j : ℤ) (a : cycles A j) (b : cycles B (n - j)) :
    a.1 ⊗ₜ[R] b.1 ∈ tensorCycles A B n := by
  refine ⟨tmul_mem_tensorDeg A B a.2.1 b.2.1, ?_⟩
  change tensorDiff A B (a.1 ⊗ₜ[R] b.1) = 0
  simp only [tensorDiff, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  have ha : A.d a.1 = 0 := a.2.2
  have hb : B.d b.1 = 0 := b.2.2
  rw [ha, hb, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]

private noncomputable def kunnethBilin {R : Type*} [CommRing R] (A B : CochainComplex R)
    (n j : ℤ) :
    cycles A j →ₗ[R] cycles B (n - j) →ₗ[R] TensorCohomology A B n :=
  LinearMap.mk₂ R
    (fun a b => tensorCohomClass A B n ⟨a.1 ⊗ₜ[R] b.1, tmul_mem_tensorCycles_proof A B n j a b⟩)
    (fun a₁ a₂ b => by
      simp only [Submodule.coe_add, TensorProduct.add_tmul, ← map_add]
      rfl)
    (fun r a b => by
      simp only [SetLike.val_smul, ← map_smul]
      rfl)
    (fun a b₁ b₂ => by
      simp only [Submodule.coe_add, TensorProduct.tmul_add, ← map_add]
      rfl)
    (fun r a b => by
      simp only [SetLike.val_smul, TensorProduct.tmul_smul, ← map_smul]
      rfl)

private noncomputable def kunnethComponent {R : Type*} [CommRing R] (A B : CochainComplex R)
    (n j : ℤ) :
    (Cohomology A j ⊗[R] Cohomology B (n - j)) →ₗ[R] TensorCohomology A B n :=
  TensorProduct.lift <|
    Submodule.liftQ (boundaries A j)
      (LinearMap.flip <|
        Submodule.liftQ (boundaries B (n - j))
          (LinearMap.flip (kunnethBilin A B n j))
          (by
            intro b hb
            apply LinearMap.ext
            intro a
            simp only [LinearMap.flip_apply, LinearMap.zero_apply, kunnethBilin,
              LinearMap.mk₂_apply, tensorCohomClass, Submodule.mkQ_apply,
              Submodule.Quotient.mk_eq_zero]
            rcases hb with ⟨_, y, hy⟩
            refine ⟨tmul_mem_tensorDeg A B a.2.1 b.2.1,
              ((-1 : R) ^ j.natAbs • a.1) ⊗ₜ[R] y, ?_⟩
            simp only [tensorDiff, LinearMap.add_apply, TensorProduct.map_tmul,
              LinearMap.id_apply, map_smul]
            have ha0 : A.d a.1 = 0 := a.2.2
            rw [ha0, smul_zero, TensorProduct.zero_tmul, zero_add,
              signMap_apply_mem A a.2.1, smul_smul, neg_one_pow_natAbs_mul_self,
              one_smul, hy]
            rfl))
      (by
        intro a ha
        apply LinearMap.ext
        intro b_q
        rcases Submodule.Quotient.mk_surjective _ b_q with ⟨b, rfl⟩
        simp only [LinearMap.zero_apply, LinearMap.flip_apply, Submodule.liftQ_apply,
          kunnethBilin, LinearMap.mk₂_apply, tensorCohomClass, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        rcases ha with ⟨_, x, hx⟩
        refine ⟨tmul_mem_tensorDeg A B a.2.1 b.2.1, x ⊗ₜ[R] b.1, ?_⟩
        simp only [tensorDiff, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply]
        have hb0 : B.d b.1 = 0 := b.2.2
        rw [hx, hb0, TensorProduct.tmul_zero, add_zero]
        rfl)

private noncomputable def kunnethMap {R : Type*} [CommRing R] (A B : CochainComplex R) (n : ℤ) :
    (⨁ j : ℤ, Cohomology A j ⊗[R] Cohomology B (n - j)) →ₗ[R] TensorCohomology A B n :=
  DirectSum.toModule R ℤ (TensorCohomology A B n) (kunnethComponent A B n)

private lemma kunnethMap_isKunnethMap {R : Type*} [CommRing R] (A B : CochainComplex R) (n : ℤ) :
    IsKunnethMap A B n (kunnethMap A B n) := by
  intro j a b hab
  simp only [kunnethMap, toModule_of_eq, kunnethComponent, TensorProduct.lift.tmul, cohomClass]
  rfl

private lemma isKunnethMap_unique {R : Type*} [CommRing R] (A B : CochainComplex R) (n : ℤ)
    {Φ₁ Φ₂ : (⨁ j : ℤ, Cohomology A j ⊗[R] Cohomology B (n - j)) →ₗ[R] TensorCohomology A B n}
    (h₁ : IsKunnethMap A B n Φ₁) (h₂ : IsKunnethMap A B n Φ₂) : Φ₁ = Φ₂ := by
  apply DirectSum.linearMap_ext
  intro j
  apply TensorProduct.ext'
  intro x y
  rcases Submodule.Quotient.mk_surjective _ x with ⟨a, rfl⟩
  rcases Submodule.Quotient.mk_surjective _ y with ⟨b, rfl⟩
  have hab := tmul_mem_tensorCycles_proof A B n j a b
  simp only [LinearMap.comp_apply]
  exact (h₁ j a b hab).trans (h₂ j a b hab).symm

/-! ### Part 2: Global strong deformation retraction and Kunneth isomorphism over a field -/

private lemma projectionOnto_add_symm {k : Type*} [Ring k] {M : Type*} [AddCommGroup M] [Module k M]
    {p q : Submodule k M} (h : IsCompl p q) (x : M) :
    (p.projectionOnto q h x : M) + (q.projectionOnto p h.symm x : M) = x := by
  have hx : x ∈ p ⊔ q := by
    rw [h.sup_eq_top]
    trivial
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  simp only [map_add, Submodule.coe_add]
  have h1 : (p.projectionOnto q h a : M) = a :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left h ⟨a, ha⟩)
  have h2 : (p.projectionOnto q h b : M) = 0 :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_right h ⟨b, hb⟩)
  have h3 : (q.projectionOnto p h.symm a : M) = 0 :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_right h.symm ⟨a, ha⟩)
  have h4 : (q.projectionOnto p h.symm b : M) = b :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left h.symm ⟨b, hb⟩)
  rw [h1, h2, h3, h4, add_zero, zero_add]

private lemma directSum_of_val_of_eq {R : Type*} [CommRing R] (A : CochainComplex R)
    {i j : ℤ} (hij : i = j) (v : A.deg i) :
    (DirectSum.of (fun m => A.deg m) i v j).1 = v.1 := by
  subst hij
  rw [DirectSum.of_eq_same]

private lemma exists_global_sdr {k : Type*} [Field k] (A : CochainComplex k) :
    ∃ (π h : A.carrier →ₗ[k] A.carrier),
      (∀ n x, x ∈ A.deg n → π x ∈ cycles A n) ∧
      (∀ x, A.d (π x) = 0) ∧
      (∀ x, π (A.d x) = 0) ∧
      (∀ n x, x ∈ cycles A n → x - π x ∈ LinearMap.range A.d) ∧
      (∀ x, signMap A (π x) = π (signMap A x)) ∧
      (∀ x, signMap A (h x) = -(h (signMap A x))) ∧
      (∀ x, A.d (h x) + h (A.d x) = x - π x) := by
  let Z_in : ∀ j : ℤ, Submodule k (A.deg j) :=
    fun j => (cycles A j).comap (A.deg j).subtype
  choose H_sub hH_compl using fun j : ℤ => Submodule.exists_isCompl (boundaries A j)
  choose C_sub hC_compl using fun j : ℤ => Submodule.exists_isCompl (Z_in j)
  let B_in : ∀ j : ℤ, Submodule k (A.deg j) :=
    fun j => (A.deg j ⊓ LinearMap.range A.d).comap (A.deg j).subtype
  let projZ : ∀ j : ℤ, A.deg j →ₗ[k] Z_in j :=
    fun j => (Z_in j).projectionOnto (C_sub j) (hC_compl j)
  let projC : ∀ j : ℤ, A.deg j →ₗ[k] C_sub j :=
    fun j => (C_sub j).projectionOnto (Z_in j) (hC_compl j).symm
  let eZ : ∀ j : ℤ, Z_in j →ₗ[k] cycles A j := fun j =>
    { toFun := fun z => ⟨z.1.1, z.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let projH : ∀ j : ℤ, cycles A j →ₗ[k] H_sub j :=
    fun j => (H_sub j).projectionOnto (boundaries A j) (hH_compl j).symm
  let projB_on_Z : ∀ j : ℤ, cycles A j →ₗ[k] boundaries A j :=
    fun j => (boundaries A j).projectionOnto (H_sub j) (hH_compl j)
  let p : ∀ j : ℤ, A.deg j →ₗ[k] A.deg j := fun j =>
    { toFun := fun x => ⟨((projH j (eZ j (projZ j x))).1).1, ((projH j (eZ j (projZ j x))).1).2.1⟩
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun r x => by simp [map_smul] }
  let projB : ∀ j : ℤ, A.deg j →ₗ[k] B_in j := fun j =>
    { toFun := fun x =>
        ⟨⟨((projB_on_Z j (eZ j (projZ j x))).1).1, ((projB_on_Z j (eZ j (projZ j x))).1).2.1⟩,
         (projB_on_Z j (eZ j (projZ j x))).2⟩
      map_add' := fun x y => by ext; simp [map_add]
      map_smul' := fun r x => by ext; simp [map_smul] }
  let d_prev : ∀ j : ℤ, C_sub (j - 1) →ₗ[k] B_in j := fun j =>
    { toFun := fun c =>
        ⟨⟨A.d c.1.1, by
            have h := A.d_deg (j - 1) c.1.1 c.1.2
            rwa [sub_add_cancel] at h⟩,
         ⟨by
            have h := A.d_deg (j - 1) c.1.1 c.1.2
            rwa [sub_add_cancel] at h,
          ⟨c.1.1, rfl⟩⟩⟩
      map_add' := fun _ _ => by ext; simp [map_add]
      map_smul' := fun _ _ => by ext; simp [map_smul] }
  have hd_bijective : ∀ j : ℤ, Function.Bijective (d_prev j) := by
    intro j
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      have hd0 : A.d c.1.1 = 0 := congrArg (fun u => u.1.1) hc
      have hc0 : c.1 ∈ Z_in (j - 1) ⊓ C_sub (j - 1) := ⟨⟨c.1.2, hd0⟩, c.2⟩
      rw [(hC_compl (j - 1)).inf_eq_bot] at hc0
      exact Subtype.ext hc0
    · intro b
      rcases b.2.2 with ⟨y, hy⟩
      let y_prev : A.deg (j - 1) := DirectSum.decompose A.deg y (j - 1)
      have hdy_prev : A.d y_prev.1 = b.1.1 := by
        have hstep : ∀ (w : A.carrier),
            (DirectSum.decompose A.deg (A.d w) j).1 =
              A.d (DirectSum.decompose A.deg w (j - 1)).1 := by
          intro w
          refine DirectSum.Decomposition.inductionOn A.deg ?_ ?_ ?_ w
          · simp
          · intro m v
            rw [DirectSum.decompose_of_mem A.deg (A.d_deg m v.1 v.2),
              DirectSum.decompose_of_mem A.deg v.2]
            by_cases hm : m = j - 1
            · rw [directSum_of_val_of_eq A (by omega : m + 1 = j),
                directSum_of_val_of_eq A hm]
            · have hm1 : m + 1 ≠ j := fun h => hm (eq_sub_of_add_eq h)
              rw [DirectSum.of_eq_of_ne _ _ _ hm1.symm, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm)]
              simp
          · intro w₁ w₂ hw₁ hw₂
            rw [map_add, DirectSum.decompose_add, DirectSum.decompose_add,
              DirectSum.add_apply, DirectSum.add_apply,
              Submodule.coe_add, Submodule.coe_add, map_add, hw₁, hw₂]
        have hb_same : (DirectSum.decompose A.deg b.1.1 j).1 = b.1.1 := by
          rw [DirectSum.decompose_of_mem_same A.deg b.1.2]
        have h1 : (DirectSum.decompose A.deg (A.d y) j).1 = b.1.1 := by
          rw [hy]
          exact hb_same
        rw [← hstep y, h1]
      have hyzc : (projZ (j - 1) y_prev).1 + (projC (j - 1) y_prev).1 = y_prev :=
        projectionOnto_add_symm (hC_compl (j - 1)) y_prev
      refine ⟨projC (j - 1) y_prev, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change A.d (projC (j - 1) y_prev).1.1 = b.1.1
      have hval : (projZ (j - 1) y_prev).1.1 + (projC (j - 1) y_prev).1.1 = y_prev.1 :=
        congrArg Subtype.val hyzc
      have hz0 : A.d (projZ (j - 1) y_prev).1.1 = 0 := (projZ (j - 1) y_prev).2.2
      rw [← hdy_prev, ← hval, map_add, hz0, zero_add]
  let e_d : ∀ j : ℤ, C_sub (j - 1) ≃ₗ[k] B_in j :=
    fun j => LinearEquiv.ofBijective (d_prev j) (hd_bijective j)
  let s : ∀ j : ℤ, A.deg j →ₗ[k] A.deg (j - 1) :=
    fun j => (C_sub (j - 1)).subtype.comp ((e_d j).symm.toLinearMap.comp (projB j))
  let π : A.carrier →ₗ[k] A.carrier :=
    (DirectSum.toModule k ℤ A.carrier fun j => (A.deg j).subtype.comp (p j)).comp
      (DirectSum.decomposeLinearEquiv A.deg).toLinearMap
  let h : A.carrier →ₗ[k] A.carrier :=
    (DirectSum.toModule k ℤ A.carrier fun j => (A.deg (j - 1)).subtype.comp (s j)).comp
      (DirectSum.decomposeLinearEquiv A.deg).toLinearMap
  have hπ_mem : ∀ (j : ℤ) (x : A.carrier) (hx : x ∈ A.deg j), π x = (p j ⟨x, hx⟩).1 := by
    intro j x hx
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change DirectSum.toModule k ℤ A.carrier
        (fun i => (A.deg i).subtype.comp (p i)) (DirectSum.decompose A.deg x) = (p j ⟨x, hx⟩).1
    rw [DirectSum.decompose_of_mem A.deg hx, toModule_of_eq]
    rfl
  have hh_mem : ∀ (j : ℤ) (x : A.carrier) (hx : x ∈ A.deg j), h x = (s j ⟨x, hx⟩).1 := by
    intro j x hx
    simp only [h, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change DirectSum.toModule k ℤ A.carrier
        (fun i => (A.deg (i - 1)).subtype.comp (s i)) (DirectSum.decompose A.deg x) =
        (s j ⟨x, hx⟩).1
    rw [DirectSum.decompose_of_mem A.deg hx, toModule_of_eq]
    rfl
  have hprojZ_eq : ∀ (j : ℤ) (x : A.deg j), A.d x.1 = 0 → (projZ j x).1 = x := by
    intro j x hx
    exact congrArg Subtype.val
      (Submodule.projectionOnto_apply_left (hC_compl j) ⟨x, ⟨x.2, hx⟩⟩)
  have hds_eq : ∀ (j : ℤ) (x : A.deg j), A.d (s j x).1 = (projB j x).1.1 := by
    intro j x
    exact congrArg (fun u => u.1.1) ((e_d j).apply_symm_apply (projB j x))
  refine ⟨π, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x hx
    rw [hπ_mem n x hx]
    exact (projH n (eZ n (projZ n ⟨x, hx⟩))).1.2
  · intro x
    refine DirectSum.Decomposition.inductionOn A.deg ?_ ?_ ?_ x
    · simp
    · intro n y
      rw [hπ_mem n y.1 y.2]
      exact (projH n (eZ n (projZ n y))).1.2.2
    · intro y z hy hz
      rw [map_add, map_add, hy, hz, add_zero]
  · intro x
    refine DirectSum.Decomposition.inductionOn A.deg ?_ ?_ ?_ x
    · simp
    · intro n y
      have hdy : A.d y.1 ∈ A.deg (n + 1) := A.d_deg n y.1 y.2
      rw [hπ_mem (n + 1) (A.d y.1) hdy]
      have hzx : (projZ (n + 1) ⟨A.d y.1, hdy⟩).1 = ⟨A.d y.1, hdy⟩ :=
        hprojZ_eq (n + 1) ⟨A.d y.1, hdy⟩ (A.d_comp_d y.1)
      have heZ_mem : eZ (n + 1) (projZ (n + 1) ⟨A.d y.1, hdy⟩) ∈ boundaries A (n + 1) := by
        refine ⟨(eZ (n + 1) (projZ (n + 1) ⟨A.d y.1, hdy⟩)).2.1, ?_⟩
        change (projZ (n + 1) ⟨A.d y.1, hdy⟩).1.1 ∈ LinearMap.range A.d
        rw [hzx]
        exact ⟨y.1, rfl⟩
      have hp0 : projH (n + 1) (eZ (n + 1) (projZ (n + 1) ⟨A.d y.1, hdy⟩)) = 0 :=
        Submodule.projectionOnto_apply_right (hH_compl (n + 1)).symm
          ⟨eZ (n + 1) (projZ (n + 1) ⟨A.d y.1, hdy⟩), heZ_mem⟩
      change ((projH (n + 1) (eZ (n + 1) (projZ (n + 1) ⟨A.d y.1, hdy⟩))).1).1 = 0
      rw [hp0]
      rfl
    · intro y z hy hz
      rw [map_add, map_add, hy, hz, add_zero]
  · intro n x hx
    rw [hπ_mem n x hx.1]
    have hzx : (projZ n ⟨x, hx.1⟩).1 = ⟨x, hx.1⟩ := hprojZ_eq n ⟨x, hx.1⟩ hx.2
    have hsum := congrArg Subtype.val
      (projectionOnto_add_symm (hH_compl n) (eZ n (projZ n ⟨x, hx.1⟩)))
    have hsum' : (projB_on_Z n (eZ n (projZ n ⟨x, hx.1⟩))).1.1 + (p n ⟨x, hx.1⟩).1 = x := by
      have hzx_val : (projZ n ⟨x, hx.1⟩).1.1 = x := congrArg Subtype.val hzx
      exact hsum.trans hzx_val
    have hsub : x - (p n ⟨x, hx.1⟩).1 = (projB_on_Z n (eZ n (projZ n ⟨x, hx.1⟩))).1.1 :=
      (eq_sub_of_add_eq hsum').symm
    rw [hsub]
    exact (projB_on_Z n (eZ n (projZ n ⟨x, hx.1⟩))).2.2
  · intro x
    refine DirectSum.Decomposition.inductionOn A.deg ?_ ?_ ?_ x
    · simp
    · intro n y
      rw [hπ_mem n y.1 y.2, signMap_apply_mem A (p n y).2, signMap_apply_mem A y.2,
        map_smul, hπ_mem n y.1 y.2]
    · intro y z hy hz
      rw [map_add, map_add, map_add, map_add, hy, hz]
  · intro x
    refine DirectSum.Decomposition.inductionOn A.deg ?_ ?_ ?_ x
    · simp
    · intro n y
      rw [hh_mem n y.1 y.2, signMap_apply_mem A (s n y).2, signMap_apply_mem A y.2,
        map_smul, hh_mem n y.1 y.2]
      have hsign : (-1 : k) ^ (n - 1).natAbs = -((-1 : k) ^ n.natAbs) := by
        have h1 := neg_one_pow_natAbs_add_one (R := k) (n - 1)
        rw [sub_add_cancel] at h1
        rw [h1, neg_neg]
      rw [hsign, neg_smul]
    · intro y z hy hz
      rw [map_add, map_add, map_add, map_add, hy, hz, neg_add]
  · intro x
    refine DirectSum.Decomposition.inductionOn A.deg ?_ ?_ ?_ x
    · simp
    · intro n y
      let z := projZ n y
      let c := projC n y
      have hyzc : z.1 + c.1 = y := projectionOnto_add_symm (hC_compl n) y
      have hdy_eq : A.d y.1 = A.d c.1.1 := by
        have hval : z.1.1 + c.1.1 = y.1 := congrArg Subtype.val hyzc
        have hz0 : A.d z.1.1 = 0 := z.2.2
        rw [← hval, map_add, hz0, zero_add]
      have hdh : A.d (h y.1) = (projB n y).1.1 := by
        rw [hh_mem n y.1 y.2, hds_eq n y]
      have hhd : h (A.d y.1) = c.1.1 := by
        have hdy_mem : A.d y.1 ∈ A.deg (n + 1) := A.d_deg n y.1 y.2
        rw [hh_mem (n + 1) (A.d y.1) hdy_mem]
        have hprojB_dy : projB (n + 1) ⟨A.d y.1, hdy_mem⟩ =
            ⟨⟨A.d y.1, hdy_mem⟩, ⟨hdy_mem, ⟨y.1, rfl⟩⟩⟩ := by
          have hzx : (projZ (n + 1) ⟨A.d y.1, hdy_mem⟩).1 = ⟨A.d y.1, hdy_mem⟩ :=
            hprojZ_eq (n + 1) ⟨A.d y.1, hdy_mem⟩ (A.d_comp_d y.1)
          have heZ_mem : eZ (n + 1) (projZ (n + 1) ⟨A.d y.1, hdy_mem⟩) ∈ boundaries A (n + 1) := by
            refine ⟨(eZ (n + 1) (projZ (n + 1) ⟨A.d y.1, hdy_mem⟩)).2.1, ?_⟩
            change (projZ (n + 1) ⟨A.d y.1, hdy_mem⟩).1.1 ∈ LinearMap.range A.d
            rw [hzx]
            exact ⟨y.1, rfl⟩
          have hpb : projB_on_Z (n + 1) (eZ (n + 1) (projZ (n + 1) ⟨A.d y.1, hdy_mem⟩)) =
              ⟨eZ (n + 1) (projZ (n + 1) ⟨A.d y.1, hdy_mem⟩), heZ_mem⟩ :=
            Submodule.projectionOnto_apply_left (hH_compl (n + 1))
              ⟨eZ (n + 1) (projZ (n + 1) ⟨A.d y.1, hdy_mem⟩), heZ_mem⟩
          apply Subtype.ext
          apply Subtype.ext
          change ((projB_on_Z (n + 1) (eZ (n + 1) (projZ (n + 1) ⟨A.d y.1, hdy_mem⟩))).1).1 = A.d y.1
          rw [hpb]
          exact congrArg Subtype.val hzx
        have heq_n : (n + 1) - 1 = n := add_sub_cancel_right n 1
        let c' : C_sub ((n + 1) - 1) := heq_n.symm ▸ c
        have hc'_val : c'.1.1 = c.1.1 := by
          have : ∀ {m : ℤ} (hm : m = n) (u : C_sub n), (hm.symm ▸ u : C_sub m).1.1 = u.1.1 := by
            rintro _ rfl u; rfl
          exact this heq_n c
        have hd_c' : e_d (n + 1) c' = projB (n + 1) ⟨A.d y.1, hdy_mem⟩ := by
          rw [hprojB_dy]
          apply Subtype.ext
          apply Subtype.ext
          change A.d c'.1.1 = A.d y.1
          rw [hc'_val, hdy_eq]
        have hsymm := (e_d (n + 1)).symm_apply_eq.mpr hd_c'.symm
        change ((e_d (n + 1)).symm (projB (n + 1) ⟨A.d y.1, hdy_mem⟩)).1.1 = c.1.1
        rw [hsymm, hc'_val]
      have hsum := congrArg Subtype.val (projectionOnto_add_symm (hH_compl n) (eZ n z))
      change (projB n y).1.1 + (p n y).1 = z.1.1 at hsum
      rw [hdh, hhd, hπ_mem n y.1 y.2]
      have hy_val : z.1.1 + c.1.1 = y.1 := congrArg Subtype.val hyzc
      calc (projB n y).1.1 + c.1.1
          = (projB n y).1.1 + (p n y).1 + c.1.1 - (p n y).1 := by abel
        _ = z.1.1 + c.1.1 - (p n y).1 := by rw [hsum]
        _ = y.1 - (p n y).1 := by rw [hy_val]
    · intro y z hy hz
      rw [map_add, map_add, map_add, map_add, map_add]
      calc (A.d (h y) + A.d (h z)) + (h (A.d y) + h (A.d z))
          = (A.d (h y) + h (A.d y)) + (A.d (h z) + h (A.d z)) := by abel
        _ = (y - π y) + (z - π z) := by rw [hy, hz]
        _ = (y + z) - (π y + π z) := by abel

private lemma exists_kunneth_proj_map {k : Type*} [CommRing k]
    (A B : CochainComplex k) (n : ℤ)
    (πA : A.carrier →ₗ[k] A.carrier) (πB : B.carrier →ₗ[k] B.carrier)
    (hπA_cyc : ∀ j x, x ∈ A.deg j → πA x ∈ cycles A j)
    (hπB_cyc : ∀ m y, y ∈ B.deg m → πB y ∈ cycles B m)
    (hπAd : ∀ x, πA (A.d x) = 0) (hπBd : ∀ y, πB (B.d y) = 0) :
    ∃ Q_n : (A.carrier ⊗[k] B.carrier) →ₗ[k]
        (⨁ j : ℤ, Cohomology A j ⊗[k] Cohomology B (n - j)),
      (∀ (j m : ℤ) (a : A.carrier) (ha : a ∈ A.deg j) (b : B.carrier) (hb : b ∈ B.deg m),
        Q_n (a ⊗ₜ[k] b) =
          if hm : m = n - j then
            DirectSum.of (fun i : ℤ => Cohomology A i ⊗[k] Cohomology B (n - i)) j
              (cohomClass A j ⟨πA a, hπA_cyc j a ha⟩ ⊗ₜ[k]
                cohomClass B (n - j) ⟨πB b, hπB_cyc (n - j) b (hm ▸ hb)⟩)
          else 0) ∧
      (∀ w : A.carrier ⊗[k] B.carrier, Q_n (tensorDiff A B w) = 0) := by
  let qA_deg : ∀ j : ℤ, A.deg j →ₗ[k] Cohomology A j := fun j =>
    (cohomClass A j).comp
      ({ toFun := fun a => ⟨πA a.1, hπA_cyc j a.1 a.2⟩
         map_add' := fun _ _ => by ext; simp [map_add]
         map_smul' := fun _ _ => by ext; simp [map_smul] } : A.deg j →ₗ[k] cycles A j)
  let qB_deg : ∀ m : ℤ, B.deg m →ₗ[k] Cohomology B m := fun m =>
    (cohomClass B m).comp
      ({ toFun := fun b => ⟨πB b.1, hπB_cyc m b.1 b.2⟩
         map_add' := fun _ _ => by ext; simp [map_add]
         map_smul' := fun _ _ => by ext; simp [map_smul] } : B.deg m →ₗ[k] cycles B m)
  let T_dom := ⨁ j : ℤ, Cohomology A j ⊗[k] Cohomology B (n - j)
  let Q_bilin_deg : ∀ j : ℤ, A.deg j →ₗ[k] B.carrier →ₗ[k] T_dom := fun j =>
    LinearMap.mk₂ k
      (fun a b =>
        DirectSum.of (fun i : ℤ => Cohomology A i ⊗[k] Cohomology B (n - i)) j
          (qA_deg j a ⊗ₜ[k] qB_deg (n - j) (DirectSum.decompose B.deg b (n - j))))
      (fun a₁ a₂ b => by rw [map_add, TensorProduct.add_tmul, map_add])
      (fun r a b => by
        rw [map_smul, ← TensorProduct.smul_tmul']
        exact (DirectSum.lof k ℤ (fun i : ℤ => Cohomology A i ⊗[k] Cohomology B (n - i)) j).map_smul r _)
      (fun a b₁ b₂ => by
        rw [DirectSum.decompose_add, DirectSum.add_apply, map_add, TensorProduct.tmul_add, map_add])
      (fun r a b => by
        rw [DirectSum.decompose_smul, DirectSum.smul_apply, map_smul, TensorProduct.tmul_smul]
        exact (DirectSum.lof k ℤ (fun i : ℤ => Cohomology A i ⊗[k] Cohomology B (n - i)) j).map_smul r _)
  let Q_n : (A.carrier ⊗[k] B.carrier) →ₗ[k] T_dom :=
    TensorProduct.lift <|
      (DirectSum.toModule k ℤ (B.carrier →ₗ[k] T_dom) Q_bilin_deg).comp
        (DirectSum.decomposeLinearEquiv A.deg).toLinearMap
  have hQ_tmul : ∀ (j m : ℤ) (a : A.carrier) (ha : a ∈ A.deg j) (b : B.carrier) (hb : b ∈ B.deg m),
      Q_n (a ⊗ₜ[k] b) =
        if hm : m = n - j then
          DirectSum.of (fun i : ℤ => Cohomology A i ⊗[k] Cohomology B (n - i)) j
            (cohomClass A j ⟨πA a, hπA_cyc j a ha⟩ ⊗ₜ[k]
              cohomClass B (n - j) ⟨πB b, hπB_cyc (n - j) b (hm ▸ hb)⟩)
        else 0 := by
    intro j m a ha b hb
    simp only [Q_n, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change DirectSum.toModule k ℤ (B.carrier →ₗ[k] T_dom) Q_bilin_deg
        (DirectSum.decompose A.deg a) b = _
    rw [DirectSum.decompose_of_mem A.deg ha, toModule_of_eq]
    change DirectSum.of (fun i : ℤ => Cohomology A i ⊗[k] Cohomology B (n - i)) j
        (qA_deg j ⟨a, ha⟩ ⊗ₜ[k] qB_deg (n - j) (DirectSum.decompose B.deg b (n - j))) = _
    rw [DirectSum.decompose_of_mem B.deg hb]
    by_cases hm : m = n - j
    · subst hm
      rw [dif_pos rfl, DirectSum.of_eq_same]
      rfl
    · rw [dif_neg hm, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm), map_zero, TensorProduct.tmul_zero,
        map_zero]
  have hQ_diff : ∀ w : A.carrier ⊗[k] B.carrier, Q_n (tensorDiff A B w) = 0 := by
    intro w
    refine TensorProduct.induction_on w ?_ ?_ ?_
    · simp
    · intro a b
      refine DirectSum.Decomposition.inductionOn A.deg ?_ ?_ ?_ a
      · simp
      · intro j a'
        refine DirectSum.Decomposition.inductionOn B.deg ?_ ?_ ?_ b
        · simp
        · intro m b'
          simp only [tensorDiff, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
            map_add]
          have h1 : Q_n (A.d a'.1 ⊗ₜ[k] b'.1) = 0 := by
            rw [hQ_tmul (j + 1) m (A.d a'.1) (A.d_deg j a'.1 a'.2) b'.1 b'.2]
            split_ifs with hm
            · have h0 : (⟨πA (A.d a'.1), hπA_cyc (j + 1) (A.d a'.1) (A.d_deg j a'.1 a'.2)⟩ :
                  cycles A (j + 1)) = 0 := Subtype.ext (hπAd a'.1)
              rw [h0, map_zero, TensorProduct.zero_tmul, map_zero]
            · rfl
          have h2 : Q_n (signMap A a'.1 ⊗ₜ[k] B.d b'.1) = 0 := by
            rw [hQ_tmul j (m + 1) (signMap A a'.1) (signMap_deg A a'.2) (B.d b'.1)
              (B.d_deg m b'.1 b'.2)]
            split_ifs with hm
            · have h0 : (⟨πB (B.d b'.1), hπB_cyc (n - j) (B.d b'.1) (hm ▸ B.d_deg m b'.1 b'.2)⟩ :
                  cycles B (n - j)) = 0 := Subtype.ext (hπBd b'.1)
              rw [h0, map_zero, TensorProduct.tmul_zero, map_zero]
            · rfl
          rw [h1, h2, add_zero]
        · intro b₁ b₂ hb₁ hb₂
          rw [TensorProduct.tmul_add, map_add, map_add, hb₁, hb₂, add_zero]
      · intro a₁ a₂ ha₁ ha₂
        rw [TensorProduct.add_tmul, map_add, map_add, ha₁, ha₂, add_zero]
    · intro w₁ w₂ hw₁ hw₂
      rw [map_add, map_add, hw₁, hw₂, add_zero]
  exact ⟨Q_n, hQ_tmul, hQ_diff⟩

private lemma tensor_sdr_homotopy {k : Type*} [CommRing k]
    (A B : CochainComplex k)
    (πA hA : A.carrier →ₗ[k] A.carrier)
    (πB hB : B.carrier →ₗ[k] B.carrier)
    (hdπA : ∀ x, A.d (πA x) = 0)
    (hπAd : ∀ x, πA (A.d x) = 0)
    (hπA_sign : ∀ x, signMap A (πA x) = πA (signMap A x))
    (hhA_sign : ∀ x, signMap A (hA x) = -hA (signMap A x))
    (hhA_hom : ∀ x, A.d (hA x) + hA (A.d x) = x - πA x)
    (hhB_hom : ∀ y, B.d (hB y) + hB (B.d y) = y - πB y) :
    let projAB : (A.carrier ⊗[k] B.carrier) →ₗ[k] (A.carrier ⊗[k] B.carrier) :=
      TensorProduct.map πA πB
    let H : (A.carrier ⊗[k] B.carrier) →ₗ[k] (A.carrier ⊗[k] B.carrier) :=
      TensorProduct.map hA LinearMap.id + TensorProduct.map (πA.comp (signMap A)) hB
    ∀ w : A.carrier ⊗[k] B.carrier,
      tensorDiff A B (H w) + H (tensorDiff A B w) = w - projAB w := by
  intro projAB H w
  refine TensorProduct.induction_on w ?_ ?_ ?_
  · simp
  · intro a b
    simp only [H, projAB, tensorDiff, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.comp_apply, map_add, hdπA, hπAd, TensorProduct.zero_tmul,
      zero_add, hhA_sign, hπA_sign, signMap_comp_signMap, signMap_comp_d, map_neg,
      TensorProduct.neg_tmul, neg_zero]
    have h1 : A.d (hA a) ⊗ₜ[k] b + hA (A.d a) ⊗ₜ[k] b = a ⊗ₜ[k] b - πA a ⊗ₜ[k] b := by
      rw [← TensorProduct.add_tmul, hhA_hom a, TensorProduct.sub_tmul]
    have h2 : πA a ⊗ₜ[k] B.d (hB b) + πA a ⊗ₜ[k] hB (B.d b) =
        πA a ⊗ₜ[k] b - πA a ⊗ₜ[k] πB b := by
      rw [← TensorProduct.tmul_add, hhB_hom b, TensorProduct.tmul_sub]
    calc (A.d (hA a) ⊗ₜ[k] b + -(hA (signMap A a) ⊗ₜ[k] B.d b) +
            πA a ⊗ₜ[k] B.d (hB b)) +
          (hA (A.d a) ⊗ₜ[k] b + 0 +
            (hA (signMap A a) ⊗ₜ[k] B.d b + πA a ⊗ₜ[k] hB (B.d b)))
        = (A.d (hA a) ⊗ₜ[k] b + hA (A.d a) ⊗ₜ[k] b) +
          (πA a ⊗ₜ[k] B.d (hB b) + πA a ⊗ₜ[k] hB (B.d b)) := by abel
      _ = (a ⊗ₜ[k] b - πA a ⊗ₜ[k] b) + (πA a ⊗ₜ[k] b - πA a ⊗ₜ[k] πB b) := by rw [h1, h2]
      _ = a ⊗ₜ[k] b - πA a ⊗ₜ[k] πB b := by abel
  · intro w₁ w₂ hw₁ hw₂
    rw [map_add, map_add, map_add, map_add, map_add]
    calc (tensorDiff A B (H w₁) + tensorDiff A B (H w₂)) +
            (H (tensorDiff A B w₁) + H (tensorDiff A B w₂))
        = (tensorDiff A B (H w₁) + H (tensorDiff A B w₁)) +
          (tensorDiff A B (H w₂) + H (tensorDiff A B w₂)) := by abel
      _ = (w₁ - projAB w₁) + (w₂ - projAB w₂) := by rw [hw₁, hw₂]
      _ = (w₁ + w₂) - (projAB w₁ + projAB w₂) := by abel

private lemma kunnethMap_proj_eq {k : Type*} [CommRing k]
    (A B : CochainComplex k) (n : ℤ)
    (πA : A.carrier →ₗ[k] A.carrier) (πB : B.carrier →ₗ[k] B.carrier)
    (hπA_cyc : ∀ j x, x ∈ A.deg j → πA x ∈ cycles A j)
    (hπB_cyc : ∀ m y, y ∈ B.deg m → πB y ∈ cycles B m)
    (hdπA : ∀ x, A.d (πA x) = 0) (hdπB : ∀ y, B.d (πB y) = 0)
    (Q_n : (A.carrier ⊗[k] B.carrier) →ₗ[k]
      (⨁ j : ℤ, Cohomology A j ⊗[k] Cohomology B (n - j)))
    (hQ_tmul : ∀ (j m : ℤ) (a : A.carrier) (ha : a ∈ A.deg j) (b : B.carrier) (hb : b ∈ B.deg m),
      Q_n (a ⊗ₜ[k] b) =
        if hm : m = n - j then
          DirectSum.of (fun i : ℤ => Cohomology A i ⊗[k] Cohomology B (n - i)) j
            (cohomClass A j ⟨πA a, hπA_cyc j a ha⟩ ⊗ₜ[k]
              cohomClass B (n - j) ⟨πB b, hπB_cyc (n - j) b (hm ▸ hb)⟩)
        else 0) :
    ∀ (z : A.carrier ⊗[k] B.carrier), z ∈ tensorDeg A B n →
      ∃ hcyc : TensorProduct.map πA πB z ∈ tensorCycles A B n,
        kunnethMap A B n (Q_n z) =
          tensorCohomClass A B n ⟨TensorProduct.map πA πB z, hcyc⟩ := by
  let projAB : (A.carrier ⊗[k] B.carrier) →ₗ[k] (A.carrier ⊗[k] B.carrier) :=
    TensorProduct.map πA πB
  have hprojAB_deg : tensorDeg A B n ≤ (tensorDeg A B n).comap projAB := by
    refine iSup_le fun j => ?_
    rintro _ ⟨t, rfl⟩
    change projAB (TensorProduct.map (A.deg j).subtype (B.deg (n - j)).subtype t) ∈ tensorDeg A B n
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · simp
    · intro a b
      simp only [projAB, TensorProduct.map_tmul, Submodule.coe_subtype]
      exact tmul_mem_tensorDeg A B (hπA_cyc j a.1 a.2).1 (hπB_cyc (n - j) b.1 b.2).1
    · intro t₁ t₂ ht₁ ht₂
      rw [map_add, map_add]
      exact Submodule.add_mem _ ht₁ ht₂
  have hprojAB_ker : ∀ u, projAB u ∈ LinearMap.ker (tensorDiff A B) := by
    intro u
    refine TensorProduct.induction_on u ?_ ?_ ?_
    · simp
    · intro a b
      change tensorDiff A B (projAB (a ⊗ₜ[k] b)) = 0
      simp only [projAB, tensorDiff, LinearMap.add_apply, TensorProduct.map_tmul,
        LinearMap.id_apply, hdπA, hdπB, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    · intro u₁ u₂ hu₁ hu₂
      rw [map_add]
      exact Submodule.add_mem _ hu₁ hu₂
  have hprojAB_cycles_mem : ∀ u, u ∈ tensorDeg A B n → projAB u ∈ tensorCycles A B n :=
    fun u hu => ⟨hprojAB_deg hu, hprojAB_ker u⟩
  let projAB_to_cohom : tensorDeg A B n →ₗ[k] TensorCohomology A B n :=
    (tensorCohomClass A B n).comp
      ({ toFun := fun u => ⟨projAB u.1, hprojAB_cycles_mem u.1 u.2⟩
         map_add' := fun _ _ => by ext; simp [map_add]
         map_smul' := fun _ _ => by ext; simp [map_smul] } :
        tensorDeg A B n →ₗ[k] tensorCycles A B n)
  let Q_to_cohom : tensorDeg A B n →ₗ[k] TensorCohomology A B n :=
    ((kunnethMap A B n).comp Q_n).comp (tensorDeg A B n).subtype
  have hQ_eq_projAB : ∀ u : tensorDeg A B n, Q_to_cohom u = projAB_to_cohom u := by
    intro u
    have hle : tensorDeg A B n ≤
        (LinearMap.ker (Q_to_cohom - projAB_to_cohom)).map (tensorDeg A B n).subtype := by
      refine iSup_le fun j => ?_
      rintro _ ⟨t, rfl⟩
      have ht_deg : TensorProduct.map (A.deg j).subtype (B.deg (n - j)).subtype t ∈
          tensorDeg A B n := Submodule.mem_iSup_of_mem j ⟨t, rfl⟩
      refine ⟨⟨_, ht_deg⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      revert ht_deg
      refine TensorProduct.induction_on t ?_ ?_ ?_
      · intro _
        simp only [Q_to_cohom, projAB_to_cohom, LinearMap.comp_apply, Submodule.coe_subtype,
          map_zero]
        exact (map_zero (tensorCohomClass A B n)).symm
      · intro a b _
        simp only [Q_to_cohom, projAB_to_cohom, LinearMap.comp_apply, Submodule.coe_subtype,
          TensorProduct.map_tmul]
        rw [hQ_tmul j (n - j) a.1 a.2 b.1 b.2, dif_pos rfl]
        exact kunnethMap_isKunnethMap A B n j
          ⟨πA a.1, hπA_cyc j a.1 a.2⟩ ⟨πB b.1, hπB_cyc (n - j) b.1 b.2⟩ _
      · intro t₁ t₂ ht₁ ht₂ _
        have h1_deg : TensorProduct.map (A.deg j).subtype (B.deg (n - j)).subtype t₁ ∈
            tensorDeg A B n := Submodule.mem_iSup_of_mem j ⟨t₁, rfl⟩
        have h2_deg : TensorProduct.map (A.deg j).subtype (B.deg (n - j)).subtype t₂ ∈
            tensorDeg A B n := Submodule.mem_iSup_of_mem j ⟨t₂, rfl⟩
        have hsplit : (⟨TensorProduct.map (A.deg j).subtype (B.deg (n - j)).subtype (t₁ + t₂),
            Submodule.mem_iSup_of_mem j ⟨t₁ + t₂, rfl⟩⟩ : tensorDeg A B n) =
            ⟨_, h1_deg⟩ + ⟨_, h2_deg⟩ := by
          ext
          simp [map_add]
        rw [hsplit, map_add, map_add, ht₁ h1_deg, ht₂ h2_deg]
    rcases hle u.2 with ⟨v, hv_ker, hv_eq⟩
    have huv : v = u := Subtype.ext hv_eq
    subst huv
    exact sub_eq_zero.mp hv_ker
  intro z hz_deg
  exact ⟨hprojAB_cycles_mem z hz_deg, hQ_eq_projAB ⟨z, hz_deg⟩⟩

private lemma kunnethMap_bijective_of_sdr {k : Type*} [CommRing k]
    (A B : CochainComplex k) (n : ℤ)
    (πA hA : A.carrier →ₗ[k] A.carrier) (πB hB : B.carrier →ₗ[k] B.carrier)
    (hπA_cyc : ∀ j x, x ∈ A.deg j → πA x ∈ cycles A j)
    (hdπA : ∀ x, A.d (πA x) = 0) (hπAd : ∀ x, πA (A.d x) = 0)
    (hπA_sub : ∀ j x, x ∈ cycles A j → x - πA x ∈ A.d.range)
    (hπA_sign : ∀ x, signMap A (πA x) = πA (signMap A x))
    (hhA_sign : ∀ x, signMap A (hA x) = -hA (signMap A x))
    (hhA_hom : ∀ x, A.d (hA x) + hA (A.d x) = x - πA x)
    (hπB_cyc : ∀ m y, y ∈ B.deg m → πB y ∈ cycles B m)
    (hdπB : ∀ y, B.d (πB y) = 0) (hπBd : ∀ y, πB (B.d y) = 0)
    (hπB_sub : ∀ m y, y ∈ cycles B m → y - πB y ∈ B.d.range)
    (hhB_hom : ∀ y, B.d (hB y) + hB (B.d y) = y - πB y) :
    Function.Bijective (kunnethMap A B n) := by
  let T_dom := ⨁ j : ℤ, Cohomology A j ⊗[k] Cohomology B (n - j)
  obtain ⟨Q_n, hQ_tmul, hQ_diff⟩ :=
    exists_kunneth_proj_map A B n πA πB hπA_cyc hπB_cyc hπAd hπBd
  let Q_cyc : tensorCycles A B n →+ T_dom :=
    Q_n.toAddMonoidHom.comp (tensorCycles A B n).subtype.toAddMonoidHom
  have hQ_ker : ∀ x ∈ (tensorBoundaries A B n).toAddSubgroup, Q_cyc x = 0 := by
    rintro ⟨z, hz⟩ ⟨_, w, hw⟩
    have hw' : tensorDiff A B w = z := hw
    change Q_n z = 0
    rw [← hw']
    exact hQ_diff w
  let Ψ_n : TensorCohomology A B n →+ T_dom :=
    QuotientAddGroup.lift (tensorBoundaries A B n).toAddSubgroup Q_cyc hQ_ker
  have hΨ_mk : ∀ z : tensorCycles A B n, Ψ_n (tensorCohomClass A B n z) = Q_n z.1 :=
    fun _ => rfl
  have hcohom_πA : ∀ (j : ℤ) (a : cycles A j),
      cohomClass A j ⟨πA a.1, hπA_cyc j a.1 a.2.1⟩ = cohomClass A j a := by
    intro j a
    symm
    rw [← sub_eq_zero, ← map_sub]
    simp only [cohomClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨Submodule.sub_mem _ a.2.1 (hπA_cyc j a.1 a.2.1).1, hπA_sub j a.1 a.2⟩
  have hcohom_πB : ∀ (m : ℤ) (b : cycles B m),
      cohomClass B m ⟨πB b.1, hπB_cyc m b.1 b.2.1⟩ = cohomClass B m b := by
    intro m b
    symm
    rw [← sub_eq_zero, ← map_sub]
    simp only [cohomClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨Submodule.sub_mem _ b.2.1 (hπB_cyc m b.1 b.2.1).1, hπB_sub m b.1 b.2⟩
  have hleft : Function.LeftInverse Ψ_n (kunnethMap A B n) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of j t =>
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]
      | tmul u v =>
        rcases Submodule.mkQ_surjective (boundaries A j) u with ⟨a, rfl⟩
        rcases Submodule.mkQ_surjective (boundaries B (n - j)) v with ⟨b, rfl⟩
        have hku :=
          kunnethMap_isKunnethMap A B n j a b (tmul_mem_tensorCycles_proof A B n j a b)
        have hmkA : (boundaries A j).mkQ a = cohomClass A j a := rfl
        have hmkB : (boundaries B (n - j)).mkQ b = cohomClass B (n - j) b := rfl
        rw [hmkA, hmkB, hku, hΨ_mk, hQ_tmul j (n - j) a.1 a.2.1 b.1 b.2.1, dif_pos rfl,
          hcohom_πA j a, hcohom_πB (n - j) b]
      | add t₁ t₂ ht₁ ht₂ =>
        rw [map_add, map_add, map_add, ht₁, ht₂]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, hx₁, hx₂]
  have hhom_tensor := tensor_sdr_homotopy A B πA hA πB hB hdπA hπAd hπA_sign hhA_sign hhA_hom hhB_hom
  have hright : Function.RightInverse Ψ_n (kunnethMap A B n) := by
    intro y
    rcases Submodule.mkQ_surjective (tensorBoundaries A B n) y with ⟨⟨z, hz⟩, rfl⟩
    obtain ⟨hcyc, hprojAB_eq⟩ :=
      kunnethMap_proj_eq A B n πA πB hπA_cyc hπB_cyc hdπA hdπB Q_n hQ_tmul z hz.1
    have hmkT : (tensorBoundaries A B n).mkQ ⟨z, hz⟩ = tensorCohomClass A B n ⟨z, hz⟩ := rfl
    rw [hmkT, hΨ_mk, hprojAB_eq, ← sub_eq_zero, ← map_sub]
    let H : (A.carrier ⊗[k] B.carrier) →ₗ[k] (A.carrier ⊗[k] B.carrier) :=
      TensorProduct.map hA LinearMap.id + TensorProduct.map (πA.comp (signMap A)) hB
    have hmem : (⟨TensorProduct.map πA πB z, hcyc⟩ - ⟨z, hz⟩ : tensorCycles A B n) ∈
        tensorBoundaries A B n := by
      refine ⟨Submodule.sub_mem (tensorDeg A B n) hcyc.1 hz.1, -H z, ?_⟩
      have hhom := hhom_tensor z
      have hdz : tensorDiff A B z = 0 := hz.2
      rw [hdz, map_zero, add_zero] at hhom
      rw [map_neg, hhom, neg_sub]; rfl
    exact (Submodule.Quotient.mk_eq_zero (tensorBoundaries A B n)).mpr hmem
  exact ⟨hleft.injective, hright.surjective⟩

private lemma kunnethMap_bijective_field {k : Type*} [Field k]
    (A B : CochainComplex k) (n : ℤ) :
    Function.Bijective (kunnethMap A B n) := by
  obtain ⟨πA, hA, hπA_cyc, hdπA, hπAd, hπA_sub, hπA_sign, hhA_sign, hhA_hom⟩ :=
    exists_global_sdr A
  obtain ⟨πB, hB, hπB_cyc, hdπB, hπBd, hπB_sub, _hπB_sign, _hhB_sign, hhB_hom⟩ :=
    exists_global_sdr B
  exact kunnethMap_bijective_of_sdr A B n πA hA πB hB
    hπA_cyc hdπA hπAd hπA_sub hπA_sign hhA_sign hhA_hom
    hπB_cyc hdπB hπBd hπB_sub hhB_hom

/-! ### Part 4: Counterexample over ℤ (two-term complex `ℤ --(·2)--> ℤ`) -/

private def twoTermZ2Deg : ℤ → Submodule ℤ (ℤ × ℤ)
  | 0 => LinearMap.range (LinearMap.inl ℤ ℤ ℤ)
  | 1 => LinearMap.range (LinearMap.inr ℤ ℤ ℤ)
  | _ => ⊥

private abbrev twoTermZ2Decomp : DirectSum.Decomposition twoTermZ2Deg where
  decompose' p :=
    DirectSum.of (fun i => twoTermZ2Deg i) 0 ⟨(p.1, 0), ⟨p.1, rfl⟩⟩ +
    DirectSum.of (fun i => twoTermZ2Deg i) 1 ⟨(0, p.2), ⟨p.2, rfl⟩⟩
  left_inv p := by
    simp only [map_add, DirectSum.coeAddMonoidHom_of, Prod.mk_add_mk, add_zero, zero_add]
  right_inv x := by
    refine DirectSum.induction_on x ?_ ?_ ?_
    · simp only [map_zero, Prod.fst_zero, Prod.snd_zero]
      have h0 : (⟨(0, 0), ⟨0, rfl⟩⟩ : twoTermZ2Deg 0) = 0 := rfl
      have h1 : (⟨(0, 0), ⟨0, rfl⟩⟩ : twoTermZ2Deg 1) = 0 := rfl
      rw [h0, h1, map_zero, map_zero, add_zero]
    · intro i v
      simp only [DirectSum.coeAddMonoidHom_of]
      match i with
      | (0 : ℤ) =>
        rcases v.2 with ⟨a, ha⟩
        have hv : v = ⟨(a, 0), ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
        subst hv
        have h1 : (⟨(0, 0), ⟨0, rfl⟩⟩ : twoTermZ2Deg 1) = 0 := rfl
        simp only [h1, map_zero, add_zero]
      | (1 : ℤ) =>
        rcases v.2 with ⟨b, hb⟩
        have hv : v = ⟨(0, b), ⟨b, rfl⟩⟩ := Subtype.ext hb.symm
        subst hv
        have h0 : (⟨(0, 0), ⟨0, rfl⟩⟩ : twoTermZ2Deg 0) = 0 := rfl
        simp only [h0, map_zero, zero_add]
      | Int.ofNat (k + 2) =>
        have hv0 : v = 0 := Subtype.ext v.2
        subst hv0
        have h0 : (⟨(0, 0), ⟨0, rfl⟩⟩ : twoTermZ2Deg 0) = 0 := rfl
        have h1 : (⟨(0, 0), ⟨0, rfl⟩⟩ : twoTermZ2Deg 1) = 0 := rfl
        simp only [ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero, h0, h1, map_zero, add_zero]
      | Int.negSucc k =>
        have hv0 : v = 0 := Subtype.ext v.2
        subst hv0
        have h0 : (⟨(0, 0), ⟨0, rfl⟩⟩ : twoTermZ2Deg 0) = 0 := rfl
        have h1 : (⟨(0, 0), ⟨0, rfl⟩⟩ : twoTermZ2Deg 1) = 0 := rfl
        simp only [ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero, h0, h1, map_zero, add_zero]
    · intro x y hx hy
      simp only [map_add, Prod.fst_add, Prod.snd_add]
      let x0 : twoTermZ2Deg 0 := ⟨((DirectSum.coeAddMonoidHom twoTermZ2Deg x).1, 0), ⟨_, rfl⟩⟩
      let y0 : twoTermZ2Deg 0 := ⟨((DirectSum.coeAddMonoidHom twoTermZ2Deg y).1, 0), ⟨_, rfl⟩⟩
      let x1 : twoTermZ2Deg 1 := ⟨(0, (DirectSum.coeAddMonoidHom twoTermZ2Deg x).2), ⟨_, rfl⟩⟩
      let y1 : twoTermZ2Deg 1 := ⟨(0, (DirectSum.coeAddMonoidHom twoTermZ2Deg y).2), ⟨_, rfl⟩⟩
      have h0 : (⟨((DirectSum.coeAddMonoidHom twoTermZ2Deg x).1 +
          (DirectSum.coeAddMonoidHom twoTermZ2Deg y).1, 0), ⟨_, rfl⟩⟩ : twoTermZ2Deg 0) =
          x0 + y0 := by
        ext <;> simp [x0, y0]
      have h1 : (⟨(0, (DirectSum.coeAddMonoidHom twoTermZ2Deg x).2 +
          (DirectSum.coeAddMonoidHom twoTermZ2Deg y).2), ⟨_, rfl⟩⟩ : twoTermZ2Deg 1) =
          x1 + y1 := by
        ext <;> simp [x1, y1]
      rw [h0, h1, map_add, map_add]
      have hx' : DirectSum.of (fun i => twoTermZ2Deg i) 0 x0 +
          DirectSum.of (fun i => twoTermZ2Deg i) 1 x1 = x := hx
      have hy' : DirectSum.of (fun i => twoTermZ2Deg i) 0 y0 +
          DirectSum.of (fun i => twoTermZ2Deg i) 1 y1 = y := hy
      calc (DirectSum.of (fun i => twoTermZ2Deg i) 0 x0 +
              DirectSum.of (fun i => twoTermZ2Deg i) 0 y0) +
            (DirectSum.of (fun i => twoTermZ2Deg i) 1 x1 +
              DirectSum.of (fun i => twoTermZ2Deg i) 1 y1)
          = (DirectSum.of (fun i => twoTermZ2Deg i) 0 x0 +
              DirectSum.of (fun i => twoTermZ2Deg i) 1 x1) +
            (DirectSum.of (fun i => twoTermZ2Deg i) 0 y0 +
              DirectSum.of (fun i => twoTermZ2Deg i) 1 y1) := by abel
        _ = x + y := by rw [hx', hy']

private def twoTermZ2Diff : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun p := (0, 2 * p.1)
  map_add' p q := by ext <;> simp [mul_add]
  map_smul' r p := by ext <;> simp [mul_left_comm]

private abbrev twoTermZ2 : CochainComplex.{0, 0} ℤ where
  carrier := ℤ × ℤ
  deg := twoTermZ2Deg
  decomp := twoTermZ2Decomp
  d := twoTermZ2Diff
  d_deg n x hx := by
    match n with
    | (0 : ℤ) =>
      rcases hx with ⟨a, rfl⟩
      exact ⟨2 * a, rfl⟩
    | (1 : ℤ) =>
      rcases hx with ⟨b, rfl⟩
      change ((0 : ℤ), 2 * 0) ∈ (⊥ : Submodule ℤ (ℤ × ℤ))
      simp
    | Int.ofNat (k + 2) =>
      have hx0 : x = 0 := hx
      subst hx0
      simp
    | Int.negSucc k =>
      have hx0 : x = 0 := hx
      subst hx0
      simp
  d_comp_d x := by
    change ((0 : ℤ), 2 * 0) = (0, 0)
    simp

private lemma twoTermZ2_cycles_eq_zero_of_ne_one (j : ℤ) (hj : j ≠ 1) (a : cycles twoTermZ2 j) :
    a = 0 := by
  apply Subtype.ext
  have hdeg : a.1 ∈ twoTermZ2Deg j := a.2.1
  have hker : twoTermZ2Diff a.1 = 0 := a.2.2
  match j with
  | (0 : ℤ) =>
    rcases hdeg with ⟨x, hx⟩
    rw [← hx] at hker
    have h2x : (2 : ℤ) * x = 0 := congrArg Prod.snd hker
    have hx0 : x = 0 := by omega
    rw [← hx, hx0]
    rfl
  | (1 : ℤ) => exact absurd rfl hj
  | Int.ofNat (k + 2) => exact hdeg
  | Int.negSucc k => exact hdeg

private lemma counterexample_over_Z :
    ∃ (A B : CochainComplex.{0, 0} ℤ),
      Subsingleton (⨁ j : ℤ, Cohomology A j ⊗[ℤ] Cohomology B (1 - j)) ∧
      Nontrivial (TensorCohomology A B 1) ∧
      ∀ Φ, IsKunnethMap A B 1 Φ → ¬ Function.Surjective Φ := by
  have hsub : Subsingleton (⨁ j : ℤ, Cohomology twoTermZ2 j ⊗[ℤ] Cohomology twoTermZ2 (1 - j)) := by
    have hsub_j : ∀ j : ℤ,
        Subsingleton (Cohomology twoTermZ2 j ⊗[ℤ] Cohomology twoTermZ2 (1 - j)) := by
      intro j
      by_cases hj : j = 1
      · subst hj
        have h0 : ∀ b : cycles twoTermZ2 (1 - 1), b = 0 :=
          twoTermZ2_cycles_eq_zero_of_ne_one (1 - 1) (by decide)
        constructor
        intro u v
        have hzero : ∀ w : Cohomology twoTermZ2 1 ⊗[ℤ] Cohomology twoTermZ2 (1 - 1), w = 0 := by
          intro w
          refine TensorProduct.induction_on w rfl ?_ ?_
          · intro x y
            rcases Submodule.Quotient.mk_surjective _ y with ⟨b, rfl⟩
            rw [h0 b, Submodule.Quotient.mk_zero, TensorProduct.tmul_zero]
          · intro w₁ w₂ hw₁ hw₂
            rw [hw₁, hw₂, add_zero]
        rw [hzero u, hzero v]
      · have h0 : ∀ a : cycles twoTermZ2 j, a = 0 :=
          twoTermZ2_cycles_eq_zero_of_ne_one j hj
        constructor
        intro u v
        have hzero : ∀ w : Cohomology twoTermZ2 j ⊗[ℤ] Cohomology twoTermZ2 (1 - j), w = 0 := by
          intro w
          refine TensorProduct.induction_on w rfl ?_ ?_
          · intro x y
            rcases Submodule.Quotient.mk_surjective _ x with ⟨a, rfl⟩
            rw [h0 a, Submodule.Quotient.mk_zero, TensorProduct.zero_tmul]
          · intro w₁ w₂ hw₁ hw₂
            rw [hw₁, hw₂, add_zero]
        rw [hzero u, hzero v]
    constructor
    intro x y
    ext j
    exact (hsub_j j).elim (x j) (y j)
  have hnt : Nontrivial (TensorCohomology twoTermZ2 twoTermZ2 1) := by
    let e0 : ℤ × ℤ := (1, 0)
    let e1 : ℤ × ℤ := (0, 1)
    have he0 : e0 ∈ twoTermZ2.deg 0 := ⟨1, rfl⟩
    have he1 : e1 ∈ twoTermZ2.deg 1 := ⟨1, rfl⟩
    let z : (ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ) := e0 ⊗ₜ[ℤ] e1 + e1 ⊗ₜ[ℤ] e0
    have hz_deg : z ∈ tensorDeg twoTermZ2 twoTermZ2 1 :=
      Submodule.add_mem _ (tmul_mem_tensorDeg twoTermZ2 twoTermZ2 (n := 1) (j := 0) he0 he1)
        (tmul_mem_tensorDeg twoTermZ2 twoTermZ2 (n := 1) (j := 1) he1 he0)
    have hz_ker : tensorDiff twoTermZ2 twoTermZ2 z = 0 := by
      have hd0 : twoTermZ2.d e0 = (2 : ℤ) • e1 := rfl
      have hd1 : twoTermZ2.d e1 = 0 := rfl
      have h1 : tensorDiff twoTermZ2 twoTermZ2 (e0 ⊗ₜ[ℤ] e1) = (2 : ℤ) • (e1 ⊗ₜ[ℤ] e1) := by
        simp only [tensorDiff, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          hd0, hd1, TensorProduct.tmul_zero, add_zero, TensorProduct.smul_tmul']
      have h2 : tensorDiff twoTermZ2 twoTermZ2 (e1 ⊗ₜ[ℤ] e0) = -((2 : ℤ) • (e1 ⊗ₜ[ℤ] e1)) := by
        simp only [tensorDiff, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
          hd0, hd1, TensorProduct.zero_tmul, zero_add, signMap_apply_mem twoTermZ2 he1]
        have hpow : (-1 : ℤ) ^ (1 : ℤ).natAbs = -1 := rfl
        rw [hpow, neg_one_smul, TensorProduct.tmul_smul, TensorProduct.neg_tmul, smul_neg]
      change tensorDiff twoTermZ2 twoTermZ2 (e0 ⊗ₜ[ℤ] e1 + e1 ⊗ₜ[ℤ] e0) = 0
      rw [map_add, h1, h2, add_neg_cancel]
    have hz_cyc : z ∈ tensorCycles twoTermZ2 twoTermZ2 1 := ⟨hz_deg, hz_ker⟩
    let ψ : ((ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ)) →ₗ[ℤ] ℤ :=
      TensorProduct.lift <|
        LinearMap.mk₂ ℤ (fun (p q : ℤ × ℤ) => p.1 * q.2)
          (fun _ _ _ => by simp [add_mul])
          (fun _ _ _ => by simp [mul_assoc])
          (fun _ _ _ => by simp [mul_add])
          (fun _ _ _ => by simp [mul_left_comm])
    have hψ_add : ∀ u v, ψ (u + v) = ψ u + ψ v := ψ.map_add
    have hψ_zero : ψ 0 = 0 := ψ.map_zero
    have hψ_tmul : ∀ p q : ℤ × ℤ, ψ (p ⊗ₜ[ℤ] q) = p.1 * q.2 :=
      fun p q => TensorProduct.lift.tmul p q
    have hψ_even : ∀ w : (ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ),
        Even (ψ (tensorDiff twoTermZ2 twoTermZ2 w)) := by
      intro w
      refine TensorProduct.induction_on w ?_ ?_ ?_
      · rw [map_zero, hψ_zero]
        exact ⟨0, rfl⟩
      · intro p q
        have hp_sign : signMap twoTermZ2 p = (p.1, -p.2) := by
          have hp_split : p = (p.1, (0 : ℤ)) + ((0 : ℤ), p.2) := by ext <;> simp
          have h0 : (p.1, (0 : ℤ)) ∈ twoTermZ2.deg 0 := ⟨p.1, rfl⟩
          have h1 : ((0 : ℤ), p.2) ∈ twoTermZ2.deg 1 := ⟨p.2, rfl⟩
          rw [hp_split, map_add, signMap_apply_mem twoTermZ2 h0, signMap_apply_mem twoTermZ2 h1]
          ext <;> simp
        have hdiff_pq : tensorDiff twoTermZ2 twoTermZ2 (p ⊗ₜ[ℤ] q) =
            (twoTermZ2.d p) ⊗ₜ[ℤ] q + (signMap twoTermZ2 p) ⊗ₜ[ℤ] (twoTermZ2.d q) := rfl
        rw [hdiff_pq, hψ_add, hψ_tmul, hψ_tmul, hp_sign]
        have hd_p : (twoTermZ2.d p).1 = 0 := rfl
        have hd_q : (twoTermZ2.d q).2 = 2 * q.1 := rfl
        rw [hd_p, hd_q]
        refine ⟨p.1 * q.1, ?_⟩
        ring
      · intro w₁ w₂ hw₁ hw₂
        rw [map_add, hψ_add]
        exact hw₁.add hw₂
    have hψ_z : ψ z = 1 := by
      change ψ (e0 ⊗ₜ[ℤ] e1 + e1 ⊗ₜ[ℤ] e0) = 1
      rw [hψ_add, hψ_tmul, hψ_tmul]
      rfl
    have hne : tensorCohomClass twoTermZ2 twoTermZ2 1 ⟨z, hz_cyc⟩ ≠ 0 := by
      intro h0
      simp only [tensorCohomClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      rcases h0.2 with ⟨w, hw⟩
      have hw' : tensorDiff twoTermZ2 twoTermZ2 w = z := hw
      have heven : Even (1 : ℤ) := by
        rw [← hψ_z, ← hw']
        exact hψ_even w
      rcases heven with ⟨m, hm⟩
      omega
    exact ⟨⟨tensorCohomClass twoTermZ2 twoTermZ2 1 ⟨z, hz_cyc⟩, 0, hne⟩⟩
  refine ⟨twoTermZ2, twoTermZ2, hsub, hnt, ?_⟩
  intro Φ _ hsurj
  rcases hnt.exists_pair_ne with ⟨y₁, y₂, hne⟩
  rcases hsurj y₁ with ⟨x₁, rfl⟩
  rcases hsurj y₂ with ⟨x₂, rfl⟩
  exact hne (congrArg Φ (hsub.elim x₁ x₂))

theorem OMA.solution : type_of% @OMA.S_mo_405149.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ A B
    refine ⟨tensorDiff_deg_proof A B, tensorDiff_comp_tensorDiff_proof A B,
      tmul_mem_tensorCycles_proof A B, ?_⟩
    intro n
    exact ⟨kunnethMap A B n, kunnethMap_isKunnethMap A B n,
      fun Φ hΦ => isKunnethMap_unique A B n hΦ (kunnethMap_isKunnethMap A B n)⟩
  · intro k _ A B n
    refine ⟨kunnethMap A B n, ⟨kunnethMap_isKunnethMap A B n, kunnethMap_bijective_field A B n⟩,
      ?_⟩
    rintro Φ ⟨hΦ, _⟩
    exact isKunnethMap_unique A B n hΦ (kunnethMap_isKunnethMap A B n)
  · intro k _ A B C u hqiso n
    rcases hqiso.2.2 n with ⟨H_u, hHu_eq, hHu_bij⟩
    refine ⟨H_u.comp (kunnethMap A B n), ?_, hHu_bij.comp (kunnethMap_bijective_field A B n)⟩
    intro j a b hab
    simp only [LinearMap.comp_apply]
    have hcyc := tmul_mem_tensorCycles_proof A B n j a b
    rw [kunnethMap_isKunnethMap A B n j a b hcyc, hHu_eq ⟨a.1 ⊗ₜ[k] b.1, hcyc⟩ hab]
  · exact counterexample_over_Z
