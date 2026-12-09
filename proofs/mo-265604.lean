import OMAStatements.S_mo_265604

/-!
# Proof of MathOverflow 265604: Ext^1_A(D(A), A) for hereditary algebras

Proves that for every finite-dimensional non-semisimple hereditary `K`-algebra `A`,
decomposing `A ≃ₐ[K] ∀ i : Fin r, B i` into connected blocks with central idempotents
`e i = blockIdem iso i`, the right `A^e`-module `Ext1DA K A` decomposes as the internal
direct sum of the indecomposable summands `range (centerToEnd K A (e i))` over the
non-semisimple blocks `nonSS`, while semisimple blocks contribute `⊥`, and
`End_{A^e}(Ext1DA K A) ≃ₐ[K] ∀ i : nonSS, Z(B i)` via the surjective map `centerToEnd K A`.
-/

open scoped TensorProduct

namespace OMA_mo_265604_Proof

open OMA.S_mo_265604

lemma c1ModB1LAct_mkQ {K A : Type*} [Field K] [Ring A] [Algebra K A] (a : A)
    (g : BarC1 K A) :
    c1ModB1LAct a ((LinearMap.range (barD0 K A)).mkQ g) =
      (LinearMap.range (barD0 K A)).mkQ (c1LAct a g) :=
  Submodule.mapQ_apply (LinearMap.range (barD0 K A)) (LinearMap.range (barD0 K A)) (c1LAct a) g

lemma c1ModB1RAct_mkQ {K A : Type*} [Field K] [Ring A] [Algebra K A] (c : A)
    (g : BarC1 K A) :
    c1ModB1RAct c ((LinearMap.range (barD0 K A)).mkQ g) =
      (LinearMap.range (barD0 K A)).mkQ (c1RAct c g) :=
  Submodule.mapQ_apply (LinearMap.range (barD0 K A)) (LinearMap.range (barD0 K A)) (c1RAct c) g

section DualModDef

/-- Wrapper around `A →ₗ[K] K` carrying the `A`-bimodule structure of `D(A) = Hom_K(A, K)`. -/
structure DualMod (K A : Type) [Field K] [Ring A] [Algebra K A] where
  val : A →ₗ[K] K

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

lemma DualMod.ext {d₁ d₂ : DualMod K A} (h : d₁.val = d₂.val) : d₁ = d₂ := by
  cases d₁; cases d₂; cases h; rfl

instance : AddCommGroup (DualMod K A) where
  add d₁ d₂ := ⟨d₁.val + d₂.val⟩
  zero := ⟨0⟩
  neg d := ⟨-d.val⟩
  sub d₁ d₂ := ⟨d₁.val - d₂.val⟩
  nsmul n d := ⟨n • d.val⟩
  zsmul z d := ⟨z • d.val⟩
  add_assoc a b c := DualMod.ext (add_assoc _ _ _)
  zero_add a := DualMod.ext (zero_add _)
  add_zero a := DualMod.ext (add_zero _)
  add_comm a b := DualMod.ext (add_comm _ _)
  neg_add_cancel a := DualMod.ext (neg_add_cancel _)
  sub_eq_add_neg a b := DualMod.ext (sub_eq_add_neg _ _)
  nsmul_zero a := DualMod.ext (zero_nsmul _)
  nsmul_succ n a := DualMod.ext (succ_nsmul _ _)
  zsmul_zero' a := DualMod.ext (zero_zsmul _)
  zsmul_succ' n a := DualMod.ext (by
    change (Int.ofNat n.succ) • a.val = (Int.ofNat n) • a.val + a.val
    simp [add_smul, add_comm])
  zsmul_neg' n a := DualMod.ext (by
    change (Int.negSucc n) • a.val = -((Int.ofNat n.succ) • a.val)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])

instance : Module K (DualMod K A) where
  smul r d := ⟨r • d.val⟩
  one_smul d := DualMod.ext (one_smul K d.val)
  mul_smul r s d := DualMod.ext (mul_smul r s d.val)
  smul_zero r := DualMod.ext (smul_zero r)
  smul_add r d₁ d₂ := DualMod.ext (smul_add r d₁.val d₂.val)
  add_smul r s d := DualMod.ext (add_smul r s d.val)
  zero_smul d := DualMod.ext (zero_smul K d.val)

/-- `K`-linear equivalence `DualMod K A ≃ₗ[K] (A →ₗ[K] K)`. -/
def DualMod.valEquiv (K A : Type) [Field K] [Ring A] [Algebra K A] :
    DualMod K A ≃ₗ[K] (A →ₗ[K] K) where
  toFun d := d.val
  invFun φ := ⟨φ⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Module.Finite K A] : Module.Finite K (DualMod K A) :=
  Module.Finite.equiv (DualMod.valEquiv K A).symm

instance : Module A (DualMod K A) where
  smul a d := ⟨dualLAct K A a d.val⟩
  one_smul d := DualMod.ext (LinearMap.ext fun x => congrArg d.val (mul_one x))
  mul_smul a b d := DualMod.ext (LinearMap.ext fun x => congrArg d.val (mul_assoc x a b).symm)
  smul_zero a := DualMod.ext (map_zero _)
  smul_add a d₁ d₂ := DualMod.ext (map_add _ _ _)
  add_smul a b d := DualMod.ext (LinearMap.ext fun x => by
    change d.val (x * (a + b)) = d.val (x * a) + d.val (x * b)
    rw [mul_add, map_add])
  zero_smul d := DualMod.ext (LinearMap.ext fun x => by
    change d.val (x * 0) = 0
    rw [mul_zero, map_zero])

instance : Module Aᵐᵒᵖ (DualMod K A) where
  smul b d := ⟨dualRAct K A b.unop d.val⟩
  one_smul d := DualMod.ext (LinearMap.ext fun x => congrArg d.val (one_mul x))
  mul_smul b₁ b₂ d := DualMod.ext (LinearMap.ext fun x => by
    change d.val ((b₂.unop * b₁.unop) * x) = d.val (b₂.unop * (b₁.unop * x))
    rw [mul_assoc])
  smul_zero b := DualMod.ext (map_zero _)
  smul_add b d₁ d₂ := DualMod.ext (map_add _ _ _)
  add_smul b₁ b₂ d := DualMod.ext (LinearMap.ext fun x => by
    change d.val ((b₁.unop + b₂.unop) * x) = d.val (b₁.unop * x) + d.val (b₂.unop * x)
    rw [add_mul, map_add])
  zero_smul d := DualMod.ext (LinearMap.ext fun x => by
    change d.val (0 * x) = 0
    rw [zero_mul, map_zero])

instance : SMulCommClass A Aᵐᵒᵖ (DualMod K A) where
  smul_comm a b d := DualMod.ext (LinearMap.ext fun x => by
    change d.val (b.unop * (x * a)) = d.val ((b.unop * x) * a)
    rw [mul_assoc])

instance : SMulCommClass Aᵐᵒᵖ A (DualMod K A) := SMulCommClass.symm _ _ _

instance : IsScalarTower K A (DualMod K A) where
  smul_assoc r a d := DualMod.ext (LinearMap.ext fun x => by
    change d.val (x * (r • a)) = r • d.val (x * a)
    rw [mul_smul_comm, map_smul])

instance : IsScalarTower K Aᵐᵒᵖ (DualMod K A) where
  smul_assoc r b d := DualMod.ext (LinearMap.ext fun x => by
    change d.val ((r • b.unop) * x) = r • d.val (b.unop * x)
    rw [smul_mul_assoc, map_smul])

instance : SMulCommClass K A (DualMod K A) where
  smul_comm r a d := DualMod.ext (LinearMap.ext fun x => by
    change r • d.val (x * a) = r • d.val (x * a); rfl)

instance : SMulCommClass A K (DualMod K A) := SMulCommClass.symm _ _ _

instance : SMulCommClass K Aᵐᵒᵖ (DualMod K A) where
  smul_comm r b d := DualMod.ext (LinearMap.ext fun x => by
    change r • d.val (b.unop * x) = r • d.val (b.unop * x); rfl)

instance : SMulCommClass Aᵐᵒᵖ K (DualMod K A) := SMulCommClass.symm _ _ _

@[simp] lemma DualMod.smul_val (a : A) (d : DualMod K A) (x : A) :
    (a • d).val x = d.val (x * a) := rfl

@[simp] lemma DualMod.op_smul_val (b : A) (d : DualMod K A) (x : A) :
    (MulOpposite.op b • d).val x = d.val (b * x) := rfl

@[simp] lemma DualMod.ksmul_val (r : K) (d : DualMod K A) (x : A) :
    (r • d).val x = r * d.val x := rfl

@[simp] lemma DualMod.add_val (d₁ d₂ : DualMod K A) (x : A) :
    (d₁ + d₂).val x = d₁.val x + d₂.val x := rfl

@[simp] lemma DualMod.sub_val (d₁ d₂ : DualMod K A) (x : A) :
    (d₁ - d₂).val x = d₁.val x - d₂.val x := rfl

@[simp] lemma DualMod.zero_val (x : A) : (0 : DualMod K A).val x = 0 := rfl

@[simp] lemma DualMod.val_zero : (0 : DualMod K A).val = 0 := rfl

@[simp] lemma DualMod.val_add (d₁ d₂ : DualMod K A) : (d₁ + d₂).val = d₁.val + d₂.val := rfl

@[simp] lemma DualMod.val_sub (d₁ d₂ : DualMod K A) : (d₁ - d₂).val = d₁.val - d₂.val := rfl

/-- Adjunction `Hom_{A-}(M, D(A)) ≃_K Hom_K(M, K)`. -/
def dualModLAdj {M : Type*} [AddCommGroup M] [Module K M] [Module A M]
    [IsScalarTower K A M] : (M →ₗ[A] DualMod K A) ≃ₗ[K] (M →ₗ[K] K) where
  toFun f :=
    { toFun := fun m => (f m).val 1
      map_add' := fun m₁ m₂ => by simp
      map_smul' := fun r m => by
        change (f (r • m)).val 1 = r • (f m).val 1
        rw [← algebraMap_smul A r m, map_smul]
        change (f m).val (1 * algebraMap K A r) = r * (f m).val 1
        rw [one_mul, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] }
  invFun lam :=
    { toFun := fun m =>
        ⟨{ toFun := fun a => lam (a • m)
           map_add' := fun a₁ a₂ => by simp [add_smul]
           map_smul' := fun r a => by simp [smul_assoc] }⟩
      map_add' := fun m₁ m₂ => DualMod.ext (LinearMap.ext fun a => by simp [smul_add])
      map_smul' := fun b m => DualMod.ext (LinearMap.ext fun a => by
        change lam (a • (b • m)) = lam ((a * b) • m)
        rw [mul_smul]) }
  left_inv f := LinearMap.ext fun m => DualMod.ext (LinearMap.ext fun a => by
    change (f (a • m)).val 1 = (f m).val a
    rw [map_smul, DualMod.smul_val, one_mul])
  right_inv lam := LinearMap.ext fun m => by
    change lam ((1 : A) • m) = lam m
    rw [one_smul]
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

/-- Adjunction `Hom_{-A}(M, D(A)) ≃_K Hom_K(M, K)`. -/
def dualModRAdj {M : Type*} [AddCommGroup M] [Module K M] [Module Aᵐᵒᵖ M]
    [IsScalarTower K Aᵐᵒᵖ M] : (M →ₗ[Aᵐᵒᵖ] DualMod K A) ≃ₗ[K] (M →ₗ[K] K) where
  toFun f :=
    { toFun := fun m => (f m).val 1
      map_add' := fun m₁ m₂ => by simp
      map_smul' := fun r m => by
        change (f (r • m)).val 1 = r • (f m).val 1
        rw [← algebraMap_smul Aᵐᵒᵖ r m, map_smul]
        change (f m).val (algebraMap K A r * 1) = r * (f m).val 1
        rw [mul_one, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] }
  invFun lam :=
    { toFun := fun m =>
        ⟨{ toFun := fun b => lam (MulOpposite.op b • m)
           map_add' := fun b₁ b₂ => by
             change lam (MulOpposite.op (b₁ + b₂) • m) = _
             rw [MulOpposite.op_add, add_smul, map_add]
           map_smul' := fun r b => by
             change lam (MulOpposite.op (r • b) • m) = _
             have : MulOpposite.op (r • b) = r • MulOpposite.op b := rfl
             rw [this, smul_assoc, map_smul]; rfl }⟩
      map_add' := fun m₁ m₂ => DualMod.ext (LinearMap.ext fun b => by simp [smul_add])
      map_smul' := fun c m => DualMod.ext (LinearMap.ext fun b => by
        change lam (MulOpposite.op b • (c • m)) = lam (MulOpposite.op (c.unop * b) • m)
        rw [← mul_smul]
        have : MulOpposite.op b * c = MulOpposite.op (c.unop * b) := by
          cases c; rfl
        rw [this]) }
  left_inv f := LinearMap.ext fun m => DualMod.ext (LinearMap.ext fun b => by
    change (f (MulOpposite.op b • m)).val 1 = (f m).val b
    rw [map_smul, DualMod.op_smul_val, mul_one])
  right_inv lam := LinearMap.ext fun m => by
    change lam (MulOpposite.op (1 : A) • m) = lam m
    change lam ((1 : Aᵐᵒᵖ) • m) = lam m
    rw [one_smul]
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

/-- Extension of `K`-linear maps along any injective `K`-linear map over a field `K`. -/
lemma extend_k_linear {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W]
    (i : U →ₗ[K] V) (hi : Function.Injective i) (g : U →ₗ[K] W) :
    ∃ G : V →ₗ[K] W, G.comp i = g := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range i)
  let e : U ≃ₗ[K] LinearMap.range i := LinearEquiv.ofInjective i hi
  let p : V →ₗ[K] LinearMap.range i := Submodule.projectionOnto _ _ hC
  refine ⟨g.comp (e.symm.toLinearMap.comp p), LinearMap.ext fun u => ?_⟩
  have hp : p (i u) = e u :=
    Submodule.projectionOnto_apply_left hC ⟨i u, ⟨u, rfl⟩⟩
  simp [hp]

end DualModDef

section Section1Hereditary

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

/-- Injectivity for finite-dimensional left `A`-modules. -/
def IsLeftInj (K A E : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup E] [Module A E] : Prop :=
  ∀ {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module K U] [Module K V] [Module A U] [Module A V]
    [IsScalarTower K A U] [IsScalarTower K A V] [Module.Finite K V]
    (i : U →ₗ[A] V) (_ : Function.Injective i) (g : U →ₗ[A] E),
    ∃ G : V →ₗ[A] E, G.comp i = g

/-- Injectivity for finite-dimensional right `A`-modules. -/
def IsRightInj (K A E : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup E] [Module Aᵐᵒᵖ E] : Prop :=
  ∀ {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module K U] [Module K V] [Module Aᵐᵒᵖ U] [Module Aᵐᵒᵖ V]
    [IsScalarTower K Aᵐᵒᵖ U] [IsScalarTower K Aᵐᵒᵖ V] [Module.Finite K V]
    (i : U →ₗ[Aᵐᵒᵖ] V) (_ : Function.Injective i) (g : U →ₗ[Aᵐᵒᵖ] E),
    ∃ G : V →ₗ[Aᵐᵒᵖ] E, G.comp i = g

lemma isLeftInj_dualMod : IsLeftInj K A (DualMod K A) := by
  intro U V _ _ _ _ _ _ _ _ _ i hi g
  obtain ⟨Λ, hΛ⟩ := extend_k_linear (i.restrictScalars K) hi (dualModLAdj g)
  refine ⟨dualModLAdj.symm Λ, LinearMap.ext fun u => DualMod.ext (LinearMap.ext fun a => ?_)⟩
  change Λ (a • i u) = (g u).val a
  have h1 : a • i u = i (a • u) := (i.map_smul a u).symm
  rw [h1]
  have h2 := LinearMap.congr_fun hΛ (a • u)
  change Λ (i (a • u)) = (g (a • u)).val 1 at h2
  rw [h2, map_smul, DualMod.smul_val, one_mul]

lemma isRightInj_dualMod : IsRightInj K A (DualMod K A) := by
  intro U V _ _ _ _ _ _ _ _ _ i hi g
  obtain ⟨Λ, hΛ⟩ := extend_k_linear (i.restrictScalars K) hi (dualModRAdj g)
  refine ⟨dualModRAdj.symm Λ, LinearMap.ext fun u => DualMod.ext (LinearMap.ext fun b => ?_)⟩
  change Λ (MulOpposite.op b • i u) = (g u).val b
  have h1 : MulOpposite.op b • i u = i (MulOpposite.op b • u) :=
    (i.map_smul (MulOpposite.op b) u).symm
  rw [h1]
  have h2 := LinearMap.congr_fun hΛ (MulOpposite.op b • u)
  change Λ (i (MulOpposite.op b • u)) = (g (MulOpposite.op b • u)).val 1 at h2
  rw [h2, map_smul, DualMod.op_smul_val, mul_one]

lemma isLeftInj_pi_dualMod (m : ℕ) : IsLeftInj K A (Fin m → DualMod K A) := by
  intro U V _ _ _ _ _ _ _ _ _ i hi g
  have h : ∀ j : Fin m, ∃ G : V →ₗ[A] DualMod K A, G.comp i = (LinearMap.proj j).comp g :=
    fun j => isLeftInj_dualMod i hi ((LinearMap.proj j).comp g)
  choose G hG using h
  refine ⟨LinearMap.pi G, LinearMap.ext fun u => funext fun j => ?_⟩
  exact LinearMap.congr_fun (hG j) u

lemma isRightInj_pi_dualMod (m : ℕ) : IsRightInj K A (Fin m → DualMod K A) := by
  intro U V _ _ _ _ _ _ _ _ _ i hi g
  have h : ∀ j : Fin m, ∃ G : V →ₗ[Aᵐᵒᵖ] DualMod K A, G.comp i = (LinearMap.proj j).comp g :=
    fun j => isRightInj_dualMod i hi ((LinearMap.proj j).comp g)
  choose G hG using h
  refine ⟨LinearMap.pi G, LinearMap.ext fun u => funext fun j => ?_⟩
  exact LinearMap.congr_fun (hG j) u

/-- Left hereditary rings have all submodules of `Fin n → R` projective. -/
lemma projective_of_le_pi_fin {R : Type*} [Ring R] (hHer : IsLeftHereditary R) :
    ∀ (n : ℕ) (N : Submodule R (Fin n → R)), Module.Projective R N
  | 0, N => by
      have : Subsingleton N := ⟨fun x y => Subtype.ext (funext fun i => Fin.elim0 i)⟩
      exact Module.Projective.of_split (0 : N →ₗ[R] R) (0 : R →ₗ[R] N)
        (LinearMap.ext fun x => Subsingleton.elim _ _)
  | n + 1, N => by
      let π : (Fin (n + 1) → R) →ₗ[R] R := LinearMap.proj 0
      let ι : (Fin n → R) →ₗ[R] (Fin (n + 1) → R) :=
        { toFun := fun v => Fin.cons 0 v
          map_add' := fun v w => funext (Fin.cases (by simp) (fun i => by simp))
          map_smul' := fun r v => funext (Fin.cases (by simp) (fun i => by simp)) }
      let I : Ideal R := N.map π
      have : Module.Projective R I := hHer I
      let f : N →ₗ[R] I := (π.domRestrict N).codRestrict I (fun x => ⟨x.1, x.2, rfl⟩)
      have hf : Function.Surjective f := fun ⟨y, x, hx, hxy⟩ => ⟨⟨x, hx⟩, Subtype.ext hxy⟩
      obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
      let Ksub : Submodule R (Fin n → R) := N.comap ι
      have : Module.Projective R Ksub := projective_of_le_pi_fin hHer n Ksub
      let e : N ≃ₗ[R] Ksub × I :=
        { toFun := fun x =>
            (⟨fun i => (x - s (f x)).1 i.succ, by
              have h0 : (x - s (f x)).1 0 = 0 := by
                have hfs : f (s (f x)) = f x := LinearMap.congr_fun hs (f x)
                have hval : (s (f x)).1 0 = x.1 0 := congrArg Subtype.val hfs
                change x.1 0 - (s (f x)).1 0 = 0
                rw [hval, sub_self]
              have heq : ι (fun i => (x - s (f x)).1 i.succ) = (x - s (f x)).1 :=
                funext (Fin.cases h0.symm (fun i => rfl))
              change ι (fun i => (x - s (f x)).1 i.succ) ∈ N
              rw [heq]
              exact (x - s (f x)).2⟩, f x)
          invFun := fun p => ⟨ι p.1.1, p.1.2⟩ + s p.2
          left_inv := fun x => by
            apply Subtype.ext
            have h0 : (x - s (f x)).1 0 = 0 := by
              have hfs : f (s (f x)) = f x := LinearMap.congr_fun hs (f x)
              have hval : (s (f x)).1 0 = x.1 0 := congrArg Subtype.val hfs
              change x.1 0 - (s (f x)).1 0 = 0
              rw [hval, sub_self]
            have heq : ι (fun i => (x - s (f x)).1 i.succ) = (x - s (f x)).1 :=
              funext (Fin.cases h0.symm (fun i => rfl))
            change ι (fun i => (x - s (f x)).1 i.succ) + (s (f x)).1 = x.1
            rw [heq]
            exact sub_add_cancel x.1 (s (f x)).1
          right_inv := fun ⟨u, v⟩ => by
            have hfι : f ⟨ι u.1, u.2⟩ = 0 := Subtype.ext rfl
            have hfu : f (⟨ι u.1, u.2⟩ + s v) = v := by
              rw [map_add, hfι, zero_add]
              exact LinearMap.congr_fun hs v
            apply Prod.ext
            · apply Subtype.ext
              funext i
              change (⟨ι u.1, u.2⟩ + s v - s (f (⟨ι u.1, u.2⟩ + s v))).1 i.succ = u.1 i
              rw [hfu, add_sub_cancel_right]
              rfl
            · exact hfu
          map_add' := fun x y => by
            apply Prod.ext
            · apply Subtype.ext; funext i
              simp [map_add, sub_add_sub_comm]
            · exact map_add f x y
          map_smul' := fun r x => by
            apply Prod.ext
            · apply Subtype.ext; funext i
              simp [map_smul, ← mul_sub]
            · exact map_smul f r x }
      exact Module.Projective.of_equiv e.symm

/-- Every f.d. left `A`-module is a quotient of some `Fin k → A`. -/
lemma exists_surj_pi_fin_left {V : Type*} [AddCommGroup V] [Module K V] [Module A V]
    [IsScalarTower K A V] [Module.Finite K V] :
    ∃ (k : ℕ) (p : (Fin k → A) →ₗ[A] V), Function.Surjective p := by
  obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin (R := K) (M := V)
  refine ⟨k,
    { toFun := fun c => ∑ i : Fin k, c i • v i
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_smul] },
    ?_⟩
  intro x
  have hx : x ∈ Submodule.span K (Set.range v) := by rw [hv]; trivial
  have hxA : x ∈ Submodule.span A (Set.range v) := Submodule.span_subset_span K A _ hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hxA
  obtain ⟨c, rfl⟩ := hxA
  exact ⟨c, rfl⟩

/-- Every f.d. right `A`-module is a quotient of some `Fin k → A`. -/
lemma exists_surj_pi_fin_right {V : Type*} [AddCommGroup V] [Module K V] [Module Aᵐᵒᵖ V]
    [IsScalarTower K Aᵐᵒᵖ V] [Module.Finite K V] :
    ∃ (k : ℕ) (p : (Fin k → A) →ₗ[Aᵐᵒᵖ] V), Function.Surjective p := by
  obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin (R := K) (M := V)
  refine ⟨k,
    { toFun := fun c => ∑ i : Fin k, MulOpposite.op (c i) • v i
      map_add' := fun c₁ c₂ => by
        simp [MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : MulOpposite.op (a • c i) = a * MulOpposite.op (c i) := by
          cases a; rfl
        rw [this, mul_smul] },
    ?_⟩
  intro x
  have hx : x ∈ Submodule.span K (Set.range v) := by rw [hv]; trivial
  have hxA : x ∈ Submodule.span Aᵐᵒᵖ (Set.range v) := Submodule.span_subset_span K Aᵐᵒᵖ _ hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hxA
  obtain ⟨c, rfl⟩ := hxA
  refine ⟨fun i => (c i).unop, ?_⟩
  simp

/-- Quotients of `(DualMod K A)^m` are left-injective when `A` is left hereditary. -/
lemma isLeftInj_quot_pi_dualMod [Module.Finite K A] (hHer : IsLeftHereditary A) (m : ℕ)
    (W : Submodule A (Fin m → DualMod K A)) :
    IsLeftInj K A ((Fin m → DualMod K A) ⧸ W) := by
  intro U V _ _ _ _ _ _ _ _ _ i hi g
  obtain ⟨k, p, hp⟩ := exists_surj_pi_fin_left (K := K) (A := A) (V := V)
  let U' : Submodule A (Fin k → A) := (LinearMap.range i).comap p
  have : Module.Projective A U' := projective_of_le_pi_fin hHer k U'
  let e : U ≃ₗ[A] LinearMap.range i := LinearEquiv.ofInjective i hi
  let q : U' →ₗ[A] U := e.symm.toLinearMap.comp
    ((p.domRestrict U').codRestrict (LinearMap.range i) (fun x => x.2))
  obtain ⟨h, hh⟩ := Module.projective_lifting_property W.mkQ (g.comp q) (Submodule.mkQ_surjective W)
  obtain ⟨H, hH⟩ := isLeftInj_pi_dualMod m U'.subtype Subtype.val_injective h
  have hker : LinearMap.ker p ≤ LinearMap.ker (W.mkQ.comp H) := by
    intro x hx
    have hxU' : x ∈ U' := by
      change p x ∈ LinearMap.range i
      rw [LinearMap.mem_ker.mp hx]
      exact ⟨0, map_zero i⟩
    have hqx : q ⟨x, hxU'⟩ = 0 := by
      apply e.injective
      apply Subtype.ext
      change (e (e.symm ⟨p x, hxU'⟩)).1 = i 0
      rw [e.apply_symm_apply]
      change p x = i 0
      rw [LinearMap.mem_ker.mp hx, map_zero]
    rw [LinearMap.mem_ker]
    change W.mkQ (H (U'.subtype ⟨x, hxU'⟩)) = 0
    have h1 := LinearMap.congr_fun hH ⟨x, hxU'⟩
    change H (U'.subtype ⟨x, hxU'⟩) = h ⟨x, hxU'⟩ at h1
    rw [h1]
    have h2 := LinearMap.congr_fun hh ⟨x, hxU'⟩
    change W.mkQ (h ⟨x, hxU'⟩) = g (q ⟨x, hxU'⟩) at h2
    rw [h2, hqx, map_zero]
  let G : V →ₗ[A] ((Fin m → DualMod K A) ⧸ W) :=
    (Submodule.liftQ (LinearMap.ker p) (W.mkQ.comp H) hker).comp
      (LinearMap.quotKerEquivOfSurjective p hp).symm.toLinearMap
  refine ⟨G, LinearMap.ext fun u => ?_⟩
  obtain ⟨x, hx⟩ := hp (i u)
  have hxU' : x ∈ U' := ⟨u, hx.symm⟩
  have hqx : q ⟨x, hxU'⟩ = u := by
    apply e.injective; apply Subtype.ext
    change (e (e.symm ⟨p x, hxU'⟩)).1 = i u
    rw [e.apply_symm_apply]; exact hx
  have hGx : G (p x) = W.mkQ (H x) := by
    change Submodule.liftQ (LinearMap.ker p) (W.mkQ.comp H) hker
      ((LinearMap.quotKerEquivOfSurjective p hp).symm (p x)) = _
    have : (LinearMap.quotKerEquivOfSurjective p hp).symm (p x) = (LinearMap.ker p).mkQ x := by
      apply (LinearMap.quotKerEquivOfSurjective p hp).injective
      simp
    rw [this]
    rfl
  change G (i u) = g u
  rw [← hx, hGx]
  have h1 := LinearMap.congr_fun hH ⟨x, hxU'⟩
  change H x = h ⟨x, hxU'⟩ at h1
  rw [h1]
  have h2 := LinearMap.congr_fun hh ⟨x, hxU'⟩
  change W.mkQ (h ⟨x, hxU'⟩) = g (q ⟨x, hxU'⟩) at h2
  rw [h2, hqx]

/-- `K`-dual left `A`-module of a right `A`-module `X`. -/
structure KDualL (K A X : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module K X] [Module Aᵐᵒᵖ X] where
  val : X →ₗ[K] K

lemma KDualL.ext {X : Type} [AddCommGroup X] [Module K X] [Module Aᵐᵒᵖ X]
    {f g : KDualL K A X} (h : f.val = g.val) : f = g := by
  cases f; cases g; cases h; rfl

section KDualLInst
variable {X : Type} [AddCommGroup X] [Module K X] [Module Aᵐᵒᵖ X] [IsScalarTower K Aᵐᵒᵖ X]

instance : AddCommGroup (KDualL K A X) where
  add f g := ⟨f.val + g.val⟩
  zero := ⟨0⟩
  neg f := ⟨-f.val⟩
  sub f g := ⟨f.val - g.val⟩
  nsmul n f := ⟨n • f.val⟩
  zsmul z f := ⟨z • f.val⟩
  add_assoc a b c := KDualL.ext (add_assoc _ _ _)
  zero_add a := KDualL.ext (zero_add _)
  add_zero a := KDualL.ext (add_zero _)
  add_comm a b := KDualL.ext (add_comm _ _)
  neg_add_cancel a := KDualL.ext (neg_add_cancel _)
  sub_eq_add_neg a b := KDualL.ext (sub_eq_add_neg _ _)
  nsmul_zero a := KDualL.ext (zero_nsmul _)
  nsmul_succ n a := KDualL.ext (succ_nsmul _ _)
  zsmul_zero' a := KDualL.ext (zero_zsmul _)
  zsmul_succ' n a := KDualL.ext (by
    change (Int.ofNat n.succ) • a.val = (Int.ofNat n) • a.val + a.val
    simp [add_smul, add_comm])
  zsmul_neg' n a := KDualL.ext (by
    change (Int.negSucc n) • a.val = -((Int.ofNat n.succ) • a.val)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])

instance : Module K (KDualL K A X) where
  smul r f := ⟨r • f.val⟩
  one_smul f := KDualL.ext (one_smul K f.val)
  mul_smul r s f := KDualL.ext (mul_smul r s f.val)
  smul_zero r := KDualL.ext (smul_zero r)
  smul_add r f g := KDualL.ext (smul_add r f.val g.val)
  add_smul r s f := KDualL.ext (add_smul r s f.val)
  zero_smul f := KDualL.ext (zero_smul K f.val)

def KDualL.valEquiv (K A X : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module K X] [Module Aᵐᵒᵖ X] [IsScalarTower K Aᵐᵒᵖ X] :
    KDualL K A X ≃ₗ[K] (X →ₗ[K] K) where
  toFun f := f.val
  invFun φ := ⟨φ⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Module.Finite K X] : Module.Finite K (KDualL K A X) :=
  Module.Finite.equiv (KDualL.valEquiv K A X).symm

instance : Module A (KDualL K A X) where
  smul a f :=
    ⟨{ toFun := fun x => f.val (MulOpposite.op a • x)
       map_add' := fun x y => by rw [smul_add, map_add]
       map_smul' := fun r x => by
         have h1 : MulOpposite.op a • (r • x) = r • (MulOpposite.op a • x) := by
           rw [← algebraMap_smul Aᵐᵒᵖ r x, ← algebraMap_smul Aᵐᵒᵖ r,
             ← mul_smul, ← mul_smul, Algebra.commutes]
         rw [h1, map_smul]; rfl }⟩
  one_smul f := KDualL.ext (LinearMap.ext fun x => by
    change f.val ((1 : Aᵐᵒᵖ) • x) = f.val x; rw [one_smul])
  mul_smul a b f := KDualL.ext (LinearMap.ext fun x => by
    change f.val (MulOpposite.op (a * b) • x) = f.val (MulOpposite.op b • (MulOpposite.op a • x))
    rw [MulOpposite.op_mul, mul_smul])
  smul_zero a := KDualL.ext (LinearMap.ext fun _ => rfl)
  smul_add a f g := KDualL.ext (LinearMap.ext fun _ => rfl)
  add_smul a b f := KDualL.ext (LinearMap.ext fun x => by
    change f.val (MulOpposite.op (a + b) • x) = _
    rw [MulOpposite.op_add, add_smul, map_add]; rfl)
  zero_smul f := KDualL.ext (LinearMap.ext fun x => by
    change f.val ((0 : Aᵐᵒᵖ) • x) = 0; rw [zero_smul, map_zero])

instance : IsScalarTower K A (KDualL K A X) where
  smul_assoc r a f := KDualL.ext (LinearMap.ext fun x => by
    change f.val (MulOpposite.op (r • a) • x) = r • f.val (MulOpposite.op a • x)
    have : MulOpposite.op (r • a) = r • MulOpposite.op a := rfl
    rw [this, smul_assoc, map_smul])

/-- Functoriality of `KDualL`. -/
def KDualL.map {Y : Type} [AddCommGroup Y] [Module K Y] [Module Aᵐᵒᵖ Y]
    [IsScalarTower K Aᵐᵒᵖ Y] (φ : X →ₗ[Aᵐᵒᵖ] Y) : KDualL K A Y →ₗ[A] KDualL K A X where
  toFun f := ⟨f.val.comp (φ.restrictScalars K)⟩
  map_add' _ _ := KDualL.ext (LinearMap.ext fun _ => rfl)
  map_smul' a f := KDualL.ext (LinearMap.ext fun x => by
    change f.val (MulOpposite.op a • φ x) = f.val (φ (MulOpposite.op a • x))
    rw [φ.map_smul])

end KDualLInst

/-- `KDualL K A (Fin n → A) ≃ₗ[A] (Fin n → DualMod K A)`. -/
def kDualLPiEquiv (n : ℕ) : KDualL K A (Fin n → A) ≃ₗ[A] (Fin n → DualMod K A) where
  toFun f i :=
    ⟨{ toFun := fun a => f.val (Pi.single i a)
       map_add' := fun a b => by rw [Pi.single_add, map_add]
       map_smul' := fun r a => by rw [Pi.single_smul, map_smul]; rfl }⟩
  invFun v :=
    ⟨{ toFun := fun c => ∑ i : Fin n, (v i).val (c i)
       map_add' := fun c₁ c₂ => by simp [Finset.sum_add_distrib]
       map_smul' := fun r c => by simp [Finset.mul_sum] }⟩
  left_inv f := KDualL.ext (LinearMap.ext fun c => by
    change ∑ i : Fin n, f.val (Pi.single i (c i)) = f.val c
    rw [← map_sum, Finset.univ_sum_single c])
  right_inv v := funext fun i => DualMod.ext (LinearMap.ext fun a => by
    change ∑ j : Fin n, (v j).val (Pi.single (M := fun _ : Fin n => A) i a j) = (v i).val a
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim)
  map_add' _ _ := funext fun _ => DualMod.ext (LinearMap.ext fun _ => rfl)
  map_smul' a f := funext fun i => DualMod.ext (LinearMap.ext fun x => by
    change f.val (MulOpposite.op a • Pi.single i x) = f.val (Pi.single i (x * a))
    congr 1; funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji])

/-- `Fin m → A` is projective as a right `A`-module (isomorphic to `Fin m → Aᵐᵒᵖ`). -/
lemma projective_pi_fin_right (m : ℕ) : Module.Projective Aᵐᵒᵖ (Fin m → A) := by
  let e : (Fin m → A) ≃ₗ[Aᵐᵒᵖ] (Fin m → Aᵐᵒᵖ) :=
    { toFun := fun v i => MulOpposite.op (v i)
      invFun := fun v i => (v i).unop
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => funext fun _ => MulOpposite.op_add _ _
      map_smul' := fun b v => funext fun i => by
        change MulOpposite.op (v i * b.unop) = b * MulOpposite.op (v i)
        cases b; rfl }
  exact Module.Projective.of_equiv e.symm

/-- Left hereditary finite-dim `K`-algebra `A` is also right hereditary (all submodules of
`Fin n → A` over `Aᵐᵒᵖ` are projective). -/
lemma projective_of_le_pi_fin_right [Module.Finite K A] (hHer : IsLeftHereditary A)
    (n : ℕ) (J : Submodule Aᵐᵒᵖ (Fin n → A)) : Module.Projective Aᵐᵒᵖ J := by
  have : Module.Finite K J := Module.Finite.of_injective (J.subtype.restrictScalars K)
    Subtype.val_injective
  let ψ : (Fin n → DualMod K A) →ₗ[A] KDualL K A J :=
    (KDualL.map J.subtype).comp (kDualLPiEquiv n).symm.toLinearMap
  have hsurj : Function.Surjective ψ := by
    intro f
    obtain ⟨G, hG⟩ := extend_k_linear (J.subtype.restrictScalars K) Subtype.val_injective f.val
    refine ⟨kDualLPiEquiv n ⟨G⟩, ?_⟩
    change KDualL.map J.subtype ((kDualLPiEquiv n).symm (kDualLPiEquiv n ⟨G⟩)) = f
    rw [(kDualLPiEquiv n).symm_apply_apply]
    exact KDualL.ext hG
  let qEquiv : ((Fin n → DualMod K A) ⧸ LinearMap.ker ψ) ≃ₗ[A] KDualL K A J :=
    LinearMap.quotKerEquivOfSurjective ψ hsurj
  have hInjJ : IsLeftInj K A (KDualL K A J) := by
    intro U V _ _ _ _ _ _ _ _ _ i hi g
    obtain ⟨G, hG⟩ := isLeftInj_quot_pi_dualMod hHer n _ i hi (qEquiv.symm.toLinearMap.comp g)
    refine ⟨qEquiv.toLinearMap.comp G, LinearMap.ext fun u => ?_⟩
    have := LinearMap.congr_fun hG u
    change G (i u) = qEquiv.symm (g u) at this
    change qEquiv (G (i u)) = g u
    rw [this, qEquiv.apply_symm_apply]
  obtain ⟨m, p, hp⟩ := exists_surj_pi_fin_right (K := K) (A := A) (V := J)
  have hDp_inj : Function.Injective (KDualL.map (K := K) p) := by
    intro f₁ f₂ h
    apply KDualL.ext; apply LinearMap.ext; intro x
    obtain ⟨c, rfl⟩ := hp x
    exact LinearMap.congr_fun (congrArg KDualL.val h) c
  obtain ⟨r, hr⟩ := hInjJ (KDualL.map (K := K) p) hDp_inj LinearMap.id
  let evF := Module.evalEquiv K (Fin m → A)
  let evJ := Module.evalEquiv K J
  have hr_ksmul : ∀ (k : K) (f : KDualL K A (Fin m → A)), r (k • f) = k • r f := fun k f => by
    rw [← algebraMap_smul A k f, map_smul, algebraMap_smul]
  let sDual (x : J) : ((Fin m → A) →ₗ[K] K) →ₗ[K] K :=
    { toFun := fun φ => (r ⟨φ⟩).val x
      map_add' := fun φ₁ φ₂ => by
        have := map_add r ⟨φ₁⟩ ⟨φ₂⟩; exact LinearMap.congr_fun (congrArg KDualL.val this) x
      map_smul' := fun k φ => by
        have := hr_ksmul k ⟨φ⟩; exact LinearMap.congr_fun (congrArg KDualL.val this) x }
  let s : J →ₗ[Aᵐᵒᵖ] (Fin m → A) :=
    { toFun := fun x => evF.symm (sDual x)
      map_add' := fun x y => by
        apply evF.injective; rw [evF.apply_symm_apply, map_add, evF.apply_symm_apply,
          evF.apply_symm_apply]
        apply LinearMap.ext; intro φ; exact map_add (r ⟨φ⟩).val x y
      map_smul' := fun b x => by
        apply evF.injective; rw [evF.apply_symm_apply]
        apply LinearMap.ext; intro φ
        change (r ⟨φ⟩).val (b • x) = φ (b • evF.symm (sDual x))
        have hrb : r (b.unop • (⟨φ⟩ : KDualL K A (Fin m → A))) = b.unop • r ⟨φ⟩ := map_smul r _ _
        have h1 : (b.unop • r ⟨φ⟩).val x = (r ⟨φ⟩).val (b • x) := by cases b; rfl
        rw [← h1, ← hrb]
        let ψ : (Fin m → A) →ₗ[K] K := (b.unop • (⟨φ⟩ : KDualL K A (Fin m → A))).val
        have h2 : evF (evF.symm (sDual x)) ψ = (r ⟨ψ⟩).val x := by
          rw [evF.apply_symm_apply]; rfl
        rw [← h2]
        cases b; rfl }
  have hps : p.comp s = LinearMap.id := by
    apply LinearMap.ext; intro x
    apply evJ.injective; apply LinearMap.ext; intro ψ
    change ψ (p (s x)) = ψ x
    let φ : (Fin m → A) →ₗ[K] K := ψ.comp (p.restrictScalars K)
    have h1 : evF (s x) φ = (r ⟨φ⟩).val x := by
      change evF (evF.symm (sDual x)) φ = _; rw [evF.apply_symm_apply]; rfl
    change evF (s x) φ = ψ x
    rw [h1]
    have h2 : r (KDualL.map (K := K) p ⟨ψ⟩) = ⟨ψ⟩ := LinearMap.congr_fun hr ⟨ψ⟩
    exact LinearMap.congr_fun (congrArg KDualL.val h2) x
  have : Module.Projective Aᵐᵒᵖ (Fin m → A) := projective_pi_fin_right m
  exact Module.Projective.of_split s p hps

/-- Quotients of `(DualMod K A)^m` are right-injective when `A` is left hereditary. -/
lemma isRightInj_quot_pi_dualMod [Module.Finite K A] (hHer : IsLeftHereditary A) (m : ℕ)
    (W : Submodule Aᵐᵒᵖ (Fin m → DualMod K A)) :
    IsRightInj K A ((Fin m → DualMod K A) ⧸ W) := by
  intro U V _ _ _ _ _ _ _ _ _ i hi g
  obtain ⟨k, p, hp⟩ := exists_surj_pi_fin_right (K := K) (A := A) (V := V)
  let U' : Submodule Aᵐᵒᵖ (Fin k → A) := (LinearMap.range i).comap p
  have : Module.Projective Aᵐᵒᵖ U' := projective_of_le_pi_fin_right (K := K) hHer k U'
  let e : U ≃ₗ[Aᵐᵒᵖ] LinearMap.range i := LinearEquiv.ofInjective i hi
  let q : U' →ₗ[Aᵐᵒᵖ] U := e.symm.toLinearMap.comp
    ((p.domRestrict U').codRestrict (LinearMap.range i) (fun x => x.2))
  obtain ⟨h, hh⟩ := Module.projective_lifting_property W.mkQ (g.comp q) (Submodule.mkQ_surjective W)
  obtain ⟨H, hH⟩ := isRightInj_pi_dualMod m U'.subtype Subtype.val_injective h
  have hker : LinearMap.ker p ≤ LinearMap.ker (W.mkQ.comp H) := by
    intro x hx
    have hxU' : x ∈ U' := by
      change p x ∈ LinearMap.range i
      rw [LinearMap.mem_ker.mp hx]
      exact ⟨0, map_zero i⟩
    have hqx : q ⟨x, hxU'⟩ = 0 := by
      apply e.injective; apply Subtype.ext
      change (e (e.symm ⟨p x, hxU'⟩)).1 = i 0
      rw [e.apply_symm_apply]
      change p x = i 0; rw [LinearMap.mem_ker.mp hx, map_zero]
    rw [LinearMap.mem_ker]
    change W.mkQ (H (U'.subtype ⟨x, hxU'⟩)) = 0
    have h1 := LinearMap.congr_fun hH ⟨x, hxU'⟩
    change H (U'.subtype ⟨x, hxU'⟩) = h ⟨x, hxU'⟩ at h1
    rw [h1]
    have h2 := LinearMap.congr_fun hh ⟨x, hxU'⟩
    change W.mkQ (h ⟨x, hxU'⟩) = g (q ⟨x, hxU'⟩) at h2
    rw [h2, hqx, map_zero]
  let G : V →ₗ[Aᵐᵒᵖ] ((Fin m → DualMod K A) ⧸ W) :=
    (Submodule.liftQ (LinearMap.ker p) (W.mkQ.comp H) hker).comp
      (LinearMap.quotKerEquivOfSurjective p hp).symm.toLinearMap
  refine ⟨G, LinearMap.ext fun u => ?_⟩
  obtain ⟨x, hx⟩ := hp (i u)
  have hxU' : x ∈ U' := ⟨u, hx.symm⟩
  have hqx : q ⟨x, hxU'⟩ = u := by
    apply e.injective; apply Subtype.ext
    change (e (e.symm ⟨p x, hxU'⟩)).1 = i u
    rw [e.apply_symm_apply]; exact hx
  have hGx : G (p x) = W.mkQ (H x) := by
    change Submodule.liftQ (LinearMap.ker p) (W.mkQ.comp H) hker
      ((LinearMap.quotKerEquivOfSurjective p hp).symm (p x)) = _
    have : (LinearMap.quotKerEquivOfSurjective p hp).symm (p x) = (LinearMap.ker p).mkQ x := by
      apply (LinearMap.quotKerEquivOfSurjective p hp).injective; simp
    rw [this]; rfl
  change G (i u) = g u
  rw [← hx, hGx]
  have h1 := LinearMap.congr_fun hH ⟨x, hxU'⟩
  change H x = h ⟨x, hxU'⟩ at h1
  rw [h1]
  have h2 := LinearMap.congr_fun hh ⟨x, hxU'⟩
  change W.mkQ (h ⟨x, hxU'⟩) = g (q ⟨x, hxU'⟩) at h2
  rw [h2, hqx]

end Section1Hereditary

section Section2Resolution

variable (K A : Type) [Field K] [Ring A] [Algebra K A]

/-- Free left `A`-module `P0 = A ⊗_K D(A)`. -/
abbrev ResP0 := A ⊗[K] DualMod K A

/-- Right `A`-action on `ResP0 K A`: `op c • (b ⊗ d) = b ⊗ (op c • d)`. -/
def resP0RAct {K A : Type} [Field K] [Ring A] [Algebra K A] (c : A) :
    ResP0 K A →ₗ[A] ResP0 K A :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id
    { toFun := fun d => MulOpposite.op c • d
      map_add' := fun _ _ => smul_add _ _ _
      map_smul' := fun r d => by
        change MulOpposite.op c • (r • d) = r • (MulOpposite.op c • d)
        exact smul_comm _ _ _ }

/-- Surjective `A`-linear multiplication map `ε : A ⊗_K D(A) → D(A)`. -/
def resEps : ResP0 K A →ₗ[A] DualMod K A :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a =>
        { toFun := fun d => a • d
          map_add' := fun _ _ => smul_add _ _ _
          map_smul' := fun r d => smul_comm a r d }
      map_add' := fun a₁ a₂ => LinearMap.ext fun d => add_smul a₁ a₂ d
      map_smul' := fun a₁ a₂ => LinearMap.ext fun d => mul_smul a₁ a₂ d }

@[simp] lemma resEps_tmul (a : A) (d : DualMod K A) :
    resEps K A (a ⊗ₜ[K] d) = a • d := rfl

lemma resEps_surjective : Function.Surjective (resEps K A) :=
  fun d => ⟨1 ⊗ₜ[K] d, by simp⟩

lemma resEps_resP0RAct (c : A) (x : ResP0 K A) :
    resEps K A (resP0RAct c x) = MulOpposite.op c • resEps K A x := by
  refine TensorProduct.induction_on x (by simp) (fun a d => ?_) (fun x y hx hy => by
    simp [hx, hy, smul_add])
  change resEps K A (a ⊗ₜ[K] (MulOpposite.op c • d)) = MulOpposite.op c • (a • d)
  rw [resEps_tmul, smul_comm]

/-- Syzygy `P1 = ker ε ⊆ P0`. -/
abbrev ResP1 := LinearMap.ker (resEps K A)

/-- Right `A`-action on `ResP1 K A`. -/
def resP1RAct {K A : Type} [Field K] [Ring A] [Algebra K A] (c : A) :
    ResP1 K A →ₗ[A] ResP1 K A :=
  (resP0RAct c).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [resEps_resP0RAct, hx, smul_zero]

/-- Auxiliary bilinear map `(b, d) ↦ 1 ⊗ (b • d)` for `resDelta1`. -/
def resDelta1Bilin : A →ₗ[K] DualMod K A →ₗ[K] ResP0 K A where
  toFun b :=
    { toFun := fun d => (1 : A) ⊗ₜ[K] (b • d)
      map_add' := fun d₁ d₂ => by rw [smul_add, TensorProduct.tmul_add]
      map_smul' := fun r d => by rw [smul_comm b r d, TensorProduct.tmul_smul]; rfl }
  map_add' b₁ b₂ := LinearMap.ext fun d => by
    change (1 : A) ⊗ₜ[K] ((b₁ + b₂) • d) = (1 : A) ⊗ₜ[K] (b₁ • d) + (1 : A) ⊗ₜ[K] (b₂ • d)
    rw [add_smul, TensorProduct.tmul_add]
  map_smul' r b := LinearMap.ext fun d => by
    change (1 : A) ⊗ₜ[K] ((r • b) • d) = r • ((1 : A) ⊗ₜ[K] (b • d))
    rw [smul_assoc, TensorProduct.tmul_smul]

/-- `K`-linear retraction `δ1 : A ⊗_K D(A) → P1`, `b ⊗ d ↦ b ⊗ d - 1 ⊗ (b • d)`. -/
def resDelta1 : ResP0 K A →ₗ[K] ResP1 K A where
  toFun x :=
    ⟨x - TensorProduct.lift (resDelta1Bilin K A) x, by
      rw [LinearMap.mem_ker]
      refine TensorProduct.induction_on x (by simp) (fun b d => ?_) (fun y₁ y₂ h₁ h₂ => by
        rw [map_add, ← sub_add_sub_comm, map_add, h₁, h₂, add_zero])
      rw [TensorProduct.lift.tmul]
      change resEps K A (b ⊗ₜ[K] d - (1 : A) ⊗ₜ[K] (b • d)) = 0
      rw [map_sub, resEps_tmul, resEps_tmul, one_smul, sub_self]⟩
  map_add' x y := Subtype.ext (by
    change (x + y) - TensorProduct.lift (resDelta1Bilin K A) (x + y) =
      (x - TensorProduct.lift (resDelta1Bilin K A) x) +
      (y - TensorProduct.lift (resDelta1Bilin K A) y)
    rw [map_add]; abel)
  map_smul' r x := Subtype.ext (by
    change r • x - TensorProduct.lift (resDelta1Bilin K A) (r • x) =
      r • (x - TensorProduct.lift (resDelta1Bilin K A) x)
    rw [map_smul, (smul_sub r x _).symm])

@[simp] lemma resDelta1_tmul_val (b : A) (d : DualMod K A) :
    (resDelta1 K A (b ⊗ₜ[K] d)).1 = b ⊗ₜ[K] d - (1 : A) ⊗ₜ[K] (b • d) := by
  change b ⊗ₜ[K] d - TensorProduct.lift (resDelta1Bilin K A) (b ⊗ₜ[K] d) = _
  rw [TensorProduct.lift.tmul]; rfl

lemma resDelta1_of_mem (x : ResP1 K A) : resDelta1 K A x.1 = x := by
  apply Subtype.ext
  have hsub : ∀ y : ResP0 K A, (resDelta1 K A y).1 = y - (1 : A) ⊗ₜ[K] resEps K A y := by
    intro y
    refine TensorProduct.induction_on y (by simp) (fun b d => by
      rw [resDelta1_tmul_val, resEps_tmul]) (fun y₁ y₂ h₁ h₂ => by
      rw [map_add, Submodule.coe_add, h₁, h₂, map_add, TensorProduct.tmul_add]
      abel)
  rw [hsub x.1, LinearMap.mem_ker.mp x.2, TensorProduct.tmul_zero, sub_zero]

/-- `Q0 = Hom_{A-}(P0, A)`. -/
abbrev ResQ0 := ResP0 K A →ₗ[A] A

/-- `Q1 = Hom_{A-}(P1, A)`. -/
abbrev ResQ1 := ResP1 K A →ₗ[A] A

/-- Restriction map `ι^* : Q0 → Q1` (right `A`-linear). -/
def resIotaStar : ResQ0 K A →ₗ[Aᵐᵒᵖ] ResQ1 K A where
  toFun F := F.comp (ResP1 K A).subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `K0 = im(ι^*) ⊆ Q1`. -/
abbrev ResK0 := LinearMap.range (resIotaStar K A)

/-- `M' = Q1 / K0`. -/
abbrev ResM' := ResQ1 K A ⧸ ResK0 K A

/-- Left `A`-action on `Q1`: `(a • h)(x) = h(op a • x)`. -/
def resQ1LAct {K A : Type} [Field K] [Ring A] [Algebra K A] (a : A) :
    ResQ1 K A →ₗ[Aᵐᵒᵖ] ResQ1 K A where
  toFun h := h.comp (resP1RAct a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Left `A`-action on `Q0`: `(a • F)(x) = F(op a • x)`. -/
def resQ0LAct {K A : Type} [Field K] [Ring A] [Algebra K A] (a : A) :
    ResQ0 K A →ₗ[Aᵐᵒᵖ] ResQ0 K A where
  toFun F := F.comp (resP0RAct a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Left `A`-action on `M' = Q1 / K0`. -/
def resM'LAct {K A : Type} [Field K] [Ring A] [Algebra K A] (a : A) :
    ResM' K A →ₗ[Aᵐᵒᵖ] ResM' K A :=
  Submodule.mapQ (ResK0 K A) (ResK0 K A) (resQ1LAct a) fun _ ⟨F, hF⟩ =>
    ⟨resQ0LAct a F, by rw [← hF]; rfl⟩

/-- `K`-linear equivalence `A ⊗_K (A →ₗ[K] K) ≃ₗ[K] ResP0 K A`. -/
def barToResP0 : (A ⊗[K] (A →ₗ[K] K)) ≃ₗ[K] ResP0 K A :=
  TensorProduct.congr (LinearEquiv.refl K A) (DualMod.valEquiv K A).symm

/-- `K`-linear isomorphism `Q1 ≃ₗ[K] ker(barD1 K A)`. -/
def resQ1EquivKerD1 : ResQ1 K A ≃ₗ[K] LinearMap.ker (barD1 K A) where
  toFun h :=
    ⟨((h.restrictScalars K).comp (resDelta1 K A)).comp (barToResP0 K A).toLinearMap, by
      rw [LinearMap.mem_ker]
      refine TensorProduct.ext_threefold fun a b φ => ?_
      change a * h (resDelta1 K A (b ⊗ₜ[K] ⟨φ⟩)) -
          h (resDelta1 K A ((a * b) ⊗ₜ[K] ⟨φ⟩)) +
          h (resDelta1 K A (a ⊗ₜ[K] ⟨dualLAct K A b φ⟩)) = 0
      rw [← smul_eq_mul, ← h.map_smul, ← map_sub, ← map_add]
      have h0 : a • resDelta1 K A (b ⊗ₜ[K] ⟨φ⟩) -
          resDelta1 K A ((a * b) ⊗ₜ[K] ⟨φ⟩) +
          resDelta1 K A (a ⊗ₜ[K] ⟨dualLAct K A b φ⟩) = 0 := by
        apply Subtype.ext
        simp only [Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul, resDelta1_tmul_val]
        change a • (b ⊗ₜ[K] (⟨φ⟩ : DualMod K A) - (1 : A) ⊗ₜ[K] (b • ⟨φ⟩)) -
            ((a * b) ⊗ₜ[K] ⟨φ⟩ - (1 : A) ⊗ₜ[K] ((a * b) • ⟨φ⟩)) +
            (a ⊗ₜ[K] (b • ⟨φ⟩) - (1 : A) ⊗ₜ[K] (a • (b • ⟨φ⟩))) = 0
        rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul,
          smul_eq_mul, mul_one, mul_smul]
        abel
      rw [h0, map_zero]⟩
  invFun g :=
    { toFun := fun x => g.1 ((barToResP0 K A).symm x.1)
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun a x => by
        have hker := LinearMap.mem_ker.mp g.2
        have haux : ∀ y : ResP0 K A,
            a * g.1 ((barToResP0 K A).symm y) - g.1 ((barToResP0 K A).symm (a • y)) +
              g.1 (a ⊗ₜ[K] (resEps K A y).val) = 0 := by
          intro y
          refine TensorProduct.induction_on y (by simp) (fun b d => ?_) (fun y₁ y₂ h₁ h₂ => by
            simp only [smul_add, map_add, mul_add, DualMod.val_add, TensorProduct.tmul_add]
            have hsum := congrArg₂ (· + ·) h₁ h₂
            rw [add_zero] at hsum
            rw [← hsum]
            abel)
          have h3 := LinearMap.congr_fun hker ((a ⊗ₜ[K] b) ⊗ₜ[K] d.val)
          exact h3
        have hx0 := haux x.1
        rw [LinearMap.mem_ker.mp x.2, DualMod.val_zero, TensorProduct.tmul_zero, map_zero,
          add_zero, sub_eq_zero] at hx0
        exact hx0.symm }
  left_inv h := LinearMap.ext fun x => by
    change h (resDelta1 K A ((barToResP0 K A) ((barToResP0 K A).symm x.1))) = h x
    rw [(barToResP0 K A).apply_symm_apply, resDelta1_of_mem]
  right_inv g := Subtype.ext (TensorProduct.ext' fun b φ => by
    have hker := LinearMap.mem_ker.mp g.2
    have h11 := LinearMap.congr_fun hker (((1 : A) ⊗ₜ[K] (1 : A)) ⊗ₜ[K] dualLAct K A b φ)
    change (1 : A) * g.1 ((1 : A) ⊗ₜ[K] dualLAct K A b φ) -
        g.1 (((1 : A) * 1) ⊗ₜ[K] dualLAct K A b φ) +
        g.1 ((1 : A) ⊗ₜ[K] dualLAct K A 1 (dualLAct K A b φ)) = 0 at h11
    have h1act : dualLAct K A 1 (dualLAct K A b φ) = dualLAct K A b φ :=
      LinearMap.ext fun z => congrArg (dualLAct K A b φ) (mul_one z)
    rw [one_mul, one_mul, sub_self, zero_add, h1act] at h11
    change g.1 ((barToResP0 K A).symm (resDelta1 K A (b ⊗ₜ[K] ⟨φ⟩)).1) = g.1 (b ⊗ₜ[K] φ)
    rw [resDelta1_tmul_val, map_sub, map_sub]
    change g.1 (b ⊗ₜ[K] φ) - g.1 ((1 : A) ⊗ₜ[K] dualLAct K A b φ) = g.1 (b ⊗ₜ[K] φ)
    rw [h11, sub_zero])
  map_add' _ _ := Subtype.ext (TensorProduct.ext' fun _ _ => rfl)
  map_smul' _ _ := Subtype.ext (TensorProduct.ext' fun _ _ => rfl)

lemma resQ1EquivKerD1_mem_range (h : ResQ1 K A) :
    (resQ1EquivKerD1 K A h).1 ∈ LinearMap.range (barD0 K A) ↔ h ∈ ResK0 K A := by
  constructor
  · rintro ⟨f, hf⟩
    let F : ResQ0 K A :=
      TensorProduct.AlgebraTensorModule.lift
        { toFun := fun a =>
            { toFun := fun d => a * f d.val
              map_add' := fun d₁ d₂ => by rw [DualMod.val_add, map_add, mul_add]
              map_smul' := fun r d => by
                change a * f (r • d.val) = r • (a * f d.val)
                rw [map_smul, mul_smul_comm] }
          map_add' := fun a₁ a₂ => LinearMap.ext fun d => add_mul a₁ a₂ (f d.val)
          map_smul' := fun a₁ a₂ => LinearMap.ext fun d => mul_assoc a₁ a₂ (f d.val) }
    refine ⟨F, LinearMap.ext fun x => ?_⟩
    have hx := resDelta1_of_mem K A x
    have haux : ∀ y : ResP0 K A,
        F (resDelta1 K A y).1 = barD0 K A f ((barToResP0 K A).symm y) := by
      intro y
      refine TensorProduct.induction_on y (by simp) (fun b d => ?_) (fun y₁ y₂ h₁ h₂ => by
        simp [map_add, h₁, h₂])
      rw [resDelta1_tmul_val]
      change F (b ⊗ₜ[K] d - (1 : A) ⊗ₜ[K] (b • d)) = b * f d.val - f (dualLAct K A b d.val)
      rw [map_sub]
      change b * f d.val - 1 * f (dualLAct K A b d.val) = _
      rw [one_mul]
    have h1 : F x.1 = F (resDelta1 K A x.1).1 := by rw [hx]
    change F x.1 = h x
    rw [h1, haux x.1, hf]
    exact LinearMap.congr_fun ((resQ1EquivKerD1 K A).left_inv h) x
  · rintro ⟨F, rfl⟩
    let f : BarC0 K A :=
      { toFun := fun φ => F ((1 : A) ⊗ₜ[K] ⟨φ⟩)
        map_add' := fun φ₁ φ₂ => by
          have : ((1 : A) ⊗ₜ[K] (⟨φ₁ + φ₂⟩ : DualMod K A)) =
              (1 : A) ⊗ₜ[K] ⟨φ₁⟩ + (1 : A) ⊗ₜ[K] ⟨φ₂⟩ := TensorProduct.tmul_add _ _ _
          rw [this, map_add]
        map_smul' := fun r φ => by
          have : ((1 : A) ⊗ₜ[K] (⟨r • φ⟩ : DualMod K A)) =
              r • ((1 : A) ⊗ₜ[K] (⟨φ⟩ : DualMod K A)) :=
            TensorProduct.tmul_smul r (1 : A) (⟨φ⟩ : DualMod K A)
          rw [this, ← algebraMap_smul A r, map_smul, algebraMap_smul]; rfl }
    refine ⟨f, TensorProduct.ext' fun b φ => ?_⟩
    change b * F ((1 : A) ⊗ₜ[K] ⟨φ⟩) - F ((1 : A) ⊗ₜ[K] (b • ⟨φ⟩)) =
      F (resDelta1 K A (b ⊗ₜ[K] ⟨φ⟩)).1
    rw [resDelta1_tmul_val, map_sub, ← smul_eq_mul, ← F.map_smul]
    congr 1
    change F (b • ((1 : A) ⊗ₜ[K] ⟨φ⟩)) = F (b ⊗ₜ[K] ⟨φ⟩)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- `K`-linear isomorphism `M' ≃ₗ[K] Ext1DA K A` commuting with both left and right `A`-actions. -/
noncomputable def resM'EquivExt1 : ResM' K A ≃ₗ[K] Ext1DA K A :=
  let toKer : ResQ1 K A →ₗ[K] Ext1DA K A :=
    { toFun := fun h =>
        ⟨(LinearMap.range (barD0 K A)).mkQ (resQ1EquivKerD1 K A h).1,
          ⟨(resQ1EquivKerD1 K A h).1, (resQ1EquivKerD1 K A h).2, rfl⟩⟩
      map_add' := fun h₁ h₂ => Subtype.ext (by simp [map_add])
      map_smul' := fun r h => Subtype.ext (by simp [map_smul]) }
  have hwd : ∀ h₁ h₂ : ResQ1 K A,
      (Submodule.quotientRel (ResK0 K A)).r h₁ h₂ → toKer h₁ = toKer h₂ := by
    intro h₁ h₂ hrel
    have hmem : h₁ - h₂ ∈ ResK0 K A := (Submodule.Quotient.eq (ResK0 K A)).mp (Quotient.sound hrel)
    apply Subtype.ext
    rw [← sub_eq_zero]
    change (LinearMap.range (barD0 K A)).mkQ (resQ1EquivKerD1 K A h₁).1 -
        (LinearMap.range (barD0 K A)).mkQ (resQ1EquivKerD1 K A h₂).1 = 0
    rw [← map_sub]
    change (LinearMap.range (barD0 K A)).mkQ (resQ1EquivKerD1 K A (h₁ - h₂)).1 = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (resQ1EquivKerD1_mem_range K A (h₁ - h₂)).mpr hmem
  { toFun := fun m => Quotient.liftOn' m toKer hwd
    invFun := fun x =>
      (ResK0 K A).mkQ ((resQ1EquivKerD1 K A).symm
        ⟨Classical.choose x.2, (Classical.choose_spec x.2).1⟩)
    left_inv := fun m => by
      obtain ⟨h, rfl⟩ := Submodule.mkQ_surjective (ResK0 K A) m
      change (ResK0 K A).mkQ ((resQ1EquivKerD1 K A).symm
        ⟨Classical.choose (toKer h).2, (Classical.choose_spec (toKer h).2).1⟩) =
        (ResK0 K A).mkQ h
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        ← resQ1EquivKerD1_mem_range]
      rw [map_sub]
      change (resQ1EquivKerD1 K A ((resQ1EquivKerD1 K A).symm _)).1 -
          (resQ1EquivKerD1 K A h).1 ∈ LinearMap.range (barD0 K A)
      rw [(resQ1EquivKerD1 K A).apply_symm_apply]
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
      exact (Classical.choose_spec (toKer h).2).2
    right_inv := fun x => Subtype.ext (by
      change (LinearMap.range (barD0 K A)).mkQ
        (resQ1EquivKerD1 K A ((resQ1EquivKerD1 K A).symm
          ⟨Classical.choose x.2, (Classical.choose_spec x.2).1⟩)).1 = x.1
      rw [(resQ1EquivKerD1 K A).apply_symm_apply]
      exact (Classical.choose_spec x.2).2)
    map_add' := fun m₁ m₂ => by
      obtain ⟨h₁, rfl⟩ := Submodule.mkQ_surjective (ResK0 K A) m₁
      obtain ⟨h₂, rfl⟩ := Submodule.mkQ_surjective (ResK0 K A) m₂
      change toKer (h₁ + h₂) = toKer h₁ + toKer h₂
      exact map_add toKer h₁ h₂
    map_smul' := fun r m => by
      obtain ⟨h, rfl⟩ := Submodule.mkQ_surjective (ResK0 K A) m
      change toKer (r • h) = r • toKer h
      exact map_smul toKer r h }

lemma resM'EquivExt1_mkQ (h : ResQ1 K A) :
    (resM'EquivExt1 K A ((ResK0 K A).mkQ h)).1 =
      (LinearMap.range (barD0 K A)).mkQ (resQ1EquivKerD1 K A h).1 := rfl

lemma resM'EquivExt1_lAct (a : A) (m : ResM' K A) :
    resM'EquivExt1 K A (resM'LAct a m) = ext1LAct a (resM'EquivExt1 K A m) := by
  obtain ⟨h, rfl⟩ := Submodule.mkQ_surjective (ResK0 K A) m
  apply Subtype.ext
  have hL : resM'LAct a ((ResK0 K A).mkQ h) = (ResK0 K A).mkQ (resQ1LAct a h) :=
    Submodule.mapQ_apply (ResK0 K A) (ResK0 K A) (resQ1LAct a) h
  rw [hL, resM'EquivExt1_mkQ]
  have hRHS : (ext1LAct a (resM'EquivExt1 K A ((ResK0 K A).mkQ h))).1 =
      c1ModB1LAct a (resM'EquivExt1 K A ((ResK0 K A).mkQ h)).1 := rfl
  rw [hRHS, resM'EquivExt1_mkQ]
  have hmk : c1ModB1LAct a ((LinearMap.range (barD0 K A)).mkQ (resQ1EquivKerD1 K A h).1) =
      (LinearMap.range (barD0 K A)).mkQ (c1LAct a (resQ1EquivKerD1 K A h).1) :=
    Submodule.mapQ_apply _ _ _ _
  rw [hmk]
  congr 1
  refine TensorProduct.ext' fun b φ => ?_
  change h (resP1RAct a (resDelta1 K A (b ⊗ₜ[K] ⟨φ⟩))) =
    h (resDelta1 K A (b ⊗ₜ[K] ⟨dualRAct K A a φ⟩))
  congr 1; apply Subtype.ext
  change resP0RAct a (resDelta1 K A (b ⊗ₜ[K] (⟨φ⟩ : DualMod K A))).1 =
    (resDelta1 K A (b ⊗ₜ[K] (MulOpposite.op a • (⟨φ⟩ : DualMod K A)))).1
  rw [resDelta1_tmul_val, resDelta1_tmul_val, map_sub]
  change b ⊗ₜ[K] (MulOpposite.op a • (⟨φ⟩ : DualMod K A)) -
      (1 : A) ⊗ₜ[K] (MulOpposite.op a • (b • (⟨φ⟩ : DualMod K A))) = _
  rw [smul_comm]

lemma resM'EquivExt1_rAct (c : A) (m : ResM' K A) :
    resM'EquivExt1 K A (MulOpposite.op c • m) = ext1RAct c (resM'EquivExt1 K A m) := by
  obtain ⟨h, rfl⟩ := Submodule.mkQ_surjective (ResK0 K A) m
  apply Subtype.ext
  have hR : MulOpposite.op c • (ResK0 K A).mkQ h = (ResK0 K A).mkQ (MulOpposite.op c • h) :=
    (map_smul (ResK0 K A).mkQ (MulOpposite.op c) h).symm
  rw [hR, resM'EquivExt1_mkQ]
  have hRHS : (ext1RAct c (resM'EquivExt1 K A ((ResK0 K A).mkQ h))).1 =
      c1ModB1RAct c (resM'EquivExt1 K A ((ResK0 K A).mkQ h)).1 := rfl
  rw [hRHS, resM'EquivExt1_mkQ]
  have hmk : c1ModB1RAct c ((LinearMap.range (barD0 K A)).mkQ (resQ1EquivKerD1 K A h).1) =
      (LinearMap.range (barD0 K A)).mkQ (c1RAct c (resQ1EquivKerD1 K A h).1) :=
    Submodule.mapQ_apply _ _ _ _
  rw [hmk]
  congr 1

/-- Free basis isomorphism `ResP0 K A ≃ₗ[A] (Fin d → A)`. -/
noncomputable def resP0EquivPi [Module.Finite K A] :
    ResP0 K A ≃ₗ[A] (Fin (Module.finrank K (DualMod K A)) → A) :=
  let b := Module.finBasis K (DualMod K A)
  let d := Module.finrank K (DualMod K A)
  let coord (i : Fin d) : ResP0 K A →ₗ[A] A :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun a =>
          { toFun := fun m => a * algebraMap K A (b.repr m i)
            map_add' := fun m₁ m₂ => by simp [mul_add]
            map_smul' := fun r m => by
              rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul,
                ← mul_assoc, ← Algebra.commutes r a, mul_assoc, ← Algebra.smul_def]; rfl }
        map_add' := fun a₁ a₂ => LinearMap.ext fun m => add_mul a₁ a₂ _
        map_smul' := fun a₁ a₂ => LinearMap.ext fun m => mul_assoc a₁ a₂ _ }
  { toFun := fun x i => coord i x
    invFun := fun v => ∑ i : Fin d, v i ⊗ₜ[K] b i
    left_inv := fun x => by
      refine TensorProduct.induction_on x (by
        change ∑ i : Fin d, coord i 0 ⊗ₜ[K] b i = 0
        simp only [map_zero, TensorProduct.zero_tmul, Finset.sum_const_zero])
        (fun a m => ?_) (fun x y hx hy => by
        change ∑ i : Fin d, coord i (x + y) ⊗ₜ[K] b i = x + y
        simp_rw [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) hx hy)
      change ∑ i : Fin d, (a * algebraMap K A (b.repr m i)) ⊗ₜ[K] b i = a ⊗ₜ[K] m
      have h1 : ∀ i : Fin d, (a * algebraMap K A (b.repr m i)) ⊗ₜ[K] b i =
          a ⊗ₜ[K] (b.repr m i • b i) := fun i => by
        rw [← Algebra.commutes, ← Algebra.smul_def, TensorProduct.smul_tmul]
      simp_rw [h1]
      rw [← TensorProduct.tmul_sum, b.sum_repr m]
    right_inv := fun v => funext fun i => by
      change coord i (∑ j : Fin d, v j ⊗ₜ[K] b j) = v i
      rw [map_sum]
      rw [Finset.sum_eq_single i]
      · change v i * algebraMap K A (b.repr (b i) i) = v i
        rw [b.repr_self, Finsupp.single_eq_same, map_one, mul_one]
      · intro j _ hji
        change v j * algebraMap K A (b.repr (b j) i) = 0
        rw [b.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji), map_zero, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    map_add' := fun x y => funext fun i => map_add (coord i) x y
    map_smul' := fun a x => funext fun i => map_smul (coord i) a x }

lemma resP0_projective [Module.Finite K A] : Module.Projective A (ResP0 K A) :=
  Module.Projective.of_equiv (resP0EquivPi K A).symm

/-- Projectivity of `ResP1 K A` when `A` is finite-dimensional and left hereditary. -/
lemma resP1_projective [Module.Finite K A] (hHer : IsLeftHereditary A) :
    Module.Projective A (ResP1 K A) := by
  let e0 := resP0EquivPi K A
  have : Module.Projective A ((ResP1 K A).map e0.toLinearMap) :=
    projective_of_le_pi_fin hHer (Module.finrank K (DualMod K A)) _
  exact Module.Projective.of_equiv (e0.submoduleMap (ResP1 K A)).symm

end Section2Resolution

section Section3ReflexivityAndTheta

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

/-- Evaluation `P →ₗ[A] ((P →ₗ[A] A) →ₗ[Aᵐᵒᵖ] A)`. -/
def evalLDual (P : Type*) [AddCommGroup P] [Module A P] :
    P →ₗ[A] ((P →ₗ[A] A) →ₗ[Aᵐᵒᵖ] A) where
  toFun p :=
    { toFun := fun f => f p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' p₁ p₂ := LinearMap.ext fun f => map_add f p₁ p₂
  map_smul' a p := LinearMap.ext fun f => map_smul f a p

/-- Evaluation `Q →ₗ[Aᵐᵒᵖ] ((Q →ₗ[Aᵐᵒᵖ] A) →ₗ[A] A)`. -/
def evalRDual (Q : Type*) [AddCommGroup Q] [Module Aᵐᵒᵖ Q] :
    Q →ₗ[Aᵐᵒᵖ] ((Q →ₗ[Aᵐᵒᵖ] A) →ₗ[A] A) where
  toFun q :=
    { toFun := fun α => α q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' q₁ q₂ := LinearMap.ext fun α => map_add α q₁ q₂
  map_smul' b q := LinearMap.ext fun α => map_smul α b q

lemma evalLDual_pi_bijective (n : ℕ) :
    Function.Bijective (evalLDual (A := A) (Fin n → A)) := by
  refine ⟨fun x y h => funext fun i => ?_, fun Θ => ?_⟩
  · exact LinearMap.congr_fun h (LinearMap.proj i)
  · refine ⟨fun i => Θ (LinearMap.proj i), LinearMap.ext fun f => ?_⟩
    have hf : f = ∑ i : Fin n, MulOpposite.op (f (Pi.single i 1)) • LinearMap.proj i := by
      apply LinearMap.ext; intro v
      rw [LinearMap.sum_apply]
      have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : A) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]; rfl
    conv_rhs => rw [hf, map_sum]
    simp_rw [map_smul]
    change f (fun i => Θ (LinearMap.proj i)) = ∑ i : Fin n, Θ (LinearMap.proj i) * f (Pi.single i 1)
    have hv : (fun i => Θ (LinearMap.proj i)) =
        ∑ i : Fin n, Θ (LinearMap.proj i) • Pi.single (M := fun _ : Fin n => A) i (1 : A) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]

lemma evalRDual_pi_bijective (n : ℕ) :
    Function.Bijective (evalRDual (A := A) (Fin n → A)) := by
  refine ⟨fun x y h => funext fun i => ?_, fun Θ => ?_⟩
  · exact LinearMap.congr_fun h (LinearMap.proj i)
  · refine ⟨fun i => Θ (LinearMap.proj i), LinearMap.ext fun α => ?_⟩
    have hα : α = ∑ i : Fin n, α (Pi.single i 1) • LinearMap.proj i := by
      apply LinearMap.ext; intro v
      rw [LinearMap.sum_apply]
      have hv : v = ∑ i : Fin n, MulOpposite.op (v i) • Pi.single i (1 : A) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]; rfl
    conv_rhs => rw [hα, map_sum]
    simp_rw [map_smul]
    change α (fun i => Θ (LinearMap.proj i)) = ∑ i : Fin n, α (Pi.single i 1) * Θ (LinearMap.proj i)
    have hv : (fun i => Θ (LinearMap.proj i)) =
        ∑ i : Fin n, MulOpposite.op (Θ (LinearMap.proj i)) •
          Pi.single (M := fun _ : Fin n => A) i (1 : A) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; rfl

/-- Any f.d. projective left `A`-module is reflexive for `Hom_{A-}(-, A)`. -/
lemma evalLDual_bijective {P : Type*} [AddCommGroup P] [Module K P] [Module A P]
    [IsScalarTower K A P] [Module.Finite K P] [Module.Projective A P] :
    Function.Bijective (evalLDual (A := A) P) := by
  obtain ⟨n, r, hr⟩ := exists_surj_pi_fin_left (K := K) (A := A) (V := P)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property r LinearMap.id hr
  let eF := LinearEquiv.ofBijective (evalLDual (A := A) (Fin n → A)) (evalLDual_pi_bijective n)
  refine ⟨fun p₁ p₂ h => ?_, fun Θ => ?_⟩
  · apply Function.LeftInverse.injective (g := r) (fun p => LinearMap.congr_fun hs p)
    apply eF.injective
    apply LinearMap.ext; intro f
    change f (s p₁) = f (s p₂)
    exact LinearMap.congr_fun h (f.comp s)
  · let ΘF : ((Fin n → A) →ₗ[A] A) →ₗ[Aᵐᵒᵖ] A :=
      { toFun := fun f => Θ (f.comp s)
        map_add' := fun _ _ => by rw [LinearMap.add_comp, map_add]
        map_smul' := fun b f => by rw [LinearMap.smul_comp, map_smul]; rfl }
    refine ⟨r (eF.symm ΘF), LinearMap.ext fun g => ?_⟩
    change g (r (eF.symm ΘF)) = Θ g
    have h1 := LinearMap.congr_fun (eF.apply_symm_apply ΘF) (g.comp r)
    change (g.comp r) (eF.symm ΘF) = Θ ((g.comp r).comp s) at h1
    rw [LinearMap.comp_assoc, hs, LinearMap.comp_id] at h1
    exact h1

/-- Any f.d. projective right `A`-module is reflexive for `Hom_{-A}(-, A)`. -/
lemma evalRDual_bijective {Q : Type*} [AddCommGroup Q] [Module K Q] [Module Aᵐᵒᵖ Q]
    [IsScalarTower K Aᵐᵒᵖ Q] [Module.Finite K Q] [Module.Projective Aᵐᵒᵖ Q] :
    Function.Bijective (evalRDual (A := A) Q) := by
  obtain ⟨n, r, hr⟩ := exists_surj_pi_fin_right (K := K) (A := A) (V := Q)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property r LinearMap.id hr
  let eF := LinearEquiv.ofBijective (evalRDual (A := A) (Fin n → A)) (evalRDual_pi_bijective n)
  refine ⟨fun q₁ q₂ h => ?_, fun Θ => ?_⟩
  · apply Function.LeftInverse.injective (g := r) (fun q => LinearMap.congr_fun hs q)
    apply eF.injective
    apply LinearMap.ext; intro α
    change α (s q₁) = α (s q₂)
    exact LinearMap.congr_fun h (α.comp s)
  · let ΘF : ((Fin n → A) →ₗ[Aᵐᵒᵖ] A) →ₗ[A] A :=
      { toFun := fun α => Θ (α.comp s)
        map_add' := fun _ _ => by rw [LinearMap.add_comp, map_add]
        map_smul' := fun a α => by rw [LinearMap.smul_comp, map_smul]; rfl }
    refine ⟨r (eF.symm ΘF), LinearMap.ext fun β => ?_⟩
    change β (r (eF.symm ΘF)) = Θ β
    have h1 := LinearMap.congr_fun (eF.apply_symm_apply ΘF) (β.comp r)
    change (β.comp r) (eF.symm ΘF) = Θ ((β.comp r).comp s) at h1
    rw [LinearMap.comp_assoc, hs, LinearMap.comp_id] at h1
    exact h1

/-- Dual of a f.d. projective left `A`-module is projective as a right `A`-module. -/
lemma projective_ldual {P : Type*} [AddCommGroup P] [Module K P] [Module A P]
    [IsScalarTower K A P] [Module.Finite K P] [Module.Projective A P] :
    Module.Projective Aᵐᵒᵖ (P →ₗ[A] A) := by
  obtain ⟨n, r, hr⟩ := exists_surj_pi_fin_left (K := K) (A := A) (V := P)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property r LinearMap.id hr
  let eF : ((Fin n → A) →ₗ[A] A) ≃ₗ[Aᵐᵒᵖ] (Fin n → A) :=
    { toFun := fun f i => f (Pi.single (M := fun _ : Fin n => A) i (1 : A))
      invFun := fun v =>
        { toFun := fun x => ∑ i : Fin n, x i * v i
          map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun a x => by simp [mul_assoc, Finset.mul_sum] }
      left_inv := fun f => LinearMap.ext fun x => by
        have hx : x = ∑ i : Fin n, x i • Pi.single (M := fun _ : Fin n => A) i (1 : A) := by
          funext j; simp [Finset.sum_apply, Pi.single_apply]
        change ∑ i : Fin n, x i * f (Pi.single (M := fun _ : Fin n => A) i (1 : A)) = f x
        conv_rhs => rw [hx, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [f.map_smul, smul_eq_mul]
      right_inv := fun v => funext fun i => by
        change ∑ j : Fin n, Pi.single (M := fun _ : Fin n => A) i (1 : A) j * v j = v i
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  let rComp : (P →ₗ[A] A) →ₗ[Aᵐᵒᵖ] ((Fin n → A) →ₗ[A] A) :=
    { toFun := fun f => f.comp r
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  let rStar : (P →ₗ[A] A) →ₗ[Aᵐᵒᵖ] (Fin n → A) := eF.toLinearMap.comp rComp
  let sStar : (Fin n → A) →ₗ[Aᵐᵒᵖ] (P →ₗ[A] A) :=
    { toFun := fun v => (eF.symm v).comp s
      map_add' := fun v w => by ext p; simp [map_add]
      map_smul' := fun b v => by ext p; simp [map_smul] }
  have hcomp : sStar.comp rStar = LinearMap.id := LinearMap.ext fun f => LinearMap.ext fun p => by
    change (eF.symm (eF (f.comp r))) (s p) = f p
    rw [eF.symm_apply_apply]
    have h1 := LinearMap.congr_fun hs p
    change r (s p) = p at h1
    change f (r (s p)) = f p
    rw [h1]
  have : Module.Projective Aᵐᵒᵖ (Fin n → A) := projective_pi_fin_right n
  exact Module.Projective.of_split rStar sStar hcomp

/-- `N = ⋂_{h : D(A) →ₗ[A] A} ker h ⊆ D(A)`. -/
def kerTraceSub (K A : Type) [Field K] [Ring A] [Algebra K A] : Submodule A (DualMod K A) :=
  ⨅ h : DualMod K A →ₗ[A] A, LinearMap.ker h

/-- `I_H = ⨆_{g : D(A) →ₗ[Aᵐᵒᵖ] A} range g ⊆ A` (right-`A`-submodule, in fact two-sided ideal). -/
def traceIdeal (K A : Type) [Field K] [Ring A] [Algebra K A] : Submodule Aᵐᵒᵖ A :=
  ⨆ g : DualMod K A →ₗ[Aᵐᵒᵖ] A, LinearMap.range g

lemma mem_kerTraceSub_op_smul {d : DualMod K A} (hd : d ∈ kerTraceSub K A) (c : A) :
    MulOpposite.op c • d ∈ kerTraceSub K A := by
  rw [kerTraceSub, Submodule.mem_iInf] at hd ⊢
  intro h
  let h' : DualMod K A →ₗ[A] A :=
    { toFun := fun x => h (MulOpposite.op c • x)
      map_add' := fun x y => by rw [smul_add, map_add]
      map_smul' := fun a x => by rw [smul_comm, map_smul]; rfl }
  exact hd h'

/-- Left multiplication preserves `traceIdeal K A` (so `traceIdeal K A` is a two-sided ideal). -/
lemma mul_mem_traceIdeal (a : A) {x : A} (hx : x ∈ traceIdeal K A) :
    a * x ∈ traceIdeal K A := by
  let La : A →ₗ[Aᵐᵒᵖ] A :=
    { toFun := fun y => a * y
      map_add' := fun _ _ => mul_add a _ _
      map_smul' := fun b y => (mul_assoc a y b.unop).symm }
  have hle : (traceIdeal K A).map La ≤ traceIdeal K A := by
    rw [traceIdeal, Submodule.map_iSup]
    refine iSup_le fun g => ?_
    rw [← LinearMap.range_comp]
    exact le_iSup (fun g' : DualMod K A →ₗ[Aᵐᵒᵖ] A => LinearMap.range g') (La.comp g)
  exact hle ⟨x, hx, rfl⟩

/-- Right multiplication preserves `traceIdeal K A`. -/
lemma mem_traceIdeal_mul {x : A} (hx : x ∈ traceIdeal K A) (b : A) :
    x * b ∈ traceIdeal K A :=
  (traceIdeal K A).smul_mem (MulOpposite.op b) hx

/-- Equivalence `Hom_{A-}(D(A), A) ≃_K Hom_{-A}(D(A), A)` via `K`-duality on finite-dim `A`. -/
lemma mem_traceIdeal_iff_annihilates [Module.Finite K A] (a : A) :
    a ∈ traceIdeal K A ↔ ∀ d ∈ kerTraceSub K A, d.val a = 0 := by
  let ev := Module.evalEquiv K A
  have hDual : ∀ h : DualMod K A →ₗ[A] A, ∃ g : DualMod K A →ₗ[Aᵐᵒᵖ] A,
      ∀ (φ ψ : A →ₗ[K] K), φ (g ⟨ψ⟩) = ψ (h ⟨φ⟩) := fun h => by
    refine ⟨{
      toFun := fun d => ev.symm
        { toFun := fun φ => d.val (h ⟨φ⟩)
          map_add' := fun φ₁ φ₂ => by
            have : (⟨φ₁ + φ₂⟩ : DualMod K A) = ⟨φ₁⟩ + ⟨φ₂⟩ := rfl
            rw [this, map_add, map_add]
          map_smul' := fun r φ => by
            have : (⟨r • φ⟩ : DualMod K A) = r • ⟨φ⟩ := rfl
            rw [this, ← algebraMap_smul A r, map_smul, algebraMap_smul, map_smul]; rfl }
      map_add' := fun d₁ d₂ => by
        apply ev.injective; rw [ev.apply_symm_apply, map_add, ev.apply_symm_apply,
          ev.apply_symm_apply]
        ext φ; rfl
      map_smul' := fun c d => by
        apply ev.injective; rw [ev.apply_symm_apply]
        apply LinearMap.ext; intro φ
        change d.val (c.unop * h ⟨φ⟩) = φ (ev.symm _ * c.unop)
        have h1 : c.unop * h ⟨φ⟩ = h (c.unop • ⟨φ⟩) := (map_smul h c.unop ⟨φ⟩).symm
        rw [h1]
        have h2 : φ (ev.symm
            { toFun := fun φ => d.val (h ⟨φ⟩)
              map_add' := fun φ₁ φ₂ => by
                have : (⟨φ₁ + φ₂⟩ : DualMod K A) = ⟨φ₁⟩ + ⟨φ₂⟩ := rfl
                rw [this, map_add, map_add]
              map_smul' := fun r φ => by
                have : (⟨r • φ⟩ : DualMod K A) = r • ⟨φ⟩ := rfl
                rw [this, ← algebraMap_smul A r, map_smul, algebraMap_smul, map_smul]; rfl } *
              c.unop) =
            ev (ev.symm _) (dualLAct K A c.unop φ) := rfl
        rw [h2, ev.apply_symm_apply]; rfl }, fun φ ψ => by
      change ev (ev.symm _) φ = ψ (h ⟨φ⟩)
      rw [ev.apply_symm_apply]; rfl⟩
  have hDualRev : ∀ g : DualMod K A →ₗ[Aᵐᵒᵖ] A, ∃ h : DualMod K A →ₗ[A] A,
      ∀ (φ ψ : A →ₗ[K] K), φ (g ⟨ψ⟩) = ψ (h ⟨φ⟩) := fun g => by
    refine ⟨{
      toFun := fun d => ev.symm
        { toFun := fun ψ => d.val (g ⟨ψ⟩)
          map_add' := fun ψ₁ ψ₂ => by
            have : (⟨ψ₁ + ψ₂⟩ : DualMod K A) = ⟨ψ₁⟩ + ⟨ψ₂⟩ := rfl
            rw [this, map_add, map_add]
          map_smul' := fun r ψ => by
            have : (⟨r • ψ⟩ : DualMod K A) = r • ⟨ψ⟩ := rfl
            rw [this, ← algebraMap_smul Aᵐᵒᵖ r, map_smul, algebraMap_smul, map_smul]; rfl }
      map_add' := fun d₁ d₂ => by
        apply ev.injective; rw [ev.apply_symm_apply, map_add, ev.apply_symm_apply,
          ev.apply_symm_apply]
        ext ψ; rfl
      map_smul' := fun c d => by
        apply ev.injective; rw [ev.apply_symm_apply]
        apply LinearMap.ext; intro ψ
        change d.val (g ⟨ψ⟩ * c) = ψ (c * ev.symm _)
        have h1 : g ⟨ψ⟩ * c = g (MulOpposite.op c • ⟨ψ⟩) :=
          (map_smul g (MulOpposite.op c) ⟨ψ⟩).symm
        rw [h1]
        have h2 : ψ (c * ev.symm
            { toFun := fun ψ => d.val (g ⟨ψ⟩)
              map_add' := fun ψ₁ ψ₂ => by
                have : (⟨ψ₁ + ψ₂⟩ : DualMod K A) = ⟨ψ₁⟩ + ⟨ψ₂⟩ := rfl
                rw [this, map_add, map_add]
              map_smul' := fun r ψ => by
                have : (⟨r • ψ⟩ : DualMod K A) = r • ⟨ψ⟩ := rfl
                rw [this, ← algebraMap_smul Aᵐᵒᵖ r, map_smul, algebraMap_smul, map_smul]; rfl }) =
            ev (ev.symm _) (dualRAct K A c ψ) := rfl
        rw [h2, ev.apply_symm_apply]; rfl }, fun φ ψ => by
      change φ (g ⟨ψ⟩) = ev (ev.symm _) ψ
      rw [ev.apply_symm_apply]; rfl⟩
  constructor
  · intro ha
    let ann : Submodule Aᵐᵒᵖ A :=
      { carrier := {x : A | ∀ d ∈ kerTraceSub K A, d.val x = 0}
        add_mem' := fun hx hy d hd => by
          change d.val (_ + _) = 0; rw [map_add, hx d hd, hy d hd, add_zero]
        zero_mem' := fun d _ => map_zero d.val
        smul_mem' := fun c x hx d hd => by
          change d.val (x * c.unop) = 0
          exact hx (c.unop • d) ((kerTraceSub K A).smul_mem c.unop hd) }
    have hle : traceIdeal K A ≤ ann := by
      rw [traceIdeal]
      refine iSup_le fun g => ?_
      rintro _ ⟨⟨ψ⟩, rfl⟩ d hd
      obtain ⟨h, hh⟩ := hDualRev g
      rw [kerTraceSub, Submodule.mem_iInf] at hd
      have h0 : h d = 0 := LinearMap.mem_ker.mp (hd h)
      have h1 := hh d.val ψ
      change d.val (g ⟨ψ⟩) = ψ (h d) at h1
      rw [h1, h0, map_zero]
    exact hle ha
  · intro ha
    by_contra hnot
    let IK : Submodule K A := (traceIdeal K A).restrictScalars K
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl IK
    have ha' : a ∉ IK := hnot
    let pC : A →ₗ[K] C := Submodule.projectionOnto _ _ hC.symm
    have hpa : pC a ≠ 0 := by
      intro h0
      exact ha' ((Submodule.projectionOnto_apply_eq_zero_iff hC.symm).mp h0)
    let f0 : (K ∙ pC a) →ₗ[K] K :=
      { toFun := fun x => Classical.choose (Submodule.mem_span_singleton.mp x.2)
        map_add' := fun x y => by
          have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp x.2)
          have hy := Classical.choose_spec (Submodule.mem_span_singleton.mp y.2)
          have hxy := Classical.choose_spec (Submodule.mem_span_singleton.mp (x + y).2)
          have hsum : (Classical.choose (Submodule.mem_span_singleton.mp x.2) +
              Classical.choose (Submodule.mem_span_singleton.mp y.2)) • pC a = (x + y).1 := by
            rw [add_smul, hx, hy]; rfl
          exact smul_left_injective K hpa (hxy.trans hsum.symm)
        map_smul' := fun r x => by
          have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp x.2)
          have hrx := Classical.choose_spec (Submodule.mem_span_singleton.mp (r • x).2)
          have hmul : (r * Classical.choose (Submodule.mem_span_singleton.mp x.2)) • pC a =
              (r • x).1 := by
            rw [mul_smul, hx]; rfl
          exact smul_left_injective K hpa (hrx.trans hmul.symm) }
    obtain ⟨fC, hfC⟩ := extend_k_linear (K := K) (U := ↥(K ∙ pC a)) (V := ↥C) (W := K)
      (K ∙ pC a).subtype Subtype.val_injective f0
    let φ : A →ₗ[K] K := fC.comp pC
    have hφa : φ a = 1 := by
      have hmem : pC a ∈ K ∙ pC a := Submodule.mem_span_singleton_self (pC a)
      have h1 := LinearMap.congr_fun hfC ⟨pC a, hmem⟩
      change fC (pC a) = f0 ⟨pC a, hmem⟩ at h1
      change fC (pC a) = 1
      rw [h1]
      have hspec := Classical.choose_spec (Submodule.mem_span_singleton.mp hmem)
      exact smul_left_injective K hpa (hspec.trans (one_smul K (pC a)).symm)
    have hφI : ∀ x ∈ traceIdeal K A, φ x = 0 := fun x hx => by
      change fC (pC x) = 0
      have hp0 : pC x = 0 := Submodule.projectionOnto_apply_right hC.symm ⟨x, hx⟩
      rw [hp0, map_zero]
    have hdN : (⟨φ⟩ : DualMod K A) ∈ kerTraceSub K A := by
      rw [kerTraceSub, Submodule.mem_iInf]
      intro h
      rw [LinearMap.mem_ker]
      obtain ⟨g, hg⟩ := hDual h
      apply ev.injective
      apply LinearMap.ext; intro ψ
      rw [map_zero]
      change ψ (h ⟨φ⟩) = 0
      rw [← hg φ ψ]
      exact hφI (g ⟨ψ⟩)
        (le_iSup (fun g' : DualMod K A →ₗ[Aᵐᵒᵖ] A => LinearMap.range g') g ⟨⟨ψ⟩, rfl⟩)
    have := ha ⟨φ⟩ hdN
    change φ a = 0 at this
    rw [hφa] at this
    exact one_ne_zero this

/-- Left `A`-action on `ResK0 K A` induced by `resQ1LAct`. -/
def resK0LAct (a : A) : ResK0 K A →ₗ[Aᵐᵒᵖ] ResK0 K A :=
  (resQ1LAct (K := K) a).restrict fun _ ⟨F, hF⟩ => ⟨resQ0LAct (K := K) a F, by rw [← hF]; rfl⟩

/-- `Module.Finite K` on `P →ₗ[A] A` for f.d. `P` and `A`. -/
lemma finite_ldual {P : Type*} [AddCommGroup P] [Module K P] [Module A P]
    [IsScalarTower K A P] [Module.Finite K P] [Module.Finite K A] :
    Module.Finite K (P →ₗ[A] A) := by
  let emb : (P →ₗ[A] A) →ₗ[K] (P →ₗ[K] A) :=
    { toFun := fun f => f.restrictScalars K
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective emb fun f₁ f₂ h =>
    LinearMap.ext fun p => LinearMap.congr_fun h p

/-- `ResK0 K A` is right-projective when `A` is left hereditary. -/
lemma resK0_projective [Module.Finite K A] (hHer : IsLeftHereditary A) :
    Module.Projective Aᵐᵒᵖ (ResK0 K A) := by
  have : Module.Finite K (ResP1 K A) :=
    Module.Finite.of_injective ((ResP1 K A).subtype.restrictScalars K) Subtype.val_injective
  have : Module.Projective A (ResP1 K A) := resP1_projective K A hHer
  have : Module.Finite K (ResQ1 K A) := finite_ldual (K := K) (A := A) (P := ResP1 K A)
  have : Module.Projective Aᵐᵒᵖ (ResQ1 K A) := projective_ldual (K := K) (A := A) (P := ResP1 K A)
  obtain ⟨n, r, hr⟩ := exists_surj_pi_fin_right (K := K) (A := A) (V := ResQ1 K A)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property r LinearMap.id hr
  have hs_inj : Function.Injective s :=
    Function.LeftInverse.injective (g := r) fun x => LinearMap.congr_fun hs x
  have : Module.Projective Aᵐᵒᵖ ((ResK0 K A).map s) :=
    projective_of_le_pi_fin_right (K := K) hHer n _
  let eK : ResK0 K A ≃ₗ[Aᵐᵒᵖ] (ResK0 K A).map s :=
    LinearEquiv.ofInjective (s.comp (ResK0 K A).subtype)
      (hs_inj.comp Subtype.val_injective) |>.trans
      (LinearEquiv.ofEq _ _ (by
        ext y; simp [LinearMap.mem_range, Submodule.mem_map]))
  exact Module.Projective.of_equiv eK.symm

/-- Canonical left-`A`-linear surjection `(ResK0 K A →ₗ[Aᵐᵒᵖ] A) → kerTraceSub K A` with kernel
`range(dDual)` intertwining the right `A`-action on `kerTraceSub K A` with `resK0LAct`. -/
lemma exists_resPiN_data [Module.Finite K A] (hHer : IsLeftHereditary A) :
    let dMap : ResK0 K A →ₗ[Aᵐᵒᵖ] ResQ1 K A := (ResK0 K A).subtype
    let dDual : (ResQ1 K A →ₗ[Aᵐᵒᵖ] A) →ₗ[A] (ResK0 K A →ₗ[Aᵐᵒᵖ] A) :=
      { toFun := fun β => β.comp dMap
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    ∃ piN : (ResK0 K A →ₗ[Aᵐᵒᵖ] A) →ₗ[A] kerTraceSub K A,
      Function.Injective dDual ∧
      Function.Surjective piN ∧
      LinearMap.ker piN = LinearMap.range dDual ∧
      (∀ (a : A) (α : ResK0 K A →ₗ[Aᵐᵒᵖ] A),
        (piN (α.comp (resK0LAct a))).1 = MulOpposite.op a • (piN α).1) := by
  intro dMap dDual
  have : Module.Finite K (ResP0 K A) := inferInstance
  have : Module.Finite K (ResP1 K A) :=
    Module.Finite.of_injective ((ResP1 K A).subtype.restrictScalars K) Subtype.val_injective
  have : Module.Projective A (ResP0 K A) := resP0_projective K A
  have : Module.Projective A (ResP1 K A) := resP1_projective K A hHer
  have : Module.Projective Aᵐᵒᵖ (ResK0 K A) := resK0_projective hHer
  let eP0 := LinearEquiv.ofBijective (evalLDual (A := A) (ResP0 K A))
    (evalLDual_bijective (K := K) (A := A))
  let eP1 := LinearEquiv.ofBijective (evalLDual (A := A) (ResP1 K A))
    (evalLDual_bijective (K := K) (A := A))
  let q0 : ResQ0 K A →ₗ[Aᵐᵒᵖ] ResK0 K A := (resIotaStar K A).rangeRestrict
  have hq0_surj : Function.Surjective q0 := LinearMap.surjective_rangeRestrict (resIotaStar K A)
  obtain ⟨s0, hs0⟩ := Module.projective_lifting_property q0 LinearMap.id hq0_surj
  let q0Dual : (ResK0 K A →ₗ[Aᵐᵒᵖ] A) →ₗ[A] (ResQ0 K A →ₗ[Aᵐᵒᵖ] A) :=
    { toFun := fun α => α.comp q0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hq0Dual_inj : Function.Injective q0Dual := fun α₁ α₂ h => LinearMap.ext fun k => by
    have h1 := LinearMap.congr_fun h (s0 k)
    change α₁ (q0 (s0 k)) = α₂ (q0 (s0 k)) at h1
    have h2 : q0 (s0 k) = k := LinearMap.congr_fun hs0 k
    rw [h2] at h1
    exact h1
  have hdDual_eval : ∀ x : ResP1 K A, eP0.symm (q0Dual (dDual (eP1 x))) = x.1 := fun x => by
    apply eP0.injective; rw [eP0.apply_symm_apply]
    apply LinearMap.ext; intro F; rfl
  have hdDual_inj : Function.Injective dDual := fun β₁ β₂ h => by
    apply eP1.symm.injective; apply Subtype.ext
    rw [← hdDual_eval (eP1.symm β₁), ← hdDual_eval (eP1.symm β₂), eP1.apply_symm_apply,
      eP1.apply_symm_apply, h]
  let piN : (ResK0 K A →ₗ[Aᵐᵒᵖ] A) →ₗ[A] kerTraceSub K A :=
    LinearMap.codRestrict (kerTraceSub K A) ((resEps K A).comp (eP0.symm.toLinearMap.comp q0Dual))
      (fun α => by
        rw [kerTraceSub, Submodule.mem_iInf]
        intro h
        rw [LinearMap.mem_ker]
        let F : ResQ0 K A := h.comp (resEps K A)
        have hF0 : q0 F = 0 := Subtype.ext (LinearMap.ext fun x => by
          change h (resEps K A x.1) = 0
          rw [LinearMap.mem_ker.mp x.2, map_zero])
        have h1 := LinearMap.congr_fun (eP0.apply_symm_apply (q0Dual α)) F
        change F (eP0.symm (q0Dual α)) = α (q0 F) at h1
        rw [hF0, map_zero] at h1
        exact h1)
  have hpiN_surj : Function.Surjective piN := by
    rintro ⟨y, hy⟩
    let p : ResP0 K A := (1 : A) ⊗ₜ[K] y
    have hp : resEps K A p = y := by simp [p]
    have hker : LinearMap.ker q0 ≤ LinearMap.ker (eP0 p) := by
      intro F hF
      rw [LinearMap.mem_ker] at hF ⊢
      have hFP1 : LinearMap.ker (resEps K A) ≤ LinearMap.ker F := fun x hx => by
        have := congrArg Subtype.val hF
        exact LinearMap.congr_fun this ⟨x, hx⟩
      let eqEps := LinearMap.quotKerEquivOfSurjective (resEps K A) (resEps_surjective K A)
      let h : DualMod K A →ₗ[A] A :=
        (Submodule.liftQ (LinearMap.ker (resEps K A)) F hFP1).comp eqEps.symm.toLinearMap
      have hFp : F p = h y := by
        have hq : eqEps.symm y = (LinearMap.ker (resEps K A)).mkQ p := by
          apply eqEps.injective; simp [eqEps, hp]
        change F p = Submodule.liftQ (LinearMap.ker (resEps K A)) F hFP1 (eqEps.symm y)
        rw [hq]; rfl
      change F p = 0
      rw [hFp]
      rw [kerTraceSub, Submodule.mem_iInf] at hy
      exact LinearMap.mem_ker.mp (hy h)
    let α : ResK0 K A →ₗ[Aᵐᵒᵖ] A := (eP0 p).comp s0
    have hα : q0Dual α = eP0 p := LinearMap.ext fun F => by
      have hsub : F - s0 (q0 F) ∈ LinearMap.ker q0 := by
        rw [LinearMap.mem_ker, map_sub]
        have h1 : q0 (s0 (q0 F)) = q0 F := LinearMap.congr_fun hs0 (q0 F)
        rw [h1, sub_self]
      have h0 : eP0 p (F - s0 (q0 F)) = 0 := LinearMap.mem_ker.mp (hker hsub)
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
    refine ⟨α, Subtype.ext ?_⟩
    change resEps K A (eP0.symm (q0Dual α)) = y
    rw [hα, eP0.symm_apply_apply, hp]
  have hpiN_ker : LinearMap.ker piN = LinearMap.range dDual := by
    ext α
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change resEps K A (eP0.symm (q0Dual α)) = 0 ↔ α ∈ LinearMap.range dDual
    constructor
    · intro h0
      let x : ResP1 K A := ⟨eP0.symm (q0Dual α), LinearMap.mem_ker.mpr h0⟩
      refine ⟨eP1 x, hq0Dual_inj ?_⟩
      apply eP0.symm.injective
      rw [hdDual_eval x]
    · rintro ⟨β, rfl⟩
      have := hdDual_eval (eP1.symm β)
      rw [eP1.apply_symm_apply] at this
      rw [this]
      exact LinearMap.mem_ker.mp (eP1.symm β).2
  have hpiN_lAct : ∀ (a : A) (α : ResK0 K A →ₗ[Aᵐᵒᵖ] A),
      (piN (α.comp (resK0LAct a))).1 = MulOpposite.op a • (piN α).1 := by
    intro a α
    have h1 : q0Dual (α.comp (resK0LAct a)) = eP0 (resP0RAct a (eP0.symm (q0Dual α))) := by
      apply LinearMap.ext; intro F
      have hqF : resK0LAct a (q0 F) = q0 (resQ0LAct a F) := rfl
      change α (resK0LAct a (q0 F)) = (resQ0LAct a F) (eP0.symm (q0Dual α))
      rw [hqF]
      exact (LinearMap.congr_fun (eP0.apply_symm_apply (q0Dual α)) (resQ0LAct a F)).symm
    change resEps K A (eP0.symm (q0Dual (α.comp (resK0LAct a)))) =
      MulOpposite.op a • resEps K A (eP0.symm (q0Dual α))
    rw [h1, eP0.symm_apply_apply, resEps_resP0RAct]
  exact ⟨piN, hdDual_inj, hpiN_surj, hpiN_ker, hpiN_lAct⟩

/-- Action of a pure tensor `a ⊗ c` in `(A^e)ᵐᵒᵖ` on `Ext1DA K A`. -/
lemma ext1Env_smul_tmul (a : Aᵐᵒᵖ) (c : A) (m : Ext1DA K A) :
    MulOpposite.op (a ⊗ₜ[K] c) • m = ext1RAct c (ext1LAct a.unop m) := rfl

/-- Action of `op a ⊗ 1` in `(A^e)ᵐᵒᵖ` on `Ext1DA K A` equals `ext1LAct a`. -/
lemma ext1Env_smul_left (a : A) (m : Ext1DA K A) :
    MulOpposite.op (MulOpposite.op a ⊗ₜ[K] (1 : A)) • m = ext1LAct a m := by
  rw [ext1Env_smul_tmul]
  obtain ⟨_, g, hg, rfl⟩ := m
  apply Subtype.ext
  change c1ModB1RAct (1 : A) (c1ModB1LAct a ((LinearMap.range (barD0 K A)).mkQ g)) =
    c1ModB1LAct a ((LinearMap.range (barD0 K A)).mkQ g)
  rw [c1ModB1LAct_mkQ, c1ModB1RAct_mkQ]
  congr 1; exact TensorProduct.ext' fun b φ => mul_one _

/-- Action of `1 ⊗ c` in `(A^e)ᵐᵒᵖ` on `Ext1DA K A` equals `ext1RAct c`. -/
lemma ext1Env_smul_right (c : A) (m : Ext1DA K A) :
    MulOpposite.op ((1 : Aᵐᵒᵖ) ⊗ₜ[K] c) • m = ext1RAct c m := by
  rw [ext1Env_smul_tmul]
  obtain ⟨_, g, hg, rfl⟩ := m
  apply Subtype.ext
  change c1ModB1RAct c (c1ModB1LAct (1 : A) ((LinearMap.range (barD0 K A)).mkQ g)) =
    c1ModB1RAct c ((LinearMap.range (barD0 K A)).mkQ g)
  rw [c1ModB1LAct_mkQ, c1ModB1RAct_mkQ, c1ModB1RAct_mkQ]
  congr 1
  refine TensorProduct.ext' fun b φ => ?_
  change g (b ⊗ₜ[K] dualRAct K A (1 : A) φ) * c = g (b ⊗ₜ[K] φ) * c
  have hφ : dualRAct K A (1 : A) φ = φ := LinearMap.ext fun x => congrArg φ (one_mul x)
  rw [hφ]

/-- Helper for `exists_phi_of_ext1_end`: if `α ∘ f0 ∈ range(dDual)` for all `α`, then `f1`
factors through `dMap : ResK0 K A → ResQ1 K A`. -/
lemma exists_factor_through_resK0 [Module.Finite K A] (hHer : IsLeftHereditary A)
    (f1 : ResQ1 K A →ₗ[Aᵐᵒᵖ] ResQ1 K A) (f0 : ResK0 K A →ₗ[Aᵐᵒᵖ] ResK0 K A)
    (hf0 : (ResK0 K A).subtype.comp f0 = f1.comp (ResK0 K A).subtype)
    (hdDual_inj : Function.Injective (fun β : ResQ1 K A →ₗ[Aᵐᵒᵖ] A => β.comp (ResK0 K A).subtype))
    (hRange : ∀ α : ResK0 K A →ₗ[Aᵐᵒᵖ] A,
      ∃ β : ResQ1 K A →ₗ[Aᵐᵒᵖ] A, β.comp (ResK0 K A).subtype = α.comp f0) :
    ∃ s : ResQ1 K A →ₗ[Aᵐᵒᵖ] ResK0 K A, (ResK0 K A).subtype.comp s = f1 := by
  have : Module.Finite K (ResP1 K A) :=
    Module.Finite.of_injective ((ResP1 K A).subtype.restrictScalars K) Subtype.val_injective
  have : Module.Projective A (ResP1 K A) := resP1_projective K A hHer
  have : Module.Finite K (ResQ1 K A) := finite_ldual (K := K) (A := A) (P := ResP1 K A)
  have : Module.Finite K (ResK0 K A) :=
    Module.Finite.of_injective ((ResK0 K A).subtype.restrictScalars K) Subtype.val_injective
  have : Module.Projective Aᵐᵒᵖ (ResQ1 K A) := projective_ldual (K := K) (A := A) (P := ResP1 K A)
  have : Module.Projective Aᵐᵒᵖ (ResK0 K A) := resK0_projective hHer
  let eQ1 := LinearEquiv.ofBijective (evalRDual (A := A) (ResQ1 K A))
    (evalRDual_bijective (K := K) (A := A))
  let eK0 := LinearEquiv.ofBijective (evalRDual (A := A) (ResK0 K A))
    (evalRDual_bijective (K := K) (A := A))
  let dMap : ResK0 K A →ₗ[Aᵐᵒᵖ] ResQ1 K A := (ResK0 K A).subtype
  let dDual : (ResQ1 K A →ₗ[Aᵐᵒᵖ] A) →ₗ[A] (ResK0 K A →ₗ[Aᵐᵒᵖ] A) :=
    { toFun := fun β => β.comp dMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eRange : (ResQ1 K A →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A] LinearMap.range dDual :=
    LinearEquiv.ofInjective dDual hdDual_inj
  let hMap : (ResK0 K A →ₗ[Aᵐᵒᵖ] A) →ₗ[A] (ResQ1 K A →ₗ[Aᵐᵒᵖ] A) :=
    eRange.symm.toLinearMap.comp (LinearMap.codRestrict (LinearMap.range dDual)
      ({ toFun := fun α => α.comp f0
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        (ResK0 K A →ₗ[Aᵐᵒᵖ] A) →ₗ[A] (ResK0 K A →ₗ[Aᵐᵒᵖ] A)) hRange)
  have hh_eq : ∀ α, dDual (hMap α) = α.comp f0 := fun α =>
    congrArg Subtype.val (eRange.apply_symm_apply ⟨α.comp f0, hRange α⟩)
  have hh_comp : ∀ β : ResQ1 K A →ₗ[Aᵐᵒᵖ] A, hMap (dDual β) = β.comp f1 := fun β =>
    hdDual_inj ((hh_eq (dDual β)).trans (by
      apply LinearMap.ext; intro k
      exact congrArg β (LinearMap.congr_fun hf0 k)))
  let sInner : ResQ1 K A →ₗ[Aᵐᵒᵖ] ((ResK0 K A →ₗ[Aᵐᵒᵖ] A) →ₗ[A] A) :=
    { toFun := fun q => (eQ1 q).comp hMap
      map_add' := fun q₁ q₂ => LinearMap.ext fun α =>
        LinearMap.congr_fun (eQ1.map_add q₁ q₂) (hMap α)
      map_smul' := fun b q => LinearMap.ext fun α =>
        LinearMap.congr_fun (eQ1.map_smul b q) (hMap α) }
  let s : ResQ1 K A →ₗ[Aᵐᵒᵖ] ResK0 K A := eK0.symm.toLinearMap.comp sInner
  refine ⟨s, LinearMap.ext fun q => eQ1.injective (LinearMap.ext fun β => ?_)⟩
  have h2 := LinearMap.congr_fun (eK0.apply_symm_apply (sInner q)) (dDual β)
  exact h2.trans (congrArg (eQ1 q) (hh_comp β))

/-- Conjugate an `A^e`-endomorphism of `Ext1DA K A` to a right-`A`-linear map on `ResM' K A`. -/
noncomputable def resConjF (f : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A)) :
    ResM' K A →ₗ[Aᵐᵒᵖ] ResM' K A where
  toFun m := (resM'EquivExt1 K A).symm (f (resM'EquivExt1 K A m))
  map_add' m₁ m₂ := by simp [map_add]
  map_smul' c m := by
    apply (resM'EquivExt1 K A).injective
    change resM'EquivExt1 K A ((resM'EquivExt1 K A).symm
        (f (resM'EquivExt1 K A (MulOpposite.op c.unop • m)))) =
      resM'EquivExt1 K A (MulOpposite.op c.unop • (resM'EquivExt1 K A).symm
        (f (resM'EquivExt1 K A m)))
    rw [(resM'EquivExt1 K A).apply_symm_apply, resM'EquivExt1_rAct, resM'EquivExt1_rAct,
      (resM'EquivExt1 K A).apply_symm_apply, ← ext1Env_smul_right, ← ext1Env_smul_right,
      f.map_smul]

lemma resConjF_lAct (f : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A)) (a : A)
    (m : ResM' K A) : resConjF f (resM'LAct a m) = resM'LAct a (resConjF f m) := by
  apply (resM'EquivExt1 K A).injective
  rw [resM'EquivExt1_lAct]
  change resM'EquivExt1 K A ((resM'EquivExt1 K A).symm
      (f (resM'EquivExt1 K A (resM'LAct a m)))) =
    ext1LAct a (resM'EquivExt1 K A ((resM'EquivExt1 K A).symm (f (resM'EquivExt1 K A m))))
  rw [(resM'EquivExt1 K A).apply_symm_apply, (resM'EquivExt1 K A).apply_symm_apply,
    resM'EquivExt1_lAct, ← ext1Env_smul_left, ← ext1Env_smul_left, f.map_smul]

lemma resConjF_center (z : Subalgebra.center K A) :
    resConjF (centerToEnd K A z) = resM'LAct z.1 := LinearMap.ext fun m => by
  apply (resM'EquivExt1 K A).injective
  change resM'EquivExt1 K A ((resM'EquivExt1 K A).symm
      (centerToEnd K A z (resM'EquivExt1 K A m))) =
    resM'EquivExt1 K A (resM'LAct z.1 m)
  rw [(resM'EquivExt1 K A).apply_symm_apply, resM'EquivExt1_lAct]
  exact ext1Env_smul_left z.1 (resM'EquivExt1 K A m)

/-- Existence and lift-independence of the induced map on `kerTraceSub K A` from a right-`A`-linear
endomorphism of `ResM' K A`. -/
lemma res_lift_induce_and_indep
    (piN : (ResK0 K A →ₗ[Aᵐᵒᵖ] A) →ₗ[A] kerTraceSub K A)
    (hpiN_surj : Function.Surjective piN)
    (hpiN_ker : LinearMap.ker piN =
      LinearMap.range ({ toFun := fun β : ResQ1 K A →ₗ[Aᵐᵒᵖ] A => β.comp (ResK0 K A).subtype
                         map_add' := fun _ _ => rfl
                         map_smul' := fun _ _ => rfl } :
        (ResQ1 K A →ₗ[Aᵐᵒᵖ] A) →ₗ[A] (ResK0 K A →ₗ[Aᵐᵒᵖ] A))) :
    (∀ (g : ResM' K A →ₗ[Aᵐᵒᵖ] ResM' K A) (g1 : ResQ1 K A →ₗ[Aᵐᵒᵖ] ResQ1 K A),
      (ResK0 K A).mkQ.comp g1 = g.comp (ResK0 K A).mkQ →
      ∃ u : kerTraceSub K A →ₗ[A] kerTraceSub K A,
        ∀ (g0 : ResK0 K A →ₗ[Aᵐᵒᵖ] ResK0 K A),
          (ResK0 K A).subtype.comp g0 = g1.comp (ResK0 K A).subtype →
          ∀ α : ResK0 K A →ₗ[Aᵐᵒᵖ] A, u (piN α) = piN (α.comp g0)) ∧
    (∀ (g : ResM' K A →ₗ[Aᵐᵒᵖ] ResM' K A)
      (g1 g1' : ResQ1 K A →ₗ[Aᵐᵒᵖ] ResQ1 K A)
      (g0 g0' : ResK0 K A →ₗ[Aᵐᵒᵖ] ResK0 K A),
      (ResK0 K A).mkQ.comp g1 = g.comp (ResK0 K A).mkQ →
      (ResK0 K A).mkQ.comp g1' = g.comp (ResK0 K A).mkQ →
      (ResK0 K A).subtype.comp g0 = g1.comp (ResK0 K A).subtype →
      (ResK0 K A).subtype.comp g0' = g1'.comp (ResK0 K A).subtype →
      ∀ α : ResK0 K A →ₗ[Aᵐᵒᵖ] A, piN (α.comp g0) = piN (α.comp g0')) := by
  let dMap : ResK0 K A →ₗ[Aᵐᵒᵖ] ResQ1 K A := (ResK0 K A).subtype
  let dDual : (ResQ1 K A →ₗ[Aᵐᵒᵖ] A) →ₗ[A] (ResK0 K A →ₗ[Aᵐᵒᵖ] A) :=
    { toFun := fun β => β.comp dMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  constructor
  · intro g g1 hg1
    let g0 : ResK0 K A →ₗ[Aᵐᵒᵖ] ResK0 K A :=
      g1.restrict fun x hx => by
        rw [← Submodule.Quotient.mk_eq_zero (ResK0 K A), ← Submodule.mkQ_apply]
        have h1 := LinearMap.congr_fun hg1 x
        change (ResK0 K A).mkQ (g1 x) = g ((ResK0 K A).mkQ x) at h1
        rw [h1, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (ResK0 K A)).mpr hx, map_zero]
    let g0Dual : (ResK0 K A →ₗ[Aᵐᵒᵖ] A) →ₗ[A] (ResK0 K A →ₗ[Aᵐᵒᵖ] A) :=
      { toFun := fun α => α.comp g0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker : LinearMap.ker piN ≤ LinearMap.ker (piN.comp g0Dual) := by
      rw [hpiN_ker]
      rintro _ ⟨β, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      change piN (dDual β |>.comp g0) = 0
      have : (dDual β).comp g0 = dDual (β.comp g1) := LinearMap.ext fun k => rfl
      rw [this]
      exact LinearMap.mem_ker.mp (hpiN_ker.symm ▸ ⟨β.comp g1, rfl⟩)
    let eqPiN := LinearMap.quotKerEquivOfSurjective piN hpiN_surj
    let u : kerTraceSub K A →ₗ[A] kerTraceSub K A :=
      (Submodule.liftQ (LinearMap.ker piN) (piN.comp g0Dual) hker).comp eqPiN.symm.toLinearMap
    refine ⟨u, fun g0' hg0' α => ?_⟩
    have hg0eq : g0' = g0 := LinearMap.ext fun k => Subtype.ext (LinearMap.congr_fun hg0' k)
    subst hg0eq
    have hq : eqPiN.symm (piN α) = (LinearMap.ker piN).mkQ α := by
      apply eqPiN.injective; simp [eqPiN]
    change Submodule.liftQ (LinearMap.ker piN) (piN.comp g0Dual) hker (eqPiN.symm (piN α)) =
      piN (α.comp g0)
    rw [hq]; rfl
  · intro g g1 g1' g0 g0' hg1 hg1' hg0 hg0' α
    have hdiff : ∀ x : ResQ1 K A, (g1 - g1') x ∈ ResK0 K A := fun x => by
      rw [← Submodule.Quotient.mk_eq_zero (ResK0 K A), ← Submodule.mkQ_apply,
        LinearMap.sub_apply, map_sub]
      have h1 := LinearMap.congr_fun hg1 x
      have h2 := LinearMap.congr_fun hg1' x
      change (ResK0 K A).mkQ (g1 x) = g ((ResK0 K A).mkQ x) at h1
      change (ResK0 K A).mkQ (g1' x) = g ((ResK0 K A).mkQ x) at h2
      rw [h1, h2, sub_self]
    let s : ResQ1 K A →ₗ[Aᵐᵒᵖ] ResK0 K A := (g1 - g1').codRestrict (ResK0 K A) hdiff
    have hs : ∀ k : ResK0 K A, g0 k - g0' k = s (dMap k) := fun k => Subtype.ext (by
      have h1 : (g0 k).1 = g1 k.1 := LinearMap.congr_fun hg0 k
      have h2 : (g0' k).1 = g1' k.1 := LinearMap.congr_fun hg0' k
      change (g0 k).1 - (g0' k).1 = g1 k.1 - g1' k.1
      rw [h1, h2])
    rw [← sub_eq_zero, ← map_sub]
    have hα : α.comp g0 - α.comp g0' = dDual (α.comp s) := LinearMap.ext fun k => by
      change α (g0 k) - α (g0' k) = α (s (dMap k))
      rw [← map_sub, hs k]
    rw [hα]
    exact LinearMap.mem_ker.mp (hpiN_ker.symm ▸ ⟨α.comp s, rfl⟩)

/-- Induced `A`-linear endomorphism `Φ` on `kerTraceSub K A` for every `A^e`-endomorphism of
`Ext1DA K A`, preserving the right `A`-action, faithful, and acting by `op z` on `centerToEnd`. -/
lemma exists_phi_of_ext1_end [Module.Finite K A] (hHer : IsLeftHereditary A) :
    ∃ Φ : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) →
        (kerTraceSub K A →ₗ[A] kerTraceSub K A),
      (∀ f g, Φ (f - g) = Φ f - Φ g) ∧
      (∀ (f : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A)) (a : A) (y : kerTraceSub K A),
        (Φ f ⟨MulOpposite.op a • y.1, mem_kerTraceSub_op_smul y.2 a⟩).1 =
          MulOpposite.op a • (Φ f y).1) ∧
      (∀ f, Φ f = 0 → f = 0) ∧
      (∀ (z : Subalgebra.center K A) (y : kerTraceSub K A),
        (Φ (centerToEnd K A z) y).1 = MulOpposite.op z.1 • y.1) := by
  have : Module.Finite K (ResP1 K A) :=
    Module.Finite.of_injective ((ResP1 K A).subtype.restrictScalars K) Subtype.val_injective
  have : Module.Projective A (ResP1 K A) := resP1_projective K A hHer
  have : Module.Projective Aᵐᵒᵖ (ResQ1 K A) := projective_ldual (K := K) (A := A) (P := ResP1 K A)
  let dMap : ResK0 K A →ₗ[Aᵐᵒᵖ] ResQ1 K A := (ResK0 K A).subtype
  let dDual : (ResQ1 K A →ₗ[Aᵐᵒᵖ] A) →ₗ[A] (ResK0 K A →ₗ[Aᵐᵒᵖ] A) :=
    { toFun := fun β => β.comp dMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨piN, hdDual_inj, hpiN_surj, hpiN_ker, hpiN_lAct⟩ := exists_resPiN_data (K := K) hHer
  obtain ⟨hLiftInduce, hLiftIndep⟩ := res_lift_induce_and_indep piN hpiN_surj hpiN_ker
  -- Build `Φ f : kerTraceSub K A →ₗ[A] kerTraceSub K A`:
  have hExPhi : ∀ f : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A),
      ∃ u : kerTraceSub K A →ₗ[A] kerTraceSub K A,
        ∀ (f1 : ResQ1 K A →ₗ[Aᵐᵒᵖ] ResQ1 K A) (f0 : ResK0 K A →ₗ[Aᵐᵒᵖ] ResK0 K A),
          (ResK0 K A).mkQ.comp f1 = (resConjF f).comp (ResK0 K A).mkQ →
          dMap.comp f0 = f1.comp dMap →
          ∀ α : ResK0 K A →ₗ[Aᵐᵒᵖ] A, u (piN α) = piN (α.comp f0) := by
    intro f
    obtain ⟨f1, hf1⟩ := Module.projective_lifting_property (ResK0 K A).mkQ
      ((resConjF f).comp (ResK0 K A).mkQ) (Submodule.mkQ_surjective (ResK0 K A))
    obtain ⟨u, hu⟩ := hLiftInduce (resConjF f) f1 hf1
    let f0 : ResK0 K A →ₗ[Aᵐᵒᵖ] ResK0 K A :=
      f1.restrict fun x hx => by
        rw [← Submodule.Quotient.mk_eq_zero (ResK0 K A), ← Submodule.mkQ_apply]
        have h1 := LinearMap.congr_fun hf1 x
        change (ResK0 K A).mkQ (f1 x) = resConjF f ((ResK0 K A).mkQ x) at h1
        rw [h1, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (ResK0 K A)).mpr hx, map_zero]
    refine ⟨u, fun f1' f0' hf1' hf0' α => ?_⟩
    rw [hu f0 (LinearMap.ext fun _ => rfl) α]
    exact hLiftIndep (resConjF f) f1 f1' f0 f0' hf1 hf1' (LinearMap.ext fun _ => rfl) hf0' α
  choose Φ hΦ using hExPhi
  -- Properties of `Φ`:
  have hΦ_sub : ∀ f g, Φ (f - g) = Φ f - Φ g := by
    intro f g
    obtain ⟨f1, hf1⟩ := Module.projective_lifting_property (ResK0 K A).mkQ
      ((resConjF f).comp (ResK0 K A).mkQ) (Submodule.mkQ_surjective (ResK0 K A))
    obtain ⟨g1, hg1⟩ := Module.projective_lifting_property (ResK0 K A).mkQ
      ((resConjF g).comp (ResK0 K A).mkQ) (Submodule.mkQ_surjective (ResK0 K A))
    let f0 : ResK0 K A →ₗ[Aᵐᵒᵖ] ResK0 K A := f1.restrict fun x hx => by
      rw [← Submodule.Quotient.mk_eq_zero (ResK0 K A), ← Submodule.mkQ_apply]
      have h1 := LinearMap.congr_fun hf1 x
      change (ResK0 K A).mkQ (f1 x) = resConjF f ((ResK0 K A).mkQ x) at h1
      rw [h1, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (ResK0 K A)).mpr hx, map_zero]
    let g0 : ResK0 K A →ₗ[Aᵐᵒᵖ] ResK0 K A := g1.restrict fun x hx => by
      rw [← Submodule.Quotient.mk_eq_zero (ResK0 K A), ← Submodule.mkQ_apply]
      have h1 := LinearMap.congr_fun hg1 x
      change (ResK0 K A).mkQ (g1 x) = resConjF g ((ResK0 K A).mkQ x) at h1
      rw [h1, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (ResK0 K A)).mpr hx, map_zero]
    have hfg1 : (ResK0 K A).mkQ.comp (f1 - g1) = (resConjF (f - g)).comp (ResK0 K A).mkQ :=
      LinearMap.ext fun x => by
        change (ResK0 K A).mkQ (f1 x - g1 x) =
          (resM'EquivExt1 K A).symm ((f - g) (resM'EquivExt1 K A ((ResK0 K A).mkQ x)))
        rw [map_sub, LinearMap.sub_apply, map_sub]
        exact congrArg₂ (· - ·) (LinearMap.congr_fun hf1 x) (LinearMap.congr_fun hg1 x)
    let fg0 : ResK0 K A →ₗ[Aᵐᵒᵖ] ResK0 K A := (f1 - g1).restrict fun x hx => by
      rw [← Submodule.Quotient.mk_eq_zero (ResK0 K A), ← Submodule.mkQ_apply]
      have h1 := LinearMap.congr_fun hfg1 x
      change (ResK0 K A).mkQ ((f1 - g1) x) = resConjF (f - g) ((ResK0 K A).mkQ x) at h1
      rw [h1, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (ResK0 K A)).mpr hx, map_zero]
    apply LinearMap.ext; intro y
    obtain ⟨α, rfl⟩ := hpiN_surj y
    rw [LinearMap.sub_apply, hΦ (f - g) (f1 - g1) fg0 hfg1
      (LinearMap.ext fun _ => rfl) α,
      hΦ f f1 f0 hf1 (LinearMap.ext fun _ => rfl) α,
      hΦ g g1 g0 hg1 (LinearMap.ext fun _ => rfl) α, ← map_sub]
    congr 1
    exact LinearMap.ext fun k => by
      have hsub : fg0 k = f0 k - g0 k := Subtype.ext rfl
      change α (fg0 k) = α (f0 k) - α (g0 k)
      rw [hsub]
      have hcancel : f0 k - g0 k + g0 k = f0 k := Subtype.ext (sub_add_cancel (f0 k).1 (g0 k).1)
      have hadd : α (f0 k - g0 k) + α (g0 k) = α (f0 k) := by rw [← map_add, hcancel]
      exact eq_sub_of_add_eq hadd
  have hΦ_op_smul : ∀ (f : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A)) (a : A)
      (y : kerTraceSub K A),
      (Φ f ⟨MulOpposite.op a • y.1, mem_kerTraceSub_op_smul y.2 a⟩).1 =
        MulOpposite.op a • (Φ f y).1 := by
    intro f a y
    obtain ⟨α, rfl⟩ := hpiN_surj y
    obtain ⟨f1, hf1⟩ := Module.projective_lifting_property (ResK0 K A).mkQ
      ((resConjF f).comp (ResK0 K A).mkQ) (Submodule.mkQ_surjective (ResK0 K A))
    let f0 : ResK0 K A →ₗ[Aᵐᵒᵖ] ResK0 K A := f1.restrict fun x hx => by
      rw [← Submodule.Quotient.mk_eq_zero (ResK0 K A), ← Submodule.mkQ_apply]
      have h1 := LinearMap.congr_fun hf1 x
      change (ResK0 K A).mkQ (f1 x) = resConjF f ((ResK0 K A).mkQ x) at h1
      rw [h1, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (ResK0 K A)).mpr hx, map_zero]
    have hLmk : (ResK0 K A).mkQ.comp (resQ1LAct a) = (resM'LAct a).comp (ResK0 K A).mkQ :=
      LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, resM'LAct, Submodule.mkQ_apply, Submodule.mapQ_apply]
    have hcomm : (resConjF f).comp (resM'LAct a) = (resM'LAct a).comp (resConjF f) :=
      LinearMap.ext fun m => resConjF_lAct f a m
    have h1 : (ResK0 K A).mkQ.comp (f1.comp (resQ1LAct a)) =
        ((resConjF f).comp (resM'LAct a)).comp (ResK0 K A).mkQ := by
      rw [← LinearMap.comp_assoc, hf1, LinearMap.comp_assoc, hLmk, ← LinearMap.comp_assoc]
    have h2 : (ResK0 K A).mkQ.comp ((resQ1LAct a).comp f1) =
        ((resConjF f).comp (resM'LAct a)).comp (ResK0 K A).mkQ := by
      rw [← LinearMap.comp_assoc, hLmk, LinearMap.comp_assoc, hf1, ← LinearMap.comp_assoc, hcomm]
    have hpa : (⟨MulOpposite.op a • (piN α).1, mem_kerTraceSub_op_smul (piN α).2 a⟩ :
        kerTraceSub K A) = piN (α.comp (resK0LAct a)) := Subtype.ext (hpiN_lAct a α).symm
    rw [hpa, hΦ f f1 f0 hf1 (LinearMap.ext fun _ => rfl) (α.comp (resK0LAct a)),
      hΦ f f1 f0 hf1 (LinearMap.ext fun _ => rfl) α, ← hpiN_lAct a (α.comp f0)]
    exact congrArg Subtype.val
      (hLiftIndep ((resConjF f).comp (resM'LAct a))
        ((resQ1LAct a).comp f1) (f1.comp (resQ1LAct a))
        ((resK0LAct a).comp f0) (f0.comp (resK0LAct a))
        h2 h1 (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl) α)
  have hΦ_eq_zero : ∀ f, Φ f = 0 → f = 0 := by
    intro f h0
    obtain ⟨f1, hf1⟩ := Module.projective_lifting_property (ResK0 K A).mkQ
      ((resConjF f).comp (ResK0 K A).mkQ) (Submodule.mkQ_surjective (ResK0 K A))
    let f0 : ResK0 K A →ₗ[Aᵐᵒᵖ] ResK0 K A := f1.restrict fun x hx => by
      rw [← Submodule.Quotient.mk_eq_zero (ResK0 K A), ← Submodule.mkQ_apply]
      have h1 := LinearMap.congr_fun hf1 x
      change (ResK0 K A).mkQ (f1 x) = resConjF f ((ResK0 K A).mkQ x) at h1
      rw [h1, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (ResK0 K A)).mpr hx, map_zero]
    have hRange : ∀ α : ResK0 K A →ₗ[Aᵐᵒᵖ] A, α.comp f0 ∈ LinearMap.range dDual := fun α => by
      rw [← hpiN_ker, LinearMap.mem_ker, ← hΦ f f1 f0 hf1 (LinearMap.ext fun _ => rfl) α, h0]
      rfl
    obtain ⟨s, hds⟩ := exists_factor_through_resK0 (K := K) hHer f1 f0
      (LinearMap.ext fun _ => rfl) hdDual_inj hRange
    apply LinearMap.ext; intro x
    let m := (resM'EquivExt1 K A).symm x
    obtain ⟨q, hq⟩ := Submodule.mkQ_surjective (ResK0 K A) m
    have hfx : (resM'EquivExt1 K A).symm (f x) = resConjF f m :=
      congrArg (fun y => (resM'EquivExt1 K A).symm (f y))
        ((resM'EquivExt1 K A).apply_symm_apply x).symm
    apply (resM'EquivExt1 K A).symm.injective
    have h3 : (ResK0 K A).mkQ (f1 q) = resConjF f ((ResK0 K A).mkQ q) := LinearMap.congr_fun hf1 q
    have h4 : (ResK0 K A).mkQ (s q).1 = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact (s q).2
    have h5 : (s q).1 = f1 q := LinearMap.congr_fun hds q
    exact hfx.trans ((congrArg (resConjF f) hq.symm).trans
      (h3.symm.trans ((congrArg (ResK0 K A).mkQ h5.symm).trans
        (h4.trans (map_zero (resM'EquivExt1 K A).symm).symm))))
  have hΦ_center : ∀ (z : Subalgebra.center K A) (y : kerTraceSub K A),
      (Φ (centerToEnd K A z) y).1 = MulOpposite.op z.1 • y.1 := by
    intro z y
    obtain ⟨α, rfl⟩ := hpiN_surj y
    have hLmk : (ResK0 K A).mkQ.comp (resQ1LAct z.1) =
        (resConjF (centerToEnd K A z)).comp (ResK0 K A).mkQ := by
      rw [resConjF_center z]
      exact LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, resM'LAct, Submodule.mkQ_apply, Submodule.mapQ_apply]
    rw [hΦ (centerToEnd K A z) (resQ1LAct z.1) (resK0LAct z.1) hLmk
      (LinearMap.ext fun _ => rfl) α, hpiN_lAct]
  exact ⟨Φ, hΦ_sub, hΦ_op_smul, hΦ_eq_zero, hΦ_center⟩

/-- Main output of Section 3: injective map `End_{A^e}(Ext1DA K A) → A ⧸ traceIdeal K A`
landing in the center modulo `traceIdeal K A` and extending `centerToEnd K A`. -/
lemma exists_center_quot_inj [Module.Finite K A] (hHer : IsLeftHereditary A) :
    ∃ Θ : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) → (A ⧸ traceIdeal K A),
      Function.Injective Θ ∧
      (∀ f, ∃ a0 : A, (traceIdeal K A).mkQ a0 = Θ f ∧
        ∀ x : A, a0 * x - x * a0 ∈ traceIdeal K A) ∧
      (∀ z : Subalgebra.center K A, Θ (centerToEnd K A z) = (traceIdeal K A).mkQ z.1) := by
  obtain ⟨Φ, hΦ_sub, hΦ_op_smul, hΦ_eq_zero, hΦ_center⟩ := exists_phi_of_ext1_end (K := K) hHer
  -- Construct `Θ` by extending `d ↦ (Φ f d).1.val 1` from `kerTraceSub` to `D(A)`:
  let ev := Module.evalEquiv K A
  have hExA0 : ∀ f : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A),
      ∃ a0 : A, ∀ d : kerTraceSub K A, d.1.val a0 = (Φ f d).1.val 1 := fun f => by
    let lam0 : kerTraceSub K A →ₗ[K] K :=
      { toFun := fun d => (Φ f d).1.val 1
        map_add' := fun d₁ d₂ => by simp [map_add]
        map_smul' := fun r d => by
          have : Φ f (r • d) = r • Φ f d := by
            rw [← algebraMap_smul A r d, map_smul, algebraMap_smul]
          change (Φ f (r • d)).1.val 1 = r • (Φ f d).1.val 1
          rw [this]; rfl }
    obtain ⟨Λ, hΛ⟩ := extend_k_linear (K := K) ((kerTraceSub K A).subtype.restrictScalars K)
      Subtype.val_injective lam0
    refine ⟨ev.symm (Λ.comp (DualMod.valEquiv K A).symm.toLinearMap), fun d => ?_⟩
    have h1 := LinearMap.congr_fun (ev.apply_symm_apply
      (Λ.comp (DualMod.valEquiv K A).symm.toLinearMap)) d.1.val
    change d.1.val (ev.symm _) = Λ d.1 at h1
    rw [h1]
    exact LinearMap.congr_fun hΛ d
  choose a0Of ha0Of using hExA0
  let Θ : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) → (A ⧸ traceIdeal K A) :=
    fun f => (traceIdeal K A).mkQ (a0Of f)
  have ha0_eq_left : ∀ f (x : A) (d : kerTraceSub K A),
      d.1.val (a0Of f * x) = (Φ f d).1.val x := fun f x d => by
    have h1 := ha0Of f (x • d)
    change (x • d.1).val (a0Of f) = (Φ f (x • d)).1.val 1 at h1
    rw [map_smul] at h1
    change d.1.val (a0Of f * x) = (Φ f d).1.val (1 * x) at h1
    rw [one_mul] at h1
    exact h1
  have ha0_eq_right : ∀ f (x : A) (d : kerTraceSub K A),
      d.1.val (x * a0Of f) = (Φ f d).1.val x := fun f x d => by
    let d' : kerTraceSub K A := ⟨MulOpposite.op x • d.1, mem_kerTraceSub_op_smul d.2 x⟩
    have h1 := ha0Of f d'
    change d.1.val (x * a0Of f) = (Φ f d').1.val 1 at h1
    rw [hΦ_op_smul f x d] at h1
    change d.1.val (x * a0Of f) = (Φ f d).1.val (x * 1) at h1
    rw [mul_one] at h1
    exact h1
  refine ⟨Θ, ?_, ?_, ?_⟩
  · intro f g hfg
    have hmem : a0Of f - a0Of g ∈ traceIdeal K A := by
      rw [← Submodule.Quotient.mk_eq_zero (traceIdeal K A), ← Submodule.mkQ_apply, map_sub,
        sub_eq_zero]
      exact hfg
    have hPhi0 : Φ (f - g) = 0 := by
      rw [hΦ_sub]
      apply LinearMap.ext; intro d
      apply Subtype.ext; apply DualMod.ext; apply LinearMap.ext; intro x
      change (Φ f d).1.val x - (Φ g d).1.val x = 0
      rw [← ha0_eq_left f x d, ← ha0_eq_left g x d, ← map_sub, ← sub_mul]
      exact (mem_traceIdeal_iff_annihilates _).mp (mem_traceIdeal_mul hmem x) d.1 d.2
    exact sub_eq_zero.mp (hΦ_eq_zero (f - g) hPhi0)
  · intro f
    refine ⟨a0Of f, rfl, fun x => ?_⟩
    rw [mem_traceIdeal_iff_annihilates]
    intro d hd
    rw [map_sub, ha0_eq_left f x ⟨d, hd⟩, ha0_eq_right f x ⟨d, hd⟩, sub_self]
  · intro z
    change (traceIdeal K A).mkQ (a0Of (centerToEnd K A z)) = (traceIdeal K A).mkQ z.1
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      mem_traceIdeal_iff_annihilates]
    intro d hd
    rw [map_sub, ha0Of (centerToEnd K A z) ⟨d, hd⟩, hΦ_center z ⟨d, hd⟩]
    change d.val (z.1 * 1) - d.val z.1 = 0
    rw [mul_one, sub_self]

end Section3ReflexivityAndTheta


section Section4ConnectedCase

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

/-- `K`-dual right `A`-module of a left `A`-module `X`. -/
structure KDualR (K A X : Type) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module K X] [Module A X] where
  val : X →ₗ[K] K

lemma KDualR.ext {X : Type} [AddCommGroup X] [Module K X] [Module A X]
    {f g : KDualR K A X} (h : f.val = g.val) : f = g := by
  cases f; cases g; cases h; rfl

section KDualRInst
variable {X : Type} [AddCommGroup X] [Module K X] [Module A X] [IsScalarTower K A X]

instance : AddCommGroup (KDualR K A X) where
  add f g := ⟨f.val + g.val⟩
  zero := ⟨0⟩
  neg f := ⟨-f.val⟩
  sub f g := ⟨f.val - g.val⟩
  nsmul n f := ⟨n • f.val⟩
  zsmul z f := ⟨z • f.val⟩
  add_assoc a b c := KDualR.ext (add_assoc _ _ _)
  zero_add a := KDualR.ext (zero_add _)
  add_zero a := KDualR.ext (add_zero _)
  add_comm a b := KDualR.ext (add_comm _ _)
  neg_add_cancel a := KDualR.ext (neg_add_cancel _)
  sub_eq_add_neg a b := KDualR.ext (sub_eq_add_neg _ _)
  nsmul_zero a := KDualR.ext (zero_nsmul _)
  nsmul_succ n a := KDualR.ext (succ_nsmul _ _)
  zsmul_zero' a := KDualR.ext (zero_zsmul _)
  zsmul_succ' n a := KDualR.ext (by
    change (Int.ofNat n.succ) • a.val = (Int.ofNat n) • a.val + a.val
    simp [add_smul, add_comm])
  zsmul_neg' n a := KDualR.ext (by
    change (Int.negSucc n) • a.val = -((Int.ofNat n.succ) • a.val)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])

instance : Module K (KDualR K A X) where
  smul r f := ⟨r • f.val⟩
  one_smul f := KDualR.ext (one_smul K f.val)
  mul_smul r s f := KDualR.ext (mul_smul r s f.val)
  smul_zero r := KDualR.ext (smul_zero r)
  smul_add r f g := KDualR.ext (smul_add r f.val g.val)
  add_smul r s f := KDualR.ext (add_smul r s f.val)
  zero_smul f := KDualR.ext (zero_smul K f.val)

instance : Module Aᵐᵒᵖ (KDualR K A X) where
  smul b f :=
    ⟨{ toFun := fun x => f.val (b.unop • x)
       map_add' := fun x y => by rw [smul_add, map_add]
       map_smul' := fun r x => by
         have h1 : b.unop • (r • x) = r • (b.unop • x) := by
           rw [← algebraMap_smul A r x, ← algebraMap_smul A r, ← mul_smul, ← mul_smul,
             Algebra.commutes]
         rw [h1, map_smul]; rfl }⟩
  one_smul f := KDualR.ext (LinearMap.ext fun x => by
    change f.val ((1 : A) • x) = f.val x; rw [one_smul])
  mul_smul b₁ b₂ f := KDualR.ext (LinearMap.ext fun x => by
    change f.val ((b₂.unop * b₁.unop) • x) = f.val (b₂.unop • (b₁.unop • x))
    rw [mul_smul])
  smul_zero b := KDualR.ext (LinearMap.ext fun _ => rfl)
  smul_add b f g := KDualR.ext (LinearMap.ext fun _ => rfl)
  add_smul b₁ b₂ f := KDualR.ext (LinearMap.ext fun x => by
    change f.val ((b₁.unop + b₂.unop) • x) = _
    rw [add_smul, map_add]; rfl)
  zero_smul f := KDualR.ext (LinearMap.ext fun x => by
    change f.val ((0 : A) • x) = 0; rw [zero_smul, map_zero])

instance : IsScalarTower K Aᵐᵒᵖ (KDualR K A X) where
  smul_assoc r b f := KDualR.ext (LinearMap.ext fun x => by
    change f.val ((r • b.unop) • x) = r • f.val (b.unop • x)
    rw [smul_assoc, map_smul])

end KDualRInst

/-- If a right `A`-module `E` is a quotient of `Fin m → DualMod K A`, it is right-injective. -/
lemma isRightInj_of_surj_pi_dualMod [Module.Finite K A] (hHer : IsLeftHereditary A)
    {E : Type} [AddCommGroup E] [Module Aᵐᵒᵖ E] (m : ℕ)
    (p : (Fin m → DualMod K A) →ₗ[Aᵐᵒᵖ] E) (hp : Function.Surjective p) :
    IsRightInj K A E := by
  let qEquiv : ((Fin m → DualMod K A) ⧸ LinearMap.ker p) ≃ₗ[Aᵐᵒᵖ] E :=
    LinearMap.quotKerEquivOfSurjective p hp
  intro U V _ _ _ _ _ _ _ _ _ i hi g
  obtain ⟨G, hG⟩ := isRightInj_quot_pi_dualMod hHer m (LinearMap.ker p) i hi
    (qEquiv.symm.toLinearMap.comp g)
  refine ⟨qEquiv.toLinearMap.comp G, LinearMap.ext fun u => ?_⟩
  have h1 := LinearMap.congr_fun hG u
  change G (i u) = qEquiv.symm (g u) at h1
  change qEquiv (G (i u)) = g u
  rw [h1, qEquiv.apply_symm_apply]

/-- Over a field `K`, a finite-dimensional vector space of `finrank = 0` is a `Subsingleton`. -/
lemma subsingleton_of_finrank_eq_zero {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (h0 : Module.finrank K V = 0) : Subsingleton V := by
  have hall := (Module.finrank_eq_zero_iff (R := K)).mp h0
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  obtain ⟨a, ha, hax⟩ := hall (x - y)
  exact (smul_eq_zero.mp hax).resolve_left ha

/-- For a non-semisimple f.d. hereditary algebra `A`, `traceIdeal K A ≠ ⊤`. -/
lemma traceIdeal_ne_top [Module.Finite K A] (hHer : IsLeftHereditary A)
    (hNonSS : ¬ IsSemisimpleRing A) : traceIdeal K A ≠ ⊤ := by
  intro htop
  have h1mem : (1 : A) ∈ traceIdeal K A := by rw [htop]; trivial
  rw [traceIdeal, Submodule.mem_iSup_iff_exists_finset] at h1mem
  obtain ⟨s, hs⟩ := h1mem
  rw [Submodule.mem_iSup_finset_iff_exists_sum] at hs
  obtain ⟨μ, hsum⟩ := hs
  let m := s.card
  let eFin : Fin m ≃ s := s.equivFin.symm
  let gFin : Fin m → (DualMod K A →ₗ[Aᵐᵒᵖ] A) := fun i => (eFin i).1
  let dFin : Fin m → DualMod K A := fun i => Classical.choose (μ (eFin i).1).2
  have hdFin : ∀ i : Fin m, gFin i (dFin i) = (μ (eFin i).1).1 := fun i =>
    Classical.choose_spec (μ (eFin i).1).2
  have hsum1 : ∑ i : Fin m, gFin i (dFin i) = 1 := by
    simp_rw [hdFin]
    have hbij : ∑ i : Fin m, (μ (eFin i).1).1 = ∑ x ∈ s, (μ x).1 := by
      rw [← Finset.sum_attach s (fun x => (μ x).1)]
      exact Equiv.sum_comp eFin (fun x : s => (μ x.1).1)
    rw [hbij, hsum]
  let G : (Fin m → DualMod K A) →ₗ[Aᵐᵒᵖ] A :=
    { toFun := fun v => ∑ i : Fin m, gFin i (v i)
      map_add' := fun v w => by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun b v => by simp [map_smul, Finset.smul_sum] }
  have hGsurj : Function.Surjective G := fun a =>
    ⟨fun i => MulOpposite.op a • dFin i, by
      change ∑ i : Fin m, gFin i (MulOpposite.op a • dFin i) = a
      simp_rw [map_smul]
      change ∑ i : Fin m, gFin i (dFin i) * a = a
      rw [← Finset.sum_mul, hsum1, one_mul]⟩
  -- Every f.d. right `A`-module is right-injective:
  have hAllInj : ∀ (X : Type) [AddCommGroup X] [Module K X] [Module Aᵐᵒᵖ X]
      [IsScalarTower K Aᵐᵒᵖ X] [Module.Finite K X], IsRightInj K A X := by
    intro X _ _ _ _ _
    obtain ⟨k, p, hp⟩ := exists_surj_pi_fin_right (K := K) (A := A) (V := X)
    let eKM : Fin (k * m) ≃ Fin k × Fin m := finProdFinEquiv.symm
    let Q : (Fin (k * m) → DualMod K A) →ₗ[Aᵐᵒᵖ] X :=
      { toFun := fun v => p (fun j => G (fun l => v (eKM.symm (j, l))))
        map_add' := fun v w => by
          have : (fun j => G (fun l => (v + w) (eKM.symm (j, l)))) =
              (fun j => G (fun l => v (eKM.symm (j, l)))) +
              (fun j => G (fun l => w (eKM.symm (j, l)))) := funext fun j => map_add G _ _
          rw [this, map_add]
        map_smul' := fun b v => by
          have : (fun j => G (fun l => (b • v) (eKM.symm (j, l)))) =
              b • (fun j => G (fun l => v (eKM.symm (j, l)))) := funext fun j => map_smul G b _
          rw [this, map_smul]; rfl }
    have hQsurj : Function.Surjective Q := fun x => by
      obtain ⟨c, rfl⟩ := hp x
      have hGex : ∀ j : Fin k, ∃ w : Fin m → DualMod K A, G w = c j := fun j => hGsurj (c j)
      choose w hw using hGex
      refine ⟨fun idx => w (eKM idx).1 (eKM idx).2, ?_⟩
      change p (fun j => G (fun l => w (eKM (eKM.symm (j, l))).1 (eKM (eKM.symm (j, l))).2)) = p c
      congr 1; funext j; simp [hw j]
    intro U V _ _ _ _ _ _ _ _ _ i hi g
    exact isRightInj_of_surj_pi_dualMod (K := K) (A := A) hHer (k * m) Q hQsurj i hi g
  -- Deduce `IsSemisimpleRing A` by showing every left ideal `I : Ideal A` has a complement:
  apply hNonSS
  rw [IsSemisimpleRing, isSemisimpleModule_iff]
  refine ⟨fun I => ?_⟩
  have : Module.Finite K I :=
    Module.Finite.of_injective (I.subtype.restrictScalars K) Subtype.val_injective
  let π : DualMod K A →ₗ[Aᵐᵒᵖ] KDualR K A I :=
    { toFun := fun d => ⟨d.val.comp (I.subtype.restrictScalars K)⟩
      map_add' := fun _ _ => KDualR.ext (LinearMap.ext fun _ => rfl)
      map_smul' := fun b d => KDualR.ext (LinearMap.ext fun x => rfl) }
  have hπsurj : Function.Surjective π := fun f => by
    obtain ⟨G', hG'⟩ := extend_k_linear (I.subtype.restrictScalars K) Subtype.val_injective f.val
    exact ⟨⟨G'⟩, KDualR.ext hG'⟩
  let W : Submodule Aᵐᵒᵖ (DualMod K A) := LinearMap.ker π
  have : Module.Finite K W :=
    Module.Finite.of_injective (W.subtype.restrictScalars K) Subtype.val_injective
  obtain ⟨r, hr⟩ := hAllInj W W.subtype Subtype.val_injective LinearMap.id
  let q : DualMod K A →ₗ[Aᵐᵒᵖ] DualMod K A := LinearMap.id - W.subtype.comp r
  have hkerq : LinearMap.ker π ≤ LinearMap.ker q := fun d hd => by
    rw [LinearMap.mem_ker]
    change d - (r d).1 = 0
    have h1 := LinearMap.congr_fun hr ⟨d, hd⟩
    change r d = ⟨d, hd⟩ at h1
    rw [h1, sub_self]
  let eqπ := LinearMap.quotKerEquivOfSurjective π hπsurj
  let σ : KDualR K A I →ₗ[Aᵐᵒᵖ] DualMod K A :=
    (Submodule.liftQ (LinearMap.ker π) q hkerq).comp eqπ.symm.toLinearMap
  have hπσ : ∀ f : KDualR K A I, π (σ f) = f := fun f => by
    obtain ⟨d, rfl⟩ := hπsurj f
    have hq : eqπ.symm (π d) = (LinearMap.ker π).mkQ d := by
      apply eqπ.injective; simp [eqπ]
    change π (Submodule.liftQ (LinearMap.ker π) q hkerq (eqπ.symm (π d))) = π d
    rw [hq]
    change π (d - (r d).1) = π d
    rw [map_sub, LinearMap.mem_ker.mp (r d).2, sub_zero]
  let evI := Module.evalEquiv K I
  let ρ : A →ₗ[A] I :=
    { toFun := fun a => evI.symm
        { toFun := fun ψ => (σ ⟨ψ⟩).val a
          map_add' := fun ψ₁ ψ₂ => by
            have : (⟨ψ₁ + ψ₂⟩ : KDualR K A I) = ⟨ψ₁⟩ + ⟨ψ₂⟩ := rfl
            rw [this, map_add, DualMod.add_val]
          map_smul' := fun k ψ => by
            have : (⟨k • ψ⟩ : KDualR K A I) = k • ⟨ψ⟩ := rfl
            rw [this, ← algebraMap_smul Aᵐᵒᵖ k, map_smul, algebraMap_smul]; rfl }
      map_add' := fun a₁ a₂ => by
        apply evI.injective; rw [evI.apply_symm_apply, map_add, evI.apply_symm_apply,
          evI.apply_symm_apply]
        apply LinearMap.ext; intro ψ; exact map_add (σ ⟨ψ⟩).val a₁ a₂
      map_smul' := fun c a => by
        apply evI.injective; rw [evI.apply_symm_apply]
        apply LinearMap.ext; intro ψ
        change (σ ⟨ψ⟩).val (c * a) = ψ (c • evI.symm _)
        have h1 : (σ ⟨ψ⟩).val (c * a) = (MulOpposite.op c • σ ⟨ψ⟩).val a := rfl
        rw [h1, ← map_smul σ (MulOpposite.op c) ⟨ψ⟩]
        have h2 : evI (evI.symm
            { toFun := fun ψ => (σ ⟨ψ⟩).val a
              map_add' := fun ψ₁ ψ₂ => by
                have : (⟨ψ₁ + ψ₂⟩ : KDualR K A I) = ⟨ψ₁⟩ + ⟨ψ₂⟩ := rfl
                rw [this, map_add, DualMod.add_val]
              map_smul' := fun k ψ => by
                have : (⟨k • ψ⟩ : KDualR K A I) = k • ⟨ψ⟩ := rfl
                rw [this, ← algebraMap_smul Aᵐᵒᵖ k, map_smul, algebraMap_smul]; rfl })
            (MulOpposite.op c • (⟨ψ⟩ : KDualR K A I)).val =
            (σ (MulOpposite.op c • ⟨ψ⟩)).val a := by
          rw [evI.apply_symm_apply]; rfl
        rw [← h2]; rfl }
  have hρI : ∀ x : I, ρ x.1 = x := fun x => by
    apply evI.injective; apply LinearMap.ext; intro ψ
    change evI (evI.symm _) ψ = ψ x
    rw [evI.apply_symm_apply]
    change (σ ⟨ψ⟩).val x.1 = ψ x
    have := congrArg KDualR.val (hπσ ⟨ψ⟩)
    exact LinearMap.congr_fun this x
  refine ⟨LinearMap.ker ρ, ?_⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    intro a ⟨haI, haK⟩
    have h0 : ρ a = 0 := LinearMap.mem_ker.mp haK
    have h1 := hρI ⟨a, haI⟩
    change ρ a = ⟨a, haI⟩ at h1
    rw [h0] at h1
    exact congrArg Subtype.val h1.symm
  · rw [eq_top_iff]
    intro a _
    have hsplit : a = (ρ a).1 + (a - (ρ a).1) := (add_sub_cancel _ _).symm
    rw [hsplit]
    refine Submodule.add_mem_sup (ρ a).2 ?_
    rw [LinearMap.mem_ker, map_sub, hρI (ρ a), sub_self]

/-- Every right `A`-submodule of a f.d. right `A`-module is finite-dimensional over `K`. -/
lemma finite_k_submodule_right {M : Type} [AddCommGroup M] [Module K M] [Module Aᵐᵒᵖ M]
    [IsScalarTower K Aᵐᵒᵖ M] [Module.Finite K M] (U : Submodule Aᵐᵒᵖ M) :
    Module.Finite K U :=
  Module.Finite.of_injective (U.subtype.restrictScalars K) Subtype.val_injective

/-- Orthogonal idempotent decomposition of any idempotent `e : A` into indecomposable right
submodules `q_t * A`. -/
lemma exists_orth_idem_decomp [Module.Finite K A] :
    ∀ (n : ℕ) (e : A), e * e = e →
      Module.finrank K (Submodule.span Aᵐᵒᵖ ({e} : Set A)) ≤ n →
      ∃ (k : ℕ) (q : Fin k → A),
        (∀ t, q t ≠ 0) ∧
        (∀ t, q t * q t = q t) ∧
        (∀ s t, s ≠ t → q s * q t = 0) ∧
        (∀ t, e * q t = q t ∧ q t * e = q t) ∧
        (∑ t : Fin k, q t = e) ∧
        (∀ t, IsIndecomposable Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ ({q t} : Set A)))
  | 0, e, he, hle => by
      have he0 : e = 0 := by
        have : Module.Finite K (Submodule.span Aᵐᵒᵖ ({e} : Set A)) := finite_k_submodule_right _
        have hbot : Submodule.span Aᵐᵒᵖ ({e} : Set A) = ⊥ := by
          have h0 : Module.finrank K (Submodule.span Aᵐᵒᵖ ({e} : Set A)) = 0 :=
            Nat.eq_zero_of_le_zero hle
          have hsub : Subsingleton (Submodule.span Aᵐᵒᵖ ({e} : Set A)) :=
            subsingleton_of_finrank_eq_zero h0
          rw [eq_bot_iff]; intro x hx
          exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Submodule.span Aᵐᵒᵖ {e}) 0)
        have hmem : e ∈ Submodule.span Aᵐᵒᵖ ({e} : Set A) := Submodule.subset_span rfl
        rw [hbot] at hmem
        exact hmem
      refine ⟨0, Fin.elim0, fun t => Fin.elim0 t, fun t => Fin.elim0 t,
        fun s => Fin.elim0 s, fun t => Fin.elim0 t, by simp [he0], fun t => Fin.elim0 t⟩
  | n + 1, e, he, hle => by
      by_cases he0 : e = 0
      · refine ⟨0, Fin.elim0, fun t => Fin.elim0 t, fun t => Fin.elim0 t,
          fun s => Fin.elim0 s, fun t => Fin.elim0 t, by simp [he0], fun t => Fin.elim0 t⟩
      · let E : Submodule Aᵐᵒᵖ A := Submodule.span Aᵐᵒᵖ ({e} : Set A)
        have : Module.Finite K E := finite_k_submodule_right E
        have hEnt : Nontrivial E := ⟨⟨e, Submodule.subset_span rfl⟩, 0,
          fun h => he0 (congrArg Subtype.val h)⟩
        have hEmem : ∀ x : A, x ∈ E ↔ e * x = x := fun x => by
          constructor
          · intro hx
            rw [Submodule.mem_span_singleton] at hx
            obtain ⟨b, rfl⟩ := hx
            change e * (e * b.unop) = e * b.unop
            rw [← mul_assoc, he]
          · intro hx
            rw [Submodule.mem_span_singleton]
            exact ⟨MulOpposite.op x, hx⟩
        by_cases hInd : IsIndecomposable Aᵐᵒᵖ E
        · refine ⟨1, fun _ => e, fun _ => he0, fun _ => he,
            fun s t hst => (hst (Subsingleton.elim s t)).elim,
            fun _ => ⟨he, he⟩, by simp, fun _ => hInd⟩
        · have hnot : ¬ (∀ U V : Submodule Aᵐᵒᵖ E, U ⊓ V = ⊥ → U ⊔ V = ⊤ → U = ⊥ ∨ V = ⊥) :=
            fun h => hInd ⟨hEnt, h⟩
          push Not at hnot
          obtain ⟨U, V, hUVinf, hUVsup, hUne, hVne⟩ := hnot
          have heSup : (⟨e, Submodule.subset_span rfl⟩ : E) ∈ U ⊔ V := by rw [hUVsup]; trivial
          rw [Submodule.mem_sup] at heSup
          obtain ⟨u0, hu0, v0, hv0, huv0⟩ := heSup
          let u : E := MulOpposite.op e • u0
          let v : E := MulOpposite.op e • v0
          have huU : u ∈ U := U.smul_mem (MulOpposite.op e) hu0
          have hvV : v ∈ V := V.smul_mem (MulOpposite.op e) hv0
          have huv : u.1 + v.1 = e := by
            have h1 : u + v = MulOpposite.op e • (⟨e, Submodule.subset_span rfl⟩ : E) := by
              rw [← huv0, smul_add]
            have h2 := congrArg Subtype.val h1
            change u.1 + v.1 = e * e at h2
            rw [he] at h2
            exact h2
          have hue : u.1 * e = u.1 := by
            change (u0.1 * e) * e = u0.1 * e; rw [mul_assoc, he]
          have hve : v.1 * e = v.1 := by
            change (v0.1 * e) * e = v0.1 * e; rw [mul_assoc, he]
          have heu : e * u.1 = u.1 := (hEmem u.1).mp u.2
          have hev : e * v.1 = v.1 := (hEmem v.1).mp v.2
          have huu_vu : u.1 * u.1 = u.1 ∧ v.1 * u.1 = 0 := by
            have hmem1 : (⟨u.1 - u.1 * u.1,
                E.sub_mem u.2 (E.smul_mem (MulOpposite.op u.1) u.2)⟩ : E) ∈ U :=
              U.sub_mem huU (U.smul_mem (MulOpposite.op u.1) huU)
            have hmem2 : (⟨v.1 * u.1, E.smul_mem (MulOpposite.op u.1) v.2⟩ : E) ∈ V :=
              V.smul_mem (MulOpposite.op u.1) hvV
            have heq : u.1 - u.1 * u.1 = v.1 * u.1 := by
              have : u.1 * u.1 + v.1 * u.1 = u.1 := by rw [← add_mul, huv, heu]
              exact sub_eq_of_eq_add' this.symm
            have hzero : (⟨v.1 * u.1, E.smul_mem (MulOpposite.op u.1) v.2⟩ : E) = 0 := by
              have hEqE : (⟨v.1 * u.1, E.smul_mem (MulOpposite.op u.1) v.2⟩ : E) =
                  ⟨u.1 - u.1 * u.1, E.sub_mem u.2 (E.smul_mem (MulOpposite.op u.1) u.2)⟩ :=
                Subtype.ext heq.symm
              have hinf : (⟨v.1 * u.1, E.smul_mem (MulOpposite.op u.1) v.2⟩ : E) ∈ U ⊓ V :=
                ⟨hEqE ▸ hmem1, hmem2⟩
              rw [hUVinf] at hinf; exact hinf
            have hvu : v.1 * u.1 = 0 := congrArg Subtype.val hzero
            exact ⟨sub_eq_zero.mp (heq.trans hvu) |>.symm, hvu⟩
          have hvv_uv : v.1 * v.1 = v.1 ∧ u.1 * v.1 = 0 := by
            have hmem1 : (⟨v.1 - v.1 * v.1,
                E.sub_mem v.2 (E.smul_mem (MulOpposite.op v.1) v.2)⟩ : E) ∈ V :=
              V.sub_mem hvV (V.smul_mem (MulOpposite.op v.1) hvV)
            have hmem2 : (⟨u.1 * v.1, E.smul_mem (MulOpposite.op v.1) u.2⟩ : E) ∈ U :=
              U.smul_mem (MulOpposite.op v.1) huU
            have heq : v.1 - v.1 * v.1 = u.1 * v.1 := by
              have : u.1 * v.1 + v.1 * v.1 = v.1 := by rw [← add_mul, huv, hev]
              exact sub_eq_of_eq_add this.symm
            have hzero : (⟨u.1 * v.1, E.smul_mem (MulOpposite.op v.1) u.2⟩ : E) = 0 := by
              have hEqE : (⟨u.1 * v.1, E.smul_mem (MulOpposite.op v.1) u.2⟩ : E) =
                  ⟨v.1 - v.1 * v.1, E.sub_mem v.2 (E.smul_mem (MulOpposite.op v.1) v.2)⟩ :=
                Subtype.ext heq.symm
              have hinf : (⟨u.1 * v.1, E.smul_mem (MulOpposite.op v.1) u.2⟩ : E) ∈ U ⊓ V :=
                ⟨hmem2, hEqE ▸ hmem1⟩
              rw [hUVinf] at hinf; exact hinf
            have huv0' : u.1 * v.1 = 0 := congrArg Subtype.val hzero
            exact ⟨sub_eq_zero.mp (heq.trans huv0') |>.symm, huv0'⟩
          -- Show `U.map E.subtype = span {u.1}` and `V.map E.subtype = span {v.1}`:
          have hUeq : U.map E.subtype = Submodule.span Aᵐᵒᵖ ({u.1} : Set A) := by
            apply le_antisymm
            · rintro _ ⟨x, hxU, rfl⟩
              have hx : u.1 * x.1 + v.1 * x.1 = x.1 := by rw [← add_mul, huv, (hEmem x.1).mp x.2]
              have hvx0 : v.1 * x.1 = 0 := by
                have h1 : (⟨x.1 - u.1 * x.1,
                    E.sub_mem x.2 (E.smul_mem (MulOpposite.op x.1) u.2)⟩ : E) ∈ U :=
                  U.sub_mem hxU (U.smul_mem (MulOpposite.op x.1) huU)
                have h2 : (⟨v.1 * x.1, E.smul_mem (MulOpposite.op x.1) v.2⟩ : E) ∈ V :=
                  V.smul_mem (MulOpposite.op x.1) hvV
                have heq : x.1 - u.1 * x.1 = v.1 * x.1 := sub_eq_of_eq_add' hx.symm
                have hEqE : (⟨v.1 * x.1, E.smul_mem (MulOpposite.op x.1) v.2⟩ : E) =
                    ⟨x.1 - u.1 * x.1, E.sub_mem x.2 (E.smul_mem (MulOpposite.op x.1) u.2)⟩ :=
                  Subtype.ext heq.symm
                have hinf : (⟨v.1 * x.1, E.smul_mem (MulOpposite.op x.1) v.2⟩ : E) ∈ U ⊓ V :=
                  ⟨hEqE ▸ h1, h2⟩
                rw [hUVinf] at hinf; exact congrArg Subtype.val hinf
              rw [hvx0, add_zero] at hx
              rw [Submodule.mem_span_singleton]; exact ⟨MulOpposite.op x.1, hx⟩
            · rw [Submodule.span_singleton_le_iff_mem]
              exact ⟨u, huU, rfl⟩
          have hVeq : V.map E.subtype = Submodule.span Aᵐᵒᵖ ({v.1} : Set A) := by
            apply le_antisymm
            · rintro _ ⟨x, hxV, rfl⟩
              have hx : u.1 * x.1 + v.1 * x.1 = x.1 := by rw [← add_mul, huv, (hEmem x.1).mp x.2]
              have hux0 : u.1 * x.1 = 0 := by
                have h1 : (⟨x.1 - v.1 * x.1,
                    E.sub_mem x.2 (E.smul_mem (MulOpposite.op x.1) v.2)⟩ : E) ∈ V :=
                  V.sub_mem hxV (V.smul_mem (MulOpposite.op x.1) hvV)
                have h2 : (⟨u.1 * x.1, E.smul_mem (MulOpposite.op x.1) u.2⟩ : E) ∈ U :=
                  U.smul_mem (MulOpposite.op x.1) huU
                have heq : x.1 - v.1 * x.1 = u.1 * x.1 := sub_eq_of_eq_add hx.symm
                have hEqE : (⟨u.1 * x.1, E.smul_mem (MulOpposite.op x.1) u.2⟩ : E) =
                    ⟨x.1 - v.1 * x.1, E.sub_mem x.2 (E.smul_mem (MulOpposite.op x.1) v.2)⟩ :=
                  Subtype.ext heq.symm
                have hinf : (⟨u.1 * x.1, E.smul_mem (MulOpposite.op x.1) u.2⟩ : E) ∈ U ⊓ V :=
                  ⟨h2, hEqE ▸ h1⟩
                rw [hUVinf] at hinf; exact congrArg Subtype.val hinf
              rw [hux0, zero_add] at hx
              rw [Submodule.mem_span_singleton]; exact ⟨MulOpposite.op x.1, hx⟩
            · rw [Submodule.span_singleton_le_iff_mem]
              exact ⟨v, hvV, rfl⟩
          -- Strict finrank decrease:
          have hUpos : 0 < Module.finrank K (Submodule.span Aᵐᵒᵖ ({u.1} : Set A)) := by
            rw [← hUeq]
            have : Module.Finite K (U.map E.subtype) := finite_k_submodule_right _
            have hne : U.map E.subtype ≠ ⊥ := fun h => hUne (by
              rw [eq_bot_iff]; intro x hx
              have : x.1 ∈ U.map E.subtype := ⟨x, hx, rfl⟩
              rw [h] at this; exact Subtype.ext this)
            exact Nat.pos_of_ne_zero fun h0 => hne (by
              have hsub : Subsingleton (U.map E.subtype) := subsingleton_of_finrank_eq_zero h0
              rw [eq_bot_iff]; intro x hx
              exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : U.map E.subtype) 0))
          have hVpos : 0 < Module.finrank K (Submodule.span Aᵐᵒᵖ ({v.1} : Set A)) := by
            rw [← hVeq]
            have : Module.Finite K (V.map E.subtype) := finite_k_submodule_right _
            have hne : V.map E.subtype ≠ ⊥ := fun h => hVne (by
              rw [eq_bot_iff]; intro x hx
              have : x.1 ∈ V.map E.subtype := ⟨x, hx, rfl⟩
              rw [h] at this; exact Subtype.ext this)
            exact Nat.pos_of_ne_zero fun h0 => hne (by
              have hsub : Subsingleton (V.map E.subtype) := subsingleton_of_finrank_eq_zero h0
              rw [eq_bot_iff]; intro x hx
              exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : V.map E.subtype) 0))
          have hsum_dim : Module.finrank K (Submodule.span Aᵐᵒᵖ ({u.1} : Set A)) +
              Module.finrank K (Submodule.span Aᵐᵒᵖ ({v.1} : Set A)) =
              Module.finrank K (Submodule.span Aᵐᵒᵖ ({e} : Set A)) := by
            let UK : Submodule K E := U.restrictScalars K
            let VK : Submodule K E := V.restrictScalars K
            have : Module.Finite K UK := finite_k_submodule_right U
            have : Module.Finite K VK := finite_k_submodule_right V
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq UK VK
            have hsupK : UK ⊔ VK = ⊤ := by
              rw [eq_top_iff]; intro x _
              have hx : x ∈ U ⊔ V := by rw [hUVsup]; trivial
              rw [Submodule.mem_sup] at hx ⊢; exact hx
            have hinfK : UK ⊓ VK = ⊥ := by
              rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩
              have hx : x ∈ U ⊓ V := ⟨hx1, hx2⟩
              rw [hUVinf] at hx; exact hx
            rw [hsupK, hinfK, finrank_top, finrank_bot, add_zero] at h1
            have heU : (U.map E.subtype) ≃ₗ[K] UK :=
              { toFun := fun x =>
                  ⟨⟨x.1, Submodule.map_subtype_le E U x.2⟩, by
                    obtain ⟨y, hy, hyx⟩ := x.2
                    have heq : (⟨x.1, Submodule.map_subtype_le E U x.2⟩ : E) = y :=
                      Subtype.ext hyx.symm
                    exact heq ▸ hy⟩
                invFun := fun y => ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
                left_inv := fun _ => Subtype.ext rfl
                right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
                map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl)
                map_smul' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
            have heV : (V.map E.subtype) ≃ₗ[K] VK :=
              { toFun := fun x =>
                  ⟨⟨x.1, Submodule.map_subtype_le E V x.2⟩, by
                    obtain ⟨y, hy, hyx⟩ := x.2
                    have heq : (⟨x.1, Submodule.map_subtype_le E V x.2⟩ : E) = y :=
                      Subtype.ext hyx.symm
                    exact heq ▸ hy⟩
                invFun := fun y => ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
                left_inv := fun _ => Subtype.ext rfl
                right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
                map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl)
                map_smul' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
            rw [← hUeq, ← hVeq, heU.finrank_eq, heV.finrank_eq]
            exact h1.symm
          have hUle : Module.finrank K (Submodule.span Aᵐᵒᵖ ({u.1} : Set A)) ≤ n := by omega
          have hVle : Module.finrank K (Submodule.span Aᵐᵒᵖ ({v.1} : Set A)) ≤ n := by omega
          obtain ⟨k₁, q₁, hq₁ne, hq₁id, hq₁orth, hq₁e, hq₁sum, hq₁ind⟩ :=
            exists_orth_idem_decomp n u.1 huu_vu.1 hUle
          obtain ⟨k₂, q₂, hq₂ne, hq₂id, hq₂orth, hq₂e, hq₂sum, hq₂ind⟩ :=
            exists_orth_idem_decomp n v.1 hvv_uv.1 hVle
          let eSum := finSumFinEquiv (m := k₁) (n := k₂)
          let q : Fin (k₁ + k₂) → A := fun t => Sum.elim q₁ q₂ (eSum.symm t)
          refine ⟨k₁ + k₂, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro t; cases h : eSum.symm t with
            | inl i => simp [q, h, hq₁ne i]
            | inr j => simp [q, h, hq₂ne j]
          · intro t; cases h : eSum.symm t with
            | inl i => simp [q, h, hq₁id i]
            | inr j => simp [q, h, hq₂id j]
          · intro s t hst
            have hne : eSum.symm s ≠ eSum.symm t := fun h => hst (eSum.symm.injective h)
            cases hs : eSum.symm s with
            | inl i =>
              cases ht : eSum.symm t with
              | inl i' =>
                simp only [q, hs, ht, Sum.elim_inl]
                exact hq₁orth i i' (fun h => hne (by rw [hs, ht, h]))
              | inr j =>
                simp only [q, hs, ht, Sum.elim_inl, Sum.elim_inr]
                rw [← (hq₁e i).2, ← (hq₂e j).1, mul_assoc, ← mul_assoc u.1 v.1, hvv_uv.2,
                  zero_mul, mul_zero]
            | inr j =>
              cases ht : eSum.symm t with
              | inl i =>
                simp only [q, hs, ht, Sum.elim_inr, Sum.elim_inl]
                rw [← (hq₂e j).2, ← (hq₁e i).1, mul_assoc, ← mul_assoc v.1 u.1, huu_vu.2,
                  zero_mul, mul_zero]
              | inr j' =>
                simp only [q, hs, ht, Sum.elim_inr]
                exact hq₂orth j j' (fun h => hne (by rw [hs, ht, h]))
          · intro t; cases h : eSum.symm t with
            | inl i =>
              simp only [q, h, Sum.elim_inl]
              exact ⟨by rw [← (hq₁e i).1, ← mul_assoc, heu],
                     by rw [← (hq₁e i).2, mul_assoc, hue]⟩
            | inr j =>
              simp only [q, h, Sum.elim_inr]
              exact ⟨by rw [← (hq₂e j).1, ← mul_assoc, hev],
                     by rw [← (hq₂e j).2, mul_assoc, hve]⟩
          · have hsum : ∑ t : Fin (k₁ + k₂), q t = ∑ x : Fin k₁ ⊕ Fin k₂, Sum.elim q₁ q₂ x :=
              Equiv.sum_comp eSum.symm (Sum.elim q₁ q₂)
            rw [hsum, Fintype.sum_sum_type]
            simp only [Sum.elim_inl, Sum.elim_inr, hq₁sum, hq₂sum, huv]
          · intro t; cases h : eSum.symm t with
            | inl i =>
              change IsIndecomposable Aᵐᵒᵖ
                (Submodule.span Aᵐᵒᵖ ({Sum.elim q₁ q₂ (eSum.symm t)} : Set A))
              rw [h]; exact hq₁ind i
            | inr j =>
              change IsIndecomposable Aᵐᵒᵖ
                (Submodule.span Aᵐᵒᵖ ({Sum.elim q₁ q₂ (eSum.symm t)} : Set A))
              rw [h]; exact hq₂ind j

/-- Helper: submodule `U ≤ V` in `Submodule Aᵐᵒᵖ A` gives a `K`-submodule embedding. -/
lemma sub_finrank_eq_of_le {U V : Submodule Aᵐᵒᵖ A} [Module.Finite K A]
    (hUV : U ≤ V) (hfin : Module.finrank K U = Module.finrank K V) : U = V := by
  have : Module.Finite K V :=
    Module.Finite.of_injective (V.subtype.restrictScalars K) Subtype.val_injective
  have hleK : U.restrictScalars K ≤ V.restrictScalars K := hUV
  have heqK : U.restrictScalars K = V.restrictScalars K :=
    Submodule.eq_of_le_of_finrank_eq hleK hfin
  ext x; exact SetLike.ext_iff.mp heqK x

/-- Connected non-semisimple left hereditary f.d. algebra: `I_H.mkQ` induces a bijection between
`Z(A)` and central elements modulo `I_H`. -/
lemma connected_center_quot_bij [Module.Finite K A] (hHer : IsLeftHereditary A)
    (hConn : IsConnectedRing A) (hNonSS : ¬ IsSemisimpleRing A) :
    (∀ z : Subalgebra.center K A, z.1 ∈ traceIdeal K A → z = 0) ∧
    (∀ a0 : A, (∀ x : A, a0 * x - x * a0 ∈ traceIdeal K A) →
      ∃ z : Subalgebra.center K A, a0 - z.1 ∈ traceIdeal K A) := by
  by_cases hbot : traceIdeal K A = ⊥
  · constructor
    · intro z hz
      rw [hbot] at hz
      exact Subtype.ext hz
    · intro a0 ha0
      refine ⟨⟨a0, Subalgebra.mem_center_iff.mpr fun x => ?_⟩, ?_⟩
      · have h0 := ha0 x
        rw [hbot, Submodule.mem_bot, sub_eq_zero] at h0
        exact h0.symm
      · rw [sub_self, hbot]; rfl
  -- Case 2: `traceIdeal K A ≠ ⊥` and `traceIdeal K A ≠ ⊤`.
  have htop : traceIdeal K A ≠ ⊤ := traceIdeal_ne_top hHer hNonSS
  -- `traceIdeal K A` is a finite sum of `range g_i`, hence right-injective!
  have hIH_inj : IsRightInj K A (traceIdeal K A) := by
    classical
    have : Module.Finite K (traceIdeal K A) :=
      Module.Finite.of_injective ((traceIdeal K A).subtype.restrictScalars K) Subtype.val_injective
    obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin (R := K) (M := traceIdeal K A)
    have hvmem : ∀ j : Fin k, (v j).1 ∈ traceIdeal K A := fun j => (v j).2
    have hExS : ∀ j : Fin k, ∃ s : Finset (DualMod K A →ₗ[Aᵐᵒᵖ] A),
        (v j).1 ∈ ⨆ g ∈ s, LinearMap.range g := fun j =>
      Submodule.mem_iSup_iff_exists_finset.mp (hvmem j)
    choose sf hsf using hExS
    let S : Finset (DualMod K A →ₗ[Aᵐᵒᵖ] A) := Finset.univ.biUnion sf
    have hIH_eq : traceIdeal K A = ⨆ g ∈ S, LinearMap.range g := by
      apply le_antisymm
      · intro x hx
        have hxK : (⟨x, hx⟩ : traceIdeal K A) ∈ Submodule.span K (Set.range v) := by
          rw [hv]; trivial
        rw [Submodule.mem_span_range_iff_exists_fun] at hxK
        obtain ⟨c, hc⟩ := hxK
        have hxsum : x = ∑ j : Fin k, c j • (v j).1 := by
          have := congrArg Subtype.val hc
          simpa using this.symm
        rw [hxsum]
        refine Submodule.sum_mem _ fun j _ => Submodule.smul_of_tower_mem _ (c j) ?_
        have hle : (⨆ g ∈ sf j, LinearMap.range g) ≤ ⨆ g ∈ S, LinearMap.range g :=
          biSup_mono fun g hg => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hg⟩
        exact hle (hsf j)
      · exact iSup₂_le fun g _ => le_iSup (fun g' => LinearMap.range g') g
    let m := S.card
    let eFin : Fin m ≃ S := S.equivFin.symm
    let G : (Fin m → DualMod K A) →ₗ[Aᵐᵒᵖ] traceIdeal K A :=
      LinearMap.codRestrict (traceIdeal K A)
        { toFun := fun w => ∑ i : Fin m, (eFin i).1 (w i)
          map_add' := fun w₁ w₂ => by simp [map_add, Finset.sum_add_distrib]
          map_smul' := fun b w => by simp [map_smul, Finset.smul_sum] }
        (fun w => by
          change ∑ i : Fin m, (eFin i).1 (w i) ∈ traceIdeal K A
          exact Submodule.sum_mem (traceIdeal K A) fun i _ =>
            le_iSup (fun g' : DualMod K A →ₗ[Aᵐᵒᵖ] A => LinearMap.range g') (eFin i).1 ⟨w i, rfl⟩)
    have hGsurj : Function.Surjective G := fun ⟨x, hx⟩ => by
      rw [hIH_eq, Submodule.mem_iSup_finset_iff_exists_sum] at hx
      obtain ⟨μ, hsum⟩ := hx
      let w : Fin m → DualMod K A := fun i => Classical.choose (μ (eFin i).1).2
      refine ⟨w, Subtype.ext ?_⟩
      change ∑ i : Fin m, (eFin i).1 (w i) = x
      have hspec : ∀ i : Fin m, (eFin i).1 (w i) = (μ (eFin i).1).1 := fun i =>
        Classical.choose_spec (μ (eFin i).1).2
      simp_rw [hspec]
      have hbij : ∑ i : Fin m, (μ (eFin i).1).1 = ∑ g ∈ S, (μ g).1 := by
        rw [← Finset.sum_attach S (fun g => (μ g).1)]
        exact Equiv.sum_comp eFin (fun g : S => (μ g.1).1)
      rw [hbij, hsum]
    intro U V _ _ _ _ _ _ _ _ _ i hi g
    exact isRightInj_of_surj_pi_dualMod (K := K) (A := A) hHer m G hGsurj i hi g
  -- Helper: any submodule of `A` over `Aᵐᵒᵖ` is projective over `Aᵐᵒᵖ`:
  have hProjSub : ∀ U : Submodule Aᵐᵒᵖ A, Module.Projective Aᵐᵒᵖ U := fun U => by
    let e1 : A ≃ₗ[Aᵐᵒᵖ] (Fin 1 → A) :=
      { toFun := fun a _ => a
        invFun := fun v => v 0
        left_inv := fun _ => rfl
        right_inv := fun v => funext fun i => by rw [Fin.eq_zero i]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have : Module.Projective Aᵐᵒᵖ (U.map e1.toLinearMap) :=
      projective_of_le_pi_fin_right (K := K) hHer 1 _
    exact Module.Projective.of_equiv (e1.submoduleMap U).symm
  -- Helper: any submodule of `A` that is a quotient of `traceIdeal K A` is right-injective:
  have hQuotIH_inj : ∀ {U : Submodule Aᵐᵒᵖ A} (p : traceIdeal K A →ₗ[Aᵐᵒᵖ] U),
      Function.Surjective p → IsRightInj K A U := by
    intro U p hp
    -- Since `traceIdeal K A` is a quotient of `(DualMod K A)^m`, so is `U`!
    -- Even faster: use `hIH_inj` and projectivity of `U`? No: `U` is a summand of `traceIdeal K A`!
    have : Module.Projective Aᵐᵒᵖ U := hProjSub U
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
    intro X Y _ _ _ _ _ _ _ _ _ i hi g
    obtain ⟨G, hG⟩ := hIH_inj i hi (s.comp g)
    refine ⟨p.comp G, LinearMap.ext fun x => ?_⟩
    change p (G (i x)) = g x
    have h1 := LinearMap.congr_fun hG x
    change G (i x) = s (g x) at h1
    rw [h1]
    exact LinearMap.congr_fun hs (g x)
  -- Pick minimal-finrank nonzero right-injective submodule `P ≤ traceIdeal K A`:
  let GoodP : Set ℕ := {d | ∃ P : Submodule Aᵐᵒᵖ A, P ≤ traceIdeal K A ∧ P ≠ ⊥ ∧
      IsRightInj K A P ∧ Module.finrank K P = d}
  have hGoodP_ne : GoodP.Nonempty := ⟨Module.finrank K (traceIdeal K A), traceIdeal K A,
    le_refl _, hbot, hIH_inj, rfl⟩
  let dMin := sInf GoodP
  have hdMin_mem : dMin ∈ GoodP := Nat.sInf_mem hGoodP_ne
  obtain ⟨P, hP_le, hP_ne, hP_inj, hP_dim⟩ := hdMin_mem
  have hP_min : ∀ W : Submodule Aᵐᵒᵖ A, W ≤ traceIdeal K A → W ≠ ⊥ → IsRightInj K A W →
      Module.finrank K P ≤ Module.finrank K W := fun W hWle hWne hWinj => by
    rw [hP_dim]
    exact Nat.sInf_le ⟨W, hWle, hWne, hWinj, rfl⟩
  have hP_fin : Module.Finite K P :=
    Module.Finite.of_injective (P.subtype.restrictScalars K) Subtype.val_injective
  -- Step 3: `P` is indecomposable!
  have hP_ind : IsIndecomposable Aᵐᵒᵖ P := by
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne
      exact ⟨⟨x, hxP⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩
    · intro U V hUVinf hUVsup
      by_contra hboth
      push Not at hboth
      obtain ⟨hUne, hVne⟩ := hboth
      have hcompl : IsCompl U V :=
        isCompl_iff.mpr ⟨disjoint_iff.mpr hUVinf, codisjoint_iff.mpr hUVsup⟩
      let pU : P →ₗ[Aᵐᵒᵖ] U := Submodule.projectionOnto _ _ hcompl
      have hUinj : IsRightInj K A (U.map P.subtype) := by
        let eU : U ≃ₗ[Aᵐᵒᵖ] U.map P.subtype :=
          (LinearEquiv.ofInjective (P.subtype.comp U.subtype)
            (Subtype.val_injective.comp Subtype.val_injective)).trans
            (LinearEquiv.ofEq _ _ (by ext a; simp [LinearMap.mem_range, Submodule.mem_map]))
        intro X Y _ _ _ _ _ _ _ _ _ i hi g
        obtain ⟨G, hG⟩ := hP_inj i hi (U.subtype.comp (eU.symm.toLinearMap.comp g))
        refine ⟨eU.toLinearMap.comp (pU.comp G), LinearMap.ext fun x => ?_⟩
        change eU (pU (G (i x))) = g x
        have h1 := LinearMap.congr_fun hG x
        change G (i x) = (eU.symm (g x)).1 at h1
        rw [h1, Submodule.projectionOnto_apply_left hcompl (eU.symm (g x)), eU.apply_symm_apply]
      have hUmap_le : U.map P.subtype ≤ traceIdeal K A :=
        le_trans (Submodule.map_subtype_le P U) hP_le
      have hUmap_ne : U.map P.subtype ≠ ⊥ := fun h => hUne (by
        rw [eq_bot_iff]; intro x hx
        have : x.1 ∈ U.map P.subtype := ⟨x, hx, rfl⟩
        rw [h] at this; exact Subtype.ext this)
      have hU_lt : Module.finrank K (U.map P.subtype) < Module.finrank K P := by
        have hle : U.map P.subtype ≤ P := Submodule.map_subtype_le P U
        have hlt : U.map P.subtype < P := lt_of_le_of_ne hle fun heq => hVne (by
          rw [eq_bot_iff]; intro x hxV
          have hxU : x.1 ∈ U.map P.subtype := by rw [heq]; exact x.2
          obtain ⟨y, hyU, hyx⟩ := hxU
          have hxy : x = y := Subtype.ext hyx.symm
          have hinf : x ∈ U ⊓ V := ⟨hxy ▸ hyU, hxV⟩
          rw [hUVinf] at hinf; exact hinf)
        exact Submodule.finrank_lt_finrank_of_lt (s := (U.map P.subtype).restrictScalars K)
          (t := P.restrictScalars K) hlt
      exact absurd (hP_min (U.map P.subtype) hUmap_le hUmap_ne hUinj) (not_le_of_gt hU_lt)
  -- Step 4: Every nonzero submodule `U ≤ P` is indecomposable!
  have hSub_ind : ∀ U : Submodule Aᵐᵒᵖ A, U ≤ P → U ≠ ⊥ → IsIndecomposable Aᵐᵒᵖ U := by
    intro U hUP hUne
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
      exact ⟨⟨x, hxU⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩
    · intro V₁ V₂ hinf hsup
      by_contra hboth
      push Not at hboth
      obtain ⟨hV₁, hV₂⟩ := hboth
      have hcompl : IsCompl V₁ V₂ :=
        isCompl_iff.mpr ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩
      let iUP : U →ₗ[Aᵐᵒᵖ] P := Submodule.inclusion hUP
      have hiUP : Function.Injective iUP := Submodule.inclusion_injective hUP
      let p1 : U →ₗ[Aᵐᵒᵖ] P := iUP.comp (V₁.subtype.comp (Submodule.projectionOnto _ _ hcompl))
      obtain ⟨e, he⟩ := hP_inj iUP hiUP p1
      have : Module.Projective Aᵐᵒᵖ (LinearMap.range e) := by
        let Rmap : Submodule Aᵐᵒᵖ A := (LinearMap.range e).map P.subtype
        have : Module.Projective Aᵐᵒᵖ Rmap := hProjSub Rmap
        let eR : LinearMap.range e ≃ₗ[Aᵐᵒᵖ] Rmap :=
          (LinearEquiv.ofInjective (P.subtype.comp (LinearMap.range e).subtype)
            (Subtype.val_injective.comp Subtype.val_injective)).trans
            (LinearEquiv.ofEq _ _
              ((LinearMap.range_comp (LinearMap.range e).subtype P.subtype).trans
              (by rw [Submodule.range_subtype])))
        exact Module.Projective.of_equiv eR.symm
      obtain ⟨s, hs⟩ := Module.projective_lifting_property e.rangeRestrict LinearMap.id
        (LinearMap.surjective_rangeRestrict e)
      let S : Submodule Aᵐᵒᵖ P := LinearMap.range s
      have hKS_inf : LinearMap.ker e ⊓ S = ⊥ := by
        rw [eq_bot_iff]; rintro x ⟨hxK, ⟨y, rfl⟩⟩
        have hy : y = 0 := by
          have h1 := LinearMap.congr_fun hs y
          change e.rangeRestrict (s y) = y at h1
          have h2 : e (s y) = 0 := LinearMap.mem_ker.mp hxK
          exact h1.symm.trans (Subtype.ext h2)
        rw [hy, map_zero]; rfl
      have hKS_sup : LinearMap.ker e ⊔ S = ⊤ := by
        rw [eq_top_iff]; intro x _
        have hsplit : x = (x - s (e.rangeRestrict x)) + s (e.rangeRestrict x) :=
          (sub_add_cancel _ _).symm
        rw [hsplit]
        refine Submodule.add_mem_sup ?_ ⟨e.rangeRestrict x, rfl⟩
        rw [LinearMap.mem_ker, map_sub]
        have h1 := congrArg Subtype.val (LinearMap.congr_fun hs (e.rangeRestrict x))
        change e (s (e.rangeRestrict x)) = e x at h1
        rw [h1, sub_self]
      rcases hP_ind.2 (LinearMap.ker e) S hKS_inf hKS_sup with hker0 | hS0
      · apply hV₂; rw [eq_bot_iff]; intro x hxV₂
        have he0 : e (iUP x) = 0 := by
          have h1 := LinearMap.congr_fun he x
          change e (iUP x) = p1 x at h1
          rw [h1]
          change iUP ((Submodule.projectionOnto _ _ hcompl x).1) = 0
          rw [Submodule.projectionOnto_apply_right hcompl ⟨x, hxV₂⟩]; rfl
        have hmem : iUP x ∈ LinearMap.ker e := LinearMap.mem_ker.mpr he0
        rw [hker0] at hmem
        exact hiUP (hmem.trans (map_zero iUP).symm)
      · apply hV₁; rw [eq_bot_iff]; intro x hxV₁
        have hex : e (iUP x) = iUP x := by
          have h1 := LinearMap.congr_fun he x
          change e (iUP x) = p1 x at h1
          rw [h1]
          change iUP ((Submodule.projectionOnto _ _ hcompl x).1) = iUP x
          rw [Submodule.projectionOnto_apply_left hcompl ⟨x, hxV₁⟩]
        have hmem : s (e.rangeRestrict (iUP x)) ∈ S := ⟨e.rangeRestrict (iUP x), rfl⟩
        rw [hS0, Submodule.mem_bot] at hmem
        have h1 := congrArg Subtype.val (LinearMap.congr_fun hs (e.rangeRestrict (iUP x)))
        change e (s (e.rangeRestrict (iUP x))) = e (iUP x) at h1
        rw [hmem, map_zero, hex] at h1
        exact hiUP (h1.symm.trans (map_zero iUP).symm)
  -- Step 5: Every nonzero `φ : U →ₗ[Aᵐᵒᵖ] U` (for `⊥ < U ≤ P`) is bijective!
  have hSub_div : ∀ (U : Submodule Aᵐᵒᵖ A), U ≤ P → U ≠ ⊥ →
      ∀ φ : U →ₗ[Aᵐᵒᵖ] U, φ ≠ 0 → Function.Bijective φ := by
    intro U hUP hUne φ hφ0
    have : Module.Finite K U :=
      Module.Finite.of_injective (U.subtype.restrictScalars K) Subtype.val_injective
    have : Module.Projective Aᵐᵒᵖ (LinearMap.range φ) := by
      let Rmap : Submodule Aᵐᵒᵖ A := (LinearMap.range φ).map U.subtype
      have : Module.Projective Aᵐᵒᵖ Rmap := hProjSub Rmap
      let eR : LinearMap.range φ ≃ₗ[Aᵐᵒᵖ] Rmap :=
        (LinearEquiv.ofInjective (U.subtype.comp (LinearMap.range φ).subtype)
          (Subtype.val_injective.comp Subtype.val_injective)).trans
          (LinearEquiv.ofEq _ _ ((LinearMap.range_comp (LinearMap.range φ).subtype U.subtype).trans
            (by rw [Submodule.range_subtype])))
      exact Module.Projective.of_equiv eR.symm
    obtain ⟨s, hs⟩ := Module.projective_lifting_property φ.rangeRestrict LinearMap.id
      (LinearMap.surjective_rangeRestrict φ)
    let S : Submodule Aᵐᵒᵖ U := LinearMap.range s
    have hKS_inf : LinearMap.ker φ ⊓ S = ⊥ := by
      rw [eq_bot_iff]; rintro x ⟨hxK, ⟨y, rfl⟩⟩
      have hy : y = 0 := by
        have h1 : φ.rangeRestrict (s y) = y := LinearMap.congr_fun hs y
        have h2 : φ (s y) = 0 := LinearMap.mem_ker.mp hxK
        exact h1.symm.trans (Subtype.ext h2)
      rw [hy, map_zero]; rfl
    have hKS_sup : LinearMap.ker φ ⊔ S = ⊤ := by
      rw [eq_top_iff]; intro x _
      have hsplit : x = (x - s (φ.rangeRestrict x)) + s (φ.rangeRestrict x) :=
        (sub_add_cancel _ _).symm
      rw [hsplit]
      refine Submodule.add_mem_sup ?_ ⟨φ.rangeRestrict x, rfl⟩
      rw [LinearMap.mem_ker, map_sub]
      have h1 := congrArg Subtype.val (LinearMap.congr_fun hs (φ.rangeRestrict x))
      change φ (s (φ.rangeRestrict x)) = φ x at h1
      rw [h1, sub_self]
    have hS_ne : S ≠ ⊥ := fun hS0 => hφ0 (LinearMap.ext fun x => by
      have hmem : s (φ.rangeRestrict x) ∈ S := ⟨φ.rangeRestrict x, rfl⟩
      rw [hS0, Submodule.mem_bot] at hmem
      have h1 := congrArg Subtype.val (LinearMap.congr_fun hs (φ.rangeRestrict x))
      change φ (s (φ.rangeRestrict x)) = φ x at h1
      rw [hmem, map_zero] at h1
      exact h1.symm)
    have hker0 : LinearMap.ker φ = ⊥ :=
      ((hSub_ind U hUP hUne).2 (LinearMap.ker φ) S hKS_inf hKS_sup).resolve_right hS_ne
    have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hker0
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := φ.restrictScalars K)).mp hinj⟩
  -- Step 6: Submodules of `P` are totally ordered!
  have hSub_tot : ∀ U₁ U₂ : Submodule Aᵐᵒᵖ A, U₁ ≤ P → U₂ ≤ P → U₁ ≤ U₂ ∨ U₂ ≤ U₁ := by
    intro U₁ U₂ h₁ h₂
    by_cases h10 : U₁ = ⊥
    · left; rw [h10]; exact bot_le
    by_cases h20 : U₂ = ⊥
    · right; rw [h20]; exact bot_le
    let U : Submodule Aᵐᵒᵖ A := U₁ ⊔ U₂
    have hUP : U ≤ P := sup_le h₁ h₂
    have hUne : U ≠ ⊥ := fun h => h10 (le_bot_iff.mp (le_sup_left.trans h.le))
    have : Module.Projective Aᵐᵒᵖ U := hProjSub U
    let i1 : U₁ →ₗ[Aᵐᵒᵖ] U := Submodule.inclusion le_sup_left
    let i2 : U₂ →ₗ[Aᵐᵒᵖ] U := Submodule.inclusion le_sup_right
    let sumMap : U₁ × U₂ →ₗ[Aᵐᵒᵖ] U := i1.coprod i2
    have hsumSurj : Function.Surjective sumMap := by
      rintro ⟨x, hx⟩
      rw [Submodule.mem_sup] at hx
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
      exact ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), rfl⟩
    obtain ⟨t, ht⟩ := Module.projective_lifting_property sumMap LinearMap.id hsumSurj
    let φ₁ : U →ₗ[Aᵐᵒᵖ] U := i1.comp ((LinearMap.fst Aᵐᵒᵖ U₁ U₂).comp t)
    let φ₂ : U →ₗ[Aᵐᵒᵖ] U := i2.comp ((LinearMap.snd Aᵐᵒᵖ U₁ U₂).comp t)
    have hadd : φ₁ + φ₂ = LinearMap.id := LinearMap.ext fun x => LinearMap.congr_fun ht x
    by_cases hφ1 : φ₁ ≠ 0
    · right
      have hsurj1 := (hSub_div U hUP hUne φ₁ hφ1).2
      intro x hx₂
      obtain ⟨y, hy⟩ := hsurj1 ⟨x, (le_sup_right : U₂ ≤ U) hx₂⟩
      have hval : (φ₁ y).1 = x := congrArg Subtype.val hy
      rw [← hval]
      exact (t y).1.2
    · left
      push Not at hφ1
      have hφ2 : φ₂ ≠ 0 := by
        intro h0
        rw [hφ1, h0, add_zero] at hadd
        obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
        have := LinearMap.congr_fun hadd ⟨x, hxU⟩
        exact hx0 (congrArg Subtype.val this.symm)
      have hsurj2 := (hSub_div U hUP hUne φ₂ hφ2).2
      intro x hx₁
      obtain ⟨y, hy⟩ := hsurj2 ⟨x, (le_sup_left : U₁ ≤ U) hx₁⟩
      have hval : (φ₂ y).1 = x := congrArg Subtype.val hy
      rw [← hval]
      exact (t y).2.2
  -- Step 7: Every `α : P →ₗ[Aᵐᵒᵖ] P` maps every `U ≤ P` into `U`, and `res_U` is a bijection!
  have hEnd_pres : ∀ (U : Submodule Aᵐᵒᵖ A) (hUP : U ≤ P) (α : P →ₗ[Aᵐᵒᵖ] P)
      (x : A) (hx : x ∈ U), (α ⟨x, hUP hx⟩).1 ∈ U := by
    intro U hUP α x hx
    by_cases hα : α = 0
    · rw [hα]; exact U.zero_mem
    · have hbij := hSub_div P (le_refl P) hP_ne α hα
      let iUP : U →ₗ[Aᵐᵒᵖ] P := Submodule.inclusion hUP
      let U' : Submodule Aᵐᵒᵖ A := ((LinearMap.range (α.comp iUP)).map P.subtype)
      have hU'le : U' ≤ P := Submodule.map_subtype_le P _
      have hdim : Module.finrank K U' = Module.finrank K U := by
        have hinj : Function.Injective (P.subtype.comp (α.comp iUP)) :=
          Subtype.val_injective.comp (hbij.1.comp (Submodule.inclusion_injective hUP))
        let e : U ≃ₗ[K] U' :=
          (LinearEquiv.ofInjective ((P.subtype.comp (α.comp iUP)).restrictScalars K) hinj).trans
            (LinearEquiv.ofEq _ (U'.restrictScalars K) (by
              apply Submodule.ext; intro a
              change (∃ u : U, (α (iUP u)).1 = a) ↔ a ∈ U'
              simp only [U', Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype,
                LinearMap.comp_apply]
              exact ⟨fun ⟨u, hu⟩ => ⟨α (iUP u), ⟨u, rfl⟩, hu⟩,
                     fun ⟨_, ⟨u, rfl⟩, hu⟩ => ⟨u, hu⟩⟩))
        exact e.finrank_eq.symm
      have hU'eq : U' = U := by
        rcases hSub_tot U' U hU'le hUP with hle | hle
        · exact sub_finrank_eq_of_le hle hdim
        · exact (sub_finrank_eq_of_le hle hdim.symm).symm
      rw [← hU'eq]
      exact ⟨α ⟨x, hUP hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  let resU (U : Submodule Aᵐᵒᵖ A) (hUP : U ≤ P) : (P →ₗ[Aᵐᵒᵖ] P) →ₗ[K] (U →ₗ[Aᵐᵒᵖ] U) :=
    { toFun := fun α =>
        { toFun := fun x => ⟨(α ⟨x.1, hUP x.2⟩).1, hEnd_pres U hUP α x.1 x.2⟩
          map_add' := fun x y => Subtype.ext (by
            change (α (⟨x.1, hUP x.2⟩ + ⟨y.1, hUP y.2⟩)).1 = _
            rw [map_add]; rfl)
          map_smul' := fun b x => Subtype.ext (by
            change (α (b • ⟨x.1, hUP x.2⟩)).1 = _
            rw [map_smul]; rfl) }
      map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => Subtype.ext rfl }
  have hresU_bij : ∀ (U : Submodule Aᵐᵒᵖ A) (hUP : U ≤ P) (hUne : U ≠ ⊥),
      Function.Bijective (resU U hUP) := by
    intro U hUP hUne
    constructor
    · intro α₁ α₂ h
      by_contra hne
      have hsub : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hne
      have hinj := (hSub_div P (le_refl P) hP_ne (α₁ - α₂) hsub).1
      obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
      have h1 := congrArg Subtype.val (LinearMap.congr_fun h ⟨x, hxU⟩)
      have h2 : (α₁ - α₂) ⟨x, hUP hxU⟩ = 0 := Subtype.ext (sub_eq_zero.mpr h1)
      exact hx0 (congrArg Subtype.val (hinj (h2.trans (map_zero _).symm)))
    · intro β
      let iUP : U →ₗ[Aᵐᵒᵖ] P := Submodule.inclusion hUP
      have hiUP : Function.Injective iUP := Submodule.inclusion_injective hUP
      obtain ⟨α, hα⟩ := hP_inj iUP hiUP (iUP.comp β)
      refine ⟨α, LinearMap.ext fun x => Subtype.ext ?_⟩
      change (α (iUP x)).1 = (β x).1
      exact congrArg Subtype.val (LinearMap.congr_fun hα x)
  have hresU_mul : ∀ (U : Submodule Aᵐᵒᵖ A) (hUP : U ≤ P) (α₁ α₂ : P →ₗ[Aᵐᵒᵖ] P),
      resU U hUP (α₁.comp α₂) = (resU U hUP α₁).comp (resU U hUP α₂) := fun _ _ _ _ =>
    LinearMap.ext fun _ => Subtype.ext rfl
  -- Step 8: Decompose `1 : A` into orthogonal idempotents `q : Fin k → A` (indecomp. `Q t`):
  obtain ⟨k, q, hq_ne, hq_id, hq_orth, _, hq_sum, hq_ind⟩ :=
    exists_orth_idem_decomp (Module.finrank K (Submodule.span Aᵐᵒᵖ ({(1 : A)} : Set A))) 1
      (one_mul 1) (le_refl _)
  let Q : Fin k → Submodule Aᵐᵒᵖ A := fun t => Submodule.span Aᵐᵒᵖ ({q t} : Set A)
  have hQ_mem : ∀ (t : Fin k) (x : A), x ∈ Q t ↔ q t * x = x := fun t x => by
    constructor
    · intro hx; rw [Submodule.mem_span_singleton] at hx
      obtain ⟨b, rfl⟩ := hx; change q t * (q t * b.unop) = q t * b.unop
      rw [← mul_assoc, hq_id t]
    · intro hx; rw [Submodule.mem_span_singleton]; exact ⟨MulOpposite.op x, hx⟩
  -- Define `Good t := ∃ U ≤ P, U ≠ ⊥ ∧ Nonempty (Q t ≃ₗ[Aᵐᵒᵖ] U)`:
  let Good : Fin k → Prop := fun t =>
    ∃ U : Submodule Aᵐᵒᵖ A, U ≤ P ∧ U ≠ ⊥ ∧ Nonempty (Q t ≃ₗ[Aᵐᵒᵖ] U)
  have hGood_from_map_to_P : ∀ (t : Fin k) (g : Q t →ₗ[Aᵐᵒᵖ] P), g ≠ 0 → Good t := by
    intro t g hg
    let R : Submodule Aᵐᵒᵖ A := (LinearMap.range g).map P.subtype
    have hRle : R ≤ P := Submodule.map_subtype_le P _
    have hRne : R ≠ ⊥ := fun h0 => hg (LinearMap.ext fun x => by
      have : (g x).1 ∈ R := ⟨g x, ⟨x, rfl⟩, rfl⟩
      rw [h0] at this; exact Subtype.ext this)
    have : Module.Projective Aᵐᵒᵖ (LinearMap.range g) := by
      have : Module.Projective Aᵐᵒᵖ R := hProjSub R
      let eR : LinearMap.range g ≃ₗ[Aᵐᵒᵖ] R :=
        (LinearEquiv.ofInjective (P.subtype.comp (LinearMap.range g).subtype)
          (Subtype.val_injective.comp Subtype.val_injective)).trans
          (LinearEquiv.ofEq _ _ ((LinearMap.range_comp (LinearMap.range g).subtype P.subtype).trans
            (by rw [Submodule.range_subtype])))
      exact Module.Projective.of_equiv eR.symm
    obtain ⟨s, hs⟩ := Module.projective_lifting_property g.rangeRestrict LinearMap.id
      (LinearMap.surjective_rangeRestrict g)
    let S : Submodule Aᵐᵒᵖ (Q t) := LinearMap.range s
    have hKS_inf : LinearMap.ker g ⊓ S = ⊥ := by
      rw [eq_bot_iff]; rintro x ⟨hxK, ⟨y, rfl⟩⟩
      have h1 : g.rangeRestrict (s y) = y := LinearMap.congr_fun hs y
      have hy : y = 0 := h1.symm.trans (Subtype.ext (LinearMap.mem_ker.mp hxK))
      rw [hy, map_zero]; rfl
    have hKS_sup : LinearMap.ker g ⊔ S = ⊤ := by
      rw [eq_top_iff]; intro x _
      rw [(sub_add_cancel x (s (g.rangeRestrict x))).symm]
      refine Submodule.add_mem_sup ?_ ⟨g.rangeRestrict x, rfl⟩
      rw [LinearMap.mem_ker, map_sub]
      have h1 := congrArg Subtype.val (LinearMap.congr_fun hs (g.rangeRestrict x))
      change g (s (g.rangeRestrict x)) = g x at h1; rw [h1, sub_self]
    have hS_ne : S ≠ ⊥ := fun hS0 => hg (LinearMap.ext fun x => by
      have hmem : s (g.rangeRestrict x) ∈ S := ⟨g.rangeRestrict x, rfl⟩
      rw [hS0, Submodule.mem_bot] at hmem
      have h1 := congrArg Subtype.val (LinearMap.congr_fun hs (g.rangeRestrict x))
      change g (s (g.rangeRestrict x)) = g x at h1; rw [hmem, map_zero] at h1; exact h1.symm)
    have hker0 : LinearMap.ker g = ⊥ := ((hq_ind t).2 _ _ hKS_inf hKS_sup).resolve_right hS_ne
    have hginj : Function.Injective g := LinearMap.ker_eq_bot.mp hker0
    let eR : Q t ≃ₗ[Aᵐᵒᵖ] R :=
      (LinearEquiv.ofInjective (P.subtype.comp g) (Subtype.val_injective.comp hginj)).trans
        (LinearEquiv.ofEq _ _ (LinearMap.range_comp g P.subtype))
    exact ⟨R, hRle, hRne, ⟨eR⟩⟩
  have hGood_hom_left : ∀ {s t : Fin k}, Good s → ∀ f : Q t →ₗ[Aᵐᵒᵖ] Q s, f ≠ 0 → Good t := by
    rintro s t ⟨U, hUP, _, ⟨eU⟩⟩ f hf
    let g : Q t →ₗ[Aᵐᵒᵖ] P := (Submodule.inclusion hUP).comp (eU.toLinearMap.comp f)
    have hg : g ≠ 0 := fun h0 => hf (LinearMap.ext fun x => by
      have h1 := LinearMap.congr_fun h0 x
      have h2 : (eU (f x)).1 = 0 := congrArg Subtype.val h1
      exact eU.injective ((Subtype.ext h2).trans (map_zero eU).symm))
    exact hGood_from_map_to_P t g hg
  have hGood_hom_right : ∀ {s t : Fin k}, Good t → ∀ f : Q t →ₗ[Aᵐᵒᵖ] Q s, f ≠ 0 → Good s := by
    rintro s t ⟨U, hUP, _, ⟨eU⟩⟩ f hf
    -- `f : Q t → Q s` has projective range, so splits and is injective!
    let R : Submodule Aᵐᵒᵖ A := (LinearMap.range f).map (Q s).subtype
    have : Module.Projective Aᵐᵒᵖ (LinearMap.range f) := by
      have : Module.Projective Aᵐᵒᵖ R := hProjSub R
      let eR : LinearMap.range f ≃ₗ[Aᵐᵒᵖ] R :=
        (LinearEquiv.ofInjective ((Q s).subtype.comp (LinearMap.range f).subtype)
          (Subtype.val_injective.comp Subtype.val_injective)).trans
          (LinearEquiv.ofEq _ _
            ((LinearMap.range_comp (LinearMap.range f).subtype (Q s).subtype).trans
              (by rw [Submodule.range_subtype])))
      exact Module.Projective.of_equiv eR.symm
    obtain ⟨sec, hsec⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
      (LinearMap.surjective_rangeRestrict f)
    let S : Submodule Aᵐᵒᵖ (Q t) := LinearMap.range sec
    have hKS_inf : LinearMap.ker f ⊓ S = ⊥ := by
      rw [eq_bot_iff]; rintro x ⟨hxK, ⟨y, rfl⟩⟩
      have h1 : f.rangeRestrict (sec y) = y := LinearMap.congr_fun hsec y
      have hy : y = 0 := h1.symm.trans (Subtype.ext (LinearMap.mem_ker.mp hxK))
      rw [hy, map_zero]; rfl
    have hKS_sup : LinearMap.ker f ⊔ S = ⊤ := by
      rw [eq_top_iff]; intro x _
      rw [(sub_add_cancel x (sec (f.rangeRestrict x))).symm]
      refine Submodule.add_mem_sup ?_ ⟨f.rangeRestrict x, rfl⟩
      rw [LinearMap.mem_ker, map_sub]
      have h1 := congrArg Subtype.val (LinearMap.congr_fun hsec (f.rangeRestrict x))
      change f (sec (f.rangeRestrict x)) = f x at h1; rw [h1, sub_self]
    have hS_ne : S ≠ ⊥ := fun hS0 => hf (LinearMap.ext fun x => by
      have hmem : sec (f.rangeRestrict x) ∈ S := ⟨f.rangeRestrict x, rfl⟩
      rw [hS0, Submodule.mem_bot] at hmem
      have h1 := congrArg Subtype.val (LinearMap.congr_fun hsec (f.rangeRestrict x))
      change f (sec (f.rangeRestrict x)) = f x at h1; rw [hmem, map_zero] at h1; exact h1.symm)
    have hfinj : Function.Injective f :=
      LinearMap.ker_eq_bot.mp (((hq_ind t).2 _ _ hKS_inf hKS_sup).resolve_right hS_ne)
    have : Module.Finite K (Q s) :=
      Module.Finite.of_injective ((Q s).subtype.restrictScalars K) Subtype.val_injective
    let j : Q t →ₗ[Aᵐᵒᵖ] P := (Submodule.inclusion hUP).comp eU.toLinearMap
    obtain ⟨h, hh⟩ := hP_inj f hfinj j
    have hh0 : h ≠ 0 := fun h0 => by
      have h1 := LinearMap.congr_fun hh ⟨q t, Submodule.subset_span rfl⟩
      rw [h0] at h1
      have h2 : eU ⟨q t, Submodule.subset_span rfl⟩ = 0 :=
        Subtype.ext (congrArg Subtype.val h1).symm
      exact hq_ne t (congrArg Subtype.val (eU.injective (h2.trans (map_zero eU).symm)))
    exact hGood_from_map_to_P s h hh0
  -- Connectedness forces `∀ t : Fin k, Good t`:
  have hAllGood : ∀ t : Fin k, Good t := by
    classical
    let Sgood : Finset (Fin k) := Finset.univ.filter (fun t => Good t)
    let Sbad : Finset (Fin k) := Finset.univ.filter (fun t => ¬ Good t)
    let eG : A := ∑ t ∈ Sgood, q t
    let eB : A := ∑ t ∈ Sbad, q t
    have heGB : eG + eB = 1 := by
      have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun t => Good t) q
      rw [this, hq_sum]
    have hmul_zero_of_diff : ∀ (s t : Fin k) (a : A),
        (Good s ∧ ¬ Good t) ∨ (¬ Good s ∧ Good t) → q s * a * q t = 0 := by
      intro s t a hdiff
      let f : Q t →ₗ[Aᵐᵒᵖ] Q s :=
        { toFun := fun x => ⟨q s * a * x.1, (hQ_mem s _).mpr (by
            rw [← mul_assoc, ← mul_assoc, hq_id s])⟩
          map_add' := fun _ _ => Subtype.ext (by simp [mul_add])
          map_smul' := fun b x => Subtype.ext (by
            change q s * a * (x.1 * b.unop) = (q s * a * x.1) * b.unop
            exact (mul_assoc (q s * a) x.1 b.unop).symm) }
      have hf0 : f = 0 := by
        by_contra hne
        rcases hdiff with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · exact ht (hGood_hom_left hs f hne)
        · exact hs (hGood_hom_right ht f hne)
      exact congrArg Subtype.val (LinearMap.congr_fun hf0 ⟨q t, Submodule.subset_span rfl⟩)
    have heBeG : ∀ a : A, eB * a * eG = 0 := fun a => by
      simp only [eB, eG, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun s hs => ?_
      exact hmul_zero_of_diff s t a
        (Or.inr ⟨(Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp ht).2⟩)
    have heGeB : ∀ a : A, eG * a * eB = 0 := fun a => by
      simp only [eG, eB, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun s hs => ?_
      exact hmul_zero_of_diff s t a
        (Or.inl ⟨(Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp ht).2⟩)
    have heG_cent : ∀ a : A, eG * a = a * eG := fun a => by
      calc eG * a = eG * a * (eG + eB) := by rw [heGB, mul_one]
        _ = eG * a * eG + eG * a * eB := by rw [mul_add]
        _ = eG * a * eG := by rw [heGeB a, add_zero]
        _ = eG * a * eG + eB * a * eG := by rw [heBeG a, add_zero]
        _ = (eG + eB) * a * eG := by rw [← add_mul, ← add_mul]
        _ = a * eG := by rw [heGB, one_mul]
    have heG_idem : eG * eG = eG := by
      have := heGeB 1
      rw [mul_one] at this
      calc eG * eG = eG * eG + eG * eB := by rw [this, add_zero]
        _ = eG * (eG + eB) := by rw [← mul_add]
        _ = eG := by rw [heGB, mul_one]
    have heG_ne : eG ≠ 0 := by
      obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne
      have hsumx : ∑ t : Fin k, q t * x = x := by rw [← Finset.sum_mul, hq_sum, one_mul]
      have hEx : ∃ t : Fin k, q t * x ≠ 0 := by
        by_contra hall; push Not at hall
        rw [Finset.sum_eq_zero (fun t _ => hall t)] at hsumx
        exact hx0 hsumx.symm
      obtain ⟨t, ht⟩ := hEx
      let f : P →ₗ[Aᵐᵒᵖ] Q t :=
        { toFun := fun y => ⟨q t * y.1, (hQ_mem t _).mpr (by rw [← mul_assoc, hq_id t])⟩
          map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
          map_smul' := fun b y => Subtype.ext (by
            change q t * (y.1 * b.unop) = (q t * y.1) * b.unop
            exact (mul_assoc (q t) y.1 b.unop).symm) }
      have hf : f ≠ 0 := fun h0 => ht (congrArg Subtype.val (LinearMap.congr_fun h0 ⟨x, hxP⟩))
      let R : Submodule Aᵐᵒᵖ A := (LinearMap.range f).map (Q t).subtype
      have : Module.Projective Aᵐᵒᵖ (LinearMap.range f) := by
        have : Module.Projective Aᵐᵒᵖ R := hProjSub R
        let eR : LinearMap.range f ≃ₗ[Aᵐᵒᵖ] R :=
          (LinearEquiv.ofInjective ((Q t).subtype.comp (LinearMap.range f).subtype)
            (Subtype.val_injective.comp Subtype.val_injective)).trans
            (LinearEquiv.ofEq _ _
              ((LinearMap.range_comp (LinearMap.range f).subtype (Q t).subtype).trans
                (by rw [Submodule.range_subtype])))
        exact Module.Projective.of_equiv eR.symm
      obtain ⟨sec, hsec⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
        (LinearMap.surjective_rangeRestrict f)
      let S : Submodule Aᵐᵒᵖ P := LinearMap.range sec
      have hKS_inf : LinearMap.ker f ⊓ S = ⊥ := by
        rw [eq_bot_iff]; rintro y ⟨hyK, ⟨z, rfl⟩⟩
        have h1 : f.rangeRestrict (sec z) = z := LinearMap.congr_fun hsec z
        have hz : z = 0 := h1.symm.trans (Subtype.ext (LinearMap.mem_ker.mp hyK))
        rw [hz, map_zero]; rfl
      have hKS_sup : LinearMap.ker f ⊔ S = ⊤ := by
        rw [eq_top_iff]; intro y _
        rw [(sub_add_cancel y (sec (f.rangeRestrict y))).symm]
        refine Submodule.add_mem_sup ?_ ⟨f.rangeRestrict y, rfl⟩
        rw [LinearMap.mem_ker, map_sub]
        have h1 := congrArg Subtype.val (LinearMap.congr_fun hsec (f.rangeRestrict y))
        change f (sec (f.rangeRestrict y)) = f y at h1; rw [h1, sub_self]
      have hS_ne : S ≠ ⊥ := fun hS0 => hf (LinearMap.ext fun y => by
        have hmem : sec (f.rangeRestrict y) ∈ S := ⟨f.rangeRestrict y, rfl⟩
        rw [hS0, Submodule.mem_bot] at hmem
        have h1 := congrArg Subtype.val (LinearMap.congr_fun hsec (f.rangeRestrict y))
        change f (sec (f.rangeRestrict y)) = f y at h1; rw [hmem, map_zero] at h1; exact h1.symm)
      have hfinj : Function.Injective f :=
        LinearMap.ker_eq_bot.mp ((hP_ind.2 _ _ hKS_inf hKS_sup).resolve_right hS_ne)
      have : Module.Finite K (Q t) :=
        Module.Finite.of_injective ((Q t).subtype.restrictScalars K) Subtype.val_injective
      obtain ⟨h, hh⟩ := hP_inj f hfinj LinearMap.id
      have hh0 : h ≠ 0 := fun h0 => hx0 (by
        have h1 := LinearMap.congr_fun hh ⟨x, hxP⟩
        rw [h0] at h1; exact congrArg Subtype.val h1.symm)
      have htGood : Good t := hGood_from_map_to_P t h hh0
      intro heG0
      have hqt : eG * q t = q t := by
        simp only [eG, Finset.sum_mul]
        rw [Finset.sum_eq_single t]
        · exact hq_id t
        · intro s _ hst; exact hq_orth s t hst
        · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htGood⟩)).elim
      rw [heG0, zero_mul] at hqt
      exact hq_ne t hqt.symm
    have heG1 : eG = 1 := (hConn.2 eG heG_cent heG_idem).resolve_left heG_ne
    intro t
    by_contra hnot
    have hqt0 : eG * q t = 0 := by
      simp only [eG, Finset.sum_mul]
      refine Finset.sum_eq_zero fun s hs =>
        hq_orth s t (fun h => hnot (h ▸ (Finset.mem_filter.mp hs).2))
    rw [heG1, one_mul] at hqt0
    exact hq_ne t hqt0
  -- Choose `U t ≤ P`, `U t ≠ ⊥`, and `eQ t : Q t ≃ₗ[Aᵐᵒᵖ] U t` for every `t : Fin k`:
  choose U hU_le hU_ne hU_eq using hAllGood
  let eQ : ∀ t : Fin k, Q t ≃ₗ[Aᵐᵒᵖ] U t := fun t => Classical.choice (hU_eq t)
  -- Step 9: Exact characterization of `traceIdeal K A`:
  have hQ_le_IH_of_eq : ∀ t : Fin k, U t = P → Q t ≤ traceIdeal K A := by
    intro t hUt
    -- `P ≤ traceIdeal K A` and `Q t ≃ P`, so `Q t` is a right-linear image of `P ≤ traceIdeal K A`:
    have : ∀ (x : A) (hx : x ∈ P) (f : P →ₗ[Aᵐᵒᵖ] A), f ⟨x, hx⟩ ∈ traceIdeal K A := fun x hx f => by
      have : Module.Finite K (traceIdeal K A) := finite_k_submodule_right (traceIdeal K A)
      obtain ⟨r, hr⟩ := hP_inj (Submodule.inclusion hP_le)
        (Submodule.inclusion_injective hP_le) LinearMap.id
      let F : traceIdeal K A →ₗ[Aᵐᵒᵖ] A := f.comp r
      have hF : ∀ y : traceIdeal K A, F y ∈ traceIdeal K A := fun ⟨y, hy⟩ => by
        rw [traceIdeal, Submodule.mem_iSup_iff_exists_finset] at hy
        obtain ⟨s, hs⟩ := hy
        rw [Submodule.mem_iSup_finset_iff_exists_sum] at hs
        obtain ⟨μ, hsum⟩ := hs
        have hmem_s : ∀ g ∈ s, (μ g).1 ∈ traceIdeal K A := fun g _ =>
          le_iSup (fun g' : DualMod K A →ₗ[Aᵐᵒᵖ] A => LinearMap.range g') g (μ g).2
        have hysum : (⟨y, hy⟩ : traceIdeal K A) =
            ∑ g ∈ s.attach, ⟨(μ g.1).1, hmem_s g.1 g.2⟩ := by
          rw [← Finset.sum_attach s (fun g => (μ g).1)] at hsum
          apply Subtype.ext; simpa using hsum.symm
        rw [hysum, map_sum]
        refine Submodule.sum_mem (traceIdeal K A) fun g _ => ?_
        obtain ⟨d, hd⟩ := (μ g.1).2
        let g' : DualMod K A →ₗ[Aᵐᵒᵖ] A := F.comp (LinearMap.codRestrict (traceIdeal K A) g.1
          (fun z => le_iSup (fun g'' => LinearMap.range g'') g.1 ⟨z, rfl⟩))
        have hgd : F ⟨(μ g.1).1, hmem_s g.1 g.2⟩ = g' d := by
          change F ⟨(μ g.1).1, _⟩ = F ⟨g.1 d, _⟩; congr 1; exact Subtype.ext hd.symm
        rw [hgd]
        exact le_iSup (fun g'' : DualMod K A →ₗ[Aᵐᵒᵖ] A => LinearMap.range g'') g' ⟨d, rfl⟩
      have h1 := LinearMap.congr_fun hr ⟨x, hx⟩
      change r ⟨x, hP_le hx⟩ = ⟨x, hx⟩ at h1
      have h2 : F ⟨x, hP_le hx⟩ = f ⟨x, hx⟩ := congrArg f h1
      rw [← h2]; exact hF ⟨x, hP_le hx⟩
    intro x hx
    let φ : P →ₗ[Aᵐᵒᵖ] A :=
      (Q t).subtype.comp
        ((eQ t).symm.toLinearMap.comp (LinearEquiv.ofEq (U t) P hUt).symm.toLinearMap)
    have hpx : φ ⟨(eQ t ⟨x, hx⟩).1, hUt ▸ (eQ t ⟨x, hx⟩).2⟩ = x := by
      change ((eQ t).symm ⟨(eQ t ⟨x, hx⟩).1, (eQ t ⟨x, hx⟩).2⟩).1 = x
      rw [(eQ t).symm_apply_apply]
    rw [← hpx]
    exact this _ (hUt ▸ (eQ t ⟨x, hx⟩).2) φ
  have hQ_disj_IH_of_lt : ∀ t : Fin k, U t < P → ∀ x ∈ traceIdeal K A, q t * x = 0 := by
    intro t hUt x hx
    let projT : traceIdeal K A →ₗ[Aᵐᵒᵖ] A :=
      { toFun := fun y => q t * y.1
        map_add' := fun _ _ => mul_add _ _ _
        map_smul' := fun b y => (mul_assoc _ _ _).symm }
    let W : Submodule Aᵐᵒᵖ A := LinearMap.range projT
    have hW_le_IH : W ≤ traceIdeal K A := by
      rintro _ ⟨y, rfl⟩; exact mul_mem_traceIdeal (q t) y.2
    have hW_le_Q : W ≤ Q t := by
      rintro _ ⟨y, rfl⟩
      exact (hQ_mem t _).mpr (by
        change q t * (q t * y.1) = q t * y.1
        rw [← mul_assoc, hq_id t])
    have hW_inj : IsRightInj K A W :=
      hQuotIH_inj projT.rangeRestrict (LinearMap.surjective_rangeRestrict projT)
    have hW_bot : W = ⊥ := by
      by_contra hWne
      have hfinW : Module.finrank K W ≤ Module.finrank K (U t) := by
        have h1 : Module.finrank K W ≤ Module.finrank K (Q t) :=
          Submodule.finrank_mono (s := W.restrictScalars K) (t := (Q t).restrictScalars K) hW_le_Q
        have h2 : Module.finrank K (Q t) = Module.finrank K (U t) :=
          ((eQ t).restrictScalars K).finrank_eq
        exact h2 ▸ h1
      have hlt : Module.finrank K (U t) < Module.finrank K P :=
        Submodule.finrank_lt_finrank_of_lt (s := (U t).restrictScalars K)
          (t := P.restrictScalars K) hUt
      exact absurd (hP_min W hW_le_IH hWne hW_inj) (not_le_of_gt (lt_of_le_of_lt hfinW hlt))
    have hmem : q t * x ∈ W := ⟨⟨x, hx⟩, rfl⟩
    rw [hW_bot] at hmem; exact hmem
  have hmem_IH_iff : ∀ x : A, x ∈ traceIdeal K A ↔ ∀ t : Fin k, U t < P → q t * x = 0 := fun x => by
    constructor
    · intro hx t hUt; exact hQ_disj_IH_of_lt t hUt x hx
    · intro h
      have hsum : x = ∑ t : Fin k, q t * x := by rw [← Finset.sum_mul, hq_sum, one_mul]
      rw [hsum]
      refine Submodule.sum_mem _ fun t _ => ?_
      by_cases hUt : U t = P
      · exact hQ_le_IH_of_eq t hUt ((hQ_mem t _).mpr (by rw [← mul_assoc, hq_id t]))
      · rw [h t (lt_of_le_of_ne (hU_le t) hUt)]; exact (traceIdeal K A).zero_mem
  -- Existence of `t₀` with `U t₀ < P` (since `traceIdeal K A ≠ ⊤`):
  have hEx_t0 : ∃ t₀ : Fin k, U t₀ < P := by
    by_contra hall; push Not at hall
    apply htop; rw [eq_top_iff]; intro x _
    rw [hmem_IH_iff]; intro t hlt
    exact (hall t hlt).elim
  obtain ⟨t₀, ht₀⟩ := hEx_t0
  -- Step 10: Prove both parts of `connected_center_quot_bij`!
  constructor
  · -- Part 1: `z ∈ Z(A)` and `z.1 ∈ traceIdeal K A` implies `z = 0`.
    intro z hz
    -- On each `Q t`, left multiplication by `z.1` gives `φ_t : Q t → Q t`:
    have hEx_t1 : ∃ t₁ : Fin k, U t₁ = P := by
      by_contra hall; push Not at hall
      apply hbot; rw [eq_bot_iff]; intro x hx
      have hsum : x = ∑ t : Fin k, q t * x := by rw [← Finset.sum_mul, hq_sum, one_mul]
      rw [hsum]
      exact Finset.sum_eq_zero fun t _ =>
        hQ_disj_IH_of_lt t (lt_of_le_of_ne (hU_le t) (hall t)) x hx
    obtain ⟨t₁, ht₁⟩ := hEx_t1
    let φz (t : Fin k) : Q t →ₗ[Aᵐᵒᵖ] Q t :=
      { toFun := fun x => ⟨z.1 * x.1, (hQ_mem t _).mpr (by
          rw [← mul_assoc, Subalgebra.mem_center_iff.mp z.2 (q t), mul_assoc,
            (hQ_mem t x.1).mp x.2])⟩
        map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
        map_smul' := fun b x => Subtype.ext (by
          change z.1 * (x.1 * b.unop) = (z.1 * x.1) * b.unop
          exact (mul_assoc z.1 x.1 b.unop).symm) }
    let eP1 : Q t₁ ≃ₗ[Aᵐᵒᵖ] P := (eQ t₁).trans (LinearEquiv.ofEq (U t₁) P ht₁)
    let ψ1 : P →ₗ[Aᵐᵒᵖ] P := eP1.toLinearMap.comp ((φz t₁).comp eP1.symm.toLinearMap)
    have hres_z : ∀ t : Fin k, resU (U t) (hU_le t) ψ1 =
        (eQ t).toLinearMap.comp ((φz t).comp (eQ t).symm.toLinearMap) := by
      intro t
      let j : Q t →ₗ[Aᵐᵒᵖ] Q t₁ :=
        eP1.symm.toLinearMap.comp ((Submodule.inclusion (hU_le t)).comp (eQ t).toLinearMap)
      have hj_comm : ∀ x : Q t, φz t₁ (j x) = j (φz t x) := fun x => by
        apply Subtype.ext
        have hqt : x = MulOpposite.op x.1 • ⟨q t, Submodule.subset_span rfl⟩ :=
          Subtype.ext ((hQ_mem t x.1).mp x.2).symm
        have h1 : (j x).1 = (j ⟨q t, Submodule.subset_span rfl⟩).1 * x.1 := by
          conv_lhs => rw [hqt, map_smul]
          rfl
        have h2 : (j (φz t x)).1 = (j ⟨q t, Submodule.subset_span rfl⟩).1 * (z.1 * x.1) := by
          have hzx : φz t x = MulOpposite.op (z.1 * x.1) • ⟨q t, Submodule.subset_span rfl⟩ :=
            Subtype.ext ((hQ_mem t _).mp (φz t x).2).symm
          conv_lhs => rw [hzx, map_smul]
          rfl
        change z.1 * (j x).1 = (j (φz t x)).1
        rw [h1, h2, ← mul_assoc, ← mul_assoc, (Subalgebra.mem_center_iff.mp z.2 _).symm]
      apply LinearMap.ext; intro y
      apply Subtype.ext
      have h1 := hj_comm ((eQ t).symm y)
      have h2 := congrArg (fun w => (eP1 w).1) h1
      change (ψ1 ⟨y.1, hU_le t y.2⟩).1 = ((eQ t) (φz t ((eQ t).symm y))).1
      have hLHS : (eP1 (φz t₁ (j ((eQ t).symm y)))).1 = (ψ1 ⟨y.1, hU_le t y.2⟩).1 := by
        change (eP1 (φz t₁ (eP1.symm ⟨((eQ t) ((eQ t).symm y)).1, _⟩))).1 = _
        simp [(eQ t).apply_symm_apply, ψ1]
      have hRHS : (eP1 (j ((eQ t).symm y |> φz t))).1 = ((eQ t) (φz t ((eQ t).symm y))).1 := by
        change (eP1 (eP1.symm ⟨((eQ t) (φz t ((eQ t).symm y))).1, _⟩)).1 = _
        rw [eP1.apply_symm_apply]
      rw [← hLHS, ← hRHS]; exact h2
    -- Since `z.1 ∈ traceIdeal K A` and `U t₀ < P`, `φz t₀ = 0`, so `ψ1 = 0`, so `φz t = 0`!
    have hφt0 : φz t₀ = 0 := LinearMap.ext fun x => Subtype.ext (by
      change z.1 * x.1 = 0
      have hx : x.1 = q t₀ * x.1 := ((hQ_mem t₀ x.1).mp x.2).symm
      rw [hx, ← mul_assoc, (Subalgebra.mem_center_iff.mp z.2 (q t₀)).symm,
        hQ_disj_IH_of_lt t₀ ht₀ z.1 hz, zero_mul])
    have hψ1_0 : ψ1 = 0 := (hresU_bij (U t₀) (hU_le t₀) (hU_ne t₀)).1 (by
      rw [hres_z t₀, hφt0, map_zero]; simp)
    apply Subtype.ext
    have hsum : z.1 = ∑ t : Fin k, q t * z.1 := by rw [← Finset.sum_mul, hq_sum, one_mul]
    rw [hsum]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hφt0' : φz t = 0 := by
      have h1 := hres_z t
      rw [hψ1_0, map_zero] at h1
      apply LinearMap.ext; intro x
      have h2 := LinearMap.congr_fun h1 (eQ t x)
      simp only [LinearMap.zero_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        (eQ t).symm_apply_apply] at h2
      exact (eQ t).injective (h2.symm.trans (map_zero (eQ t)).symm)
    have h1 := congrArg Subtype.val (LinearMap.congr_fun hφt0' ⟨q t, Submodule.subset_span rfl⟩)
    change z.1 * q t = 0 at h1
    rw [Subalgebra.mem_center_iff.mp z.2 (q t)]; exact h1
  · -- Part 2: Given `a0` central mod `traceIdeal K A`, build `z ∈ Z(A)` with `a0 - z.1 ∈ I_H`.
    intro a0 ha0
    let φa (t : Fin k) : Q t →ₗ[Aᵐᵒᵖ] Q t :=
      { toFun := fun x => ⟨q t * (a0 * x.1), (hQ_mem t _).mpr (by rw [← mul_assoc, hq_id t])⟩
        map_add' := fun _ _ => Subtype.ext (by simp [mul_add])
        map_smul' := fun b x => Subtype.ext (by
          change q t * (a0 * (x.1 * b.unop)) = q t * (a0 * x.1) * b.unop
          rw [mul_assoc, mul_assoc]) }
    -- Commutation of `φa` with any `β : Q t →ₗ[Aᵐᵒᵖ] Q s` when `U s < P`:
    have hφa_comm : ∀ {t s : Fin k}, U s < P → ∀ (β : Q t →ₗ[Aᵐᵒᵖ] Q s) (x : Q t),
        φa s (β x) = β (φa t x) := by
      intro t s hUs β x
      apply Subtype.ext
      let b : A := (β ⟨q t, Submodule.subset_span rfl⟩).1
      have hqb : q s * b = b := (hQ_mem s b).mp (β ⟨q t, Submodule.subset_span rfl⟩).2
      have hβ : ∀ y : Q t, (β y).1 = b * y.1 := fun y => by
        have hy : y = MulOpposite.op y.1 • ⟨q t, Submodule.subset_span rfl⟩ :=
          Subtype.ext ((hQ_mem t y.1).mp y.2).symm
        conv_lhs => rw [hy, map_smul]
        rfl
      change q s * (a0 * (β x).1) = (β (φa t x)).1
      rw [hβ x, hβ (φa t x)]
      change q s * (a0 * (b * x.1)) = b * (q t * (a0 * x.1))
      have hqx : q t * x.1 = x.1 := (hQ_mem t x.1).mp x.2
      have hdiff_IH : q s * (a0 * (b * x.1)) - b * (q t * (a0 * x.1)) ∈ traceIdeal K A := by
        have h1 : (a0 * b - b * a0) * x.1 ∈ traceIdeal K A := mem_traceIdeal_mul (ha0 b) x.1
        have h2 : b * ((a0 * q t - q t * a0) * x.1) ∈ traceIdeal K A :=
          mul_mem_traceIdeal b (mem_traceIdeal_mul (ha0 (q t)) x.1)
        have h3 : (q s * a0 - a0 * q s) * (b * x.1) ∈ traceIdeal K A := by
          have : -(a0 * q s - q s * a0) ∈ traceIdeal K A := (traceIdeal K A).neg_mem (ha0 (q s))
          rw [neg_sub] at this
          exact mem_traceIdeal_mul this (b * x.1)
        have hsum : (q s * a0 - a0 * q s) * (b * x.1) + (a0 * b - b * a0) * x.1 +
            b * ((a0 * q t - q t * a0) * x.1) =
            q s * (a0 * (b * x.1)) - b * (q t * (a0 * x.1)) := by
          have hqb' : a0 * (q s * (b * x.1)) = a0 * (b * x.1) := by
            rw [← mul_assoc (q s) b x.1, hqb]
          have hqx' : b * (a0 * (q t * x.1)) = b * (a0 * x.1) := by rw [hqx]
          simp only [sub_mul, mul_sub, mul_assoc]
          rw [hqb', hqx']
          abel
        rw [← hsum]
        exact (traceIdeal K A).add_mem ((traceIdeal K A).add_mem h3 h1) h2
      have hq_diff : q s * (q s * (a0 * (b * x.1)) - b * (q t * (a0 * x.1))) =
          q s * (a0 * (b * x.1)) - b * (q t * (a0 * x.1)) := by
        rw [mul_sub, ← mul_assoc (q s) (q s), hq_id s, ← mul_assoc (q s) b, hqb]
      exact sub_eq_zero.mp (hq_diff ▸ hQ_disj_IH_of_lt s hUs _ hdiff_IH)
    -- Lift `ψ0 := eQ t₀ ∘ φa t₀ ∘ (eQ t₀)⁻¹` to `ψ1 ∈ End(P)`:
    let ψ0 : U t₀ →ₗ[Aᵐᵒᵖ] U t₀ := (eQ t₀).toLinearMap.comp ((φa t₀).comp (eQ t₀).symm.toLinearMap)
    obtain ⟨ψ1, hψ1⟩ := (hresU_bij (U t₀) (hU_le t₀) (hU_ne t₀)).2 ψ0
    -- `ψ1` lies in the center of `End(P)`:
    have hψ1_cent : ∀ γ : P →ₗ[Aᵐᵒᵖ] P, ψ1.comp γ = γ.comp ψ1 := fun γ =>
      (hresU_bij (U t₀) (hU_le t₀) (hU_ne t₀)).1 (by
        rw [hresU_mul, hresU_mul, hψ1]
        apply LinearMap.ext; intro y
        let β : Q t₀ →ₗ[Aᵐᵒᵖ] Q t₀ :=
          (eQ t₀).symm.toLinearMap.comp ((resU (U t₀) (hU_le t₀) γ).comp (eQ t₀).toLinearMap)
        have hc := hφa_comm ht₀ β ((eQ t₀).symm y)
        have h1 := congrArg (eQ t₀) hc
        simpa [ψ0, β, (eQ t₀).apply_symm_apply] using h1)
    -- Build `T : A →ₗ[Aᵐᵒᵖ] A` acting on each `Q t` by `eQ t⁻¹ ∘ resU(ψ1) ∘ eQ t`:
    let Tblock (t : Fin k) : Q t →ₗ[Aᵐᵒᵖ] Q t :=
      (eQ t).symm.toLinearMap.comp ((resU (U t) (hU_le t) ψ1).comp (eQ t).toLinearMap)
    let projQ (t : Fin k) : A →ₗ[Aᵐᵒᵖ] Q t :=
      { toFun := fun x => ⟨q t * x, (hQ_mem t _).mpr (by rw [← mul_assoc, hq_id t])⟩
        map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
        map_smul' := fun b x => Subtype.ext (mul_assoc _ _ _).symm }
    let T : A →ₗ[Aᵐᵒᵖ] A := ∑ t : Fin k, ((Q t).subtype.comp (Tblock t)).comp (projQ t)
    -- `T` commutes with EVERY right-`A`-linear map `α : A →ₗ[Aᵐᵒᵖ] A`:
    have hT_comm_block : ∀ (s t : Fin k) (β : Q t →ₗ[Aᵐᵒᵖ] Q s),
        (Tblock s).comp β = β.comp (Tblock t) := by
      intro s t β
      let βU : U t →ₗ[Aᵐᵒᵖ] P :=
        (Submodule.inclusion (hU_le s)).comp
          ((eQ s).toLinearMap.comp (β.comp (eQ t).symm.toLinearMap))
      obtain ⟨γ, hγ⟩ := hP_inj (Submodule.inclusion (hU_le t))
        (Submodule.inclusion_injective (hU_le t)) βU
      apply LinearMap.ext; intro x
      apply (eQ s).injective; apply Subtype.ext
      have h1 : (eQ s (Tblock s (β x))).1 = (ψ1 ⟨(eQ s (β x)).1, hU_le s (eQ s (β x)).2⟩).1 := by
        simp [Tblock, resU, (eQ s).apply_symm_apply]
      have h2 : (eQ s (β (Tblock t x))).1 = (γ ⟨(ψ1 ⟨(eQ t x).1, hU_le t (eQ t x).2⟩).1,
          hU_le t (hEnd_pres (U t) (hU_le t) ψ1 (eQ t x).1 (eQ t x).2)⟩).1 := by
        have hγ1 := congrArg Subtype.val (LinearMap.congr_fun hγ (resU (U t) (hU_le t) ψ1 (eQ t x)))
        change (γ ⟨(ψ1 ⟨(eQ t x).1, hU_le t (eQ t x).2⟩).1,
          hU_le t (hEnd_pres (U t) (hU_le t) ψ1 (eQ t x).1 (eQ t x).2)⟩).1 =
          (eQ s (β ((eQ t).symm (resU (U t) (hU_le t) ψ1 (eQ t x))))).1 at hγ1
        exact hγ1.symm
      have h3 : (⟨(eQ s (β x)).1, hU_le s (eQ s (β x)).2⟩ : P) =
          γ ⟨(eQ t x).1, hU_le t (eQ t x).2⟩ := by
        apply Subtype.ext
        have hγ0 := congrArg Subtype.val (LinearMap.congr_fun hγ (eQ t x))
        change (γ ⟨(eQ t x).1, hU_le t (eQ t x).2⟩).1 =
          (eQ s (β ((eQ t).symm (eQ t x)))).1 at hγ0
        rw [(eQ t).symm_apply_apply] at hγ0
        exact hγ0.symm
      change (eQ s (Tblock s (β x))).1 = (eQ s (β (Tblock t x))).1
      rw [h1, h2, h3]
      exact congrArg Subtype.val (LinearMap.congr_fun (hψ1_cent γ) ⟨(eQ t x).1, hU_le t (eQ t x).2⟩)
    have hT_comm : ∀ α : A →ₗ[Aᵐᵒᵖ] A, T.comp α = α.comp T := fun α => LinearMap.ext fun x => by
      have hdecomp : ∀ y : A, y = ∑ t : Fin k, (projQ t y).1 := fun y => by
        change y = ∑ t : Fin k, q t * y
        rw [← Finset.sum_mul, hq_sum, one_mul]
      have hTx : T x = ∑ t : Fin k, (Tblock t (projQ t x)).1 := by
        simp [T, LinearMap.sum_apply]
      have hTα : T (α x) = ∑ s : Fin k, ∑ t : Fin k,
          (Tblock s (projQ s (α (projQ t x).1))).1 := by
        simp only [T, LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_subtype]
        refine Finset.sum_congr rfl fun s _ => ?_
        conv_lhs => rw [hdecomp x, map_sum, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
      have hαT : α (T x) = ∑ s : Fin k, ∑ t : Fin k,
          (projQ s (α (Tblock t (projQ t x)).1)).1 := by
        rw [hTx, map_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        exact hdecomp (α (Tblock t (projQ t x)).1)
      change T (α x) = α (T x)
      rw [hTα, hαT]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      let β : Q t →ₗ[Aᵐᵒᵖ] Q s := (projQ s).comp (α.comp (Q t).subtype)
      exact congrArg Subtype.val (LinearMap.congr_fun (hT_comm_block s t β) (projQ t x))
    -- `z := T 1` is central in `A` and `T x = z * x`!
    let zVal : A := T 1
    have hz_cent : ∀ x : A, x * zVal = zVal * x := fun x => by
      let Lx : A →ₗ[Aᵐᵒᵖ] A :=
        { toFun := fun y => x * y
          map_add' := fun _ _ => mul_add _ _ _
          map_smul' := fun b y => (mul_assoc _ _ _).symm }
      have h1 := LinearMap.congr_fun (hT_comm Lx) 1
      change T (x * 1) = x * T 1 at h1
      rw [mul_one] at h1
      have h2 : T x = T 1 * x := by
        have := T.map_smul (MulOpposite.op x) 1
        simpa [one_mul] using this
      rw [← h1, h2]
    let z : Subalgebra.center K A := ⟨zVal, Subalgebra.mem_center_iff.mpr hz_cent⟩
    -- Finally prove `a0 - z.1 ∈ traceIdeal K A`:
    refine ⟨z, (hmem_IH_iff (a0 - z.1)).mpr fun t hUt => ?_⟩
    rw [mul_sub, sub_eq_zero]
    -- Show `q t * z.1 = (Tblock t ⟨q t, _⟩).1`, `q t * a0 = (φa t ⟨q t, _⟩).1`, `φa t = Tblock t`:
    have hqz : q t * z.1 = (Tblock t ⟨q t, Submodule.subset_span rfl⟩).1 := by
      have h1 : T (q t) = z.1 * q t := by
        have := T.map_smul (MulOpposite.op (q t)) 1
        simpa [one_mul] using this
      have h2 : T (q t) = (Tblock t ⟨q t, Submodule.subset_span rfl⟩).1 := by
        simp only [T, LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_subtype]
        rw [Finset.sum_eq_single t]
        · exact congrArg (fun w => (Tblock t w).1) (Subtype.ext (hq_id t))
        · intro s _ hst
          have h0 : projQ s (q t) = 0 := Subtype.ext (hq_orth s t hst)
          rw [h0, map_zero]; rfl
        · intro hi; exact (hi (Finset.mem_univ t)).elim
      rw [← h2, h1, (Subalgebra.mem_center_iff.mp z.2 (q t)).symm]
    have hqa0 : q t * a0 = (φa t ⟨q t, Submodule.subset_span rfl⟩).1 := by
      change q t * a0 = q t * (a0 * q t)
      have hdiff : q t * a0 - q t * (a0 * q t) ∈ traceIdeal K A := by
        have h1 : (q t * a0 - a0 * q t) * (1 - q t) ∈ traceIdeal K A := by
          have : -(a0 * q t - q t * a0) ∈ traceIdeal K A := (traceIdeal K A).neg_mem (ha0 (q t))
          rw [neg_sub] at this
          exact mem_traceIdeal_mul this (1 - q t)
        have heq : (q t * a0 - a0 * q t) * (1 - q t) = q t * a0 - q t * (a0 * q t) := by
          simp only [sub_mul, mul_sub, mul_one, mul_assoc, hq_id t]
          abel
        rw [← heq]; exact h1
      have hq_diff : q t * (q t * a0 - q t * (a0 * q t)) = q t * a0 - q t * (a0 * q t) := by
        rw [mul_sub, ← mul_assoc, ← mul_assoc, hq_id t]
      exact sub_eq_zero.mp (hq_diff ▸ hQ_disj_IH_of_lt t hUt _ hdiff)
    have hφ_eq_T : φa t = Tblock t := by
      rcases hSub_tot (U t) (U t₀) (hU_le t) (hU_le t₀) with hle | hle
      · let β : Q t →ₗ[Aᵐᵒᵖ] Q t₀ :=
          (eQ t₀).symm.toLinearMap.comp ((Submodule.inclusion hle).comp (eQ t).toLinearMap)
        have hβinj : Function.Injective β :=
          (eQ t₀).symm.injective.comp ((Submodule.inclusion_injective hle).comp (eQ t).injective)
        have hT0 : Tblock t₀ = φa t₀ := by
          apply LinearMap.ext; intro x
          simp only [Tblock, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hψ1, ψ0,
            (eQ t₀).symm_apply_apply]
        apply LinearMap.ext; intro x
        apply hβinj
        have h1 := hφa_comm ht₀ β x
        have h2 := LinearMap.congr_fun (hT_comm_block t₀ t β) x
        change Tblock t₀ (β x) = β (Tblock t x) at h2
        rw [hT0] at h2
        exact h1.symm.trans h2
      · let β : Q t₀ →ₗ[Aᵐᵒᵖ] Q t :=
          (eQ t).symm.toLinearMap.comp ((Submodule.inclusion hle).comp (eQ t₀).toLinearMap)
        have hT0 : Tblock t₀ = φa t₀ := by
          apply LinearMap.ext; intro x
          simp only [Tblock, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hψ1, ψ0,
            (eQ t₀).symm_apply_apply]
        let δ : U t →ₗ[Aᵐᵒᵖ] U t :=
          (eQ t).toLinearMap.comp ((φa t - Tblock t).comp (eQ t).symm.toLinearMap)
        have hδ0 : δ = 0 := by
          by_contra hne
          have hinj := (hSub_div (U t) (hU_le t) (hU_ne t) δ hne).1
          obtain ⟨y, hy0, hyn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hU_ne t₀)
          have h1 := hφa_comm hUt β ((eQ t₀).symm ⟨y, hy0⟩)
          have h2 := LinearMap.congr_fun (hT_comm_block t t₀ β) ((eQ t₀).symm ⟨y, hy0⟩)
          change Tblock t (β ((eQ t₀).symm ⟨y, hy0⟩)) = β (Tblock t₀ ((eQ t₀).symm ⟨y, hy0⟩)) at h2
          rw [hT0] at h2
          have h3 : (φa t - Tblock t) (β ((eQ t₀).symm ⟨y, hy0⟩)) = 0 :=
            sub_eq_zero.mpr (h1.trans h2.symm)
          have h4 : δ ⟨y, hle hy0⟩ = 0 := by
            have hβy : (eQ t).symm ⟨y, hle hy0⟩ = β ((eQ t₀).symm ⟨y, hy0⟩) := by
              simp only [β, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
                (eQ t₀).apply_symm_apply]
              rfl
            change eQ t ((φa t - Tblock t) ((eQ t).symm ⟨y, hle hy0⟩)) = 0
            rw [hβy, h3, map_zero]
          exact hyn0 (congrArg Subtype.val (hinj (h4.trans (map_zero δ).symm)))
        apply LinearMap.ext; intro x
        have h1 := LinearMap.congr_fun hδ0 (eQ t x)
        simp only [δ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          (eQ t).symm_apply_apply, LinearMap.zero_apply] at h1
        exact sub_eq_zero.mp ((eQ t).injective (h1.trans (map_zero (eQ t)).symm))
    rw [hqa0, hqz, hφ_eq_T]

/-- Complete connected non-semisimple hereditary theorem:
`centerToEnd K A` is bijective and `Ext1DA K A` is indecomposable as a right `A^e`-module. -/
lemma connected_main [Module.Finite K A] (hHer : IsLeftHereditary A)
    (hConn : IsConnectedRing A) (hNonSS : ¬ IsSemisimpleRing A) :
    Function.Bijective (centerToEnd K A) ∧
    IsIndecomposable (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) := by
  obtain ⟨Θ, hΘ_inj, hΘ_cent, hΘ_comp⟩ := exists_center_quot_inj (K := K) (A := A) hHer
  obtain ⟨hInj_mkQ, hSurj_mkQ⟩ := connected_center_quot_bij (K := K) (A := A) hHer hConn hNonSS
  have hBij : Function.Bijective (centerToEnd K A) := by
    constructor
    · intro z₁ z₂ h
      have h1 : Θ (centerToEnd K A (z₁ - z₂)) = (traceIdeal K A).mkQ 0 := by
        rw [map_sub, sub_eq_zero.mpr h, ← map_zero (centerToEnd K A), hΘ_comp 0]; rfl
      rw [hΘ_comp (z₁ - z₂)] at h1
      have hmem : (z₁ - z₂).1 ∈ traceIdeal K A :=
        (Submodule.Quotient.mk_eq_zero (traceIdeal K A)).mp h1
      exact sub_eq_zero.mp (hInj_mkQ (z₁ - z₂) hmem)
    · intro f
      obtain ⟨a0, ha0_eq, ha0_cent⟩ := hΘ_cent f
      obtain ⟨z, hz⟩ := hSurj_mkQ a0 ha0_cent
      refine ⟨z, hΘ_inj ?_⟩
      rw [hΘ_comp z, ← ha0_eq]
      symm
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hz
  have hNT : Nontrivial (Ext1DA K A) := by
    have h1not : (1 : A) ∉ traceIdeal K A := fun h1 =>
      traceIdeal_ne_top hHer hNonSS (eq_top_iff.mpr fun x _ => by
        simpa using mem_traceIdeal_mul h1 x)
    have hne : centerToEnd K A 1 ≠ centerToEnd K A 0 := fun heq => by
      have h1 := congrArg Θ heq
      rw [hΘ_comp 1, hΘ_comp 0] at h1
      exact h1not ((Submodule.Quotient.mk_eq_zero (traceIdeal K A)).mp h1)
    rw [map_one, map_zero] at hne
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hne (LinearMap.ext fun m => Subsingleton.elim _ _)
  have hInd : IsIndecomposable (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) := by
    refine ⟨hNT, fun U V hUVinf hUVsup => ?_⟩
    have hcompl : IsCompl U V :=
      isCompl_iff.mpr ⟨disjoint_iff.mpr hUVinf, codisjoint_iff.mpr hUVsup⟩
    let p : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) :=
      U.subtype.comp (Submodule.projectionOnto _ _ hcompl)
    have hp_idem : p * p = p := LinearMap.ext fun m => by
      change (Submodule.projectionOnto _ _ hcompl (Submodule.projectionOnto _ _ hcompl m).1).1 =
        (Submodule.projectionOnto _ _ hcompl m).1
      rw [Submodule.projectionOnto_apply_left hcompl (Submodule.projectionOnto _ _ hcompl m)]
    obtain ⟨z, hz⟩ := hBij.2 p
    have hz_idem : z * z = z := hBij.1 (by rw [map_mul, hz, hp_idem])
    have hz_cent : ∀ x : A, z.1 * x = x * z.1 := fun x => (Subalgebra.mem_center_iff.mp z.2 x).symm
    rcases hConn.2 z.1 hz_cent (congrArg Subtype.val hz_idem) with hz0 | hz1
    · left
      have hp0 : p = 0 := by rw [← hz, show z = 0 from Subtype.ext hz0, map_zero]
      rw [eq_bot_iff]; intro m hmU
      have h1 := LinearMap.congr_fun hp0 m
      change (Submodule.projectionOnto _ _ hcompl m).1 = 0 at h1
      rw [Submodule.projectionOnto_apply_left hcompl ⟨m, hmU⟩] at h1
      exact h1
    · right
      have hp1 : p = 1 := by rw [← hz, show z = 1 from Subtype.ext hz1, map_one]
      rw [eq_bot_iff]; intro m hmV
      have h1 := LinearMap.congr_fun hp1 m
      change (Submodule.projectionOnto _ _ hcompl m).1 = m at h1
      rw [Submodule.projectionOnto_apply_right hcompl ⟨m, hmV⟩] at h1
      exact h1.symm
  exact ⟨hBij, hInd⟩

end Section4ConnectedCase

section Section5BlocksAndMain

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

/-- Block factor `e A` of a `K`-algebra `A` for a central idempotent `e`. -/
structure CentralBlock (A : Type) [Ring A] (e : A)
    (_he_cent : ∀ x : A, e * x = x * e) (_he_idem : e * e = e) where
  val : A
  mul_e : val * e = val

lemma CentralBlock.ext {e : A} {he_cent : ∀ x : A, e * x = x * e} {he_idem : e * e = e}
    {x y : CentralBlock A e he_cent he_idem} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

section CentralBlockInst
variable {e : A} {he_cent : ∀ x : A, e * x = x * e} {he_idem : e * e = e}

/-- Ring structure on `CentralBlock A e he_cent he_idem` for a central idempotent `e`. -/
instance : Ring (CentralBlock A e he_cent he_idem) where
  add x y := ⟨x.val + y.val, by rw [add_mul, x.mul_e, y.mul_e]⟩
  zero := ⟨0, zero_mul e⟩
  neg x := ⟨-x.val, by rw [neg_mul, x.mul_e]⟩
  sub x y := ⟨x.val - y.val, by rw [sub_mul, x.mul_e, y.mul_e]⟩
  nsmul n x := ⟨n • x.val, by rw [nsmul_eq_mul, mul_assoc, x.mul_e, ← nsmul_eq_mul]⟩
  zsmul z x := ⟨z • x.val, by rw [zsmul_eq_mul, mul_assoc, x.mul_e, ← zsmul_eq_mul]⟩
  mul x y := ⟨x.val * y.val, by rw [mul_assoc, y.mul_e]⟩
  one := ⟨e, he_idem⟩
  add_assoc _ _ _ := CentralBlock.ext (add_assoc _ _ _)
  zero_add _ := CentralBlock.ext (zero_add _)
  add_zero _ := CentralBlock.ext (add_zero _)
  add_comm _ _ := CentralBlock.ext (add_comm _ _)
  neg_add_cancel _ := CentralBlock.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := CentralBlock.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := CentralBlock.ext (zero_nsmul _)
  nsmul_succ _ _ := CentralBlock.ext (succ_nsmul _ _)
  zsmul_zero' _ := CentralBlock.ext (zero_zsmul _)
  zsmul_succ' n a := CentralBlock.ext (by
    change (Int.ofNat n.succ) • a.val = (Int.ofNat n) • a.val + a.val
    simp [add_smul, add_comm])
  zsmul_neg' n a := CentralBlock.ext (by
    change (Int.negSucc n) • a.val = -((Int.ofNat n.succ) • a.val)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  mul_assoc _ _ _ := CentralBlock.ext (mul_assoc _ _ _)
  one_mul x := CentralBlock.ext (by change e * x.val = x.val; rw [he_cent x.val, x.mul_e])
  mul_one x := CentralBlock.ext x.mul_e
  left_distrib _ _ _ := CentralBlock.ext (mul_add _ _ _)
  right_distrib _ _ _ := CentralBlock.ext (add_mul _ _ _)
  zero_mul _ := CentralBlock.ext (zero_mul _)
  mul_zero _ := CentralBlock.ext (mul_zero _)

/-- `K`-algebra structure on `CentralBlock A e he_cent he_idem`. -/
instance : Algebra K (CentralBlock A e he_cent he_idem) where
  smul r x := ⟨r • x.val, by rw [smul_mul_assoc, x.mul_e]⟩
  algebraMap :=
    { toFun := fun r => ⟨algebraMap K A r * e, by rw [mul_assoc, he_idem]⟩
      map_one' := CentralBlock.ext (by simp [one_mul]; rfl)
      map_mul' := fun r s => CentralBlock.ext (by
        change algebraMap K A (r * s) * e = (algebraMap K A r * e) * (algebraMap K A s * e)
        rw [map_mul, mul_assoc (algebraMap K A r) e, ← mul_assoc e (algebraMap K A s),
          he_cent (algebraMap K A s), mul_assoc, mul_assoc, he_idem, ← mul_assoc])
      map_zero' := CentralBlock.ext (by simp; rfl)
      map_add' := fun r s => CentralBlock.ext (by simp [add_mul]; rfl) }
  commutes' r x := CentralBlock.ext (by
    change (algebraMap K A r * e) * x.val = x.val * (algebraMap K A r * e)
    have h1 : (algebraMap K A r * e) * x.val = algebraMap K A r * x.val := by
      rw [mul_assoc, he_cent x.val, x.mul_e]
    have h2 : x.val * (algebraMap K A r * e) = algebraMap K A r * x.val := by
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc, x.mul_e]
    exact h1.trans h2.symm)
  smul_def' r x := CentralBlock.ext (by
    change r • x.val = (algebraMap K A r * e) * x.val
    rw [mul_assoc, he_cent x.val, x.mul_e, Algebra.smul_def])

end CentralBlockInst

/-- Combine two finite products of connected `K`-algebras into a single product. -/
lemma combine_connected_blocks {r₁ r₂ : ℕ}
    {B₁ : Fin r₁ → Type} [hR₁ : ∀ i, Ring (B₁ i)] [hA₁ : ∀ i, Algebra K (B₁ i)]
    [hF₁ : ∀ i, Module.Finite K (B₁ i)] (hC₁ : ∀ i, IsConnectedRing (B₁ i))
    {B₂ : Fin r₂ → Type} [hR₂ : ∀ i, Ring (B₂ i)] [hA₂ : ∀ i, Algebra K (B₂ i)]
    [hF₂ : ∀ i, Module.Finite K (B₂ i)] (hC₂ : ∀ i, IsConnectedRing (B₂ i)) :
    ∃ (B : Fin (r₁ + r₂) → Type) (_ : ∀ i, Ring (B i)) (_ : ∀ i, Algebra K (B i))
      (_ : ∀ i, Module.Finite K (B i)),
      Nonempty ((((∀ j : Fin r₁, B₁ j) × (∀ j : Fin r₂, B₂ j)) ≃ₐ[K]
        ∀ i : Fin (r₁ + r₂), B i)) ∧
      (∀ i, IsConnectedRing (B i)) := by
  let eSum : Fin r₁ ⊕ Fin r₂ ≃ Fin (r₁ + r₂) := finSumFinEquiv
  let BS : Fin r₁ ⊕ Fin r₂ → Type := Sum.elim B₁ B₂
  let hRS : ∀ s, Ring (BS s) := fun s => match s with
    | Sum.inl j => hR₁ j
    | Sum.inr j => hR₂ j
  let hAS : ∀ s, @Algebra K (BS s) _ (hRS s).toSemiring := fun s => match s with
    | Sum.inl j => hA₁ j
    | Sum.inr j => hA₂ j
  let hFS : ∀ s, @Module.Finite K (BS s) _ (hRS s).toAddCommMonoid (hAS s).toModule :=
    fun s => match s with
      | Sum.inl j => hF₁ j
      | Sum.inr j => hF₂ j
  let hCS : ∀ s, @IsConnectedRing (BS s) (hRS s) := fun s => match s with
    | Sum.inl j => hC₁ j
    | Sum.inr j => hC₂ j
  let B : Fin (r₁ + r₂) → Type := fun i => BS (eSum.symm i)
  let hR : ∀ i, Ring (B i) := fun i => hRS (eSum.symm i)
  let hA : ∀ i, @Algebra K (B i) _ (hR i).toSemiring := fun i => hAS (eSum.symm i)
  let hF : ∀ i, @Module.Finite K (B i) _ (hR i).toAddCommMonoid (hA i).toModule :=
    fun i => hFS (eSum.symm i)
  let : ∀ s, Ring (BS s) := hRS
  let : ∀ s, Algebra K (BS s) := hAS
  let : ∀ i, Ring (B i) := hR
  let : ∀ i, Algebra K (B i) := hA
  let isoSum : (((∀ j : Fin r₁, B₁ j) × (∀ j : Fin r₂, B₂ j)) ≃ₐ[K] ∀ s, BS s) :=
    { toFun := fun p s => match s with
        | Sum.inl j => p.1 j
        | Sum.inr j => p.2 j
      invFun := fun v => (fun j => v (Sum.inl j), fun j => v (Sum.inr j))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun v => funext fun s => by cases s <;> rfl
      map_mul' := fun _ _ => funext fun s => by cases s <;> rfl
      map_add' := fun _ _ => funext fun s => by cases s <;> rfl
      commutes' := fun _ => funext fun s => by cases s <;> rfl }
  have hRec : ∀ {α : Type} {P : α → Type} (v : ∀ a, P a) {a b : α} (h : a = b),
      h ▸ v a = v b := by rintro _ _ _ _ _ rfl; rfl
  have hRec2 : ∀ {α β : Type} {P : β → Type} (f : α → β) (w : ∀ a, P (f a))
      {a b : α} (h : a = b), (congrArg f h) ▸ w a = w b := by rintro _ _ _ _ _ _ _ rfl; rfl
  let isoReindex : (∀ s, BS s) ≃ₐ[K] ∀ i : Fin (r₁ + r₂), B i :=
    { toFun := fun v i => v (eSum.symm i)
      invFun := fun w s => (eSum.symm_apply_apply s) ▸ w (eSum s)
      left_inv := fun v => funext fun s => hRec v (eSum.symm_apply_apply s)
      right_inv := fun w => funext fun i => hRec2 eSum.symm w (eSum.apply_symm_apply i)
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact ⟨B, hR, hA, hF, ⟨isoSum.trans isoReindex⟩, fun i => hCS (eSum.symm i)⟩

/-- Every finite-dimensional `K`-algebra decomposes as a finite product of connected blocks. -/
lemma exists_connected_block_decomp :
    ∀ (n : ℕ) (A : Type) [Ring A] [Algebra K A] [Module.Finite K A],
      Module.finrank K A ≤ n →
      ∃ (r : ℕ) (B : Fin r → Type) (_ : ∀ i, Ring (B i)) (_ : ∀ i, Algebra K (B i))
        (_ : ∀ i, Module.Finite K (B i)),
        Nonempty (A ≃ₐ[K] ∀ i : Fin r, B i) ∧ (∀ i, IsConnectedRing (B i))
  | 0, A, _, _, _, hle => by
      have h0 : Module.finrank K A = 0 := Nat.eq_zero_of_le_zero hle
      have hsub : Subsingleton A := subsingleton_of_finrank_eq_zero h0
      refine ⟨0, fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
        fun _ => inferInstance,
        ⟨{ toFun := fun _ _ => PUnit.unit
           invFun := fun _ => 0
           left_inv := fun _ => Subsingleton.elim _ _
           right_inv := fun _ => funext fun i => Fin.elim0 i
           map_mul' := fun _ _ => funext fun i => Fin.elim0 i
           map_add' := fun _ _ => funext fun i => Fin.elim0 i
           commutes' := fun _ => funext fun i => Fin.elim0 i }⟩,
        fun i => Fin.elim0 i⟩
  | n + 1, A, _, _, _, hle => by
      by_cases hsub : Subsingleton A
      · refine ⟨0, fun _ => PUnit, fun _ => inferInstance, fun _ => inferInstance,
          fun _ => inferInstance,
          ⟨{ toFun := fun _ _ => PUnit.unit
             invFun := fun _ => 0
             left_inv := fun _ => Subsingleton.elim _ _
             right_inv := fun _ => funext fun i => Fin.elim0 i
             map_mul' := fun _ _ => funext fun i => Fin.elim0 i
             map_add' := fun _ _ => funext fun i => Fin.elim0 i
             commutes' := fun _ => funext fun i => Fin.elim0 i }⟩,
          fun i => Fin.elim0 i⟩
      · have hnt : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
        by_cases hConn : IsConnectedRing A
        · refine ⟨1, fun _ => A, fun _ => inferInstance, fun _ => inferInstance,
            fun _ => inferInstance,
            ⟨{ toFun := fun a _ => a
               invFun := fun v => v 0
               left_inv := fun _ => rfl
               right_inv := fun v => funext fun i => by rw [Fin.eq_zero i]
               map_mul' := fun _ _ => rfl
               map_add' := fun _ _ => rfl
               commutes' := fun _ => rfl }⟩,
            fun _ => hConn⟩
        · have hnot : ¬ (∀ e : A, (∀ x : A, e * x = x * e) → e * e = e → e = 0 ∨ e = 1) :=
            fun h => hConn ⟨hnt, h⟩
          push Not at hnot
          obtain ⟨e, he_cent, he_idem, he0, he1⟩ := hnot
          have hf_cent : ∀ x : A, (1 - e) * x = x * (1 - e) := fun x => by
            rw [sub_mul, mul_sub, one_mul, mul_one, he_cent x]
          have hf_idem : (1 - e) * (1 - e) = 1 - e := by
            rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, he_idem, sub_self, sub_zero, one_mul]
          let isoProd : A ≃ₐ[K]
              CentralBlock A e he_cent he_idem × CentralBlock A (1 - e) hf_cent hf_idem :=
            { toFun := fun a => (⟨a * e, by rw [mul_assoc, he_idem]⟩,
                ⟨a * (1 - e), by rw [mul_assoc, hf_idem]⟩)
              invFun := fun p => p.1.val + p.2.val
              left_inv := fun a => by
                change a * e + a * (1 - e) = a
                rw [← mul_add, add_sub_cancel, mul_one]
              right_inv := fun ⟨x, y⟩ => by
                have hy0 : y.val * e = 0 := by
                  rw [← y.mul_e, mul_assoc, sub_mul, one_mul, he_idem, sub_self, mul_zero]
                have hx0 : x.val * (1 - e) = 0 := by
                  rw [← x.mul_e, mul_assoc, mul_sub, mul_one, he_idem, sub_self, mul_zero]
                apply Prod.ext
                · apply CentralBlock.ext; change (x.val + y.val) * e = x.val
                  rw [add_mul, x.mul_e, hy0, add_zero]
                · apply CentralBlock.ext; change (x.val + y.val) * (1 - e) = y.val
                  rw [add_mul, hx0, y.mul_e, zero_add]
              map_mul' := fun a b => by
                apply Prod.ext
                · apply CentralBlock.ext
                  change (a * b) * e = (a * e) * (b * e)
                  rw [mul_assoc a e, ← mul_assoc e b, he_cent b, mul_assoc, mul_assoc, he_idem,
                    ← mul_assoc]
                · apply CentralBlock.ext
                  change (a * b) * (1 - e) = (a * (1 - e)) * (b * (1 - e))
                  rw [mul_assoc a (1 - e), ← mul_assoc (1 - e) b, hf_cent b, mul_assoc, mul_assoc,
                    hf_idem, ← mul_assoc]
              map_add' := fun a b => Prod.ext (CentralBlock.ext (add_mul a b e))
                (CentralBlock.ext (add_mul a b (1 - e)))
              commutes' := fun r => Prod.ext (CentralBlock.ext rfl) (CentralBlock.ext rfl) }
          have hfin1 : Module.Finite K (CentralBlock A e he_cent he_idem) :=
            Module.Finite.of_surjective ((LinearMap.fst K _ _).comp isoProd.toLinearMap)
              ((Prod.fst_surjective).comp isoProd.surjective)
          have hfin2 : Module.Finite K (CentralBlock A (1 - e) hf_cent hf_idem) :=
            Module.Finite.of_surjective ((LinearMap.snd K _ _).comp isoProd.toLinearMap)
              ((Prod.snd_surjective).comp isoProd.surjective)
          have hdim : Module.finrank K (CentralBlock A e he_cent he_idem) +
              Module.finrank K (CentralBlock A (1 - e) hf_cent hf_idem) = Module.finrank K A := by
            rw [← Module.finrank_prod, isoProd.toLinearEquiv.finrank_eq]
          have hpos1 : 0 < Module.finrank K (CentralBlock A e he_cent he_idem) :=
            Module.finrank_pos_iff.mpr
              ⟨⟨⟨e, he_idem⟩, 0, fun h => he0 (congrArg CentralBlock.val h)⟩⟩
          have hpos2 : 0 < Module.finrank K (CentralBlock A (1 - e) hf_cent hf_idem) :=
            Module.finrank_pos_iff.mpr ⟨⟨⟨1 - e, hf_idem⟩, 0, fun h =>
              he1 (sub_eq_zero.mp (congrArg CentralBlock.val h)).symm⟩⟩
          obtain ⟨r₁, B₁, hR₁, hA₁, hF₁, ⟨iso₁⟩, hC₁⟩ :=
            exists_connected_block_decomp n (CentralBlock A e he_cent he_idem) (by omega)
          obtain ⟨r₂, B₂, hR₂, hA₂, hF₂, ⟨iso₂⟩, hC₂⟩ :=
            exists_connected_block_decomp n (CentralBlock A (1 - e) hf_cent hf_idem) (by omega)
          obtain ⟨B, hR, hA, hF, ⟨isoComb⟩, hC⟩ :=
            @combine_connected_blocks K _ r₁ r₂ B₁ hR₁ hA₁ hF₁ hC₁ B₂ hR₂ hA₂ hF₂ hC₂
          exact ⟨r₁ + r₂, B, hR, hA, hF,
            ⟨(isoProd.trans (AlgEquiv.prodCongr iso₁ iso₂)).trans isoComb⟩, hC⟩

/-- Left hereditary property passes to each factor of a product decomposition. -/
lemma isLeftHereditary_block {r : ℕ} {B : Fin r → Type} [∀ i, Ring (B i)] [∀ i, Algebra K (B i)]
    (iso : A ≃ₐ[K] ∀ i : Fin r, B i) (hHer : IsLeftHereditary A) (i : Fin r) :
    IsLeftHereditary (B i) := by
  intro J
  let π : A →+* B i := ((Pi.evalAlgHom K B i).comp iso.toAlgHom).toRingHom
  let ιFun : B i → A := fun b => iso.symm (Pi.single i b)
  have hπι : ∀ b, π (ιFun b) = b := fun b => by
    change iso (iso.symm (Pi.single i b)) i = b; rw [iso.apply_symm_apply, Pi.single_eq_same]
  have hι_mul : ∀ (a : A) (b : B i), a * ιFun b = ιFun (π a * b) := fun a b => by
    apply iso.injective
    rw [map_mul, iso.apply_symm_apply, iso.apply_symm_apply]
    funext j
    by_cases hji : j = i
    · subst hji; simp [π]
    · simp [Pi.single_eq_of_ne hji]
  let I : Ideal A :=
    { carrier := {a : A | π a ∈ J ∧ ∀ j, j ≠ i → iso a j = 0}
      add_mem' := fun ⟨h1, h2⟩ ⟨h1', h2'⟩ =>
        ⟨by rw [map_add]; exact J.add_mem h1 h1',
         fun j hj => by rw [map_add, Pi.add_apply, h2 j hj, h2' j hj, add_zero]⟩
      zero_mem' := ⟨by rw [map_zero]; exact J.zero_mem, fun j _ => by simp⟩
      smul_mem' := fun a x ⟨h1, h2⟩ =>
        ⟨by rw [smul_eq_mul, map_mul]; exact J.mul_mem_left (π a) h1,
         fun j hj => by rw [smul_eq_mul, map_mul, Pi.mul_apply, h2 j hj, mul_zero]⟩ }
  have : Module.Projective A I := hHer I
  refine Module.Projective.of_lifting_property fun {M N} _ _ _ _ f g hf => ?_
  let : Module A M := Module.compHom M π
  let : Module A N := Module.compHom N π
  let fA : M →ₗ[A] N :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun a m => map_smul f (π a) m }
  let gA : I →ₗ[A] N :=
    { toFun := fun x => g ⟨π x.1, x.2.1⟩
      map_add' := fun x y => by
        change g ⟨π (x.1 + y.1), (x + y).2.1⟩ = g ⟨π x.1, x.2.1⟩ + g ⟨π y.1, y.2.1⟩
        have h1 : (⟨π (x.1 + y.1), (x + y).2.1⟩ : J) = ⟨π x.1, x.2.1⟩ + ⟨π y.1, y.2.1⟩ :=
          Subtype.ext (map_add π x.1 y.1)
        exact (congrArg g h1).trans (map_add g _ _)
      map_smul' := fun a x => by
        change g ⟨π (a * x.1), (a • x).2.1⟩ = π a • g ⟨π x.1, x.2.1⟩
        have h1 : (⟨π (a * x.1), (a • x).2.1⟩ : J) = π a • ⟨π x.1, x.2.1⟩ :=
          Subtype.ext (map_mul π a x.1)
        exact (congrArg g h1).trans (map_smul g (π a) _) }
  obtain ⟨hA, hhA⟩ := Module.projective_lifting_property fA gA hf
  have hmemI : ∀ y : J, ιFun y.1 ∈ I := fun y =>
    ⟨by rw [hπι]; exact y.2, fun j hj => by
      change iso (iso.symm (Pi.single i y.1)) j = 0
      rw [iso.apply_symm_apply, Pi.single_eq_of_ne hj]⟩
  let h : J →ₗ[B i] M :=
    { toFun := fun y => hA ⟨ιFun y.1, hmemI y⟩
      map_add' := fun y₁ y₂ => by
        change hA ⟨ιFun (y₁.1 + y₂.1), hmemI (y₁ + y₂)⟩ =
          hA ⟨ιFun y₁.1, hmemI y₁⟩ + hA ⟨ιFun y₂.1, hmemI y₂⟩
        have h1 : (⟨ιFun (y₁.1 + y₂.1), hmemI (y₁ + y₂)⟩ : I) =
            ⟨ιFun y₁.1, hmemI y₁⟩ + ⟨ιFun y₂.1, hmemI y₂⟩ :=
          Subtype.ext (by simp [ιFun, Pi.single_add, map_add])
        exact (congrArg hA h1).trans (map_add hA _ _)
      map_smul' := fun b y => by
        change hA ⟨ιFun (b * y.1), hmemI (b • y)⟩ = b • hA ⟨ιFun y.1, hmemI y⟩
        have h1 : (⟨ιFun (b * y.1), hmemI (b • y)⟩ : I) = ιFun b • ⟨ιFun y.1, hmemI y⟩ :=
          Subtype.ext (by change ιFun (b * y.1) = ιFun b * ιFun y.1; rw [hι_mul, hπι])
        have h2 := (congrArg hA h1).trans (map_smul hA (ιFun b) ⟨ιFun y.1, hmemI y⟩)
        change hA ⟨ιFun (b * y.1), hmemI (b • y)⟩ = π (ιFun b) • hA ⟨ιFun y.1, hmemI y⟩ at h2
        rw [hπι] at h2; exact h2 }
  refine ⟨h, LinearMap.ext fun y => ?_⟩
  have h1 := LinearMap.congr_fun hhA ⟨ιFun y.1, hmemI y⟩
  change f (h y) = g ⟨π (ιFun y.1), (hmemI y).1⟩ at h1
  change f (h y) = g y
  rw [h1]; congr 1; exact Subtype.ext (hπι y.1)

/-- For a semisimple ring `B`, `Ext1DA K B` is a `Subsingleton` (vanishes). -/
lemma subsingleton_ext1DA_of_isSemisimpleRing (B : Type) [Ring B] [Algebra K B]
    [IsSemisimpleRing B] : Subsingleton (Ext1DA K B) := by
  have hCL : IsSemisimpleModule B (ResP0 K B) := IsSemisimpleRing.isSemisimpleModule
  rw [isSemisimpleModule_iff] at hCL
  obtain ⟨C, hC⟩ := hCL.exists_isCompl (ResP1 K B)
  let p1 : ResP0 K B →ₗ[B] ResP1 K B := Submodule.projectionOnto _ _ hC
  have hsurj : Function.Surjective (resIotaStar K B) := fun h =>
    ⟨h.comp p1, LinearMap.ext fun x => by
      change h (p1 x.1) = h x
      rw [Submodule.projectionOnto_apply_left hC x]⟩
  have htop : ResK0 K B = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hsubM' : Subsingleton (ResM' K B) := ⟨fun m₁ m₂ => by
    obtain ⟨h₁, rfl⟩ := Submodule.mkQ_surjective (ResK0 K B) m₁
    obtain ⟨h₂, rfl⟩ := Submodule.mkQ_surjective (ResK0 K B) m₂
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, htop]
    trivial⟩
  exact (resM'EquivExt1 K B).symm.injective.subsingleton

/-- Key cochain identity: for `g ∈ ker(barD1 K A)` and central `z ∈ Z(A)`,
`c1LAct z.1 g - (b ⊗ φ ↦ z.1 * g (b ⊗ φ)) ∈ range(barD0 K A)`. -/
lemma c1LAct_sub_mul_left_mem_range_barD0 (z : Subalgebra.center K A) {g : BarC1 K A}
    (hg : g ∈ LinearMap.ker (barD1 K A)) :
    c1LAct z.1 g - (LinearMap.mulLeft K z.1).comp g ∈ LinearMap.range (barD0 K A) := by
  let f : BarC0 K A :=
    { toFun := fun φ => -(g (z.1 ⊗ₜ[K] φ))
      map_add' := fun φ₁ φ₂ => by rw [TensorProduct.tmul_add, map_add, neg_add]
      map_smul' := fun r φ => by rw [TensorProduct.tmul_smul, map_smul, smul_neg]; rfl }
  refine ⟨f, TensorProduct.ext' fun a φ => ?_⟩
  have hker := LinearMap.mem_ker.mp hg
  have h1 := LinearMap.congr_fun hker ((a ⊗ₜ[K] z.1) ⊗ₜ[K] φ)
  have h2 := LinearMap.congr_fun hker ((z.1 ⊗ₜ[K] a) ⊗ₜ[K] φ)
  change a * g (z.1 ⊗ₜ[K] φ) - g ((a * z.1) ⊗ₜ[K] φ) + g (a ⊗ₜ[K] dualLAct K A z.1 φ) = 0 at h1
  change z.1 * g (a ⊗ₜ[K] φ) - g ((z.1 * a) ⊗ₜ[K] φ) + g (z.1 ⊗ₜ[K] dualLAct K A a φ) = 0 at h2
  have hza : z.1 * a = a * z.1 := (Subalgebra.mem_center_iff.mp z.2 a).symm
  have hdual : dualLAct K A z.1 φ = dualRAct K A z.1 φ :=
    LinearMap.ext fun x => congrArg φ (Subalgebra.mem_center_iff.mp z.2 x)
  rw [hza] at h2
  rw [hdual] at h1
  change a * (-(g (z.1 ⊗ₜ[K] φ))) - (-(g (z.1 ⊗ₜ[K] dualLAct K A a φ))) =
    g (a ⊗ₜ[K] dualRAct K A z.1 φ) - z.1 * g (a ⊗ₜ[K] φ)
  rw [mul_neg, sub_neg_eq_add]
  have hdiff := congrArg₂ (· - ·) h2 h1
  rw [sub_self] at hdiff
  -- `hdiff : (z * g(a⊗φ) - g(az⊗φ) + g(z⊗a•φ)) - (a * g(z⊗φ) - g(az⊗φ) + g(a⊗φ•z)) = 0`
  have hcancel : -(a * g (z.1 ⊗ₜ[K] φ)) + g (z.1 ⊗ₜ[K] dualLAct K A a φ) -
      (g (a ⊗ₜ[K] dualRAct K A z.1 φ) - z.1 * g (a ⊗ₜ[K] φ)) =
      (z.1 * g (a ⊗ₜ[K] φ) - g ((a * z.1) ⊗ₜ[K] φ) + g (z.1 ⊗ₜ[K] dualLAct K A a φ)) -
      (a * g (z.1 ⊗ₜ[K] φ) - g ((a * z.1) ⊗ₜ[K] φ) + g (a ⊗ₜ[K] dualRAct K A z.1 φ)) := by abel
  exact sub_eq_zero.mp (hcancel.trans hdiff)

/-- Block-splitting equivalence `range (centerToEnd K A (blockIdem iso i)) ≃ₗ[K] Ext1DA K (B i)`
intertwining both left and right actions along `π_i : A → B i`. -/
lemma exists_block_ext_equiv {r : ℕ} {B : Fin r → Type} [∀ i, Ring (B i)] [∀ i, Algebra K (B i)]
    (iso : A ≃ₐ[K] ∀ i : Fin r, B i) (i : Fin r) :
    ∃ (fwd : Ext1DA K A →ₗ[K] Ext1DA K (B i)) (bwd : Ext1DA K (B i) →ₗ[K] Ext1DA K A),
      (∀ x, fwd (bwd x) = x) ∧
      (∀ m, bwd (fwd m) = centerToEnd K A (blockIdem iso i) m) ∧
      (∀ (a : A) (m : Ext1DA K A), fwd (ext1LAct a m) = ext1LAct (iso a i) (fwd m)) ∧
      (∀ (c : A) (m : Ext1DA K A), fwd (ext1RAct c m) = ext1RAct (iso c i) (fwd m)) ∧
      (∀ (b : B i) (x : Ext1DA K (B i)),
        bwd (ext1LAct b x) = ext1LAct (iso.symm (Pi.single i b)) (bwd x)) ∧
      (∀ (b : B i) (x : Ext1DA K (B i)),
        bwd (ext1RAct b x) = ext1RAct (iso.symm (Pi.single i b)) (bwd x)) := by
  let π : A →ₐ[K] B i := (Pi.evalAlgHom K B i).comp iso.toAlgHom
  let ι : B i →ₗ[K] A :=
    { toFun := fun b => iso.symm (Pi.single i b)
      map_add' := fun b₁ b₂ => by simp [Pi.single_add, map_add]
      map_smul' := fun r b => by simp [Pi.single_smul, map_smul] }
  let e : Subalgebra.center K A := blockIdem iso i
  have hπι : ∀ b, π (ι b) = b := fun b => by
    change iso (iso.symm (Pi.single i b)) i = b; rw [iso.apply_symm_apply, Pi.single_eq_same]
  have hιπ : ∀ a, ι (π a) = e.1 * a := fun a => by
    apply iso.injective
    change iso (iso.symm (Pi.single i (iso a i))) = iso (iso.symm (Pi.single i 1) * a)
    rw [map_mul iso, iso.apply_symm_apply, iso.apply_symm_apply]
    funext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  have hι_mul : ∀ b₁ b₂, ι (b₁ * b₂) = ι b₁ * ι b₂ := fun b₁ b₂ => by
    apply iso.injective
    change iso (iso.symm (Pi.single i (b₁ * b₂))) =
      iso (iso.symm (Pi.single i b₁) * iso.symm (Pi.single i b₂))
    rw [map_mul iso, iso.apply_symm_apply, iso.apply_symm_apply, iso.apply_symm_apply]
    funext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  have hι_mul_right : ∀ b (a : A), ι (b * π a) = ι b * a := fun b a => by
    apply iso.injective
    change iso (iso.symm (Pi.single i (b * iso a i))) = iso (iso.symm (Pi.single i b) * a)
    rw [map_mul iso, iso.apply_symm_apply, iso.apply_symm_apply]
    funext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  have hι_mul_left : ∀ (a : A) b, ι (π a * b) = a * ι b := fun a b => by
    apply iso.injective
    change iso (iso.symm (Pi.single i (iso a i * b))) = iso (a * iso.symm (Pi.single i b))
    rw [map_mul iso, iso.apply_symm_apply, iso.apply_symm_apply]
    funext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  have he_idem : e.1 * e.1 = e.1 := by
    apply iso.injective; rw [map_mul]
    change iso (iso.symm (Pi.single i 1)) * iso (iso.symm (Pi.single i 1)) =
      iso (iso.symm (Pi.single i 1))
    rw [iso.apply_symm_apply]
    funext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  -- Cochain maps `fwdC1 : BarC1 K A → BarC1 K (B i)` and `bwdC1 : BarC1 K (B i) → BarC1 K A`:
  let pullπ : (B i →ₗ[K] K) →ₗ[K] (A →ₗ[K] K) := (LinearMap.llcomp K A (B i) K).flip π.toLinearMap
  let pullι : (A →ₗ[K] K) →ₗ[K] (B i →ₗ[K] K) := (LinearMap.llcomp K (B i) A K).flip ι
  let fwdC1 : BarC1 K A →ₗ[K] BarC1 K (B i) :=
    { toFun := fun g => π.toLinearMap.comp (g.comp (TensorProduct.map ι pullπ))
      map_add' := fun g₁ g₂ => TensorProduct.ext' fun b φ => by simp [map_add]
      map_smul' := fun r g => TensorProduct.ext' fun b φ => by simp [map_smul] }
  let bwdC1 : BarC1 K (B i) →ₗ[K] BarC1 K A :=
    { toFun := fun h => ι.comp (h.comp (TensorProduct.map π.toLinearMap pullι))
      map_add' := fun h₁ h₂ => TensorProduct.ext' fun a ψ => by simp [map_add]
      map_smul' := fun r h => TensorProduct.ext' fun a ψ => by simp [map_smul] }
  have hdual_pullπ : ∀ b φ, dualLAct K A (ι b) (pullπ φ) = pullπ (dualLAct K (B i) b φ) :=
    fun b φ => LinearMap.ext fun a => by
      change φ (π (a * ι b)) = φ (π a * b); rw [map_mul, hπι]
  have hdualR_pullπ : ∀ a φ, dualRAct K A a (pullπ φ) = pullπ (dualRAct K (B i) (π a) φ) :=
    fun a φ => LinearMap.ext fun x => by
      change φ (π (a * x)) = φ (π a * π x); rw [map_mul]
  have hdual_pullι : ∀ a ψ, dualLAct K (B i) (π a) (pullι ψ) = pullι (dualLAct K A a ψ) :=
    fun a ψ => LinearMap.ext fun b => by
      change ψ (ι (b * π a)) = ψ (ι b * a); rw [hι_mul_right]
  have hdualR_pullι : ∀ b ψ, dualRAct K (B i) b (pullι ψ) = pullι (dualRAct K A (ι b) ψ) :=
    fun b ψ => LinearMap.ext fun y => by
      change ψ (ι (b * y)) = ψ (ι b * ι y); rw [hι_mul]
  have hfwd_d0 : ∀ f : BarC0 K A, fwdC1 (barD0 K A f) ∈ LinearMap.range (barD0 K (B i)) := fun f =>
    ⟨π.toLinearMap.comp (f.comp pullπ), TensorProduct.ext' fun b φ => by
      change b * π (f (pullπ φ)) - π (f (pullπ (dualLAct K (B i) b φ))) =
        π (ι b * f (pullπ φ) - f (dualLAct K A (ι b) (pullπ φ)))
      rw [map_sub, map_mul, hπι, hdual_pullπ]⟩
  have hbwd_d0 : ∀ f : BarC0 K (B i), bwdC1 (barD0 K (B i) f) ∈ LinearMap.range (barD0 K A) :=
    fun f => ⟨ι.comp (f.comp pullι), TensorProduct.ext' fun a ψ => by
      change a * ι (f (pullι ψ)) - ι (f (pullι (dualLAct K A a ψ))) =
        ι (π a * f (pullι ψ) - f (dualLAct K (B i) (π a) (pullι ψ)))
      rw [map_sub, hι_mul_left, hdual_pullι]⟩
  have hfwd_d1 : ∀ {g}, g ∈ LinearMap.ker (barD1 K A) → fwdC1 g ∈ LinearMap.ker (barD1 K (B i)) :=
    fun {g} hg => LinearMap.mem_ker.mpr (TensorProduct.ext_threefold fun b₁ b₂ φ => by
      have h1 := LinearMap.congr_fun (LinearMap.mem_ker.mp hg) ((ι b₁ ⊗ₜ[K] ι b₂) ⊗ₜ[K] pullπ φ)
      change b₁ * π (g (ι b₂ ⊗ₜ[K] pullπ φ)) - π (g (ι (b₁ * b₂) ⊗ₜ[K] pullπ φ)) +
        π (g (ι b₁ ⊗ₜ[K] pullπ (dualLAct K (B i) b₂ φ))) = 0
      have hfirst : b₁ * π (g (ι b₂ ⊗ₜ[K] pullπ φ)) = π (ι b₁ * g (ι b₂ ⊗ₜ[K] pullπ φ)) := by
        rw [map_mul, hπι]
      rw [hfirst, hι_mul, ← hdual_pullπ, ← map_sub, ← map_add]
      rw [show ι b₁ * g (ι b₂ ⊗ₜ[K] pullπ φ) - g ((ι b₁ * ι b₂) ⊗ₜ[K] pullπ φ) +
        g (ι b₁ ⊗ₜ[K] dualLAct K A (ι b₂) (pullπ φ)) = 0 from h1, map_zero])
  have hbwd_d1 : ∀ {h}, h ∈ LinearMap.ker (barD1 K (B i)) → bwdC1 h ∈ LinearMap.ker (barD1 K A) :=
    fun {h} hh => LinearMap.mem_ker.mpr (TensorProduct.ext_threefold fun a₁ a₂ ψ => by
      have h1 := LinearMap.congr_fun (LinearMap.mem_ker.mp hh) ((π a₁ ⊗ₜ[K] π a₂) ⊗ₜ[K] pullι ψ)
      change a₁ * ι (h (π a₂ ⊗ₜ[K] pullι ψ)) - ι (h (π (a₁ * a₂) ⊗ₜ[K] pullι ψ)) +
        ι (h (π a₁ ⊗ₜ[K] pullι (dualLAct K A a₂ ψ))) = 0
      rw [← hι_mul_left, map_mul π, ← hdual_pullι, ← map_sub, ← map_add]
      rw [show π a₁ * h (π a₂ ⊗ₜ[K] pullι ψ) - h ((π a₁ * π a₂) ⊗ₜ[K] pullι ψ) +
        h (π a₁ ⊗ₜ[K] dualLAct K (B i) (π a₂) (pullι ψ)) = 0 from h1, map_zero])
  let fwdMod : BarC1ModB1 K A →ₗ[K] BarC1ModB1 K (B i) :=
    Submodule.mapQ _ _ fwdC1 (by rintro _ ⟨f, rfl⟩; exact hfwd_d0 f)
  let bwdMod : BarC1ModB1 K (B i) →ₗ[K] BarC1ModB1 K A :=
    Submodule.mapQ _ _ bwdC1 (by rintro _ ⟨f, rfl⟩; exact hbwd_d0 f)
  let fwd : Ext1DA K A →ₗ[K] Ext1DA K (B i) :=
    fwdMod.restrict fun _ ⟨g, hg, hmk⟩ =>
      ⟨fwdC1 g, hfwd_d1 hg, hmk ▸ (Submodule.mapQ_apply _ _ fwdC1 g).symm⟩
  let bwd : Ext1DA K (B i) →ₗ[K] Ext1DA K A :=
    bwdMod.restrict fun _ ⟨h, hh, hmk⟩ =>
      ⟨bwdC1 h, hbwd_d1 hh, hmk ▸ (Submodule.mapQ_apply _ _ bwdC1 h).symm⟩
  refine ⟨fwd, bwd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `fwd (bwd x) = x`:
    rintro ⟨_, h, hh, rfl⟩
    apply Subtype.ext
    change fwdMod (bwdMod ((LinearMap.range (barD0 K (B i))).mkQ h)) =
      (LinearMap.range (barD0 K (B i))).mkQ h
    simp only [fwdMod, bwdMod, Submodule.mkQ_apply, Submodule.mapQ_apply]
    congr 1
    refine TensorProduct.ext' fun b φ => ?_
    change π (ι (h (π (ι b) ⊗ₜ[K] pullι (pullπ φ)))) = h (b ⊗ₜ[K] φ)
    have hpp : pullι (pullπ φ) = φ := LinearMap.ext fun y => congrArg φ (hπι y)
    rw [hπι, hπι, hpp]
  · -- `bwd (fwd m) = centerToEnd K A e m`:
    rintro ⟨_, g, hg, rfl⟩
    apply Subtype.ext
    have hRHS : (centerToEnd K A e ⟨(LinearMap.range (barD0 K A)).mkQ g, ⟨g, hg, rfl⟩⟩).1 =
        (LinearMap.range (barD0 K A)).mkQ (c1LAct e.1 g) := by
      change (MulOpposite.op (MulOpposite.op e.1 ⊗ₜ[K] (1 : A)) •
        (⟨(LinearMap.range (barD0 K A)).mkQ g, ⟨g, hg, rfl⟩⟩ : Ext1DA K A)).1 = _
      rw [ext1Env_smul_left]
      exact c1ModB1LAct_mkQ e.1 g
    rw [hRHS]
    change bwdMod (fwdMod ((LinearMap.range (barD0 K A)).mkQ g)) =
      (LinearMap.range (barD0 K A)).mkQ (c1LAct e.1 g)
    simp only [fwdMod, bwdMod, Submodule.mkQ_apply, Submodule.mapQ_apply]
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    -- Show `bwdC1 (fwdC1 g) = (LinearMap.mulLeft K e.1).comp (c1LAct e.1 g)`!
    have hEq : bwdC1 (fwdC1 g) = (LinearMap.mulLeft K e.1).comp (c1LAct e.1 g) := by
      refine TensorProduct.ext' fun a ψ => ?_
      change ι (π (g (ι (π a) ⊗ₜ[K] pullπ (pullι ψ)))) = e.1 * g (a ⊗ₜ[K] dualRAct K A e.1 ψ)
      have hpp : pullπ (pullι ψ) = dualRAct K A e.1 ψ :=
        LinearMap.ext fun x => congrArg ψ (hιπ x)
      rw [hιπ, hιπ, hpp]
      -- Need `e.1 * g ((e.1 * a) ⊗ₜ φ) = e.1 * g (a ⊗ₜ φ)` for `φ = dualRAct e.1 ψ`!
      let φ := dualRAct K A e.1 ψ
      have hker := LinearMap.mem_ker.mp hg
      have h1 := LinearMap.congr_fun hker ((e.1 ⊗ₜ[K] a) ⊗ₜ[K] φ)
      change e.1 * g (a ⊗ₜ[K] φ) - g ((e.1 * a) ⊗ₜ[K] φ) + g (e.1 ⊗ₜ[K] dualLAct K A a φ) = 0 at h1
      have h2 := LinearMap.congr_fun hker ((e.1 ⊗ₜ[K] e.1) ⊗ₜ[K] dualLAct K A a φ)
      change e.1 * g (e.1 ⊗ₜ[K] dualLAct K A a φ) - g ((e.1 * e.1) ⊗ₜ[K] dualLAct K A a φ) +
        g (e.1 ⊗ₜ[K] dualLAct K A e.1 (dualLAct K A a φ)) = 0 at h2
      have hfix : dualLAct K A e.1 (dualLAct K A a φ) = dualLAct K A a φ :=
        LinearMap.ext fun x => by
          change ψ (e.1 * ((x * e.1) * a)) = ψ (e.1 * (x * a))
          rw [← mul_assoc e.1 (x * e.1) a, ← mul_assoc e.1 x e.1,
            (Subalgebra.mem_center_iff.mp e.2 x).symm, mul_assoc x e.1 e.1, he_idem,
            Subalgebra.mem_center_iff.mp e.2 x, mul_assoc]
      rw [he_idem, hfix, sub_add_cancel] at h2
      have h3 := congrArg (e.1 * ·) h1
      rw [mul_zero, mul_add, mul_sub, ← mul_assoc, he_idem, h2, add_zero, sub_eq_zero] at h3
      exact h3.symm
    rw [hEq]
    have hge : c1LAct e.1 g ∈ LinearMap.ker (barD1 K A) := by
      have h1 := (ext1LAct e.1 ⟨(LinearMap.range (barD0 K A)).mkQ g, ⟨g, hg, rfl⟩⟩).2
      -- Directly verify `barD1 (c1LAct e.1 g) = 0`:
      refine LinearMap.mem_ker.mpr (TensorProduct.ext_threefold fun x y φ => ?_)
      have hcomm : dualRAct K A e.1 (dualLAct K A y φ) = dualLAct K A y (dualRAct K A e.1 φ) :=
        LinearMap.ext fun z => congrArg φ (mul_assoc e.1 z y)
      change x * g (y ⊗ₜ[K] dualRAct K A e.1 φ) - g ((x * y) ⊗ₜ[K] dualRAct K A e.1 φ) +
        g (x ⊗ₜ[K] dualRAct K A e.1 (dualLAct K A y φ)) = 0
      rw [hcomm]
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hg) ((x ⊗ₜ[K] y) ⊗ₜ[K] dualRAct K A e.1 φ)
    have hidem_act : c1LAct e.1 (c1LAct e.1 g) = c1LAct e.1 g :=
      TensorProduct.ext' fun a ψ => congrArg (fun φ => g (a ⊗ₜ[K] φ)) (LinearMap.ext fun x => by
        change ψ (e.1 * (e.1 * x)) = ψ (e.1 * x); rw [← mul_assoc, he_idem])
    have hmem := c1LAct_sub_mul_left_mem_range_barD0 e hge
    rw [hidem_act] at hmem
    simpa [neg_sub] using (LinearMap.range (barD0 K A)).neg_mem hmem
  · -- `fwd` intertwines `ext1LAct`:
    intro a ⟨_, g, hg, rfl⟩
    apply Subtype.ext
    change fwdMod (c1ModB1LAct a ((LinearMap.range (barD0 K A)).mkQ g)) =
      c1ModB1LAct (π a) (fwdMod ((LinearMap.range (barD0 K A)).mkQ g))
    simp only [fwdMod, c1ModB1LAct, Submodule.mkQ_apply, Submodule.mapQ_apply]
    congr 1
    refine TensorProduct.ext' fun b φ => ?_
    change π (g (ι b ⊗ₜ[K] dualRAct K A a (pullπ φ))) =
      π (g (ι b ⊗ₜ[K] pullπ (dualRAct K (B i) (π a) φ)))
    rw [hdualR_pullπ]
  · -- `fwd` intertwines `ext1RAct`:
    intro c ⟨_, g, hg, rfl⟩
    apply Subtype.ext
    change fwdMod (c1ModB1RAct c ((LinearMap.range (barD0 K A)).mkQ g)) =
      c1ModB1RAct (π c) (fwdMod ((LinearMap.range (barD0 K A)).mkQ g))
    simp only [fwdMod, c1ModB1RAct, Submodule.mkQ_apply, Submodule.mapQ_apply]
    congr 1
    refine TensorProduct.ext' fun b φ => by
      change π (g (ι b ⊗ₜ[K] pullπ φ) * c) = π (g (ι b ⊗ₜ[K] pullπ φ)) * π c
      exact map_mul π _ _
  · -- `bwd` intertwines `ext1LAct`:
    intro b ⟨_, h, hh, rfl⟩
    apply Subtype.ext
    change bwdMod (c1ModB1LAct b ((LinearMap.range (barD0 K (B i))).mkQ h)) =
      c1ModB1LAct (ι b) (bwdMod ((LinearMap.range (barD0 K (B i))).mkQ h))
    simp only [bwdMod, c1ModB1LAct, Submodule.mkQ_apply, Submodule.mapQ_apply]
    congr 1
    refine TensorProduct.ext' fun a ψ => ?_
    change ι (h (π a ⊗ₜ[K] dualRAct K (B i) b (pullι ψ))) =
      ι (h (π a ⊗ₜ[K] pullι (dualRAct K A (ι b) ψ)))
    rw [hdualR_pullι]
  · -- `bwd` intertwines `ext1RAct`:
    intro b ⟨_, h, hh, rfl⟩
    apply Subtype.ext
    change bwdMod (c1ModB1RAct b ((LinearMap.range (barD0 K (B i))).mkQ h)) =
      c1ModB1RAct (ι b) (bwdMod ((LinearMap.range (barD0 K (B i))).mkQ h))
    simp only [bwdMod, c1ModB1RAct, Submodule.mkQ_apply, Submodule.mapQ_apply]
    congr 1
    refine TensorProduct.ext' fun a ψ => by
      change ι (h (π a ⊗ₜ[K] pullι ψ) * b) = ι (h (π a ⊗ₜ[K] pullι ψ)) * ι b
      exact hι_mul _ _

/-- Additive action of `MulOpposite.op (u₁ + u₂)` in `(A^e)ᵐᵒᵖ` on `Ext1DA K A`. -/
lemma ext1Env_smul_add (u₁ u₂ : EnvelopingAlgebra K A) (m : Ext1DA K A) :
    MulOpposite.op (u₁ + u₂) • m = MulOpposite.op u₁ • m + MulOpposite.op u₂ • m :=
  LinearMap.congr_fun (congrArg MulOpposite.unop ((ext1EnvAlgHom K A).map_add u₁ u₂)) m

/-- Zero action of `MulOpposite.op 0` in `(A^e)ᵐᵒᵖ` on `Ext1DA K A`. -/
lemma ext1Env_smul_zero (m : Ext1DA K A) :
    MulOpposite.op (0 : EnvelopingAlgebra K A) • m = 0 := by
  have h0 : (0 : EnvelopingAlgebra K A) = (0 : Aᵐᵒᵖ) ⊗ₜ[K] (0 : A) :=
    (TensorProduct.zero_tmul (R := K) (M := Aᵐᵒᵖ) (0 : A)).symm
  rw [h0, ext1Env_smul_tmul]
  obtain ⟨_, g, _, rfl⟩ := m
  apply Subtype.ext
  change c1ModB1RAct (0 : A) (c1ModB1LAct (0 : A) ((LinearMap.range (barD0 K A)).mkQ g)) = 0
  rw [c1ModB1LAct_mkQ, c1ModB1RAct_mkQ]
  have hz : c1RAct (0 : A) (c1LAct (0 : A) g) = 0 :=
    TensorProduct.ext' fun b φ => mul_zero _
  rw [hz, map_zero]

/-- Helper: `(A^e)ᵐᵒᵖ`-action via `fwd` equals `((B i)^e)ᵐᵒᵖ`-action via `π_i^e`. -/
lemma fwd_smul_envOp {r : ℕ} {B : Fin r → Type} [∀ i, Ring (B i)] [∀ i, Algebra K (B i)]
    (iso : A ≃ₐ[K] ∀ i : Fin r, B i) (i : Fin r)
    (fwd : Ext1DA K A →ₗ[K] Ext1DA K (B i))
    (hL : ∀ (a : A) (m : Ext1DA K A), fwd (ext1LAct a m) = ext1LAct (iso a i) (fwd m))
    (hR : ∀ (c : A) (m : Ext1DA K A), fwd (ext1RAct c m) = ext1RAct (iso c i) (fwd m))
    (t : (EnvelopingAlgebra K A)ᵐᵒᵖ) (m : Ext1DA K A) :
    let π : A →ₐ[K] B i := (Pi.evalAlgHom K B i).comp iso.toAlgHom
    let πEnv : EnvelopingAlgebra K A →ₐ[K] EnvelopingAlgebra K (B i) :=
      Algebra.TensorProduct.map π.op π
    fwd (t • m) = MulOpposite.op (πEnv t.unop) • fwd m := by
  intro π πEnv
  change fwd (MulOpposite.op t.unop • m) = MulOpposite.op (πEnv t.unop) • fwd m
  refine TensorProduct.induction_on t.unop
    (by rw [map_zero, ext1Env_smul_zero, ext1Env_smul_zero, map_zero])
    (fun a c => ?_)
    (fun u₁ u₂ h₁ h₂ => by simp only [map_add, MulOpposite.op_add, add_smul, h₁, h₂])
  change fwd (MulOpposite.op (a ⊗ₜ[K] c) • m) = MulOpposite.op (π.op a ⊗ₜ[K] π c) • fwd m
  rw [ext1Env_smul_tmul, ext1Env_smul_tmul, hR, hL]; rfl

/-- Helper: `((B i)^e)ᵐᵒᵖ`-action via `bwd` equals `(A^e)ᵐᵒᵖ`-action on `bwd x`. -/
lemma bwd_smul_envOp {r : ℕ} {B : Fin r → Type} [∀ i, Ring (B i)] [∀ i, Algebra K (B i)]
    (iso : A ≃ₐ[K] ∀ i : Fin r, B i) (i : Fin r)
    (bwd : Ext1DA K (B i) →ₗ[K] Ext1DA K A)
    (hL : ∀ (b : B i) (x : Ext1DA K (B i)),
      bwd (ext1LAct b x) = ext1LAct (iso.symm (Pi.single i b)) (bwd x))
    (hR : ∀ (b : B i) (x : Ext1DA K (B i)),
      bwd (ext1RAct b x) = ext1RAct (iso.symm (Pi.single i b)) (bwd x))
    (s : (EnvelopingAlgebra K (B i))ᵐᵒᵖ) (x : Ext1DA K (B i)) :
    ∃ t : (EnvelopingAlgebra K A)ᵐᵒᵖ, bwd (s • x) = t • bwd x := by
  let ι : B i →ₗ[K] A :=
    { toFun := fun b => iso.symm (Pi.single i b)
      map_add' := fun b₁ b₂ => by simp [Pi.single_add, map_add]
      map_smul' := fun r b => by simp [Pi.single_smul, map_smul] }
  let ιOp : (B i)ᵐᵒᵖ →ₗ[K] Aᵐᵒᵖ :=
    { toFun := fun b => MulOpposite.op (ι b.unop)
      map_add' := fun b₁ b₂ => by change MulOpposite.op (ι (b₁.unop + b₂.unop)) = _
                                  rw [map_add, MulOpposite.op_add]
      map_smul' := fun r b => by change MulOpposite.op (ι (r • b.unop)) = _
                                 rw [map_smul]; rfl }
  let ιEnv : EnvelopingAlgebra K (B i) →ₗ[K] EnvelopingAlgebra K A :=
    TensorProduct.map ιOp ι
  refine ⟨MulOpposite.op (ιEnv s.unop), ?_⟩
  change bwd (MulOpposite.op s.unop • x) = MulOpposite.op (ιEnv s.unop) • bwd x
  refine TensorProduct.induction_on s.unop
    (by rw [map_zero, ext1Env_smul_zero, ext1Env_smul_zero, map_zero])
    (fun a c => ?_)
    (fun u₁ u₂ h₁ h₂ => by simp only [map_add, MulOpposite.op_add, add_smul, h₁, h₂])
  change bwd (MulOpposite.op (a ⊗ₜ[K] c) • x) =
    MulOpposite.op (MulOpposite.op (ι a.unop) ⊗ₜ[K] ι c) • bwd x
  rw [ext1Env_smul_tmul, ext1Env_smul_tmul, hR, hL]; rfl

/-- Indecomposability of `range pi` from `Ext1DA K (B i)` (generalized over `pi` for speed). -/
lemma range_blockIdem_indecomposable {r : ℕ} {B : Fin r → Type}
    [∀ i, Ring (B i)] [∀ i, Algebra K (B i)]
    (iso : A ≃ₐ[K] ∀ i : Fin r, B i) (i : Fin r)
    (pi : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A))
    (fwd : Ext1DA K A →ₗ[K] Ext1DA K (B i)) (bwd : Ext1DA K (B i) →ₗ[K] Ext1DA K A)
    (hfb : ∀ x, fwd (bwd x) = x)
    (hbf : ∀ m, bwd (fwd m) = pi m)
    (hbwdL : ∀ (b : B i) (x : Ext1DA K (B i)),
      bwd (ext1LAct b x) = ext1LAct (iso.symm (Pi.single i b)) (bwd x))
    (hbwdR : ∀ (b : B i) (x : Ext1DA K (B i)),
      bwd (ext1RAct b x) = ext1RAct (iso.symm (Pi.single i b)) (bwd x))
    (hp_idem : pi * pi = pi)
    (hIndB : IsIndecomposable (EnvelopingAlgebra K (B i))ᵐᵒᵖ (Ext1DA K (B i))) :
    IsIndecomposable (EnvelopingAlgebra K A)ᵐᵒᵖ (LinearMap.range pi) := by
  have hbw_eq : ∀ w : LinearMap.range pi, bwd (fwd w.1) = w.1 := fun w => by
    rw [hbf w.1]; obtain ⟨m, hm⟩ := w.2; rw [← hm]; exact LinearMap.congr_fun hp_idem m
  refine ⟨?_, ?_⟩
  · obtain ⟨x₁, x₂, hne⟩ := hIndB.1
    refine ⟨⟨bwd x₁, ⟨bwd x₁, (hbf (bwd x₁)).symm.trans (congrArg bwd (hfb x₁))⟩⟩,
      ⟨bwd x₂, ⟨bwd x₂, (hbf (bwd x₂)).symm.trans (congrArg bwd (hfb x₂))⟩⟩, fun h => hne ?_⟩
    have h1 := congrArg fwd (congrArg Subtype.val h)
    rw [hfb x₁, hfb x₂] at h1; exact h1
  · intro U V hUVinf hUVsup
    let toB (W : Submodule (EnvelopingAlgebra K A)ᵐᵒᵖ (LinearMap.range pi)) :
        Submodule (EnvelopingAlgebra K (B i))ᵐᵒᵖ (Ext1DA K (B i)) :=
      { carrier := {x | ∃ w ∈ W, fwd w.1 = x}
        add_mem' := by rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
                       exact ⟨w₁ + w₂, W.add_mem hw₁ hw₂, map_add fwd _ _⟩
        zero_mem' := ⟨0, W.zero_mem, map_zero fwd⟩
        smul_mem' := by
          rintro s _ ⟨w, hw, rfl⟩
          obtain ⟨t, ht⟩ := bwd_smul_envOp iso i bwd hbwdL hbwdR s (fwd w.1)
          rw [hbw_eq w] at ht
          have htw_mem : t • w ∈ W := W.smul_mem t hw
          refine ⟨t • w, htw_mem, (congrArg fwd ht.symm).trans (hfb _)⟩ }
    have htoB_inf : toB U ⊓ toB V = ⊥ := by
      rw [eq_bot_iff]; rintro x ⟨⟨u, hu, hux⟩, ⟨v, hv, hvx⟩⟩
      have huv : u = v := Subtype.ext (by rw [← hbw_eq u, ← hbw_eq v, hux, hvx])
      have hinf : u ∈ U ⊓ V := ⟨hu, huv ▸ hv⟩
      rw [hUVinf, Submodule.mem_bot] at hinf
      rw [← hux, hinf, Submodule.coe_zero, map_zero]; rfl
    have htoB_sup : toB U ⊔ toB V = ⊤ := by
      rw [eq_top_iff]; intro x _
      let bx : LinearMap.range pi :=
        ⟨bwd x, ⟨bwd x, (hbf (bwd x)).symm.trans (congrArg bwd (hfb x))⟩⟩
      have hbx : bx ∈ U ⊔ V := by rw [hUVsup]; trivial
      rw [Submodule.mem_sup] at hbx
      obtain ⟨u, hu, v, hv, huv⟩ := hbx
      have h1 : x = fwd u.1 + fwd v.1 :=
        (hfb x).symm.trans
          ((congrArg (fun w : LinearMap.range pi => fwd w.1) huv.symm).trans (map_add fwd u.1 v.1))
      rw [h1]
      exact Submodule.add_mem_sup ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    rcases hIndB.2 (toB U) (toB V) htoB_inf htoB_sup with hU0 | hV0
    · left; rw [eq_bot_iff]; intro u hu
      have hmem : fwd u.1 ∈ toB U := ⟨u, hu, rfl⟩
      rw [hU0, Submodule.mem_bot] at hmem
      apply Subtype.ext
      exact (hbw_eq u).symm.trans ((congrArg bwd hmem).trans (map_zero bwd))
    · right; rw [eq_bot_iff]; intro v hv
      have hmem : fwd v.1 ∈ toB V := ⟨v, hv, rfl⟩
      rw [hV0, Submodule.mem_bot] at hmem
      apply Subtype.ext
      exact (hbw_eq v).symm.trans ((congrArg bwd hmem).trans (map_zero bwd))

/-- Linearity proof for `toBlockEndFun`. -/
lemma toBlockEndFun_smul {r : ℕ} {B : Fin r → Type} [∀ i, Ring (B i)] [∀ i, Algebra K (B i)]
    (iso : A ≃ₐ[K] ∀ i : Fin r, B i) (i : Fin r)
    (fwd : Ext1DA K A →ₗ[K] Ext1DA K (B i))
    (bwd : Ext1DA K (B i) →ₗ[K] Ext1DA K A)
    (hfwdL : ∀ (a : A) (m : Ext1DA K A), fwd (ext1LAct a m) = ext1LAct (iso a i) (fwd m))
    (hfwdR : ∀ (c : A) (m : Ext1DA K A), fwd (ext1RAct c m) = ext1RAct (iso c i) (fwd m))
    (hbwdL : ∀ (b : B i) (x : Ext1DA K (B i)),
      bwd (ext1LAct b x) = ext1LAct (iso.symm (Pi.single i b)) (bwd x))
    (hbwdR : ∀ (b : B i) (x : Ext1DA K (B i)),
      bwd (ext1RAct b x) = ext1RAct (iso.symm (Pi.single i b)) (bwd x))
    (F : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A))
    (s : (EnvelopingAlgebra K (B i))ᵐᵒᵖ) (x : Ext1DA K (B i)) :
    fwd (F (bwd (s • x))) = s • fwd (F (bwd x)) := by
  have hFR : ∀ (d : A) (m : Ext1DA K A), F (ext1RAct d m) = ext1RAct d (F m) := fun d m =>
    (congrArg F (ext1Env_smul_right d m).symm).trans
      ((F.map_smul _ m).trans (ext1Env_smul_right d (F m)))
  have hFL : ∀ (d : A) (m : Ext1DA K A), F (ext1LAct d m) = ext1LAct d (F m) := fun d m =>
    (congrArg F (ext1Env_smul_left d m).symm).trans
      ((F.map_smul _ m).trans (ext1Env_smul_left d (F m)))
  change fwd (F (bwd (MulOpposite.op s.unop • x))) =
    MulOpposite.op s.unop • fwd (F (bwd x))
  refine TensorProduct.induction_on s.unop ?_ (fun a c => ?_) (fun u₁ u₂ h₁ h₂ => ?_)
  · exact (congrArg fwd (congrArg F (congrArg bwd (ext1Env_smul_zero x)))).trans
      ((congrArg fwd (congrArg F bwd.map_zero)).trans
        ((congrArg fwd F.map_zero).trans (fwd.map_zero.trans (ext1Env_smul_zero _).symm)))
  · rw [ext1Env_smul_tmul, ext1Env_smul_tmul, hbwdR, hbwdL, hFR, hFL,
      hfwdR, hfwdL, iso.apply_symm_apply, iso.apply_symm_apply,
      Pi.single_eq_same, Pi.single_eq_same]
  · exact (congrArg fwd (congrArg F (congrArg bwd (ext1Env_smul_add u₁ u₂ x)))).trans
      ((congrArg fwd (congrArg F (bwd.map_add _ _))).trans
        ((congrArg fwd (F.map_add _ _)).trans
          ((fwd.map_add _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans
            (ext1Env_smul_add u₁ u₂ (fwd (F (bwd x)))).symm))))

/-- Underlying restriction map `End_{A^e}(Ext1DA K A) → End_{(B i)^e}(Ext1DA K (B i))`. -/
def toBlockEndFun {r : ℕ} {B : Fin r → Type} [∀ i, Ring (B i)] [∀ i, Algebra K (B i)]
    (iso : A ≃ₐ[K] ∀ i : Fin r, B i) (i : Fin r)
    (fwd : Ext1DA K A →ₗ[K] Ext1DA K (B i))
    (bwd : Ext1DA K (B i) →ₗ[K] Ext1DA K A)
    (hfwdL : ∀ (a : A) (m : Ext1DA K A), fwd (ext1LAct a m) = ext1LAct (iso a i) (fwd m))
    (hfwdR : ∀ (c : A) (m : Ext1DA K A), fwd (ext1RAct c m) = ext1RAct (iso c i) (fwd m))
    (hbwdL : ∀ (b : B i) (x : Ext1DA K (B i)),
      bwd (ext1LAct b x) = ext1LAct (iso.symm (Pi.single i b)) (bwd x))
    (hbwdR : ∀ (b : B i) (x : Ext1DA K (B i)),
      bwd (ext1RAct b x) = ext1RAct (iso.symm (Pi.single i b)) (bwd x))
    (F : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A)) :
    Module.End (EnvelopingAlgebra K (B i))ᵐᵒᵖ (Ext1DA K (B i)) where
  toFun x := fwd (F (bwd x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' s x := toBlockEndFun_smul iso i fwd bwd hfwdL hfwdR hbwdL hbwdR F s x

/-- Restriction `K`-algebra hom `End_{A^e}(Ext1DA K A) →ₐ[K] ∀ i : S, End_{(B i)^e}(Ext1DA K (B i))`
along the block projections. -/
def toBlockEndAlgHom {r : ℕ} {B : Fin r → Type} [∀ i, Ring (B i)] [∀ i, Algebra K (B i)]
    (iso : A ≃ₐ[K] ∀ i : Fin r, B i) (S : Set (Fin r))
    (pi : Fin r → Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A))
    (hpi_comm : ∀ i (G : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A)) (m : Ext1DA K A),
      pi i (G m) = G (pi i m))
    (fwd : ∀ i, Ext1DA K A →ₗ[K] Ext1DA K (B i))
    (bwd : ∀ i, Ext1DA K (B i) →ₗ[K] Ext1DA K A)
    (hfb : ∀ i x, fwd i (bwd i x) = x)
    (hbf : ∀ i m, bwd i (fwd i m) = pi i m)
    (hfwdL : ∀ i (a : A) (m : Ext1DA K A), fwd i (ext1LAct a m) = ext1LAct (iso a i) (fwd i m))
    (hfwdR : ∀ i (c : A) (m : Ext1DA K A), fwd i (ext1RAct c m) = ext1RAct (iso c i) (fwd i m))
    (hbwdL : ∀ i (b : B i) (x : Ext1DA K (B i)),
      bwd i (ext1LAct b x) = ext1LAct (iso.symm (Pi.single i b)) (bwd i x))
    (hbwdR : ∀ i (b : B i) (x : Ext1DA K (B i)),
      bwd i (ext1RAct b x) = ext1RAct (iso.symm (Pi.single i b)) (bwd i x)) :
    Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) →ₐ[K]
      (∀ i : S, Module.End (EnvelopingAlgebra K (B i.1))ᵐᵒᵖ (Ext1DA K (B i.1))) where
  toFun F i := toBlockEndFun iso i.1 (fwd i.1) (bwd i.1) (hfwdL i.1) (hfwdR i.1)
    (hbwdL i.1) (hbwdR i.1) F
  map_one' := funext fun i => LinearMap.ext fun x => hfb i.1 x
  map_mul' F G := funext fun i => LinearMap.ext fun x =>
    congrArg (fwd i.1) (congrArg F
      ((hbf i.1 (G (bwd i.1 x))).trans
        ((hpi_comm i.1 G (bwd i.1 x)).trans
          (congrArg G ((hbf i.1 (bwd i.1 x)).symm.trans (congrArg (bwd i.1) (hfb i.1 x)))))).symm)
  map_zero' := funext fun i => LinearMap.ext fun _ => map_zero (fwd i.1)
  map_add' F G := funext fun i => LinearMap.ext fun x => map_add (fwd i.1) (F (bwd i.1 x)) _
  commutes' k := funext fun i => LinearMap.ext fun x => by
    change fwd i.1 ((algebraMap K (Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A)) k)
        (bwd i.1 x)) =
      (algebraMap K (Module.End (EnvelopingAlgebra K (B i.1))ᵐᵒᵖ (Ext1DA K (B i.1))) k) x
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, hfb i.1 x]

/-- Endomorphism-ring clauses (surjectivity, kernel, algebra isomorphism) of `main_proof`. -/
lemma main_proof_end_clauses {K A : Type} [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {r : ℕ} {B : Fin r → Type} [∀ i, Ring (B i)] [∀ i, Algebra K (B i)]
    (iso : A ≃ₐ[K] ∀ i : Fin r, B i) (nonSS : Set (Fin r))
    (p : Fin r → Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A))
    (hp_idem : ∀ i, p i * p i = p i) (hp_sum : ∑ i : Fin r, p i = 1)
    (hp_comm : ∀ i (G : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A)) (m : Ext1DA K A),
      p i (G m) = G (p i m))
    (fwd : ∀ i, Ext1DA K A →ₗ[K] Ext1DA K (B i))
    (bwd : ∀ i, Ext1DA K (B i) →ₗ[K] Ext1DA K A)
    (hfb : ∀ i x, fwd i (bwd i x) = x) (hbf : ∀ i m, bwd i (fwd i m) = p i m)
    (hfwdL : ∀ i (a : A) (m : Ext1DA K A), fwd i (ext1LAct a m) = ext1LAct (iso a i) (fwd i m))
    (hfwdR : ∀ i (c : A) (m : Ext1DA K A), fwd i (ext1RAct c m) = ext1RAct (iso c i) (fwd i m))
    (hbwdL : ∀ i (b : B i) (x : Ext1DA K (B i)),
      bwd i (ext1LAct b x) = ext1LAct (iso.symm (Pi.single i b)) (bwd i x))
    (hbwdR : ∀ i (b : B i) (x : Ext1DA K (B i)),
      bwd i (ext1RAct b x) = ext1RAct (iso.symm (Pi.single i b)) (bwd i x))
    (hSS_bot : ∀ i, i ∉ nonSS → LinearMap.range (p i) = ⊥)
    (hBij_nonSS : ∀ i ∈ nonSS, Function.Bijective (centerToEnd K (B i))) :
    Function.Surjective (centerToEnd K A) ∧
    (∀ z : Subalgebra.center K A,
      centerToEnd K A z = 0 ↔ ∀ i ∈ nonSS, iso z.1 i = 0) ∧
    Nonempty
      (Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) ≃ₐ[K]
        (∀ i : nonSS, Subalgebra.center K (B i.1))) := by
  let toBlockAlg := toBlockEndAlgHom iso nonSS p hp_comm fwd bwd hfb hbf hfwdL hfwdR hbwdL hbwdR
  let centProj : Subalgebra.center K A →ₐ[K] ∀ i : nonSS, Subalgebra.center K (B i.1) :=
    { toFun := fun z i => ⟨iso z.1 i.1, Subalgebra.mem_center_iff.mpr fun b => by
        have h := congrFun (congrArg iso (Subalgebra.mem_center_iff.mp z.2
          (iso.symm (Pi.single i.1 b)))) i.1
        rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, iso.apply_symm_apply,
          Pi.single_eq_same] at h
        exact h⟩
      map_one' := funext fun i => Subtype.ext (by simp)
      map_mul' := fun z₁ z₂ => funext fun i => Subtype.ext (by simp)
      map_zero' := funext fun i => Subtype.ext (by simp)
      map_add' := fun z₁ z₂ => funext fun i => Subtype.ext (by simp)
      commutes' := fun k => funext fun i => Subtype.ext (by simp) }
  have hcentProj_surj : Function.Surjective centProj := fun w => by
    classical
    let v : ∀ i : Fin r, B i := fun i => if hi : i ∈ nonSS then (w ⟨i, hi⟩).1 else 0
    have hv_cent : iso.symm v ∈ Subalgebra.center K A := Subalgebra.mem_center_iff.mpr fun a =>
      iso.injective (by
        rw [map_mul, map_mul, iso.apply_symm_apply]
        funext i
        simp only [Pi.mul_apply, v]
        split_ifs with hi
        · exact Subalgebra.mem_center_iff.mp (w ⟨i, hi⟩).2 (iso a i)
        · simp)
    refine ⟨⟨iso.symm v, hv_cent⟩, funext fun i => Subtype.ext ?_⟩
    change iso (iso.symm v) i.1 = (w i).1
    rw [iso.apply_symm_apply]
    simp [v, i.2]
  have htoBlock_comp : ∀ (z : Subalgebra.center K A) (i : nonSS),
      toBlockAlg (centerToEnd K A z) i = centerToEnd K (B i.1) (centProj z i) := by
    intro z i
    apply LinearMap.ext; intro x
    change fwd i.1 (MulOpposite.op (MulOpposite.op z.1 ⊗ₜ[K] (1 : A)) • bwd i.1 x) =
      MulOpposite.op (MulOpposite.op (iso z.1 i.1) ⊗ₜ[K] (1 : B i.1)) • x
    rw [ext1Env_smul_left, ext1Env_smul_left, hfwdL i.1, hfb i.1]
  have htoBlock_inj : Function.Injective toBlockAlg := by
    intro F G hFG
    apply LinearMap.ext; intro m
    have hsum : m = ∑ i : Fin r, p i m := by
      have := LinearMap.congr_fun hp_sum m
      simpa [LinearMap.sum_apply] using this.symm
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ nonSS
    · have h1 := LinearMap.congr_fun (congrFun hFG ⟨i, hi⟩) (fwd i m)
      change fwd i (F (bwd i (fwd i m))) = fwd i (G (bwd i (fwd i m))) at h1
      rw [hbf i m] at h1
      have h2 := congrArg (bwd i) h1
      have hidem : p i (p i m) = p i m := LinearMap.congr_fun (hp_idem i) m
      have hFcomm : bwd i (fwd i (F (p i m))) = F (p i m) := by
        rw [hbf i, hp_comm i F (p i m), hidem]
      have hGcomm : bwd i (fwd i (G (p i m))) = G (p i m) := by
        rw [hbf i, hp_comm i G (p i m), hidem]
      rw [hFcomm, hGcomm] at h2
      exact h2
    · have h0 : p i m = 0 := by
        have hmem : p i m ∈ LinearMap.range (p i) := ⟨m, rfl⟩
        rw [hSS_bot i hi] at hmem; exact hmem
      rw [h0, map_zero, map_zero]
  let blockCenterEquiv : (∀ i : nonSS, Subalgebra.center K (B i.1)) ≃ₐ[K]
      (∀ i : nonSS, Module.End (EnvelopingAlgebra K (B i.1))ᵐᵒᵖ (Ext1DA K (B i.1))) :=
    AlgEquiv.piCongrRight fun i =>
      AlgEquiv.ofBijective (centerToEnd K (B i.1)) (hBij_nonSS i.1 i.2)
  have htoBlock_surj : Function.Surjective toBlockAlg := fun v => by
    obtain ⟨z, hz⟩ := hcentProj_surj (blockCenterEquiv.symm v)
    refine ⟨centerToEnd K A z, funext fun i => ?_⟩
    rw [htoBlock_comp z i, hz]
    exact congrFun (blockCenterEquiv.apply_symm_apply v) i
  let endEquiv : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) ≃ₐ[K]
      (∀ i : nonSS, Subalgebra.center K (B i.1)) :=
    (AlgEquiv.ofBijective toBlockAlg ⟨htoBlock_inj, htoBlock_surj⟩).trans blockCenterEquiv.symm
  have hbe : ∀ G, blockCenterEquiv (endEquiv G) = toBlockAlg G := fun G =>
    blockCenterEquiv.apply_symm_apply (toBlockAlg G)
  have hSurj : Function.Surjective (centerToEnd K A) := fun F => by
    obtain ⟨z, hz⟩ := hcentProj_surj (endEquiv F)
    refine ⟨z, endEquiv.injective (blockCenterEquiv.injective ?_)⟩
    rw [hbe, hbe]
    funext i
    rw [htoBlock_comp z i, hz]
    exact congrFun (blockCenterEquiv.apply_symm_apply (toBlockAlg F)) i
  have hKer : ∀ z : Subalgebra.center K A,
      centerToEnd K A z = 0 ↔ ∀ i ∈ nonSS, iso z.1 i = 0 := fun z => by
    constructor
    · intro h0 i hi
      have h1 : centerToEnd K (B i) (centProj z ⟨i, hi⟩) = 0 :=
        (htoBlock_comp z ⟨i, hi⟩).symm.trans
          (congrFun ((congrArg toBlockAlg h0).trans toBlockAlg.map_zero) ⟨i, hi⟩)
      have h2 := (hBij_nonSS i hi).1 (h1.trans (centerToEnd K (B i)).map_zero.symm)
      exact congrArg Subtype.val h2
    · intro hall
      apply htoBlock_inj
      refine Eq.trans ?_ (toBlockAlg.map_zero).symm
      funext i
      have hz0 : centProj z i = 0 := Subtype.ext (hall i.1 i.2)
      exact (htoBlock_comp z i).trans ((congrArg (centerToEnd K (B i.1)) hz0).trans
        (centerToEnd K (B i.1)).map_zero)
  exact ⟨hSurj, hKer, ⟨endEquiv⟩⟩

/-- Block-decomposition main body with explicit typeclass instances (prevents `whnf` blowup). -/
lemma main_proof_of_decomp {K A : Type} [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {r : ℕ} {B : Fin r → Type} [∀ i, Ring (B i)] [∀ i, Algebra K (B i)]
    [∀ i, Module.Finite K (B i)] (iso : A ≃ₐ[K] ∀ i : Fin r, B i)
    (hHer : IsLeftHereditary A) (hConn : ∀ i, IsConnectedRing (B i)) :
    let nonSS : Set (Fin r) := {i | ¬ IsSemisimpleRing (B i)}
    (∀ i, i ∉ nonSS → LinearMap.range (centerToEnd K A (blockIdem iso i)) = ⊥) ∧
    (∀ i, i ∈ nonSS →
      IsIndecomposable (EnvelopingAlgebra K A)ᵐᵒᵖ
        (LinearMap.range (centerToEnd K A (blockIdem iso i)))) ∧
    DirectSum.IsInternal
      (fun i : nonSS => LinearMap.range (centerToEnd K A (blockIdem iso i.1))) ∧
    Function.Surjective (centerToEnd K A) ∧
    (∀ z : Subalgebra.center K A,
      centerToEnd K A z = 0 ↔ ∀ i ∈ nonSS, iso z.1 i = 0) ∧
    Nonempty
      (Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) ≃ₐ[K]
        (∀ i : nonSS, Subalgebra.center K (B i.1))) := by
  dsimp only
  let nonSS : Set (Fin r) := {i | ¬ IsSemisimpleRing (B i)}
  let e : Fin r → Subalgebra.center K A := fun i => blockIdem iso i
  let p : Fin r → Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) :=
    fun i => centerToEnd K A (e i)
  have he_idem : ∀ i, e i * e i = e i := fun i => Subtype.ext (iso.injective (by
    change iso (iso.symm (Pi.single i 1) * iso.symm (Pi.single i 1)) =
      iso (iso.symm (Pi.single i 1))
    rw [map_mul, iso.apply_symm_apply]
    funext j; by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]))
  have he_orth : ∀ i j, i ≠ j → e i * e j = 0 := fun i j hij => Subtype.ext (iso.injective (by
    change iso (iso.symm (Pi.single i 1) * iso.symm (Pi.single j 1)) = iso 0
    rw [map_mul, map_zero, iso.apply_symm_apply, iso.apply_symm_apply]
    funext k; by_cases hki : k = i
    · subst hki; simp [Pi.single_eq_of_ne hij]
    · simp [Pi.single_eq_of_ne hki]))
  have he_sum : ∑ i : Fin r, e i = 1 := Subtype.ext (iso.injective (by
    rw [AddSubmonoidClass.coe_finsetSum, map_sum, OneMemClass.coe_one, map_one]
    funext j
    simp only [Finset.sum_apply, Pi.one_apply]
    rw [Finset.sum_eq_single j]
    · change iso (iso.symm (Pi.single j 1)) j = 1
      rw [iso.apply_symm_apply, Pi.single_eq_same]
    · intro i _ hij
      change iso (iso.symm (Pi.single i 1)) j = 0
      rw [iso.apply_symm_apply, Pi.single_eq_of_ne (Ne.symm hij)]
    · intro hj; exact (hj (Finset.mem_univ j)).elim))
  have hp_idem : ∀ i, p i * p i = p i := fun i => by rw [← map_mul, he_idem i]
  have hp_orth : ∀ i j, i ≠ j → p i * p j = 0 := fun i j hij => by
    rw [← map_mul, he_orth i j hij, map_zero]
  have hp_sum : ∑ i : Fin r, p i = 1 := by rw [← map_sum, he_sum, map_one]
  have hExBlock := fun i => exists_block_ext_equiv (K := K) (A := A) iso i
  choose fwd bwd hfb hbf hfwdL hfwdR hbwdL hbwdR using hExBlock
  have hSS_bot : ∀ i, i ∉ nonSS → LinearMap.range (p i) = ⊥ := by
    intro i hi
    have hss : IsSemisimpleRing (B i) := not_not.mp hi
    have hsub := subsingleton_ext1DA_of_isSemisimpleRing (K := K) (B i)
    rw [eq_bot_iff]
    rintro _ ⟨m, rfl⟩
    rw [← hbf i m, Subsingleton.elim (fwd i m) 0, map_zero]; rfl
  have hConn_nonSS : ∀ i ∈ nonSS,
      Function.Bijective (centerToEnd K (B i)) ∧
      IsIndecomposable (EnvelopingAlgebra K (B i))ᵐᵒᵖ (Ext1DA K (B i)) := fun i hi =>
    connected_main (K := K) (A := B i) (isLeftHereditary_block iso hHer i) (hConn i) hi
  have hInd_nonSS : ∀ i, i ∈ nonSS →
      IsIndecomposable (EnvelopingAlgebra K A)ᵐᵒᵖ (LinearMap.range (p i)) := fun i hi =>
    range_blockIdem_indecomposable iso i (p i) (fwd i) (bwd i) (hfb i) (hbf i) (hbwdL i) (hbwdR i)
      (hp_idem i) (hConn_nonSS i hi).2
  have hInternal : DirectSum.IsInternal
      (fun i : nonSS => LinearMap.range (p i.1)) := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · rw [iSupIndep_def]
      intro i
      rw [disjoint_iff, eq_bot_iff]
      rintro m ⟨⟨x, rfl⟩, hm2⟩
      have hkill : ∀ y ∈ ⨆ j : nonSS, ⨆ (_ : j ≠ i), LinearMap.range (p j.1), p i.1 y = 0 := by
        intro y hy
        have hle : (⨆ j : nonSS, ⨆ (_ : j ≠ i), LinearMap.range (p j.1)) ≤
            LinearMap.ker (p i.1) := by
          refine iSup_le fun j => iSup_le fun hji => ?_
          rintro _ ⟨z, rfl⟩
          rw [LinearMap.mem_ker]
          exact LinearMap.congr_fun (hp_orth i.1 j.1 (fun h => hji (Subtype.ext h.symm))) z
        exact LinearMap.mem_ker.mp (hle hy)
      have h1 := hkill (p i.1 x) hm2
      have h2 := LinearMap.congr_fun (hp_idem i.1) x
      change p i.1 (p i.1 x) = p i.1 x at h2
      rw [← h2, h1]; rfl
    · rw [eq_top_iff]; intro m _
      have hsum : m = ∑ i : Fin r, p i m := by
        have := LinearMap.congr_fun hp_sum m
        simpa [LinearMap.sum_apply] using this.symm
      rw [hsum]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : i ∈ nonSS
      · exact le_iSup (fun j : nonSS => LinearMap.range (p j.1)) ⟨i, hi⟩ ⟨m, rfl⟩
      · have h0 : p i m = 0 := by
          have hmem : p i m ∈ LinearMap.range (p i) := ⟨m, rfl⟩
          rw [hSS_bot i hi] at hmem; exact hmem
        rw [h0]; exact Submodule.zero_mem _
  have hp_comm : ∀ i (G : Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A)) (m : Ext1DA K A),
      p i (G m) = G (p i m) := fun i G m =>
    (G.map_smul (MulOpposite.op (MulOpposite.op (e i).1 ⊗ₜ[K] (1 : A))) m).symm
  obtain ⟨hSurj, hKer, hEquiv⟩ := main_proof_end_clauses iso nonSS p hp_idem hp_sum
    hp_comm fwd bwd hfb hbf hfwdL hfwdR hbwdL hbwdR hSS_bot (fun i hi => (hConn_nonSS i hi).1)
  exact ⟨hSS_bot, hInd_nonSS, hInternal, hSurj, hKer, hEquiv⟩

/-- Complete proof of `OMA.S_mo_265604.main`. -/
lemma main_proof :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
      IsLeftHereditary A →
      ¬ IsSemisimpleRing A →
      ∃ (r : ℕ) (B : Fin r → Type) (_ : ∀ i, Ring (B i)) (_ : ∀ i, Algebra K (B i))
        (_ : ∀ i, Module.Finite K (B i)) (iso : A ≃ₐ[K] ∀ i : Fin r, B i),
        (∀ i, IsConnectedRing (B i)) ∧
        let nonSS : Set (Fin r) := {i | ¬ IsSemisimpleRing (B i)}
        (∀ i, i ∉ nonSS → LinearMap.range (centerToEnd K A (blockIdem iso i)) = ⊥) ∧
        (∀ i, i ∈ nonSS →
          IsIndecomposable (EnvelopingAlgebra K A)ᵐᵒᵖ
            (LinearMap.range (centerToEnd K A (blockIdem iso i)))) ∧
        DirectSum.IsInternal
          (fun i : nonSS => LinearMap.range (centerToEnd K A (blockIdem iso i.1))) ∧
        Function.Surjective (centerToEnd K A) ∧
        (∀ z : Subalgebra.center K A,
          centerToEnd K A z = 0 ↔ ∀ i ∈ nonSS, iso z.1 i = 0) ∧
        Nonempty
          (Module.End (EnvelopingAlgebra K A)ᵐᵒᵖ (Ext1DA K A) ≃ₐ[K]
            (∀ i : nonSS, Subalgebra.center K (B i.1))) := by
  intro K A _ _ _ _ hHer _
  obtain ⟨r, B, hR, hA, hF, ⟨iso⟩, hConn⟩ :=
    exists_connected_block_decomp (K := K) (Module.finrank K A) A (le_refl _)
  exact ⟨r, B, hR, hA, hF, iso, hConn,
    @main_proof_of_decomp K A _ _ _ _ r B hR hA hF iso hHer hConn⟩

end Section5BlocksAndMain

end OMA_mo_265604_Proof

theorem OMA.solution : type_of% @OMA.S_mo_265604.main := OMA_mo_265604_Proof.main_proof
