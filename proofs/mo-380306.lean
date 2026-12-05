import OMAStatements.S_mo_380306

/-!
# Proof that the category of Yetter-Drinfeld modules over a Hopf algebra is abelian

Source: https://mathoverflow.net/questions/380306
-/

namespace OMA.S_mo_380306

open CategoryTheory CategoryTheory.Limits

universe u v w

section Helpers

/-- Two-sided `lTensor` preservation of `ydConj` by any `H`-linear `k`-linear map. -/
theorem lTensor_ydConj {k : Type u} {H : Type v} {M N : Type w}
    [CommRing k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module H M] [Module H N] [IsScalarTower k H M] [IsScalarTower k H N]
    (f : M →ₗ[k] N) (hf : ∀ (h : H) (m : M), f (h • m) = h • f m) (h : H) :
    LinearMap.lTensor H f ∘ₗ ydConj k H M h = ydConj k H N h ∘ₗ LinearMap.lTensor H f := by
  dsimp only [ydConj]
  set t : TensorProduct k H (TensorProduct k H H) :=
    LinearMap.lTensor H (CoalgebraStruct.comul (R := k)) (CoalgebraStruct.comul (R := k) h)
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a bc =>
    induction bc using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      apply TensorProduct.ext'
      intro x y
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.lift.tmul,
        ydMid, ydInner, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.flip_apply,
        tensorMapBilinear, TensorProduct.map_tmul, actLinearMap, hf b y]
    | add bc₁ bc₂ ih₁ ih₂ =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_comp, LinearMap.comp_add,
        ih₁, ih₂]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, ih₁, ih₂]

/-- Naturality of `TensorProduct.assoc ∘ₗ rTensor φ` with respect to `lTensor H f`. -/
theorem lTensor_lTensor_assoc_rTensor {k : Type u} {H : Type v} {A B : Type w}
    [CommRing k] [AddCommGroup H] [AddCommGroup A] [AddCommGroup B]
    [Module k H] [Module k A] [Module k B]
    (φ : H →ₗ[k] TensorProduct k H H) (f : A →ₗ[k] B) :
    LinearMap.lTensor H (LinearMap.lTensor H f) ∘ₗ
        (↑(TensorProduct.assoc k H H A) ∘ₗ LinearMap.rTensor A φ) =
      (↑(TensorProduct.assoc k H H B) ∘ₗ LinearMap.rTensor B φ) ∘ₗ LinearMap.lTensor H f := by
  apply TensorProduct.ext'
  intro h a
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  induction (φ h) using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add p q ih₁ ih₂ =>
    simp only [TensorProduct.add_tmul, map_add]
    exact congrArg₂ (· + ·) ih₁ ih₂

/-- Naturality of `rTensor ε` with respect to `lTensor H f` and `lTensor k f`. -/
theorem lTensor_rTensor_counit {k : Type u} {H : Type v} {A B : Type w}
    [CommRing k] [AddCommGroup H] [AddCommGroup A] [AddCommGroup B]
    [Module k H] [Module k A] [Module k B]
    (ε : H →ₗ[k] k) (f : A →ₗ[k] B) :
    LinearMap.lTensor k f ∘ₗ LinearMap.rTensor A ε =
      LinearMap.rTensor B ε ∘ₗ LinearMap.lTensor H f := by
  apply TensorProduct.ext'
  intro h a
  simp

/-- Naturality of `(TensorProduct.mk k k _) 1` with respect to `lTensor k f`. -/
theorem lTensor_mk_one {k : Type u} {A B : Type w}
    [CommRing k] [AddCommGroup A] [AddCommGroup B] [Module k A] [Module k B]
    (f : A →ₗ[k] B) :
    LinearMap.lTensor k f ∘ₗ (TensorProduct.mk k k A) 1 =
      (TensorProduct.mk k k B) 1 ∘ₗ f := by
  ext a
  simp

/-- Left cancellation of an `LinearMap` composition admitting a left inverse. -/
theorem linear_left_cancel {k A B C : Type*} [CommSemiring k]
    [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    [Module k A] [Module k B] [Module k C]
    {p : B →ₗ[k] A} {ι : A →ₗ[k] B} (hp : p ∘ₗ ι = LinearMap.id)
    {f g : C →ₗ[k] A} (h : ι ∘ₗ f = ι ∘ₗ g) : f = g := by
  calc f = LinearMap.id ∘ₗ f := (LinearMap.id_comp f).symm
  _ = (p ∘ₗ ι) ∘ₗ f := by rw [hp]
  _ = p ∘ₗ (ι ∘ₗ f) := LinearMap.comp_assoc _ _ _
  _ = p ∘ₗ (ι ∘ₗ g) := by rw [h]
  _ = (p ∘ₗ ι) ∘ₗ g := (LinearMap.comp_assoc _ _ _).symm
  _ = g := by rw [hp, LinearMap.id_comp]

/-- `LinearMap.lTensor` distributes over finite sums. -/
theorem lTensor_finset_sum {k H M N : Type*} [CommRing k] [AddCommGroup H]
    [AddCommGroup M] [AddCommGroup N] [Module k H] [Module k M] [Module k N]
    {ι : Type*} (s : Finset ι) (g : ι → M →ₗ[k] N) :
    LinearMap.lTensor H (∑ i ∈ s, g i) = ∑ i ∈ s, LinearMap.lTensor H (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, LinearMap.lTensor_add, ih]

end Helpers

section Preadditive

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]

theorem hom_ext {M N : YDModule k H} {f g : M ⟶ N}
    (h : f.toLinearMap = g.toLinearMap) : f = g := by
  have haux : ∀ f' g' : YDHom M N, f'.toLinearMap = g'.toLinearMap → f' = g' := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl
    rfl
  exact haux f g h

instance {M N : YDModule k H} : Zero (M ⟶ N) where
  zero :=
    { toLinearMap := 0
      map_smul_H' := fun _ _ => by simp
      map_coact' := by simp }

instance {M N : YDModule k H} : Add (M ⟶ N) where
  add f g :=
    { toLinearMap := f.toLinearMap + g.toLinearMap
      map_smul_H' := fun h m => by simp [f.map_smul_H', g.map_smul_H', smul_add]
      map_coact' := by simp [LinearMap.add_comp, LinearMap.comp_add,
        f.map_coact', g.map_coact'] }

instance {M N : YDModule k H} : Neg (M ⟶ N) where
  neg f :=
    { toLinearMap := -f.toLinearMap
      map_smul_H' := fun h m => by simp [f.map_smul_H']
      map_coact' := by simp [f.map_coact'] }

instance {M N : YDModule k H} : Sub (M ⟶ N) where
  sub f g :=
    { toLinearMap := f.toLinearMap - g.toLinearMap
      map_smul_H' := fun h m => by simp [f.map_smul_H', g.map_smul_H', smul_sub]
      map_coact' := by simp [LinearMap.sub_comp, LinearMap.comp_sub,
        f.map_coact', g.map_coact'] }

@[simp] theorem YDHom.toLinearMap_zero {M N : YDModule k H} :
    (0 : M ⟶ N).toLinearMap = 0 := rfl

@[simp] theorem YDHom.toLinearMap_add {M N : YDModule k H} (f g : M ⟶ N) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl

@[simp] theorem YDHom.toLinearMap_neg {M N : YDModule k H} (f : M ⟶ N) :
    (-f).toLinearMap = -f.toLinearMap := rfl

@[simp] theorem YDHom.toLinearMap_sub {M N : YDModule k H} (f g : M ⟶ N) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := rfl

@[simp] theorem YDHom.toLinearMap_id {M : YDModule k H} :
    (𝟙 M : M ⟶ M).toLinearMap = LinearMap.id := rfl

@[simp] theorem YDHom.toLinearMap_comp {M N P : YDModule k H} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := rfl

instance {M N : YDModule k H} : AddCommGroup (M ⟶ N) where
  add := (· + ·)
  add_assoc a b c := by apply hom_ext; ext; exact add_assoc _ _ _
  zero := 0
  zero_add a := by apply hom_ext; ext; exact zero_add _
  add_zero a := by apply hom_ext; ext; exact add_zero _
  nsmul := nsmulRec
  neg := fun a => -a
  sub := (· - ·)
  zsmul := zsmulRec
  neg_add_cancel a := by apply hom_ext; ext; exact neg_add_cancel _
  add_comm a b := by apply hom_ext; ext; exact add_comm _ _
  sub_eq_add_neg a b := by apply hom_ext; ext; exact sub_eq_add_neg _ _

noncomputable instance : Preadditive (YDModule k H) where
  add_comp _ _ _ f g h := by apply hom_ext; ext m; simp
  comp_add _ _ _ f g h := by apply hom_ext; ext m; simp

end Preadditive

section FiniteProducts

variable (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]

private noncomputable def prodYD {n : ℕ} (F : Discrete (Fin n) ⥤ YDModule k H) :
    YDModule k H where
  carrier := ∀ i : Fin n, (F.obj ⟨i⟩).carrier
  addCommGroup := Pi.addCommGroup
  moduleK := Pi.module _ _ k
  moduleH := Pi.module _ _ H
  scalarTower := Pi.isScalarTower
  coact := ∑ i : Fin n,
    LinearMap.lTensor H (LinearMap.single k (fun j => (F.obj ⟨j⟩).carrier) i) ∘ₗ
      (F.obj ⟨i⟩).coact ∘ₗ LinearMap.proj i
  coassoc := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    let Mfam : Fin n → Type (max u v) := fun j => (F.obj ⟨j⟩).carrier
    let s : Mfam i →ₗ[k] (∀ j, Mfam j) := LinearMap.single k Mfam i
    have h1 := lTensor_lTensor_assoc_rTensor (k := k) (H := H)
      (CoalgebraStruct.comul (R := k) (A := H)) s
    have h1x := congrArg (fun L => L ((F.obj ⟨i⟩).coact (LinearMap.proj (R := k) (φ := Mfam) i x))) h1
    simp only [LinearMap.comp_apply] at h1x
    have hico := congrArg (fun L => L (LinearMap.proj (R := k) (φ := Mfam) i x)) (F.obj ⟨i⟩).coassoc
    simp only [LinearMap.comp_apply] at hico
    rw [← h1x, hico]
    have hcomm : LinearMap.lTensor H (∑ j : Fin n,
        LinearMap.lTensor H (LinearMap.single k Mfam j) ∘ₗ
          (F.obj ⟨j⟩).coact ∘ₗ LinearMap.proj j) ∘ₗ
        LinearMap.lTensor H s =
        LinearMap.lTensor H (LinearMap.lTensor H s) ∘ₗ
          LinearMap.lTensor H ((F.obj ⟨i⟩).coact) := by
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
      congr 1
      apply LinearMap.ext
      intro y
      simp only [LinearMap.comp_apply, LinearMap.sum_apply]
      rw [Finset.sum_eq_single i]
      · simp [s]
      · intro j _ hji
        have h0 : LinearMap.proj (R := k) (φ := Mfam) j (s y) = 0 := by
          simp [s, LinearMap.proj_apply, LinearMap.single_apply, hji.symm]
        simp [h0]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hx2 := congrArg (fun L => L ((F.obj ⟨i⟩).coact (LinearMap.proj (R := k) (φ := Mfam) i x))) hcomm
    simp only [LinearMap.comp_apply] at hx2
    exact hx2.symm
  counit := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    let Mfam : Fin n → Type (max u v) := fun j => (F.obj ⟨j⟩).carrier
    have hsingle : ∀ (i : Fin n) (y : Mfam i),
        LinearMap.lTensor k (LinearMap.single k Mfam i)
          ((TensorProduct.mk k k (Mfam i)) 1 y) =
          (TensorProduct.mk k k (∀ j, Mfam j)) 1 (LinearMap.single k Mfam i y) :=
      fun i y => by simp
    calc ∑ i : Fin n, LinearMap.rTensor (∀ j, Mfam j) (CoalgebraStruct.counit (R := k))
          (LinearMap.lTensor H (LinearMap.single k Mfam i) ((F.obj ⟨i⟩).coact (x i)))
      = ∑ i : Fin n, LinearMap.lTensor k (LinearMap.single k Mfam i)
          (LinearMap.rTensor (Mfam i) (CoalgebraStruct.counit (R := k))
            ((F.obj ⟨i⟩).coact (x i))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact (congrArg (fun L => L ((F.obj ⟨i⟩).coact (x i)))
              (lTensor_rTensor_counit (CoalgebraStruct.counit (R := k))
                (LinearMap.single k Mfam i))).symm
    _ = ∑ i : Fin n, (TensorProduct.mk k k (∀ j, Mfam j)) 1
          (LinearMap.single k Mfam i (x i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hci := congrArg (fun L => L (x i)) (F.obj ⟨i⟩).counit
            simp only [LinearMap.comp_apply] at hci
            rw [hci, hsingle]
    _ = (TensorProduct.mk k k (∀ j, Mfam j)) 1 (∑ i : Fin n, LinearMap.single k Mfam i (x i)) := by
            rw [← map_sum]
    _ = (TensorProduct.mk k k (∀ j, Mfam j)) 1 x := by
            congr 1
            funext j
            simp [Finset.sum_apply]
  yd_compat := fun h x => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    let Mfam : Fin n → Type (max u v) := fun j => (F.obj ⟨j⟩).carrier
    have hs_smul : ∀ (a : H) (y : Mfam i),
        LinearMap.single k Mfam i (a • y) = a • LinearMap.single k Mfam i y := by
      intro a y
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hlt := congrArg (fun L => L ((F.obj ⟨i⟩).coact (x i)))
      (lTensor_ydConj (LinearMap.single k Mfam i) hs_smul h)
    simp only [LinearMap.comp_apply] at hlt
    change LinearMap.lTensor H (LinearMap.single k Mfam i) ((F.obj ⟨i⟩).coact (h • x i)) = _
    rw [(F.obj ⟨i⟩).yd_compat h (x i)]
    exact hlt

private theorem prodYD_proj_coact {n : ℕ} (F : Discrete (Fin n) ⥤ YDModule k H) (i : Fin n) :
    LinearMap.lTensor H (LinearMap.proj (R := k) (φ := fun j => (F.obj ⟨j⟩).carrier) i) ∘ₗ
        (∑ j : Fin n,
          LinearMap.lTensor H (LinearMap.single k (fun j => (F.obj ⟨j⟩).carrier) j) ∘ₗ
            (F.obj ⟨j⟩).coact ∘ₗ LinearMap.proj j) =
      (F.obj ⟨i⟩).coact ∘ₗ LinearMap.proj i := by
  apply LinearMap.ext
  intro x
  let Mfam : Fin n → Type (max u v) := fun j => (F.obj ⟨j⟩).carrier
  rw [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_eq_single i]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply,
      ← LinearMap.comp_apply (LinearMap.lTensor H (LinearMap.proj (R := k) (φ := Mfam) i)),
      ← LinearMap.lTensor_comp]
    have hcomp : LinearMap.proj (R := k) (φ := Mfam) i ∘ₗ LinearMap.single k Mfam i =
        LinearMap.id := by
      ext y; simp
    rw [hcomp, LinearMap.lTensor_id, LinearMap.id_apply]
  · intro j _ hji
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      ← LinearMap.comp_apply (LinearMap.lTensor H (LinearMap.proj (R := k) (φ := Mfam) i)),
      ← LinearMap.lTensor_comp]
    have hcomp : LinearMap.proj (R := k) (φ := Mfam) i ∘ₗ LinearMap.single k Mfam j = 0 := by
      ext y; simp [hji.symm]
    rw [hcomp, LinearMap.lTensor_zero, LinearMap.zero_apply]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem prodYD_lift_coact {n : ℕ} (F : Discrete (Fin n) ⥤ YDModule k H) (W : YDModule k H)
    (πi : (i : Fin n) → W.carrier →ₗ[k] (F.obj ⟨i⟩).carrier)
    (hπ : ∀ i, LinearMap.lTensor H (πi i) ∘ₗ W.coact = (F.obj ⟨i⟩).coact ∘ₗ πi i) :
    LinearMap.lTensor H (LinearMap.pi πi) ∘ₗ W.coact =
      (∑ i : Fin n,
        LinearMap.lTensor H (LinearMap.single k (fun j => (F.obj ⟨j⟩).carrier) i) ∘ₗ
          (F.obj ⟨i⟩).coact ∘ₗ LinearMap.proj i) ∘ₗ
      LinearMap.pi πi := by
  apply LinearMap.ext
  intro x
  let Mfam : Fin n → Type (max u v) := fun j => (F.obj ⟨j⟩).carrier
  have hpi : LinearMap.pi πi = ∑ i : Fin n, LinearMap.single k Mfam i ∘ₗ πi i := by
    apply LinearMap.ext
    intro y
    funext j
    simp [Finset.sum_apply]
  rw [LinearMap.comp_apply]
  conv_lhs => rw [hpi, lTensor_finset_sum]
  rw [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, LinearMap.lTensor_comp, LinearMap.comp_apply,
    ← LinearMap.comp_apply (LinearMap.lTensor H (πi i)) W.coact, hπ i,
    LinearMap.comp_apply, LinearMap.comp_apply]
  rfl

private noncomputable def prodProj {n : ℕ}
    (F : Discrete (Fin n) ⥤ YDModule k H) (i : Fin n) :
    prodYD k H F ⟶ F.obj ⟨i⟩ where
  toLinearMap := LinearMap.proj i
  map_smul_H' _ _ := rfl
  map_coact' := prodYD_proj_coact k H F i

noncomputable instance : HasFiniteProducts (YDModule k H) :=
  HasFiniteProducts.mk fun n =>
    { has_limit := fun F => HasLimit.mk
        { cone :=
            { pt := prodYD k H F
              π := Discrete.natTrans fun ⟨i⟩ => prodProj k H F i }
          isLimit :=
            { lift := fun s =>
                let Mfam : Fin n → Type (max u v) := fun j => (F.obj ⟨j⟩).carrier
                let πi : (i : Fin n) → s.pt.carrier →ₗ[k] Mfam i :=
                  fun i => (s.π.app ⟨i⟩ : s.pt ⟶ F.obj ⟨i⟩).toLinearMap
                { toLinearMap := LinearMap.pi πi
                  map_smul_H' := fun h x => by
                    funext i
                    exact (s.π.app ⟨i⟩ : s.pt ⟶ F.obj ⟨i⟩).map_smul_H' h x
                  map_coact' := prodYD_lift_coact k H F s.pt πi fun i =>
                    (s.π.app ⟨i⟩ : s.pt ⟶ F.obj ⟨i⟩).map_coact' }
              fac := fun s ⟨i⟩ => by apply hom_ext; ext x; rfl
              uniq := fun s m hm => by
                apply hom_ext
                apply LinearMap.ext
                intro x
                funext i
                exact congrArg (fun (f : s.pt ⟶ F.obj ⟨i⟩) => f.toLinearMap x) (hm ⟨i⟩) } } }

end FiniteProducts

section Kernels

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]

private def kerSubmodule {M N : YDModule k H} (f : M ⟶ N) : Submodule k M.carrier :=
  LinearMap.ker f.toLinearMap

private instance {M N : YDModule k H} (f : M ⟶ N) : SMul H (kerSubmodule f) where
  smul h x := ⟨h • x.1, by
    change f.toLinearMap (h • x.1) = 0
    rw [f.map_smul_H', show f.toLinearMap x.1 = 0 from x.2, smul_zero]⟩

private instance {M N : YDModule k H} (f : M ⟶ N) : Module H (kerSubmodule f) where
  one_smul x := Subtype.ext (one_smul H x.1)
  mul_smul h₁ h₂ x := Subtype.ext (mul_smul h₁ h₂ x.1)
  smul_zero h := Subtype.ext (smul_zero h)
  smul_add h x y := Subtype.ext (smul_add h x.1 y.1)
  add_smul h₁ h₂ x := Subtype.ext (add_smul h₁ h₂ x.1)
  zero_smul x := Subtype.ext (zero_smul H x.1)

private instance {M N : YDModule k H} (f : M ⟶ N) : IsScalarTower k H (kerSubmodule f) where
  smul_assoc c h x := Subtype.ext (smul_assoc c h x.1)

private theorem ker_splitting {M N : YDModule k H} (f : M ⟶ N) :
    ∃ (p : M.carrier →ₗ[k] kerSubmodule f) (g : N.carrier →ₗ[k] M.carrier),
      p ∘ₗ (kerSubmodule f).subtype = LinearMap.id ∧
      (kerSubmodule f).subtype ∘ₗ p + g ∘ₗ f.toLinearMap = LinearMap.id := by
  let K := kerSubmodule f
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
  let s : M.carrier →ₗ[k] M.carrier := LinearMap.id - K.subtype ∘ₗ p
  have hs_ker : ∀ m : M.carrier, s m ∈ LinearMap.ker p := by
    intro m
    change p (m - K.subtype (p m)) = 0
    rw [map_sub, ← LinearMap.comp_apply p K.subtype, hp, LinearMap.id_apply, sub_self]
  have hfinj : (f.toLinearMap ∘ₗ (LinearMap.ker p).subtype).ker = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨u, hu⟩ hfu
    change f.toLinearMap u = 0 at hfu
    have huK : u ∈ K := hfu
    have hpu : p u = 0 := hu
    have h1 := congrArg (fun L => L ⟨u, huK⟩) hp
    change p u = ⟨u, huK⟩ at h1
    rw [hpu] at h1
    have hval : u = 0 := congrArg Subtype.val h1.symm
    exact Subtype.ext hval
  obtain ⟨g', hg'⟩ := LinearMap.exists_leftInverse_of_injective _ hfinj
  refine ⟨p, (LinearMap.ker p).subtype ∘ₗ g', hp, ?_⟩
  ext m
  have hm_eq : m = K.subtype (p m) + s m := by simp [s]
  have hfm : f.toLinearMap m = f.toLinearMap (s m) := by
    conv_lhs => rw [hm_eq]
    rw [map_add, show f.toLinearMap (K.subtype (p m)) = 0 from (p m).2, zero_add]
  have hgs : ((LinearMap.ker p).subtype ∘ₗ g') (f.toLinearMap (s m)) = s m := by
    have h1 := congrArg (fun L => L ⟨s m, hs_ker m⟩) hg'
    exact congrArg Subtype.val h1
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
  rw [hfm, ← LinearMap.comp_apply (LinearMap.ker p).subtype g', hgs]
  exact hm_eq.symm

private noncomputable def kerLeftProj {M N : YDModule k H} (f : M ⟶ N) :
    M.carrier →ₗ[k] kerSubmodule f :=
  (ker_splitting f).choose

private theorem kerLeftProj_spec {M N : YDModule k H} (f : M ⟶ N) :
    kerLeftProj f ∘ₗ (kerSubmodule f).subtype = LinearMap.id :=
  (ker_splitting f).choose_spec.choose_spec.1

private theorem ker_coact_compat {M N : YDModule k H} (f : M ⟶ N) :
    LinearMap.lTensor H (kerSubmodule f).subtype ∘ₗ
        (LinearMap.lTensor H (kerLeftProj f) ∘ₗ M.coact ∘ₗ (kerSubmodule f).subtype) =
      M.coact ∘ₗ (kerSubmodule f).subtype := by
  have hsplit := (ker_splitting f).choose_spec.choose_spec.2
  ext x
  have h1 := congrArg (fun L => LinearMap.lTensor H L (M.coact ((kerSubmodule f).subtype x))) hsplit
  rw [LinearMap.lTensor_add, LinearMap.lTensor_id, LinearMap.add_apply, LinearMap.id_apply] at h1
  have h2 : LinearMap.lTensor H ((ker_splitting f).choose_spec.choose ∘ₗ f.toLinearMap)
      (M.coact ((kerSubmodule f).subtype x)) = 0 := by
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply,
      ← LinearMap.comp_apply (LinearMap.lTensor H f.toLinearMap) M.coact,
      f.map_coact', LinearMap.comp_apply,
      show f.toLinearMap ((kerSubmodule f).subtype x) = 0 from x.2, map_zero, map_zero]
  rw [h2, add_zero] at h1
  change LinearMap.lTensor H (kerSubmodule f).subtype
      (LinearMap.lTensor H (kerLeftProj f) (M.coact ((kerSubmodule f).subtype x))) =
    M.coact ((kerSubmodule f).subtype x)
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  exact h1

private noncomputable def kerYD {M N : YDModule k H} (f : M ⟶ N) : YDModule k H where
  carrier := kerSubmodule f
  addCommGroup := inferInstance
  moduleK := inferInstance
  moduleH := inferInstance
  scalarTower := inferInstance
  coact := LinearMap.lTensor H (kerLeftProj f) ∘ₗ M.coact ∘ₗ (kerSubmodule f).subtype
  coassoc := by
    let ι := (kerSubmodule f).subtype
    let p := kerLeftProj f
    let coK := LinearMap.lTensor H p ∘ₗ M.coact ∘ₗ ι
    have hp : p ∘ₗ ι = LinearMap.id := kerLeftProj_spec f
    have hcompat : LinearMap.lTensor H ι ∘ₗ coK = M.coact ∘ₗ ι := ker_coact_compat f
    have hleft : LinearMap.lTensor H (LinearMap.lTensor H ι) ∘ₗ
          (↑(TensorProduct.assoc k H H ↥(kerSubmodule f)) ∘ₗ
            LinearMap.rTensor ↥(kerSubmodule f) (CoalgebraStruct.comul (R := k)) ∘ₗ coK) =
        LinearMap.lTensor H (LinearMap.lTensor H ι) ∘ₗ (LinearMap.lTensor H coK ∘ₗ coK) := by
      calc LinearMap.lTensor H (LinearMap.lTensor H ι) ∘ₗ
            (↑(TensorProduct.assoc k H H ↥(kerSubmodule f)) ∘ₗ
              LinearMap.rTensor ↥(kerSubmodule f) (CoalgebraStruct.comul (R := k)) ∘ₗ coK)
        = (LinearMap.lTensor H (LinearMap.lTensor H ι) ∘ₗ
            (↑(TensorProduct.assoc k H H ↥(kerSubmodule f)) ∘ₗ
              LinearMap.rTensor ↥(kerSubmodule f) (CoalgebraStruct.comul (R := k)))) ∘ₗ coK := by
            simp only [LinearMap.comp_assoc]
      _ = (↑(TensorProduct.assoc k H H M.carrier) ∘ₗ
            LinearMap.rTensor M.carrier (CoalgebraStruct.comul (R := k))) ∘ₗ
            (LinearMap.lTensor H ι ∘ₗ coK) := by
            rw [lTensor_lTensor_assoc_rTensor, LinearMap.comp_assoc]
      _ = (↑(TensorProduct.assoc k H H M.carrier) ∘ₗ
            LinearMap.rTensor M.carrier (CoalgebraStruct.comul (R := k)) ∘ₗ M.coact) ∘ₗ ι := by
            rw [hcompat]; simp only [LinearMap.comp_assoc]
      _ = (LinearMap.lTensor H M.coact ∘ₗ M.coact) ∘ₗ ι := by rw [M.coassoc]
      _ = LinearMap.lTensor H M.coact ∘ₗ (LinearMap.lTensor H ι ∘ₗ coK) := by
            rw [hcompat, LinearMap.comp_assoc]
      _ = LinearMap.lTensor H (M.coact ∘ₗ ι) ∘ₗ coK := by
            rw [LinearMap.lTensor_comp, LinearMap.comp_assoc]
      _ = LinearMap.lTensor H (LinearMap.lTensor H ι ∘ₗ coK) ∘ₗ coK := by rw [hcompat]
      _ = LinearMap.lTensor H (LinearMap.lTensor H ι) ∘ₗ (LinearMap.lTensor H coK ∘ₗ coK) := by
            rw [LinearMap.lTensor_comp, LinearMap.comp_assoc]
    have hid : LinearMap.lTensor H (LinearMap.lTensor H p) ∘ₗ
        LinearMap.lTensor H (LinearMap.lTensor H ι) = LinearMap.id := by
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, hp,
        LinearMap.lTensor_id, LinearMap.lTensor_id]
    exact linear_left_cancel hid hleft
  counit := by
    let ι := (kerSubmodule f).subtype
    let p := kerLeftProj f
    let coK := LinearMap.lTensor H p ∘ₗ M.coact ∘ₗ ι
    have hp : p ∘ₗ ι = LinearMap.id := kerLeftProj_spec f
    have hcompat : LinearMap.lTensor H ι ∘ₗ coK = M.coact ∘ₗ ι := ker_coact_compat f
    have hleft : LinearMap.lTensor k ι ∘ₗ
          (LinearMap.rTensor ↥(kerSubmodule f) (CoalgebraStruct.counit (R := k)) ∘ₗ coK) =
        LinearMap.lTensor k ι ∘ₗ ((TensorProduct.mk k k ↥(kerSubmodule f)) 1) := by
      calc LinearMap.lTensor k ι ∘ₗ
            (LinearMap.rTensor ↥(kerSubmodule f) (CoalgebraStruct.counit (R := k)) ∘ₗ coK)
        = LinearMap.rTensor M.carrier (CoalgebraStruct.counit (R := k)) ∘ₗ
            (LinearMap.lTensor H ι ∘ₗ coK) := by
            rw [← LinearMap.comp_assoc, lTensor_rTensor_counit, LinearMap.comp_assoc]
      _ = (LinearMap.rTensor M.carrier (CoalgebraStruct.counit (R := k)) ∘ₗ M.coact) ∘ₗ ι := by
            rw [hcompat, LinearMap.comp_assoc]
      _ = (TensorProduct.mk k k M.carrier) 1 ∘ₗ ι := by rw [M.counit]
      _ = LinearMap.lTensor k ι ∘ₗ (TensorProduct.mk k k ↥(kerSubmodule f)) 1 :=
            (lTensor_mk_one ι).symm
    have hid : LinearMap.lTensor k p ∘ₗ LinearMap.lTensor k ι = LinearMap.id := by
      rw [← LinearMap.lTensor_comp, hp, LinearMap.lTensor_id]
    exact linear_left_cancel hid hleft
  yd_compat := fun h x => by
    let ι := (kerSubmodule f).subtype
    let p := kerLeftProj f
    let coK := LinearMap.lTensor H p ∘ₗ M.coact ∘ₗ ι
    have hp : p ∘ₗ ι = LinearMap.id := kerLeftProj_spec f
    have hcompat : LinearMap.lTensor H ι ∘ₗ coK = M.coact ∘ₗ ι := ker_coact_compat f
    have hco : ∀ z : ↥(kerSubmodule f), LinearMap.lTensor H ι (coK z) = M.coact (ι z) :=
      fun z => congrArg (fun L => L z) hcompat
    have h1 : LinearMap.lTensor H ι (coK (h • x)) =
        LinearMap.lTensor H ι (ydConj k H (kerSubmodule f) h (coK x)) := by
      calc LinearMap.lTensor H ι (coK (h • x))
        = M.coact (ι (h • x)) := hco (h • x)
      _ = M.coact (h • ι x) := rfl
      _ = ydConj k H M.carrier h (M.coact (ι x)) := M.yd_compat h (ι x)
      _ = ydConj k H M.carrier h (LinearMap.lTensor H ι (coK x)) := by rw [hco x]
      _ = LinearMap.lTensor H ι (ydConj k H (kerSubmodule f) h (coK x)) :=
            (congrArg (fun L => L (coK x)) (lTensor_ydConj ι (fun _ _ => rfl) h)).symm
    have h2 := congrArg (LinearMap.lTensor H p) h1
    change (LinearMap.lTensor H p ∘ₗ LinearMap.lTensor H ι) (coK (h • x)) =
      (LinearMap.lTensor H p ∘ₗ LinearMap.lTensor H ι) (ydConj k H (kerSubmodule f) h (coK x)) at h2
    rw [← LinearMap.lTensor_comp, hp, LinearMap.lTensor_id, LinearMap.id_apply,
      LinearMap.id_apply] at h2
    exact h2

private noncomputable def kerι {M N : YDModule k H} (f : M ⟶ N) : kerYD f ⟶ M where
  toLinearMap := (kerSubmodule f).subtype
  map_smul_H' _ _ := rfl
  map_coact' := ker_coact_compat f

private theorem kerι_w {M N : YDModule k H} (f : M ⟶ N) : kerι f ≫ f = 0 := by
  apply hom_ext
  ext x
  exact x.2

private noncomputable def kerIsLimit {M N : YDModule k H} (f : M ⟶ N) :
    IsLimit (KernelFork.ofι (kerι f) (kerι_w f)) :=
  KernelFork.IsLimit.ofι (kerι f) (kerι_w f)
    (fun {W} g hg =>
      let uLin : W.carrier →ₗ[k] (kerYD f).carrier :=
        g.toLinearMap.codRestrict (kerSubmodule f) fun w => by
          change f.toLinearMap (g.toLinearMap w) = 0
          exact congrArg (fun (h : W ⟶ N) => h.toLinearMap w) hg
      { toLinearMap := uLin
        map_smul_H' := fun h w => Subtype.ext (g.map_smul_H' h w)
        map_coact' := by
          have hp := kerLeftProj_spec f
          have hco := ker_coact_compat f
          have huι : (kerSubmodule f).subtype ∘ₗ uLin = g.toLinearMap := by ext w; rfl
          have h1 : LinearMap.lTensor H (kerSubmodule f).subtype ∘ₗ
              (LinearMap.lTensor H uLin ∘ₗ W.coact) =
              LinearMap.lTensor H (kerSubmodule f).subtype ∘ₗ
              ((kerYD f).coact ∘ₗ uLin) := by
            change LinearMap.lTensor H (kerSubmodule f).subtype ∘ₗ
                (LinearMap.lTensor H uLin ∘ₗ W.coact) =
              LinearMap.lTensor H (kerSubmodule f).subtype ∘ₗ
                ((LinearMap.lTensor H (kerLeftProj f) ∘ₗ M.coact ∘ₗ (kerSubmodule f).subtype) ∘ₗ uLin)
            calc LinearMap.lTensor H (kerSubmodule f).subtype ∘ₗ
                  (LinearMap.lTensor H uLin ∘ₗ W.coact)
              = LinearMap.lTensor H ((kerSubmodule f).subtype ∘ₗ uLin) ∘ₗ W.coact := by
                  rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp]
            _ = LinearMap.lTensor H g.toLinearMap ∘ₗ W.coact := by rw [huι]
            _ = M.coact ∘ₗ g.toLinearMap := g.map_coact'
            _ = M.coact ∘ₗ ((kerSubmodule f).subtype ∘ₗ uLin) := by rw [huι]
            _ = (M.coact ∘ₗ (kerSubmodule f).subtype) ∘ₗ uLin := (LinearMap.comp_assoc _ _ _).symm
            _ = (LinearMap.lTensor H (kerSubmodule f).subtype ∘ₗ
                  (LinearMap.lTensor H (kerLeftProj f) ∘ₗ M.coact ∘ₗ
                    (kerSubmodule f).subtype)) ∘ₗ uLin := by
                  congr 1
                  exact hco.symm
            _ = LinearMap.lTensor H (kerSubmodule f).subtype ∘ₗ
                  ((LinearMap.lTensor H (kerLeftProj f) ∘ₗ M.coact ∘ₗ
                    (kerSubmodule f).subtype) ∘ₗ uLin) := LinearMap.comp_assoc _ _ _
          have hid : LinearMap.lTensor H (kerLeftProj f) ∘ₗ
              LinearMap.lTensor H (kerSubmodule f).subtype = LinearMap.id := by
            rw [← LinearMap.lTensor_comp, hp, LinearMap.lTensor_id]
          exact linear_left_cancel hid h1 })
    (fun g hg => by apply hom_ext; ext w; rfl)
    (fun g hg m hm => by
      apply hom_ext
      ext w
      apply Subtype.ext
      exact congrArg (fun (h : _ ⟶ M) => h.toLinearMap w) hm)

noncomputable instance : HasKernels (YDModule k H) :=
  ⟨fun f => HasLimit.mk ⟨KernelFork.ofι (kerι f) (kerι_w f), kerIsLimit f⟩⟩

end Kernels

section Cokernels

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]

private def cokerSubmodule {M N : YDModule k H} (f : M ⟶ N) : Submodule k N.carrier :=
  LinearMap.range f.toLinearMap

private def cokerActH {M N : YDModule k H} (f : M ⟶ N) (h : H) :
    (N.carrier ⧸ cokerSubmodule f) →ₗ[k] (N.carrier ⧸ cokerSubmodule f) :=
  (cokerSubmodule f).liftQ ((cokerSubmodule f).mkQ ∘ₗ actLinearMap k H N.carrier h) fun n hn => by
    obtain ⟨m, rfl⟩ := hn
    rw [LinearMap.mem_ker, LinearMap.comp_apply, actLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    change (cokerSubmodule f).mkQ (h • f.toLinearMap m) = 0
    rw [← f.map_smul_H']
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨h • m, rfl⟩

private theorem cokerActH_mk {M N : YDModule k H} (f : M ⟶ N) (h : H) (n : N.carrier) :
    cokerActH f h ((cokerSubmodule f).mkQ n) = (cokerSubmodule f).mkQ (h • n) :=
  rfl

private instance {M N : YDModule k H} (f : M ⟶ N) : SMul H (N.carrier ⧸ cokerSubmodule f) where
  smul h c := cokerActH f h c

private instance {M N : YDModule k H} (f : M ⟶ N) : Module H (N.carrier ⧸ cokerSubmodule f) where
  one_smul c := by
    obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective (cokerSubmodule f) c
    change cokerActH f 1 ((cokerSubmodule f).mkQ n) = _
    rw [cokerActH_mk, one_smul]
  mul_smul h₁ h₂ c := by
    obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective (cokerSubmodule f) c
    change cokerActH f (h₁ * h₂) ((cokerSubmodule f).mkQ n) =
      cokerActH f h₁ (cokerActH f h₂ ((cokerSubmodule f).mkQ n))
    rw [cokerActH_mk, cokerActH_mk, cokerActH_mk, mul_smul]
  smul_zero h := (cokerActH f h).map_zero
  smul_add h x y := (cokerActH f h).map_add x y
  add_smul h₁ h₂ c := by
    obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective (cokerSubmodule f) c
    change cokerActH f (h₁ + h₂) ((cokerSubmodule f).mkQ n) =
      cokerActH f h₁ ((cokerSubmodule f).mkQ n) + cokerActH f h₂ ((cokerSubmodule f).mkQ n)
    rw [cokerActH_mk, cokerActH_mk, cokerActH_mk, add_smul, map_add]
  zero_smul c := by
    obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective (cokerSubmodule f) c
    change cokerActH f 0 ((cokerSubmodule f).mkQ n) = 0
    rw [cokerActH_mk, zero_smul, map_zero]

private instance {M N : YDModule k H} (f : M ⟶ N) :
    IsScalarTower k H (N.carrier ⧸ cokerSubmodule f) where
  smul_assoc c h x := by
    obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective (cokerSubmodule f) x
    change cokerActH f (c • h) ((cokerSubmodule f).mkQ n) =
      c • cokerActH f h ((cokerSubmodule f).mkQ n)
    rw [cokerActH_mk, cokerActH_mk, smul_assoc, ← (cokerSubmodule f).mkQ.map_smul]

private noncomputable def cokerCoact {M N : YDModule k H} (f : M ⟶ N) :
    (N.carrier ⧸ cokerSubmodule f) →ₗ[k]
      TensorProduct k H (N.carrier ⧸ cokerSubmodule f) :=
  (cokerSubmodule f).liftQ (LinearMap.lTensor H (cokerSubmodule f).mkQ ∘ₗ N.coact) (by
    rintro _ ⟨m, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    have h1 : LinearMap.lTensor H (cokerSubmodule f).mkQ (N.coact (f.toLinearMap m)) =
        LinearMap.lTensor H ((cokerSubmodule f).mkQ ∘ₗ f.toLinearMap) (M.coact m) := by
      rw [LinearMap.lTensor_comp, LinearMap.comp_apply,
        ← LinearMap.comp_apply (LinearMap.lTensor H f.toLinearMap) M.coact, f.map_coact',
        LinearMap.comp_apply]
    have h0 : (cokerSubmodule f).mkQ ∘ₗ f.toLinearMap = 0 := by
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    rw [h1, h0, LinearMap.lTensor_zero, LinearMap.zero_apply])

private theorem cokerCoact_mk {M N : YDModule k H} (f : M ⟶ N) (n : N.carrier) :
    cokerCoact f ((cokerSubmodule f).mkQ n) =
      LinearMap.lTensor H (cokerSubmodule f).mkQ (N.coact n) :=
  rfl

private noncomputable def cokerYD {M N : YDModule k H} (f : M ⟶ N) : YDModule k H where
  carrier := N.carrier ⧸ cokerSubmodule f
  addCommGroup := inferInstance
  moduleK := inferInstance
  moduleH := inferInstance
  scalarTower := inferInstance
  coact := cokerCoact f
  coassoc := by
    apply LinearMap.ext
    intro c
    obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective (cokerSubmodule f) c
    let π := (cokerSubmodule f).mkQ
    simp only [LinearMap.comp_apply]
    have hnat := congrArg (fun L => L (N.coact n))
      (lTensor_lTensor_assoc_rTensor (CoalgebraStruct.comul (R := k) (A := H)) π)
    simp only [LinearMap.comp_apply] at hnat
    rw [cokerCoact_mk, ← hnat]
    have hco := congrArg (fun L => L n) N.coassoc
    simp only [LinearMap.comp_apply] at hco
    have hco_eq : LinearMap.lTensor H π ∘ₗ N.coact = cokerCoact f ∘ₗ π := by ext x; rfl
    rw [hco, ← LinearMap.comp_apply (LinearMap.lTensor H (LinearMap.lTensor H π)),
      ← LinearMap.lTensor_comp, hco_eq, LinearMap.lTensor_comp, LinearMap.comp_apply]
  counit := by
    apply LinearMap.ext
    intro c
    obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective (cokerSubmodule f) c
    let π := (cokerSubmodule f).mkQ
    change LinearMap.rTensor _ (CoalgebraStruct.counit (R := k)) (LinearMap.lTensor H π (N.coact n)) =
      (TensorProduct.mk k k _) 1 (π n)
    rw [← LinearMap.comp_apply, ← lTensor_rTensor_counit, LinearMap.comp_apply]
    have hc : LinearMap.rTensor N.carrier (CoalgebraStruct.counit (R := k)) (N.coact n) =
        (TensorProduct.mk k k N.carrier) 1 n :=
      congrArg (fun L => L n) N.counit
    rw [hc, ← LinearMap.comp_apply, lTensor_mk_one]
    rfl
  yd_compat := fun h c => by
    obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective (cokerSubmodule f) c
    change cokerCoact f (cokerActH f h ((cokerSubmodule f).mkQ n)) =
      ydConj k H (N.carrier ⧸ cokerSubmodule f) h (cokerCoact f ((cokerSubmodule f).mkQ n))
    rw [cokerActH_mk, cokerCoact_mk, cokerCoact_mk, N.yd_compat h n]
    exact congrArg (fun L => L (N.coact n))
      (lTensor_ydConj (cokerSubmodule f).mkQ (fun a y => (cokerActH_mk f a y).symm) h)

private noncomputable def cokerπ {M N : YDModule k H} (f : M ⟶ N) : N ⟶ cokerYD f where
  toLinearMap := (cokerSubmodule f).mkQ
  map_smul_H' h n := (cokerActH_mk f h n).symm
  map_coact' := by
    ext n
    rfl

private theorem cokerπ_w {M N : YDModule k H} (f : M ⟶ N) : f ≫ cokerπ f = 0 := by
  apply hom_ext
  ext m
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩

private noncomputable def cokerIsColimit {M N : YDModule k H} (f : M ⟶ N) :
    IsColimit (CokernelCofork.ofπ (cokerπ f) (cokerπ_w f)) :=
  CokernelCofork.IsColimit.ofπ (cokerπ f) (cokerπ_w f)
    (fun {Z} g hg =>
      let uLin : (cokerYD f).carrier →ₗ[k] Z.carrier :=
        (cokerSubmodule f).liftQ g.toLinearMap (by
          rintro _ ⟨m, rfl⟩
          rw [LinearMap.mem_ker]
          exact congrArg (fun (h : M ⟶ Z) => h.toLinearMap m) hg)
      { toLinearMap := uLin
        map_smul_H' := fun h c => by
          obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective (cokerSubmodule f) c
          change uLin (cokerActH f h ((cokerSubmodule f).mkQ n)) =
            h • uLin ((cokerSubmodule f).mkQ n)
          rw [cokerActH_mk]
          exact g.map_smul_H' h n
        map_coact' := by
          apply LinearMap.ext
          intro c
          obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective (cokerSubmodule f) c
          change (LinearMap.lTensor H uLin)
              ((cokerYD f).coact ((cokerπ f).toLinearMap n)) =
            Z.coact (uLin ((cokerπ f).toLinearMap n))
          have hco_n : (cokerYD f).coact ((cokerπ f).toLinearMap n) =
              LinearMap.lTensor H (cokerπ f).toLinearMap (N.coact n) := by
            rw [← LinearMap.comp_apply, ← (cokerπ f).map_coact', LinearMap.comp_apply]
          have hcomp : uLin ∘ₗ (cokerπ f).toLinearMap = g.toLinearMap := by ext x; rfl
          rw [hco_n, ← LinearMap.comp_apply (LinearMap.lTensor H uLin), ← LinearMap.lTensor_comp,
            hcomp, ← LinearMap.comp_apply (LinearMap.lTensor H g.toLinearMap), g.map_coact',
            LinearMap.comp_apply]
          rfl })
    (fun g hg => by apply hom_ext; ext n; rfl)
    (fun {Z} g hg m hm => by
      apply hom_ext
      ext c
      obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective (cokerSubmodule f) c
      exact congrArg (fun (L : N ⟶ Z) => L.toLinearMap n) hm)

noncomputable instance : HasCokernels (YDModule k H) :=
  ⟨fun f => HasColimit.mk ⟨CokernelCofork.ofπ (cokerπ f) (cokerπ_w f), cokerIsColimit f⟩⟩

end Cokernels

section NormalMonoEpi

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]

instance : IsNormalMonoCategory (YDModule k H) where
  normalMonoOfMono {M N} f hf := by
    have hι0 : kerι f = 0 := (cancel_mono f).mp (by simp [kerι_w])
    have hfker : f.toLinearMap.ker = ⊥ := by
      rw [eq_bot_iff]
      intro m hm
      exact congrArg (fun (g : kerYD f ⟶ M) => g.toLinearMap ⟨m, hm⟩) hι0
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective f.toLinearMap hfker
    refine ⟨NormalMono.mk (cokerYD f) (cokerπ f) (cokerπ_w f) ?_⟩
    refine KernelFork.IsLimit.ofι f (cokerπ_w f)
      (fun {W} k_map hk =>
        let uLin : W.carrier →ₗ[k] M.carrier := r ∘ₗ k_map.toLinearMap
        have hfu : f.toLinearMap ∘ₗ uLin = k_map.toLinearMap := by
          ext w
          have hmem : k_map.toLinearMap w ∈ LinearMap.range f.toLinearMap := by
            have h0 : (cokerSubmodule f).mkQ (k_map.toLinearMap w) = 0 :=
              congrArg (fun (L : W ⟶ cokerYD f) => L.toLinearMap w) hk
            exact (Submodule.Quotient.mk_eq_zero _).mp h0
          obtain ⟨m, hm⟩ := hmem
          have hr_m : r (f.toLinearMap m) = m := congrArg (fun L => L m) hr
          change f.toLinearMap (r (k_map.toLinearMap w)) = k_map.toLinearMap w
          rw [← hm, hr_m]
        { toLinearMap := uLin
          map_smul_H' := fun h w => by
            have h1 : f.toLinearMap (uLin (h • w)) = f.toLinearMap (h • uLin w) := by
              rw [← LinearMap.comp_apply, hfu, k_map.map_smul_H', f.map_smul_H',
                ← LinearMap.comp_apply, hfu]
            have h2 := congrArg r h1
            rw [← LinearMap.comp_apply r f.toLinearMap, ← LinearMap.comp_apply r f.toLinearMap,
              hr] at h2
            exact h2
          map_coact' := by
            have h1 : LinearMap.lTensor H f.toLinearMap ∘ₗ (LinearMap.lTensor H uLin ∘ₗ W.coact) =
                LinearMap.lTensor H f.toLinearMap ∘ₗ (M.coact ∘ₗ uLin) := by
              calc LinearMap.lTensor H f.toLinearMap ∘ₗ (LinearMap.lTensor H uLin ∘ₗ W.coact)
                = LinearMap.lTensor H (f.toLinearMap ∘ₗ uLin) ∘ₗ W.coact := by
                    rw [← LinearMap.comp_assoc, ← LinearMap.lTensor_comp]
              _ = LinearMap.lTensor H k_map.toLinearMap ∘ₗ W.coact := by rw [hfu]
              _ = N.coact ∘ₗ k_map.toLinearMap := k_map.map_coact'
              _ = N.coact ∘ₗ (f.toLinearMap ∘ₗ uLin) := by rw [hfu]
              _ = (LinearMap.lTensor H f.toLinearMap ∘ₗ M.coact) ∘ₗ uLin := by
                    rw [← LinearMap.comp_assoc, f.map_coact']
              _ = LinearMap.lTensor H f.toLinearMap ∘ₗ (M.coact ∘ₗ uLin) := by
                    rw [LinearMap.comp_assoc]
            have h2 := congrArg (fun L => LinearMap.lTensor H r ∘ₗ L) h1
            have hid : LinearMap.lTensor H r ∘ₗ LinearMap.lTensor H f.toLinearMap = LinearMap.id := by
              rw [← LinearMap.lTensor_comp, hr, LinearMap.lTensor_id]
            rw [← LinearMap.comp_assoc, hid, LinearMap.id_comp, ← LinearMap.comp_assoc, hid,
              LinearMap.id_comp] at h2
            exact h2 })
      (fun k_map hk => by
        apply hom_ext
        ext w
        have hmem : k_map.toLinearMap w ∈ LinearMap.range f.toLinearMap := by
          have h0 : (cokerSubmodule f).mkQ (k_map.toLinearMap w) = 0 :=
            congrArg (fun (L : _ ⟶ cokerYD f) => L.toLinearMap w) hk
          exact (Submodule.Quotient.mk_eq_zero _).mp h0
        obtain ⟨m, hm⟩ := hmem
        change f.toLinearMap (r (k_map.toLinearMap w)) = k_map.toLinearMap w
        rw [← hm, ← LinearMap.comp_apply r f.toLinearMap, hr, LinearMap.id_apply])
      (fun k_map hk m hm => by
        apply hom_ext
        ext w
        have h1 : f.toLinearMap (m.toLinearMap w) = k_map.toLinearMap w :=
          congrArg (fun (L : _ ⟶ N) => L.toLinearMap w) hm
        have h2 := congrArg r h1
        rw [← LinearMap.comp_apply r f.toLinearMap, hr, LinearMap.id_apply] at h2
        exact h2)

instance : IsNormalEpiCategory (YDModule k H) where
  normalEpiOfEpi {M N} f hf := by
    have hπ0 : cokerπ f = 0 := (cancel_epi f).mp (by simp [cokerπ_w])
    have hsurj : Function.Surjective f.toLinearMap := by
      intro n
      have h0 : (cokerπ f).toLinearMap n = 0 := by
        simpa using congrArg (fun (L : N ⟶ cokerYD f) => L.toLinearMap n) hπ0
      change (cokerSubmodule f).mkQ n = 0 at h0
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    refine ⟨NormalEpi.mk (kerYD f) (kerι f) (kerι_w f) ?_⟩
    refine CokernelCofork.IsColimit.ofπ f (kerι_w f)
      (fun {Z} h_map hh =>
        let e := f.toLinearMap.quotKerEquivOfSurjective hsurj
        have hker : f.toLinearMap.ker ≤ h_map.toLinearMap.ker := by
          intro m hm
          exact congrArg (fun (L : kerYD f ⟶ Z) => L.toLinearMap ⟨m, hm⟩) hh
        let uLin : N.carrier →ₗ[k] Z.carrier :=
          f.toLinearMap.ker.liftQ h_map.toLinearMap hker ∘ₗ e.symm.toLinearMap
        have huf : uLin ∘ₗ f.toLinearMap = h_map.toLinearMap := by
          ext m
          have hsymm : e.symm (f.toLinearMap m) = f.toLinearMap.ker.mkQ m :=
            e.symm_apply_eq.mpr rfl
          simp [uLin, hsymm]
        { toLinearMap := uLin
          map_smul_H' := fun h n => by
            obtain ⟨m, rfl⟩ := hsurj n
            have hm1 : uLin (f.toLinearMap m) = h_map.toLinearMap m :=
              congrArg (fun L => L m) huf
            have hm2 : uLin (f.toLinearMap (h • m)) = h_map.toLinearMap (h • m) :=
              congrArg (fun L => L (h • m)) huf
            rw [← f.map_smul_H', hm2, h_map.map_smul_H', hm1]
          map_coact' := by
            ext n
            obtain ⟨m, rfl⟩ := hsurj n
            have h1 : LinearMap.lTensor H uLin (N.coact (f.toLinearMap m)) =
                LinearMap.lTensor H (uLin ∘ₗ f.toLinearMap) (M.coact m) := by
              have hfco : N.coact (f.toLinearMap m) =
                  LinearMap.lTensor H f.toLinearMap (M.coact m) := by
                rw [← LinearMap.comp_apply, ← f.map_coact', LinearMap.comp_apply]
              rw [hfco, ← LinearMap.comp_apply (LinearMap.lTensor H uLin),
                ← LinearMap.lTensor_comp]
            have hm1 : uLin (f.toLinearMap m) = h_map.toLinearMap m :=
              congrArg (fun L => L m) huf
            rw [LinearMap.comp_apply, h1, huf, ← LinearMap.comp_apply, h_map.map_coact',
              LinearMap.comp_apply, LinearMap.comp_apply, hm1] })
      (fun h_map hh => by
        apply hom_ext
        ext m
        let e := f.toLinearMap.quotKerEquivOfSurjective hsurj
        have hsymm : e.symm (f.toLinearMap m) = f.toLinearMap.ker.mkQ m :=
          e.symm_apply_eq.mpr rfl
        dsimp
        rw [hsymm]
        exact Submodule.liftQ_apply _ _ _)
      (fun {Z} h_map hh m hm => by
        apply hom_ext
        ext n
        obtain ⟨x, rfl⟩ := hsurj n
        have h1 := congrArg (fun (L : M ⟶ Z) => L.toLinearMap x) hm
        let e := f.toLinearMap.quotKerEquivOfSurjective hsurj
        have hsymm : e.symm (f.toLinearMap x) = f.toLinearMap.ker.mkQ x :=
          e.symm_apply_eq.mpr rfl
        dsimp
        rw [hsymm]
        exact h1)

end NormalMonoEpi

noncomputable instance instAbelianYDModule (k : Type u) (H : Type v)
    [Field k] [Ring H] [HopfAlgebra k H] :
    Abelian (YDModule k H) :=
  Abelian.mk

end OMA.S_mo_380306

open OMA.S_mo_380306

theorem OMA.solution : type_of% @OMA.S_mo_380306.main :=
  fun k H _ _ _ => ⟨instAbelianYDModule k H⟩
