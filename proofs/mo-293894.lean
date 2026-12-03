import OMAStatements.S_mo_293894
import Mathlib

namespace OMA.MO293894
open CategoryTheory Limits OMA.S_mo_293894

/-- Objects of the Lawvere theory of `G`-sets. -/
structure TG (G : Type) where
  /-- the arity -/
  n : ℕ

section
variable (G : Type) [Group G]

instance : SmallCategory (TG G) where
  Hom n m := Fin m.n → G × Fin n.n
  id n := fun j => (1, j)
  comp f h := fun l => ((h l).1 * (f (h l).2).1, (f (h l).2).2)
  id_comp f := by funext l; simp
  comp_id f := by funext l; simp
  assoc f g h := by funext l; simp [mul_assoc]

variable {G}

/-- An object of `TG G` from a natural number. -/
abbrev ob (n : ℕ) : TG G := ⟨n⟩

lemma comp_apply' {n m k : TG G} (f : n ⟶ m) (h : m ⟶ k) (l : Fin k.n) :
    (f ≫ h) l = ((h l).1 * (f (h l).2).1, (f (h l).2).2) := rfl

lemma id_apply' (n : TG G) (j : Fin n.n) : (𝟙 n : n ⟶ n) j = (1, j) := rfl

/-- The unary operation `g`. -/
def act (g : G) : (ob 1 : TG G) ⟶ ob 1 := fun _ => (g, 0)

lemma act_comp (g h : G) : act h ≫ act g = (act (g * h) : (ob 1 : TG G) ⟶ ob 1) := by
  funext l; rfl

/-- The `j`-th projection `n ⟶ 1`. -/
def proj (n : ℕ) (j : Fin n) : (ob n : TG G) ⟶ ob 1 := fun _ => (1, j)

/-- `n` is the `n`-th power of `1`. -/
def powFan (n : ℕ) : Fan (fun _ : Fin n => (ob 1 : TG G)) := Fan.mk (ob n) (proj n)

lemma powFan_proj (n : ℕ) (j : Fin n) : (powFan (G := G) n).proj j = proj n j := rfl

lemma comp_proj {k : TG G} {n : ℕ} (f : k ⟶ ob n) (j : Fin n) :
    f ≫ proj n j = fun _ => f j := by
  funext l; rw [comp_apply']; simp [proj]

lemma lift_proj {k : TG G} {n : ℕ} (f : Fin n → (k ⟶ ob 1)) (j : Fin n) :
    ((fun i => f i 0) : k ⟶ ob n) ≫ proj n j = f j := by
  rw [comp_proj]; funext l; fin_cases l; rfl

lemma eq_of_comp_proj {k : TG G} {n : ℕ} (m : k ⟶ ob n) (f : Fin n → (k ⟶ ob 1))
    (h : ∀ j, m ≫ proj n j = f j) : m = fun j => f j 0 := by
  funext j
  have h1 := h j
  rw [comp_proj] at h1
  exact congrFun h1 0

def powFanIsLimit (n : ℕ) : IsLimit (powFan (G := G) n) :=
  Fan.IsLimit.mk _ (fun s => fun j => s.proj j 0)
    (fun s j => lift_proj (fun i => s.proj i) j)
    (fun s m hm => eq_of_comp_proj m (fun j => s.proj j) hm)

/-- Binary products: `n × m = n + m`. -/
def fst (n m : ℕ) : (ob (n + m) : TG G) ⟶ ob n := fun j => (1, Fin.castAdd m j)
def snd (n m : ℕ) : (ob (n + m) : TG G) ⟶ ob m := fun j => (1, Fin.natAdd n j)

def binLift {k : TG G} {n m : ℕ} (f : k ⟶ ob n) (g : k ⟶ ob m) : k ⟶ ob (n + m) :=
  Fin.append f g

lemma binLift_fst {k : TG G} {n m : ℕ} (f : k ⟶ ob n) (g : k ⟶ ob m) :
    binLift f g ≫ fst n m = f := by
  funext j; rw [comp_apply']; simp [fst, binLift]

lemma binLift_snd {k : TG G} {n m : ℕ} (f : k ⟶ ob n) (g : k ⟶ ob m) :
    binLift f g ≫ snd n m = g := by
  funext j; rw [comp_apply']; simp [snd, binLift]

lemma binLift_uniq {k : TG G} {n m : ℕ} (f : k ⟶ ob n) (g : k ⟶ ob m) (h : k ⟶ ob (n + m))
    (hf : h ≫ fst n m = f) (hg : h ≫ snd n m = g) : h = binLift f g := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have h1 := congrFun hf i
    rw [comp_apply'] at h1
    simp only [fst, one_mul] at h1
    rw [binLift, Fin.append_left, ← h1]
  · have h1 := congrFun hg i
    rw [comp_apply'] at h1
    simp only [snd, one_mul] at h1
    rw [binLift, Fin.append_right, ← h1]

def binFan (n m : ℕ) : BinaryFan (ob n : TG G) (ob m) := BinaryFan.mk (fst n m) (snd n m)

def binFanIsLimit (n m : ℕ) : IsLimit (binFan (G := G) n m) :=
  BinaryFan.IsLimit.mk _ (fun f g => binLift (n := n) (m := m) f g)
    (fun f g => binLift_fst f g)
    (fun f g => binLift_snd f g)
    (fun f g h hf hg => binLift_uniq f g h hf hg)

def zeroIsTerminal : IsTerminal (ob 0 : TG G) :=
  IsTerminal.ofUniqueHom (fun _ => fun j => j.elim0) (fun _ _ => funext fun j => j.elim0)

instance hasLimitPair (n m : TG G) : HasLimit (pair n m) :=
  HasLimit.mk ⟨binFan n.n m.n, binFanIsLimit n.n m.n⟩

instance : HasBinaryProducts (TG G) := hasBinaryProducts_of_hasLimit_pair _

instance : HasTerminal (TG G) := zeroIsTerminal.hasTerminal

instance : HasFiniteProducts (TG G) := hasFiniteProducts_of_has_binary_and_terminal

instance uniqueFin11 : Unique (Fin 1 × Fin 1) :=
  ⟨⟨(0, 0)⟩, fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- For a one-element index type, `1` with identity projections is the product. -/
def uniqFan (J : Type) [Unique J] : Fan (fun _ : J => (ob 1 : TG G)) := Fan.mk (ob 1) (fun _ => 𝟙 _)

lemma uniqFan_proj (J : Type) [Unique J] (j : J) : (uniqFan (G := G) J).proj j = 𝟙 _ := rfl

def uniqFanIsLimit (J : Type) [Unique J] : IsLimit (uniqFan (G := G) J) :=
  Fan.IsLimit.mk _ (fun s => s.proj default)
    (fun s j => by rw [Unique.eq_default j]; exact Category.comp_id (s.proj default))
    (fun s m hm => by exact (Category.comp_id m).symm.trans (hm default))

/-- `1 ≅ ∏_{J} 1` for a one-element `J`. -/
noncomputable def isoJ (J : Type) [Unique J] [Finite J] :
    (ob 1 : TG G) ≅ ∏ᶜ (fun _ : J => (ob 1 : TG G)) :=
  (uniqFanIsLimit J).conePointUniqueUpToIso (productIsProduct _)

lemma isoJ_hom_π (J : Type) [Unique J] [Finite J] (j : J) :
    (isoJ (G := G) J).hom ≫ Pi.π (fun _ : J => (ob 1 : TG G)) j = 𝟙 _ :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk j)

lemma lift_eq_isoJ (J : Type) [Unique J] [Finite J] :
    Pi.lift (fun _ : J => 𝟙 (ob 1 : TG G)) = (isoJ (G := G) J).hom := by
  apply Pi.hom_ext
  intro j
  rw [Pi.lift_π, isoJ_hom_π]

lemma key_row (u v : G) :
    (isoJ (G := G) (Fin 1 × Fin 1)).hom ≫
      Pi.lift (fun i : Fin 1 =>
        Pi.lift (fun j : Fin 1 => Pi.π (fun _ : Fin 1 × Fin 1 => (ob 1 : TG G)) (i, j)) ≫
          ((isoJ (Fin 1)).inv ≫ act v)) ≫ ((isoJ (Fin 1)).inv ≫ act u) = act (u * v) := by
  have h1 : (isoJ (G := G) (Fin 1 × Fin 1)).hom ≫
      Pi.lift (fun i : Fin 1 =>
        Pi.lift (fun j : Fin 1 => Pi.π (fun _ : Fin 1 × Fin 1 => (ob 1 : TG G)) (i, j)) ≫
          ((isoJ (Fin 1)).inv ≫ act v)) = act v ≫ (isoJ (Fin 1)).hom := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_π, Category.assoc, isoJ_hom_π, Category.comp_id,
      ← Category.assoc, ← Category.assoc]
    have h2 : (isoJ (G := G) (Fin 1 × Fin 1)).hom ≫
        Pi.lift (fun j : Fin 1 => Pi.π (fun _ : Fin 1 × Fin 1 => (ob 1 : TG G)) (i, j)) =
        (isoJ (Fin 1)).hom := by
      apply Pi.hom_ext
      intro j
      rw [Category.assoc, Pi.lift_π, isoJ_hom_π, isoJ_hom_π]
    rw [h2, Iso.hom_inv_id, Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (isoJ (Fin 1)).hom,
    Iso.hom_inv_id, Category.id_comp, act_comp]

lemma key_col (u v : G) :
    (isoJ (G := G) (Fin 1 × Fin 1)).hom ≫
      Pi.lift (fun j : Fin 1 =>
        Pi.lift (fun i : Fin 1 => Pi.π (fun _ : Fin 1 × Fin 1 => (ob 1 : TG G)) (i, j)) ≫
          ((isoJ (Fin 1)).inv ≫ act v)) ≫ ((isoJ (Fin 1)).inv ≫ act u) = act (u * v) := by
  have h1 : (isoJ (G := G) (Fin 1 × Fin 1)).hom ≫
      Pi.lift (fun j : Fin 1 =>
        Pi.lift (fun i : Fin 1 => Pi.π (fun _ : Fin 1 × Fin 1 => (ob 1 : TG G)) (i, j)) ≫
          ((isoJ (Fin 1)).inv ≫ act v)) = act v ≫ (isoJ (Fin 1)).hom := by
    apply Pi.hom_ext
    intro j
    rw [Category.assoc, Pi.lift_π, Category.assoc, isoJ_hom_π, Category.comp_id,
      ← Category.assoc, ← Category.assoc]
    have h2 : (isoJ (G := G) (Fin 1 × Fin 1)).hom ≫
        Pi.lift (fun i : Fin 1 => Pi.π (fun _ : Fin 1 × Fin 1 => (ob 1 : TG G)) (i, j)) =
        (isoJ (Fin 1)).hom := by
      apply Pi.hom_ext
      intro i
      rw [Category.assoc, Pi.lift_π, isoJ_hom_π, isoJ_hom_π]
    rw [h2, Iso.hom_inv_id, Category.id_comp]
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (isoJ (Fin 1)).hom,
    Iso.hom_inv_id, Category.id_comp, act_comp]

lemma not_commutative (a b : G) (hab : a * b ≠ b * a) : ¬ IsCommutative (TG G) (ob 1) := by
  intro hc
  have h := hc 1 1 ((isoJ (Fin 1)).inv ≫ act a) ((isoJ (Fin 1)).inv ≫ act b)
  have h' := key_row (G := G) a b
  rw [h, key_col] at h'
  have h3 := congrFun h' 0
  simp only [act, Prod.mk.injEq] at h3
  exact hab h3.1.symm

lemma powers (X : TG G) : ∃ n : ℕ, Nonempty (X ≅ ∏ᶜ fun _ : Fin n => (ob 1 : TG G)) :=
  ⟨X.n, ⟨(powFanIsLimit X.n).conePointUniqueUpToIso (productIsProduct _)⟩⟩

end

section Equiv
variable {G : Type} [Group G]

/-- An element of `G` as a morphism of `SingleObj G`. -/
abbrev gs (g : G) : SingleObj.star G ⟶ SingleObj.star G := g

lemma map_gs_one (S : SingleObj G ⥤ Type) (a : S.obj (SingleObj.star G)) :
    S.map (gs 1) a = a := by
  rw [gs, ← SingleObj.id_as_one, Functor.map_id_apply]

lemma map_gs_mul (S : SingleObj G ⥤ Type) (x y : G) (a : S.obj (SingleObj.star G)) :
    S.map (gs (x * y)) a = S.map (gs x) (S.map (gs y) a) := by
  rw [← Functor.map_comp_apply]
  rfl

/-- The model of the theory of `G`-sets attached to a `G`-set. -/
def psiObj (S : SingleObj G ⥤ Type) : TG G ⥤ Type where
  obj n := Fin n.n → S.obj (SingleObj.star G)
  map {n m} f := TypeCat.ofHom (fun a j => S.map (gs (f j).1) (a (f j).2))
  map_id n := by
    ext a j
    simp [id_apply', map_gs_one]
  map_comp f h := by
    ext a l
    simp [comp_apply', map_gs_mul]

lemma psiObj_map_apply (S : SingleObj G ⥤ Type) {n m : TG G} (f : n ⟶ m)
    (a : Fin n.n → S.obj (SingleObj.star G)) (j : Fin m.n) :
    (psiObj S).map f a j = S.map (gs (f j).1) (a (f j).2) := rfl

def psiBinIsLimit (S : SingleObj G ⥤ Type) (n m : ℕ) :
    IsLimit (BinaryFan.mk ((psiObj S).map (fst n m)) ((psiObj S).map (snd n m))) :=
  BinaryFan.IsLimit.mk _
    (fun f g => TypeCat.ofHom (fun t => (Fin.append (f t) (g t) : Fin (n + m) → _)))
    (fun f g => by
      ext t
      refine funext fun (j : Fin n) => ?_
      change S.map (gs (fst n m j).1) (Fin.append (f t) (g t) (fst n m j).2) = f t j
      simp only [fst, map_gs_one]
      have key : ∀ (u : Fin n → S.obj (SingleObj.star G)) (v : Fin m → S.obj (SingleObj.star G)),
          Fin.append u v (Fin.castAdd m j) = u j := fun u v => Fin.append_left u v j
      exact key (f t) (g t))
    (fun f g => by
      ext t
      refine funext fun (j : Fin m) => ?_
      change S.map (gs (snd n m j).1) (Fin.append (f t) (g t) (snd n m j).2) = g t j
      simp only [snd, map_gs_one]
      have key : ∀ (u : Fin n → S.obj (SingleObj.star G)) (v : Fin m → S.obj (SingleObj.star G)),
          Fin.append u v (Fin.natAdd n j) = v j := fun u v => Fin.append_right u v j
      exact key (f t) (g t))
    (fun f g h hf hg => by
      ext t
      refine funext fun (j : Fin (n + m)) => ?_
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · have h1 := congrFun (ConcreteCategory.congr_hom hf t) i
        change S.map (gs (fst n m i).1) (h t (fst n m i).2) = f t i at h1
        simp only [fst, map_gs_one] at h1
        change h t (Fin.castAdd m i) = Fin.append (f t) (g t) (Fin.castAdd m i)
        have key : ∀ (u : Fin n → S.obj (SingleObj.star G)) (v : Fin m → S.obj (SingleObj.star G)),
            Fin.append u v (Fin.castAdd m i) = u i := fun u v => Fin.append_left u v i
        exact h1.trans (key (f t) (g t)).symm
      · have h1 := congrFun (ConcreteCategory.congr_hom hg t) i
        change S.map (gs (snd n m i).1) (h t (snd n m i).2) = g t i at h1
        simp only [snd, map_gs_one] at h1
        change h t (Fin.natAdd n i) = Fin.append (f t) (g t) (Fin.natAdd n i)
        have key : ∀ (u : Fin n → S.obj (SingleObj.star G)) (v : Fin m → S.obj (SingleObj.star G)),
            Fin.append u v (Fin.natAdd n i) = v i := fun u v => Fin.append_right u v i
        exact h1.trans (key (f t) (g t)).symm)

instance psiPreservesPair (S : SingleObj G ⥤ Type) (X Y : TG G) :
    PreservesLimit (pair X Y) (psiObj S) :=
  preservesLimit_of_preserves_limit_cone (binFanIsLimit X.n Y.n)
    ((isLimitMapConeBinaryFanEquiv _ _ _).symm (psiBinIsLimit S X.n Y.n))

instance psiPreservesBin (S : SingleObj G ⥤ Type) :
    PreservesLimitsOfShape (Discrete WalkingPair) (psiObj S) where
  preservesLimit {K} := preservesLimit_of_iso_diagram _ (diagramIsoPair K).symm

instance psiPreservesEmpty (S : SingleObj G ⥤ Type) :
    PreservesLimit (Functor.empty.{0} (TG G)) (psiObj S) :=
  preservesLimit_of_preserves_limit_cone zeroIsTerminal
    ((isLimitMapConeEmptyConeEquiv _ _).symm
      (IsTerminal.ofUniqueHom (fun _ => TypeCat.ofHom fun _ => fun j => j.elim0)
        (fun _ _ => by ext x; exact funext fun (j : Fin 0) => j.elim0)))

instance psiPreservesEmptyShape (S : SingleObj G ⥤ Type) :
    PreservesLimitsOfShape (Discrete PEmpty.{1}) (psiObj S) where
  preservesLimit {K} :=
    preservesLimit_of_iso_diagram (K₁ := Functor.empty.{0} (TG G)) _ (Functor.emptyExt _ K)

instance psiPreserves (S : SingleObj G ⥤ Type) : PreservesFiniteProducts (psiObj S) :=
  .of_preserves_binary_and_terminal _

lemma act_one : (act (1 : G) : (ob 1 : TG G) ⟶ ob 1) = 𝟙 _ := by
  funext j; fin_cases j; rfl

/-- The `G`-set underlying a model. -/
def phiObj (F : TG G ⥤ Type) : SingleObj G ⥤ Type where
  obj _ := F.obj (ob 1)
  map {_ _} g := F.map (act g)
  map_id _ := by
    change F.map (act 1) = _
    rw [act_one, F.map_id]
  map_comp {_ _ _} x y := by
    rw [← F.map_comp, act_comp]
    rfl

/-- Models to `G`-sets. -/
def Phi : Models (TG G) ⥤ (SingleObj G ⥤ Type) where
  obj M := phiObj M.obj
  map {M N} α :=
    { app := fun _ => α.hom.app (ob 1)
      naturality := fun _ _ g => α.hom.naturality (act g) }

/-- `G`-sets to models. -/
def Psi : (SingleObj G ⥤ Type) ⥤ Models (TG G) where
  obj S := ⟨psiObj S, psiPreserves S⟩
  map {S S'} α := ObjectProperty.homMk
    { app := fun n => TypeCat.ofHom (fun a j => α.app (SingleObj.star G) (a j))
      naturality := fun n m f => by
        ext a
        refine funext fun (j : Fin m.n) => ?_
        change α.app _ (S.map (gs (f j).1) (a (f j).2)) = S'.map (gs (f j).1) (α.app _ (a (f j).2))
        exact NatTrans.naturality_apply α (gs (f j).1) (a (f j).2) }

lemma bij_eM (M : Models (TG G)) (n : ℕ) :
    Function.Bijective (fun (a : M.obj.obj (ob n)) (j : Fin n) => M.obj.map (proj n j) a) := by
  have := M.2
  have hb := (Types.isLimit_iff_bijective_sectionOfCone _).1
    ⟨isLimitOfPreserves M.obj (powFanIsLimit (G := G) n)⟩
  let P : (Discrete.functor (fun _ : Fin n => (ob 1 : TG G)) ⋙ M.obj).sections →
      (Fin n → M.obj.obj (ob 1)) := fun s j => s.1 ⟨j⟩
  have hP : Function.Bijective P := by
    constructor
    · intro s s' h
      apply Subtype.ext
      funext ⟨j⟩
      exact congrFun h j
    · intro y
      refine ⟨⟨fun j => y j.as, ?_⟩, rfl⟩
      rintro ⟨j⟩ ⟨j'⟩ ⟨⟨h⟩⟩
      simp only at h
      subst h
      exact Functor.map_id_apply _ _ _
  exact hP.comp hb

/-- A model is determined by its value at `1`: `M(n) ≅ M(1)^n`. -/
noncomputable def eM (M : Models (TG G)) (n : TG G) :
    M.obj.obj n ≅ (∀ _ : Fin n.n, M.obj.obj (ob 1)) :=
  Equiv.toIso (Equiv.ofBijective _ (bij_eM M n.n))

lemma eM_hom_apply (M : Models (TG G)) (n : TG G) (a : M.obj.obj n) (j : Fin n.n) :
    (eM M n).hom a j = M.obj.map (proj n.n j) a := rfl

lemma comp_proj_eq {n m : TG G} (f : n ⟶ m) (j : Fin m.n) :
    (f ≫ proj m.n j : n ⟶ ob 1) = proj n.n (f j).2 ≫ act (f j).1 := by
  funext l
  change ((1 : G) * (f j).1, (f j).2) = ((f j).1 * 1, (f j).2)
  simp

/-- The unit isomorphism `M ≅ Ψ (Φ M)`. -/
noncomputable def unitComp (M : Models (TG G)) : M ≅ Psi.obj (Phi.obj M) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun n => eM M n) (fun {n m} f => by
    ext a
    refine funext fun (j : Fin m.n) => ?_
    change (eM M m).hom (M.obj.map f a) j =
      M.obj.map (act (f j).1) ((eM M n).hom a (f j).2)
    rw [eM_hom_apply, eM_hom_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      comp_proj_eq]))

/-- The unit isomorphism. -/
noncomputable def unitIso' : 𝟭 (Models (TG G)) ≅ Phi ⋙ Psi :=
  NatIso.ofComponents unitComp (fun {M N} α => by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext n
    ext a
    refine funext fun (j : Fin n.n) => ?_
    change (eM N n).hom (α.hom.app n a) j = α.hom.app (ob 1) ((eM M n).hom a j)
    rw [eM_hom_apply, eM_hom_apply]
    exact (NatTrans.naturality_apply α.hom (proj n.n j) a).symm)

/-- The counit isomorphism at a `G`-set. -/
noncomputable def counitComp (S : SingleObj G ⥤ Type) : Phi.obj (Psi.obj S) ≅ S :=
  NatIso.ofComponents (fun _ => (Equiv.funUnique (Fin 1) (S.obj (SingleObj.star G))).toIso)
    (fun {X Y} g => by ext a; rfl)

/-- The counit isomorphism. -/
noncomputable def counitIso' : Psi ⋙ Phi ≅ 𝟭 (SingleObj G ⥤ Type) :=
  NatIso.ofComponents counitComp (fun {S S'} α => by ext X a; rfl)

/-- Models of the theory of `G`-sets are `G`-sets. -/
noncomputable def equivGSet : Models (TG G) ≌ (SingleObj G ⥤ Type) :=
  CategoryTheory.Equivalence.mk Phi Psi unitIso' counitIso'

/-- Chosen finite products on the models. -/
noncomputable def cmc : CartesianMonoidalCategory (Models (TG G)) :=
  haveI : HasFiniteProducts (Models (TG G)) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (equivGSet (G := G)).functor⟩
  CartesianMonoidalCategory.ofHasFiniteProducts

/-- The models form a cartesian closed category. -/
noncomputable def mc : @MonoidalClosed (Models (TG G)) _ (cmc (G := G)).toMonoidalCategory :=
  letI := cmc (G := G)
  cartesianClosedOfEquiv (equivGSet (G := G)).symm

end Equiv
end OMA.MO293894

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293894.main) := by
  intro h
  exact OMA.MO293894.not_commutative (G := Equiv.Perm (Fin 3)) (Equiv.swap 0 1) (Equiv.swap 1 2)
    (by decide)
    (h (OMA.MO293894.TG (Equiv.Perm (Fin 3))) (OMA.MO293894.ob 1) OMA.MO293894.powers
      ⟨OMA.MO293894.cmc, ⟨OMA.MO293894.mc⟩⟩)
