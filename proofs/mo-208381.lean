import OMAStatements.S_mo_208381
import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.Category.Profinite.CofilteredLimit
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered

open CategoryTheory CategoryTheory.Limits

universe u

namespace StoneMonad

noncomputable section

variable {T : Monad Profinite.{u}}

/-- Finite quotients separate the points of a profinite algebra. -/
def ResiduallyFinite (A : T.Algebra) : Prop :=
  ∀ x y : A.A, x ≠ y → ∃ B : T.Algebra, Finite B.A ∧ ∃ f : A ⟶ B, f.f x ≠ f.f y

abbrev FiniteStone (X : Type u) [Finite X] : Profinite.{u} :=
  FintypeCat.toProfinite.obj (FintypeCat.of X)

def continuousMap {X Y : Profinite.{u}} (f : X → Y) (hf : Continuous f) : X ⟶ Y :=
  CompHausLike.ofHom _ ⟨f, hf⟩

def discreteMap {X Y : Profinite.{u}} [Finite X] (f : X → Y) : X ⟶ Y := by
  let : DiscreteTopology X := Finite.instDiscreteTopology
  exact continuousMap f continuous_of_discreteTopology

theorem forget_eval {A B : T.Algebra} (f : A ⟶ B) (t : T.obj A.A) :
    f.f (A.a t) = B.a (T.map f.f t) := by
  exact congrArg (fun k : T.obj A.A ⟶ B.A => k t) f.h.symm

def algebraOfSplitMap {A : T.Algebra} {Q : Profinite.{u}}
    (p : A.A ⟶ Q) (s : Q ⟶ A.A) (hs : s ≫ p = 𝟙 Q)
    (h : A.a ≫ p = T.map p ≫ (T.map s ≫ A.a ≫ p)) : T.Algebra where
  A := Q
  a := T.map s ≫ A.a ≫ p
  unit := by
    have nat : T.η.app Q ≫ T.map s = s ≫ T.η.app A.A := (T.η.naturality s).symm
    rw [← Category.assoc, nat, Category.assoc, A.unit_assoc, hs]
  assoc := by
    have : IsSplitEpi p := IsSplitEpi.mk' ⟨s, hs⟩
    apply (cancel_epi (T.map (T.map p))).1
    have nat : T.map (T.map p) ≫ T.μ.app Q = T.μ.app A.A ≫ T.map p := T.μ.naturality p
    change T.map (T.map p) ≫ T.μ.app Q ≫ (T.map s ≫ A.a ≫ p) =
      T.map (T.map p) ≫ T.map (T.map s ≫ A.a ≫ p) ≫ (T.map s ≫ A.a ≫ p)
    rw [← Category.assoc (T.map (T.map p)) (T.μ.app Q), nat, Category.assoc, ← h]
    rw [← Functor.map_comp_assoc, ← h, Functor.map_comp_assoc, ← h, A.assoc_assoc]

def homOfSplitMap {A : T.Algebra} {Q : Profinite.{u}}
    (p : A.A ⟶ Q) (s : Q ⟶ A.A) (hs : s ≫ p = 𝟙 Q)
    (h : A.a ≫ p = T.map p ≫ (T.map s ≫ A.a ≫ p)) : A ⟶ algebraOfSplitMap p s hs h where
  f := p
  h := h.symm

def algebraOfImage {A B : T.Algebra} (f : A ⟶ B) {Q : Profinite.{u}}
    (p : A.A ⟶ Q) (s : Q ⟶ A.A) (hs : s ≫ p = 𝟙 Q)
    (i : Q ⟶ B.A) [Mono i] (hi : p ≫ i = f.f) : T.Algebra :=
  algebraOfSplitMap p s hs (by
    have his : s ≫ f.f = i := by rw [← hi, ← Category.assoc, hs, Category.id_comp]
    apply (cancel_mono i).1
    simp only [Category.assoc, hi, ← Functor.map_comp_assoc]
    rw [← f.h, ← Functor.map_comp_assoc, Category.assoc, his, hi])

def pairChoices {X Y : Profinite.{u}} [Finite Y] (f g : X ⟶ Y)
    {Z : Profinite.{u}} (r : Y → Y → Z) : X ⟶ Z := by
  let : DiscreteTopology Y := Finite.instDiscreteTopology
  exact continuousMap (fun x => r (f x) (g x))
    ((continuous_of_discreteTopology (f := fun p : Y × Y => r p.1 p.2)).comp
      (f.hom.hom.continuous.prodMk g.hom.hom.continuous))

@[simp] theorem pairChoices_apply {X Y : Profinite.{u}} [Finite Y] (f g : X ⟶ Y)
    {Z : Profinite.{u}} (r : Y → Y → Z) (x : X) : pairChoices f g r x = r (f x) (g x) := rfl

/-- Compatibility with the algebra action after applying the monad to two pointwise related maps. -/
def Compatible (A : T.Algebra) (R : A.A → A.A → Prop) : Prop :=
  ∀ (X : Profinite.{u}) (f g : X ⟶ A.A), (∀ x : X, R (f x) (g x)) →
    ∀ t : T.obj X, R (A.a (T.map f t)) (A.a (T.map g t))

theorem compatible_eq (A : T.Algebra) : Compatible A Eq := by
  intro X f g h t
  have he : f = g := ConcreteCategory.hom_ext _ _ h
  rw [he]

theorem compatible_comp {A : T.Algebra} [Finite A.A] {R S : A.A → A.A → Prop}
    (hR : Compatible A R) (hS : Compatible A S) :
    Compatible A (fun a c => ∃ b, R a b ∧ S b c) := by
  classical
  intro X f g h t
  let middle (a c : A.A) : A.A :=
    if he : ∃ b, R a b ∧ S b c then he.choose else a
  let k := pairChoices f g middle
  have hk (x : X) : R (f x) (k x) ∧ S (k x) (g x) := by
    change R (f x) (pairChoices f g middle x) ∧ S (pairChoices f g middle x) (g x)
    simp only [pairChoices_apply, middle, dif_pos (h x)]
    exact (h x).choose_spec
  exact ⟨A.a (T.map k t), hR X f k (fun x => (hk x).1) t,
    hS X k g (fun x => (hk x).2) t⟩

def RelPower {X : Type*} (R : X → X → Prop) : ℕ → X → X → Prop
  | 0 => Eq
  | n + 1 => fun a c => ∃ b, RelPower R n a b ∧ R b c

theorem relPower_mono {X : Type*} {R : X → X → Prop} (hR : ∀ x, R x x)
    {n m : ℕ} (h : n ≤ m) {a b : X} (hab : RelPower R n a b) : RelPower R m a b := by
  induction h with
  | refl => exact hab
  | step _ ih => exact ⟨b, ih, hR b⟩

theorem relPower_iff {X : Type*} {R : X → X → Prop} {a b : X} :
    Relation.ReflTransGen R a b ↔ ∃ n, RelPower R n a b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, hn, hbc⟩
  · rintro ⟨n, hn⟩
    induction n generalizing b with
    | zero =>
      change a = b at hn
      subst b
      exact .refl
    | succ n ih =>
      obtain ⟨c, hc, hcb⟩ := hn
      exact (ih hc).tail hcb

theorem compatible_reflTransGen {A : T.Algebra} [Finite A.A] {R : A.A → A.A → Prop}
    (hR : Compatible A R) (hr : ∀ x, R x x) : Compatible A (Relation.ReflTransGen R) := by
  classical
  intro X f g h t
  let length (a b : A.A) : ℕ :=
    if he : Relation.ReflTransGen R a b then (relPower_iff.mp he).choose else 0
  -- Finiteness supplies one length for every pair. Reflexivity pads shorter chains.
  let : Fintype A.A := Fintype.ofFinite _
  let n := (Finset.univ : Finset (A.A × A.A)).sup (fun p => length p.1 p.2)
  have hc (k : ℕ) : Compatible A (RelPower R k) := by
    induction k with
    | zero => exact compatible_eq A
    | succ k ih => exact compatible_comp ih hR
  apply relPower_iff.mpr
  refine ⟨n, hc n X f g (fun x => ?_) t⟩
  have hn : length (f x) (g x) ≤ n := Finset.le_sup (f := fun p : A.A × A.A => length p.1 p.2)
    (Finset.mem_univ (f x, g x))
  apply relPower_mono hr hn
  simpa only [length, dif_pos (h x)] using (relPower_iff.mp (h x)).choose_spec

def closedStone {X : Profinite.{u}} (S : Set X) (hS : IsClosed S) : Profinite.{u} :=
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  Profinite.of S

def closedInclusion {X : Profinite.{u}} (S : Set X) (hS : IsClosed S) : closedStone S hS ⟶ X :=
  continuousMap Subtype.val continuous_subtype_val

theorem hasSectionFinite {X Y : Profinite.{u}} [Finite Y] (p : X ⟶ Y)
    (hp : Function.Surjective p) : ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y := by
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  refine ⟨discreteMap s, ConcreteCategory.hom_ext _ _ ?_⟩
  intro x
  exact hs x

def finiteImageStone {A B : T.Algebra} [Finite B.A] (f : A ⟶ B) : Profinite.{u} :=
  closedStone (Set.range f.f) (Set.toFinite _).isClosed

instance {A B : T.Algebra} [Finite B.A] (f : A ⟶ B) : Finite (finiteImageStone f) :=
  inferInstanceAs (Finite (Set.range f.f))

def finiteImageProjection {A B : T.Algebra} [Finite B.A] (f : A ⟶ B) : A.A ⟶ finiteImageStone f :=
  continuousMap (fun x => ⟨f.f x, x, rfl⟩) (f.f.hom.hom.continuous.subtype_mk _)

theorem finiteImageProjection_surjective {A B : T.Algebra} [Finite B.A] (f : A ⟶ B) :
    Function.Surjective (finiteImageProjection f) := by
  rintro ⟨y, x, rfl⟩
  exact ⟨x, rfl⟩

def finiteImageInclusion {A B : T.Algebra} [Finite B.A] (f : A ⟶ B) : finiteImageStone f ⟶ B.A :=
  closedInclusion _ _

instance {A B : T.Algebra} [Finite B.A] (f : A ⟶ B) : Mono (finiteImageInclusion f) :=
  (CompHausLike.mono_iff_injective _).mpr Subtype.val_injective

def finiteImageAlgebra {A B : T.Algebra} [Finite B.A] (f : A ⟶ B) : T.Algebra :=
  let sec := hasSectionFinite (finiteImageProjection f) (finiteImageProjection_surjective f)
  algebraOfImage f _ sec.choose sec.choose_spec (finiteImageInclusion f) rfl

instance {A B : T.Algebra} [Finite B.A] (f : A ⟶ B) : Finite (finiteImageAlgebra f).A :=
  inferInstanceAs (Finite (finiteImageStone f))

def finiteImageHom {A B : T.Algebra} [Finite B.A] (f : A ⟶ B) : A ⟶ finiteImageAlgebra f := by
  unfold finiteImageAlgebra algebraOfImage
  exact homOfSplitMap _ _ _ _

theorem prove_algebraHom_from_split {A B D : T.Algebra} (f : A ⟶ B) (g : A ⟶ D)
    {m : B.A ⟶ D.A} (h : f.f ≫ m = g.f) [IsSplitEpi f.f] :
    T.map m ≫ D.a = B.a ≫ m := by
  apply (cancel_epi (T.map f.f)).mp
  rw [← Functor.map_comp_assoc, h, g.h, ← Category.assoc (T.map f.f), f.h, Category.assoc, h]

def finiteImageEmbedding {A B : T.Algebra} [Finite B.A] (f : A ⟶ B) : finiteImageAlgebra f ⟶ B where
  f := finiteImageInclusion f
  h := by
    let sec := hasSectionFinite (finiteImageProjection f) (finiteImageProjection_surjective f)
    have : IsSplitEpi (finiteImageHom f).f := IsSplitEpi.mk' ⟨sec.choose, sec.choose_spec⟩
    exact prove_algebraHom_from_split (finiteImageHom f) f rfl

theorem compatible_imageKernel {A B Z : T.Algebra} [Finite B.A] (h : A ⟶ B) (q : A ⟶ Z) :
    Compatible B (fun a b => ∃ x y : A.A, h.f x = a ∧ h.f y = b ∧ q.f x = q.f y) := by
  classical
  intro X f g hfg t
  let P := Profinite.of (B.A × B.A)
  let S : Set P := {p | ∃ x y : A.A, h.f x = p.1 ∧ h.f y = p.2 ∧ q.f x = q.f y}
  have hS : IsClosed S := (Set.toFinite S).isClosed
  let K := closedStone S hS
  have : Finite K := inferInstanceAs (Finite S)
  let k : X ⟶ K := continuousMap (fun x => ⟨(f x, g x), hfg x⟩)
    ((f.hom.hom.continuous.prodMk g.hom.hom.continuous).subtype_mk _)
  let l : K ⟶ A.A := discreteMap fun p => p.2.choose
  let r : K ⟶ A.A := discreteMap fun p => p.2.choose_spec.choose
  have hl : (k ≫ l) ≫ h.f = f := ConcreteCategory.hom_ext _ _ fun x =>
    (hfg x).choose_spec.choose_spec.1
  have hr : (k ≫ r) ≫ h.f = g := ConcreteCategory.hom_ext _ _ fun x =>
    (hfg x).choose_spec.choose_spec.2.1
  have he : (k ≫ l) ≫ q.f = (k ≫ r) ≫ q.f := ConcreteCategory.hom_ext _ _ fun x =>
    (hfg x).choose_spec.choose_spec.2.2
  refine ⟨A.a (T.map (k ≫ l) t), A.a (T.map (k ≫ r) t), ?_, ?_, ?_⟩
  · rw [forget_eval]
    change B.a ((T.map (k ≫ l) ≫ T.map h.f) t) = _
    rw [← Functor.map_comp, hl]
  · rw [forget_eval]
    change B.a ((T.map (k ≫ r) ≫ T.map h.f) t) = _
    rw [← Functor.map_comp, hr]
  · rw [forget_eval, forget_eval]
    change Z.a ((T.map (k ≫ l) ≫ T.map q.f) t) = Z.a ((T.map (k ≫ r) ≫ T.map q.f) t)
    rw [← Functor.map_comp, ← Functor.map_comp, he]

def quotientAlgebra {A : T.Algebra} [Finite A.A] (S : Setoid A.A)
    (hS : Compatible A S.r) : T.Algebra := by
  let Q := FiniteStone (Quotient S)
  have : Finite Q := inferInstanceAs (Finite (Quotient S))
  let p : A.A ⟶ Q := discreteMap (Quotient.mk S)
  let sec := hasSectionFinite p Quotient.mk_surjective
  let s := sec.choose
  have hs := sec.choose_spec
  refine algebraOfSplitMap p s hs ?_
  apply ConcreteCategory.hom_ext
  intro t
  change Quotient.mk S (A.a t) = Quotient.mk S (A.a (T.map s (T.map p t)))
  apply Quotient.sound
  have he (x : A.A) : S.r (𝟙 A.A x) ((p ≫ s) x) := by
    apply Quotient.exact
    change p x = (p ≫ s ≫ p) x
    rw [hs, Category.comp_id]
  have hr := hS A.A (𝟙 A.A) (p ≫ s) he t
  have hId : T.map (𝟙 A.A) = 𝟙 (T.obj A.A) := T.toFunctor.map_id _
  rw [hId, Functor.map_comp] at hr
  exact hr

def quotientHom {A : T.Algebra} [Finite A.A] (S : Setoid A.A)
    (hS : Compatible A S.r) : A ⟶ quotientAlgebra S hS := by
  unfold quotientAlgebra
  exact homOfSplitMap _ _ _ _

theorem descendThroughSplit {A Z B : T.Algebra} (q : A ⟶ Z) (e : A ⟶ B)
    (s : Z.A ⟶ A.A) (hs : s ≫ q.f = 𝟙 Z.A)
    (he : ∀ x y : A.A, q.f x = q.f y → e.f x = e.f y) :
    ∃ k : Z ⟶ B, q ≫ k = e := by
  have h : q.f ≫ s ≫ e.f = e.f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply he
    change (q.f ≫ s ≫ q.f) x = q.f x
    rw [hs, Category.comp_id]
  have : IsSplitEpi q.f := IsSplitEpi.mk' ⟨s, hs⟩
  refine ⟨⟨s ≫ e.f, ?_⟩, Monad.Algebra.Hom.ext h⟩
  apply (cancel_epi (T.map q.f)).mp
  rw [← Functor.map_comp_assoc, h, e.h, ← Category.assoc (T.map q.f), q.h,
    Category.assoc, h]

def tupleProjection {ι : Type u} (B : ι → T.Algebra) (i : ι) :
    Profinite.pi (fun j => (B j).A) ⟶ (B i).A :=
  continuousMap (fun f => f i) (continuous_apply i)

def tupleAction {ι : Type u} (B : ι → T.Algebra) :
    T.obj (Profinite.pi (fun i => (B i).A)) ⟶ Profinite.pi (fun i => (B i).A) :=
  continuousMap (fun t i => (B i).a (T.map (tupleProjection B i) t))
    (continuous_pi (fun i => (T.map (tupleProjection B i) ≫ (B i).a).hom.hom.continuous))

def tupleAlgebra {ι : Type u} (B : ι → T.Algebra) : T.Algebra where
  A := Profinite.pi (fun i => (B i).A)
  a := tupleAction B
  unit := by
    apply ConcreteCategory.hom_ext
    intro t
    funext i
    have nat : T.η.app _ ≫ T.map (tupleProjection B i) = tupleProjection B i ≫ T.η.app _ :=
      (T.η.naturality (tupleProjection B i)).symm
    change ((T.η.app _ ≫ T.map (tupleProjection B i)) ≫ (B i).a) t = t i
    rw [nat, Category.assoc, (B i).unit, Category.comp_id]
    rfl
  assoc := by
    apply ConcreteCategory.hom_ext
    intro t
    funext i
    have nat : T.μ.app _ ≫ T.map (tupleProjection B i) =
        T.map (T.map (tupleProjection B i)) ≫ T.μ.app _ :=
      (T.μ.naturality (tupleProjection B i)).symm
    have ht : tupleAction B ≫ tupleProjection B i = T.map (tupleProjection B i) ≫ (B i).a := rfl
    change ((T.μ.app _ ≫ T.map (tupleProjection B i)) ≫ (B i).a) t =
      ((T.map (tupleAction B) ≫ T.map (tupleProjection B i)) ≫ (B i).a) t
    rw [nat, Category.assoc, (B i).assoc, ← Functor.map_comp_assoc, Category.assoc,
      ← Functor.map_comp_assoc, ht]

def tupleπ {ι : Type u} (B : ι → T.Algebra) (i : ι) : tupleAlgebra B ⟶ B i where
  f := tupleProjection B i
  h := rfl

def tupleMap {ι : Type u} {A : T.Algebra} (B : ι → T.Algebra) (f : ∀ i, A ⟶ B i) :
    A.A ⟶ Profinite.pi (fun i => (B i).A) :=
  continuousMap (fun x i => (f i).f x) (continuous_pi (fun i => (f i).f.hom.hom.continuous))

def tupleLift {ι : Type u} {A : T.Algebra} (B : ι → T.Algebra) (f : ∀ i, A ⟶ B i) :
    A ⟶ tupleAlgebra B where
  f := tupleMap B f
  h := by
    apply ConcreteCategory.hom_ext
    intro t
    funext i
    change (B i).a ((T.map (tupleMap B f) ≫ T.map (tupleProjection B i)) t) = (f i).f (A.a t)
    rw [← T.toFunctor.map_comp]
    exact (forget_eval (f i) t).symm

section ImageDiagram

open Opposite

variable {ι : Type u} {A : T.Algebra} (B : ι → T.Algebra) [∀ i, Finite (B i).A]
  (f : ∀ i, A ⟶ B i)

def finiteTuple {A : T.Algebra} {ι : Type u} (B : ι → T.Algebra) (f : ∀ i, A ⟶ B i)
    (J : Finset ι) : A ⟶ tupleAlgebra (fun i : J => B i) :=
  tupleLift _ (fun i : J => f i)

instance (J : Finset ι) : Finite (tupleAlgebra (fun i : J => B i)).A :=
  inferInstanceAs (Finite (∀ i : J, (B i).A))

instance (J : Finset ι) : IsSplitEpi (finiteImageHom (finiteTuple B f J)).f :=
  IsSplitEpi.mk' ⟨(hasSectionFinite _ (finiteImageProjection_surjective (finiteTuple B f J))).choose,
    (hasSectionFinite _ (finiteImageProjection_surjective (finiteTuple B f J))).choose_spec⟩

def finiteRestriction {J K : Finset ι} (hJK : J ⊆ K) :
    (finiteImageAlgebra (finiteTuple B f K)).A ⟶ (finiteImageAlgebra (finiteTuple B f J)).A :=
  discreteMap fun p => ⟨fun i => p.val ⟨i.val, hJK i.property⟩, by
    obtain ⟨x, hx⟩ := p.property
    exact ⟨x, funext fun i => congrFun hx ⟨i.val, hJK i.property⟩⟩⟩

def finiteRestrictionHom {J K : Finset ι} (hJK : J ⊆ K) :
    finiteImageAlgebra (finiteTuple B f K) ⟶ finiteImageAlgebra (finiteTuple B f J) where
  f := finiteRestriction B f hJK
  h := prove_algebraHom_from_split (finiteImageHom (finiteTuple B f K))
    (finiteImageHom (finiteTuple B f J)) rfl

def finiteImageDiagram : (Finset ι)ᵒᵖ ⥤ T.Algebra where
  obj J := finiteImageAlgebra (finiteTuple B f J.unop)
  map h := finiteRestrictionHom B f (leOfHom h.unop)
  map_id J := by rfl
  map_comp h k := by rfl

def compactImageStone : Profinite.{u} :=
  closedStone (Set.range (tupleMap B f))
    (CompHausLike.isClosedMap (tupleMap B f)).isClosed_range

def toCompactImage : A.A ⟶ compactImageStone B f :=
  continuousMap (fun x => ⟨tupleMap B f x, x, rfl⟩)
    ((tupleMap B f).hom.hom.continuous.subtype_mk _)

omit [∀ i, Finite (B i).A] in
theorem toCompactImage_surjective : Function.Surjective (toCompactImage B f) := by
  rintro ⟨y, x, rfl⟩
  exact ⟨x, rfl⟩

def compactImageProjection (J : Finset ι) : compactImageStone B f ⟶
    (finiteImageAlgebra (finiteTuple B f J)).A := by
  let k (p : compactImageStone B f) (i : J) : (B i).A := p.val i
  have hk : Continuous k := continuous_pi (fun i =>
    (continuous_apply (i : ι)).comp (continuous_subtype_val (p := Set.range (tupleMap B f))))
  have hr (p : compactImageStone B f) : k p ∈ Set.range (finiteTuple B f J).f := by
    obtain ⟨x, hx⟩ := p.property
    exact ⟨x, funext fun i => congrFun hx i⟩
  exact continuousMap (fun p => ⟨k p, hr p⟩) (hk.subtype_mk hr)

theorem compactImageProjection_surjective (J : Finset ι) :
    Function.Surjective (compactImageProjection B f J) := by
  rintro ⟨y, x, rfl⟩
  exact ⟨toCompactImage B f x, rfl⟩

def compactImageCone : Cone (finiteImageDiagram B f ⋙ T.forget) where
  pt := compactImageStone B f
  π :=
    { app := fun J => compactImageProjection B f J.unop
      naturality := by
        intro J K h
        change 𝟙 (compactImageStone B f) ≫ compactImageProjection B f K.unop =
          compactImageProjection B f J.unop ≫ finiteRestriction B f (leOfHom h.unop)
        exact Category.id_comp _ }

theorem compactImageProjection_jointly_injective {x y : compactImageStone B f}
    (h : ∀ J : Finset ι, compactImageProjection B f J x = compactImageProjection B f J y) : x = y := by
  apply Subtype.ext
  funext i
  exact congrArg (fun p : (finiteImageAlgebra (finiteTuple B f {i})).A =>
    p.val ⟨i, Finset.mem_singleton_self i⟩) (h {i})

def compactImageConeIsLimit : IsLimit (compactImageCone B f) := by
  let D := finiteImageDiagram B f ⋙ T.forget
  let t := Profinite.limitConeIsLimit D
  let l := t.lift (compactImageCone B f)
  have hl : ∀ (J : Finset ι) (p : compactImageStone B f),
      (l p).val (op J) = compactImageProjection B f J p := by
    intro J p
    have eq := t.fac (compactImageCone B f) (op J)
    exact congrArg (fun k : compactImageStone B f ⟶ D.obj (op J) => k p) eq
  have bij : Function.Bijective l := by
    constructor
    · intro x y h
      apply compactImageProjection_jointly_injective B f
      intro J
      exact (hl J x).symm.trans ((congrArg (fun z : (Profinite.limitCone D).pt => z.val (op J)) h).trans (hl J y))
    · intro y
      -- A compatible point of the limit defines closed fibers with the finite intersection property.
      let E (J : Finset ι) := (compactImageProjection B f J) ⁻¹' {y.val (op J)}
      have hE (J : Finset ι) : IsClosed (E J) :=
        isClosed_singleton.preimage (compactImageProjection B f J).hom.hom.continuous
      have hmono : ∀ J K : Finset ι, J ≤ K → E K ⊆ E J := by
        intro J K h p hp
        have compat := y.prop ((homOfLE h).op)
        change finiteRestriction B f h (y.val (op K)) = y.val (op J) at compat
        change compactImageProjection B f K p = y.val (op K) at hp
        change compactImageProjection B f J p = y.val (op J)
        rw [← compat, ← hp]
        rfl
      obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed E
        (directed_of_isDirected_le hmono)
        (fun J => (Set.singleton_nonempty _).preimage (compactImageProjection_surjective B f J))
        (fun J => (hE J).isCompact) hE
      refine ⟨p, Subtype.ext (funext fun J => ?_)⟩
      rw [hl J.unop p]
      exact Set.mem_iInter.mp hp J.unop
  have : IsIso l := CompHausLike.isIso_of_bijective l bij
  exact IsLimit.ofIsoLimit t (Cone.ext (asIso l) (fun J => (t.fac _ J).symm)).symm

def compactImageAlgebraCone : Cone (finiteImageDiagram B f) :=
  Monad.ForgetCreatesLimits.liftedCone _ _ (compactImageConeIsLimit B f)

def compactImageAlgebraLimit : IsLimit (compactImageAlgebraCone B f) :=
  Monad.ForgetCreatesLimits.liftedConeIsLimit _ _ _

def toCompactImageHom : A ⟶ (compactImageAlgebraCone B f).pt :=
  (compactImageAlgebraLimit B f).lift
    { pt := A
      π :=
        { app := fun J => finiteImageHom (finiteTuple B f J.unop)
          naturality := by
            intro J K h
            change 𝟙 A ≫ finiteImageHom (finiteTuple B f K.unop) =
              finiteImageHom (finiteTuple B f J.unop) ≫ finiteRestrictionHom B f (leOfHom h.unop)
            exact Category.id_comp _ } }

theorem toCompactImageHom_f : (toCompactImageHom B f).f = toCompactImage B f := by
  apply (compactImageConeIsLimit B f).hom_ext
  intro J
  exact congrArg Monad.Algebra.Hom.f ((compactImageAlgebraLimit B f).fac _ J)

def compactImageCoordinate (i : ι) : (compactImageAlgebraCone B f).pt ⟶ B i :=
  (compactImageAlgebraCone B f).π.app (op {i}) ≫
    finiteImageEmbedding (finiteTuple B f {i}) ≫
    tupleπ (fun j : ({i} : Finset ι) => B j) ⟨i, Finset.mem_singleton_self i⟩

theorem compactImageCoordinate_f (i : ι) (x : (compactImageAlgebraCone B f).pt.A) :
    (compactImageCoordinate B f i).f x = x.val i := rfl

theorem compactImageCoordinate_comp (i : ι) :
    toCompactImageHom B f ≫ compactImageCoordinate B f i = f i := by
  apply Monad.Algebra.Hom.ext
  apply ConcreteCategory.hom_ext
  intro x
  change (compactImageCoordinate B f i).f ((toCompactImageHom B f).f x) = _
  rw [toCompactImageHom_f, compactImageCoordinate_f]
  rfl

end ImageDiagram

abbrev FinStone (n : ℕ) : Profinite.{u} := FiniteStone (ULift.{u} (Fin n))

structure FiniteModel (T : Monad Profinite.{u}) where
  n : ℕ
  action : T.obj (FinStone n) ⟶ FinStone n
  unit : T.η.app (FinStone n) ≫ action = 𝟙 _
  assoc : T.μ.app (FinStone n) ≫ action = T.map action ≫ action

def FiniteModel.algebra (B : FiniteModel T) : T.Algebra := ⟨FinStone B.n, B.action, B.unit, B.assoc⟩

instance (B : FiniteModel T) : Finite B.algebra.A :=
  inferInstanceAs (Finite (ULift.{u} (Fin B.n)))

theorem finiteModel_exists (A : T.Algebra) [Finite A.A] :
    ∃ B : FiniteModel T, Nonempty (A ≅ B.algebra) := by
  let n := Nat.card A.A
  let e : A.A ≃ ULift.{u} (Fin n) := (Finite.equivFin A.A).trans Equiv.ulift.symm
  let p : A.A ⟶ FinStone n := discreteMap e
  let s : FinStone n ⟶ A.A := discreteMap e.symm
  have hs : s ≫ p = 𝟙 _ := ConcreteCategory.hom_ext _ _ fun x => e.apply_symm_apply x
  have hp : p ≫ s = 𝟙 _ := ConcreteCategory.hom_ext _ _ fun x => e.symm_apply_apply x
  have hi : Mono s := (CompHausLike.mono_iff_injective s).2 e.symm.injective
  let C := algebraOfImage (𝟙 A) p s hs s hp
  let f : A ⟶ C := homOfSplitMap p s hs _
  have : IsIso (T.forget.map f) := CompHausLike.isIso_of_bijective p e.bijective
  have : IsIso f := isIso_of_reflects_iso f T.forget
  let e' : A ≅ C := asIso f
  exact ⟨⟨n, C.a, C.unit, C.assoc⟩, ⟨e'⟩⟩

abbrev FiniteObservation (A : T.Algebra) := Σ B : FiniteModel T, A ⟶ B.algebra

abbrev observationAlgebra {A : T.Algebra} (i : FiniteObservation A) : T.Algebra := i.1.algebra

theorem observationSeparates {A : T.Algebra} (h : ResiduallyFinite A) {x y : A.A} (hne : x ≠ y) :
    ∃ i : FiniteObservation A, i.2.f x ≠ i.2.f y := by
  obtain ⟨B, hB, f, hxy⟩ := h x y hne
  let : Finite B.A := hB
  obtain ⟨D, ⟨e⟩⟩ := finiteModel_exists B
  have : IsIso (T.forget.map e.hom) := inferInstance
  exact ⟨⟨D, f ≫ e.hom⟩, fun he => hxy ((CompHausLike.mono_iff_injective (T.forget.map e.hom)).1
    inferInstance he)⟩

theorem quotientSeparates {A Z B : T.Algebra} [Finite B.A] (h : A ⟶ B) (q : A ⟶ Z)
    (hsurj : Function.Surjective h.f) (s : Z.A ⟶ A.A) (hs : s ≫ q.f = 𝟙 Z.A)
    (V : Set B.A) (hV : ∀ a b : A.A, q.f a = q.f b → (h.f a ∈ V ↔ h.f b ∈ V))
    {x y : Z.A} (hx : h.f (s x) ∈ V) (hy : h.f (s y) ∉ V) :
    ∃ F : T.Algebra, Finite F.A ∧ ∃ f : Z ⟶ F, f.f x ≠ f.f y := by
  -- The image of the kernel pair generates a finite algebra quotient that still recognizes V.
  let R (a b : B.A) := ∃ i j : A.A, h.f i = a ∧ h.f j = b ∧ q.f i = q.f j
  have hr (a : B.A) : R a a := by
    obtain ⟨i, hi⟩ := hsurj a
    exact ⟨i, i, hi, hi, rfl⟩
  have hsym (a b : B.A) (hab : R a b) : R b a := by
    obtain ⟨i, j, hi, hj, hq⟩ := hab
    exact ⟨j, i, hj, hi, hq.symm⟩
  let : Std.Symm R := ⟨hsym⟩
  let S : Setoid B.A := ⟨Relation.ReflTransGen R,
    ⟨fun _ => .refl, fun h => symm h, fun h₁ h₂ => h₁.trans h₂⟩⟩
  have hc : Compatible B S.r := compatible_reflTransGen (compatible_imageKernel h q) hr
  let F := quotientAlgebra S hc
  let e := h ≫ quotientHom S hc
  have he (a b : A.A) (hab : q.f a = q.f b) : e.f a = e.f b :=
    Quotient.sound (Relation.ReflTransGen.single ⟨a, b, rfl, rfl, hab⟩)
  obtain ⟨f, hf⟩ := descendThroughSplit q e s hs he
  refine ⟨F, inferInstanceAs (Finite (Quotient S)), f, ?_⟩
  intro hxy
  have hsx : q.f (s x) = x := congrArg (fun g : Z.A ⟶ Z.A => g x) hs
  have hsy : q.f (s y) = y := congrArg (fun g : Z.A ⟶ Z.A => g y) hs
  have ex : e.f (s x) = f.f x := by rw [← hf]; exact congrArg f.f hsx
  have ey : e.f (s y) = f.f y := by rw [← hf]; exact congrArg f.f hsy
  have hrel : S.r (h.f (s x)) (h.f (s y)) := Quotient.exact (ex.trans (hxy.trans ey.symm))
  change Relation.ReflTransGen R (h.f (s x)) (h.f (s y)) at hrel
  have stable {a b : B.A} (hab : Relation.ReflTransGen R a b) (ha : a ∈ V) : b ∈ V := by
    induction hab with
    | refl => exact ha
    | tail _ hab ih =>
      obtain ⟨i, j, hi, hj, hq⟩ := hab
      rw [← hj]
      apply (hV i j hq).mp
      rwa [hi]
  exact hy (stable hrel hx)


open OMA.S_mo_208381

theorem profiniteImage {A : T.Algebra} {ι : Type u} (B : ι → T.Algebra) [∀ i, Finite (B i).A]
    (f : ∀ i, A ⟶ B i) : IsProfinite T (compactImageAlgebraCone B f).pt := by
  exact ⟨(Finset ι)ᵒᵖ, inferInstance, inferInstance, finiteImageDiagram B f,
    (compactImageAlgebraCone B f).π, fun j => inferInstanceAs (Finite (finiteImageAlgebra
      (finiteTuple B f (Opposite.unop j))).A), ⟨compactImageAlgebraLimit B f⟩⟩

theorem profinite_of_iso {A B : T.Algebra} (e : A ≅ B) (hB : IsProfinite T B) : IsProfinite T A := by
  obtain ⟨J, cat, cf, D, π, hD, ⟨hl⟩⟩ := hB
  let c : Cone D :=
    { pt := A
      π :=
        { app := fun j => e.hom ≫ π.app j
          naturality := by
            intro j k f
            have h := π.naturality f
            change 𝟙 B ≫ π.app k = π.app j ≫ D.map f at h
            change 𝟙 A ≫ e.hom ≫ π.app k = (e.hom ≫ π.app j) ≫ D.map f
            rw [Category.id_comp] at h ⊢
            rw [Category.assoc, ← h] } }
  exact ⟨J, cat, cf, D, c.π, hD, ⟨IsLimit.ofIsoLimit hl (Cone.ext e (fun _ => rfl)).symm⟩⟩

theorem profinite_of_residuallyFinite {A : T.Algebra} (h : ResiduallyFinite A) : IsProfinite T A := by
  let B := observationAlgebra (A := A)
  let f (i : FiniteObservation A) := i.2
  let r := toCompactImageHom B f
  have hb : Function.Bijective r.f := by
    change Function.Bijective (toCompactImageHom B f).f
    rw [toCompactImageHom_f]
    refine ⟨fun x y hxy => ?_, toCompactImage_surjective B f⟩
    by_contra hne
    obtain ⟨i, hi⟩ := observationSeparates h hne
    exact hi (congrArg (fun p : compactImageStone B f => p.val i) hxy)
  have : IsIso (T.forget.map r) := CompHausLike.isIso_of_bijective r.f hb
  let : IsIso r := isIso_of_reflects_iso r T.forget
  exact profinite_of_iso (asIso r) (profiniteImage B f)

theorem finiteHomRecognizesClopen {A : T.Algebra} (h : IsProfinite T A) {U : Set A.A}
    (hU : IsClopen U) : ∃ B : T.Algebra, Finite B.A ∧ ∃ (f : A ⟶ B) (V : Set B.A),
      U = f.f ⁻¹' V := by
  obtain ⟨J, cat, cf, D, π, hD, ⟨hl⟩⟩ := h
  let C : Cone D := ⟨A, π⟩
  obtain ⟨j, V, _, he⟩ := Profinite.exists_isClopen_of_cofiltered.{u,u} (T.forget.mapCone C)
    (isLimitOfPreserves T.forget hl) hU
  exact ⟨D.obj j, hD j, π.app j, V, he⟩

theorem clopen_distinguishes {X : Profinite.{u}} {x y : X} (hne : x ≠ y) :
    ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ y ∉ U := by
  obtain ⟨U, hU, hx, hy⟩ := compact_exists_isClopen_in_isOpen
    (isOpen_compl_singleton (x := y)) (show x ∈ ({y} : Set X)ᶜ from hne)
  exact ⟨U, hU, hx, fun h => hy h rfl⟩

theorem residuallyFinite_of_profinite {A : T.Algebra} (h : IsProfinite T A) : ResiduallyFinite A := by
  intro x y hne
  obtain ⟨U, hU, hx, hy⟩ := clopen_distinguishes hne
  obtain ⟨B, hB, f, V, rfl⟩ := finiteHomRecognizesClopen h hU
  refine ⟨B, hB, f, fun he => hy ?_⟩
  change f.f y ∈ V
  rw [← he]
  exact hx

theorem profiniteOfSplitQuotient {A Z : T.Algebra} (hA : IsProfinite T A) (q : A ⟶ Z)
    (s : Z.A ⟶ A.A) (hs : s ≫ q.f = 𝟙 Z.A) : IsProfinite T Z := by
  apply profinite_of_residuallyFinite
  intro x y hne
  obtain ⟨U, hU, hx, hy⟩ := clopen_distinguishes hne
  let W := q.f ⁻¹' U
  have hW : IsClopen W := hU.preimage q.f.hom.hom.continuous
  obtain ⟨B, hB, h, V, hV⟩ := finiteHomRecognizesClopen hA hW
  let : Finite B.A := hB
  let E := finiteImageAlgebra h
  let e := finiteImageHom h
  let V' : Set E.A := (finiteImageEmbedding h).f ⁻¹' V
  have saturates (a b : A.A) (hab : q.f a = q.f b) : e.f a ∈ V' ↔ e.f b ∈ V' := by
    change h.f a ∈ V ↔ h.f b ∈ V
    change a ∈ h.f ⁻¹' V ↔ b ∈ h.f ⁻¹' V
    rw [← hV]
    change q.f a ∈ U ↔ q.f b ∈ U
    rw [hab]
  have hsx : q.f (s x) = x := congrArg (fun g : Z.A ⟶ Z.A => g x) hs
  have hsy : q.f (s y) = y := congrArg (fun g : Z.A ⟶ Z.A => g y) hs
  have hpx : e.f (s x) ∈ V' := by
    change s x ∈ h.f ⁻¹' V
    rw [← hV]
    change q.f (s x) ∈ U
    rwa [hsx]
  have hpy : e.f (s y) ∉ V' := by
    change s y ∉ h.f ⁻¹' V
    rw [← hV]
    change q.f (s y) ∉ U
    rwa [hsy]
  exact quotientSeparates e q (finiteImageProjection_surjective h) s hs V' saturates hpx hpy

abbrev reflection (A : T.Algebra) : (IsProfinite T).FullSubcategory :=
  ⟨(compactImageAlgebraCone observationAlgebra (fun i : FiniteObservation A => i.2)).pt,
    profiniteImage observationAlgebra (fun i : FiniteObservation A => i.2)⟩

abbrev reflectionUnit (A : T.Algebra) : A ⟶ (reflection A).obj :=
  toCompactImageHom observationAlgebra (fun i : FiniteObservation A => i.2)

theorem reflectionUnit_surjective (A : T.Algebra) : Function.Surjective (reflectionUnit A).f := by
  change Function.Surjective (toCompactImageHom observationAlgebra (fun i : FiniteObservation A => i.2)).f
  rw [toCompactImageHom_f]
  exact toCompactImage_surjective _ _

instance (A : T.Algebra) : Epi (reflectionUnit A) := by
  have hep : Epi (T.forget.map (reflectionUnit A)) := (Profinite.epi_iff_surjective _).mpr
    (reflectionUnit_surjective A)
  exact Functor.epi_of_epi_map T.forget hep

theorem reflectionFactors {A : T.Algebra} (B : (IsProfinite T).FullSubcategory) (g : A ⟶ B.obj) :
    ∃ k : (reflection A).obj ⟶ B.obj, reflectionUnit A ≫ k = g := by
  let r := reflectionUnit A
  have hB := residuallyFinite_of_profinite B.property
  let R := (reflection A).obj
  have hr : Function.Surjective r.f := reflectionUnit_surjective A
  have hh {a b : A.A} (hab : r.f a = r.f b) : g.f a = g.f b := by
    by_contra hne
    obtain ⟨i, hi⟩ := observationSeparates hB hne
    let j : FiniteObservation A := ⟨i.1, g ≫ i.2⟩
    have hc := compactImageCoordinate_comp observationAlgebra (fun i : FiniteObservation A => i.2) j
    change r ≫ compactImageCoordinate observationAlgebra (fun i : FiniteObservation A => i.2) j =
      g ≫ i.2 at hc
    apply hi
    rw [← show (g ≫ i.2).f a = i.2.f (g.f a) from rfl,
      ← show (g ≫ i.2).f b = i.2.f (g.f b) from rfl, ← hc]
    exact congrArg (compactImageCoordinate observationAlgebra (fun i : FiniteObservation A => i.2) j).f hab
  obtain ⟨s, hs⟩ := hr.hasRightInverse
  -- The reflection unit is a topological quotient map, so a set-theoretic factor is continuous.
  let kfun (x : R.A) := g.f (s x)
  have hk (a : A.A) : kfun (r.f a) = g.f a := hh (hs (r.f a))
  have hcont : Continuous kfun := by
    apply ((CompHausLike.isClosedMap r.f).isQuotientMap r.f.hom.hom.continuous hr).continuous_iff.mpr
    have hg : Continuous (fun a : A.A => g.f a) := g.f.hom.hom.continuous
    have he : kfun ∘ r.f = fun a => g.f a := funext hk
    rwa [he]
  let k : R.A ⟶ B.obj.A := continuousMap kfun hcont
  refine ⟨⟨k, ?_⟩, Monad.Algebra.Hom.ext (ConcreteCategory.hom_ext _ _ hk)⟩
  apply ConcreteCategory.hom_ext
  intro t
  change B.obj.a (T.map k t) = k (R.a t)
  by_contra hn
  obtain ⟨i, hi⟩ := observationSeparates hB hn
  let j : FiniteObservation A := ⟨i.1, g ≫ i.2⟩
  let l := compactImageCoordinate observationAlgebra (fun i : FiniteObservation A => i.2) j
  have hc : r ≫ l = g ≫ i.2 := compactImageCoordinate_comp _ _ _
  have he : k ≫ i.2.f = l.f := by
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨a, rfl⟩ := hr x
    change i.2.f (kfun (r.f a)) = (r ≫ l).f a
    rw [hk, hc]
    rfl
  apply hi
  rw [forget_eval, ← show (k ≫ i.2.f) (R.a t) = i.2.f (k (R.a t)) from rfl, he, forget_eval]
  change i.1.algebra.a ((T.map k ≫ T.map i.2.f) t) = _
  rw [← Functor.map_comp, he]

theorem reflectionIsRightAdjoint (T : Monad Profinite.{u}) : (IsProfinite T).ι.IsRightAdjoint := by
  have (A : T.Algebra) : HasInitial (StructuredArrow A (IsProfinite T).ι) := by
    let X : StructuredArrow A (IsProfinite T).ι := StructuredArrow.mk (Y := reflection A) (reflectionUnit A)
    have (Y : StructuredArrow A (IsProfinite T).ι) : Nonempty (X ⟶ Y) := by
      obtain ⟨k, hk⟩ := reflectionFactors Y.right Y.hom
      exact ⟨StructuredArrow.homMk ⟨k⟩ hk⟩
    have (Y : StructuredArrow A (IsProfinite T).ι) : Subsingleton (X ⟶ Y) := by
      constructor
      intro f g
      apply StructuredArrow.hom_ext
      apply (Functor.map_injective (F := (IsProfinite T).ι))
      apply (cancel_epi (reflectionUnit A)).mp
      exact (StructuredArrow.w f).trans (StructuredArrow.w g).symm
    exact hasInitial_of_unique X
  exact isRightAdjointOfStructuredArrowInitials _

section SplitCoequalizer

variable {X Y : T.Algebra} {f g : X ⟶ Y} {Z : Profinite.{u}} {p : Y.A ⟶ Z}
  (h : IsSplitCoequalizer f.f g.f p)

theorem splitCoequalizerAction : Y.a ≫ p = T.map p ≫ T.map h.rightSection ≫ Y.a ≫ p := by
  calc
    Y.a ≫ p = T.map (h.leftSection ≫ g.f) ≫ Y.a ≫ p := by
      rw [h.leftSection_bottom, T.toFunctor.map_id, Category.id_comp]
    _ = T.map h.leftSection ≫ X.a ≫ g.f ≫ p := by
      rw [Functor.map_comp_assoc, g.h_assoc]
    _ = T.map h.leftSection ≫ X.a ≫ f.f ≫ p := by rw [h.condition]
    _ = T.map (h.leftSection ≫ f.f) ≫ Y.a ≫ p := by
      rw [Functor.map_comp_assoc, f.h_assoc]
    _ = T.map p ≫ T.map h.rightSection ≫ Y.a ≫ p := by
      rw [h.leftSection_top, Functor.map_comp_assoc]

def splitCoequalizerAlgebra : T.Algebra :=
  algebraOfSplitMap p h.rightSection h.rightSection_π (splitCoequalizerAction h)

def splitCoequalizerHom : Y ⟶ splitCoequalizerAlgebra h :=
  homOfSplitMap p h.rightSection h.rightSection_π (splitCoequalizerAction h)

def liftedSplitCofork {A B : (IsProfinite T).FullSubcategory} {f g : A ⟶ B}
    {Z : Profinite.{u}} {p : B.obj.A ⟶ Z} (h : IsSplitCoequalizer f.hom.f g.hom.f p) : Cofork f g := by
  let q := splitCoequalizerHom h
  let C : (IsProfinite T).FullSubcategory :=
    ⟨splitCoequalizerAlgebra h, profiniteOfSplitQuotient B.property q h.rightSection h.rightSection_π⟩
  let e : B ⟶ C := ⟨q⟩
  refine Cofork.ofπ e ?_
  apply (IsProfinite T).ι.map_injective
  exact Monad.Algebra.Hom.ext h.condition

def liftedSplitCoforkIsColimit {A B : (IsProfinite T).FullSubcategory} {f g : A ⟶ B}
    {Z : Profinite.{u}} {p : B.obj.A ⟶ Z} (h : IsSplitCoequalizer f.hom.f g.hom.f p) :
    IsColimit (liftedSplitCofork h) := by
  apply Cofork.IsColimit.mk'
  intro s
  let q := splitCoequalizerHom h
  have hcond : f.hom.f ≫ s.π.hom.f = g.hom.f ≫ s.π.hom.f :=
    congrArg (fun k : A ⟶ s.pt => k.hom.f) s.condition
  let l := Cofork.IsColimit.desc h.isCoequalizer s.π.hom.f hcond
  have hl : p ≫ l = s.π.hom.f := Cofork.IsColimit.π_desc' h.isCoequalizer _ _
  have hsplit : IsSplitEpi q.f := IsSplitEpi.mk' ⟨h.rightSection, h.rightSection_π⟩
  let m : (liftedSplitCofork h).pt ⟶ s.pt :=
    ⟨⟨l, prove_algebraHom_from_split q s.π.hom hl⟩⟩
  refine ⟨m, (IsProfinite T).ι.map_injective (Monad.Algebra.Hom.ext hl), ?_⟩
  intro n hn
  apply (IsProfinite T).ι.map_injective
  apply Monad.Algebra.Hom.ext
  have : IsSplitEpi p := hsplit
  apply (cancel_epi p).mp
  exact (congrArg (fun k : B ⟶ s.pt => k.hom.f) hn).trans hl.symm

abbrev monadic (T : Monad Profinite.{u}) : MonadicRightAdjoint (forgetProfinite T) := by
  have : (IsProfinite T).ι.IsRightAdjoint := reflectionIsRightAdjoint T
  have : (forgetProfinite T).IsRightAdjoint := inferInstanceAs (((IsProfinite T).ι ⋙ T.forget).IsRightAdjoint)
  have : (forgetProfinite T).ReflectsIsomorphisms :=
    inferInstanceAs (((IsProfinite T).ι ⋙ T.forget).ReflectsIsomorphisms)
  have homwise {A B : (IsProfinite T).FullSubcategory} (f g : A ⟶ B)
      [hs : (forgetProfinite T).IsSplitPair f g] :
      ∃ c : Cofork f g, Nonempty (IsColimit c) ∧
        Nonempty (IsColimit ((forgetProfinite T).mapCocone c)) := by
    let : HasSplitCoequalizer f.hom.f g.hom.f := hs
    let h := HasSplitCoequalizer.isSplitCoequalizer f.hom.f g.hom.f
    refine ⟨liftedSplitCofork h, ⟨liftedSplitCoforkIsColimit h⟩, ⟨?_⟩⟩
    unfold liftedSplitCofork
    exact (isColimitMapCoconeCoforkEquiv (forgetProfinite T) _).symm h.isCoequalizer
  let : Monad.HasCoequalizerOfIsSplitPair (forgetProfinite T) :=
    ⟨fun f g _ => ⟨(homwise f g).choose, (homwise f g).choose_spec.1.some⟩⟩
  let : Monad.PreservesColimitOfIsSplitPair (forgetProfinite T) :=
    ⟨fun f g _ => preservesColimit_of_preserves_colimit_cocone
      (homwise f g).choose_spec.1.some (homwise f g).choose_spec.2.some⟩
  exact Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms
    (Adjunction.ofIsRightAdjoint (forgetProfinite T))

end SplitCoequalizer


end

end StoneMonad

theorem OMA.solution : type_of% @OMA.S_mo_208381.main := by
  intro T
  exact ⟨StoneMonad.monadic T⟩
