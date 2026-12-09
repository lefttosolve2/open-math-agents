import OMAStatements.S_mo_188063

/-!
# Proof of MO 188063: Whiskering an arbitrary topological monad

Every topological monad `T` on `TopCat.{u}` is whiskered by the mapping-cylinder monad
`T'(X) = (X × [0, 1]) ⊔_{(x, 1) ~ η_X(x)} T(X)` using the associative monoid `([0, 1], max, 0)`
with absorbing element `1`. Continuity of the multiplication, deformation retraction, homotopy
extension, NDR deformation, and locally compact family continuity all follow unconditionally in
`TopCat.{u}` from Whitehead's lemma that `q × id_K` is a quotient map whenever `q` is a quotient
map and `K` is locally compact.
-/

namespace WhiskerProof

open CategoryTheory Topology OMA.S_mo_188063

universe u v

/-! ### Section 1: Whitehead's lemma for products of quotient maps with locally compact spaces -/

lemma isQuotientMap_prodMap_id_right {A B : Type u} {K : Type v}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace K] [LocallyCompactSpace K]
    {q : A → B} (hq : IsQuotientMap q) :
    IsQuotientMap (Prod.map q (id : K → K)) := by
  rw [isQuotientMap_iff]
  refine ⟨⟨?_⟩, hq.surjective.prodMap Function.surjective_id⟩
  ext U
  change IsOpen U ↔ IsOpen (Prod.map q (id : K → K) ⁻¹' U)
  refine ⟨fun hU => hU.preimage (hq.continuous.prodMap continuous_id), fun hpre => ?_⟩
  rw [isOpen_iff_mem_nhds]
  rintro ⟨b₀, k₀⟩ hbk₀
  obtain ⟨a₀, rfl⟩ := hq.surjective b₀
  have ha₀ : (a₀, k₀) ∈ Prod.map q id ⁻¹' U := hbk₀
  have hnhds : Prod.map q id ⁻¹' U ∈ nhds (a₀, k₀) := hpre.mem_nhds ha₀
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨W₁, hW₁, W₂, hW₂, hWsub⟩ := hnhds
  have ha₀W₁ : a₀ ∈ W₁ := mem_of_mem_nhds hW₁
  obtain ⟨C, hC_nhds, hC_sub, hC_comp⟩ := LocallyCompactSpace.local_compact_nhds k₀ W₂ hW₂
  let V : Set B := {b | ∀ k ∈ C, (b, k) ∈ U}
  have hb₀V : q a₀ ∈ V := fun k hk => @hWsub (a₀, k) ⟨ha₀W₁, hC_sub hk⟩
  have hV_open : IsOpen V := by
    rw [← hq.isOpen_preimage]
    rw [isOpen_iff_mem_nhds]
    intro a ha
    have hsub : ({a} : Set A) ×ˢ C ⊆ Prod.map q id ⁻¹' U := by
      rintro ⟨a', k⟩ ⟨ha', hk⟩
      rw [Set.mem_singleton_iff] at ha'
      subst ha'
      exact ha k hk
    obtain ⟨O, W, hO_open, _, haO, hCW, hOW⟩ :=
      generalized_tube_lemma isCompact_singleton hC_comp hpre hsub
    exact Filter.mem_of_superset (hO_open.mem_nhds (haO rfl)) fun a' ha' k hk =>
      @hOW (a', k) ⟨ha', hCW hk⟩
  have hVC_nhds : V ×ˢ C ∈ nhds (q a₀, k₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (hV_open.mem_nhds hb₀V) hC_nhds
  refine Filter.mem_of_superset hVC_nhds ?_
  rintro ⟨b, k⟩ ⟨hb, hk⟩
  exact hb k hk

lemma isQuotientMap_prodMap_id_left {K : Type v} {A B : Type u}
    [TopologicalSpace K] [LocallyCompactSpace K] [TopologicalSpace A] [TopologicalSpace B]
    {q : A → B} (hq : IsQuotientMap q) :
    IsQuotientMap (Prod.map (id : K → K) q) := by
  have h1 : IsQuotientMap (Prod.map q (id : K → K)) := isQuotientMap_prodMap_id_right hq
  have h2 := (Homeomorph.prodComm B K).isQuotientMap.comp
    (h1.comp (Homeomorph.prodComm K A).isQuotientMap)
  convert h2 using 1
  ext ⟨k, a⟩ <;> rfl

/-! ### Section 2: Mapping cylinder construction `Whisker T X` -/

abbrev Raw (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) : Type u :=
  (X × unitInterval) ⊕ T.obj X

def WhiskerRel (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    Raw T X → Raw T X → Prop
  | Sum.inl (x, t), Sum.inl (x', t') =>
      (x = x' ∧ t = t') ∨ (t = 1 ∧ t' = 1 ∧ T.η.app X x = T.η.app X x')
  | Sum.inl (x, t), Sum.inr y => t = 1 ∧ T.η.app X x = y
  | Sum.inr y, Sum.inl (x, t) => t = 1 ∧ y = T.η.app X x
  | Sum.inr y, Sum.inr y' => y = y'

lemma whiskerRel_equivalence (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    Equivalence (WhiskerRel T X) where
  refl := by
    rintro (⟨x, t⟩ | y)
    · exact Or.inl ⟨rfl, rfl⟩
    · rfl
  symm := by
    rintro (⟨x, t⟩ | y) (⟨x', t'⟩ | y') h
    · rcases h with ⟨rfl, rfl⟩ | ⟨ht, ht', he⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨ht', ht, he.symm⟩
    · exact ⟨h.1, h.2.symm⟩
    · exact ⟨h.1, h.2.symm⟩
    · exact h.symm
  trans := by
    rintro (⟨x₁, t₁⟩ | y₁) (⟨x₂, t₂⟩ | y₂) (⟨x₃, t₃⟩ | y₃) h₁₂ h₂₃
    · rcases h₁₂ with ⟨rfl, rfl⟩ | ⟨ht₁, ht₂, he₁⟩
      · exact h₂₃
      · rcases h₂₃ with ⟨rfl, rfl⟩ | ⟨_, ht₃, he₂⟩
        · exact Or.inr ⟨ht₁, ht₂, he₁⟩
        · exact Or.inr ⟨ht₁, ht₃, he₁.trans he₂⟩
    · rcases h₁₂ with ⟨rfl, rfl⟩ | ⟨ht₁, _, he₁⟩
      · exact h₂₃
      · exact ⟨ht₁, he₁.trans h₂₃.2⟩
    · exact Or.inr ⟨h₁₂.1, h₂₃.1, h₁₂.2.trans h₂₃.2⟩
    · exact ⟨h₁₂.1, h₁₂.2.trans h₂₃⟩
    · rcases h₂₃ with ⟨rfl, rfl⟩ | ⟨_, ht₃, he₂⟩
      · exact h₁₂
      · exact ⟨ht₃, h₁₂.2.trans he₂⟩
    · exact h₁₂.2.trans h₂₃.2
    · exact ⟨h₂₃.1, h₁₂.trans h₂₃.2⟩
    · exact h₁₂.trans h₂₃

def whiskerSetoid (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) : Setoid (Raw T X) :=
  ⟨WhiskerRel T X, whiskerRel_equivalence T X⟩

def Whisker (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) : Type u :=
  Quotient (whiskerSetoid T X)

instance instTopologicalSpaceWhisker (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    TopologicalSpace (Whisker T X) :=
  instTopologicalSpaceQuotient

abbrev WhiskerObj (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) : TopCat.{u} :=
  TopCat.of (Whisker T X)

def qMap (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) : Raw T X → Whisker T X :=
  Quotient.mk (whiskerSetoid T X)

lemma isQuotientMap_qMap (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    IsQuotientMap (qMap T X) := by
  rw [isQuotientMap_iff]
  exact ⟨⟨rfl⟩, Quotient.mk_surjective⟩

def inlQ (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) (x : X) (t : unitInterval) :
    Whisker T X :=
  qMap T X (Sum.inl (x, t))

def inrQ (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) (y : T.obj X) : Whisker T X :=
  qMap T X (Sum.inr y)

lemma glue_eq (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) (x : X) :
    inlQ T X x 1 = inrQ T X (T.η.app X x) :=
  Quotient.sound ⟨rfl, rfl⟩

lemma continuous_inlQ (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    Continuous (fun p : X × unitInterval => inlQ T X p.1 p.2) :=
  (isQuotientMap_qMap T X).continuous.comp continuous_inl

lemma continuous_inrQ (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    Continuous (inrQ T X) :=
  (isQuotientMap_qMap T X).continuous.comp continuous_inr

lemma whiskerRel_of_ne_one {T : CategoryTheory.Monad TopCat.{u}} {X : TopCat.{u}}
    {x : X} {t : unitInterval} (ht : t ≠ 1) {r : Raw T X}
    (h : WhiskerRel T X (Sum.inl (x, t)) r) :
    r = Sum.inl (x, t) := by
  rcases r with ⟨x', t'⟩ | y
  · rcases h with ⟨rfl, rfl⟩ | ⟨h1, _, _⟩
    · rfl
    · exact (ht h1).elim
  · exact (ht h.1).elim

lemma inlQ_eq_iff_of_ne_one {T : CategoryTheory.Monad TopCat.{u}} {X : TopCat.{u}}
    {x : X} {t : unitInterval} (ht : t ≠ 1) {r : Raw T X} :
    qMap T X r = inlQ T X x t ↔ r = Sum.inl (x, t) := by
  constructor
  · intro h
    have hrel : WhiskerRel T X (Sum.inl (x, t)) r := Quotient.exact h.symm
    exact whiskerRel_of_ne_one ht hrel
  · rintro rfl
    rfl

/-! ### Section 3: Functoriality and projection `π : T' → T` -/

lemma eta_naturality_apply (T : CategoryTheory.Monad TopCat.{u}) {X Y : TopCat.{u}}
    (f : X ⟶ Y) (x : X) :
    T.map f (T.η.app X x) = T.η.app Y (f x) := by
  have h := congrArg (fun φ : X ⟶ T.obj Y => φ x) (T.η.naturality f)
  exact h.symm

def whiskerMapRaw (T : CategoryTheory.Monad TopCat.{u}) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Raw T X → Whisker T Y
  | Sum.inl (x, t) => inlQ T Y (f x) t
  | Sum.inr y => inrQ T Y (T.map f y)

lemma whiskerMapRaw_resp (T : CategoryTheory.Monad TopCat.{u}) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    ∀ a b : Raw T X, WhiskerRel T X a b → whiskerMapRaw T f a = whiskerMapRaw T f b := by
  rintro (⟨x, t⟩ | y) (⟨x', t'⟩ | y') h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, he⟩
    · rfl
    · simp only [whiskerMapRaw, glue_eq]
      rw [← eta_naturality_apply, ← eta_naturality_apply, he]
  · rcases h with ⟨rfl, rfl⟩
    simp only [whiskerMapRaw, glue_eq, eta_naturality_apply]
  · rcases h with ⟨rfl, rfl⟩
    simp only [whiskerMapRaw, glue_eq, eta_naturality_apply]
  · rw [h]

def whiskerMapFun (T : CategoryTheory.Monad TopCat.{u}) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Whisker T X → Whisker T Y :=
  Quotient.lift (whiskerMapRaw T f) (whiskerMapRaw_resp T f)

lemma continuous_whiskerMapFun (T : CategoryTheory.Monad TopCat.{u}) {X Y : TopCat.{u}}
    (f : X ⟶ Y) : Continuous (whiskerMapFun T f) := by
  rw [(isQuotientMap_qMap T X).continuous_iff]
  have heq : whiskerMapFun T f ∘ qMap T X =
      Sum.elim (fun p : X × unitInterval => inlQ T Y (f p.1) p.2)
        (fun y : T.obj X => inrQ T Y (T.map f y)) := by
    ext (⟨x, t⟩ | y) <;> rfl
  rw [heq]
  exact Continuous.sumElim
    ((continuous_inlQ T Y).comp (f.hom.continuous.prodMap continuous_id))
    ((continuous_inrQ T Y).comp (T.map f).hom.continuous)

def whiskerMap (T : CategoryTheory.Monad TopCat.{u}) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    WhiskerObj T X ⟶ WhiskerObj T Y :=
  TopCat.ofHom ⟨whiskerMapFun T f, continuous_whiskerMapFun T f⟩

def whiskerFunctor (T : CategoryTheory.Monad TopCat.{u}) : TopCat.{u} ⥤ TopCat.{u} where
  obj := WhiskerObj T
  map := whiskerMap T
  map_id X := by
    ext z
    refine Quotient.inductionOn z ?_
    rintro (⟨x, t⟩ | y)
    · rfl
    · change inrQ T X (T.map (𝟙 X) y) = inrQ T X y
      rw [T.map_id]
      rfl
  map_comp f g := by
    ext z
    refine Quotient.inductionOn z ?_
    rintro (⟨x, t⟩ | y)
    · rfl
    · change inrQ T _ (T.map (f ≫ g) y) = inrQ T _ (T.map g (T.map f y))
      rw [T.map_comp]
      rfl

def piRaw (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) : Raw T X → T.obj X
  | Sum.inl (x, _) => T.η.app X x
  | Sum.inr y => y

lemma piRaw_resp (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    ∀ a b : Raw T X, WhiskerRel T X a b → piRaw T X a = piRaw T X b := by
  rintro (⟨x, t⟩ | y) (⟨x', t'⟩ | y') h
  · rcases h with ⟨rfl, rfl⟩ | ⟨_, _, he⟩
    · rfl
    · exact he
  · exact h.2
  · exact h.2
  · exact h

def piFun (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) : Whisker T X → T.obj X :=
  Quotient.lift (piRaw T X) (piRaw_resp T X)

lemma continuous_piFun (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    Continuous (piFun T X) := by
  rw [(isQuotientMap_qMap T X).continuous_iff]
  have heq : piFun T X ∘ qMap T X =
      Sum.elim (fun p : X × unitInterval => T.η.app X p.1) (fun y : T.obj X => y) := by
    ext (⟨x, t⟩ | y) <;> rfl
  rw [heq]
  exact Continuous.sumElim ((T.η.app X).hom.continuous.comp continuous_fst) continuous_id

def piHom (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    WhiskerObj T X ⟶ T.obj X :=
  TopCat.ofHom ⟨piFun T X, continuous_piFun T X⟩

lemma piHom_naturality (T : CategoryTheory.Monad TopCat.{u}) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    whiskerMap T f ≫ piHom T Y = piHom T X ≫ T.map f := by
  ext z
  refine Quotient.inductionOn z ?_
  rintro (⟨x, t⟩ | y)
  · exact (eta_naturality_apply T f x).symm
  · rfl

/-! ### Section 4: Strong deformation retraction `retractH` and homotopy equivalence -/

def maxI (s t : unitInterval) : unitInterval :=
  ⟨max s.1 t.1, le_max_of_le_left s.2.1, max_le s.2.2 t.2.2⟩

lemma continuous_maxI : Continuous (fun p : unitInterval × unitInterval => maxI p.1 p.2) :=
  Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).max (continuous_subtype_val.comp continuous_snd))
    _

lemma maxI_zero_right (s : unitInterval) : maxI s 0 = s :=
  Subtype.ext (max_eq_left s.2.1)

lemma maxI_zero_left (t : unitInterval) : maxI 0 t = t :=
  Subtype.ext (max_eq_right t.2.1)

lemma maxI_one_right (s : unitInterval) : maxI s 1 = 1 :=
  Subtype.ext (max_eq_right s.2.2)

lemma maxI_one_left (t : unitInterval) : maxI 1 t = 1 :=
  Subtype.ext (max_eq_left t.2.2)

lemma maxI_assoc (r s t : unitInterval) : maxI (maxI r s) t = maxI r (maxI s t) :=
  Subtype.ext (max_assoc r.1 s.1 t.1)

def retractHRaw (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    Raw T X → unitInterval → Whisker T X
  | Sum.inl (x, s), t => inlQ T X x (maxI s t)
  | Sum.inr y, _ => inrQ T X y

lemma retractHRaw_resp (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) (t : unitInterval) :
    ∀ a b : Raw T X, WhiskerRel T X a b → retractHRaw T X a t = retractHRaw T X b t := by
  rintro (⟨x, s⟩ | y) (⟨x', s'⟩ | y') h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, he⟩
    · rfl
    · simp only [retractHRaw, maxI_one_left, glue_eq, he]
  · rcases h with ⟨rfl, rfl⟩
    simp only [retractHRaw, maxI_one_left, glue_eq]
  · rcases h with ⟨rfl, rfl⟩
    simp only [retractHRaw, maxI_one_left, glue_eq]
  · rw [h]

def retractH (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    Whisker T X × unitInterval → Whisker T X :=
  fun p => Quotient.lift (fun r => retractHRaw T X r p.2) (retractHRaw_resp T X p.2) p.1

lemma continuous_retractH (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    Continuous (retractH T X) := by
  rw [(isQuotientMap_prodMap_id_right (isQuotientMap_qMap T X)).continuous_iff]
  have h1 : Continuous (fun p : (X × unitInterval) × unitInterval =>
      inlQ T X p.1.1 (maxI p.1.2 p.2)) :=
    (continuous_inlQ T X).comp
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_maxI.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have h2 : Continuous (fun p : T.obj X × unitInterval => inrQ T X p.1) :=
    (continuous_inrQ T X).comp continuous_fst
  have hsum : Continuous (Sum.elim (fun p : (X × unitInterval) × unitInterval =>
        inlQ T X p.1.1 (maxI p.1.2 p.2))
      (fun p : T.obj X × unitInterval => inrQ T X p.1)) :=
    Continuous.sumElim h1 h2
  have heq : retractH T X ∘ Prod.map (qMap T X) id =
      Sum.elim (fun p : (X × unitInterval) × unitInterval => inlQ T X p.1.1 (maxI p.1.2 p.2))
        (fun p : T.obj X × unitInterval => inrQ T X p.1) ∘
        (Homeomorph.sumProdDistrib : ((X × unitInterval) ⊕ T.obj X) × unitInterval ≃ₜ _) := by
    ext ⟨(⟨x, s⟩ | y), t⟩ <;> rfl
  rw [heq]
  exact hsum.comp Homeomorph.sumProdDistrib.continuous

lemma retractH_zero (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) (a : Whisker T X) :
    retractH T X (a, 0) = a := by
  refine Quotient.inductionOn a ?_
  rintro (⟨x, s⟩ | y)
  · exact congrArg (inlQ T X x) (maxI_zero_right s)
  · rfl

lemma retractH_one (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) (a : Whisker T X) :
    retractH T X (a, 1) = inrQ T X (piFun T X a) := by
  refine Quotient.inductionOn a ?_
  rintro (⟨x, s⟩ | y)
  · change inlQ T X x (maxI s 1) = inrQ T X (T.η.app X x)
    rw [maxI_one_right, glue_eq]
  · rfl

lemma retractH_assoc (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u})
    (a : Whisker T X) (s t : unitInterval) :
    retractH T X (retractH T X (a, s), t) = retractH T X (a, maxI s t) := by
  refine Quotient.inductionOn a ?_
  rintro (⟨x, r⟩ | y)
  · exact congrArg (inlQ T X x) (maxI_assoc r s t)
  · rfl

lemma piFun_retractH (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u})
    (a : Whisker T X) (t : unitInterval) :
    piFun T X (retractH T X (a, t)) = piFun T X a := by
  refine Quotient.inductionOn a ?_
  rintro (⟨x, s⟩ | y) <;> rfl

lemma whiskerMap_retractH (T : CategoryTheory.Monad TopCat.{u}) {X Y : TopCat.{u}}
    (f : X ⟶ Y) (a : Whisker T X) (t : unitInterval) :
    whiskerMapFun T f (retractH T X (a, t)) = retractH T Y (whiskerMapFun T f a, t) := by
  refine Quotient.inductionOn a ?_
  rintro (⟨x, s⟩ | y) <;> rfl

lemma isHomotopyEquiv_piHom (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    IsHomotopyEquiv (piHom T X) := by
  let f : C(Whisker T X, T.obj X) := (piHom T X).hom
  let g : C(T.obj X, Whisker T X) := ⟨inrQ T X, continuous_inrQ T X⟩
  have hleft : (g.comp f).Homotopic (ContinuousMap.id (Whisker T X)) := by
    refine ⟨{
      toFun := fun p => retractH T X (p.2, unitInterval.symm p.1)
      continuous_toFun := (continuous_retractH T X).comp
        (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst))
      map_zero_left := fun a => by
        rw [unitInterval.symm_zero, retractH_one]; rfl
      map_one_left := fun a => by
        rw [unitInterval.symm_one, retractH_zero]; rfl
    }⟩
  have hright : (f.comp g).Homotopic (ContinuousMap.id (T.obj X)) := by
    have heq : f.comp g = ContinuousMap.id (T.obj X) := by
      ext y; rfl
    rw [heq]
  exact ⟨⟨f, g, hleft, hright⟩, rfl⟩

/-! ### Section 5: Monad structure on `WhiskerObj T` and monad morphism `π : T' ⟶ T` -/

def etaHom (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) : X ⟶ WhiskerObj T X :=
  TopCat.ofHom ⟨fun x => inlQ T X x 0,
    (continuous_inlQ T X).comp (continuous_id.prodMk continuous_const)⟩

lemma etaHom_naturality (T : CategoryTheory.Monad TopCat.{u}) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    f ≫ etaHom T Y = etaHom T X ≫ whiskerMap T f := by
  ext x; rfl

lemma left_unit_apply (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) (y : T.obj X) :
    T.μ.app X (T.η.app (T.obj X) y) = y :=
  congrArg (fun φ : T.obj X ⟶ T.obj X => φ y) (T.left_unit X)

lemma right_unit_apply (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) (y : T.obj X) :
    T.μ.app X (T.map (T.η.app X) y) = y :=
  congrArg (fun φ : T.obj X ⟶ T.obj X => φ y) (T.right_unit X)

lemma mu_naturality_apply (T : CategoryTheory.Monad TopCat.{u}) {X Y : TopCat.{u}}
    (f : X ⟶ Y) (w : T.obj (T.obj X)) :
    T.map f (T.μ.app X w) = T.μ.app Y (T.map (T.map f) w) :=
  (congrArg (fun φ : T.obj (T.obj X) ⟶ T.obj Y => φ w) (T.μ.naturality f)).symm

lemma assoc_apply (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u})
    (u : T.obj (T.obj (T.obj X))) :
    T.μ.app X (T.map (T.μ.app X) u) = T.μ.app X (T.μ.app (T.obj X) u) :=
  congrArg (fun φ : T.obj (T.obj (T.obj X)) ⟶ T.obj X => φ u) (T.assoc X)

def muRaw (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    Raw T (WhiskerObj T X) → Whisker T X
  | Sum.inl (a, t) => retractH T X (a, t)
  | Sum.inr w => inrQ T X (T.μ.app X (T.map (piHom T X) w))

lemma muRaw_resp (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    ∀ a b : Raw T (WhiskerObj T X), WhiskerRel T (WhiskerObj T X) a b →
      muRaw T X a = muRaw T X b := by
  rintro (⟨a, s⟩ | w) (⟨a', s'⟩ | w') h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, he⟩
    · rfl
    · simp only [muRaw, retractH_one]
      have h1 : piFun T X a = T.μ.app X (T.map (piHom T X) (T.η.app (WhiskerObj T X) a)) := by
        rw [eta_naturality_apply, left_unit_apply]; rfl
      have h2 : piFun T X a' = T.μ.app X (T.map (piHom T X) (T.η.app (WhiskerObj T X) a')) := by
        rw [eta_naturality_apply, left_unit_apply]; rfl
      rw [h1, h2, he]
  · rcases h with ⟨rfl, rfl⟩
    simp only [muRaw, retractH_one, eta_naturality_apply, left_unit_apply]; rfl
  · rcases h with ⟨rfl, rfl⟩
    simp only [muRaw, retractH_one, eta_naturality_apply, left_unit_apply]; rfl
  · rw [h]

def muFun (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    Whisker T (WhiskerObj T X) → Whisker T X :=
  Quotient.lift (muRaw T X) (muRaw_resp T X)

lemma continuous_muFun (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    Continuous (muFun T X) := by
  rw [(isQuotientMap_qMap T (WhiskerObj T X)).continuous_iff]
  have heq : muFun T X ∘ qMap T (WhiskerObj T X) =
      Sum.elim (retractH T X)
        (fun w : T.obj (WhiskerObj T X) => inrQ T X (T.μ.app X (T.map (piHom T X) w))) := by
    ext (⟨a, t⟩ | w) <;> rfl
  rw [heq]
  exact Continuous.sumElim (continuous_retractH T X)
    ((continuous_inrQ T X).comp
      ((T.μ.app X).hom.continuous.comp (T.map (piHom T X)).hom.continuous))

def muHom (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    WhiskerObj T (WhiskerObj T X) ⟶ WhiskerObj T X :=
  TopCat.ofHom ⟨muFun T X, continuous_muFun T X⟩

lemma muHom_naturality (T : CategoryTheory.Monad TopCat.{u}) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    whiskerMap T (whiskerMap T f) ≫ muHom T Y = muHom T X ≫ whiskerMap T f := by
  ext z
  refine Quotient.inductionOn z ?_
  rintro (⟨a, t⟩ | w)
  · exact (whiskerMap_retractH T f a t).symm
  · change inrQ T Y (T.μ.app Y (T.map (piHom T Y) (T.map (whiskerMap T f) w))) =
      inrQ T Y (T.map f (T.μ.app X (T.map (piHom T X) w)))
    rw [mu_naturality_apply]
    congr 2
    have hcomp1 : T.map (piHom T Y) (T.map (whiskerMap T f) w) =
        T.map (whiskerMap T f ≫ piHom T Y) w :=
      congrArg (fun φ : T.obj (WhiskerObj T X) ⟶ T.obj (T.obj Y) => φ w)
        (T.map_comp (whiskerMap T f) (piHom T Y)).symm
    have hcomp2 : T.map (T.map f) (T.map (piHom T X) w) =
        T.map (piHom T X ≫ T.map f) w :=
      congrArg (fun φ : T.obj (WhiskerObj T X) ⟶ T.obj (T.obj Y) => φ w)
        (T.map_comp (piHom T X) (T.map f)).symm
    rw [hcomp1, hcomp2, piHom_naturality]

lemma pi_mu_eq (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    muHom T X ≫ piHom T X =
      whiskerMap T (piHom T X) ≫ piHom T (T.obj X) ≫ T.μ.app X := by
  ext z
  refine Quotient.inductionOn z ?_
  rintro (⟨a, t⟩ | w)
  · change piFun T X (retractH T X (a, t)) = T.μ.app X (T.η.app (T.obj X) (piFun T X a))
    rw [piFun_retractH, left_unit_apply]
  · rfl

def whiskerMonad (T : CategoryTheory.Monad TopCat.{u}) : CategoryTheory.Monad TopCat.{u} where
  toFunctor := whiskerFunctor T
  η := { app := etaHom T, naturality := fun _ _ f => etaHom_naturality T f }
  μ := { app := muHom T, naturality := fun _ _ f => muHom_naturality T f }
  left_unit X := by
    ext a
    exact retractH_zero T X a
  right_unit X := by
    ext z
    refine Quotient.inductionOn z ?_
    rintro (⟨x, t⟩ | y)
    · change inlQ T X x (maxI 0 t) = inlQ T X x t
      rw [maxI_zero_left]
    · change inrQ T X (T.μ.app X (T.map (piHom T X) (T.map (etaHom T X) y))) = inrQ T X y
      have hcomp : T.map (piHom T X) (T.map (etaHom T X) y) =
          T.map (etaHom T X ≫ piHom T X) y :=
        congrArg (fun φ : T.obj X ⟶ T.obj (T.obj X) => φ y)
          (T.map_comp (etaHom T X) (piHom T X)).symm
      have hpe : etaHom T X ≫ piHom T X = T.η.app X := by
        ext x; rfl
      rw [hcomp, hpe, right_unit_apply]
  assoc X := by
    ext z
    refine Quotient.inductionOn z ?_
    rintro (⟨b, t⟩ | u)
    · refine Quotient.inductionOn b ?_
      rintro (⟨a, s⟩ | w)
      · exact retractH_assoc T X a s t
      · rfl
    · change inrQ T X (T.μ.app X (T.map (piHom T X) (T.map (muHom T X) u))) =
        inrQ T X (T.μ.app X (T.map (piHom T X)
          (T.μ.app (WhiskerObj T X) (T.map (piHom T (WhiskerObj T X)) u))))
      congr 1
      have hL : T.map (piHom T X) (T.map (muHom T X) u) =
          T.map (muHom T X ≫ piHom T X) u :=
        congrArg (fun φ : T.obj (WhiskerObj T (WhiskerObj T X)) ⟶ T.obj (T.obj X) => φ u)
          (T.map_comp (muHom T X) (piHom T X)).symm
      rw [hL, pi_mu_eq]
      rw [mu_naturality_apply]
      have hR : T.map (T.map (piHom T X)) (T.map (piHom T (WhiskerObj T X)) u) =
          T.map (piHom T (WhiskerObj T X) ≫ T.map (piHom T X)) u :=
        congrArg (fun φ : T.obj (WhiskerObj T (WhiskerObj T X)) ⟶ T.obj (T.obj (T.obj X)) => φ u)
          (T.map_comp (piHom T (WhiskerObj T X)) (T.map (piHom T X))).symm
      rw [hR, ← piHom_naturality]
      have hR2 : T.μ.app X (T.μ.app (T.obj X)
          (T.map (whiskerMap T (piHom T X) ≫ piHom T (T.obj X)) u)) =
          T.μ.app X (T.map (T.μ.app X)
            (T.map (whiskerMap T (piHom T X) ≫ piHom T (T.obj X)) u)) :=
        (assoc_apply T X _).symm
      rw [hR2]
      have hR3 : T.map (T.μ.app X) (T.map (whiskerMap T (piHom T X) ≫ piHom T (T.obj X)) u) =
          T.map ((whiskerMap T (piHom T X) ≫ piHom T (T.obj X)) ≫ T.μ.app X) u :=
        congrArg (fun φ : T.obj (WhiskerObj T (WhiskerObj T X)) ⟶ T.obj (T.obj X) => φ u)
          (T.map_comp (whiskerMap T (piHom T X) ≫ piHom T (T.obj X)) (T.μ.app X)).symm
      rw [hR3, Category.assoc]

def whiskerMonadHom (T : CategoryTheory.Monad TopCat.{u}) :
    CategoryTheory.MonadHom (whiskerMonad T) T where
  app := piHom T
  naturality _ _ f := piHom_naturality T f
  app_η X := by
    ext x; rfl
  app_μ X := pi_mu_eq T X

/-! ### Section 6: Closed embedding, NDR-pair, and Homotopy Extension Property -/

lemma isClosedEmbedding_etaHom (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    IsClosedEmbedding (etaHom T X) := by
  have hzero_ne_one : (0 : unitInterval) ≠ 1 := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  have hinj : Function.Injective (etaHom T X) := by
    intro x₁ x₂ h
    have hrel := (inlQ_eq_iff_of_ne_one hzero_ne_one).mp h
    cases hrel
    rfl
  have hind : IsInducing (etaHom T X) := by
    rw [isInducing_iff]
    ext U
    constructor
    · intro hU
      let W : Set (Whisker T X) :=
        {z | ∃ x ∈ U, ∃ t : unitInterval, t ≠ 1 ∧ z = inlQ T X x t}
      refine ⟨W, ?_, ?_⟩
      · rw [← (isQuotientMap_qMap T X).isOpen_preimage]
        rw [isOpen_sum_iff]
        constructor
        · have hpre : Sum.inl ⁻¹' (qMap T X ⁻¹' W) = U ×ˢ {t : unitInterval | t ≠ 1} := by
            ext ⟨x, t⟩
            constructor
            · rintro ⟨x', hx', t', ht', heq⟩
              have := (inlQ_eq_iff_of_ne_one ht').mp heq
              cases this
              exact ⟨hx', ht'⟩
            · rintro ⟨hx, ht⟩
              exact ⟨x, hx, t, ht, rfl⟩
          rw [hpre]
          exact hU.prod isOpen_ne
        · have hpre : Sum.inr ⁻¹' (qMap T X ⁻¹' W) = ∅ := by
            ext y
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            rintro ⟨x', _, t', ht', heq⟩
            have := (inlQ_eq_iff_of_ne_one ht').mp heq
            cases this
          rw [hpre]
          exact isOpen_empty
      · ext x
        constructor
        · rintro ⟨x', hx', t', ht', heq⟩
          have := (inlQ_eq_iff_of_ne_one ht').mp heq
          cases this
          exact hx'
        · intro hx
          exact ⟨x, hx, 0, hzero_ne_one, rfl⟩
    · rintro ⟨W, hW, rfl⟩
      exact hW.preimage (etaHom T X).hom.continuous
  have hclosed : IsClosed (Set.range (etaHom T X)) := by
    rw [← (isQuotientMap_qMap T X).isClosed_preimage]
    rw [isClosed_sum_iff]
    constructor
    · have hpre : Sum.inl ⁻¹' (qMap T X ⁻¹' Set.range (etaHom T X)) =
          Set.univ ×ˢ ({0} : Set unitInterval) := by
        ext ⟨x, t⟩
        constructor
        · rintro ⟨x', hx'⟩
          have := (inlQ_eq_iff_of_ne_one hzero_ne_one).mp hx'.symm
          cases this
          exact ⟨trivial, rfl⟩
        · rintro ⟨_, rfl⟩
          exact ⟨x, rfl⟩
      rw [hpre]
      exact isClosed_univ.prod isClosed_singleton
    · have hpre : Sum.inr ⁻¹' (qMap T X ⁻¹' Set.range (etaHom T X)) = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨x', hx'⟩
        have := (inlQ_eq_iff_of_ne_one hzero_ne_one).mp hx'.symm
        cases this
      rw [hpre]
      exact isClosed_empty
  exact ⟨⟨hind, hinj⟩, hclosed⟩

lemma isNDRPair_etaHom (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    IsNDRPair (etaHom T X) := by
  refine ⟨isClosedEmbedding_etaHom T X, ?_⟩
  let uRaw : Raw T X → unitInterval
    | Sum.inl (_, t) => ⟨min (2 * t.1) 1, by
        have ht := t.2.1
        exact le_min (by linarith) (by norm_num), min_le_right _ _⟩
    | Sum.inr _ => 1
  have huResp : ∀ a b : Raw T X, WhiskerRel T X a b → uRaw a = uRaw b := by
    rintro (⟨x, t⟩ | y) (⟨x', t'⟩ | y') h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
      · rfl
      · rfl
    · rcases h with ⟨rfl, _⟩
      apply Subtype.ext
      change min (2 * (1 : ℝ)) 1 = 1
      norm_num
    · rcases h with ⟨rfl, _⟩
      apply Subtype.ext
      change (1 : ℝ) = min (2 * (1 : ℝ)) 1
      norm_num
    · rfl
  let uFun : Whisker T X → unitInterval := Quotient.lift uRaw huResp
  have huCont : Continuous uFun := by
    rw [(isQuotientMap_qMap T X).continuous_iff]
    have heq : uFun ∘ qMap T X =
        Sum.elim (fun p : X × unitInterval => (⟨min (2 * p.2.1) 1,
            le_min (by linarith [p.2.2.1]) (by norm_num), min_le_right _ _⟩ : unitInterval))
          (fun _ : T.obj X => (1 : unitInterval)) := by
      ext (⟨x, t⟩ | y) <;> rfl
    rw [heq]
    exact Continuous.sumElim
      (Continuous.subtype_mk
        ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).min continuous_const)
        _)
      continuous_const
  let u : C(Whisker T X, unitInterval) := ⟨uFun, huCont⟩
  let deformI (t s : unitInterval) : unitInterval :=
    ⟨(1 - s.1) * t.1 + s.1 * max 0 (2 * t.1 - 1), by
      have ht0 := t.2.1; have hs0 := s.2.1; have hs1 := s.2.2
      nlinarith [le_max_left (0 : ℝ) (2 * t.1 - 1)], by
      have ht1 := t.2.2; have hs0 := s.2.1; have hs1 := s.2.2
      have hm : max (0 : ℝ) (2 * t.1 - 1) ≤ 1 := max_le (by norm_num) (by linarith)
      nlinarith⟩
  let hRaw : Raw T X → unitInterval → Whisker T X
    | Sum.inl (x, t), s => inlQ T X x (deformI t s)
    | Sum.inr y, _ => inrQ T X y
  have hdeform_one : ∀ s : unitInterval, deformI 1 s = 1 := by
    intro s
    apply Subtype.ext
    change (1 - s.1) * 1 + s.1 * max (0 : ℝ) (2 * 1 - 1) = 1
    have hmax : max (0 : ℝ) (2 * 1 - 1) = 1 := by norm_num
    rw [hmax]; ring
  have hhResp : ∀ s : unitInterval, ∀ a b : Raw T X, WhiskerRel T X a b → hRaw a s = hRaw b s := by
    intro s
    rintro (⟨x, t⟩ | y) (⟨x', t'⟩ | y') h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, he⟩
      · rfl
      · simp only [hRaw, hdeform_one, glue_eq, he]
    · rcases h with ⟨rfl, rfl⟩
      simp only [hRaw, hdeform_one, glue_eq]
    · rcases h with ⟨rfl, rfl⟩
      simp only [hRaw, hdeform_one, glue_eq]
    · rw [h]
  let hFun : Whisker T X × unitInterval → Whisker T X :=
    fun p => Quotient.lift (fun r => hRaw r p.2) (hhResp p.2) p.1
  have hhCont : Continuous hFun := by
    rw [(isQuotientMap_prodMap_id_right (isQuotientMap_qMap T X)).continuous_iff]
    have hdeformCont : Continuous (fun p : unitInterval × unitInterval => deformI p.1 p.2) := by
      refine Continuous.subtype_mk ?_ _
      have ht : Continuous (fun p : unitInterval × unitInterval => p.1.1) :=
        continuous_subtype_val.comp continuous_fst
      have hs : Continuous (fun p : unitInterval × unitInterval => p.2.1) :=
        continuous_subtype_val.comp continuous_snd
      exact ((continuous_const.sub hs).mul ht).add
        (hs.mul (continuous_const.max ((continuous_const.mul ht).sub continuous_const)))
    have h1 : Continuous (fun p : (X × unitInterval) × unitInterval =>
        inlQ T X p.1.1 (deformI p.1.2 p.2)) :=
      (continuous_inlQ T X).comp
        ((continuous_fst.comp continuous_fst).prodMk
          (hdeformCont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    have h2 : Continuous (fun p : T.obj X × unitInterval => inrQ T X p.1) :=
      (continuous_inrQ T X).comp continuous_fst
    have heq : hFun ∘ Prod.map (qMap T X) id =
        Sum.elim (fun p : (X × unitInterval) × unitInterval => inlQ T X p.1.1 (deformI p.1.2 p.2))
          (fun p : T.obj X × unitInterval => inrQ T X p.1) ∘
          (Homeomorph.sumProdDistrib : ((X × unitInterval) ⊕ T.obj X) × unitInterval ≃ₜ _) := by
      ext ⟨(⟨x, t⟩ | y), s⟩ <;> rfl
    rw [heq]
    exact (Continuous.sumElim h1 h2).comp Homeomorph.sumProdDistrib.continuous
  refine ⟨u, ⟨hFun, hhCont⟩, ?_, ?_, ?_, ?_⟩
  · intro z
    refine Quotient.inductionOn z ?_
    rintro (⟨x, t⟩ | y)
    · constructor
      · intro hu
        have hval : min (2 * t.1) 1 = 0 := congrArg Subtype.val hu
        have ht0 : t.1 = 0 := by
          have := t.2.1
          rcases min_cases (2 * t.1) (1 : ℝ) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith
        have ht : t = 0 := Subtype.ext ht0
        subst ht
        exact ⟨x, rfl⟩
      · rintro ⟨x', hx'⟩
        have hzero : (0 : unitInterval) ≠ 1 := by
          intro h; have := congrArg Subtype.val h; norm_num at this
        have := (inlQ_eq_iff_of_ne_one hzero).mp hx'.symm
        cases this
        apply Subtype.ext
        change min (2 * (0 : ℝ)) 1 = 0
        norm_num
    · constructor
      · intro hu
        exfalso
        have hval : (1 : ℝ) = 0 := congrArg Subtype.val hu
        norm_num at hval
      · rintro ⟨x', hx'⟩
        have hzero : (0 : unitInterval) ≠ 1 := by
          intro h; have := congrArg Subtype.val h; norm_num at this
        have := (inlQ_eq_iff_of_ne_one hzero).mp hx'.symm
        cases this
  · intro z
    refine Quotient.inductionOn z ?_
    rintro (⟨x, t⟩ | y)
    · apply congrArg (inlQ T X x)
      apply Subtype.ext
      change (1 - (0 : ℝ)) * t.1 + 0 * max 0 (2 * t.1 - 1) = t.1
      ring
    · rfl
  · intro x s
    apply congrArg (inlQ T X x)
    apply Subtype.ext
    change (1 - s.1) * (0 : ℝ) + s.1 * max (0 : ℝ) (2 * 0 - 1) = 0
    have hmax : max (0 : ℝ) (2 * (0 : ℝ) - 1) = 0 := by norm_num
    rw [hmax]; ring
  · intro z
    refine Quotient.inductionOn z ?_
    rintro (⟨x, t⟩ | y) hlt
    · have hval : min (2 * t.1) (1 : ℝ) < 1 := hlt
      have ht_half : 2 * t.1 < 1 := by
        by_contra hge
        push Not at hge
        have : min (2 * t.1) (1 : ℝ) = 1 := min_eq_right hge
        linarith
      refine ⟨x, ?_⟩
      change inlQ T X x 0 = inlQ T X x (deformI t 1)
      apply congrArg (inlQ T X x)
      apply Subtype.ext
      change (0 : ℝ) = (1 - 1) * t.1 + 1 * max (0 : ℝ) (2 * t.1 - 1)
      have hmax : max (0 : ℝ) (2 * t.1 - 1) = 0 := max_eq_left (by linarith)
      rw [hmax]; ring
    · exfalso
      exact lt_irrefl (1 : unitInterval) hlt

lemma hep_etaHom (T : CategoryTheory.Monad TopCat.{u}) (X : TopCat.{u}) :
    HasHomotopyExtensionProperty (etaHom T X) := by
  intro Z g H hH0
  let sSub (t s : unitInterval) : unitInterval :=
    ⟨max 0 (s.1 - 2 * t.1), le_max_left _ _,
      max_le (by norm_num) (by linarith [t.2.1, s.2.2])⟩
  let tShift (t s : unitInterval) : unitInterval :=
    ⟨max 0 (min 1 ((2 * t.1 - s.1) / (2 - s.1))), le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩
  let G_inl (p : (X × unitInterval) × unitInterval) : Z :=
    if (2 : ℝ) * p.1.2.1 ≤ p.2.1 then
      H (p.1.1, sSub p.1.2 p.2)
    else
      g (inlQ T X p.1.1 (tShift p.1.2 p.2))
  have hG_inl_cont : Continuous G_inl := by
    have ht : Continuous (fun p : (X × unitInterval) × unitInterval => p.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hs : Continuous (fun p : (X × unitInterval) × unitInterval => p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hsSub_cont : Continuous (fun p : (X × unitInterval) × unitInterval => sSub p.1.2 p.2) :=
      Continuous.subtype_mk (continuous_const.max (hs.sub (continuous_const.mul ht))) _
    have htShift_cont : Continuous (fun p : (X × unitInterval) × unitInterval =>
        tShift p.1.2 p.2) := by
      refine Continuous.subtype_mk (continuous_const.max (continuous_const.min ?_)) _
      refine ((continuous_const.mul ht).sub hs).div (continuous_const.sub hs) ?_
      intro p
      linarith [p.2.2.2]
    refine Continuous.if_le ?_ ?_ (continuous_const.mul ht) hs ?_
    · exact H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk hsSub_cont)
    · exact g.hom.continuous.comp
        ((continuous_inlQ T X).comp ((continuous_fst.comp continuous_fst).prodMk htShift_cont))
    · intro p hp
      have hs0 : sSub p.1.2 p.2 = 0 := by
        apply Subtype.ext
        change max (0 : ℝ) (p.2.1 - 2 * p.1.2.1) = 0
        rw [hp]; norm_num
      have ht0 : tShift p.1.2 p.2 = 0 := by
        apply Subtype.ext
        change max (0 : ℝ) (min 1 ((2 * p.1.2.1 - p.2.1) / (2 - p.2.1))) = 0
        rw [hp]; norm_num
      rw [hs0, ht0, hH0]
      rfl
  have hG_inl_one : ∀ (x : X) (s : unitInterval),
      G_inl ((x, 1), s) = g (inrQ T X (T.η.app X x)) := by
    intro x s
    have hnot : ¬ (2 : ℝ) * (1 : unitInterval).1 ≤ s.1 := by
      change ¬ (2 : ℝ) * 1 ≤ s.1
      linarith [s.2.2]
    simp only [G_inl, hnot, ↓reduceIte]
    have ht1 : tShift 1 s = 1 := by
      apply Subtype.ext
      change max (0 : ℝ) (min 1 ((2 * 1 - s.1) / (2 - s.1))) = 1
      have hne : (2 : ℝ) - s.1 ≠ 0 := by linarith [s.2.2]
      have hdiv : (2 * (1 : ℝ) - s.1) / (2 - s.1) = 1 := by
        rw [mul_one, div_self hne]
      rw [hdiv]; norm_num
    rw [ht1, glue_eq]
  let GRaw : Raw T X → unitInterval → Z
    | Sum.inl (x, t), s => G_inl ((x, t), s)
    | Sum.inr y, _ => g (inrQ T X y)
  have hGResp : ∀ s : unitInterval, ∀ a b : Raw T X, WhiskerRel T X a b → GRaw a s = GRaw b s := by
    intro s
    rintro (⟨x, t⟩ | y) (⟨x', t'⟩ | y') h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, he⟩
      · rfl
      · simp only [GRaw, hG_inl_one, he]
    · rcases h with ⟨rfl, rfl⟩
      exact hG_inl_one x s
    · rcases h with ⟨rfl, rfl⟩
      exact (hG_inl_one x' s).symm
    · rw [h]
  let GFun : Whisker T X × unitInterval → Z :=
    fun p => Quotient.lift (fun r => GRaw r p.2) (hGResp p.2) p.1
  have hGCont : Continuous GFun := by
    rw [(isQuotientMap_prodMap_id_right (isQuotientMap_qMap T X)).continuous_iff]
    have h2 : Continuous (fun p : T.obj X × unitInterval => g (inrQ T X p.1)) :=
      g.hom.continuous.comp ((continuous_inrQ T X).comp continuous_fst)
    have heq : GFun ∘ Prod.map (qMap T X) id =
        Sum.elim G_inl (fun p : T.obj X × unitInterval => g (inrQ T X p.1)) ∘
          (Homeomorph.sumProdDistrib : ((X × unitInterval) ⊕ T.obj X) × unitInterval ≃ₜ _) := by
      ext ⟨(⟨x, t⟩ | y), s⟩ <;> rfl
    rw [heq]
    exact (Continuous.sumElim hG_inl_cont h2).comp Homeomorph.sumProdDistrib.continuous
  refine ⟨⟨GFun, hGCont⟩, ?_, ?_⟩
  · intro z
    refine Quotient.inductionOn z ?_
    rintro (⟨x, t⟩ | y)
    · change G_inl ((x, t), 0) = g (inlQ T X x t)
      by_cases hle : (2 : ℝ) * t.1 ≤ (0 : unitInterval).1
      · have ht0 : t = 0 := Subtype.ext (by
          change (2 : ℝ) * t.1 ≤ 0 at hle
          change t.1 = 0
          linarith [t.2.1])
        subst ht0
        simp only [G_inl, hle, ↓reduceIte]
        have hs0 : sSub 0 0 = 0 := by
          apply Subtype.ext; change max (0 : ℝ) (0 - 2 * 0) = 0; norm_num
        rw [hs0, hH0]; rfl
      · simp only [G_inl, hle, ↓reduceIte]
        have ht_eq : tShift t 0 = t := by
          apply Subtype.ext
          change max (0 : ℝ) (min 1 ((2 * t.1 - 0) / (2 - 0))) = t.1
          have hdiv : (2 * t.1 - 0) / (2 - 0) = t.1 := by ring
          rw [hdiv, min_eq_right t.2.2, max_eq_right t.2.1]
        rw [ht_eq]
    · rfl
  · intro x s
    change G_inl ((x, 0), s) = H (x, s)
    have hle : (2 : ℝ) * (0 : unitInterval).1 ≤ s.1 := by
      change (2 : ℝ) * 0 ≤ s.1
      linarith [s.2.1]
    simp only [G_inl, hle, ↓reduceIte]
    have hs_eq : sSub 0 s = s := by
      apply Subtype.ext
      change max (0 : ℝ) (s.1 - 2 * 0) = s.1
      rw [mul_zero, sub_zero, max_eq_right s.2.1]
    rw [hs_eq]

/-! ### Section 7: Inheritance of `IsLocallyCompactContinuous` -/

lemma isLocallyCompactContinuous_whiskerMonad (T : CategoryTheory.Monad TopCat.{u})
    (hT : IsLocallyCompactContinuous T) :
    IsLocallyCompactContinuous (whiskerMonad T) := by
  intro K _ _ X Y F
  change Continuous (fun p : K × Whisker T X =>
    whiskerMapFun T (TopCat.ofHom ⟨fun x => F (p.1, x),
      F.continuous.comp (continuous_const.prodMk continuous_id)⟩) p.2)
  rw [(isQuotientMap_prodMap_id_left (isQuotientMap_qMap T X)).continuous_iff]
  have h1 : Continuous (fun p : K × (X × unitInterval) => inlQ T Y (F (p.1, p.2.1)) p.2.2) :=
    (continuous_inlQ T Y).comp
      ((F.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  have h2 : Continuous (fun p : K × T.obj X =>
      inrQ T Y (T.map (TopCat.ofHom ⟨fun x => F (p.1, x),
        F.continuous.comp (continuous_const.prodMk continuous_id)⟩) p.2)) :=
    (continuous_inrQ T Y).comp (hT K X Y F)
  have heq : (fun p : K × Whisker T X =>
        whiskerMapFun T (TopCat.ofHom ⟨fun x => F (p.1, x),
          F.continuous.comp (continuous_const.prodMk continuous_id)⟩) p.2) ∘
        Prod.map id (qMap T X) =
      Sum.elim (fun p : K × (X × unitInterval) => inlQ T Y (F (p.1, p.2.1)) p.2.2)
        (fun p : K × T.obj X =>
          inrQ T Y (T.map (TopCat.ofHom ⟨fun x => F (p.1, x),
            F.continuous.comp (continuous_const.prodMk continuous_id)⟩) p.2)) ∘
        (Homeomorph.prodSumDistrib : K × ((X × unitInterval) ⊕ T.obj X) ≃ₜ _) := by
    ext ⟨k, (⟨x, t⟩ | y)⟩ <;> rfl
  rw [heq]
  exact (Continuous.sumElim h1 h2).comp Homeomorph.prodSumDistrib.continuous

theorem main_proved :
    ∀ (T : CategoryTheory.Monad TopCat.{u}),
      ∃ (T' : CategoryTheory.Monad TopCat.{u}) (φ : CategoryTheory.MonadHom T' T),
        (∀ X : TopCat.{u}, IsClosedCofibration (T'.η.app X) ∧ IsNDRPair (T'.η.app X)) ∧
        (∀ X : TopCat.{u}, IsHomotopyEquiv (φ.app X)) ∧
        (IsLocallyCompactContinuous T → IsLocallyCompactContinuous T') :=
  fun T =>
    ⟨whiskerMonad T, whiskerMonadHom T,
      fun X => ⟨⟨isClosedEmbedding_etaHom T X, hep_etaHom T X⟩, isNDRPair_etaHom T X⟩,
      fun X => isHomotopyEquiv_piHom T X,
      isLocallyCompactContinuous_whiskerMonad T⟩

end WhiskerProof
theorem OMA.solution : type_of% @OMA.S_mo_188063.main :=
  WhiskerProof.main_proved
