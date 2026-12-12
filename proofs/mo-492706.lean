import OMAStatements.S_mo_492706

/-!
# Bounded matrix tests over arbitrary rings

Source: https://mathoverflow.net/questions/492706
Credit: @czm111111

Present an inclusion as K/L inside F/L with F free. A finite equations
test now asks for a row-finite matrix taking F into K that fixes a finite
set of rows modulo L. For the flatness problem it suffices to fix a
single row at a time.

To bound the columns, choose one representation modulo L for each row and
each possible finite list of coefficients. The same choice works for
every maximal right ideal containing that list. Close the initial finite
supports under the new supports in countably many stages.
-/

noncomputable section
namespace OMA.SimpleRows

open Cardinal OMA.S_mo_492706

universe u

variable {R : Type u} [Ring R] {B C : Type u}
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  {A : Submodule R B} {U : Submodule R C} {I : Ideal Rᵐᵒᵖ}
  {D : Type u} {K L : Submodule R (D →₀ R)}

lemma word_map (f : B →ₗ[R] C) (hf : ∀ b ∈ A, f b ∈ U)
    {c : List R} {x : B} (hx : Word A c x) : Word U c (f x) := by
  induction c generalizing x with
  | nil => simp only [Word] at *; rw [hx, map_zero]
  | cons r c ih =>
    obtain ⟨a, ha, h⟩ := hx
    exact ⟨_, hf a ha, by simpa only [map_sub, map_smul] using ih h⟩

lemma prod_map (f : B →ₗ[R] C) (hf : ∀ b ∈ A, f b ∈ U)
    {x : B} (hx : InProd I A x) : InProd I U (f x) := by
  obtain ⟨c, hc, h⟩ := hx
  exact ⟨c, hc, word_map f hf h⟩

lemma word_lift (f : B →ₗ[R] C) (hf : ∀ y ∈ U, ∃ x ∈ A, f x = y)
    {c : List R} {y : C} (hy : Word U c y) : ∃ x, Word A c x ∧ f x = y := by
  induction c generalizing y with
  | nil =>
    change y = 0 at hy
    exact ⟨0, rfl, (map_zero f).trans hy.symm⟩
  | cons r c ih =>
    obtain ⟨b, hb, h⟩ := hy
    obtain ⟨a, ha, rfl⟩ := hf b hb
    obtain ⟨x, hx, he⟩ := ih h
    exact ⟨x + r • a, ⟨a, ha, by rw [add_sub_cancel_right]; exact hx⟩,
      by rw [map_add, map_smul, he, sub_add_cancel]⟩

lemma prod_lift (f : B →ₗ[R] C) (hf : ∀ y ∈ U, ∃ x ∈ A, f x = y)
    {y : C} (hy : InProd I U y) : ∃ x, InProd I A x ∧ f x = y := by
  obtain ⟨c, hc, h⟩ := hy
  obtain ⟨x, hx, he⟩ := word_lift f hf h
  exact ⟨x, ⟨c, hc, hx⟩, he⟩

lemma top_lift (f : B →ₗ[R] C) (hf : Function.Surjective f)
    {y : C} (hy : InProd I ⊤ y) : ∃ x, InProd I ⊤ x ∧ f x = y :=
  prod_lift f (fun b _ => by obtain ⟨a, ha⟩ := hf b; exact ⟨a, trivial, ha⟩) hy

lemma word_sum {c d : List R} {x y : B} (hx : Word A c x) (hy : Word A d y) :
    Word A (c ++ d) (x + y) := by
  induction c generalizing x with
  | nil =>
    change x = 0 at hx
    simpa only [hx, zero_add, List.nil_append] using hy
  | cons r c ih =>
    obtain ⟨a, ha, h⟩ := hx
    refine ⟨a, ha, ?_⟩
    rw [add_sub_right_comm]
    exact ih h

lemma prod_sum {x y : B} (hx : InProd I A x) (hy : InProd I A y) :
    InProd I A (x + y) := by
  obtain ⟨c, hc, h⟩ := hx
  obtain ⟨d, hd, h'⟩ := hy
  exact ⟨c ++ d, fun r hr => (List.mem_append.mp hr).elim (hc r) (hd r), word_sum h h'⟩

def cover (R : Type u) [Ring R] (B : Type u) [AddCommGroup B] [Module R B] :
    (B →₀ R) →ₗ[R] B := Finsupp.linearCombination R id

lemma onto : Function.Surjective (cover R B) :=
  fun b => ⟨Finsupp.single b 1, by simp [cover]⟩

/-- Pass between the maximal-ideal condition and any free presentation. -/
lemma simple_iff (p : (D →₀ R) →ₗ[R] B) (hp : Function.Surjective p) :
    SimplePure A ↔ IdealTest (A.comap p) (LinearMap.ker p) := by
  constructor
  · intro h I hI x hx hx'
    have hall : ∀ y ∈ A, ∃ z ∈ A.comap p, p z = y := by
      intro y hy
      obtain ⟨z, rfl⟩ := hp y
      exact ⟨z, hy, rfl⟩
    obtain ⟨z, hz, he⟩ := prod_lift p hall
      (h I hI (p x) hx (prod_map (U := ⊤) p (fun _ _ => trivial) hx'))
    exact ⟨z, hz, by rw [LinearMap.mem_ker, map_sub, he, sub_self]⟩
  · intro h I hI y hy hy'
    obtain ⟨x, hx, rfl⟩ := top_lift p hp hy'
    obtain ⟨z, hz, he⟩ := h I hI x hy hx
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at he
    rw [he]
    exact prod_map p (fun _ ha => ha) hz

lemma pure_iff (p : (D →₀ R) →ₗ[R] B) (hp : Function.Surjective p) :
    EqPure A ↔ ∀ s : Set (D →₀ R), s.Finite → s ⊆ A.comap p →
      Interpolate (A.comap p) (LinearMap.ker p) s := by
  constructor
  · intro h s hs hK
    obtain ⟨g, hg, hfix⟩ := h D s hs p fun _ hx => hK hx
    obtain ⟨m, hm⟩ := Module.projective_lifting_property p g hp
    have he : ∀ x, p (m x) = g x := fun x => DFunLike.congr_fun hm x
    refine ⟨m, fun x => ?_, fun x hx => ?_⟩
    · change p (m x) ∈ A
      rw [he]
      exact hg x
    · rw [LinearMap.mem_ker, map_sub, he, hfix x hx, sub_self]
  · intro h J s hs f hf
    obtain ⟨m, hm⟩ := Module.projective_lifting_property p f hp
    have he : ∀ x, p (m x) = f x := fun x => DFunLike.congr_fun hm x
    have hK : m '' s ⊆ A.comap p := by
      rintro _ ⟨x, hx, rfl⟩
      change p (m x) ∈ A
      rw [he]
      exact hf x hx
    obtain ⟨g, hg, hfix⟩ := h _ (hs.image m) hK
    refine ⟨p.comp (g.comp m), fun x => hg (m x), fun x hx => ?_⟩
    have hh := hfix (m x) ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, he] at hh
    exact hh.symm

lemma quotient_comap (hle : L ≤ K) : (K.map L.mkQ).comap L.mkQ = K := by
  rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hle]

lemma from_one (h : QuestionOne R) (hle : L ≤ K) (ht : IdealTest K L)
    (s : Set (D →₀ R)) (hs : s.Finite) (hK : s ⊆ K) : Interpolate K L s := by
  have a := simple_iff (A := K.map L.mkQ) L.mkQ L.mkQ_surjective
  have b := pure_iff (A := K.map L.mkQ) L.mkQ L.mkQ_surjective
  rw [quotient_comap hle, Submodule.ker_mkQ] at a b
  exact b.mp (h _ _ (a.mpr ht)) s hs hK

lemma test_bot : IdealTest K ⊥ ↔ SimplePure K := by
  constructor
  · intro h I hI x hx hp
    obtain ⟨y, hy, he⟩ := h I hI x hx hp
    rw [Submodule.mem_bot, sub_eq_zero] at he
    rwa [he]
  · intro h I hI x hx hp
    exact ⟨x, h I hI x hx hp, by simp⟩

/-- Maximal-ideal purity of a single free presentation suffices.
Lift the free generators, then correct the remaining terms in the kernel. -/
lemma quotient_flat (h : SimplePure K) : SimpleFlat R ((D →₀ R) ⧸ K) := by
  intro X _ _ p hp I hI x hx hpx
  obtain ⟨f, hf⟩ := Module.projective_lifting_property p K.mkQ hp
  have he : ∀ z, p (f z) = K.mkQ z := fun z => DFunLike.congr_fun hf z
  let q := cover R X
  obtain ⟨g, hg⟩ := Module.projective_lifting_property K.mkQ (p.comp q) K.mkQ_surjective
  have he' : ∀ z, K.mkQ (g z) = p (q z) := fun z => DFunLike.congr_fun hg z
  obtain ⟨z, hz, rfl⟩ := top_lift q onto hpx
  have hk : g z ∈ K := by
    rw [← Submodule.ker_mkQ K, LinearMap.mem_ker, he']
    exact hx
  have hf' : ∀ w ∈ K, f w ∈ LinearMap.ker p := by
    intro w hw
    rw [LinearMap.mem_ker, he]
    exact (Submodule.Quotient.mk_eq_zero K).mpr hw
  have a := prod_map f hf' (h I hI (g z) hk (prod_map (U := ⊤) g (fun _ _ => trivial) hz))
  have hb : ∀ w ∈ (⊤ : Submodule R (X →₀ R)),
      (q - f.comp g) w ∈ LinearMap.ker p := by
    intro w _
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
      he, he', sub_self]
  have b := prod_map (q - f.comp g) hb hz
  have hab := prod_sum b a
  rw [LinearMap.sub_apply, LinearMap.comp_apply, sub_add_cancel] at hab
  exact hab

lemma from_two (h : QuestionTwo R) (ht : IdealTest K ⊥) (x : D →₀ R) (hx : x ∈ K) :
    Interpolate K ⊥ {x} := by
  have e := h _ (quotient_flat (test_bot.mp ht)) _ K.mkQ K.mkQ_surjective
  rw [Submodule.ker_mkQ] at e
  obtain ⟨g, hg, he⟩ := e D {x} (Set.finite_singleton x) LinearMap.id
    (fun _ h' => (Set.mem_singleton_iff.mp h').symm ▸ hx)
  exact ⟨g, hg, fun y hy => by simp [he y hy]⟩

/-- Successive correction. After fixing s by f, fix x - f x by g,
then f + g(1 - f) fixes s and x. -/
lemma single_to_finite (h : ∀ x ∈ K, Interpolate K ⊥ {x}) (s : Set (D →₀ R))
    (hs : s.Finite) (hK : s ⊆ K) : Interpolate K ⊥ s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ => K.zero_mem, by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨f, hf, he⟩ := ih (Set.Subset.trans (Set.subset_insert x s) hK)
    obtain ⟨g, hg, hg'⟩ := h (x - f x) (K.sub_mem (hK (Set.mem_insert x s)) (hf x))
    refine ⟨f + g.comp (LinearMap.id - f), fun y => K.add_mem (hf y) (hg _), ?_⟩
    intro y hy
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, ← sub_sub]
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hg' _ rfl
    · have e := he y hy
      rw [Submodule.mem_bot] at e
      rw [e, map_zero, sub_zero]
      exact Submodule.zero_mem _

def inc (R : Type u) [Ring R] (E : Set D) : (E →₀ R) →ₗ[R] (D →₀ R) :=
  Finsupp.lmapDomain R R Subtype.val

def cut (R : Type u) [Ring R] (E : Set D) : (D →₀ R) →ₗ[R] (E →₀ R) :=
  Finsupp.lcomapDomain Subtype.val Subtype.val_injective

lemma inc_cut {E : Set D} {x : D →₀ R} (hx : ↑x.support ⊆ E) :
    inc R E (cut R E x) = x :=
  Finsupp.mapDomain_comapDomain Subtype.val Subtype.val_injective x
    (fun i hi => ⟨⟨i, hx hi⟩, rfl⟩)

lemma inc_supp (E : Set D) (x : E →₀ R) : ↑(inc R E x).support ⊆ E := by
  intro i hi
  by_contra h
  have hn : i ∉ Set.range (Subtype.val : E → D) := by
    rintro ⟨j, rfl⟩
    exact h j.property
  exact (Finsupp.mem_support_iff.mp hi) (Finsupp.mapDomain_of_notMem_range x i hn)

/-- The support needed to witness a fixed word is finite. -/
lemma finite_witness {c : List R} {x : D →₀ R} (hx : Word K c x) :
    ∃ S : Set D, S.Finite ∧ ∀ E : Set D, S ⊆ E →
      ∃ z, Word (K.comap (inc R E)) c z ∧ inc R E z = x := by
  induction c generalizing x with
  | nil =>
    change x = 0 at hx
    exact ⟨∅, Set.finite_empty, fun E _ => ⟨0, rfl, (map_zero _).trans hx.symm⟩⟩
  | cons r c ih =>
    obtain ⟨a, ha, h⟩ := hx
    obtain ⟨S, hs, hr⟩ := ih h
    refine ⟨S ∪ ↑a.support, hs.union a.support.finite_toSet, fun E he => ?_⟩
    obtain ⟨z, hz, hze⟩ := hr E (Set.Subset.trans Set.subset_union_left he)
    have heq := inc_cut (x := a) (Set.Subset.trans Set.subset_union_right he)
    have hm : cut R E a ∈ K.comap (inc R E) := by
      change inc R E (cut R E a) ∈ K
      rwa [heq]
    exact ⟨z + r • cut R E a, ⟨_, hm, by rw [add_sub_cancel_right]; exact hz⟩,
      by rw [map_add, map_smul, heq, hze, sub_add_cancel]⟩

lemma row_bound {J : Type u} (hJ : #J ≤ max #R ℵ₀) :
    #(J →₀ R) ≤ max #R ℵ₀ := by
  have hp : #(J × R) ≤ max #R ℵ₀ := by
    rw [mk_prod, lift_id, lift_id]
    exact mul_le_of_le (le_max_right _ _) hJ (le_max_left _ _)
  refine (mk_le_of_injective (Finsupp.graph_injective J R)).trans ?_
  cases finite_or_infinite (J × R) with
  | inl h => exact mk_le_aleph0.trans (le_max_right _ _)
  | inr h => rwa [mk_finset_of_infinite]

lemma union_bound {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) {J : Type u} (hJ : #J ≤ κ)
    (s : J → Set D) (hs : ∀ i, #(s i) ≤ κ) : #(⋃ i, s i) ≤ κ :=
  (mk_iUnion_le s).trans (mul_le_of_le hk hJ (ciSup_le' hs))

/-- Close a finite set of coordinates under a finite-support operation on
rows and lists of scalars. No enumeration of the right ideals occurs. -/
lemma close_coords (W : (D →₀ R) → List R → Set D) (hw : ∀ x c, (W x c).Finite)
    (S : Set D) (hS : S.Finite) :
    ∃ E : Set D, #E ≤ max #R ℵ₀ ∧ S ⊆ E ∧
      ∀ x : D →₀ R, ↑x.support ⊆ E → ∀ c, W x c ⊆ E := by
  let κ := max #R ℵ₀
  have hk : ℵ₀ ≤ κ := le_max_right _ _
  let step := fun T : Set D =>
    T ∪ ⋃ y : T →₀ R, ⋃ c : List R, W (inc R T y) c
  have bound : ∀ T : Set D, #T ≤ κ → #(step T) ≤ κ := by
    intro T ht
    apply (mk_union_le _ _).trans
    refine add_le_of_le hk ht (union_bound hk (row_bound ht) _ fun y => ?_)
    apply union_bound hk (mk_list_eq_max_mk_aleph0 R).le
    intro c
    let _ := (hw (inc R T y) c).fintype
    exact mk_le_aleph0.trans hk
  let seq := fun n : ℕ => step^[n] S
  have next (i : ℕ) : seq (i + 1) = step (seq i) := Function.iterate_succ_apply' step i S
  have hm : Monotone seq := monotone_nat_of_le_succ (fun n => by
    rw [next]; exact Set.subset_union_left)
  have lim (n : ℕ) : #(seq n) ≤ κ := by
    induction n with
    | zero =>
      let _ := hS.fintype
      exact (mk_le_aleph0 (α := S)).trans hk
    | succ n ih => rw [next]; exact bound _ ih
  refine ⟨⋃ n, seq n, ?_, Set.subset_iUnion seq 0, ?_⟩
  · have he : (⋃ n, seq n) = ⋃ i : ULift.{u} ℕ, seq i.down := by
      ext i
      exact Set.mem_iUnion.trans
        ⟨fun ⟨n, hn⟩ => Set.mem_iUnion.mpr ⟨⟨n⟩, hn⟩, fun h =>
          let ⟨n, hn⟩ := Set.mem_iUnion.mp h
          ⟨n.down, hn⟩⟩
    rw [he]
    exact union_bound hk (mk_le_aleph0.trans hk) _ (fun i => lim i.down)
  · intro x hx c
    obtain ⟨i, hi⟩ := hm.directed_le.exists_mem_subset_of_finset_subset_biUnion hx
    refine Set.Subset.trans ?_ (Set.subset_iUnion seq (i + 1))
    rw [next]
    intro a ha
    right
    exact Set.mem_iUnion.mpr ⟨cut R (seq i) x,
      Set.mem_iUnion.mpr ⟨c, by rw [inc_cut hi]; exact ha⟩⟩

lemma small_test (ht : IdealTest K L) (S : Set D) (hf : S.Finite) :
    ∃ E : Set D, #E ≤ max #R ℵ₀ ∧ S ⊆ E ∧
      IdealTest (K.comap (inc R E)) (L.comap (inc R E)) := by
  classical
  have choices : ∀ (x : D →₀ R) (c : List R), ∃ T : Set D, T.Finite ∧
      ((∃ y, Word K c y ∧ x - y ∈ L) → ∀ E : Set D, T ⊆ E →
        ∃ z, Word (K.comap (inc R E)) c z ∧ x - inc R E z ∈ L) := by
    intro x c
    by_cases h : ∃ y, Word K c y ∧ x - y ∈ L
    · obtain ⟨y, hy, hL⟩ := h
      obtain ⟨T, hf', hT⟩ := finite_witness hy
      refine ⟨T, hf', fun _ E he => ?_⟩
      obtain ⟨z, hz, rfl⟩ := hT E he
      exact ⟨z, hz, hL⟩
    · exact ⟨∅, Set.finite_empty, fun he => (h he).elim⟩
  choose W hw hprop using choices
  obtain ⟨E, hb, hSE, hcl⟩ := close_coords W hw S hf
  refine ⟨E, hb, hSE, ?_⟩
  intro I hI x hx hin
  obtain ⟨y, ⟨c, hc, hy⟩, hL⟩ := ht I hI (inc R E x) hx
    (prod_map (U := ⊤) (inc R E) (fun _ _ => trivial) hin)
  obtain ⟨z, hz, he⟩ := hprop (inc R E x) c ⟨y, hy, hL⟩ E (hcl _ (inc_supp E x) c)
  exact ⟨z, ⟨c, hc, hz⟩, by rw [Submodule.mem_comap, map_sub]; exact he⟩

lemma spread {E : Set D} {s : Set (D →₀ R)}
    (hs : ∀ x ∈ s, ↑x.support ⊆ E)
    (h : Interpolate (K.comap (inc R E)) (L.comap (inc R E)) (cut R E '' s)) :
    Interpolate K L s := by
  obtain ⟨m, hm, he⟩ := h
  refine ⟨(inc R E).comp (m.comp (cut R E)), fun x => hm (cut R E x), fun x hx => ?_⟩
  have hh := he (cut R E x) ⟨x, hx, rfl⟩
  rw [Submodule.mem_comap, map_sub, inc_cut (hs x hx)] at hh
  exact hh

lemma small_one (h : ∀ (J : Type u), #J ≤ max #R ℵ₀ →
      ∀ U V : Submodule R (J →₀ R), V ≤ U → IdealTest U V →
        ∀ s : Set (J →₀ R), s.Finite → s ⊆ U → Interpolate U V s)
    (hle : L ≤ K) (ht : IdealTest K L) (s : Set (D →₀ R)) (hf : s.Finite)
    (hs : s ⊆ K) : Interpolate K L s := by
  let S : Set D := ⋃ x ∈ s, ↑x.support
  obtain ⟨E, hb, hSE, ht'⟩ := small_test ht S (hf.biUnion fun x _ => x.support.finite_toSet)
  have hE : ∀ x ∈ s, ↑x.support ⊆ E := by
    intro x hx i hi
    exact hSE (Set.mem_iUnion₂.mpr ⟨x, hx, hi⟩)
  apply spread hE
  apply h E hb _ _ (Submodule.comap_mono hle) ht' _ (hf.image _)
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, inc_cut (hE x hx)]
  exact hs hx

lemma small_two (h : ∀ (J : Type u), #J ≤ max #R ℵ₀ →
      ∀ U : Submodule R (J →₀ R), IdealTest U ⊥ →
        ∀ x ∈ U, Interpolate U ⊥ {x})
    (ht : IdealTest K ⊥) (x : D →₀ R) (hx : x ∈ K) : Interpolate K ⊥ {x} := by
  obtain ⟨E, hb, hSE, ht'⟩ := small_test ht _ x.support.finite_toSet
  have hz : Submodule.comap (inc R E) ⊥ = ⊥ := by
    have hi : Function.Injective (inc R E) := Finsupp.mapDomain_injective Subtype.val_injective
    exact LinearMap.ker_eq_bot.mpr hi
  rw [hz] at ht'
  apply spread (E := E)
  · rintro y (rfl : y = x)
    exact hSE
  · rw [hz, Set.image_singleton]
    apply h E hb _ ht'
    rw [Submodule.mem_comap, inc_cut hSE]
    exact hx

lemma to_two (h : ∀ (J : Type u), #J ≤ max #R ℵ₀ →
      ∀ U : Submodule R (J →₀ R), IdealTest U ⊥ →
        ∀ x ∈ U, Interpolate U ⊥ {x})
    (hs : SimpleFlat R B) : Flat R B := by
  intro X _ _ p hp
  let q := cover R X
  have hpq := hs _ (p.comp q) (hp.comp onto)
  rw [LinearMap.ker_comp] at hpq
  apply (pure_iff q onto).mpr
  intro s hf hK
  have hh := single_to_finite (small_two h (test_bot.mpr hpq)) s hf hK
  obtain ⟨m, hm, he⟩ := hh
  exact ⟨m, hm, fun x hx => (bot_le : (⊥ : Submodule R (X →₀ R)) ≤ LinearMap.ker q) (he x hx)⟩

end OMA.SimpleRows

open OMA.SimpleRows OMA.S_mo_492706

theorem OMA.solution : type_of% @OMA.S_mo_492706.main := by
  intro R _
  refine ⟨⟨fun h _ _ _ _ => from_one h, ?_⟩, ⟨fun h _ _ _ => from_two h, ?_⟩⟩
  · intro h X _ _ A hs
    apply (pure_iff (cover R X) onto).mpr
    apply small_one h _ ((simple_iff (cover R X) onto).mp hs)
    intro x hx
    change cover R X x ∈ A
    rw [LinearMap.mem_ker.mp hx]
    exact A.zero_mem
  · exact fun h _ _ _ => to_two h

end
