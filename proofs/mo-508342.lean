import OMAStatements.S_mo_508342
import Mathlib.Data.Fintype.Card
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-! A proof of Question 2. The cubical interval identity is isolated under
categorical-product homotopy. The first-coordinate retract then gives the
classification in every dimension. -/

namespace OMA.S_mo_508342

private def majority3 (x : Vertices 3) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

private def RespectsSupport (s : Finset (Fin 3)) (f : Vertices 3 → Bool) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

private def GoodCoordinate (s : Finset (Fin 3)) (f : Vertices 3 → Bool) : Prop :=
  RespectsSupport s f ∧ f ≠ majority3

private theorem majority_override (s : Finset (Fin 3)) (hs : s.card ≤ 1)
    (x : Vertices 3) (b : Bool) :
    majority3 (fun i => if i ∈ s then x i else b) = b := by
  obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.mp hs
  have hb : ∀ (i : Fin 3) (a b : Bool),
      majority3 (fun j => if j = i then a else b) = b := by decide
  have he : (fun j : Fin 3 => if j ∈ s then x j else b) =
      (fun j => if j = i then (if i ∈ s then x i else b) else b) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp
    · have hj : j ∉ s := fun h => hji (Finset.mem_singleton.mp (hi h))
      simp [hj, hji]
  rw [he]
  exact hb _ _ _

private theorem good_const (b : Bool) : GoodCoordinate ∅ (fun _ => b) := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro h
  have hh := congrFun h (fun _ => !b)
  have he := majority_override ∅ (by simp) (fun _ => !b) (!b)
  rw [show (fun i : Fin 3 => if i ∈ (∅ : Finset (Fin 3)) then !b else !b) =
    (fun _ => !b) by simp] at he
  rw [he] at hh
  cases b <;> contradiction

private theorem good_projection (i : Fin 3) :
    GoodCoordinate {i} (fun x => x i) := by
  refine ⟨fun x y h => h i (Finset.mem_singleton_self i), ?_⟩
  intro h
  let z : Vertices 3 := fun j => if j ∈ ({i} : Finset (Fin 3)) then false else true
  have hh := congrFun h z
  have hm : majority3 z = true := majority_override {i} (by simp) (fun _ => false) true
  change z i = majority3 z at hh
  rw [hm] at hh
  simp [z] at hh

private theorem nonmajority_of_small_support {s : Finset (Fin 3)}
    {f g : Vertices 3 → Bool} (hs : s.card ≤ 1) (hf : RespectsSupport s f)
    (hg : g ≠ majority3) (op : Bool → Bool → Bool) (b : Bool)
    (habs : ∀ z, op b z = b) (hunit : ∀ z, op (!b) z = z) :
    (fun x => op (f x) (g x)) ≠ majority3 := by
  intro h
  have hp (x : Vertices 3) : f x ≠ b := by
    intro hx
    let y : Vertices 3 := fun j => if j ∈ s then x j else !b
    have hy : f y = f x := hf y x (by intro j hj; simp [y, hj])
    have hm : majority3 y = !b := majority_override s hs x (!b)
    have hh : op (f y) (g y) = majority3 y := congrFun h y
    rw [hy, hx, habs, hm] at hh
    cases b <;> contradiction
  apply hg
  funext x
  have hx : f x = !b := by
    have hnot := hp x
    cases hfx : f x <;> cases b <;> simp_all
  have hh : op (f x) (g x) = majority3 x := congrFun h x
  rwa [hx, hunit] at hh

private theorem good_bin {s t : Finset (Fin 3)}
    {f g : Vertices 3 → Bool} (hf : GoodCoordinate s f)
    (hg : GoodCoordinate t g) (hd : Disjoint s t)
    (op : Bool → Bool → Bool) (b : Bool)
    (habsL : ∀ z, op b z = b) (hunitL : ∀ z, op (!b) z = z)
    (habsR : ∀ z, op z b = b) (hunitR : ∀ z, op z (!b) = z) :
    GoodCoordinate (s ∪ t) (fun x => op (f x) (g x)) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    change op (f x) (g x) = op (f y) (g y)
    rw [hf.1 x y (fun i hi => h i (Finset.mem_union_left t hi)),
      hg.1 x y (fun i hi => h i (Finset.mem_union_right s hi))]
  · have hcard : (s ∪ t).card ≤ 3 := by simpa using Finset.card_le_univ (s ∪ t)
    rw [Finset.card_union_of_disjoint hd] at hcard
    by_cases hs : s.card ≤ 1
    · exact nonmajority_of_small_support hs hf.1 hg.2 op b habsL hunitL
    · have ht : t.card ≤ 1 := by omega
      exact nonmajority_of_small_support ht hg.1 hf.2 (fun a c => op c a) b habsR hunitR

private inductive GoodVector :
    {n : ℕ} → Finset (Fin 3) → (Vertices 3 → Vertices n) → Prop
  | empty (budget : Finset (Fin 3)) : GoodVector budget (fun _ i => i.elim0)
  | cons {n : ℕ} {budget support : Finset (Fin 3)}
      {head : Vertices 3 → Bool} {tail : Vertices 3 → Vertices n} :
      support ⊆ budget → GoodCoordinate support head →
      GoodVector (budget \ support) tail →
      GoodVector budget (fun x => Fin.cons (head x) (tail x))

private theorem GoodVector.split {n : ℕ} {budget : Finset (Fin 3)}
    {f : Vertices 3 → Vertices (n + 1)} (h : GoodVector budget f) :
    ∃ s ⊆ budget, GoodCoordinate s (fun x => f x 0) ∧
      GoodVector (budget \ s) (fun x => Fin.tail (f x)) := by
  cases h with
  | cons hsub hhead htail => exact ⟨_, hsub, by simpa using hhead, by simpa using htail⟩

private theorem good_projections {n : ℕ} {budget : Finset (Fin 3)}
    (p : Fin n → Fin 3) (hinj : Function.Injective p)
    (hp : ∀ i, p i ∈ budget) :
    GoodVector budget (fun x i => x (p i)) := by
  induction n generalizing budget with
  | zero =>
    convert GoodVector.empty budget using 1
  | succ n ih =>
    have hhead : ({p 0} : Finset (Fin 3)) ⊆ budget :=
      Finset.singleton_subset_iff.mpr (hp 0)
    have htail : ∀ i : Fin n, p i.succ ∈ budget \ ({p 0} : Finset (Fin 3)) := by
      intro i
      refine Finset.mem_sdiff.mpr ⟨hp i.succ, ?_⟩
      intro h
      exact Fin.succ_ne_zero i (hinj (Finset.mem_singleton.mp h))
    convert GoodVector.cons hhead (good_projection (p 0))
      (ih (p ∘ Fin.succ) (hinj.comp (Fin.succ_injective n)) htail) using 1
    funext x i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem good_merge {n : ℕ} {budget : Finset (Fin 3)}
    {f : Vertices 3 → Vertices (n + 2)} (hf : GoodVector budget f)
    (op : Bool → Bool → Bool) (b : Bool)
    (habsL : ∀ z, op b z = b) (hunitL : ∀ z, op (!b) z = z)
    (habsR : ∀ z, op z b = b) (hunitR : ∀ z, op z (!b) = z) :
    GoodVector budget
      (fun x => Fin.cons (op (f x 0) (f x 1)) (Fin.tail (Fin.tail (f x)))) := by
  obtain ⟨s, hs, hhead, htail⟩ := hf.split
  obtain ⟨t, ht, hnext, hrest⟩ := htail.split
  have hd : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro i hi hit
    exact (Finset.mem_sdiff.mp (ht hit)).2 hi
  have ht' : t ⊆ budget := fun _ hi => (Finset.mem_sdiff.mp (ht hi)).1
  refine GoodVector.cons (Finset.union_subset hs ht')
    (good_bin hhead hnext hd op b habsL hunitL habsR hunitR) ?_
  rw [sdiff_sdiff] at hrest
  exact hrest

private theorem good_after_generator {m n : ℕ} {g : Vertices m → Vertices n}
    (hg : Generator g) (budget : Finset (Fin 3))
    (f : Vertices 3 → Vertices m) (hf : GoodVector budget f) :
    GoodVector budget (g ∘ f) := by
  induction hg generalizing budget with
  | insert n b =>
    exact GoodVector.cons (Finset.empty_subset _) (good_const b) (by simpa using hf)
  | delete n =>
    obtain ⟨s, hs, _, htail⟩ := hf.split
    have hmono : ∀ {k : ℕ} {a c : Finset (Fin 3)} {q : Vertices 3 → Vertices k},
        a ⊆ c → GoodVector a q → GoodVector c q := by
      intro k a c q hac hq
      induction hq generalizing c with
      | empty => exact .empty c
      | cons hsub hhead _ ih =>
        exact .cons (hsub.trans hac) hhead (ih (Finset.sdiff_subset_sdiff_left _ hac))
    exact hmono Finset.sdiff_subset htail
  | meet n =>
    exact good_merge hf (· && ·) false (by decide) (by decide) (by decide) (by decide)
  | join n =>
    exact good_merge hf (· || ·) true (by decide) (by decide) (by decide) (by decide)
  | shift hg ih =>
    obtain ⟨s, hs, hhead, htail⟩ := hf.split
    exact GoodVector.cons hs hhead (ih _ _ htail)

theorem box_not_majority (f : BoxMap 3 1) :
    ¬ ∀ x : Vertices 3, f x 0 =
      ((x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)) := by
  have good : ∀ {n : ℕ} {g : Vertices 3 → Vertices n}, IsBoxMap 3 g →
      GoodVector Finset.univ g := by
    intro n g hg
    induction hg with
    | id => exact good_projections id (fun _ _ h => h) (by simp)
    | push _ hgen ih => exact good_after_generator hgen _ _ ih
  obtain ⟨_, _, hhead, _⟩ := (good f.property).split
  intro h
  exact hhead.2 (funext h)

theorem BoxMap.extFun {m n : ℕ} {f g : BoxMap m n}
    (h : ∀ x i, f x i = g x i) : f = g := by
  apply Subtype.ext
  funext x i
  exact h x i

theorem BoxMap.apply_comp {l m n : ℕ} (f : BoxMap m n) (g : BoxMap l m)
    (x : Vertices l) : f.comp g x = f (g x) := rfl

theorem BoxMap.assoc {k l m n : ℕ} (f : BoxMap m n) (g : BoxMap l m)
    (h : BoxMap k l) : (f.comp g).comp h = f.comp (g.comp h) :=
  BoxMap.extFun fun _ _ => rfl

def zeroVertex : Vertices 0 := Fin.elim0

def vertexMap : ∀ {n : ℕ}, Vertices n → BoxMap 0 n
  | 0, _ => BoxMap.identity 0
  | n + 1, x =>
    BoxMap.comp (⟨_, .push .id (.insert n (x 0))⟩ : BoxMap n (n + 1)) (vertexMap (Fin.tail x))

theorem vertexMap_value {n : ℕ} (x : Vertices n) : vertexMap x zeroVertex = x := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    change Fin.cons (x 0) (vertexMap (Fin.tail x) zeroVertex) = x
    rw [ih, Fin.cons_self_tail]

theorem restrict_to_vertex {k : ℕ} (f : BoxMap k 1) (x : Vertices k) :
    f.comp (vertexMap x) = BoxMap.point (f x 0) := by
  refine BoxMap.extFun fun y i => ?_
  have hy : y = zeroVertex := by funext j; exact j.elim0
  subst y
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [BoxMap.apply_comp, vertexMap_value]
  change (f x) 0 = prepend (f x 0) zeroVertex 0
  simp [prepend]

private theorem and_mono_bool : ∀ a b c d : Bool, a ≤ c → b ≤ d → (a && b) ≤ (c && d) := by
  decide

private theorem or_mono_bool : ∀ a b c d : Bool, a ≤ c → b ≤ d → (a || b) ≤ (c || d) := by
  decide

theorem generator_monotone {m n : ℕ} {f : Vertices m → Vertices n}
    (hf : Generator f) : Monotone f := by
  induction hf with
  | insert n b =>
    intro a c hac i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using hac i
  | delete n =>
    exact fun a c hac i => hac i.succ
  | meet n =>
    intro a c hac i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact and_mono_bool _ _ _ _ (hac 0) (hac 1)
    | succ i => simpa [Fin.tail] using hac i.succ.succ
  | join n =>
    intro a c hac i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact or_mono_bool _ _ _ _ (hac 0) (hac 1)
    | succ i => simpa [Fin.tail] using hac i.succ.succ
  | shift h ih =>
    intro a c hac i
    cases i using Fin.cases with
    | zero => simpa using hac 0
    | succ i =>
      simp only [Fin.cons_succ]
      exact ih (fun j => hac j.succ) i

theorem box_word_mono {m n : ℕ} {f : Vertices m → Vertices n} (hf : IsBoxMap m f) : Monotone f := by
  induction hf with
  | id => exact monotone_id
  | push _ h ih => exact (generator_monotone h).comp ih

theorem box_mono {m n : ℕ} (f : BoxMap m n) : Monotone (f : Vertices m → Vertices n) :=
  box_word_mono f.property

def single (b : Bool) : Vertices 1 := fun _ => b

theorem single_self (x : Vertices 1) : single (x 0) = x := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

def vertexValue (H : ProductCylinderMap 1) (x t : Bool) : Bool :=
  H.app 0 (BoxMap.point x) (BoxMap.point t) zeroVertex 0

theorem vertexValue_spec (H : ProductCylinderMap 1) {k : ℕ}
    (f g : BoxMap k 1) (x : Vertices k) :
    H.app k f g x 0 = vertexValue H (f x 0) (g x 0) := by
  have eqn := H.naturality f g (vertexMap x)
  have e := congrArg (fun z : BoxMap 0 1 => z zeroVertex 0) eqn
  change H.app k f g (vertexMap x zeroVertex) 0 =
    H.app 0 (f.comp (vertexMap x)) (g.comp (vertexMap x)) zeroVertex 0 at e
  rw [vertexMap_value, restrict_to_vertex, restrict_to_vertex] at e
  exact e

theorem vertexValue_mono_time (H : ProductCylinderMap 1) (x : Bool) :
    vertexValue H x false ≤ vertexValue H x true := by
  let f := (BoxMap.point x).comp (BoxMap.toPoint 1)
  let g := BoxMap.identity 1
  have e₀ := vertexValue_spec H f g (single false)
  have e₁ := vertexValue_spec H f g (single true)
  change H.app 1 f g (single false) 0 = vertexValue H (f (single false) 0) false at e₀
  change H.app 1 f g (single true) 0 = vertexValue H (f (single true) 0) true at e₁
  have fs (b : Bool) : f (single b) 0 = x := by
    change prepend x (BoxMap.toPoint 1 (single b)) 0 = x
    simp [prepend]
  rw [fs] at e₀ e₁
  rw [← e₀, ← e₁]
  exact box_mono (H.app 1 f g) (fun _ => show false ≤ true from by decide) 0

theorem vertex_endpoint (t : Bool) (f : BoxMap 1 1) (H : ProductCylinderMap 1)
    (hf : ∀ (k : ℕ) (u : BoxMap k 1),
      H.app k u ((BoxMap.point t).comp (BoxMap.toPoint k)) = f.comp u) (x : Bool) :
    vertexValue H x t = f (single x) 0 := by
  have hb : (BoxMap.point t).comp (BoxMap.toPoint 0) = BoxMap.point t :=
    BoxMap.extFun fun _ _ => rfl
  have e := hf 0 (BoxMap.point x)
  rw [hb] at e
  have hx : BoxMap.point x zeroVertex = single x := by
    rw [← single_self (BoxMap.point x zeroVertex)]
    change single (prepend x zeroVertex 0) = single x
    simp [prepend]
  have e' := congrArg (fun z : BoxMap 0 1 => z zeroVertex 0) e
  change vertexValue H x t = f (BoxMap.point x zeroVertex) 0 at e'
  rwa [hx] at e'

def mergeJoin : BoxMap 2 1 := ⟨_, .push .id (.join 0)⟩
def mergeMeet : BoxMap 2 1 := ⟨_, .push .id (.meet 0)⟩
def deleteFirst : BoxMap 3 2 := ⟨_, .push .id (.delete 2)⟩
def mergeLastJoin : BoxMap 3 2 := ⟨_, .push .id (.shift (.join 0))⟩
def mergeLastMeet : BoxMap 3 2 := ⟨_, .push .id (.shift (.meet 0))⟩

theorem cannot_join (H : ProductCylinderMap 1)
    (h : ∀ x t, vertexValue H x t = (x || t)) : False := by
  let p := mergeMeet.comp mergeLastJoin
  let q := mergeMeet.comp deleteFirst
  apply box_not_majority (H.app 3 p q)
  intro x
  rw [vertexValue_spec, h]
  change ((x 0 && (x 1 || x 2)) || (x 1 && x 2)) = _
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

theorem cannot_meet (H : ProductCylinderMap 1)
    (h : ∀ x t, vertexValue H x t = (x && t)) : False := by
  let p := mergeJoin.comp mergeLastMeet
  let q := mergeJoin.comp deleteFirst
  apply box_not_majority (H.app 3 p q)
  intro x
  rw [vertexValue_spec, h]
  change ((x 0 || (x 1 && x 2)) && (x 1 || x 2)) = _
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

theorem isolated_direct {f g : BoxMap 1 1} (h : ProductHomotopy f g) :
    f = BoxMap.identity 1 ↔ g = BoxMap.identity 1 := by
  obtain ⟨H, h₀, h₁⟩ := h
  have e₀ := vertex_endpoint false f H h₀
  have e₁ := vertex_endpoint true g H h₁
  constructor
  · intro hf
    subst f
    have hL (b : Bool) : vertexValue H b false = b := e₀ b
    have hR : vertexValue H true true = true := by
      have h := vertexValue_mono_time H true
      rw [hL] at h
      cases e : vertexValue H true true
      · exact ((by decide : ¬ true ≤ false) (by simpa only [e] using h)).elim
      · rfl
    cases e : vertexValue H false true
    · refine BoxMap.extFun fun x i => ?_
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [← single_self x]
      change g (single (x 0)) 0 = x 0
      rw [← e₁]
      cases x 0
      · exact e
      · exact hR
    · exact False.elim (cannot_join H (fun b t => by
        cases t
        · simpa using hL b
        · cases b
          · exact e
          · exact hR))
  · intro hg
    subst g
    have hR (b : Bool) : vertexValue H b true = b := e₁ b
    have hL : vertexValue H false false = false := by
      have h := vertexValue_mono_time H false
      rw [hR] at h
      cases e : vertexValue H false false
      · rfl
      · exact ((by decide : ¬ true ≤ false) (by simpa only [e] using h)).elim
    cases e : vertexValue H true false
    · exact False.elim (cannot_meet H (fun b t => by
        cases t
        · cases b
          · exact hL
          · exact e
        · simpa using hR b))
    · refine BoxMap.extFun fun x i => ?_
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [← single_self x]
      change f (single (x 0)) 0 = x 0
      rw [← e₀]
      cases x 0
      · exact hL
      · exact e

theorem isolated_zigzag {f g : BoxMap 1 1} (h : Relation.EqvGen (@ProductHomotopy 1) f g) :
    f = BoxMap.identity 1 ↔ g = BoxMap.identity 1 := by
  induction h with
  | rel a b hab => exact isolated_direct hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₀ ih₁ => exact ih₀.trans ih₁

def restrict {m n : ℕ} (i : BoxMap m n) (r : BoxMap n m) (f : BoxMap n n) :
    BoxMap m m := (r.comp f).comp i

theorem restrict_direct {m n : ℕ} (i : BoxMap m n) (r : BoxMap n m)
    {f g : BoxMap n n} (h : ProductHomotopy f g) :
    ProductHomotopy (restrict i r f) (restrict i r g) := by
  obtain ⟨H, h₀, h₁⟩ := h
  refine ⟨⟨fun k u v => r.comp (H.app k (i.comp u) v), ?_⟩, ?_, ?_⟩
  · intro k l f g u
    rw [BoxMap.assoc, H.naturality, BoxMap.assoc]
  · intro k u
    change r.comp (H.app k (i.comp u) ((BoxMap.point false).comp (BoxMap.toPoint k))) = _
    rw [h₀, restrict, BoxMap.assoc, BoxMap.assoc]
  · intro k u
    change r.comp (H.app k (i.comp u) ((BoxMap.point true).comp (BoxMap.toPoint k))) = _
    rw [h₁, restrict, BoxMap.assoc, BoxMap.assoc]

theorem restrict_zigzag {m n : ℕ} (i : BoxMap m n) (r : BoxMap n m)
    {f g : BoxMap n n} (h : Relation.EqvGen (@ProductHomotopy n) f g) :
    Relation.EqvGen (@ProductHomotopy m) (restrict i r f) (restrict i r g) := by
  induction h with
  | rel a b hab => exact .rel _ _ (restrict_direct i r hab)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₀ ih₁ => exact .trans _ _ _ ih₀ ih₁

def keepFirst : (n : ℕ) → BoxMap (n + 1) 1
  | 0 => BoxMap.identity 1
  | n + 1 =>
    (keepFirst n).comp ⟨_, .push .id (.shift (.delete n))⟩

def extendFirst : (n : ℕ) → BoxMap 1 (n + 1)
  | 0 => BoxMap.identity 1
  | n + 1 =>
    BoxMap.comp (⟨_, .push .id (.shift (.insert n false))⟩ : BoxMap (n + 1) (n + 2)) (extendFirst n)

theorem keepFirst_value (n : ℕ) (x : Vertices (n + 1)) : keepFirst n x 0 = x 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change keepFirst n (prepend (x 0) (Fin.tail (Fin.tail x))) 0 = x 0
    rw [ih]
    simp [prepend]

theorem extendFirst_value (n : ℕ) (x : Vertices 1) : extendFirst n x 0 = x 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change prepend (extendFirst n x 0) (prepend false (Fin.tail (extendFirst n x))) 0 = x 0
    simpa [prepend] using ih

theorem positive_not_contractible (n : ℕ) : ¬ ProductContractible (n + 1) := by
  rintro ⟨p, h⟩
  let i := extendFirst n
  let r := keepFirst n
  have eq : restrict i r (BoxMap.identity (n + 1)) = BoxMap.identity 1 := by
    refine BoxMap.extFun fun x j => ?_
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change keepFirst n (extendFirst n x) 0 = x 0
    rw [keepFirst_value, extendFirst_value]
  have hh := restrict_zigzag i r h
  rw [eq] at hh
  have rid := (isolated_zigzag hh).mp rfl
  have k (b : Bool) : keepFirst n (p zeroVertex) 0 = b := by
    have h₁ := congrArg (fun z : BoxMap 1 1 => z (single b) 0) rid
    have he : BoxMap.toPoint (n + 1) (i (single b)) = zeroVertex := by
      funext j
      exact j.elim0
    change keepFirst n (p (BoxMap.toPoint (n + 1) (i (single b)))) 0 = b at h₁
    rwa [he] at h₁
  exact Bool.noConfusion ((k false).symm.trans (k true))

theorem solution : ∀ n : ℕ, ProductContractible n ↔ n = 0 := by
  intro n
  cases n with
  | zero =>
    refine ⟨fun _ => rfl, fun _ => ⟨BoxMap.identity 0, ?_⟩⟩
    have e : BoxMap.constant (BoxMap.identity 0) = BoxMap.identity 0 :=
      BoxMap.extFun fun _ i => i.elim0
    rw [e]
    exact .refl _
  | succ n =>
    exact ⟨fun h => (positive_not_contractible n h).elim, fun h => (Nat.noConfusion h)⟩


open CategoryTheory Opposite Limits

/-- Objects of the concrete box category. -/
structure Box where
  dimension : ℕ

instance : Category Box where
  Hom a b := BoxMap a.dimension b.dimension
  id a := BoxMap.identity a.dimension
  comp f g := BoxMap.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev representableCube (n : ℕ) : Boxᵒᵖ ⥤ Type := yoneda.obj ⟨n⟩

abbrev cubeArrow {m n : ℕ} (f : BoxMap m n) : Box.mk m ⟶ Box.mk n := f

abbrev representedMap {m n : ℕ} (f : BoxMap m n) :
    representableCube m ⟶ representableCube n :=
  yoneda.map (cubeArrow f)

/-- Every morphism between the represented cubes comes from a cube map. -/
def representedMapEquiv (m n : ℕ) :
    (representableCube m ⟶ representableCube n) ≃ BoxMap m n :=
  yonedaEquiv (X := Box.mk m) (F := representableCube n)

theorem representedMapEquiv_map {m n : ℕ} (f : BoxMap m n) :
    representedMapEquiv m n (representedMap f) = f :=
  yonedaEquiv_yoneda_map (cubeArrow f)

private theorem typeMapExt {X Y : Type} {f g : X ⟶ Y}
    (h : ∀ x : X, f x = g x) : f = g :=
  TypeCat.homEquiv.injective (funext h)

private theorem typeMapCongr {X Y : Type} {f g : X ⟶ Y} (h : f = g) (x : X) :
    f x = g x := congrArg (fun j : X ⟶ Y => j x) h

private theorem presheaf_ext {F G : Boxᵒᵖ ⥤ Type} {α β : F ⟶ G}
    (h : ∀ a (x : F.obj a), α.app a x = β.app a x) : α = β :=
  NatTrans.ext (funext fun a => ConcreteCategory.hom_ext _ _ (h a))

private theorem maps_to_zero {m : ℕ} (f g : BoxMap m 0) : f = g := by
  apply Subtype.ext
  funext x i
  exact i.elim0

private def presheafToZero (F : Boxᵒᵖ ⥤ Type) : F ⟶ representableCube 0 where
  app a := ↾fun _ => BoxMap.toPoint (unop a).dimension
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ (fun _ => maps_to_zero _ _)

/-- The zero cube represents the terminal presheaf. -/
def zeroCubeTerminal : IsTerminal (representableCube 0) :=
  IsTerminal.ofUniqueHom presheafToZero fun _ _ =>
    presheaf_ext fun _ _ => maps_to_zero _ _

theorem representedMap_toPoint (n : ℕ) :
    representedMap (BoxMap.toPoint n) = zeroCubeTerminal.from (representableCube n) :=
  zeroCubeTerminal.hom_ext _ _

theorem representedMap_constant {n : ℕ} (p : BoxMap 0 n) :
    representedMap (BoxMap.constant p) =
      zeroCubeTerminal.from (representableCube n) ≫ representedMap p := by
  rw [← representedMap_toPoint]
  rfl

/-- The objectwise product of the representable cube and the interval. -/
def intervalProduct (n : ℕ) : Boxᵒᵖ ⥤ Type where
  obj a := BoxMap (unop a).dimension n × BoxMap (unop a).dimension 1
  map u := ↾fun fg => (fg.1.comp u.unop, fg.2.comp u.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def intervalProductLeft (n : ℕ) : intervalProduct n ⟶ representableCube n where
  app _ := ↾Prod.fst
  naturality _ _ _ := rfl

def intervalProductRight (n : ℕ) : intervalProduct n ⟶ representableCube 1 where
  app _ := ↾Prod.snd
  naturality _ _ _ := rfl

/-- The pointwise object used for the cylinder satisfies the categorical product
universal property in the presheaf category. -/
def intervalProductUniversal (n : ℕ) :
    IsLimit (BinaryFan.mk (intervalProductLeft n) (intervalProductRight n)) := by
  refine BinaryFan.isLimitMk (fun s => ?_) ?_ ?_ ?_
  · refine ⟨fun a => ↾fun q => (s.fst.app a q, s.snd.app a q), ?_⟩
    intro a b u
    refine typeMapExt fun q => Prod.ext ?_ ?_
    · exact typeMapCongr (s.fst.naturality u) q
    · exact typeMapCongr (s.snd.naturality u) q
  · intro s
    rfl
  · intro s
    rfl
  · intro s t h₀ h₁
    refine presheaf_ext fun a q => Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ a) q
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ a) q

def cylinderNatural {n : ℕ} (H : ProductCylinderMap n) :
    intervalProduct n ⟶ representableCube n where
  app a := ↾fun fg => H.app (unop a).dimension fg.1 fg.2
  naturality _ _ u := ConcreteCategory.hom_ext _ _ fun fg =>
    (H.naturality fg.1 fg.2 u.unop).symm

def naturalCylinder {n : ℕ} (H : intervalProduct n ⟶ representableCube n) :
    ProductCylinderMap n where
  app k f g := H.app (op (Box.mk k)) (f, g)
  naturality := by
    intro k l f g u
    have h := H.naturality (cubeArrow u).op
    exact (typeMapCongr (X := (intervalProduct n).obj (op (Box.mk k))) h (f, g)).symm

/-- The concrete helpers and the canonical natural transformations coincide. -/
def productCylinderEquiv (n : ℕ) :
    ProductCylinderMap n ≃ (intervalProduct n ⟶ representableCube n) where
  toFun := cylinderNatural
  invFun := naturalCylinder
  left_inv _ := rfl
  right_inv _ := rfl

/-- In the two endpoints, the interval factor is the corresponding constant point. -/
def cylinderEndpoint (n : ℕ) (t : Bool) : representableCube n ⟶ intervalProduct n where
  app a := ↾fun f => (f, (BoxMap.point t).comp (BoxMap.toPoint (unop a).dimension))
  naturality a b u := by
    apply typeMapExt
    intro f
    change (f.comp u.unop, (BoxMap.point t).comp (BoxMap.toPoint (unop b).dimension)) =
      (f.comp u.unop, ((BoxMap.point t).comp (BoxMap.toPoint (unop a).dimension)).comp u.unop)
    apply Prod.ext
    · rfl
    · change (BoxMap.point t).comp (BoxMap.toPoint (unop b).dimension) =
        ((BoxMap.point t).comp (BoxMap.toPoint (unop a).dimension)).comp u.unop
      rw [BoxMap.assoc]
      exact congrArg (fun p : BoxMap (unop b).dimension 0 => (BoxMap.point t).comp p)
        (maps_to_zero _ _)

/-- The two endpoint maps are paired from the identity and the corresponding
vertex map after the unique projection to the zero cube. -/
theorem cylinderEndpoint_projections (n : ℕ) (t : Bool) :
    cylinderEndpoint n t ≫ intervalProductLeft n = 𝟙 (representableCube n) ∧
      cylinderEndpoint n t ≫ intervalProductRight n =
        zeroCubeTerminal.from (representableCube n) ≫ representedMap (BoxMap.point t) := by
  refine ⟨rfl, ?_⟩
  rw [← representedMap_toPoint]
  refine presheaf_ext fun _ _ => ?_
  exact congrArg ((BoxMap.point t).comp) (maps_to_zero _ _)

theorem product_homotopy_iff_natural {n : ℕ} (f g : BoxMap n n) :
    ProductHomotopy f g ↔ ∃ H : intervalProduct n ⟶ representableCube n,
      cylinderEndpoint n false ≫ H = representedMap f ∧
      cylinderEndpoint n true ≫ H = representedMap g := by
  constructor
  · rintro ⟨H, h₀, h₁⟩
    refine ⟨cylinderNatural H, presheaf_ext ?_, presheaf_ext ?_⟩
    · exact fun a u => h₀ (unop a).dimension u
    · exact fun a u => h₁ (unop a).dimension u
  · rintro ⟨H, h₀, h₁⟩
    refine ⟨naturalCylinder H, ?_, ?_⟩
    · intro k u
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op (Box.mk k))) u
    · intro k u
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op (Box.mk k))) u

end OMA.S_mo_508342

theorem OMA.solution : type_of% @OMA.S_mo_508342.main :=
  OMA.S_mo_508342.solution
