import OMAStatements.S_mo_360848
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

open OMA.S_mo_360848

namespace OMA.Mo360848

noncomputable section

open scoped Classical

private abbrev Fiber {S I : Type*} (f : S → I) (i : I) := {s : S // f s = i}

private abbrev Over {S T I : Type*} (f : S → I) (g : T → I) :=
  {e : S ≃ T // ∀ s, g (e s) = f s}

/-- A vertex-preserving bijection is a family of bijections on vertex fibers. -/
private def overEquiv {S T I : Type*} (f : S → I) (g : T → I) :
    Over f g ≃ (∀ i, Fiber f i ≃ Fiber g i) where
  toFun e i := e.val.subtypeEquiv (fun s => by rw [e.property s])
  invFun e := ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro s
    rfl
  right_inv e := by
    funext i
    apply Equiv.ext
    intro s
    apply Subtype.ext
    rcases s with ⟨s, hs⟩
    change ((e (f s)) ⟨s, rfl⟩).val = (e i ⟨s, hs⟩).val
    subst i
    rfl

private theorem cardOver {S T I : Type*} [Fintype S] [Fintype T] [Fintype I]
    (f : S → I) (g : T → I) [Fintype (Over f g)]
    [∀ i, Fintype (Fiber f i)] [∀ i, Fintype (Fiber g i)]
    (h : ∀ i, Fintype.card (Fiber f i) = Fintype.card (Fiber g i)) :
    Fintype.card (Over f g) = ∏ i, (Fintype.card (Fiber f i)).factorial := by
  rw [Fintype.card_congr (overEquiv f g), Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => Fintype.card_equiv (Fintype.equivOfCardEq (h i))

private abbrev Arc {I J : Type*} (A : I → J → Bool) :=
  {a : I × J // A a.1 a.2 = true}

private abbrev source {I J : Type*} {A : I → J → Bool} (a : Arc A) := a.val.1

private abbrev target {I J : Type*} {A : I → J → Bool} (a : Arc A) := a.val.2

private def matrix {S I J : Type*} (f : S → I × J) (i : I) (j : J) : Bool :=
  decide (∃ s, f s = (i, j))

private theorem matrix_true {S I J : Type*} (f : S → I × J) (a : I × J) :
    matrix f a.1 a.2 = true ↔ ∃ s, f s = a := by
  simp [matrix]

private theorem matrix_eq {S I J : Type*} (A : I → J → Bool) (f : S → I × J)
    (h : ∀ a, A a.1 a.2 = true ↔ ∃ s, f s = a) : matrix f = A := by
  funext i j
  have hh := (matrix_true f (i, j)).trans (h (i, j)).symm
  change matrix f i j = true ↔ A i j = true at hh
  cases hm : matrix f i j <;> cases ha : A i j <;> simp_all

private def arcEquiv {S I J : Type*} {A : I → J → Bool} (f : S → I × J)
    (hf : Function.Injective f) (h : ∀ a, A a.1 a.2 = true ↔ ∃ s, f s = a) :
    S ≃ Arc A :=
  Equiv.ofBijective (fun s => ⟨f s, (h (f s)).2 ⟨s, rfl⟩⟩) ⟨
    fun _ _ he => hf (congrArg Subtype.val he),
    fun a => by
      obtain ⟨s, hs⟩ := (h a.val).1 a.property
      exact ⟨s, Subtype.ext hs⟩⟩

private theorem cardSource {I J : Type*} [Fintype I] [Fintype J] (A : I → J → Bool)
    (i : I) [Fintype (Fiber (source (A := A)) i)] :
    Fintype.card (Fiber (source (A := A)) i) =
      (Finset.univ.filter (fun j => A i j = true)).card := by
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  exact {
    toFun := fun a => ⟨a.val.val.2, (congrArg (fun u => A u a.val.val.2) a.property).symm.trans a.val.property⟩
    invFun := fun j => ⟨⟨(i, j.val), j.property⟩, rfl⟩
    left_inv := fun ⟨⟨⟨u, v⟩, _⟩, h⟩ => by cases h; rfl
    right_inv := fun _ => rfl }

private theorem cardTarget {I J : Type*} [Fintype I] [Fintype J] (A : I → J → Bool)
    (j : J) [Fintype (Fiber (target (A := A)) j)] :
    Fintype.card (Fiber (target (A := A)) j) =
      (Finset.univ.filter (fun i => A i j = true)).card := by
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  exact {
    toFun := fun a => ⟨a.val.val.1, (congrArg (fun u => A a.val.val.1 u) a.property).symm.trans a.val.property⟩
    invFun := fun i => ⟨⟨(i.val, j), i.property⟩, rfl⟩
    left_inv := fun ⟨⟨⟨u, v⟩, _⟩, h⟩ => by cases h; rfl
    right_inv := fun _ => rfl }

private theorem over_symm_map {S T I : Type*} {f : S → I} {g : T → I}
    (e : Over f g) (t : T) : f (e.val.symm t) = g t := by
  simpa only [Equiv.apply_symm_apply] using (e.property (e.val.symm t)).symm

private theorem cardOfOver {S T I : Type*} [Fintype S] [Fintype T]
    {f : S → I} {g : T → I} (e : Over f g) (i : I) [Fintype (Fiber f i)] [Fintype (Fiber g i)] :
    Fintype.card (Fiber f i) = Fintype.card (Fiber g i) :=
  Fintype.card_congr (overEquiv f g e i)

private abbrev BipGraph {I J : Type*} [Fintype I] [Fintype J] (d : I → ℕ) (e : J → ℕ) :=
  {A : I → J → Bool //
    (∀ i, (Finset.univ.filter (fun j => A i j = true)).card = d i) ∧
    (∀ j, (Finset.univ.filter (fun i => A i j = true)).card = e j)}

private def bipEnds {S I J : Type*} (v : S → I) (w : S → J) (p : Equiv.Perm S)
    (s : S) : I × J := (v s, w (p s))

private theorem bip_card (n r m : ℕ) (d : Fin n → ℕ) (e : Fin r → ℕ)
    (v : Fin m → Fin n) (w : Fin m → Fin r)
    (hv : ∀ i, (Finset.univ.filter (fun s => v s = i)).card = d i)
    (hw : ∀ j, (Finset.univ.filter (fun s => w s = j)).card = e j) :
    bipGood n r m v w = bipCount n r d e * (∏ i, (d i).factorial) *
      (∏ j, (e j).factorial) := by
  classical
  let Good := {p : Equiv.Perm (Fin m) // Function.Injective (bipEnds v w p)}
  have hgood : bipGood n r m v w = Fintype.card Good := by
    rw [bipGood, Fintype.card_subtype]
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i j hij
      by_contra hn
      exact h i j hn ⟨congrArg Prod.fst hij, congrArg Prod.snd hij⟩
    · intro h i j hn hij
      exact hn (h (Prod.ext hij.1 hij.2))
  have hd i : Fintype.card (Fiber v i) = d i := (Fintype.card_subtype _).trans (hv i)
  have he j : Fintype.card (Fiber w j) = e j := (Fintype.card_subtype _).trans (hw j)
  -- Each edge is assigned one left stub and one right stub, independently at each vertex.
  let W (A : BipGraph d e) := Over (source (A := A.val)) v × Over (target (A := A.val)) w
  let decode (a : Σ A, W A) : Equiv.Perm (Fin m) := a.2.1.val.symm.trans a.2.2.val
  have ends_decode (a : Σ A, W A) (s : Fin m) :
      bipEnds v w (decode a) s = (a.2.1.val.symm s).val := by
    exact Prod.ext (over_symm_map a.2.1 s).symm (a.2.2.property _)
  let D (a : Σ A, W A) : Good := ⟨decode a, fun s t h =>
    a.2.1.val.symm.injective (Subtype.ext ((ends_decode a s).symm.trans
      (h.trans (ends_decode a t))))⟩
  have graph_decode (a : Σ A, W A) : matrix (bipEnds v w (D a).val) = a.1.val := by
    apply matrix_eq
    intro z
    constructor
    · intro hz
      refine ⟨a.2.1.val ⟨z, hz⟩, ?_⟩
      simp only [D, ends_decode, Equiv.symm_apply_apply]
    · rintro ⟨s, rfl⟩
      rw [show (D a).val = decode a from rfl, ends_decode]
      exact (a.2.1.val.symm s).property
  have hD : Function.Bijective D := by
    constructor
    · rintro ⟨A, l, r⟩ ⟨B, l', r'⟩ h
      have hAB : A = B := Subtype.ext ((graph_decode ⟨A, l, r⟩).symm.trans
        ((congrArg (fun p : Good => matrix (bipEnds v w p.val)) h).trans
          (graph_decode ⟨B, l', r'⟩)))
      subst B
      have hl : l = l' := by
        apply Subtype.ext
        apply Equiv.symm_bijective.injective
        apply Equiv.ext
        intro s
        apply Subtype.ext
        exact (ends_decode ⟨A, l, r⟩ s).symm.trans
          ((congrArg (fun p : Good => bipEnds v w p.val s) h).trans
            (ends_decode ⟨A, l', r'⟩ s))
      subst l'
      have hr : r = r' := by
        apply Subtype.ext
        apply Equiv.ext
        intro a
        have hh := congrArg (fun p : Good => p.val (l.val a)) h
        simpa [D, decode] using hh
      subst r'
      rfl
    · intro p
      let f := bipEnds v w p.val
      let A := matrix f
      let k : Fin m ≃ Arc A := arcEquiv f p.property (matrix_true f)
      let l : Over (source (A := A)) v := ⟨k.symm, by
        intro a
        obtain ⟨s, rfl⟩ := k.surjective a
        simp only [Equiv.symm_apply_apply]
        rfl⟩
      let q : Over (target (A := A)) w := ⟨k.symm.trans p.val, by
        intro a
        obtain ⟨s, rfl⟩ := k.surjective a
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        rfl⟩
      let G : BipGraph d e := ⟨A, ⟨fun i => (cardSource A i).symm.trans
          ((cardOfOver l i).trans (hd i)), fun j => (cardTarget A j).symm.trans
          ((cardOfOver q j).trans (he j))⟩⟩
      refine ⟨⟨G, (l, q)⟩, ?_⟩
      apply Subtype.ext
      apply Equiv.ext
      intro s
      simp [D, decode, l, q]
  have hW (A : BipGraph d e) : Fintype.card (W A) =
      (∏ i, (d i).factorial) * (∏ j, (e j).factorial) := by
    have hs i := (cardSource A.val i).trans (A.property.1 i)
    have ht j := (cardTarget A.val j).trans (A.property.2 j)
    change Fintype.card (Over (source (A := A.val)) v × Over (target (A := A.val)) w) = _
    rw [Fintype.card_prod, cardOver _ _ (fun i => (hs i).trans (hd i).symm),
      cardOver _ _ (fun j => (ht j).trans (he j).symm)]
    simp only [hs, ht]
  rw [hgood, ← Fintype.card_congr (Equiv.ofBijective D hD), Fintype.card_sigma]
  have hc : Fintype.card (BipGraph d e) = bipCount n r d e := by
    rw [bipCount, Fintype.card_subtype]
  simp [hW, hc, Nat.mul_assoc]

private def flip {I : Type*} (x : I × Bool) : I × Bool := (x.1, !x.2)

private abbrev Layout (I E : Type*) :=
  {k : I × Bool ≃ E × Bool // ∀ i, (k (i, true)).1 = (k (i, false)).1}

private theorem layout_flip {I E : Type*} (k : Layout I E) (x : I × Bool) :
    k.val (flip x) = flip (k.val x) := by
  obtain ⟨i, b⟩ := x
  have hh : (k.val (i, true)).2 ≠ (k.val (i, false)).2 := by
    intro he
    have := congrArg Prod.snd (k.val.injective (Prod.ext (k.property i) he))
    cases this
  have h₁ := k.property i
  cases b <;> apply Prod.ext
  · exact h₁
  · change (k.val (i, true)).2 = !(k.val (i, false)).2
    cases ht : (k.val (i, true)).2 <;> cases hf : (k.val (i, false)).2 <;> simp_all
  · exact h₁.symm
  · change (k.val (i, false)).2 = !(k.val (i, true)).2
    cases ht : (k.val (i, true)).2 <;> cases hf : (k.val (i, false)).2 <;> simp_all

private def layoutOf {I E : Type*} (u : I ≃ E) (t : I → Equiv.Perm Bool) : Layout I E :=
  ⟨{ toFun := fun x => (u x.1, t x.1 x.2)
     invFun := fun y => (u.symm y.1, (t (u.symm y.1)).symm y.2)
     left_inv := fun x => by simp
     right_inv := fun y => by simp }, fun _ => rfl⟩

private theorem cardLayout {I E : Type*} [Fintype I] [Fintype E]
    [Fintype (Layout I E)] (h : Fintype.card I = Fintype.card E) :
    Fintype.card (Layout I E) = (Fintype.card I).factorial * 2 ^ Fintype.card I := by
  let f (z : (I ≃ E) × (I → Equiv.Perm Bool)) := layoutOf z.1 z.2
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨u, t⟩ ⟨u', t'⟩ he
      apply Prod.ext
      · exact Equiv.ext fun i => congrArg (fun k : Layout I E => (k.val (i, false)).1) he
      · funext i
        exact Equiv.ext fun b => congrArg (fun k : Layout I E => (k.val (i, b)).2) he
    · intro k
      let g (i : I) := (k.val (i, false)).1
      have hg i b : (k.val (i, b)).1 = g i := by
        cases b
        · rfl
        · exact k.property i
      let v (i : I) (b : Bool) := (k.val (i, b)).2
      have hv i : Function.Injective (v i) := by
        intro a b he
        exact congrArg Prod.snd (k.val.injective (Prod.ext ((hg i a).trans (hg i b).symm) he))
      let t (i : I) := Equiv.ofBijective (v i) ⟨hv i, Finite.injective_iff_surjective.mp (hv i)⟩
      have hu : Function.Bijective g := by
        constructor
        · intro i j he
          obtain ⟨a, ha⟩ := (t i).surjective false
          obtain ⟨b, hb⟩ := (t j).surjective false
          exact congrArg Prod.fst (k.val.injective (Prod.ext
            ((hg i a).trans (he.trans (hg j b).symm)) (ha.trans hb.symm)))
        · intro e
          obtain ⟨⟨i, b⟩, hh⟩ := k.val.surjective (e, false)
          exact ⟨i, (hg i b).symm.trans (congrArg Prod.fst hh)⟩
      refine ⟨⟨Equiv.ofBijective g hu, t⟩, ?_⟩
      apply Subtype.ext
      exact Equiv.ext fun ⟨i, b⟩ => Prod.ext (hg i b).symm rfl
  rw [← Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_prod,
    Fintype.card_equiv (Fintype.equivOfCardEq h), Fintype.card_pi, Fintype.card_perm]
  simp

private abbrev OrdGraph {I : Type*} [Fintype I] (d : I → ℕ) :=
  {A : I → I → Bool // (∀ i, A i i = false) ∧ (∀ i j, A i j = A j i) ∧
    (∀ i, (Finset.univ.filter (fun j => A i j = true)).card = d i)}

private abbrev Edge {I : Type*} [LT I] (A : I → I → Bool) :=
  {a : Arc A // source a < target a}

private def reverseArc {I : Type*} {A : I → I → Bool} (hs : ∀ i j, A i j = A j i)
    (a : Arc A) : Arc A := ⟨a.val.swap, (hs _ _).trans a.property⟩

private theorem reverseArc_reverseArc {I : Type*} {A : I → I → Bool}
    (hs : ∀ i j, A i j = A j i) (a : Arc A) :
    reverseArc hs (reverseArc hs a) = a := rfl

private theorem source_ne_target {I : Type*} {A : I → I → Bool}
    (hd : ∀ i, A i i = false) (a : Arc A) : source a ≠ target a := by
  intro h
  have ha := a.property
  change A (source a) (target a) = true at ha
  rw [h, hd] at ha
  cases ha

/-- Each undirected edge has a unique increasing orientation and its reverse. -/
private def splitArc {I : Type*} [LinearOrder I] {A : I → I → Bool}
    (hd : ∀ i, A i i = false) (hs : ∀ i j, A i j = A j i) :
    Arc A ≃ Edge A × Bool where
  toFun a := if h : source a < target a then (⟨a, h⟩, false)
    else (⟨reverseArc hs a, lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (source_ne_target hd a))⟩,
      true)
  invFun x := if x.2 then reverseArc hs x.1.val else x.1.val
  left_inv a := by
    by_cases h : source a < target a
    · simp [h]
    · simp [h, reverseArc_reverseArc]
  right_inv := by
    rintro ⟨⟨a, ha⟩, b⟩
    cases b
    · simp [ha]
    · have h : ¬ source (reverseArc hs a) < target (reverseArc hs a) :=
        not_lt_of_gt ha
      simp [h, reverseArc_reverseArc]

private theorem splitArc_symm_flip {I : Type*} [LinearOrder I] {A : I → I → Bool}
    (hd : ∀ i, A i i = false) (hs : ∀ i j, A i j = A j i) (x : Edge A × Bool) :
    (splitArc hd hs).symm (flip x) = reverseArc hs ((splitArc hd hs).symm x) := by
  obtain ⟨a, b⟩ := x
  cases b <;> simp [splitArc, flip, reverseArc_reverseArc]

private def ordEnds {I : Type*} {m : ℕ} (v : Stub m → I) (p : Equiv.Perm (Stub m))
    (s : Stub m) : I × I := (v (p s), v (p (flip s)))

private theorem ordEnds_flip {I : Type*} {m : ℕ} (v : Stub m → I) (p : Equiv.Perm (Stub m))
    (s : Stub m) : ordEnds v p (flip s) = (ordEnds v p s).swap := by
  rcases s with ⟨i, b⟩
  cases b <;> rfl

private theorem ordinarySimple_iff_injective {n m : ℕ} (v : Stub m → Fin n)
    (p : Equiv.Perm (Stub m)) :
    ordinarySimple n m v p ↔ Function.Injective (ordEnds v p) := by
  constructor
  · rintro ⟨hloop, hdup⟩ ⟨i, a⟩ ⟨j, b⟩ he
    by_cases h : i = j
    · subst j
      cases a <;> cases b
      · rfl
      · exact (hloop i (congrArg Prod.fst he)).elim
      · exact (hloop i (congrArg Prod.fst he).symm).elim
      · rfl
    · have hh := hdup i j h
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      cases a <;> cases b
      · exact (hh (Or.inl ⟨h₁, h₂⟩)).elim
      · exact (hh (Or.inr ⟨h₁, h₂⟩)).elim
      · exact (hh (Or.inr ⟨h₂, h₁⟩)).elim
      · exact (hh (Or.inl ⟨h₂, h₁⟩)).elim
  · intro hinj
    constructor
    · intro i h
      have := congrArg Prod.snd (hinj (Prod.ext h h.symm :
        ordEnds v p (i, false) = ordEnds v p (i, true)))
      cases this
    · intro i j hn h
      rcases h with h | h
      · exact hn (congrArg Prod.fst (hinj (Prod.ext h.1 h.2 :
          ordEnds v p (i, false) = ordEnds v p (j, false))))
      · exact hn (congrArg Prod.fst (hinj (Prod.ext h.1 h.2 :
          ordEnds v p (i, false) = ordEnds v p (j, true))))

private theorem ordinary_card (n m : ℕ) (d : Fin n → ℕ) (v : Stub m → Fin n)
    (hv : ∀ i, (Finset.univ.filter (fun s => v s = i)).card = d i) :
    ordinaryGood n m v = ordinaryCount n d * (∏ i, (d i).factorial) * 2 ^ m * m.factorial := by
  classical
  let Good := {p : Equiv.Perm (Stub m) // Function.Injective (ordEnds v p)}
  have hgood : ordinaryGood n m v = Fintype.card Good := by
    rw [ordinaryGood, Fintype.card_subtype]
    apply congrArg Finset.card
    ext p
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      ordinarySimple_iff_injective v p
  have hd i : Fintype.card (Fiber v i) = d i := (Fintype.card_subtype _).trans (hv i)
  -- Assign stubs to the incidences at each vertex, then order and orient the edges.
  let W (A : OrdGraph d) := Over (source (A := A.val)) v × Layout (Fin m) (Edge A.val)
  let split (A : OrdGraph d) := splitArc A.property.1 A.property.2.1
  let arcs (a : Σ A, W A) : Stub m ≃ Arc a.1.val := a.2.2.val.trans (split a.1).symm
  let decode (a : Σ A, W A) : Equiv.Perm (Stub m) := (arcs a).trans a.2.1.val
  have ends_decode (a : Σ A, W A) (s : Stub m) :
      ordEnds v (decode a) s = (arcs a s).val := by
    apply Prod.ext
    · exact a.2.1.property _
    · change v (a.2.1.val (arcs a (flip s))) = target (arcs a s)
      rw [a.2.1.property]
      change source ((split a.1).symm (a.2.2.val (flip s))) = target (arcs a s)
      rw [layout_flip, splitArc_symm_flip]
      rfl
  let D (a : Σ A, W A) : Good := ⟨decode a, fun s t h =>
    (arcs a).injective (Subtype.ext ((ends_decode a s).symm.trans
      (h.trans (ends_decode a t))))⟩
  have graph_decode (a : Σ A, W A) : matrix (ordEnds v (D a).val) = a.1.val := by
    apply matrix_eq
    intro z
    constructor
    · intro hz
      refine ⟨(arcs a).symm ⟨z, hz⟩, ?_⟩
      simp only [D, ends_decode, Equiv.apply_symm_apply]
    · rintro ⟨s, rfl⟩
      rw [show (D a).val = decode a from rfl, ends_decode]
      exact (arcs a s).property
  have hD : Function.Bijective D := by
    constructor
    · rintro ⟨A, l, k⟩ ⟨B, l', k'⟩ h
      have hAB : A = B := Subtype.ext ((graph_decode ⟨A, l, k⟩).symm.trans
        ((congrArg (fun p : Good => matrix (ordEnds v p.val)) h).trans
          (graph_decode ⟨B, l', k'⟩)))
      subst B
      have ha (s : Stub m) : arcs ⟨A, l, k⟩ s = arcs ⟨A, l', k'⟩ s := by
        apply Subtype.ext
        exact (ends_decode ⟨A, l, k⟩ s).symm.trans
          ((congrArg (fun p : Good => ordEnds v p.val s) h).trans
            (ends_decode ⟨A, l', k'⟩ s))
      have hk : k = k' := by
        apply Subtype.ext
        apply Equiv.ext
        intro s
        exact (split A).symm.injective (ha s)
      subst k'
      have hl : l = l' := by
        apply Subtype.ext
        apply Equiv.ext
        intro a
        obtain ⟨s, hs⟩ := (arcs ⟨A, l, k⟩).surjective a
        have hh := congrArg (fun p : Good => p.val s) h
        change l.val (arcs ⟨A, l, k⟩ s) = l'.val (arcs ⟨A, l, k⟩ s) at hh
        simpa only [hs] using hh
      subst l'
      rfl
    · intro p
      let f := ordEnds v p.val
      let A := matrix f
      let k : Stub m ≃ Arc A := arcEquiv f p.property (matrix_true f)
      have hdA : ∀ i, A i i = false := by
        intro i
        cases hh : A i i
        · rfl
        · obtain ⟨s, hs⟩ := (matrix_true f (i, i)).1 hh
          have h := p.property ((ordEnds_flip v p.val s).trans
            ((congrArg Prod.swap hs).trans hs.symm))
          have h' := congrArg Prod.snd h
          rcases s with ⟨j, b⟩
          cases b <;> cases h'
      have hsA : ∀ i j, A i j = A j i := by
        intro i j
        have hh (i j : Fin n) : A i j = true → A j i = true := by
          intro h
          obtain ⟨s, hs⟩ := (matrix_true f (i, j)).1 h
          exact (matrix_true f (j, i)).2 ⟨flip s,
            (ordEnds_flip v p.val s).trans (congrArg Prod.swap hs)⟩
        cases hi : A i j <;> cases hj : A j i
        · rfl
        · have := (hh j i hj).symm.trans hi
          cases this
        · have := (hh i j hi).symm.trans hj
          cases this
        · rfl
      let l : Over (source (A := A)) v := ⟨k.symm.trans p.val, by
        intro a
        obtain ⟨s, rfl⟩ := k.surjective a
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        rfl⟩
      let G : OrdGraph d := ⟨A, hdA, hsA, fun i => (cardSource A i).symm.trans
        ((cardOfOver l i).trans (hd i))⟩
      let u : Layout (Fin m) (Edge A) := ⟨k.trans (split G), by
        intro i
        have hh : k (i, true) = reverseArc hsA (k (i, false)) := by
          apply Subtype.ext
          exact ordEnds_flip v p.val (i, false)
        have hflip := splitArc_symm_flip hdA hsA (split G (k (i, false)))
        change (split G).symm (flip (split G (k (i, false)))) =
          reverseArc hsA ((split G).symm (split G (k (i, false)))) at hflip
        have hswap : split G (k (i, true)) = flip (split G (k (i, false))) := by
          apply (split G).symm.injective
          simpa only [Equiv.symm_apply_apply, hh] using hflip.symm
        have hkey := congrArg Prod.fst hswap
        exact hkey⟩
      refine ⟨⟨G, (l, u)⟩, ?_⟩
      apply Subtype.ext
      apply Equiv.ext
      intro s
      simp [D, decode, arcs, l, u]
  let (A : OrdGraph d) : Fintype (W A) := by
    dsimp [W]
    infer_instance
  have hW (A : OrdGraph d) : Fintype.card (W A) =
      (∏ i, (d i).factorial) * (2 ^ m * m.factorial) := by
    have hs i := (cardSource A.val i).trans (A.property.2.2 i)
    have hFiber i := (hs i).trans (hd i).symm
    let l : Arc A.val ≃ Stub m :=
      Equiv.ofFiberEquiv (fun i => Fintype.equivOfCardEq (hFiber i))
    have hc := Fintype.card_congr ((split A).symm.trans l)
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hc
    have hEdge : Fintype.card (Fin m) = Fintype.card (Edge A.val) := by
      rw [Fintype.card_fin]
      omega
    change Fintype.card (Over (source (A := A.val)) v × Layout (Fin m) (Edge A.val)) = _
    rw [Fintype.card_prod, cardOver _ _ hFiber, cardLayout hEdge, Fintype.card_fin,
      Nat.mul_comm m.factorial]
    simp only [hs]
  have hc : Fintype.card (OrdGraph d) = ordinaryCount n d := by
    rw [ordinaryCount, Fintype.card_subtype]
  rw [hgood, ← Fintype.card_congr (Equiv.ofBijective D hD), Fintype.card_sigma]
  simp [hW, hc, Nat.mul_assoc]

end

end OMA.Mo360848

theorem OMA.solution : type_of% @OMA.S_mo_360848.main := by
  exact ⟨OMA.Mo360848.ordinary_card, OMA.Mo360848.bip_card⟩
