import OMAStatements.S_mo_320095

namespace OMA.S_mo_320095
noncomputable section
variable {H : Type 1} {A X Y Z : Type} {κ : Cardinal}
variable {s : Sets H} {l : A → H}

private lemma twoEq (s : Sets H) (x y u v : H) :
    two s x y = two s u v ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  unfold two
  rw [s.ext, Set.ext_iff]
  simp only [Set.mem_range, Bool.exists_bool, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h
    have a := h x
    have b := h y
    have c := h u
    have d := h v
    grind
  · grind

private lemma pairInj {x y u v : H} (h : pair s x y = pair s u v) :
    x = u ∧ y = v := by
  unfold pair at h
  simp only [twoEq] at h
  grind

private def fork (x y : Expr X H) : Expr X H :=
  .node Bool (fun b => if b then x else y)

private lemma evalFork (s : Sets H) (f : X → H) (x y : Expr X H) :
    eval s f (fork x y) = two s (eval s f x) (eval s f y) := by
  simp only [fork, eval, two]
  congr 1
  funext b
  cases b <;> rfl

private def Sol (s : Sets H) (l : A → H) (c : X → Set (A × X)) (f : X → H) :=
  ∀ x, f x = encode s l f (c x)

private lemma solves (ha : AFA s) (l : A → H) (c : X → Set (A × X)) :
    ∃! f, Sol s l c f := by
  let children (x : X) (i : ↥(c x)) : Expr X H :=
    let a : Expr X H := .param (l i.val.1)
    fork (fork a a) (fork a (.var i.val.2))
  let t : X → Expr X H := fun x => .node ↥(c x) (children x)
  have guarded (x : X) : ∃ (I : Type) (u : I → Expr X H), t x = Expr.node I u :=
    ⟨↥(c x), children x, rfl⟩
  simpa only [t, children, eval, evalFork, Sol, encode, pair] using ha X t guarded

private lemma encEq (hl : Function.Injective l) {e : X → H}
    (he : Function.Injective e) {b b' : Set (A × X)}
    (h : encode s l e b = encode s l e b') : b = b' := by
  have sub : ∀ p q : Set (A × X), encode s l e p = encode s l e q → p ⊆ q := by
    intro p q hp x hx
    unfold encode at hp
    have hr := (s.ext _ _).mp hp
    have hm := Set.mem_range_self (f := fun i : ↥p => pair s (l i.val.1) (e i.val.2)) ⟨x,hx⟩
    rw [hr] at hm
    obtain ⟨j,hj⟩ := hm
    have hh := pairInj hj
    have eq : j.val = x := Prod.ext (hl hh.1) (he hh.2)
    exact eq ▸ j.property
  exact Set.Subset.antisymm (sub _ _ h) (sub _ _ h.symm)

private lemma encPush (s : Sets H) (l : A → H) (e : Y → H)
    (f : X → Y) (b : Set (A × X)) :
    encode s l e (push f b) = encode s l (e ∘ f) b := by
  apply (s.ext _ _).mpr
  ext z
  constructor
  · rintro ⟨⟨_,p,hp,rfl⟩,rfl⟩
    exact ⟨⟨p,hp⟩,rfl⟩
  · rintro ⟨⟨p,hp⟩,rfl⟩
    exact ⟨⟨_,Set.mem_image_of_mem _ hp⟩,rfl⟩

private lemma pullSol {c : X → Set (A × X)} {d : Y → Set (A × Y)}
    {e : Y → H} {f : X → Y} (he : Sol s l d e) (hf : Hom c d f) :
    Sol s l c (e ∘ f) := by
  intro x
  exact (he (f x)).trans (by rw [hf x, encPush])

private lemma pushComp (g : Y → Z) (f : X → Y) (b : Set (A × X)) :
    push g (push f b) = push (g ∘ f) b := by
  unfold push
  rw [Set.image_image]
  rfl

private lemma smallPush (f : X → Y) {b : Set (A × X)} (h : Cardinal.mk ↥b < κ) :
    Cardinal.mk ↥(push f b) < κ := lt_of_le_of_lt Cardinal.mk_image_le h

/-- Each node records a small set of labelled child indices. -/
private abbrev Tree (A : Type) (κ : Cardinal) :=
  List κ.out → {b : Set (A × κ.out) // Cardinal.mk ↥b < κ}

private def branch (t : Tree A κ) (i : κ.out) : Tree A κ := fun w => t (i :: w)

private def step (t : Tree A κ) := push (branch t) (t []).val

private lemma unfoldTree {c : X → Set (A × X)} (hc : Bounded κ c) :
    ∃ f : X → Tree A κ, Hom c step f := by
  classical
  have hi (x : X) : Nonempty (↥(c x) ↪ κ.out) := by
    rw [← Cardinal.le_def, Cardinal.mk_out]
    exact (hc x).le
  let i := fun x => Classical.choice (hi x)
  let next (x : X) (k : κ.out) : X :=
    if h : ∃ p, i x p = k then h.choose.val.2 else x
  have back (x : X) (p : ↥(c x)) : next x (i x p) = p.val.2 := by
    have h : ∃ q, i x q = i x p := ⟨p,rfl⟩
    simp only [next, dif_pos h, (i x).injective h.choose_spec]
  let line (x : X) (p : ↥(c x)) := (p.val.1, i x p)
  let row (x : X) : {b : Set (A × κ.out) // Cardinal.mk ↥b < κ} :=
    ⟨Set.range (line x), lt_of_le_of_lt Cardinal.mk_range_le (hc x)⟩
  let f : X → Tree A κ := fun x w => row (w.foldl next x)
  refine ⟨f, fun x => ?_⟩
  change push (fun k => f (next x k)) (Set.range (line x)) = push f (c x)
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    refine ⟨p.val,p.property,?_⟩
    simp [line, back]
    rfl
  · rintro _ ⟨p,hp,rfl⟩
    refine ⟨line x ⟨p,hp⟩,⟨_,rfl⟩,?_⟩
    simp [line, back]
    rfl

private lemma classify (ha : AFA s) (l : A → H) (κ : Cardinal) :
    ∃ (G : Type) (e : G → H) (d : G → Set (A × G)),
      Function.Injective e ∧ Bounded κ d ∧ Sol s l d e ∧
      ∀ (X : Type) (c : X → Set (A × X)), Bounded κ c →
        ∃ f : X → G, Sol s l c (e ∘ f) := by
  classical
  obtain ⟨v,hv,_⟩ := solves ha l (step (A := A) (κ := κ))
  let pick : ↥(Set.range v) → Tree A κ := fun z => z.property.choose
  let r (t : Tree A κ) := pick ⟨v t,t,rfl⟩
  have rep (t : Tree A κ) : v (r t) = v t := by
    exact (show v t ∈ Set.range v from ⟨t,rfl⟩).choose_spec
  let G := ↥(Set.range r)
  let q : Tree A κ → G := fun t => ⟨r t,t,rfl⟩
  let e : G → H := fun g => v g.val
  let d : G → Set (A × G) := fun g => push q (step g.val)
  refine ⟨G,e,d,?_,?_,?_,?_⟩
  · rintro ⟨_,t,rfl⟩ ⟨_,u,rfl⟩ h
    change v (r t) = v (r u) at h
    rw [rep,rep] at h
    apply Subtype.ext
    exact congrArg pick (Subtype.ext h)
  · intro g
    exact smallPush q (smallPush (branch g.val) (g.val []).property)
  · intro g
    unfold d
    rw [encPush, show e ∘ q = v from funext rep]
    exact hv g.val
  · intro X c hc
    obtain ⟨f,hf⟩ := unfoldTree hc
    refine ⟨q ∘ f,?_⟩
    rw [← Function.comp_assoc, show e ∘ q = v from funext rep]
    exact pullSol hv hf


variable {G : Type} {d : G → Set (A × G)} {e : G → H}

private lemma finality (ha : AFA s) (hl : Function.Injective l)
    (he : Function.Injective e) (hd : Sol s l d e)
    (all : ∀ (X : Type) (c : X → Set (A × X)), Bounded κ c →
      ∃ f : X → G, Sol s l c (e ∘ f))
    (X : Type) (c : X → Set (A × X)) (hc : Bounded κ c) : ∃! f, Hom c d f := by
  obtain ⟨f,hf⟩ := all X c hc
  refine ⟨f,fun x => ?_,?_⟩
  · apply encEq (s := s) hl he
    rw [encPush, ← hd (f x)]
    exact hf x
  · intro g hg
    have eq := (solves ha l c).unique (pullSol hd hg) hf
    exact funext fun x => he (congrFun eq x)

/-- Apply finality to the coalgebra obtained by applying the functor once. -/
private lemma onto (bd : Bounded κ d)
    (fin : ∀ (X : Type) (c : X → Set (A × X)), Bounded κ c → ∃! f, Hom c d f)
    (b : Set (A × G)) (hb : Cardinal.mk ↥b < κ) : ∃! g, d g = b := by
  let F := {b : Set (A × G) // Cardinal.mk ↥b < κ}
  let out : G → F := fun g => ⟨d g,bd g⟩
  let c : F → Set (A × F) := fun p => push out p.val
  obtain ⟨i,hi,_⟩ := fin F c (fun p => smallPush out p.property)
  have inv : i ∘ out = id := by
    apply (fin G d bd).unique
    · intro g
      exact (hi (out g)).trans (pushComp i out (d g))
    · intro g
      change d g = Prod.map id (id : G → G) '' d g
      exact (Set.image_id _).symm
  refine ⟨i ⟨b,hb⟩,?_,?_⟩
  · apply (hi ⟨b,hb⟩).trans
    rw [show c ⟨b,hb⟩ = push out b from rfl, pushComp, inv]
    exact Set.image_id _
  · intro g hg
    exact (congrFun inv g).symm.trans (congrArg i (Subtype.ext hg))

private lemma bisim (ha : AFA s) (he : Function.Injective e) (hd : Sol s l d e)
    (X Y : Type) (c : X → Set (A × X)) (c' : Y → Set (A × Y))
    (f : X → G) (h : Y → G) (hf : Hom c d f) (hh : Hom c' d h)
    (x : X) (y : Y) : f x = h y ↔ ∃ R, Matches c c' R ∧ R x y := by
  constructor
  · intro eq
    refine ⟨fun u v => f u = h v,?_,eq⟩
    intro u v huv a
    have same := (hf u).symm.trans ((congrArg d huv).trans (hh v))
    constructor
    · intro w hw
      have mem : (a,f w) ∈ push h (c' v) := same ▸
        (show (a,f w) ∈ push f (c u) from ⟨(a,w),hw,rfl⟩)
      obtain ⟨⟨b,z⟩,hz,eq'⟩ := mem
      obtain ⟨rfl,ez⟩ := Prod.mk.inj (show (b,h z) = (a,f w) from eq')
      exact ⟨z,hz,ez.symm⟩
    · intro z hz
      have mem : (a,h z) ∈ push f (c u) := same.symm ▸
        (show (a,h z) ∈ push h (c' v) from ⟨(a,z),hz,rfl⟩)
      obtain ⟨⟨b,w⟩,hw,eq'⟩ := mem
      obtain ⟨rfl,ew⟩ := Prod.mk.inj (show (b,f w) = (a,h z) from eq')
      exact ⟨w,hw,ew⟩
  · rintro ⟨R,m,r⟩
    let P := {p : X × Y // R p.1 p.2}
    let u : P → X := fun p => p.val.1
    let v : P → Y := fun p => p.val.2
    let t : P → Set (A × P) := fun p =>
      {q | (q.1,u q.2) ∈ c (u p) ∧ (q.1,v q.2) ∈ c' (v p)}
    have hu : Hom t c u := by
      intro p
      apply Set.Subset.antisymm
      · rintro ⟨a,w⟩ hw
        obtain ⟨z,hz,rel⟩ := (m _ _ p.property a).1 w hw
        exact ⟨(a,⟨(w,z),rel⟩),⟨hw,hz⟩,rfl⟩
      · rintro _ ⟨q,hq,rfl⟩
        exact hq.1
    have hv : Hom t c' v := by
      intro p
      apply Set.Subset.antisymm
      · rintro ⟨a,z⟩ hz
        obtain ⟨w,hw,rel⟩ := (m _ _ p.property a).2 z hz
        exact ⟨(a,⟨(w,z),rel⟩),⟨hw,hz⟩,rfl⟩
      · rintro _ ⟨q,hq,rfl⟩
        exact hq.2
    have eq := (solves ha l t).unique (pullSol (pullSol hd hf) hu)
      (pullSol (pullSol hd hh) hv)
    exact he (congrFun eq ⟨(x,y),r⟩)


/-- Restrict the final graph to the nodes reachable from a given root. -/
private lemma minimalGraph (ha : AFA s) (he : Function.Injective e) (hd : Sol s l d e)
    (bd : Bounded κ d) (g : G) :
    ∃ (X : Type) (c : X → Set (A × X)) (x : X) (f : X → G),
      Bounded κ c ∧ Hom c d f ∧ f x = g ∧ Minimal c x := by
  let R : Set G := {v | ∀ S : Set G, g ∈ S →
    (∀ u ∈ S, ∀ a w, (a,w) ∈ d u → w ∈ S) → v ∈ S}
  have root : g ∈ R := fun _ h _ => h
  have closed (u : ↥R) (p : ↥(d u.val)) : p.val.2 ∈ R :=
    fun S hg hs => hs u.val (u.property S hg hs) p.val.1 p.val.2 p.property
  let edge (u : ↥R) (p : ↥(d u.val)) : A × ↥R := (p.val.1,⟨p.val.2,closed u p⟩)
  let c : ↥R → Set (A × ↥R) := fun u => Set.range (edge u)
  have hom : Hom c d Subtype.val := by
    intro u
    apply Set.Subset.antisymm
    · intro p hp
      exact ⟨edge u ⟨p,hp⟩,⟨_,rfl⟩,rfl⟩
    · rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
      exact p.property
  refine ⟨↥R,c,⟨g,root⟩,Subtype.val,fun u =>
    lt_of_le_of_lt Cardinal.mk_range_le (bd u.val),hom,rfl,?_,?_⟩
  · intro S hg hs v
    have sub : v.val ∈ Subtype.val '' S := by
      apply v.property (Subtype.val '' S) ⟨⟨g,root⟩,hg,rfl⟩
      rintro _ ⟨u,hu,rfl⟩ a w hw
      rw [hom u] at hw
      obtain ⟨⟨b,z⟩,hz,hbz⟩ := hw
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (b,z.val) = (a,w) from hbz)
      exact ⟨z,hs u hu b z hz,rfl⟩
    obtain ⟨w,hw,eq⟩ := sub
    exact (Subtype.ext eq : w = v) ▸ hw
  · intro B m u v h
    exact Subtype.ext ((bisim ha he hd _ _ c c _ _ hom hom u v).mpr ⟨B,m,h⟩)

end
end OMA.S_mo_320095

open OMA.S_mo_320095

theorem OMA.solution : type_of% @OMA.S_mo_320095.main := by
  intro H s ha A l hl κ
  obtain ⟨G,e,d,he,bd,hd,all⟩ := classify ha l κ
  have fin := finality ha hl he hd all
  have bij := onto bd fin
  refine ⟨G,e,d,he,bd,hd,bij,fin,?_,minimalGraph ha he hd bd,bisim ha he hd⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨g,rfl⟩
    exact ⟨d g,bd g,(hd g).symm⟩
  · rintro _ ⟨b,hb,rfl⟩
    obtain ⟨g,rfl,_⟩ := bij b hb
    exact ⟨g,hd g⟩
