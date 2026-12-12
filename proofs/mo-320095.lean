import OMAStatements.S_mo_320095
import Mathlib

-- Problem: mo-320095
-- Upstream: https://mathoverflow.net/questions/320095
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_320095

open OMA.S_mo_320095

variable {H : Type 1} {A X Y : Type}

private def members (s : Sets H) (z : H) : Set H :=
  {w | ∃ (I : Type) (f : I → H), s.collect I f = z ∧ w ∈ Set.range f}

private theorem members_collect (s : Sets H) (I : Type) (f : I → H) :
    members s (s.collect I f) = Set.range f := by
  ext w
  constructor
  · rintro ⟨J, g, hg, hw⟩
    rwa [← (s.ext g f).1 hg]
  · intro hw
    exact ⟨I, f, rfl, hw⟩

private theorem members_two (s : Sets H) (x y : H) :
    members s (two s x y) = {x, y} := by
  unfold two
  rw [members_collect]
  ext w
  change (∃ b : Bool, (if b then x else y) = w) ↔ _
  constructor
  · rintro ⟨b, rfl⟩
    cases b <;> simp
  · intro hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩

private theorem pair_inj (s : Sets H) {x y u v : H}
    (h : pair s x y = pair s u v) : x = u ∧ y = v := by
  have two_eq {a b c d : H} (hh : two s a b = two s c d) :
      (a = c ∨ a = d) ∧ (b = c ∨ b = d) ∧
        (c = a ∨ c = b) ∧ (d = a ∨ d = b) := by
    have hs : ({a, b} : Set H) = {c, d} := by
      simpa only [members_two] using congrArg (members s) hh
    have ha : a ∈ ({c, d} : Set H) := by rw [← hs]; simp
    have hb : b ∈ ({c, d} : Set H) := by rw [← hs]; simp
    have hc : c ∈ ({a, b} : Set H) := by rw [hs]; simp
    have hd : d ∈ ({a, b} : Set H) := by rw [hs]; simp
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using And.intro ha ⟨hb, hc, hd⟩
  have hx : x = u := by
    rcases (two_eq h).1 with h₁ | h₂
    · exact (two_eq h₁).1.elim id id
    · exact ((two_eq h₂).2.2.1.elim id id).symm
  subst u
  refine ⟨rfl, ?_⟩
  rcases (two_eq h).2.1 with h₁ | h₂
  · have hy : y = x := (two_eq h₁).2.1.elim id id
    rcases (two_eq h).2.2.2 with h₃ | h₃
    · exact hy.trans ((two_eq h₃).2.1.elim id id).symm
    · rcases (two_eq h₃).2.1 with hv | hv
      · exact hy.trans hv.symm
      · exact hv.symm
  · rcases (two_eq h₂).2.1 with hy | hy
    · rcases (two_eq h₂).2.2.2 with hv | hv
      · exact hy.trans hv.symm
      · exact hv.symm
    · exact hy

private def Encodes (s : Sets H) (label : A → H) (c : X → Set (A × X))
    (f : X → H) : Prop :=
  ∀ x, f x = encode s label f (c x)

private def exprTwo (x y : Expr X H) : Expr X H :=
  .node Bool (fun b => if b then x else y)

private theorem encodes_unique (s : Sets H) (hs : AFA s) (label : A → H)
    (c : X → Set (A × X)) : ∃! f, Encodes s label c f := by
  let t (x : X) : Expr X H := .node ↥(c x) fun i =>
    let a : Expr X H := .param (label i.val.1)
    let v : Expr X H := .var i.val.2
    exprTwo (exprTwo a a) (exprTwo a v)
  have he (f : X → H) (x : X) : eval s f (t x) = encode s label f (c x) := by
    have htwo (p q : Expr X H) :
        eval s f (exprTwo p q) = two s (eval s f p) (eval s f q) := by
      unfold exprTwo two
      rw [eval]
      congr
      funext b
      cases b <;> rfl
    simp [t, eval, htwo, encode, pair]
  simpa only [Encodes, he] using hs X t (fun x => ⟨↥(c x), _, rfl⟩)

private noncomputable def decoration (s : Sets H) (hs : AFA s) (label : A → H)
    (c : X → Set (A × X)) : X → H :=
  (encodes_unique s hs label c).exists.choose

private theorem decoration_spec (s : Sets H) (hs : AFA s) (label : A → H)
    (c : X → Set (A × X)) : Encodes s label c (decoration s hs label c) :=
  (encodes_unique s hs label c).exists.choose_spec

private theorem decoration_unique (s : Sets H) (hs : AFA s) (label : A → H)
    (c : X → Set (A × X)) {f g : X → H}
    (hf : Encodes s label c f) (hg : Encodes s label c g) : f = g := by
  obtain ⟨k, _, hk⟩ := encodes_unique s hs label c
  exact (hk f hf).trans (hk g hg).symm

private theorem mem_push {b : Set (A × X)} {f : X → Y} {a : A} {y : Y} :
    (a, y) ∈ push f b ↔ ∃ x, (a, x) ∈ b ∧ f x = y := by
  constructor
  · rintro ⟨⟨a', x⟩, hx, h⟩
    cases h
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(a, x), hx, rfl⟩

private theorem encode_push (s : Sets H) (label : A → H) (e : Y → H)
    (f : X → Y) (b : Set (A × X)) :
    encode s label e (push f b) = encode s label (e ∘ f) b := by
  apply (s.ext _ _).2
  ext w
  constructor
  · rintro ⟨⟨⟨a, y⟩, hy⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_push.mp hy
    exact ⟨⟨(a, x), hx⟩, rfl⟩
  · rintro ⟨⟨⟨a, x⟩, hx⟩, rfl⟩
    exact ⟨⟨(a, f x), mem_push.mpr ⟨x, hx, rfl⟩⟩, rfl⟩

private theorem encodes_comp (s : Sets H) (label : A → H)
    {c : X → Set (A × X)} {d : Y → Set (A × Y)}
    {f : X → Y} {e : Y → H} (hf : Hom c d f) (he : Encodes s label d e) :
    Encodes s label c (e ∘ f) := by
  intro x
  change e (f x) = _
  rw [he (f x), hf x, encode_push]

private theorem members_encode (s : Sets H) (label : A → H) (e : X → H)
    (b : Set (A × X)) (w : H) :
    w ∈ members s (encode s label e b) ↔
      ∃ (a : A) (x : X), (a, x) ∈ b ∧ pair s (label a) (e x) = w := by
  unfold encode
  rw [members_collect]
  constructor
  · rintro ⟨⟨⟨a, x⟩, hx⟩, rfl⟩
    exact ⟨a, x, hx, rfl⟩
  · rintro ⟨a, x, hx, rfl⟩
    exact ⟨⟨(a, x), hx⟩, rfl⟩

private theorem mem_members_encode (s : Sets H) {label : A → H}
    (hl : Function.Injective label) {e : X → H} (he : Function.Injective e)
    (b : Set (A × X)) (a : A) (x : X) :
    pair s (label a) (e x) ∈ members s (encode s label e b) ↔ (a, x) ∈ b := by
  rw [members_encode]
  constructor
  · rintro ⟨a', x', h, hh⟩
    obtain ⟨ha, hx⟩ := pair_inj s hh
    rwa [hl ha, he hx] at h
  · exact fun h => ⟨a, x, h, rfl⟩

private theorem hom_decoration (s : Sets H) (hs : AFA s) (label : A → H)
    {c : X → Set (A × X)} {d : Y → Set (A × Y)}
    {f : X → Y} (hf : Hom c d f) :
    decoration s hs label c = decoration s hs label d ∘ f :=
  decoration_unique s hs label c (decoration_spec s hs label c)
    (encodes_comp s label hf (decoration_spec s hs label d))

private theorem bounded_push {κ : Cardinal} {b : Set (A × X)}
    (hb : Cardinal.mk ↥b < κ) (f : X → Y) : Cardinal.mk ↥(push f b) < κ :=
  lt_of_le_of_lt Cardinal.mk_image_le hb

-- The projections of a bisimulation preserve all labelled moves.
private theorem matching_decoration (s : Sets H) (hs : AFA s) (label : A → H)
    {c : X → Set (A × X)} {d : Y → Set (A × Y)} {R : X → Y → Prop}
    (hR : Matches c d R) {x : X} {y : Y} (hxy : R x y) :
    decoration s hs label c x = decoration s hs label d y := by
  let Z := {p : X × Y // R p.1 p.2}
  let l (p : Z) := p.val.1
  let r (p : Z) := p.val.2
  let b (p : Z) : Set (A × Z) := {q | (q.1, l q.2) ∈ c (l p) ∧ (q.1, r q.2) ∈ d (r p)}
  have hl : Hom b c l := by
    intro p
    ext ⟨a, u⟩
    rw [mem_push]
    constructor
    · intro hu
      obtain ⟨v, hv, huv⟩ := (hR _ _ p.property a).1 u hu
      exact ⟨⟨(u, v), huv⟩, ⟨hu, hv⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact hq.1
  have hr : Hom b d r := by
    intro p
    ext ⟨a, v⟩
    rw [mem_push]
    constructor
    · intro hv
      obtain ⟨u, hu, huv⟩ := (hR _ _ p.property a).2 v hv
      exact ⟨⟨(u, v), huv⟩, ⟨hu, hv⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact hq.2
  exact (congrFun (hom_decoration s hs label hl) ⟨(x, y), hxy⟩).symm.trans
    (congrFun (hom_decoration s hs label hr) ⟨(x, y), hxy⟩)

-- Index the moves at each state and use lists of indices to unfold the game.
private theorem list_cover {κ : Cardinal} {c : X → Set (A × X)} (hc : Bounded κ c)
    (x : X) :
    ∃ (d : List κ.out → Set (A × List κ.out)) (f : List κ.out → X),
      Bounded κ d ∧ Hom d c f ∧ f [] = x := by
  classical
  have hj (u : X) : Nonempty (↥(c u) ↪ κ.out) := by
    apply (Cardinal.le_def _ _).mp
    rw [Cardinal.mk_out]
    exact (hc u).le
  let j (u : X) : ↥(c u) ↪ κ.out := (hj u).some
  let next (u : X) (k : κ.out) : X :=
    if h : ∃ i, j u i = k then h.choose.val.2 else u
  have hnext (u : X) (i : ↥(c u)) : next u (j u i) = i.val.2 := by
    have hex : ∃ q, j u q = j u i := ⟨i, rfl⟩
    change (if h : ∃ q, j u q = j u i then h.choose.val.2 else u) = i.val.2
    rw [dif_pos hex, (j u).injective hex.choose_spec]
  let f : List κ.out → X := List.rec x fun k _ u => next u k
  let d (l : List κ.out) : Set (A × List κ.out) :=
    Set.range (fun i : ↥(c (f l)) => (i.val.1, j (f l) i :: l))
  refine ⟨d, f, fun l => lt_of_le_of_lt Cardinal.mk_range_le (hc (f l)), ?_, rfl⟩
  have hstep (l : List κ.out) (i : ↥(c (f l))) :
      f (j (f l) i :: l) = i.val.2 := hnext (f l) i
  intro l
  ext ⟨a, v⟩
  rw [mem_push]
  constructor
  · intro hv
    let i : ↥(c (f l)) := ⟨(a, v), hv⟩
    exact ⟨j (f l) i :: l, ⟨i, rfl⟩, hstep l i⟩
  · rintro ⟨w, ⟨⟨⟨a', u⟩, hu⟩, h⟩, hw⟩
    cases h
    rw [hstep] at hw
    exact hw ▸ hu

private def Codes (A : Type) (κ : Cardinal) :=
  {c : List κ.out → Set (A × List κ.out) // Bounded κ c} × List κ.out

private noncomputable def codeValue (s : Sets H) (hs : AFA s) (label : A → H)
    (κ : Cardinal) (p : Codes A κ) : H :=
  decoration s hs label p.1.val p.2

-- Quotient the fixed small space of pointed games by equality of their decorations.
private theorem small_carrier (s : Sets H) (hs : AFA s) (label : A → H) (κ : Cardinal) :
    ∃ (G : Type) (e : G → H), Function.Injective e ∧
      (∀ g, ∃ (X : Type) (c : X → Set (A × X)) (x : X),
        Bounded κ c ∧ e g = decoration s hs label c x) ∧
      (∀ (X : Type) (c : X → Set (A × X)), Bounded κ c →
        ∀ x, decoration s hs label c x ∈ Set.range e) := by
  let v := codeValue s hs label κ
  let G := Quotient (Setoid.ker v)
  let e : G → H := Quotient.lift v (fun _ _ h => h)
  refine ⟨G, e, ?_, ?_, ?_⟩
  · intro g g' h
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective g
    obtain ⟨p', rfl⟩ := Quotient.mk_surjective g'
    exact Quotient.sound h
  · intro g
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective g
    exact ⟨List κ.out, p.1.val, p.2, p.1.property, rfl⟩
  · intro X c hc x
    obtain ⟨d, f, hd, hf, hfx⟩ := list_cover hc x
    refine ⟨Quotient.mk _ (⟨d, hd⟩, []), ?_⟩
    change decoration s hs label d [] = decoration s hs label c x
    simpa only [Function.comp_apply, hfx] using congrFun (hom_decoration s hs label hf) []

-- Recover the labelled transitions by reading the members of the decorated set.
private def recovered (s : Sets H) (label : A → H) (e : Y → H) (y : Y) :
    Set (A × Y) :=
  {p | pair s (label p.1) (e p.2) ∈ members s (e y)}

private theorem hom_recovered (s : Sets H) {label : A → H}
    (hl : Function.Injective label) {e : Y → H} (he : Function.Injective e)
    {c : X → Set (A × X)} {f : X → Y}
    (hf : Encodes s label c (e ∘ f)) : Hom c (recovered s label e) f := by
  intro x
  ext ⟨a, y⟩
  have hx : e (f x) = encode s label e (push f (c x)) :=
    (hf x).trans (encode_push s label e f (c x)).symm
  change pair s (label a) (e y) ∈ members s (e (f x)) ↔ _
  rw [hx, mem_members_encode s hl he]

private def addRoot (d : Y → Set (A × Y)) (b : Set (A × Y)) :
    Option Y → Set (A × Option Y)
  | none => push some b
  | some y => push some (d y)

private theorem addRoot_hom (d : Y → Set (A × Y)) (b : Set (A × Y)) :
    Hom d (addRoot d b) some := fun _ => rfl

private theorem addRoot_bounded {κ : Cardinal} {d : Y → Set (A × Y)} (hd : Bounded κ d)
    {b : Set (A × Y)} (hb : Cardinal.mk ↥b < κ) : Bounded κ (addRoot d b) := by
  rintro (_ | y)
  · exact bounded_push hb some
  · exact bounded_push (hd y) some

private theorem reachable_game {κ : Cardinal} {d : Y → Set (A × Y)} (hd : Bounded κ d)
    (g : Y) :
    ∃ (X : Type) (c : X → Set (A × X)) (x : X) (f : X → Y),
      Bounded κ c ∧ Hom c d f ∧ f x = g ∧ Function.Injective f ∧ AccessibleFrom c x := by
  let r (u v : Y) := ∃ a : A, (a, v) ∈ d u
  let S := {v : Y // Relation.ReflTransGen r g v}
  let c (u : S) : Set (A × S) := {p | (p.1, p.2.val) ∈ d u.val}
  have hc : Bounded κ c := by
    intro u
    let j (p : ↥(c u)) : ↥(d u.val) := ⟨(p.val.1, p.val.2.val), p.property⟩
    refine lt_of_le_of_lt (Cardinal.mk_le_of_injective (f := j) ?_) (hd u.val)
    rintro ⟨⟨a, ⟨v, hv⟩⟩, ha⟩ ⟨⟨b, ⟨w, hw⟩⟩, hb⟩ h
    have hab : (a, v) = (b, w) := congrArg Subtype.val h
    cases hab
    rfl
  have hh : Hom c d (Subtype.val : S → Y) := by
    intro u
    ext ⟨a, v⟩
    rw [mem_push]
    constructor
    · intro hv
      exact ⟨⟨v, u.property.tail ⟨a, hv⟩⟩, hv, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact hw
  refine ⟨S, c, ⟨g, Relation.ReflTransGen.refl⟩, Subtype.val, hc, hh, rfl, Subtype.val_injective, ?_⟩
  intro T hg hT v
  have hv (w : Y) (hw : Relation.ReflTransGen r g w) : (⟨w, hw⟩ : S) ∈ T := by
    induction hw with
    | refl => exact hg
    | @tail u w hu huw ih =>
      obtain ⟨a, ha⟩ := huw
      exact hT ⟨u, hu⟩ ih a ⟨w, hu.tail ⟨a, ha⟩⟩ ha
  exact hv v.val v.property

private theorem build : type_of% @OMA.S_mo_320095.main := by
  intro H s hs A label hl κ
  obtain ⟨G, e, hei, hrep, hcovered⟩ := small_carrier s hs label κ
  let d := recovered s label e
  have cover (X : Type) (c : X → Set (A × X)) (hc : Bounded κ c) :
      ∃ f : X → G, Hom c d f ∧ e ∘ f = decoration s hs label c := by
    choose f hf using hcovered X c hc
    have heq : e ∘ f = decoration s hs label c := funext hf
    refine ⟨f, hom_recovered s hl hei ?_, heq⟩
    rw [heq]
    exact decoration_spec s hs label c
  have hpoint (g : G) : ∃ (X : Type) (c : X → Set (A × X)) (x : X) (f : X → G),
      Bounded κ c ∧ Hom c d f ∧ Encodes s label c (e ∘ f) ∧ f x = g := by
    obtain ⟨X, c, x, hc, hx⟩ := hrep g
    obtain ⟨f, hf, heq⟩ := cover X c hc
    refine ⟨X, c, x, f, hc, hf, ?_, hei ((congrFun heq x).trans hx.symm)⟩
    rw [heq]
    exact decoration_spec s hs label c
  have hd : Bounded κ d := by
    intro g
    obtain ⟨X, c, x, f, hc, hf, _, hfx⟩ := hpoint g
    rw [← hfx, hf x]
    exact bounded_push (hc x) f
  have he : Encodes s label d e := by
    intro g
    obtain ⟨X, c, x, f, _, hf, hx, hfx⟩ := hpoint g
    rw [← hfx, hf x, encode_push]
    exact hx x
  -- Adjoin a root with moves b. Its other states retain their decorations by uniqueness.
  have honto (b : Set (A × G)) (hb : Cardinal.mk ↥b < κ) : ∃ g, d g = b := by
    obtain ⟨f, hf, _⟩ := cover (Option G) (addRoot d b) (addRoot_bounded hd hb)
    have henc : Encodes s label (addRoot d b) (e ∘ f) := encodes_comp s label hf he
    have hc : Encodes s label d ((e ∘ f) ∘ some) :=
      encodes_comp s label (addRoot_hom d b) henc
    have hcomp : Hom d d (f ∘ some) := hom_recovered s hl hei (f := f ∘ some) hc
    have hfix (g : G) : f (some g) = g := by
      apply hei
      exact congrFun (decoration_unique s hs label d (encodes_comp s label hcomp he) he) g
    refine ⟨f none, ?_⟩
    rw [hf none]
    change push f (push some b) = b
    ext ⟨a, g⟩
    simp [mem_push, hfix]
  have hdec (X : Type) (c : X → Set (A × X)) (f : X → G) (hf : Hom c d f) :
      e ∘ f = decoration s hs label c :=
    decoration_unique s hs label c (encodes_comp s label hf he) (decoration_spec s hs label c)
  have hmatch (X Y : Type) (c : X → Set (A × X)) (c' : Y → Set (A × Y))
      (f : X → G) (h : Y → G) (hf : Hom c d f) (hh : Hom c' d h)
      (x : X) (y : Y) :
      f x = h y ↔ ∃ R, Matches c c' R ∧ R x y := by
    constructor
    · intro hxy
      refine ⟨fun u v => f u = h v, ?_, hxy⟩
      intro u v huv a
      change f u = h v at huv
      have hpush : push f (c u) = push h (c' v) := by rw [← hf u, ← hh v, huv]
      constructor
      · intro w hw
        have hmem : (a, f w) ∈ push h (c' v) := by
          rw [← hpush]
          exact mem_push.mpr ⟨w, hw, rfl⟩
        obtain ⟨z, hz, heq⟩ := mem_push.mp hmem
        exact ⟨z, hz, heq.symm⟩
      · intro z hz
        have hmem : (a, h z) ∈ push f (c u) := by
          rw [hpush]
          exact mem_push.mpr ⟨z, hz, rfl⟩
        exact mem_push.mp hmem
    · rintro ⟨R, hR, hxy⟩
      apply hei
      change (e ∘ f) x = (e ∘ h) y
      rw [hdec X c f hf, hdec Y c' h hh]
      exact matching_decoration s hs label hR hxy
  refine ⟨G, e, d, hei, hd, he, ?_, ?_, ?_, ?_, hmatch⟩
  · intro b hb
    obtain ⟨g, hg⟩ := honto b hb
    refine ⟨g, hg, ?_⟩
    intro k hk
    apply hei
    rw [he k, he g, hk, hg]
  · intro X c hc
    obtain ⟨f, hf, hfe⟩ := cover X c hc
    refine ⟨f, hf, ?_⟩
    intro k hk
    funext x
    exact hei (congrFun ((hdec X c k hk).trans hfe.symm) x)
  · ext z
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨d g, hd g, (he g).symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨g, hg⟩ := honto b hb
      exact ⟨g, (he g).trans (congrArg (encode s label e) hg)⟩
  · intro g
    obtain ⟨X, c, x, f, hc, hf, hx, hi, ha⟩ := reachable_game hd g
    refine ⟨X, c, x, f, hc, hf, hx, ha, ?_⟩
    intro R hR u v huv
    have heq := (hmatch X X c c f f hf hf u v).2 ⟨R, hR, huv⟩
    exact hi heq

end OMA.Aux_mo_320095

theorem OMA.solution : type_of% @OMA.S_mo_320095.main := by
  exact OMA.Aux_mo_320095.build
