import OMAStatements.S_mo_320095
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_320095

namespace OMA.X320095

section
variable {H : Type 1} (s : Sets H)

def memb (w z : H) : Prop :=
  ∃ (I : Type) (f : I → H), z = s.collect I f ∧ w ∈ Set.range f

lemma memb_collect {w : H} {I : Type} {f : I → H} :
    memb s w (s.collect I f) ↔ w ∈ Set.range f := by
  constructor
  · rintro ⟨J, g, h, hw⟩
    rw [(s.ext f g).1 h]; exact hw
  · intro hw; exact ⟨I, f, rfl, hw⟩

lemma two_eq_iff {x y x' y' : H} :
    two s x y = two s x' y' ↔ ((x = x' ∧ y = y') ∨ (x = y' ∧ y = x')) := by
  unfold two
  rw [s.ext]
  constructor
  · intro h
    have key : ∀ z, (z = x ∨ z = y) ↔ (z = x' ∨ z = y') := by
      intro z
      have := congrArg (fun S => z ∈ S) h
      simp only [Set.mem_range, Bool.exists_bool, Bool.false_eq_true, if_false, if_true,
        eq_iff_iff] at this
      constructor
      · intro hz
        rcases hz with hz | hz
        · rcases this.1 (Or.inr hz.symm) with h1 | h1 <;> [exact Or.inr h1.symm; exact Or.inl h1.symm]
        · rcases this.1 (Or.inl hz.symm) with h1 | h1 <;> [exact Or.inr h1.symm; exact Or.inl h1.symm]
      · intro hz
        rcases hz with hz | hz
        · rcases this.2 (Or.inr hz.symm) with h1 | h1 <;> [exact Or.inr h1.symm; exact Or.inl h1.symm]
        · rcases this.2 (Or.inl hz.symm) with h1 | h1 <;> [exact Or.inr h1.symm; exact Or.inl h1.symm]
    have k1 := (key x).1 (Or.inl rfl)
    have k2 := (key y).1 (Or.inr rfl)
    have k3 := (key x').2 (Or.inl rfl)
    have k4 := (key y').2 (Or.inr rfl)
    rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> subst k1 k2 <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · ext z; simp only [Set.mem_range, Bool.exists_bool]; simp; tauto

lemma pair_inj {x y x' y' : H} (h : pair s x y = pair s x' y') : x = x' ∧ y = y' := by
  unfold pair at h
  rcases (two_eq_iff s).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hx : x = x' := by
      rcases (two_eq_iff s).1 h1 with ⟨a, _⟩ | ⟨a, _⟩ <;> exact a
    subst hx
    rcases (two_eq_iff s).1 h2 with ⟨_, b⟩ | ⟨a, b⟩
    · exact ⟨rfl, b⟩
    · exact ⟨rfl, b.trans a⟩
  · rcases (two_eq_iff s).1 h1 with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases (two_eq_iff s).1 h2 with ⟨c, d⟩ | ⟨c, d⟩ <;>
    exact ⟨by simp_all, by simp_all⟩

end
section
variable {H : Type 1} (s : Sets H) {A : Type} (label : A → H)

def twoE {X : Type} (p q : Expr X H) : Expr X H := Expr.node Bool (fun b => if b then p else q)

def pairE {X : Type} (p q : Expr X H) : Expr X H := twoE (twoE p p) (twoE p q)

lemma eval_twoE {X : Type} (f : X → H) (p q : Expr X H) :
    eval s f (twoE p q) = two s (eval s f p) (eval s f q) := by
  rw [twoE, eval, two]
  congr 1
  funext b
  cases b <;> rfl

lemma eval_pairE {X : Type} (f : X → H) (p q : Expr X H) :
    eval s f (pairE p q) = pair s (eval s f p) (eval s f q) := by
  rw [pairE, eval_twoE, eval_twoE, eval_twoE, pair]

def sys {X : Type} (c : X → Set (A × X)) : X → Expr X H := fun x =>
  Expr.node ↥(c x) (fun i => pairE (Expr.param (label i.val.1)) (Expr.var i.val.2))

lemma eval_sys {X : Type} (c : X → Set (A × X)) (f : X → H) (x : X) :
    eval s f (sys label c x) = encode s label f (c x) := by
  rw [sys, eval, encode]
  congr 1
  funext i
  rw [eval_pairE, eval, eval]

lemma sys_guard {X : Type} (c : X → Set (A × X)) :
    ∀ x, ∃ (I : Type) (children : I → Expr X H), sys label c x = Expr.node I children :=
  fun _ => ⟨_, _, rfl⟩

variable {s}

noncomputable def sol (hA : AFA s) {X : Type} (c : X → Set (A × X)) : X → H :=
  Classical.choose (hA X (sys label c) (sys_guard label c))

lemma sol_spec (hA : AFA s) {X : Type} (c : X → Set (A × X)) (x : X) :
    sol label hA c x = encode s label (sol label hA c) (c x) := by
  rw [← eval_sys]
  exact (Classical.choose_spec (hA X (sys label c) (sys_guard label c))).1 x

lemma sol_unique (hA : AFA s) {X : Type} (c : X → Set (A × X)) (f : X → H)
    (hf : ∀ x, f x = encode s label f (c x)) : f = sol label hA c := by
  apply (Classical.choose_spec (hA X (sys label c) (sys_guard label c))).2
  intro x
  rw [eval_sys]; exact hf x

lemma encode_range {X : Type} (f : X → H) (b : Set (A × X)) (z : H) :
    z ∈ Set.range (fun i : ↥b => pair s (label i.val.1) (f i.val.2)) ↔
      ∃ p ∈ b, pair s (label p.1) (f p.2) = z := by
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i.val, i.2, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩

lemma encode_eq_iff {X Y : Type} (f : X → H) (b : Set (A × X)) (g : Y → H) (b' : Set (A × Y)) :
    encode s label f b = encode s label g b' ↔
      ∀ z, (∃ p ∈ b, pair s (label p.1) (f p.2) = z) ↔ (∃ p ∈ b', pair s (label p.1) (g p.2) = z) := by
  rw [encode, encode, s.ext, Set.ext_iff]
  simp only [encode_range]

lemma sol_eq_iff (hA : AFA s) (hl : Function.Injective label) {X Y : Type}
    (c : X → Set (A × X)) (c' : Y → Set (A × Y)) (x : X) (y : Y) :
    sol label hA c x = sol label hA c' y ↔ ∃ R, Matches c c' R ∧ R x y := by
  constructor
  · intro h
    refine ⟨fun u v => sol label hA c u = sol label hA c' v, ?_, h⟩
    intro u v huv a
    rw [sol_spec, sol_spec (c := c'), encode_eq_iff] at huv
    constructor
    · intro u' hu'
      obtain ⟨⟨a', v'⟩, hv', he⟩ := (huv _).1 ⟨(a, u'), hu', rfl⟩
      obtain ⟨h1, h2⟩ := pair_inj s he
      have := hl h1
      simp only at this
      subst this
      exact ⟨v', hv', h2.symm⟩
    · intro v' hv'
      obtain ⟨⟨a', u'⟩, hu', he⟩ := (huv _).2 ⟨(a, v'), hv', rfl⟩
      obtain ⟨h1, h2⟩ := pair_inj s he
      have := hl h1
      simp only at this
      subst this
      exact ⟨u', hu', h2⟩
  · rintro ⟨R, hR, hxy⟩
    let Z := {p : X × Y // R p.1 p.2}
    let cZ : Z → Set (A × Z) := fun q =>
      {p | (p.1, p.2.val.1) ∈ c q.val.1 ∧ (p.1, p.2.val.2) ∈ c' q.val.2}
    have h1 : (fun q : Z => sol label hA c q.val.1) = sol label hA cZ := by
      apply sol_unique
      intro q
      rw [sol_spec, encode_eq_iff]
      intro z
      constructor
      · rintro ⟨⟨a, u⟩, hu, rfl⟩
        obtain ⟨v, hv, huv⟩ := (hR _ _ q.2 a).1 u hu
        exact ⟨(a, ⟨(u, v), huv⟩), ⟨hu, hv⟩, rfl⟩
      · rintro ⟨⟨a, w⟩, hw, rfl⟩
        exact ⟨(a, w.val.1), hw.1, rfl⟩
    have h2 : (fun q : Z => sol label hA c' q.val.2) = sol label hA cZ := by
      apply sol_unique
      intro q
      rw [sol_spec, encode_eq_iff]
      intro z
      constructor
      · rintro ⟨⟨a, v⟩, hv, rfl⟩
        obtain ⟨u, hu, huv⟩ := (hR _ _ q.2 a).2 v hv
        exact ⟨(a, ⟨(u, v), huv⟩), ⟨hu, hv⟩, rfl⟩
      · rintro ⟨⟨a, w⟩, hw, rfl⟩
        exact ⟨(a, w.val.2), hw.2, rfl⟩
    have := congrFun (h1.trans h2.symm) ⟨(x, y), hxy⟩
    exact this

lemma encode_inj (hl : Function.Injective label) {Z : Type} (F : Z → H)
    (hF : Function.Injective F) (b b' : Set (A × Z))
    (h : encode s label F b = encode s label F b') : b = b' := by
  rw [encode_eq_iff] at h
  have key : ∀ (b b' : Set (A × Z)), (∀ z, (∃ p ∈ b, pair s (label p.1) (F p.2) = z) →
      (∃ p ∈ b', pair s (label p.1) (F p.2) = z)) → b ⊆ b' := by
    intro b b' hh p hp
    obtain ⟨q, hq, he⟩ := hh _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := pair_inj s he
    have : q = p := Prod.ext (hl h1) (hF h2)
    rw [← this]; exact hq
  exact Set.Subset.antisymm (key b b' fun z => (h z).1) (key b' b fun z => (h z).2)

lemma encode_push {X Z : Type} (F : Z → H) (f : X → Z) (b : Set (A × X)) :
    encode s label F (push f b) = encode s label (F ∘ f) b := by
  rw [encode_eq_iff]
  intro z
  constructor
  · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨Prod.map id f q, ⟨q, hq, rfl⟩, rfl⟩

end
section reach
variable {A X : Type}

def lev (c : X → Set (A × X)) (x : X) : ℕ → Set X
  | 0 => {x}
  | n + 1 => {v | ∃ u ∈ lev c x n, ∃ a, (a, v) ∈ c u}

def reach (c : X → Set (A × X)) (x : X) : Set X := ⋃ n, lev c x n

lemma mem_reach_self (c : X → Set (A × X)) (x : X) : x ∈ reach c x :=
  Set.mem_iUnion.2 ⟨0, rfl⟩

lemma reach_closed (c : X → Set (A × X)) (x : X) {u v : X} {a : A}
    (hu : u ∈ reach c x) (h : (a, v) ∈ c u) : v ∈ reach c x := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hu
  exact Set.mem_iUnion.2 ⟨n + 1, ⟨u, hn, a, h⟩⟩

lemma card_sigma_le {ι : Type} (f : ι → Type) (μ : Cardinal.{0})
    (h : ∀ i, Cardinal.mk (f i) ≤ μ) : Cardinal.mk (Σ i, f i) ≤ Cardinal.mk ι * μ := by
  rw [Cardinal.mk_sigma]
  calc Cardinal.sum (fun i => Cardinal.mk (f i)) ≤ Cardinal.sum (fun _ : ι => μ) :=
        Cardinal.sum_le_sum _ _ h
    _ = Cardinal.mk ι * μ := Cardinal.sum_const' _ _

lemma lev_card (κ : Cardinal.{0}) (c : X → Set (A × X)) (hc : Bounded κ c) (x : X) :
    ∀ n, Cardinal.mk ↥(lev c x n) ≤ max κ Cardinal.aleph0 := by
  intro n
  induction n with
  | zero =>
    show Cardinal.mk ↥({x} : Set X) ≤ _
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_le_aleph0.trans (le_max_right _ _)
  | succ n ih =>
    have hsub : lev c x (n + 1) ⊆
        Set.range (fun p : (Σ u : ↥(lev c x n), ↥(c u.val)) => p.2.val.2) := by
      rintro v ⟨u, hu, a, h⟩
      exact ⟨⟨⟨u, hu⟩, ⟨(a, v), h⟩⟩, rfl⟩
    refine (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_range_le.trans ?_)
    refine (card_sigma_le _ (max κ Cardinal.aleph0)
      (fun (u : ↥(lev c x n)) => (hc u.val).le.trans (le_max_left _ _))).trans ?_
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Cardinal.mul_eq_self (le_max_right _ _)]

lemma reach_card (κ : Cardinal.{0}) (c : X → Set (A × X)) (hc : Bounded κ c) (x : X) :
    Cardinal.mk ↥(reach c x) ≤ max κ Cardinal.aleph0 := by
  have hsub : reach c x ⊆ Set.range (fun p : (Σ n : ℕ, ↥(lev c x n)) => p.2.val) := by
    intro v hv
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hv
    exact ⟨⟨n, ⟨v, hn⟩⟩, rfl⟩
  refine (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_range_le.trans ?_)
  refine (card_sigma_le _ _ (lev_card κ c hc x)).trans ?_
  rw [Cardinal.mk_nat]
  refine (mul_le_mul' (le_max_right κ Cardinal.aleph0) le_rfl).trans ?_
  rw [Cardinal.mul_eq_self (le_max_right _ _)]

end reach
section final
variable {H : Type 1} {s : Sets H} (hA : AFA s) {A : Type} (label : A → H) (κ : Cardinal.{0})

abbrev Car (κ : Cardinal.{0}) : Type := (max κ Cardinal.aleph0).out

abbrev Tt (A : Type) (κ : Cardinal.{0}) : Type :=
  Σ _ : {c : Car κ → Set (A × Car κ) // Bounded κ c}, Car κ

noncomputable def Ef : Tt A κ → H := fun t => sol label hA t.1.1 t.2

abbrev Gt : Type := Quotient (Setoid.ker (Ef hA label κ))

noncomputable def ee : Gt hA label κ → H := Setoid.kerLift (Ef hA label κ)

lemma ee_inj : Function.Injective (ee hA label κ) := Setoid.kerLift_injective _

lemma ee_mk (t : Tt A κ) : ee hA label κ (Quotient.mk _ t) = sol label hA t.1.1 t.2 := rfl

def dd : Gt hA label κ → Set (A × Gt hA label κ) := fun g =>
  {p | memb s (pair s (label p.1) (ee hA label κ p.2)) (ee hA label κ g)}

lemma ee_spec (g : Gt hA label κ) :
    ee hA label κ g = encode s label (ee hA label κ) (dd hA label κ g) := by
  induction g using Quotient.ind with
  | _ t =>
  obtain ⟨c, x⟩ := t
  rw [ee_mk]
  have hs := sol_spec label hA c.1 x
  rw [hs, encode_eq_iff]
  intro z
  constructor
  · rintro ⟨⟨a, u⟩, hu, rfl⟩
    refine ⟨(a, Quotient.mk _ ⟨c, u⟩), ?_, rfl⟩
    show memb s _ (ee hA label κ (Quotient.mk _ ⟨c, x⟩))
    rw [ee_mk]
    show memb s _ (sol label hA c.1 x)
    rw [hs, encode, memb_collect, encode_range]
    exact ⟨(a, u), hu, rfl⟩
  · rintro ⟨⟨a, g⟩, hg, rfl⟩
    have hg' : memb s (pair s (label a) (ee hA label κ g)) (sol label hA c.1 x) := hg
    rw [hs, encode, memb_collect, encode_range] at hg'
    exact hg'

lemma dd_bounded (hl : Function.Injective label) : Bounded κ (dd hA label κ) := by
  intro g
  induction g using Quotient.ind with
  | _ t =>
  obtain ⟨c, x⟩ := t
  have hsub : dd hA label κ (Quotient.mk _ ⟨c, x⟩) ⊆
      Set.range (fun i : ↥(c.1 x) => (i.val.1, (Quotient.mk _ ⟨c, i.val.2⟩ : Gt hA label κ))) := by
    rintro ⟨a, g⟩ hg
    have hg' : memb s (pair s (label a) (ee hA label κ g)) (sol label hA c.1 x) := hg
    rw [sol_spec, encode, memb_collect, encode_range] at hg'
    obtain ⟨⟨a', u⟩, hu, he⟩ := hg'
    obtain ⟨h1, h2⟩ := pair_inj s he
    have ha : a' = a := hl h1
    subst ha
    have hgu : (Quotient.mk _ ⟨c, u⟩ : Gt hA label κ) = g :=
      ee_inj hA label κ (by rw [ee_mk]; exact h2)
    exact ⟨⟨(a', u), hu⟩, by rw [← hgu]⟩
  exact lt_of_le_of_lt ((Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_range_le) (c.2 x)

lemma exists_rep (hl : Function.Injective label) {X : Type} (c : X → Set (A × X))
    (hc : Bounded κ c) (x : X) : ∃ g : Gt hA label κ, ee hA label κ g = sol label hA c x := by
  have hcard : Cardinal.mk ↥(reach c x) ≤ Cardinal.mk (Car κ) := by
    rw [Cardinal.mk_out]; exact reach_card κ c hc x
  obtain ⟨ι⟩ := (Cardinal.le_def _ _).1 hcard
  let cC : Car κ → Set (A × Car κ) := fun z =>
    {p | ∃ y : ↥(reach c x), ι y = z ∧ ∃ w : ↥(reach c x), ι w = p.2 ∧ (p.1, w.val) ∈ c y.val}
  have hb : Bounded κ cC := by
    intro z
    by_cases hz : ∃ y, ι y = z
    · obtain ⟨y, rfl⟩ := hz
      have hsub : cC (ι y) ⊆ Set.range (fun q : ↥(c y.val) =>
          (q.val.1, ι ⟨q.val.2, reach_closed c x y.2 q.2⟩)) := by
        rintro ⟨a, z'⟩ ⟨y', hy', w, hw, hmem⟩
        have : y' = y := ι.injective hy'
        subst this
        exact ⟨⟨(a, w.val), hmem⟩, by simp only at hw ⊢; rw [← hw]⟩
      exact lt_of_le_of_lt ((Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_range_le) (hc _)
    · have : cC z = ∅ := by
        ext p
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨y, hy, _⟩
        exact hz ⟨y, hy⟩
      rw [this, Cardinal.mk_eq_zero]
      exact lt_of_le_of_lt zero_le (hc x)
  refine ⟨Quotient.mk _ ⟨⟨cC, hb⟩, ι ⟨x, mem_reach_self c x⟩⟩, ?_⟩
  rw [ee_mk]
  symm
  apply (sol_eq_iff label hA hl c cC x _).2
  refine ⟨fun u z => ∃ y : ↥(reach c x), y.val = u ∧ ι y = z, ?_, ⟨x, mem_reach_self c x⟩, rfl, rfl⟩
  rintro u z ⟨y, rfl, rfl⟩ a
  constructor
  · intro u' hu'
    exact ⟨ι ⟨u', reach_closed c x y.2 hu'⟩, ⟨y, rfl, ⟨u', reach_closed c x y.2 hu'⟩, rfl, hu'⟩,
      ⟨u', reach_closed c x y.2 hu'⟩, rfl, rfl⟩
  · rintro v ⟨y', hy', w, hw, hmem⟩
    have : y' = y := ι.injective hy'
    subst this
    exact ⟨w.val, hmem, w, rfl, hw⟩
lemma hom_iff (hl : Function.Injective label) {X : Type} (c : X → Set (A × X))
    (f : X → Gt hA label κ) :
    Hom c (dd hA label κ) f ↔ ∀ x, ee hA label κ (f x) = sol label hA c x := by
  constructor
  · intro hf
    have := sol_unique label hA c (ee hA label κ ∘ f) (by
      intro x
      show ee hA label κ (f x) = _
      rw [ee_spec, hf x, encode_push])
    intro x
    exact congrFun this x
  · intro hf x
    apply encode_inj label hl (ee hA label κ) (ee_inj hA label κ)
    rw [← ee_spec, encode_push, hf x, sol_spec]
    have : sol label hA c = ee hA label κ ∘ f := funext fun x => (hf x).symm
    rw [this]

lemma hom_match (hl : Function.Injective label) {X Y : Type} (c : X → Set (A × X))
    (c' : Y → Set (A × Y)) (f : X → Gt hA label κ) (h : Y → Gt hA label κ)
    (hf : Hom c (dd hA label κ) f) (hh : Hom c' (dd hA label κ) h) (x : X) (y : Y) :
    f x = h y ↔ ∃ R, Matches c c' R ∧ R x y := by
  rw [← sol_eq_iff label hA hl, ← (hom_iff hA label κ hl c f).1 hf x,
    ← (hom_iff hA label κ hl c' h).1 hh y]
  exact ⟨fun e => by rw [e], fun e => ee_inj hA label κ e⟩

lemma card_push {X Y : Type} (f : X → Y) (b : Set (A × X)) :
    Cardinal.mk ↥(push f b) ≤ Cardinal.mk ↥b := Cardinal.mk_image_le

lemma dd_exists (hl : Function.Injective label) (b : Set (A × Gt hA label κ))
    (hb : Cardinal.mk ↥b < κ) : ∃ g, dd hA label κ g = b := by
  let c : Option (Gt hA label κ) → Set (A × Option (Gt hA label κ)) := fun o =>
    match o with
    | none => push some b
    | some g => push some (dd hA label κ g)
  have hc : Bounded κ c := by
    intro o
    cases o with
    | none => exact lt_of_le_of_lt (card_push _ _) hb
    | some g => exact lt_of_le_of_lt (card_push _ _) (dd_bounded hA label κ hl g)
  let F : Option (Gt hA label κ) → H := fun o =>
    match o with
    | none => encode s label (ee hA label κ) b
    | some g => ee hA label κ g
  have hF : F = sol label hA c := by
    apply sol_unique
    intro o
    cases o with
    | none => exact (encode_push label F some b).symm
    | some g =>
      show ee hA label κ g = _
      rw [ee_spec]
      exact (encode_push label F some _).symm
  obtain ⟨g, hg⟩ := exists_rep hA label κ hl c hc none
  refine ⟨g, encode_inj (s := s) label hl (ee hA label κ) (ee_inj hA label κ) _ _ ?_⟩
  rw [← ee_spec hA label κ g, hg, ← hF]

theorem solution' : type_of% @OMA.S_mo_320095.main := by
  intro H s hA A label hl κ
  refine ⟨Gt hA label κ, ee hA label κ, dd hA label κ, ee_inj hA label κ,
    dd_bounded hA label κ hl, ee_spec hA label κ, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨g, hg⟩ := dd_exists hA label κ hl b hb
    refine ⟨g, hg, fun g' hg' => ee_inj hA label κ ?_⟩
    rw [ee_spec, ee_spec hA label κ g, hg, hg']
  · intro X c hc
    have := fun x => exists_rep hA label κ hl c hc x
    choose f hf using this
    refine ⟨f, (hom_iff hA label κ hl c f).2 hf, fun f' hf' => ?_⟩
    funext x
    apply ee_inj hA label κ
    rw [(hom_iff hA label κ hl c f').1 hf' x, hf x]
  · ext z
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨dd hA label κ g, dd_bounded hA label κ hl g, (ee_spec hA label κ g).symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨g, hg⟩ := dd_exists hA label κ hl b hb
      exact ⟨g, by rw [ee_spec, hg]⟩
  · intro g
    let Acc : Set (Gt hA label κ) := {v | ∀ S : Set (Gt hA label κ), g ∈ S →
      (∀ u ∈ S, ∀ a w, (a, w) ∈ dd hA label κ u → w ∈ S) → v ∈ S}
    have hAcc : ∀ u ∈ Acc, ∀ a w, (a, w) ∈ dd hA label κ u → w ∈ Acc :=
      fun u hu a w hw S hg hS => hS u (hu S hg hS) a w hw
    let cX : ↥Acc → Set (A × ↥Acc) := fun u =>
      Prod.map id Subtype.val ⁻¹' dd hA label κ u.val
    have hinj : Function.Injective (Prod.map (id : A → A) (Subtype.val : ↥Acc → Gt hA label κ)) :=
      Function.Injective.prodMap Function.injective_id Subtype.val_injective
    have hhom : Hom cX (dd hA label κ) Subtype.val := by
      intro u
      symm
      apply Set.image_preimage_eq_of_subset
      rintro ⟨a, w⟩ hw
      exact ⟨(a, ⟨w, hAcc u.val u.2 a w hw⟩), rfl⟩
    refine ⟨↥Acc, cX, ⟨g, fun S hg _ => hg⟩, Subtype.val, ?_, hhom, rfl, ?_, ?_⟩
    · intro u
      exact lt_of_le_of_lt (Cardinal.mk_preimage_of_injective _ _ hinj)
        (dd_bounded hA label κ hl u.val)
    · intro S hx hS v
      have := v.2 {w | ∃ h : w ∈ Acc, (⟨w, h⟩ : ↥Acc) ∈ S} ⟨_, hx⟩ (by
        rintro u ⟨hu, huS⟩ a w hw
        exact ⟨hAcc u hu a w hw, hS ⟨u, hu⟩ huS a ⟨w, hAcc u hu a w hw⟩ hw⟩)
      obtain ⟨h, hv⟩ := this
      exact hv
    · intro R hR u v huv
      exact Subtype.ext ((hom_match hA label κ hl cX cX _ _ hhom hhom u v).2 ⟨R, hR, huv⟩)
  · intro X Y c c' f h hf hh x y
    exact hom_match hA label κ hl c c' f h hf hh x y

end final

end OMA.X320095

theorem OMA.solution : type_of% @OMA.S_mo_320095.main := OMA.X320095.solution'
