import OMAStatements.S_mo_137201
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex

section Proof

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_137201

/-! ### Part 1: Convergent rewriting system and normal-form model of `C[μ]` -/

private def TameLE {C : Type u} [SmallCategory C] (a b : C) : Prop :=
  Nonempty (a ⟶ b)

private def TameLT {C : Type u} [SmallCategory C] (a b : C) : Prop :=
  a ≠ b ∧ Nonempty (a ⟶ b)

private lemma tameLE_refl {C : Type u} [SmallCategory C] (a : C) : TameLE a a :=
  ⟨𝟙 a⟩

private lemma tameLE_trans {C : Type u} [SmallCategory C] {a b d : C}
    (h1 : TameLE a b) (h2 : TameLE b d) : TameLE a d := by
  rcases h1 with ⟨f⟩
  rcases h2 with ⟨g⟩
  exact ⟨f ≫ g⟩

private lemma tameLE_antisymm {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    {a b : C} (h1 : TameLE a b) (h2 : TameLE b a) : a = b := by
  by_contra hne
  exact (ht.2 hne h1).false h2.some

private lemma tameLT_of_le_of_lt {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    {a b d : C} (h1 : TameLE a b) (h2 : TameLT b d) : TameLT a d :=
  ⟨fun h => h2.1 (tameLE_antisymm ht h2.2 (h ▸ h1)), tameLE_trans h1 h2.2⟩

private lemma tameLT_of_lt_of_le {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    {a b d : C} (h1 : TameLT a b) (h2 : TameLE b d) : TameLT a d :=
  ⟨fun h => h1.1 (tameLE_antisymm ht h1.2 (h ▸ h2)), tameLE_trans h1.2 h2⟩

private lemma tameLT_trans {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    {a b d : C} (h1 : TameLT a b) (h2 : TameLT b d) : TameLT a d :=
  tameLT_of_lt_of_le ht h1 h2.2

private lemma tameLT_irrefl {C : Type u} [SmallCategory C] {a : C} (h : TameLT a a) : False :=
  h.1 rfl

private def StrictMu {C : Type u} [SmallCategory C] (μ : Set (Morphism C)) (x y : C) : Prop :=
  x ≠ y ∧ ∃ f : x ⟶ y, (⟨x, y, f⟩ : Morphism C) ∈ μ

private lemma strictMu_lt {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (h : StrictMu μ x y) : TameLT x y := by
  rcases h with ⟨hne, f, _⟩
  exact ⟨hne, ⟨f⟩⟩

private inductive NFGen (C : Type u) [SmallCategory C] (μ : Set (Morphism C)) :
    C → C → Type u where
  | c : ∀ {a b : C}, TameLT a b → NFGen C μ a b
  | g : ∀ {x y : C}, StrictMu μ x y → NFGen C μ y x

private inductive GPath (C : Type u) [SmallCategory C] (μ : Set (Morphism C)) :
    C → C → Type u where
  | nil (a : C) : GPath C μ a a
  | cons : ∀ {a b d : C}, NFGen C μ a b → GPath C μ b d → GPath C μ a d

namespace GPath

variable {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}

private def single {a b : C} (l : NFGen C μ a b) : GPath C μ a b :=
  cons l (nil b)

private def append {a b d : C} : GPath C μ a b → GPath C μ b d → GPath C μ a d
  | nil _, q => q
  | cons l p, q => cons l (append p q)

private lemma append_nil {a b : C} (p : GPath C μ a b) : p.append (nil b) = p := by
  induction p with
  | nil _ => rfl
  | cons l p ih => exact congrArg (cons l) ih

private lemma nil_append {a b : C} (p : GPath C μ a b) : (nil a).append p = p := rfl

private lemma append_assoc {a b d e : C}
    (p : GPath C μ a b) (q : GPath C μ b d) (r : GPath C μ d e) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => rfl
  | cons l _ ih => exact congrArg (cons l) (ih q)

private def length {a b : C} : GPath C μ a b → ℕ
  | nil _ => 0
  | cons _ p => p.length + 1

private lemma length_append {a b d : C} (p : GPath C μ a b) (q : GPath C μ b d) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [append, length]
  | cons _ p ih => simp [append, length, ih, Nat.add_right_comm]

private def hasG {a b : C} : GPath C μ a b → Bool
  | nil _ => false
  | cons (.c _) p => p.hasG
  | cons (.g _) _ => true

private lemma hasG_append {a b d : C} (p : GPath C μ a b) (q : GPath C μ b d) :
    (p.append q).hasG = (p.hasG || q.hasG) := by
  induction p with
  | nil _ => simp [append, hasG]
  | cons l p ih =>
    cases l with
    | c _ => simpa [append, hasG] using ih q
    | g _ => simp [append, hasG]

private def countG {a b : C} : GPath C μ a b → ℕ
  | nil _ => 0
  | cons (.c _) p => p.countG
  | cons (.g _) p => p.countG + 1

private lemma hasG_eq_false_iff_countG {a b : C} (p : GPath C μ a b) :
    p.hasG = false ↔ p.countG = 0 := by
  induction p with
  | nil _ => simp [hasG, countG]
  | cons l p ih =>
    cases l with
    | c _ => simpa [hasG, countG] using ih
    | g _ => simp [hasG, countG]

/-- One-step length-decreasing reduction in the rewriting presentation of `C[μ]`. -/
private inductive Red1 (ht : IsTameCategory C) :
    ∀ {a b : C}, GPath C μ a b → GPath C μ a b → Prop
  | r1 {a b d e : C} (h1 : TameLT a b) (h2 : TameLT b d) (rest : GPath C μ d e) :
      Red1 ht (cons (.c h1) (cons (.c h2) rest))
        (cons (.c (tameLT_trans ht h1 h2)) rest)
  | r2 {a x y b e : C} (h1 : TameLT a y) (hm : StrictMu μ x y) (h2 : TameLT x b)
      (hax : TameLE a x) (hyb : TameLE y b) (rest : GPath C μ b e) :
      Red1 ht (cons (.c h1) (cons (.g hm) (cons (.c h2) rest)))
        (cons (.c (tameLT_of_le_of_lt ht hax (tameLT_of_lt_of_le ht (strictMu_lt hm) hyb))) rest)
  | r3 {x y e : C} (hm : StrictMu μ x y) (rest : GPath C μ x e) :
      Red1 ht (cons (.g hm) (cons (.c (strictMu_lt hm)) (cons (.g hm) rest)))
        (cons (.g hm) rest)
  | step {a b d : C} (l : NFGen C μ a b) {p q : GPath C μ b d} (h : Red1 ht p q) :
      Red1 ht (cons l p) (cons l q)

private lemma red1_length_lt {ht : IsTameCategory C} {a b : C} {p q : GPath C μ a b}
    (h : Red1 ht p q) : q.length < p.length := by
  induction h with
  | r1 => simp [length]
  | r2 => simp [length]
  | r3 => simp [length]
  | step _ _ ih => simp [length]; omega

private lemma red1_pos_length {ht : IsTameCategory C} {a b : C} {p q : GPath C μ a b}
    (h : Red1 ht p q) : 0 < q.length := by
  cases h <;> simp [length]

private lemma red1_append_left {ht : IsTameCategory C} {a b d : C}
    {p q : GPath C μ a b} (h : Red1 ht p q) (r : GPath C μ b d) :
    Red1 ht (p.append r) (q.append r) := by
  induction h with
  | r1 h1 h2 rest => exact Red1.r1 h1 h2 (rest.append r)
  | r2 h1 hm h2 hax hyb rest => exact Red1.r2 h1 hm h2 hax hyb (rest.append r)
  | r3 hm rest => exact Red1.r3 hm (rest.append r)
  | step l _ ih => exact Red1.step l (ih r)

private lemma red1_append_right {ht : IsTameCategory C} {a b d : C}
    (p : GPath C μ a b) {q r : GPath C μ b d} (h : Red1 ht q r) :
    Red1 ht (p.append q) (p.append r) := by
  induction p with
  | nil _ => exact h
  | cons l _ ih => exact Red1.step l (ih h)

private def RedStar (ht : IsTameCategory C) {a b : C} :
    GPath C μ a b → GPath C μ a b → Prop :=
  Relation.ReflTransGen (Red1 ht)

private lemma redStar_step {ht : IsTameCategory C} {a b d : C} (l : NFGen C μ a b)
    {p q : GPath C μ b d} (h : RedStar ht p q) :
    RedStar ht (cons l p) (cons l q) := by
  induction h with
  | refl => exact .refl
  | tail _ h2 ih => exact ih.tail (Red1.step l h2)

private lemma redStar_append_left {ht : IsTameCategory C} {a b d : C}
    {p q : GPath C μ a b} (h : RedStar ht p q) (r : GPath C μ b d) :
    RedStar ht (p.append r) (q.append r) := by
  induction h with
  | refl => exact .refl
  | tail _ h2 ih => exact ih.tail (red1_append_left h2 r)

private lemma redStar_append_right {ht : IsTameCategory C} {a b d : C}
    (p : GPath C μ a b) {q r : GPath C μ b d} (h : RedStar ht q r) :
    RedStar ht (p.append q) (p.append r) := by
  induction h with
  | refl => exact .refl
  | tail _ h2 ih => exact ih.tail (red1_append_right p h2)

private def IsIrr (ht : IsTameCategory C) {a b : C} (p : GPath C μ a b) : Prop :=
  ∀ q, ¬ Red1 ht p q

private lemma isIrr_nil (ht : IsTameCategory C) (a : C) : IsIrr ht (nil (μ := μ) a) := by
  intro q h; cases h

private lemma isIrr_single (ht : IsTameCategory C) {a b : C} (l : NFGen C μ a b) :
    IsIrr ht (single l) := by
  intro q h
  cases h with
  | step _ h' => cases h'

private lemma isIrr_of_cons {ht : IsTameCategory C} {a b d : C} {l : NFGen C μ a b}
    {p : GPath C μ b d} (h : IsIrr ht (cons l p)) : IsIrr ht p :=
  fun q hq => h (cons l q) (Red1.step l hq)

private lemma nfGen_c_eq {a b : C} (h1 h2 : TameLT a b) :
    (NFGen.c h1 : NFGen C μ a b) = NFGen.c h2 := rfl

private lemma nfGen_g_eq {x y : C} (h1 h2 : StrictMu μ x y) :
    (NFGen.g h1 : NFGen C μ y x) = NFGen.g h2 := rfl

/-- Local confluence of `Red1`: all 7 critical overlaps resolve in one step on each side. -/
private lemma local_confluent (ht : IsTameCategory C) {a b : C}
    {w u₁ u₂ : GPath C μ a b} (h₁ : Red1 ht w u₁) (h₂ : Red1 ht w u₂) :
    ∃ v, RedStar ht u₁ v ∧ RedStar ht u₂ v := by
  induction h₁ with
  | r1 ha hb rest =>
    cases h₂ with
    | r1 => exact ⟨_, .refl, .refl⟩
    | step _ h₂' =>
      cases h₂' with
      | r1 _ hc rest' =>
        exact ⟨_, .single (Red1.r1 _ hc rest'), .single (Red1.r1 ha _ rest')⟩
      | r2 _ hm hc hbx hyd rest' =>
        have hax : TameLE _ _ := tameLE_trans ha.2 hbx
        exact ⟨_, .single (Red1.r2 _ hm hc hax hyd rest'),
          .single (Red1.r1 ha _ rest')⟩
      | step l h₂'' =>
        exact ⟨_, .single (Red1.step _ h₂''), .single (Red1.r1 ha hb _)⟩
  | r2 ha hm hb hax hyb rest =>
    cases h₂ with
    | r2 => exact ⟨_, .refl, .refl⟩
    | step _ h₂' =>
      cases h₂' with
      | step _ h₂'' =>
        cases h₂'' with
        | r1 _ hc rest' =>
          have hyc : TameLE _ _ := tameLE_trans hyb hc.2
          exact ⟨_, .single (Red1.r1 _ hc rest'),
            .single (Red1.r2 ha hm _ hax hyc rest')⟩
        | r2 _ hm' hc hxx' hy'd rest' =>
          have hax' : TameLE _ _ := tameLE_trans hax hxx'
          have hyd : TameLE _ _ := tameLE_trans hyb hy'd
          exact ⟨_, .single (Red1.r2 _ hm' hc hax' hy'd rest'),
            .single (Red1.r2 ha hm _ hax hyd rest')⟩
        | step l h₂''' =>
          exact ⟨_, .single (Red1.step _ h₂'''),
            .single (Red1.r2 ha hm hb hax hyb _)⟩
      | r3 _ rest' =>
        exact ⟨cons (.c ha) (cons (.g hm) rest'), .refl, .refl⟩
  | r3 hm rest =>
    cases h₂ with
    | r3 => exact ⟨_, .refl, .refl⟩
    | step _ h₂' =>
      cases h₂' with
      | r2 _ _ hc _ _ rest' =>
        exact ⟨cons (.g hm) (cons (.c hc) rest'), .refl, .refl⟩
      | step _ h₂'' =>
        cases h₂'' with
        | r3 _ rest' =>
          exact ⟨_, .single (Red1.r3 hm rest'), .single (Red1.r3 hm rest')⟩
        | step l h₂''' =>
          exact ⟨_, .single (Red1.step _ h₂'''), .single (Red1.r3 hm _)⟩
  | step l h₁' ih =>
    cases h₂ with
    | step _ h₂' =>
      rcases ih h₂' with ⟨v, hv₁, hv₂⟩
      exact ⟨cons l v, redStar_step l hv₁, redStar_step l hv₂⟩
    | r1 ha hb rest =>
      cases h₁' with
      | r1 _ hc rest' =>
        exact ⟨_, .single (Red1.r1 ha _ rest'), .single (Red1.r1 _ hc rest')⟩
      | r2 _ hm hc hbx hyd rest' =>
        have hax : TameLE _ _ := tameLE_trans ha.2 hbx
        exact ⟨_, .single (Red1.r1 ha _ rest'),
          .single (Red1.r2 _ hm hc hax hyd rest')⟩
      | step _ h₁'' =>
        exact ⟨_, .single (Red1.r1 ha hb _), .single (Red1.step _ h₁'')⟩
    | r2 ha hm hb hax hyb rest =>
      cases h₁' with
      | r3 _ rest' =>
        exact ⟨cons (.c ha) (cons (.g hm) rest'), .refl, .refl⟩
      | step _ h₁'' =>
        cases h₁'' with
        | r1 _ hc rest' =>
          have hyc : TameLE _ _ := tameLE_trans hyb hc.2
          exact ⟨_, .single (Red1.r2 ha hm _ hax hyc rest'),
            .single (Red1.r1 _ hc rest')⟩
        | r2 _ hm' hc hxx' hy'd rest' =>
          have hax' : TameLE _ _ := tameLE_trans hax hxx'
          have hyd : TameLE _ _ := tameLE_trans hyb hy'd
          exact ⟨_, .single (Red1.r2 ha hm _ hax hyd rest'),
            .single (Red1.r2 _ hm' hc hax' hy'd rest')⟩
        | step _ h₁''' =>
          exact ⟨_, .single (Red1.r2 ha hm hb hax hyb _),
            .single (Red1.step _ h₁''')⟩
    | r3 hm rest =>
      cases h₁' with
      | r2 _ _ hc _ _ rest' =>
        exact ⟨cons (.g hm) (cons (.c hc) rest'), .refl, .refl⟩
      | step _ h₁'' =>
        cases h₁'' with
        | r3 _ rest' =>
          exact ⟨_, .single (Red1.r3 hm rest'), .single (Red1.r3 hm rest')⟩
        | step _ h₁''' =>
          exact ⟨_, .single (Red1.r3 hm _), .single (Red1.step _ h₁''')⟩

/-- Newman's lemma by strong induction on path length: every `GPath` reduces to a unique
irreducible normal form. -/
private lemma existsUnique_nf (ht : IsTameCategory C) :
    ∀ {a b : C} (w : GPath C μ a b), ∃! v : GPath C μ a b, RedStar ht w v ∧ IsIrr ht v := by
  suffices ∀ (n : ℕ) {a b : C} (w : GPath C μ a b), w.length ≤ n →
      ∃! v : GPath C μ a b, RedStar ht w v ∧ IsIrr ht v by
    intro a b w; exact this w.length w le_rfl
  intro n
  induction n with
  | zero =>
    intro a b w hw
    have hirr : IsIrr ht w := fun q hq => by
      have := red1_length_lt hq; omega
    refine ⟨w, ⟨.refl, hirr⟩, fun v ⟨hvw, _⟩ => ?_⟩
    cases Relation.ReflTransGen.cases_head hvw with
    | inl h => exact h.symm
    | inr h => rcases h with ⟨q, hq, _⟩; exact (hirr q hq).elim
  | succ n ih =>
    intro a b w hw
    by_cases hirr : IsIrr ht w
    · refine ⟨w, ⟨.refl, hirr⟩, fun v ⟨hvw, _⟩ => ?_⟩
      cases Relation.ReflTransGen.cases_head hvw with
      | inl h => exact h.symm
      | inr h => rcases h with ⟨q, hq, _⟩; exact (hirr q hq).elim
    · have hex : ∃ q, Red1 ht w q := by
        by_contra hne
        exact hirr fun q hq => hne ⟨q, hq⟩
      rcases hex with ⟨q₀, hq₀⟩
      have hlen₀ : q₀.length ≤ n := by have := red1_length_lt hq₀; omega
      rcases ih q₀ hlen₀ with ⟨v₀, ⟨hqv₀, hvirr⟩, huniq₀⟩
      refine ⟨v₀, ⟨Relation.ReflTransGen.head hq₀ hqv₀, hvirr⟩, fun v ⟨hwv, hvi⟩ => ?_⟩
      cases Relation.ReflTransGen.cases_head hwv with
      | inl h => subst h; exact (hvi q₀ hq₀).elim
      | inr h =>
        rcases h with ⟨q₁, hq₁, hqv₁⟩
        have hlen₁ : q₁.length ≤ n := by have := red1_length_lt hq₁; omega
        rcases local_confluent ht hq₀ hq₁ with ⟨u, hq₀u, hq₁u⟩
        have hlenu : u.length ≤ n := by
          have : u.length ≤ q₀.length := by
            clear huniq₀ hqv₀ hq₁u
            induction hq₀u with
            | refl => exact le_rfl
            | tail _ hs ihs => exact le_of_lt (lt_of_lt_of_le (red1_length_lt hs) ihs)
          omega
        rcases ih u hlenu with ⟨vu, ⟨huvu, hvuirr⟩, _⟩
        have h1 : vu = v₀ := huniq₀ vu ⟨hq₀u.trans huvu, hvuirr⟩
        rcases ih q₁ hlen₁ with ⟨v₁, _, huniq₁⟩
        have h2 : v = v₁ := huniq₁ v ⟨hqv₁, hvi⟩
        have h3 : vu = v₁ := huniq₁ vu ⟨hq₁u.trans huvu, hvuirr⟩
        exact h2.trans (h3.symm.trans h1)

private noncomputable def nf (ht : IsTameCategory C) {a b : C} (w : GPath C μ a b) :
    GPath C μ a b :=
  (existsUnique_nf ht w).choose

private lemma nf_redStar (ht : IsTameCategory C) {a b : C} (w : GPath C μ a b) :
    RedStar ht w (nf ht w) :=
  (existsUnique_nf ht w).choose_spec.1.1

private lemma nf_isIrr (ht : IsTameCategory C) {a b : C} (w : GPath C μ a b) :
    IsIrr ht (nf ht w) :=
  (existsUnique_nf ht w).choose_spec.1.2

private lemma nf_eq_of_redStar_isIrr {ht : IsTameCategory C} {a b : C}
    {w v : GPath C μ a b} (hr : RedStar ht w v) (hi : IsIrr ht v) :
    nf ht w = v :=
  ((existsUnique_nf ht w).choose_spec.2 v ⟨hr, hi⟩).symm

private lemma nf_eq_self {ht : IsTameCategory C} {a b : C} {w : GPath C μ a b}
    (hi : IsIrr ht w) : nf ht w = w :=
  nf_eq_of_redStar_isIrr .refl hi

private lemma nf_eq_of_redStar {ht : IsTameCategory C} {a b : C}
    {w u : GPath C μ a b} (hr : RedStar ht w u) : nf ht w = nf ht u :=
  nf_eq_of_redStar_isIrr (hr.trans (nf_redStar ht u)) (nf_isIrr ht u)

private lemma nf_append_nf_left (ht : IsTameCategory C) {a b d : C}
    (p : GPath C μ a b) (q : GPath C μ b d) :
    nf ht ((nf ht p).append q) = nf ht (p.append q) :=
  (nf_eq_of_redStar (redStar_append_left (nf_redStar ht p) q)).symm

private lemma nf_append_nf_right (ht : IsTameCategory C) {a b d : C}
    (p : GPath C μ a b) (q : GPath C μ b d) :
    nf ht (p.append (nf ht q)) = nf ht (p.append q) :=
  (nf_eq_of_redStar (redStar_append_right p (nf_redStar ht q))).symm

private lemma redStar_length_le {ht : IsTameCategory C} {a b : C} {w v : GPath C μ a b}
    (h : RedStar ht w v) : v.length ≤ w.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact le_of_lt (lt_of_lt_of_le (red1_length_lt hs) ih)

private lemma nf_length_le (ht : IsTameCategory C) {a b : C} (w : GPath C μ a b) :
    (nf ht w).length ≤ w.length :=
  redStar_length_le (nf_redStar ht w)

private lemma nf_length_lt_of_not_isIrr {ht : IsTameCategory C} {a b : C} {w : GPath C μ a b}
    (h : ¬ IsIrr ht w) : (nf ht w).length < w.length := by
  cases Relation.ReflTransGen.cases_head (nf_redStar ht w) with
  | inl heq => exact (h (heq ▸ nf_isIrr ht w)).elim
  | inr hst =>
    rcases hst with ⟨q, hq, hqnf⟩
    exact lt_of_le_of_lt (redStar_length_le hqnf) (red1_length_lt hq)

private lemma redStar_pos_length {ht : IsTameCategory C} {a b : C} {w v : GPath C μ a b}
    (h : RedStar ht w v) (hw : 0 < w.length) : 0 < v.length := by
  induction h with
  | refl => exact hw
  | tail _ hs _ => exact red1_pos_length hs

private lemma nf_pos_length {ht : IsTameCategory C} {a b : C} {w : GPath C μ a b}
    (hw : 0 < w.length) : 0 < (nf ht w).length :=
  redStar_pos_length (nf_redStar ht w) hw

private lemma red1_hasG_false {ht : IsTameCategory C} {a b : C} {p q : GPath C μ a b}
    (h : Red1 ht p q) (hg : p.hasG = false) : q.hasG = false := by
  induction h with
  | r1 _ _ rest => simpa [hasG] using hg
  | r2 => simp [hasG] at hg
  | r3 => simp [hasG] at hg
  | step l _ ih =>
    cases l with
    | c _ => exact ih (by simpa [hasG] using hg)
    | g _ => simp [hasG] at hg

private lemma redStar_hasG_false {ht : IsTameCategory C} {a b : C} {w v : GPath C μ a b}
    (h : RedStar ht w v) (hg : w.hasG = false) : v.hasG = false := by
  induction h with
  | refl => exact hg
  | tail _ hs ih => exact red1_hasG_false hs ih

private lemma nf_hasG_false {ht : IsTameCategory C} {a b : C} {w : GPath C μ a b}
    (hg : w.hasG = false) : (nf ht w).hasG = false :=
  redStar_hasG_false (nf_redStar ht w) hg

end GPath

/-- The normal-form category `NFCat ht μ` whose morphisms are irreducible `GPath`s. -/
private structure NFCat {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    (μ : Set (Morphism C)) : Type u where
  obj : C

private noncomputable instance instSmallCategoryNFCat {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) : SmallCategory (NFCat ht μ) where
  Hom x y := { w : GPath C μ x.obj y.obj // w.IsIrr ht }
  id x := ⟨.nil x.obj, GPath.isIrr_nil ht x.obj⟩
  comp f g := ⟨GPath.nf ht (f.1.append g.1), GPath.nf_isIrr ht _⟩
  id_comp f := Subtype.ext (GPath.nf_eq_self f.2)
  comp_id f := Subtype.ext (by rw [GPath.append_nil]; exact GPath.nf_eq_self f.2)
  assoc f g h := Subtype.ext (by
    dsimp
    rw [GPath.nf_append_nf_left, GPath.nf_append_nf_right, GPath.append_assoc])

/-- Base morphism embedding into `NFCat ht μ`. -/
private noncomputable def baseToNF {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    (μ : Set (Morphism C)) {x y : C} (f : x ⟶ y) :
    (NFCat.mk (ht := ht) (μ := μ) x) ⟶ NFCat.mk y := by
  classical
  exact if h : x = y then
    h ▸ 𝟙 (NFCat.mk (ht := ht) (μ := μ) x)
  else
    ⟨GPath.single (.c ⟨h, ⟨f⟩⟩), GPath.isIrr_single ht _⟩

private lemma baseToNF_id {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    (μ : Set (Morphism C)) (x : C) :
    baseToNF ht μ (𝟙 x) = 𝟙 (NFCat.mk (ht := ht) (μ := μ) x) := by
  classical
  simp [baseToNF]

private lemma baseToNF_of_ne {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    (μ : Set (Morphism C)) {x y : C} (f : x ⟶ y) (h : x ≠ y) :
    baseToNF ht μ f = ⟨GPath.single (.c ⟨h, ⟨f⟩⟩), GPath.isIrr_single ht _⟩ := by
  classical
  simp [baseToNF, dif_neg h]

private lemma baseToNF_comp {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    (μ : Set (Morphism C)) {x y z : C} (f : x ⟶ y) (f' : y ⟶ z) :
    baseToNF ht μ (f ≫ f') = baseToNF ht μ f ≫ baseToNF ht μ f' := by
  by_cases hxy : x = y
  · subst hxy
    have hf : f = 𝟙 x := (ht.1 x x).elim f (𝟙 x)
    simp [hf, baseToNF_id]
  · by_cases hyz : y = z
    · subst hyz
      have hf' : f' = 𝟙 y := (ht.1 y y).elim f' (𝟙 y)
      simp [hf', baseToNF_id]
    · have hxz : x ≠ z := fun h => hxy (tameLE_antisymm ht ⟨f⟩ (h ▸ ⟨f'⟩))
      rw [baseToNF_of_ne ht μ _ hxz, baseToNF_of_ne ht μ f hxy, baseToNF_of_ne ht μ f' hyz]
      apply Subtype.ext
      change GPath.single _ = GPath.nf ht (GPath.cons _ (GPath.cons _ (GPath.nil z)))
      symm
      exact GPath.nf_eq_of_redStar_isIrr
        (.single (GPath.Red1.r1 ⟨hxy, ⟨f⟩⟩ ⟨hyz, ⟨f'⟩⟩ (.nil z)))
        (GPath.isIrr_single ht _)

private noncomputable def invToNF {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    (μ : Set (Morphism C)) {x y : C} (f : x ⟶ y) (hf : (⟨x, y, f⟩ : Morphism C) ∈ μ) :
    (NFCat.mk (ht := ht) (μ := μ) y) ⟶ NFCat.mk x := by
  classical
  exact if h : x = y then
    h ▸ 𝟙 (NFCat.mk (ht := ht) (μ := μ) y)
  else
    ⟨GPath.single (.g ⟨h, f, hf⟩), GPath.isIrr_single ht _⟩

private lemma invToNF_self {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    (μ : Set (Morphism C)) {x : C} (f : x ⟶ x) (hf : (⟨x, x, f⟩ : Morphism C) ∈ μ) :
    invToNF ht μ f hf = 𝟙 (NFCat.mk (ht := ht) (μ := μ) x) := by
  classical
  simp [invToNF]

private lemma invToNF_of_ne {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    (μ : Set (Morphism C)) {x y : C} (f : x ⟶ y) (hf : (⟨x, y, f⟩ : Morphism C) ∈ μ)
    (h : x ≠ y) :
    invToNF ht μ f hf = ⟨GPath.single (.g ⟨h, f, hf⟩), GPath.isIrr_single ht _⟩ := by
  classical
  simp [invToNF, dif_neg h]

private noncomputable def inclNF {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    (μ : Set (Morphism C)) : C ⥤ NFCat ht μ where
  obj x := ⟨x⟩
  map f := baseToNF ht μ f
  map_id x := baseToNF_id ht μ x
  map_comp f f' := baseToNF_comp ht μ f f'

private noncomputable def genToNFPrefunctor {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) :
    EnhancedQuiver C μ ⥤q NFCat ht μ where
  obj x := ⟨x⟩
  map
    | .base f => baseToNF ht μ f
    | .inv f hf => invToNF ht μ f hf

private lemma genToNF_toPath_base {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) {x y : C} (f : x ⟶ y) :
    (Paths.lift (genToNFPrefunctor ht μ)).map
      ((Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.base f)) = baseToNF ht μ f :=
  Category.id_comp _

private lemma genToNF_toPath_inv {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) {x y : C} (f : x ⟶ y)
    (hf : (⟨x, y, f⟩ : Morphism C) ∈ μ) :
    (Paths.lift (genToNFPrefunctor ht μ)).map
      ((Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.inv f hf)) = invToNF ht μ f hf :=
  Category.id_comp _

private noncomputable def enhancedToNF {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) :
    Enhanced C μ ⥤ NFCat ht μ :=
  CategoryTheory.Quotient.lift (EnhancedRel C μ) (Paths.lift (genToNFPrefunctor ht μ)) (by
    intro a b p q hr
    cases hr with
    | base_id x =>
      exact (genToNF_toPath_base ht μ (𝟙 x)).trans (baseToNF_id ht μ x)
    | base_comp f f' =>
      rw [Functor.map_comp, genToNF_toPath_base, genToNF_toPath_base, genToNF_toPath_base]
      exact baseToNF_comp ht μ f f'
    | @fgf x y f hf =>
      rw [Functor.map_comp, Functor.map_comp]
      have h1 := genToNF_toPath_base ht μ f
      have h2 := genToNF_toPath_inv ht μ f hf
      refine ((congrArg₂ CategoryStruct.comp h1
        (congrArg₂ CategoryStruct.comp h2 h1)).trans ?_).trans h1.symm
      by_cases hxy : x = y
      · subst hxy
        have hf0 : f = 𝟙 x := (ht.1 x x).elim f (𝟙 x)
        subst hf0
        rw [baseToNF_id, invToNF_self]
        exact (Category.id_comp _).trans (Category.id_comp _)
      · rw [baseToNF_of_ne ht μ f hxy, invToNF_of_ne ht μ f hf hxy]
        apply Subtype.ext
        change GPath.nf ht (GPath.append (GPath.single _) (GPath.nf ht _)) = GPath.single _
        rw [GPath.nf_append_nf_right]
        exact GPath.nf_eq_of_redStar_isIrr
          (.single (GPath.Red1.r2 ⟨hxy, ⟨f⟩⟩ ⟨hxy, f, hf⟩ ⟨hxy, ⟨f⟩⟩
            (tameLE_refl x) (tameLE_refl y) (.nil y)))
          (GPath.isIrr_single ht _)
    | @gfg x y f hf =>
      rw [Functor.map_comp, Functor.map_comp]
      have h1 := genToNF_toPath_base ht μ f
      have h2 := genToNF_toPath_inv ht μ f hf
      refine ((congrArg₂ CategoryStruct.comp h2
        (congrArg₂ CategoryStruct.comp h1 h2)).trans ?_).trans h2.symm
      by_cases hxy : x = y
      · subst hxy
        have hf0 : f = 𝟙 x := (ht.1 x x).elim f (𝟙 x)
        subst hf0
        rw [baseToNF_id, invToNF_self]
        exact (Category.id_comp _).trans (Category.id_comp _)
      · rw [baseToNF_of_ne ht μ f hxy, invToNF_of_ne ht μ f hf hxy]
        apply Subtype.ext
        change GPath.nf ht (GPath.append (GPath.single _) (GPath.nf ht _)) = GPath.single _
        rw [GPath.nf_append_nf_right]
        exact GPath.nf_eq_of_redStar_isIrr
          (.single (GPath.Red1.r3 ⟨hxy, f, hf⟩ (.nil x)))
          (GPath.isIrr_single ht _))

private def enhObj {C : Type u} [SmallCategory C] (μ : Set (Morphism C)) (x : C) :
    Enhanced C μ :=
  (CategoryTheory.Quotient.functor (EnhancedRel C μ)).obj
    ((Paths.of (EnhancedQuiver C μ)).obj x)

private def enhBase {C : Type u} [SmallCategory C] (μ : Set (Morphism C)) {x y : C}
    (f : x ⟶ y) : enhObj μ x ⟶ enhObj μ y :=
  (CategoryTheory.Quotient.functor (EnhancedRel C μ)).map
    ((Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.base f))

private def enhInv {C : Type u} [SmallCategory C] (μ : Set (Morphism C)) {x y : C}
    (f : x ⟶ y) (hf : (⟨x, y, f⟩ : Morphism C) ∈ μ) : enhObj μ y ⟶ enhObj μ x :=
  (CategoryTheory.Quotient.functor (EnhancedRel C μ)).map
    ((Paths.of (EnhancedQuiver C μ)).map (EnhancedGen.inv f hf))

private lemma enhBase_id {C : Type u} [SmallCategory C] (μ : Set (Morphism C)) (x : C) :
    enhBase μ (𝟙 x) = 𝟙 (enhObj μ x) :=
  CategoryTheory.Quotient.sound (EnhancedRel C μ) (EnhancedRel.base_id x)

private lemma enhBase_comp {C : Type u} [SmallCategory C] (μ : Set (Morphism C))
    {x y z : C} (f : x ⟶ y) (f' : y ⟶ z) :
    enhBase μ (f ≫ f') = enhBase μ f ≫ enhBase μ f' :=
  CategoryTheory.Quotient.sound (EnhancedRel C μ) (EnhancedRel.base_comp f f')

private lemma enh_fgf {C : Type u} [SmallCategory C] (μ : Set (Morphism C))
    {x y : C} (f : x ⟶ y) (hf : (⟨x, y, f⟩ : Morphism C) ∈ μ) :
    enhBase μ f ≫ enhInv μ f hf ≫ enhBase μ f = enhBase μ f := by
  have h := CategoryTheory.Quotient.sound (EnhancedRel C μ) (EnhancedRel.fgf f hf)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

private lemma enh_gfg {C : Type u} [SmallCategory C] (μ : Set (Morphism C))
    {x y : C} (f : x ⟶ y) (hf : (⟨x, y, f⟩ : Morphism C) ∈ μ) :
    enhInv μ f hf ≫ enhBase μ f ≫ enhInv μ f hf = enhInv μ f hf := by
  have h := CategoryTheory.Quotient.sound (EnhancedRel C μ) (EnhancedRel.gfg f hf)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

private noncomputable def evalNFGen {C : Type u} [SmallCategory C] (μ : Set (Morphism C))
    {a b : C} : NFGen C μ a b → (enhObj μ a ⟶ enhObj μ b)
  | .c h => enhBase μ h.2.some
  | .g h => enhInv μ h.2.choose h.2.choose_spec

private noncomputable def evalGPath {C : Type u} [SmallCategory C] (μ : Set (Morphism C))
    {a b : C} : GPath C μ a b → (enhObj μ a ⟶ enhObj μ b)
  | .nil a => 𝟙 (enhObj μ a)
  | .cons l p => evalNFGen μ l ≫ evalGPath μ p

private lemma evalGPath_append {C : Type u} [SmallCategory C] (μ : Set (Morphism C))
    {a b d : C} (p : GPath C μ a b) (q : GPath C μ b d) :
    evalGPath μ (p.append q) = evalGPath μ p ≫ evalGPath μ q := by
  induction p with
  | nil _ => simp [GPath.append, evalGPath]
  | cons l p ih => simp [GPath.append, evalGPath, ih, Category.assoc]

private lemma evalGPath_red1 {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    (μ : Set (Morphism C)) {a b : C} {p q : GPath C μ a b} (h : p.Red1 ht q) :
    evalGPath μ p = evalGPath μ q := by
  induction h with
  | r1 h1 h2 rest =>
    simp only [evalGPath, evalNFGen]
    rw [← Category.assoc, ← enhBase_comp]
    congr 2
    exact (ht.1 _ _).elim _ _
  | @r2 a x y b e h1 hm h2 hax hyb rest =>
    simp only [evalGPath, evalNFGen]
    have hf : hm.2.choose = hm.2.choose := rfl
    set fxy := hm.2.choose
    have hfxy : (⟨x, y, fxy⟩ : Morphism C) ∈ μ := hm.2.choose_spec
    have h1eq : h1.2.some = hax.some ≫ fxy := (ht.1 a y).elim _ _
    have h2eq : h2.2.some = fxy ≫ hyb.some := (ht.1 x b).elim _ _
    rw [h1eq, h2eq, enhBase_comp, enhBase_comp]
    have hmid :
        enhBase μ hax.some ≫ enhBase μ fxy ≫
          (enhInv μ fxy hfxy ≫ (enhBase μ fxy ≫ enhBase μ hyb.some) ≫ evalGPath μ rest) =
        (enhBase μ hax.some ≫ (enhBase μ fxy ≫ enhInv μ fxy hfxy ≫ enhBase μ fxy) ≫
          enhBase μ hyb.some) ≫ evalGPath μ rest := by
      simp only [Category.assoc]
    rw [Category.assoc (enhBase μ hax.some), hmid, enh_fgf, ← enhBase_comp, ← enhBase_comp]
    congr 2
    exact (ht.1 a b).elim _ _
  | r3 hm rest =>
    simp only [evalGPath, evalNFGen]
    set fxy := hm.2.choose
    have hfxy : (⟨_, _, fxy⟩ : Morphism C) ∈ μ := hm.2.choose_spec
    have hfeq : (strictMu_lt hm).2.some = fxy := (ht.1 _ _).elim _ _
    rw [hfeq, ← Category.assoc, ← Category.assoc, Category.assoc (enhInv μ fxy hfxy), enh_gfg]
  | step l _ ih =>
    simp only [evalGPath, ih]

private lemma evalGPath_redStar {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    (μ : Set (Morphism C)) {a b : C} {p q : GPath C μ a b} (h : p.RedStar ht q) :
    evalGPath μ q = evalGPath μ p := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact (evalGPath_red1 ht μ hs).symm.trans ih

private lemma evalGPath_nf {C : Type u} [SmallCategory C] (ht : IsTameCategory C)
    (μ : Set (Morphism C)) {a b : C} (p : GPath C μ a b) :
    evalGPath μ (p.nf ht) = evalGPath μ p :=
  evalGPath_redStar ht μ (p.nf_redStar ht)

private noncomputable def nfToEnhanced {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) :
    NFCat ht μ ⥤ Enhanced C μ where
  obj x := enhObj μ x.obj
  map f := evalGPath μ f.1
  map_id _ := rfl
  map_comp f g := (evalGPath_nf ht μ _).trans (evalGPath_append μ f.1 g.1)

private lemma evalGPath_baseToNF {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) {a b : C} (f : a ⟶ b) :
    evalGPath μ (baseToNF ht μ f).1 = enhBase μ f := by
  by_cases hxy : a = b
  · subst hxy
    have hf0 : f = 𝟙 a := (ht.1 a a).elim f (𝟙 a)
    rw [hf0, baseToNF_id, enhBase_id]; rfl
  · rw [baseToNF_of_ne ht μ f hxy]
    dsimp only [GPath.single, evalGPath, evalNFGen]
    rw [Category.comp_id]
    exact congrArg (enhBase μ) ((ht.1 a b).elim _ _)

private lemma evalGPath_invToNF {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) {a b : C} (f : a ⟶ b)
    (hf : (⟨a, b, f⟩ : Morphism C) ∈ μ) :
    evalGPath μ (invToNF ht μ f hf).1 = enhInv μ f hf := by
  by_cases hxy : a = b
  · subst hxy
    have hf0 : f = 𝟙 a := (ht.1 a a).elim f (𝟙 a)
    subst hf0
    rw [invToNF_self]
    have h1 := enh_fgf μ (𝟙 a) hf
    rw [enhBase_id, Category.id_comp, Category.comp_id] at h1
    exact h1.symm
  · rw [invToNF_of_ne ht μ f hf hxy]
    dsimp only [GPath.single, evalGPath, evalNFGen]
    rw [Category.comp_id]
    have hch : (⟨hxy, f, hf⟩ : StrictMu μ a b).2.choose = f := (ht.1 a b).elim _ _
    have hgen : ∀ (g : a ⟶ b) (hg : (⟨a, b, g⟩ : Morphism C) ∈ μ), g = f →
        enhInv μ g hg = enhInv μ f hf := by
      rintro _ hg rfl; rfl
    exact hgen _ _ hch

private lemma enhancedToNF_comp_nfToEnhanced {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) :
    enhancedToNF ht μ ⋙ nfToEnhanced ht μ = 𝟭 (Enhanced C μ) := by
  apply CategoryTheory.Quotient.lift_unique'
  refine Paths.ext_functor rfl ?_
  intro x y gen
  cases gen with
  | base f =>
    exact (congrArg (fun m => evalGPath μ m.1) (genToNF_toPath_base ht μ f)).trans
      ((evalGPath_baseToNF ht μ f).trans
        ((Category.comp_id (enhBase μ f)).symm.trans (Category.id_comp _).symm))
  | inv f hf =>
    exact (congrArg (fun m => evalGPath μ m.1) (genToNF_toPath_inv ht μ f hf)).trans
      ((evalGPath_invToNF ht μ f hf).trans
        ((Category.comp_id (enhInv μ f hf)).symm.trans (Category.id_comp _).symm))

private lemma evalGPath_toNF {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) {a b : C} (p : GPath C μ a b) :
    ((enhancedToNF ht μ).map (evalGPath μ p) :
      NFCat.mk (ht := ht) (μ := μ) a ⟶ NFCat.mk b).1 = p.nf ht := by
  induction p with
  | nil a =>
    exact (GPath.nf_eq_self (GPath.isIrr_nil ht a)).symm
  | @cons a b d l rest ih =>
    have hcomp : ((enhancedToNF ht μ).map (evalGPath μ (GPath.cons l rest)) :
        NFCat.mk (ht := ht) (μ := μ) a ⟶ NFCat.mk d) =
        ((enhancedToNF ht μ).map (evalNFGen μ l) :
          NFCat.mk (ht := ht) (μ := μ) a ⟶ NFCat.mk b) ≫
        ((enhancedToNF ht μ).map (evalGPath μ rest) :
          NFCat.mk (ht := ht) (μ := μ) b ⟶ NFCat.mk d) :=
      (enhancedToNF ht μ).map_comp (evalNFGen μ l) (evalGPath μ rest)
    have hcomp1 : ((enhancedToNF ht μ).map (evalGPath μ (GPath.cons l rest)) :
        NFCat.mk (ht := ht) (μ := μ) a ⟶ NFCat.mk d).1 =
        GPath.nf ht (GPath.append
          ((enhancedToNF ht μ).map (evalNFGen μ l) :
            NFCat.mk (ht := ht) (μ := μ) a ⟶ NFCat.mk b).1
          ((enhancedToNF ht μ).map (evalGPath μ rest) :
            NFCat.mk (ht := ht) (μ := μ) b ⟶ NFCat.mk d).1) :=
      congrArg Subtype.val hcomp
    rw [hcomp1, ih]
    refine (GPath.nf_append_nf_right ht _ rest).trans ?_
    have hl : ((enhancedToNF ht μ).map (evalNFGen μ l) :
        NFCat.mk (ht := ht) (μ := μ) a ⟶ NFCat.mk b).1 = GPath.single l := by
      cases l with
      | c h =>
        have hs : ((enhancedToNF ht μ).map (evalNFGen μ (.c h)) :
            NFCat.mk (ht := ht) (μ := μ) a ⟶ NFCat.mk b) = baseToNF ht μ h.2.some :=
          genToNF_toPath_base ht μ _
        rw [hs, baseToNF_of_ne ht μ _ h.1]
      | g h =>
        have hs : ((enhancedToNF ht μ).map (evalNFGen μ (.g h)) :
            NFCat.mk (ht := ht) (μ := μ) a ⟶ NFCat.mk b) =
            invToNF ht μ h.2.choose h.2.choose_spec :=
          genToNF_toPath_inv ht μ _ _
        rw [hs, invToNF_of_ne ht μ _ _ h.1]
    exact congrArg (fun q => GPath.nf ht (q.append rest)) hl

private noncomputable def nerveEnhancedIso {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) :
    nerve (Enhanced C μ) ≅ nerve (NFCat ht μ) where
  hom := nerveMap (enhancedToNF ht μ)
  inv := nerveMap (nfToEnhanced ht μ)
  hom_inv_id := by
    have hcomp : nerveMap (enhancedToNF ht μ) ≫ nerveMap (nfToEnhanced ht μ) =
        nerveMap (enhancedToNF ht μ ⋙ nfToEnhanced ht μ) := rfl
    rw [hcomp, enhancedToNF_comp_nfToEnhanced]; rfl
  inv_hom_id := by
    have hcomp : nerveMap (nfToEnhanced ht μ) ≫ nerveMap (enhancedToNF ht μ) =
        nerveMap (nfToEnhanced ht μ ⋙ enhancedToNF ht μ) := rfl
    have heq : nfToEnhanced ht μ ⋙ enhancedToNF ht μ = 𝟭 (NFCat ht μ) := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => ?_)
      refine (Subtype.ext ((evalGPath_toNF ht μ f.1).trans (GPath.nf_eq_self f.2))).trans ?_
      exact (Category.comp_id f).symm.trans (Category.id_comp (f ≫ 𝟙 y)).symm
    rw [hcomp, heq]; rfl

/-- The subcomplex `baseSubcomplex ht μ ≤ nerve (NFCat ht μ)` consisting of simplices whose
morphisms contain no added `g`-generators; it is canonically isomorphic to `nerve C`. -/
private noncomputable def baseSubcomplex {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) :
    (nerve (NFCat ht μ)).Subcomplex where
  obj n := { F : ComposableArrows (NFCat ht μ) (unop n).len |
    ∀ ⦃i j : Fin ((unop n).len + 1)⦄ (φ : i ⟶ j), (F.map φ).1.hasG = false }
  map θ _ hF _ _ φ := hF ((SimplexCategory.toCat.map θ.unop).toFunctor.map φ)

private lemma isIrr_hasG_false_iff {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) {a b : C}
    {w : GPath C μ a b} (hi : w.IsIrr ht) (hg : w.hasG = false) :
    ∃ f : a ⟶ b, (baseToNF ht μ f).1 = w := by
  cases w with
  | nil a => exact ⟨𝟙 a, by rw [baseToNF_id]; rfl⟩
  | @cons a d b l rest =>
    cases l with
    | g _ => simp [GPath.hasG] at hg
    | c h1 =>
      cases rest with
      | nil _ =>
        exact ⟨h1.2.some, by rw [baseToNF_of_ne ht μ _ h1.1]; rfl⟩
      | cons l2 r2 =>
        cases l2 with
        | g _ => simp [GPath.hasG] at hg
        | c h2 => exact (hi _ (GPath.Red1.r1 h1 h2 r2)).elim

private lemma baseToNF_hasG_false {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) {x y : C} (f : x ⟶ y) :
    (baseToNF ht μ f).1.hasG = false := by
  by_cases hxy : x = y
  · subst hxy
    have h1 : f = 𝟙 x := (ht.1 x x).elim f (𝟙 x)
    rw [h1, baseToNF_id]; rfl
  · rw [baseToNF_of_ne ht μ f hxy]; rfl

private noncomputable def nerveBaseIso {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) :
    nerve C ≅ (baseSubcomplex ht μ : SSet.{u}) := by
  refine NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun F => ⟨F ⋙ inclNF ht μ, fun _ _ φ => baseToNF_hasG_false ht μ (F.map φ)⟩
      invFun := fun G =>
        { obj := fun i => (G.1.obj i).obj
          map := fun φ => (isIrr_hasG_false_iff ht μ (G.1.map φ).2 (G.2 φ)).choose
          map_id := fun _ => (ht.1 _ _).elim _ _
          map_comp := fun _ _ => (ht.1 _ _).elim _ _ }
      left_inv := fun _ =>
        CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => (ht.1 _ _).elim _ _)
      right_inv := fun G => Subtype.ext (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ φ =>
        (Subtype.ext (isIrr_hasG_false_iff ht μ (G.1.map φ).2 (G.2 φ)).choose_spec).trans
          ((Category.comp_id (G.1.map φ)).symm.trans (Category.id_comp _).symm))) }) ?_
  intro _ _ _
  ext _
  rfl

/-! ### Part 2: Topological strong deformation retractions and relative cell complexes -/

/-- A morphism `i : Y ⟶ Z` in `TopCat.{u}` admits a strong deformation retraction if there is
a continuous retraction `r : Z ⟶ Y` (`i ≫ r = 𝟙 Y`) and a continuous homotopy
`H : C(Z × unitInterval, Z)` from `id_Z` to `i ∘ r` fixing `i y` for all `y` and `t`. -/
private structure IsTopSDR {Y Z : TopCat.{u}} (i : Y ⟶ Z) where
  r : Z ⟶ Y
  retract : i ≫ r = 𝟙 Y
  H : C(Z × unitInterval, Z)
  h0 : ∀ z : Z, H (z, 0) = z
  h1 : ∀ z : Z, H (z, 1) = i (r z)
  rel : ∀ (y : Y) (t : unitInterval), H (i y, t) = i y

private def topProdAt (Z : TopCat.{u}) (t : unitInterval) : C(Z, Z × unitInterval) :=
  ⟨fun z => (z, t), continuous_id.prodMk continuous_const⟩

private noncomputable def IsTopSDR.homotopyEquiv {Y Z : TopCat.{u}} {i : Y ⟶ Z}
    (s : IsTopSDR i) : ContinuousMap.HomotopyEquiv Z Y where
  toFun := s.r.hom
  invFun := i.hom
  left_inv :=
    ⟨{ toContinuousMap :=
         ⟨fun p => s.H (p.2, unitInterval.symm p.1),
           s.H.continuous.comp
             (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst))⟩
       map_zero_left := fun z => by simpa using s.h1 z
       map_one_left := fun z => by simpa using s.h0 z }⟩
  right_inv :=
    ⟨{ toContinuousMap := ⟨fun p => p.2, continuous_snd⟩
       map_zero_left := fun y => (ConcreteCategory.congr_hom s.retract y).symm
       map_one_left := fun _ => rfl }⟩

private noncomputable def IsTopSDR.ofArrowIso {Y Z Y' Z' : TopCat.{u}}
    {i : Y ⟶ Z} {i' : Y' ⟶ Z'} (eY : Y ≅ Y') (eZ : Z ≅ Z')
    (hw : i ≫ eZ.hom = eY.hom ≫ i') (s : IsTopSDR i) : IsTopSDR i' where
  r := eZ.inv ≫ s.r ≫ eY.hom
  retract := by
    have hw' : i' ≫ eZ.inv = eY.inv ≫ i := by
      rw [← cancel_mono eZ.hom, Category.assoc, eZ.inv_hom_id, Category.comp_id,
        Category.assoc, hw, ← Category.assoc, eY.inv_hom_id, Category.id_comp]
    rw [← Category.assoc, hw', Category.assoc, ← Category.assoc i, s.retract,
      Category.id_comp, eY.inv_hom_id]
  H := eZ.hom.hom.comp (s.H.comp (eZ.inv.hom.prodMap (ContinuousMap.id unitInterval)))
  h0 z := by
    change eZ.hom (s.H (eZ.inv z, 0)) = z
    rw [s.h0]
    exact ConcreteCategory.congr_hom eZ.inv_hom_id z
  h1 z := by
    change eZ.hom (s.H (eZ.inv z, 1)) = i' (eY.hom (s.r (eZ.inv z)))
    rw [s.h1]
    exact ConcreteCategory.congr_hom hw (s.r (eZ.inv z))
  rel y t := by
    change eZ.hom (s.H (eZ.inv (i' y), t)) = i' y
    have h1 : eZ.inv (i' y) = i (eY.inv y) := by
      have := ConcreteCategory.congr_hom hw (eY.inv y)
      dsimp at this
      have hy : eY.hom (eY.inv y) = y := ConcreteCategory.congr_hom eY.inv_hom_id y
      rw [hy] at this
      have := congrArg eZ.inv this
      have hz : eZ.inv (eZ.hom (i (eY.inv y))) = i (eY.inv y) :=
        ConcreteCategory.congr_hom eZ.hom_inv_id _
      exact this.symm.trans hz
    rw [h1, s.rel]
    have := ConcreteCategory.congr_hom hw (eY.inv y)
    dsimp at this
    have hy : eY.hom (eY.inv y) = y := ConcreteCategory.congr_hom eY.inv_hom_id y
    rwa [hy] at this

/-- Closed-form strong deformation retraction of `stdSimplex ℝ (Fin (n + 2))` onto its `k`-th
horn `{ x | ∃ j ≠ k, x j = 0 }`: subtract `m(x) = min_{j ≠ k} x_j` from every `j ≠ k` and add
`(n + 1) * m(x)` to coordinate `k`. -/
private noncomputable def hornMin (n : ℕ) (k : Fin (n + 2))
    (x : stdSimplex ℝ (Fin (n + 2))) : ℝ :=
  (Finset.univ.erase k).inf'
    ⟨if (0 : Fin (n + 2)) = k then 1 else 0, by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      split_ifs with h
      · rw [← h]; intro h01; exact absurd (congrArg Fin.val h01) (by simp)
      · exact h⟩
    (fun j => x.1 j)

private lemma hornMin_nonneg (n : ℕ) (k : Fin (n + 2))
    (x : stdSimplex ℝ (Fin (n + 2))) : 0 ≤ hornMin n k x :=
  Finset.le_inf' _ _ fun j _ => x.2.1 j

private lemma hornMin_le (n : ℕ) (k : Fin (n + 2))
    (x : stdSimplex ℝ (Fin (n + 2))) {j : Fin (n + 2)} (hj : j ≠ k) :
    hornMin n k x ≤ x.1 j :=
  Finset.inf'_le _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

private lemma hornMin_exists_eq (n : ℕ) (k : Fin (n + 2))
    (x : stdSimplex ℝ (Fin (n + 2))) :
    ∃ j : Fin (n + 2), j ≠ k ∧ hornMin n k x = x.1 j := by
  rcases Finset.exists_mem_eq_inf'
    (s := Finset.univ.erase k)
    ⟨if (0 : Fin (n + 2)) = k then 1 else 0, by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      split_ifs with h
      · rw [← h]; intro h01; exact absurd (congrArg Fin.val h01) (by simp)
      · exact h⟩
    (fun j => x.1 j) with ⟨j, hj, heq⟩
  exact ⟨j, (Finset.mem_erase.1 hj).1, heq⟩

private lemma continuous_hornMin (n : ℕ) (k : Fin (n + 2)) :
    Continuous (hornMin n k) :=
  Continuous.finset_inf'_apply _ fun j _ =>
    (continuous_apply j).comp continuous_subtype_val

private noncomputable def hornRetractTop (n : ℕ) (k : Fin (n + 2))
    (x : stdSimplex ℝ (Fin (n + 2))) : stdSimplex ℝ (Fin (n + 2)) :=
  let m := hornMin n k x
  ⟨fun j => if j = k then x.1 j + ((n : ℝ) + 1) * m else x.1 j - m, by
    have hm0 : 0 ≤ m := hornMin_nonneg n k x
    refine ⟨fun j => ?_, ?_⟩
    · dsimp
      split_ifs with hjk
      · have hx : 0 ≤ x.1 j := x.2.1 j
        positivity
      · exact sub_nonneg.2 (hornMin_le n k x hjk)
    · dsimp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [if_true]
      have her : ∑ j ∈ Finset.univ.erase k,
          (if j = k then x.1 j + ((n : ℝ) + 1) * m else x.1 j - m) =
          (∑ j ∈ Finset.univ.erase k, x.1 j) - ((n : ℝ) + 1) * m := by
        trans ∑ j ∈ Finset.univ.erase k, (x.1 j - m)
        · exact Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.1 hj).1
        · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.erase k).card : ℝ) = (n : ℝ) + 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
            have h2 : n + 2 - 1 = n + 1 := by omega
            rw [h2]; push_cast; ring
          rw [hcard]
      rw [her]
      have htot : x.1 k + ∑ j ∈ Finset.univ.erase k, x.1 j = 1 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ k)]; exact x.2.2
      linarith⟩

private lemma continuous_hornRetractTop (n : ℕ) (k : Fin (n + 2)) :
    Continuous (hornRetractTop n k) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  have hm := continuous_hornMin n k
  have hxj : Continuous (fun x : stdSimplex ℝ (Fin (n + 2)) => x.1 j) :=
    (continuous_apply j).comp continuous_subtype_val
  by_cases hjk : j = k
  · have hcont : Continuous (fun x : stdSimplex ℝ (Fin (n + 2)) =>
        x.1 j + ((n : ℝ) + 1) * hornMin n k x) :=
      hxj.add (continuous_const.mul hm)
    simpa only [hornRetractTop, if_pos hjk] using hcont
  · have hcont : Continuous (fun x : stdSimplex ℝ (Fin (n + 2)) =>
        x.1 j - hornMin n k x) :=
      hxj.sub hm
    simpa only [hornRetractTop, if_neg hjk] using hcont

private lemma hornRetractTop_eq_self_of_zero {n : ℕ} {k j : Fin (n + 2)} (hjk : j ≠ k)
    {x : stdSimplex ℝ (Fin (n + 2))} (hx : x.1 j = 0) :
    hornRetractTop n k x = x := by
  have hm : hornMin n k x = 0 :=
    le_antisymm (by simpa [hx] using hornMin_le n k x hjk) (hornMin_nonneg n k x)
  ext i
  simp [hornRetractTop, hm]

private lemma hornRetractTop_exists_zero (n : ℕ) (k : Fin (n + 2))
    (x : stdSimplex ℝ (Fin (n + 2))) :
    ∃ j : Fin (n + 2), j ≠ k ∧ (hornRetractTop n k x).1 j = 0 := by
  rcases hornMin_exists_eq n k x with ⟨j, hjk, hm⟩
  refine ⟨j, hjk, ?_⟩
  simp [hornRetractTop, hjk, hm]

private noncomputable def hornHomotopyTop (n : ℕ) (k : Fin (n + 2))
    (p : stdSimplex ℝ (Fin (n + 2)) × unitInterval) : stdSimplex ℝ (Fin (n + 2)) :=
  let t : ℝ := p.2.1
  ⟨fun j => (1 - t) * p.1.1 j + t * (hornRetractTop n k p.1).1 j, by
    have ht0 : 0 ≤ t := p.2.2.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 p.2.2.2
    refine ⟨fun j => add_nonneg (mul_nonneg ht1 (p.1.2.1 j))
      (mul_nonneg ht0 ((hornRetractTop n k p.1).2.1 j)), ?_⟩
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, p.1.2.2, (hornRetractTop n k p.1).2.2]
    ring⟩

private lemma continuous_hornHomotopyTop (n : ℕ) (k : Fin (n + 2)) :
    Continuous (hornHomotopyTop n k) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  have ht : Continuous (fun p : stdSimplex ℝ (Fin (n + 2)) × unitInterval => (p.2.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hx : Continuous (fun p : stdSimplex ℝ (Fin (n + 2)) × unitInterval => p.1.1 j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
  have hr : Continuous (fun p : stdSimplex ℝ (Fin (n + 2)) × unitInterval =>
      (hornRetractTop n k p.1).1 j) :=
    (continuous_apply j).comp
      (continuous_subtype_val.comp ((continuous_hornRetractTop n k).comp continuous_fst))
  exact ((continuous_const.sub ht).mul hx).add (ht.mul hr)

/-- Drop the `j`-th coordinate of a point of `stdSimplex ℝ (Fin (n + 2))` with `y j = 0`. -/
private def stdSimplexDrop {n : ℕ} (j : Fin (n + 2))
    (y : { y : stdSimplex ℝ (Fin (n + 2)) // y.1 j = 0 }) :
    stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun m => y.1.1 (j.succAbove m), by
    refine ⟨fun m => y.1.2.1 _, ?_⟩
    have h := Fin.sum_univ_succAbove (fun i => y.1.1 i) j
    rw [y.1.2.2, y.2, zero_add] at h
    exact h.symm⟩

private lemma continuous_stdSimplexDrop {n : ℕ} (j : Fin (n + 2)) :
    Continuous (stdSimplexDrop j) := by
  refine Continuous.subtype_mk (continuous_pi fun m => ?_) _
  exact (continuous_apply (j.succAbove m)).comp (continuous_subtype_val.comp continuous_subtype_val)

private lemma stdSimplex_map_δ_apply {n : ℕ} (j : Fin (n + 2))
    (z : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 2)) :
    (stdSimplex.map (SimplexCategory.δ j) z).1 i =
      ∑ m ∈ Finset.univ.filter (fun m : Fin (n + 1) => j.succAbove m = i), z.1 m := by
  simp only [stdSimplex.map, Subtype.coe_mk, FunOnFinite.linearMap_apply_apply]
  rfl

private lemma stdSimplex_map_δ_self {n : ℕ} (j : Fin (n + 2))
    (z : stdSimplex ℝ (Fin (n + 1))) :
    (stdSimplex.map (SimplexCategory.δ j) z).1 j = 0 := by
  rw [stdSimplex_map_δ_apply]
  exact Finset.sum_eq_zero fun m hm =>
    (Fin.succAbove_ne j m (Finset.mem_filter.1 hm).2).elim

private lemma stdSimplex_map_δ_drop {n : ℕ} (j : Fin (n + 2))
    (y : { y : stdSimplex ℝ (Fin (n + 2)) // y.1 j = 0 }) :
    stdSimplex.map (SimplexCategory.δ j) (stdSimplexDrop j y) = y.1 := by
  apply Subtype.ext
  funext i
  rw [stdSimplex_map_δ_apply]
  by_cases hij : i = j
  · rw [hij, y.2]
    exact Finset.sum_eq_zero fun m hm =>
      (Fin.succAbove_ne j m (Finset.mem_filter.1 hm).2).elim
  · rcases Fin.exists_succAbove_eq hij with ⟨m₀, hm₀⟩
    have hflt : Finset.univ.filter (fun m : Fin (n + 1) => j.succAbove m = i) = {m₀} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Fin.succAbove_right_injective (h.trans hm₀.symm), fun h => h ▸ hm₀⟩
    rw [hflt, Finset.sum_singleton]
    exact congrArg y.1.1 hm₀

private lemma stdSimplexDrop_map_δ {n : ℕ} (j : Fin (n + 2))
    (z : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplexDrop j ⟨stdSimplex.map (SimplexCategory.δ j) z,
      stdSimplex_map_δ_self j z⟩ = z := by
  ext m₀
  change (stdSimplex.map (SimplexCategory.δ j) z).1 (j.succAbove m₀) = z.1 m₀
  rw [stdSimplex_map_δ_apply]
  have hflt : Finset.univ.filter (fun m : Fin (n + 1) => j.succAbove m = j.succAbove m₀) = {m₀} :=
    by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => Fin.succAbove_right_injective h, fun h => h ▸ rfl⟩
  rw [hflt, Finset.sum_singleton]

private def hornFaceIncl {n : ℕ} (k : Fin (n + 2)) (j : Fin (n + 2)) (hjk : j ≠ k) :
    (SSet.stdSimplex.obj (SimplexCategory.mk n) : SSet.{u}) ⟶
      (SSet.horn.{u} (n + 1) k : SSet.{u}) :=
  SSet.yonedaEquiv.symm ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), by
    rw [← SSet.Subcomplex.ofSimplex_le_iff, SSet.subcomplex_le_horn_iff,
      ← SSet.stdSimplex.face_singleton_compl]
    intro hle
    have hsub := (SSet.stdSimplex.face_le_face_iff ({k}ᶜ : Finset (Fin (n + 2)))
      ({j}ᶜ : Finset (Fin (n + 2)))).1 hle
    have hj : j ∈ ({j}ᶜ : Finset (Fin (n + 2))) :=
      hsub (Finset.mem_compl.2 (Finset.notMem_singleton.2 hjk))
    exact Finset.notMem_singleton.1 (Finset.mem_compl.1 hj) rfl⟩

private lemma hornFaceIncl_ι {n : ℕ} (k j : Fin (n + 2)) (hjk : j ≠ k) :
    hornFaceIncl.{u} k j hjk ≫ (SSet.horn.{u} (n + 1) k).ι = SSet.stdSimplex.δ j := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  rfl

/-- Compatibility of face realizations on the intersection `{ y j₁ = 0 ∧ y j₂ = 0 }`. -/
private lemma hornFaceIncl_compat {n : ℕ} (k : Fin (n + 2))
    {j₁ j₂ : Fin (n + 2)} (hj₁ : j₁ ≠ k) (hj₂ : j₂ ≠ k)
    (y : stdSimplex ℝ (Fin (n + 2))) (hy₁ : y.1 j₁ = 0) (hy₂ : y.1 j₂ = 0) :
    SSet.toTop.map (hornFaceIncl.{u} k j₁ hj₁)
      ((SimplexCategory.mk (n)).toTopHomeo.symm (stdSimplexDrop j₁ ⟨y, hy₁⟩)) =
    SSet.toTop.map (hornFaceIncl.{u} k j₂ hj₂)
      ((SimplexCategory.mk (n)).toTopHomeo.symm (stdSimplexDrop j₂ ⟨y, hy₂⟩)) := by
  by_cases heq : j₁ = j₂
  · subst heq; rfl
  · cases n with
    | zero =>
      exfalso
      have hsum := y.2.2
      rw [Fin.sum_univ_two] at hsum
      fin_cases j₁ <;> fin_cases j₂
      · exact heq rfl
      · dsimp at hy₁ hy₂; linarith
      · dsimp at hy₁ hy₂; linarith
      · exact heq rfl
    | succ m =>
      wlog hlt : j₁ < j₂ generalizing j₁ j₂ hj₁ hj₂ hy₁ hy₂
      · exact (this hj₂ hj₁ hy₂ hy₁ (fun h => heq h.symm)
          (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq))).symm
      rcases Fin.exists_succAbove_eq (ne_of_gt hlt) with ⟨p, hp⟩
      rcases Fin.exists_succAbove_eq (ne_of_lt hlt) with ⟨q, hq⟩
      have hcomm : SimplexCategory.δ p ≫ SimplexCategory.δ j₁ =
          SimplexCategory.δ q ≫ SimplexCategory.δ j₂ := by
        have hne₁ : ∀ x : Fin (m + 1), j₁.succAbove (p.succAbove x) ≠ j₁ :=
          fun _ => Fin.succAbove_ne _ _
        have hne₂ : ∀ x : Fin (m + 1), j₁.succAbove (p.succAbove x) ≠ j₂ := fun x hx =>
          Fin.succAbove_ne p x (Fin.succAbove_right_injective (hx.trans hp.symm))
        have hne₃ : ∀ x : Fin (m + 1), j₂.succAbove (q.succAbove x) ≠ j₂ :=
          fun _ => Fin.succAbove_ne _ _
        have hne₄ : ∀ x : Fin (m + 1), j₂.succAbove (q.succAbove x) ≠ j₁ := fun x hx =>
          Fin.succAbove_ne q x (Fin.succAbove_right_injective (hx.trans hq.symm))
        have hrg : Set.range (fun x : Fin (m + 1) => j₁.succAbove (p.succAbove x)) =
            Set.range (fun x : Fin (m + 1) => j₂.succAbove (q.succAbove x)) := by
          ext z
          constructor
          · rintro ⟨x, rfl⟩
            rcases Fin.exists_succAbove_eq (hne₂ x) with ⟨u, hu⟩
            have huq : u ≠ q := fun h => hne₁ x (hu.symm.trans (h ▸ hq))
            rcases Fin.exists_succAbove_eq huq with ⟨v, hv⟩
            exact ⟨v, (congrArg j₂.succAbove hv).trans hu⟩
          · rintro ⟨x, rfl⟩
            rcases Fin.exists_succAbove_eq (hne₄ x) with ⟨u, hu⟩
            have hup : u ≠ p := fun h => hne₃ x (hu.symm.trans (h ▸ hp))
            rcases Fin.exists_succAbove_eq hup with ⟨v, hv⟩
            exact ⟨v, (congrArg j₁.succAbove hv).trans hu⟩
        have hsm₁ : StrictMono (fun x : Fin (m + 1) => j₁.succAbove (p.succAbove x)) :=
          (Fin.strictMono_succAbove j₁).comp (Fin.strictMono_succAbove p)
        have hsm₂ : StrictMono (fun x : Fin (m + 1) => j₂.succAbove (q.succAbove x)) :=
          (Fin.strictMono_succAbove j₂).comp (Fin.strictMono_succAbove q)
        have hfun := (StrictMono.range_inj hsm₁ hsm₂).1 hrg
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        exact hfun
      have hsset : SSet.stdSimplex.δ p ≫ hornFaceIncl.{u} k j₁ hj₁ =
          SSet.stdSimplex.δ q ≫ hornFaceIncl.{u} k j₂ hj₂ := by
        rw [← cancel_mono (SSet.horn.{u} (m + 2) k).ι, Category.assoc, Category.assoc,
          hornFaceIncl_ι, hornFaceIncl_ι]
        change SSet.stdSimplex.map (SimplexCategory.δ p) ≫
            SSet.stdSimplex.map (SimplexCategory.δ j₁) =
          SSet.stdSimplex.map (SimplexCategory.δ q) ≫
            SSet.stdSimplex.map (SimplexCategory.δ j₂)
        rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp, hcomm]
      let z₁ := stdSimplexDrop j₁ ⟨y, hy₁⟩
      have hz₁p : z₁.1 p = 0 := by change y.1 (j₁.succAbove p) = 0; rw [hp]; exact hy₂
      let w : stdSimplex ℝ (Fin (m + 1)) := stdSimplexDrop p ⟨z₁, hz₁p⟩
      have hw₁ : stdSimplex.map (SimplexCategory.δ p) w = z₁ :=
        stdSimplex_map_δ_drop p ⟨z₁, hz₁p⟩
      have hw₂ : stdSimplex.map (SimplexCategory.δ q) w = stdSimplexDrop j₂ ⟨y, hy₂⟩ := by
        have hinj : Function.Injective (stdSimplex.map (SimplexCategory.δ j₂)) := fun a b hab => by
          have ha := stdSimplexDrop_map_δ j₂ a
          have hb := stdSimplexDrop_map_δ j₂ b
          have hsub : (⟨stdSimplex.map (SimplexCategory.δ j₂) a, stdSimplex_map_δ_self j₂ a⟩ :
              { u : stdSimplex ℝ (Fin (m + 3)) // u.1 j₂ = 0 }) =
              ⟨stdSimplex.map (SimplexCategory.δ j₂) b, stdSimplex_map_δ_self j₂ b⟩ :=
            Subtype.ext hab
          exact ha.symm.trans ((congrArg (stdSimplexDrop j₂) hsub).trans hb)
        apply hinj
        rw [stdSimplex_map_δ_drop]
        have hcomp : ∀ {a b d : SimplexCategory} (f₁ : a ⟶ b) (f₂ : b ⟶ d)
            (u : stdSimplex ℝ (Fin (a.len + 1))),
            stdSimplex.map f₂ (stdSimplex.map f₁ u) = stdSimplex.map (f₁ ≫ f₂) u := by
          intro a b d f₁ f₂ u
          have h1 := SimplexCategory.toTopHomeo_naturality_apply.{0} (f₁ ≫ f₂)
            (a.toTopHomeo.symm u)
          rw [SSet.stdSimplex.map_comp, SSet.toTop.map_comp, TopCat.comp_app,
            SimplexCategory.toTopHomeo_naturality_apply,
            SimplexCategory.toTopHomeo_naturality_apply, Homeomorph.apply_symm_apply] at h1
          exact h1
        rw [hcomp, ← hcomm, ← hcomp, hw₁, stdSimplex_map_δ_drop]
      have hsym₁ := SimplexCategory.toTopHomeo_symm_naturality_apply.{u}
        (SimplexCategory.δ p) w
      have hsym₂ := SimplexCategory.toTopHomeo_symm_naturality_apply.{u}
        (SimplexCategory.δ q) w
      have hl₁ : (SimplexCategory.mk (m + 1)).toTopHomeo.symm z₁ =
          SSet.toTop.map (SSet.stdSimplex.δ p) ((SimplexCategory.mk m).toTopHomeo.symm w) := by
        rw [← hw₁]; exact hsym₁
      have hl₂ : (SimplexCategory.mk (m + 1)).toTopHomeo.symm (stdSimplexDrop j₂ ⟨y, hy₂⟩) =
          SSet.toTop.map (SSet.stdSimplex.δ q) ((SimplexCategory.mk m).toTopHomeo.symm w) := by
        rw [← hw₂]; exact hsym₂
      have hmid := ConcreteCategory.congr_hom (SSet.toTop.congr_map hsset)
        ((SimplexCategory.mk m).toTopHomeo.symm w)
      rw [SSet.toTop.map_comp, SSet.toTop.map_comp] at hmid
      exact (congrArg (SSet.toTop.map (hornFaceIncl.{u} k j₁ hj₁)) hl₁).trans
        (hmid.trans (congrArg (SSet.toTop.map (hornFaceIncl.{u} k j₂ hj₂)) hl₂).symm)

/-- Every horn inclusion `(SSet.horn (n + 1) k).ι : Λ[n + 1,
  k] ⟶ (SSet.stdSimplex.obj (SimplexCategory.mk (n + 1)))` realizes to a strong
deformation retraction in `TopCat.{u}`. -/
private noncomputable def horn_isTopSDR (n : ℕ) (k : Fin (n + 2)) :
    IsTopSDR (SSet.toTop.map (SSet.horn.{u} (n + 1) k).ι) := by
  let idx := { j : Fin (n + 2) // j ≠ k }
  let S : idx → Set (stdSimplex ℝ (Fin (n + 2))) :=
    fun j => { x | (hornRetractTop n k x).1 j.1 = 0 }
  have hS_closed : ∀ j : idx, IsClosed (S j) := fun j =>
    isClosed_eq ((continuous_apply j.1).comp
      (continuous_subtype_val.comp (continuous_hornRetractTop n k))) continuous_const
  have hS_cover : ∀ x : stdSimplex ℝ (Fin (n + 2)), ∃ j : idx, x ∈ S j := fun x => by
    rcases hornRetractTop_exists_zero n k x with ⟨j, hjk, hj0⟩
    exact ⟨⟨j, hjk⟩, hj0⟩
  let piece : ∀ j : idx, S j → SSet.toTop.obj (SSet.horn.{u} (n + 1) k : SSet.{u}) :=
    fun j x => SSet.toTop.map (hornFaceIncl.{u} k j.1 j.2)
      ((SimplexCategory.mk (n)).toTopHomeo.symm (stdSimplexDrop j.1 ⟨hornRetractTop n k x.1, x.2⟩))
  have hpiece_cont : ∀ j : idx, Continuous (piece j) := fun j => by
    refine (SSet.toTop.map (hornFaceIncl.{u} k j.1 j.2)).hom.continuous.comp ?_
    refine (SimplexCategory.mk (n)).toTopHomeo.symm.continuous.comp ?_
    refine (continuous_stdSimplexDrop j.1).comp ?_
    exact Continuous.subtype_mk ((continuous_hornRetractTop n k).comp continuous_subtype_val) _
  let rTop : stdSimplex ℝ (Fin (n + 2)) → SSet.toTop.obj (SSet.horn.{u} (n + 1) k : SSet.{u}) :=
    fun x => piece (hS_cover x).choose ⟨x, (hS_cover x).choose_spec⟩
  have hrTop_eq : ∀ (j : idx) (x : stdSimplex ℝ (Fin (n + 2))) (hx : x ∈ S j),
      rTop x = piece j ⟨x, hx⟩ := fun j x hx =>
    hornFaceIncl_compat k (hS_cover x).choose.2 j.2 (hornRetractTop n k x)
      (hS_cover x).choose_spec hx
  have hrTop_cont : Continuous rTop := by
    rw [continuous_iff_isClosed]
    intro F hF
    have hunion : rTop ⁻¹' F =
        ⋃ j : idx, Subtype.val '' (piece j ⁻¹' F) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hx
        rcases hS_cover x with ⟨j, hj⟩
        exact ⟨j, ⟨x, hj⟩, by rwa [← hrTop_eq j x hj], rfl⟩
      · rintro ⟨j, ⟨x', hj⟩, hpx, rfl⟩
        change rTop x' ∈ F
        rw [hrTop_eq j x' hj]
        exact hpx
    rw [hunion]
    refine isClosed_iUnion_of_finite fun j => ?_
    exact (hS_closed j).isClosedMap_subtype_val _ (hF.preimage (hpiece_cont j))
  have hrTop_ι : ∀ x : stdSimplex ℝ (Fin (n + 2)),
      (SimplexCategory.mk (n + 1)).toTopHomeo
        (SSet.toTop.map (SSet.horn.{u} (n + 1) k).ι (rTop x)) =
        hornRetractTop n k x := fun x => by
    set j := (hS_cover x).choose
    set hj : x ∈ S j := (hS_cover x).choose_spec
    change (SimplexCategory.mk (n + 1)).toTopHomeo
      ((SSet.toTop.map (hornFaceIncl.{u} k j.1 j.2) ≫
        SSet.toTop.map (SSet.horn.{u} (n + 1) k).ι)
        ((SimplexCategory.mk n).toTopHomeo.symm
          (stdSimplexDrop j.1 ⟨hornRetractTop n k x, hj⟩))) = _
    rw [← Functor.map_comp, hornFaceIncl_ι]
    have hnat := SimplexCategory.toTopHomeo_naturality_apply.{u} (SimplexCategory.δ j.1)
      ((SimplexCategory.mk n).toTopHomeo.symm (stdSimplexDrop j.1 ⟨hornRetractTop n k x, hj⟩))
    exact hnat.trans (by rw [Homeomorph.apply_symm_apply, stdSimplex_map_δ_drop])
  let rMap : SSet.toTop.obj (SSet.stdSimplex.obj (SimplexCategory.mk (n + 1)) : SSet.{u}) ⟶
      SSet.toTop.obj (SSet.horn.{u} (n + 1) k : SSet.{u}) :=
    TopCat.ofHom ⟨rTop ∘ (SimplexCategory.mk (n + 1)).toTopHomeo,
      hrTop_cont.comp (SimplexCategory.mk (n + 1)).toTopHomeo.continuous⟩
  have hface_ret : ∀ j : idx,
      SSet.toTop.map (hornFaceIncl.{u} k j.1 j.2) ≫
        SSet.toTop.map (SSet.horn.{u} (n + 1) k).ι ≫ rMap =
      SSet.toTop.map (hornFaceIncl.{u} k j.1 j.2) := fun j => by
    rw [← Category.assoc, ← Functor.map_comp, hornFaceIncl_ι]
    ext w
    have hnot := SimplexCategory.toTopHomeo_naturality_apply.{u} (SimplexCategory.δ j.1) w
    change rTop ((SimplexCategory.mk (n + 1)).toTopHomeo
      (SSet.toTop.map (SSet.stdSimplex.map (SimplexCategory.δ j.1)) w)) = _
    rw [hnot]
    set z := (SimplexCategory.mk n).toTopHomeo w
    have hz0 : (stdSimplex.map (SimplexCategory.δ j.1) z).1 j.1 = 0 :=
      stdSimplex_map_δ_self j.1 z
    have hret : hornRetractTop n k (stdSimplex.map (SimplexCategory.δ j.1) z) =
        stdSimplex.map (SimplexCategory.δ j.1) z :=
      hornRetractTop_eq_self_of_zero j.2 hz0
    have hmem : stdSimplex.map (SimplexCategory.δ j.1) z ∈ S j := by
      change (hornRetractTop n k _).1 j.1 = 0; rw [hret]; exact hz0
    rw [hrTop_eq j _ hmem]
    dsimp [piece]
    have hdrop : stdSimplexDrop j.1
        ⟨hornRetractTop n k (stdSimplex.map (SimplexCategory.δ j.1) z), hmem⟩ = z := by
      have hsub : (⟨hornRetractTop n k (stdSimplex.map (SimplexCategory.δ j.1) z), hmem⟩ :
          { u : stdSimplex ℝ (Fin (n + 2)) // u.1 j.1 = 0 }) =
          ⟨stdSimplex.map (SimplexCategory.δ j.1) z, hz0⟩ := Subtype.ext hret
      rw [hsub]
      exact stdSimplexDrop_map_δ j.1 z
    rw [hdrop, Homeomorph.symm_apply_apply]
  have hretract : SSet.toTop.map (SSet.horn.{u} (n + 1) k).ι ≫ rMap = 𝟙 _ := by
    apply (sSetTopAdj.{u}.homEquiv _ _).injective
    have hlhs : ∀ j : idx, hornFaceIncl.{u} k j.1 j.2 ≫
        sSetTopAdj.{u}.homEquiv _ _
          (SSet.toTop.map (SSet.horn.{u} (n + 1) k).ι ≫ rMap) =
        hornFaceIncl.{u} k j.1 j.2 ≫ sSetTopAdj.{u}.homEquiv _ _ (𝟙 _) := fun j => by
      rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left,
        hface_ret j, Category.comp_id]
    ext ⟨m⟩ ⟨σ, hσ⟩
    obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective σ
    have hnot : ¬ ({k}ᶜ : Set (Fin (n + 2))) ⊆ Set.range θ.toOrderHom := by
      have h1 := hσ
      rw [← SSet.Subcomplex.ofSimplex_le_iff, SSet.subcomplex_le_horn_iff] at h1
      intro hsub
      apply h1
      intro ⟨d⟩ τ hτ
      obtain ⟨α, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective τ
      have hα : Set.range α.toOrderHom ⊆ ({k}ᶜ : Set (Fin (n + 2))) := by
        simpa [SSet.stdSimplex.face_obj] using hτ
      have hαr : ∀ a : Fin (d.len + 1), ∃ b : Fin (m.len + 1), θ.toOrderHom b = α.toOrderHom a :=
        fun a => hsub (hα ⟨a, rfl⟩)
      let βFun : Fin (d.len + 1) → Fin (m.len + 1) := fun a =>
        Finset.min' (Finset.univ.filter (fun b => θ.toOrderHom b = α.toOrderHom a))
          ⟨(hαr a).choose, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hαr a).choose_spec⟩⟩
      have hβ : ∀ a, θ.toOrderHom (βFun a) = α.toOrderHom a := fun a =>
        (Finset.mem_filter.1 (Finset.min'_mem
          (Finset.univ.filter (fun b => θ.toOrderHom b = α.toOrderHom a))
          ⟨(hαr a).choose, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hαr a).choose_spec⟩⟩)).2
      let β : d ⟶ m := SimplexCategory.Hom.mk
        { toFun := βFun
          monotone' := fun a₁ a₂ ha => by
            by_contra hlt
            have hlt' : βFun a₂ < βFun a₁ := lt_of_not_ge hlt
            have hle1 : θ.toOrderHom (βFun a₂) ≤ θ.toOrderHom (βFun a₁) :=
              θ.toOrderHom.monotone (le_of_lt hlt')
            have hle2 : θ.toOrderHom (βFun a₁) ≤ θ.toOrderHom (βFun a₂) := by
              rw [hβ, hβ]; exact α.toOrderHom.monotone ha
            have heq : θ.toOrderHom (βFun a₂) = α.toOrderHom a₁ :=
              le_antisymm hle1 hle2 |>.trans (hβ a₁)
            have hmin : βFun a₁ ≤ βFun a₂ :=
              Finset.min'_le
                (Finset.univ.filter (fun b => θ.toOrderHom b = α.toOrderHom a₁))
                (βFun a₂) (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩)
            exact not_le_of_gt hlt' hmin }
      have hβα : β ≫ θ = α := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; exact hβ a
      exact ⟨β.op, SSet.stdSimplex.objEquiv.injective hβα⟩
    have hexj : ∃ j : Fin (n + 2), j ≠ k ∧ j ∉ Set.range θ.toOrderHom := by
      by_contra hall
      exact hnot fun a ha => by
        by_contra har
        exact hall ⟨a, ha, har⟩
    rcases hexj with ⟨j, hjk, hjr⟩
    let liftFun : Fin (m.len + 1) → Fin (n + 1) := fun a =>
      (Fin.exists_succAbove_eq (show θ.toOrderHom a ≠ j from fun h => hjr ⟨a, h⟩)).choose
    have hlift : ∀ a, j.succAbove (liftFun a) = θ.toOrderHom a := fun a =>
      (Fin.exists_succAbove_eq (show θ.toOrderHom a ≠ j from fun h => hjr ⟨a, h⟩)).choose_spec
    let ψ : m ⟶ (SimplexCategory.mk (n)) := SimplexCategory.Hom.mk
      { toFun := liftFun
        monotone' := fun a b hab =>
          (Fin.strictMono_succAbove j).le_iff_le.1 (by
            rw [hlift, hlift]; exact θ.toOrderHom.monotone hab) }
    have hθ : ψ ≫ SimplexCategory.δ j = θ := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; exact hlift a
    have himg : (hornFaceIncl.{u} k j hjk).app (op m) (SSet.stdSimplex.objEquiv.symm ψ) =
        ⟨SSet.stdSimplex.objEquiv.symm θ, hσ⟩ := by
      apply Subtype.ext
      have h1 := congrFun (congrArg (fun f => f.app (op m)) (hornFaceIncl_ι.{u} k j hjk))
        (SSet.stdSimplex.objEquiv.symm ψ)
      exact h1.trans (SSet.stdSimplex.objEquiv.injective hθ)
    rw [← himg]
    exact congrFun (congrArg (fun f => f.app (op m)) (hlhs ⟨j, hjk⟩))
      (SSet.stdSimplex.objEquiv.symm ψ)
  let HMap : C(SSet.toTop.obj ((SSet.stdSimplex.obj (SimplexCategory.mk (n + 1))) : SSet.{u}) ×
    unitInterval,
      SSet.toTop.obj ((SSet.stdSimplex.obj (SimplexCategory.mk (n + 1))) : SSet.{u})) :=
    ⟨fun p => (SimplexCategory.mk (n + 1)).toTopHomeo.symm (hornHomotopyTop n k
      ((SimplexCategory.mk (n + 1)).toTopHomeo p.1, p.2)),
      (SimplexCategory.mk (n + 1)).toTopHomeo.symm.continuous.comp ((continuous_hornHomotopyTop n
        k).comp
        (((SimplexCategory.mk (n + 1)).toTopHomeo.continuous.comp continuous_fst).prodMk
          continuous_snd))⟩
  refine
    { r := rMap
      retract := hretract
      H := HMap
      h0 := fun z => by
        apply (SimplexCategory.mk (n + 1)).toTopHomeo.injective
        simp only [HMap, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
        ext i; simp [hornHomotopyTop]
      h1 := fun z => by
        apply (SimplexCategory.mk (n + 1)).toTopHomeo.injective
        simp only [HMap, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
        rw [show SSet.toTop.map (SSet.horn.{u} (n + 1) k).ι (rMap z) =
          SSet.toTop.map (SSet.horn.{u} (n + 1) k).ι (rTop ((SimplexCategory.mk (n + 1)).toTopHomeo
            z)) from rfl,
          hrTop_ι]
        ext i; simp [hornHomotopyTop]
      rel := fun y t => by
        apply (SimplexCategory.mk (n + 1)).toTopHomeo.injective
        simp only [HMap, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
        have hyfix : hornRetractTop n k
            ((SimplexCategory.mk (n + 1)).toTopHomeo (SSet.toTop.map (SSet.horn.{u} (n + 1) k).ι
              y)) =
            (SimplexCategory.mk (n + 1)).toTopHomeo (SSet.toTop.map (SSet.horn.{u} (n + 1) k).ι y)
              := by
          have hyr : rMap (SSet.toTop.map (SSet.horn.{u} (n + 1) k).ι y) = y :=
            ConcreteCategory.congr_hom hretract y
          rw [← hrTop_ι ((SimplexCategory.mk (n + 1)).toTopHomeo (SSet.toTop.map (SSet.horn.{u} (n
            + 1) k).ι y))]
          exact congrArg (fun u => (SimplexCategory.mk (n + 1)).toTopHomeo
            (SSet.toTop.map (SSet.horn.{u} (n + 1) k).ι u)) hyr
        ext i
        simp only [hornHomotopyTop, hyfix]
        ring }

/-- Stability of `IsTopSDR` under arbitrary coproducts in `TopCat.{u}`. -/
private noncomputable def IsTopSDR.ofCofan {α : Type u} {A B : α → TopCat.{u}}
    {m : ∀ a, A a ⟶ B a} (sm : ∀ a, IsTopSDR (m a))
    {cA : Cofan A} {cB : Cofan B} (hcA : IsColimit cA) (hcB : IsColimit cB)
    {μ : cA.pt ⟶ cB.pt} (hμ : ∀ a, cA.inj a ≫ μ = m a ≫ cB.inj a) :
    IsTopSDR μ := by
  let rCofan : Cofan B := Cofan.mk cA.pt (fun a => (sm a).r ≫ cA.inj a)
  let rMap : cB.pt ⟶ cA.pt := hcB.desc rCofan
  have hrMap : ∀ a, cB.inj a ≫ rMap = (sm a).r ≫ cA.inj a := fun a =>
    hcB.fac rCofan ⟨a⟩
  have hretract : μ ≫ rMap = 𝟙 cA.pt :=
    Cofan.IsColimit.hom_ext hcA _ _ fun a => by
      rw [← Category.assoc, hμ a, Category.assoc, hrMap a, ← Category.assoc,
        (sm a).retract, Category.id_comp, Category.comp_id]
  let pathSpace : TopCat.{u} := TopCat.of C(unitInterval, cB.pt)
  let hCofan : Cofan B := Cofan.mk pathSpace fun a => TopCat.ofHom
    ((ContinuousMap.comp (cB.inj a).hom (sm a).H).curry)
  let hCurried : cB.pt ⟶ pathSpace := hcB.desc hCofan
  have hhFac : ∀ a, cB.inj a ≫ hCurried = hCofan.inj a := fun a =>
    hcB.fac hCofan ⟨a⟩
  let HMap : C(cB.pt × unitInterval, cB.pt) := hCurried.hom.uncurry
  have hH_inj : ∀ (a : α) (b : B a) (t : unitInterval),
      HMap (cB.inj a b, t) = cB.inj a ((sm a).H (b, t)) := fun a b t => by
    have := ConcreteCategory.congr_hom (hhFac a) b
    exact congrArg (fun f : C(unitInterval, cB.pt) => f t) this
  have h0_hom : TopCat.ofHom (HMap.comp (topProdAt _ 0)) = 𝟙 cB.pt :=
    Cofan.IsColimit.hom_ext hcB _ _ fun a => by
      ext b
      change HMap (cB.inj a b, 0) = cB.inj a b
      rw [hH_inj, (sm a).h0]
  have h1_hom : TopCat.ofHom (HMap.comp (topProdAt _ 1)) = rMap ≫ μ :=
    Cofan.IsColimit.hom_ext hcB _ _ fun a => by
      ext b
      change HMap (cB.inj a b, 1) = μ (rMap (cB.inj a b))
      rw [hH_inj, (sm a).h1]
      have h1 := ConcreteCategory.congr_hom (hrMap a) b
      have h2 := ConcreteCategory.congr_hom (hμ a) ((sm a).r b)
      dsimp at h1 h2
      rw [h1, h2]
  have hrel_hom : μ ≫ hCurried = TopCat.ofHom
      ((μ.hom.comp ContinuousMap.fst : C(cA.pt × unitInterval, cB.pt)).curry) :=
    Cofan.IsColimit.hom_ext hcA _ _ fun a => by
      rw [← Category.assoc, hμ a, Category.assoc, hhFac a]
      ext x t
      change cB.inj a ((sm a).H (m a x, t)) = μ (cA.inj a x)
      rw [(sm a).rel]
      exact (ConcreteCategory.congr_hom (hμ a) x).symm
  exact
    { r := rMap
      retract := hretract
      H := HMap
      h0 := fun z => ConcreteCategory.congr_hom h0_hom z
      h1 := fun z => ConcreteCategory.congr_hom h1_hom z
      rel := fun y t =>
        congrArg (fun f : C(unitInterval, cB.pt) => f t)
          (ConcreteCategory.congr_hom hrel_hom y) }

/-- Stability of `IsTopSDR` under pushouts in `TopCat.{u}` (via currying into `C(I, -)`). -/
private noncomputable def IsTopSDR.ofIsPushout {A B Y Z : TopCat.{u}}
    {g₁ : A ⟶ Y} {m : A ⟶ B} {f : Y ⟶ Z} {g₂ : B ⟶ Z}
    (hp : IsPushout g₁ m f g₂) (sm : IsTopSDR m) : IsTopSDR f := by
  let rMap : Z ⟶ Y := hp.desc (𝟙 Y) (sm.r ≫ g₁) (by
    rw [Category.comp_id, ← Category.assoc, sm.retract, Category.id_comp])
  have hrf : f ≫ rMap = 𝟙 Y := hp.inl_desc _ _ _
  have hrg : g₂ ≫ rMap = sm.r ≫ g₁ := hp.inr_desc _ _ _
  let pathSpace : TopCat.{u} := TopCat.of C(unitInterval, Z)
  let hY : Y ⟶ pathSpace := TopCat.ofHom
    ((f.hom.comp ContinuousMap.fst : C(Y × unitInterval, Z)).curry)
  let hB : B ⟶ pathSpace := TopCat.ofHom ((g₂.hom.comp sm.H).curry)
  have hw : g₁ ≫ hY = m ≫ hB := by
    ext a t
    change f (g₁ a) = g₂ (sm.H (m a, t))
    rw [sm.rel]
    exact ConcreteCategory.congr_hom hp.w a
  let hCurried : Z ⟶ pathSpace := hp.desc hY hB hw
  have hhY : f ≫ hCurried = hY := hp.inl_desc _ _ _
  have hhB : g₂ ≫ hCurried = hB := hp.inr_desc _ _ _
  let HMap : C(Z × unitInterval, Z) := hCurried.hom.uncurry
  have hHY : ∀ (y : Y) (t : unitInterval), HMap (f y, t) = f y := fun y t =>
    congrArg (fun φ : C(unitInterval, Z) => φ t) (ConcreteCategory.congr_hom hhY y)
  have hHB : ∀ (b : B) (t : unitInterval), HMap (g₂ b, t) = g₂ (sm.H (b, t)) := fun b t =>
    congrArg (fun φ : C(unitInterval, Z) => φ t) (ConcreteCategory.congr_hom hhB b)
  have h0_hom : TopCat.ofHom (HMap.comp (topProdAt _ 0)) = 𝟙 Z :=
    hp.hom_ext
      (by ext y; change HMap (f y, 0) = f y; exact hHY y 0)
      (by ext b; change HMap (g₂ b, 0) = g₂ b; rw [hHB, sm.h0])
  have h1_hom : TopCat.ofHom (HMap.comp (topProdAt _ 1)) = rMap ≫ f :=
    hp.hom_ext
      (by
        ext y; change HMap (f y, 1) = f (rMap (f y))
        rw [hHY, show rMap (f y) = y from ConcreteCategory.congr_hom hrf y])
      (by
        ext b; change HMap (g₂ b, 1) = f (rMap (g₂ b))
        rw [hHB, sm.h1,
          show rMap (g₂ b) = g₁ (sm.r b) from ConcreteCategory.congr_hom hrg b]
        exact (ConcreteCategory.congr_hom hp.w (sm.r b)).symm)
  exact
    { r := rMap
      retract := hrf
      H := HMap
      h0 := fun z => ConcreteCategory.congr_hom h0_hom z
      h1 := fun z => ConcreteCategory.congr_hom h1_hom z
      rel := hHY }

/-- Rescale `t ∈ [2^{-(n+1)}, 2^{-n}]` linearly onto `unitInterval`. -/
private noncomputable def natStepParam (n : ℕ) (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 ((2 : ℝ) ^ (n + 1) * t - 1)),
    le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma continuous_natStepParam (n : ℕ) : Continuous (natStepParam n) :=
  Continuous.subtype_mk
    (continuous_const.max (continuous_const.min
      ((continuous_const.mul continuous_id).sub continuous_const))) _

private lemma natStepParam_lo (n : ℕ) : natStepParam n ((1 / 2 : ℝ) ^ (n + 1)) = 0 := by
  ext
  have h : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) - 1 = 0 := by
    rw [← mul_pow]; norm_num
  change max 0 (min 1 ((2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) - 1)) = 0
  rw [h]; simp

private lemma natStepParam_hi (n : ℕ) : natStepParam n ((1 / 2 : ℝ) ^ n) = 1 := by
  ext
  have h : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ n - 1 = 1 := by
    rw [pow_succ (2 : ℝ) n, mul_right_comm, ← mul_pow]; norm_num
  change max 0 (min 1 ((2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ n - 1)) = 1
  rw [h]; simp

/-- Recursive homotopy `F.obj n × I → c.pt` for an `ℕ`-indexed transfinite composition of SDRs. -/
private noncomputable def natRetractStep (F : ℕ ⥤ TopCat.{u})
    (sd : ∀ n : ℕ, IsTopSDR (F.map (homOfLE (Nat.le_succ n)))) :
    ∀ n : ℕ, F.obj n ⟶ F.obj 0
  | 0 => 𝟙 (F.obj 0)
  | n + 1 => (sd n).r ≫ natRetractStep F sd n

private noncomputable def natHomotopyStep (F : ℕ ⥤ TopCat.{u}) (c : Cocone F)
    (sd : ∀ n : ℕ, IsTopSDR (F.map (homOfLE (Nat.le_succ n)))) :
    ∀ n : ℕ, F.obj n × unitInterval → c.pt
  | 0, p => c.ι.app 0 p.1
  | n + 1, p =>
      if (p.2.1 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) then
        c.ι.app (n + 1) p.1
      else if (p.2.1 : ℝ) ≤ (1 / 2 : ℝ) ^ n then
        c.ι.app (n + 1) ((sd n).H (p.1, natStepParam n p.2.1))
      else
        natHomotopyStep F c sd n ((sd n).r p.1, p.2)

private lemma natHomotopyStep_of_le (F : ℕ ⥤ TopCat.{u}) (c : Cocone F)
    (sd : ∀ n : ℕ, IsTopSDR (F.map (homOfLE (Nat.le_succ n)))) :
    ∀ (n : ℕ) (x : F.obj n) (t : unitInterval),
      (t.1 : ℝ) ≤ (1 / 2 : ℝ) ^ n → natHomotopyStep F c sd n (x, t) = c.ι.app n x
  | 0, _, _, _ => rfl
  | n + 1, x, t, ht => by dsimp only [natHomotopyStep]; rw [if_pos ht]

private lemma continuous_natHomotopyStep (F : ℕ ⥤ TopCat.{u}) (c : Cocone F)
    (sd : ∀ n : ℕ, IsTopSDR (F.map (homOfLE (Nat.le_succ n)))) :
    ∀ n : ℕ, Continuous (natHomotopyStep F c sd n)
  | 0 => (c.ι.app 0).hom.continuous.comp continuous_fst
  | n + 1 => by
      have ht : Continuous (fun p : F.obj (n + 1) × unitInterval => (p.2.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_snd
      have hmid : Continuous (fun p : F.obj (n + 1) × unitInterval =>
          c.ι.app (n + 1) ((sd n).H (p.1, natStepParam n p.2.1))) :=
        (c.ι.app (n + 1)).hom.continuous.comp ((sd n).H.continuous.comp
          (continuous_fst.prodMk ((continuous_natStepParam n).comp ht)))
      have hhi : Continuous (fun p : F.obj (n + 1) × unitInterval =>
          natHomotopyStep F c sd n ((sd n).r p.1, p.2)) :=
        (continuous_natHomotopyStep F c sd n).comp
          (((sd n).r.hom.continuous.comp continuous_fst).prodMk continuous_snd)
      have h2 : Continuous (fun p : F.obj (n + 1) × unitInterval =>
          if (p.2.1 : ℝ) ≤ (1 / 2 : ℝ) ^ n then
            c.ι.app (n + 1) ((sd n).H (p.1, natStepParam n p.2.1))
          else
            natHomotopyStep F c sd n ((sd n).r p.1, p.2)) := by
        refine Continuous.if_le hmid hhi ht continuous_const fun p hp => ?_
        rw [hp, natStepParam_hi, (sd n).h1,
          natHomotopyStep_of_le F c sd n ((sd n).r p.1) p.2 (le_of_eq hp)]
        exact ConcreteCategory.congr_hom (c.w (homOfLE (Nat.le_succ n))) ((sd n).r p.1)
      refine Continuous.if_le ((c.ι.app (n + 1)).hom.continuous.comp continuous_fst) h2
        ht continuous_const fun p hp => ?_
      have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
        rw [pow_succ]; linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) n]
      simp only [hp, if_pos hle, natStepParam_lo, (sd n).h0]

private lemma natHomotopyStep_compat (F : ℕ ⥤ TopCat.{u}) (c : Cocone F)
    (sd : ∀ n : ℕ, IsTopSDR (F.map (homOfLE (Nat.le_succ n))))
    (n : ℕ) (y : F.obj n) (t : unitInterval) :
    natHomotopyStep F c sd (n + 1) (F.map (homOfLE (Nat.le_succ n)) y, t) =
      natHomotopyStep F c sd n (y, t) := by
  have hcw : c.ι.app (n + 1) (F.map (homOfLE (Nat.le_succ n)) y) = c.ι.app n y :=
    ConcreteCategory.congr_hom (c.w (homOfLE (Nat.le_succ n))) y
  have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
    rw [pow_succ]; linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) n]
  dsimp only [natHomotopyStep]
  split_ifs with h1 h2
  · rw [hcw, natHomotopyStep_of_le F c sd n y t (h1.trans hle)]
  · rw [(sd n).rel, hcw, natHomotopyStep_of_le F c sd n y t h2]
  · rw [show (sd n).r (F.map (homOfLE (Nat.le_succ n)) y) = y from
      ConcreteCategory.congr_hom (sd n).retract y]

private lemma natHomotopyStep_one (F : ℕ ⥤ TopCat.{u}) (c : Cocone F)
    (sd : ∀ n : ℕ, IsTopSDR (F.map (homOfLE (Nat.le_succ n)))) :
    ∀ (n : ℕ) (x : F.obj n),
      natHomotopyStep F c sd n (x, 1) = c.ι.app 0 (natRetractStep F sd n x)
  | 0, _ => rfl
  | n + 1, x => by
      have hlt1 : ¬ (((1 : unitInterval).1 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1)) := by
        apply not_le_of_gt
        exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
      cases n with
      | zero =>
        have hle0 : ((1 : unitInterval).1 : ℝ) ≤ (1 / 2 : ℝ) ^ 0 := by
          change (1 : ℝ) ≤ _; norm_num
        dsimp only [natHomotopyStep, natRetractStep]
        rw [if_neg hlt1, if_pos hle0,
          show ((1 : unitInterval).1 : ℝ) = (1 / 2 : ℝ) ^ 0 by change (1 : ℝ) = _; norm_num,
          natStepParam_hi 0, (sd 0).h1, Category.comp_id]
        exact ConcreteCategory.congr_hom (c.w (homOfLE (Nat.le_succ 0))) ((sd 0).r x)
      | succ m =>
        have hlt2 : ¬ (((1 : unitInterval).1 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1)) := by
          apply not_le_of_gt
          exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero m)
        have hstep : natHomotopyStep F c sd (m + 2) (x, 1) =
            natHomotopyStep F c sd (m + 1) ((sd (m + 1)).r x, 1) := by
          unfold natHomotopyStep
          rw [if_neg hlt1, if_neg hlt2]; rfl
        rw [hstep]
        exact natHomotopyStep_one F c sd (m + 1) ((sd (m + 1)).r x)

/-- Stability of `IsTopSDR` under `ℕ`-indexed transfinite composition in `TopCat.{u}`. -/
private noncomputable def IsTopSDR.ofNatColimit (F : ℕ ⥤ TopCat.{u}) (c : Cocone F)
    (hc : IsColimit c)
    (sd : ∀ n : ℕ, IsTopSDR (F.map (homOfLE (Nat.le_succ n)))) :
    IsTopSDR (c.ι.app 0) := by
  have hr_nat : ∀ {i j : ℕ} (h : i ≤ j),
      F.map (homOfLE h) ≫ natRetractStep F sd j = natRetractStep F sd i := by
    intro i j h
    induction h with
    | refl => simp
    | @step m h ih =>
      rw [show homOfLE (Nat.le_succ_of_le h) = homOfLE h ≫ homOfLE (Nat.le_succ m) from rfl,
        F.map_comp, Category.assoc]
      change F.map (homOfLE h) ≫ (F.map (homOfLE (Nat.le_succ m)) ≫ (sd m).r) ≫
        natRetractStep F sd m = _
      rw [(sd m).retract, Category.id_comp, ih]
  let rCocone : Cocone F :=
    { pt := F.obj 0
      ι := { app := natRetractStep F sd, naturality := fun _ _ φ => by
              dsimp; rw [Category.comp_id]; exact hr_nat (leOfHom φ) } }
  let rMap : c.pt ⟶ F.obj 0 := hc.desc rCocone
  have hrFac : ∀ n, c.ι.app n ≫ rMap = natRetractStep F sd n := fun n => hc.fac rCocone n
  let pathSpace : TopCat.{u} := TopCat.of C(unitInterval, c.pt)
  let hApp : ∀ n : ℕ, F.obj n ⟶ pathSpace := fun n => TopCat.ofHom
    (ContinuousMap.mk (natHomotopyStep F c sd n) (continuous_natHomotopyStep F c sd n)).curry
  have hh_nat : ∀ {i j : ℕ} (h : i ≤ j), F.map (homOfLE h) ≫ hApp j = hApp i := by
    intro i j h
    induction h with
    | refl => simp
    | @step m h ih =>
      have h1 : F.map (homOfLE (Nat.le_succ m)) ≫ hApp (m + 1) = hApp m := by
        ext y t; exact natHomotopyStep_compat F c sd m y t
      rw [show homOfLE (Nat.le_succ_of_le h) = homOfLE h ≫ homOfLE (Nat.le_succ m) from rfl,
        F.map_comp, Category.assoc, h1, ih]
  let hCocone : Cocone F :=
    { pt := pathSpace
      ι := { app := hApp, naturality := fun _ _ φ => by
              dsimp; rw [Category.comp_id]; exact hh_nat (leOfHom φ) } }
  let hCurried : c.pt ⟶ pathSpace := hc.desc hCocone
  have hhFac : ∀ n, c.ι.app n ≫ hCurried = hApp n := fun n => hc.fac hCocone n
  let HMap : C(c.pt × unitInterval, c.pt) := hCurried.hom.uncurry
  have hH_app : ∀ (n : ℕ) (x : F.obj n) (t : unitInterval),
      HMap (c.ι.app n x, t) = natHomotopyStep F c sd n (x, t) := fun n x t =>
    congrArg (fun φ : C(unitInterval, c.pt) => φ t) (ConcreteCategory.congr_hom (hhFac n) x)
  have h0_hom : TopCat.ofHom (HMap.comp (topProdAt _ 0)) = 𝟙 c.pt :=
    hc.hom_ext fun n => by
      ext x
      change HMap (c.ι.app n x, 0) = c.ι.app n x
      rw [hH_app]
      exact natHomotopyStep_of_le F c sd n x 0 (by positivity)
  have h1_hom : TopCat.ofHom (HMap.comp (topProdAt _ 1)) = rMap ≫ c.ι.app 0 :=
    hc.hom_ext fun n => by
      ext x
      change HMap (c.ι.app n x, 1) = c.ι.app 0 (rMap (c.ι.app n x))
      rw [hH_app, natHomotopyStep_one,
        show rMap (c.ι.app n x) = natRetractStep F sd n x from
          ConcreteCategory.congr_hom (hrFac n) x]
  exact
    { r := rMap
      retract := hrFac 0
      H := HMap
      h0 := fun z => ConcreteCategory.congr_hom h0_hom z
      h1 := fun z => ConcreteCategory.congr_hom h1_hom z
      rel := fun y t => hH_app 0 y t }

/-- Every regular Moss pairing on a subcomplex `A ≤ X` induces a strong deformation retraction
`|A| ↪ |X|` on geometric realizations, hence a homotopy equivalence `|X| ≃ₕ |A|`. -/
private noncomputable def regularPairing_isTopSDR {X : SSet.{u}} (A : X.Subcomplex)
    (P : A.Pairing) [P.IsRegular] :
    IsTopSDR (SSet.toTop.map A.ι) := by
  let f : P.RankFunction ℕ := P.rankFunction
  let Fsset : ℕ ⥤ SSet.{u} := f.filtration_monotone.functor ⋙ SSet.Subcomplex.toSSetFunctor
  have hcolS : IsColimit ((Preorder.colimitCoconeOfIsLUB f.filtration_monotone.functor
      (pt := (⊤ : X.Subcomplex)) (by rw [← f.iSup_filtration]; exact isLUB_iSup)).isColimit |>
      fun _ => SSet.Subcomplex.toSSetFunctor.mapCocone
        (Preorder.colimitCoconeOfIsLUB f.filtration_monotone.functor (pt := (⊤ : X.Subcomplex))
          (by rw [← f.iSup_filtration]; exact isLUB_iSup)).cocone) :=
    isColimitOfPreserves SSet.Subcomplex.toSSetFunctor
      (Preorder.colimitCoconeOfIsLUB f.filtration_monotone.functor (pt := (⊤ : X.Subcomplex))
        (by rw [← f.iSup_filtration]; exact isLUB_iSup)).isColimit
  let cS : Cocone Fsset :=
    { pt := X
      ι := { app := fun n => (f.filtration n).ι
             naturality := fun _ _ _ => rfl } }
  have hcS : IsColimit cS := IsColimit.ofIsoColimit hcolS
    (Cocone.ext (SSet.Subcomplex.topIso X) fun _ => rfl)
  let F : ℕ ⥤ TopCat.{u} := Fsset ⋙ SSet.toTop
  let cTop : Cocone F := SSet.toTop.mapCocone cS
  have hcTop : IsColimit cTop := isColimitOfPreserves SSet.toTop hcS
  have hstep : ∀ n : ℕ, IsTopSDR (F.map (homOfLE (Nat.le_succ n))) := fun n => by
    have hcell : ∀ c : f.Cell n, IsTopSDR (SSet.toTop.map c.horn.ι) := fun c =>
      horn_isTopSDR c.dim c.index
    have hcA := isColimitCofanMkObjOfIsColimit SSet.toTop
      (fun c : f.Cell n => (c.horn : SSet.{u})) _ (coproductIsCoproduct _)
    have hcB := isColimitCofanMkObjOfIsColimit SSet.toTop
      (fun c : f.Cell n => (SSet.stdSimplex.obj (SimplexCategory.mk (c.dim + 1)) : SSet.{u}))
      _ (coproductIsCoproduct _)
    have hm : IsTopSDR (SSet.toTop.map (f.m n)) :=
      IsTopSDR.ofCofan hcell hcA hcB fun c => by
        change SSet.toTop.map c.ιSigmaHorn ≫ SSet.toTop.map (f.m n) =
          SSet.toTop.map c.horn.ι ≫ SSet.toTop.map c.ιSigmaStdSimplex
        rw [← SSet.toTop.map_comp, ← SSet.toTop.map_comp, c.ι_m]
    exact IsTopSDR.ofIsPushout ((f.isPushout n).map SSet.toTop) hm
  have h0 : IsTopSDR (cTop.ι.app 0) := IsTopSDR.ofNatColimit F cTop hcTop hstep
  have h0eq : f.filtration 0 = A := f.filtration_bot
  let eBot : (f.filtration 0 : SSet.{u}) ≅ (A : SSet.{u}) := SSet.Subcomplex.eqToIso h0eq
  refine IsTopSDR.ofArrowIso (SSet.toTop.mapIso eBot) (Iso.refl (SSet.toTop.obj X)) ?_ h0
  change SSet.toTop.map (f.filtration 0).ι ≫ 𝟙 (SSet.toTop.obj X) =
    SSet.toTop.map eBot.hom ≫ SSet.toTop.map A.ι
  rw [Category.comp_id, ← SSet.toTop.map_comp]
  have hbot : eBot.hom ≫ A.ι = (f.filtration 0).ι := by
    have : ∀ {B D : X.Subcomplex} (h : B = D), (SSet.Subcomplex.eqToIso h).hom ≫ D.ι = B.ι := by
      rintro B _ rfl; exact Category.id_comp _
    exact this h0eq
  exact (SSet.toTop.congr_map hbot).symm

/-! ### Part 3: Explicit global regular Moss pairing on `nerve (NFCat ht μ) \ nerve C` -/

/-- Unindexed generator of the normal-form presentation of `C[μ]`. -/
private inductive FGen (C : Type u) [SmallCategory C] (μ : Set (Morphism C)) : Type u where
  | c (a b : C) (h : TameLT a b) : FGen C μ
  | g (x y : C) (h : StrictMu μ x y) : FGen C μ

private def FGen.src {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} : FGen C μ → C
  | .c a _ _ => a
  | .g _ y _ => y

private def FGen.tgt {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} : FGen C μ → C
  | .c _ b _ => b
  | .g x _ _ => x

private def FGen.isG {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} : FGen C μ → Bool
  | .c _ _ _ => false
  | .g _ _ _ => true

private abbrev fc {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) : FGen C μ :=
  .c x y (strictMu_lt hm)

private abbrev fg {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) : FGen C μ :=
  .g x y hm

private lemma fgen_c_ext {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {a₁ b₁ a₂ b₂ : C} {h₁ : TameLT a₁ b₁} {h₂ : TameLT a₂ b₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (FGen.c a₁ b₁ h₁ : FGen C μ) = FGen.c a₂ b₂ h₂ := by
  subst ha; subst hb; rfl

private lemma fgen_g_ext {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x₁ y₁ x₂ y₂ : C} {h₁ : StrictMu μ x₁ y₁} {h₂ : StrictMu μ x₂ y₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    (FGen.g x₁ y₁ h₁ : FGen C μ) = FGen.g x₂ y₂ h₂ := by
  subst hx; subst hy; rfl

private def GPath.toFlat {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {a b : C} : GPath C μ a b → List (FGen C μ)
  | .nil _ => []
  | .cons (.c h) p => .c _ _ h :: p.toFlat
  | .cons (.g h) p => .g _ _ h :: p.toFlat

private lemma toFlat_append {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {a b d : C} (p : GPath C μ a b) (q : GPath C μ b d) :
    (p.append q).toFlat = p.toFlat ++ q.toFlat := by
  induction p with
  | nil _ => rfl
  | cons l _ ih => cases l <;> exact congrArg (_ :: ·) (ih q)

private lemma toFlat_length {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {a b : C} (p : GPath C μ a b) : p.toFlat.length = p.length := by
  induction p with
  | nil _ => rfl
  | cons l _ ih => cases l <;> exact congrArg (· + 1) ih

private lemma toFlat_hasG {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {a b : C} (p : GPath C μ a b) : p.toFlat.any FGen.isG = p.hasG := by
  induction p with
  | nil _ => rfl
  | cons l _ ih =>
    cases l with
    | c _ => simpa [GPath.toFlat, GPath.hasG, FGen.isG] using ih
    | g _ => simp [GPath.toFlat, GPath.hasG, FGen.isG]

private abbrev Tok (C : Type u) [SmallCategory C] (μ : Set (Morphism C)) : Type u :=
  List (FGen C μ)

private def WChain {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (w : Tok C μ) : Prop :=
  List.IsChain (fun l₁ l₂ => l₁.tgt = l₂.src) w

private lemma wchain_rel {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {a b : FGen C μ} {l : Tok C μ} (h : WChain (a :: b :: l)) : a.tgt = b.src :=
  match h with | .cons_cons hr _ => hr

private lemma wchain_append {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {u v : Tok C μ} (hu : WChain u) (hv : WChain v)
    (hlink : ∀ l₁ ∈ u.getLast?, ∀ l₂ ∈ v.head?, l₁.tgt = l₂.src) :
    WChain (u ++ v) :=
  List.IsChain.append hu hv hlink

private lemma toFlat_wchain {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {a b : C} (p : GPath C μ a b) : WChain p.toFlat := by
  induction p with
  | nil _ => exact List.isChain_nil
  | cons l q ih =>
    cases q with
    | nil _ => cases l <;> exact List.isChain_singleton _
    | cons l₂ r =>
      cases l <;> cases l₂ <;> exact List.IsChain.cons_cons rfl ih

private lemma toFlat_head_src {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {a b : C} (p : GPath C μ a b) (l : FGen C μ) (hl : l ∈ p.toFlat.head?) :
    l.src = a := by
  cases p with
  | nil _ => simp [GPath.toFlat] at hl
  | cons g _ =>
    cases g <;> simp [GPath.toFlat] at hl <;> subst hl <;> rfl

private lemma toFlat_getLast_tgt {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {a b : C} (p : GPath C μ a b) :
    ∀ (l : FGen C μ), l ∈ p.toFlat.getLast? → l.tgt = b := by
  induction p with
  | nil _ => intro l hl; simp [GPath.toFlat] at hl
  | cons g q ih =>
    intro l hl
    cases q with
    | nil _ => cases g <;> simp [GPath.toFlat] at hl <;> subst hl <;> rfl
    | cons g₂ r =>
      have hne : (GPath.cons g₂ r).toFlat ≠ [] := by cases g₂ <;> simp [GPath.toFlat]
      have hlast : (GPath.cons g (GPath.cons g₂ r)).toFlat.getLast? =
          (GPath.cons g₂ r).toFlat.getLast? := by
        cases g <;> exact List.getLast?_cons_of_ne_nil hne
      exact ih l (hlast ▸ hl)

private def gpathConsCast {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {a b s t : C} (g : NFGen C μ a b) (he : b = s) (p : GPath C μ s t) : GPath C μ a t :=
  GPath.cons g (he ▸ p)

private lemma toFlat_gpathConsCast_c {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {a b s t : C} (h : TameLT a b) (he : b = s) (p : GPath C μ s t) :
    (gpathConsCast (.c h) he p).toFlat = FGen.c a b h :: p.toFlat := by
  cases he; rfl

private lemma toFlat_gpathConsCast_g {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x y s t : C} (h : StrictMu μ x y) (he : x = s) (p : GPath C μ s t) :
    (gpathConsCast (.g h) he p).toFlat = FGen.g x y h :: p.toFlat := by
  cases he; rfl

private def ofFlatAux {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} :
    ∀ (l : FGen C μ) (w : Tok C μ), WChain (l :: w) →
      GPath C μ l.src ((l :: w).getLast (List.cons_ne_nil l w)).tgt
  | .c _ _ h, [], _ => GPath.single (.c h)
  | .g _ _ h, [], _ => GPath.single (.g h)
  | .c _ _ h, l₂ :: ws, hc =>
      gpathConsCast (.c h) (wchain_rel hc) (ofFlatAux l₂ ws (List.IsChain.tail hc))
  | .g _ _ h, l₂ :: ws, hc =>
      gpathConsCast (.g h) (wchain_rel hc) (ofFlatAux l₂ ws (List.IsChain.tail hc))

private lemma toFlat_ofFlatAux {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} :
    ∀ (l : FGen C μ) (w : Tok C μ) (hc : WChain (l :: w)),
      (ofFlatAux l w hc).toFlat = l :: w
  | .c _ _ _, [], _ => rfl
  | .g _ _ _, [], _ => rfl
  | .c _ _ _, l₂ :: ws, _ =>
      (toFlat_gpathConsCast_c _ _ _).trans (congrArg _ (toFlat_ofFlatAux l₂ ws _))
  | .g _ _ _, l₂ :: ws, _ =>
      (toFlat_gpathConsCast_g _ _ _).trans (congrArg _ (toFlat_ofFlatAux l₂ ws _))

private lemma toFlat_inj {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {a b : C} {p q : GPath C μ a b} (h : p.toFlat = q.toFlat) : p = q := by
  induction p with
  | nil _ =>
    cases q with
    | nil _ => rfl
    | cons l _ => cases l <;> simp [GPath.toFlat] at h
  | cons l₁ p₁ ih =>
    cases q with
    | nil _ => cases l₁ <;> simp [GPath.toFlat] at h
    | cons l₂ q₁ =>
      cases l₁ with
      | c h₁ =>
        cases l₂ with
        | g _ => simp [GPath.toFlat] at h
        | c h₂ =>
          simp only [GPath.toFlat, List.cons.injEq, FGen.c.injEq] at h
          rcases h with ⟨⟨_, hbd⟩, hrest⟩
          subst hbd
          exact congrArg (GPath.cons (.c h₁)) (ih hrest)
      | g h₁ =>
        cases l₂ with
        | c _ => simp [GPath.toFlat] at h
        | g h₂ =>
          simp only [GPath.toFlat, List.cons.injEq, FGen.g.injEq] at h
          rcases h with ⟨⟨hbd, _⟩, hrest⟩
          subst hbd
          exact congrArg (GPath.cons (.g h₁)) (ih hrest)

/-- Flat one-step reduction on `Tok C μ`. -/
private inductive FRed1 {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) : Tok C μ → Tok C μ → Prop where
  | r1 {a b d : C} (h1 : TameLT a b) (h2 : TameLT b d) (rest : Tok C μ) :
      FRed1 ht (.c a b h1 :: .c b d h2 :: rest) (.c a d (tameLT_trans ht h1 h2) :: rest)
  | r2 {a x y b : C} (h1 : TameLT a y) (hm : StrictMu μ x y) (h2 : TameLT x b)
      (hax : TameLE a x) (hyb : TameLE y b) (rest : Tok C μ) :
      FRed1 ht (.c a y h1 :: .g x y hm :: .c x b h2 :: rest)
        (.c a b (tameLT_of_le_of_lt ht hax
          (tameLT_of_lt_of_le ht (strictMu_lt hm) hyb)) :: rest)
  | r3 {x y : C} (hm : StrictMu μ x y) (rest : Tok C μ) :
      FRed1 ht (.g x y hm :: .c x y (strictMu_lt hm) :: .g x y hm :: rest)
        (.g x y hm :: rest)
  | step (l : FGen C μ) {p q : Tok C μ} (h : FRed1 ht p q) :
      FRed1 ht (l :: p) (l :: q)

private def FIrr {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (w : Tok C μ) : Prop :=
  ∀ q, ¬ FRed1 ht w q

private lemma red1_toFlat {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {a b : C} {p q : GPath C μ a b} (h : p.Red1 ht q) :
    FRed1 ht p.toFlat q.toFlat := by
  induction h with
  | r1 h1 h2 rest => exact FRed1.r1 h1 h2 rest.toFlat
  | r2 h1 hm h2 hax hyb rest => exact FRed1.r2 h1 hm h2 hax hyb rest.toFlat
  | r3 hm rest => exact FRed1.r3 hm rest.toFlat
  | step l _ ih => cases l <;> exact FRed1.step _ ih

private lemma fred1_of_toFlat {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {a b : C} (p : GPath C μ a b) {q : Tok C μ}
    (h : FRed1 ht p.toFlat q) : ∃ r : GPath C μ a b, p.Red1 ht r ∧ r.toFlat = q := by
  generalize hw : p.toFlat = w at h
  induction h generalizing a p with
  | r1 h₁ h₂ rest =>
    cases p with
    | nil _ => cases hw
    | cons l₁ p₁ =>
      cases l₁ with
      | g _ => cases hw
      | c h₁' =>
        cases p₁ with
        | nil _ => cases hw
        | cons l₂ p₂ =>
          cases l₂ with
          | g _ => cases hw
          | c h₂' =>
            simp only [GPath.toFlat, List.cons.injEq, FGen.c.injEq] at hw
            rcases hw with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩, rfl⟩
            exact ⟨_, .r1 h₁' h₂' p₂, rfl⟩
  | r2 h₁ hm h₂ hax hyb rest =>
    cases p with
    | nil _ => cases hw
    | cons l₁ p₁ =>
      cases l₁ with
      | g _ => cases hw
      | c h₁' =>
        cases p₁ with
        | nil _ => cases hw
        | cons l₂ p₂ =>
          cases l₂ with
          | c _ => cases hw
          | g hm' =>
            cases p₂ with
            | nil _ => cases hw
            | cons l₃ p₃ =>
              cases l₃ with
              | g _ => cases hw
              | c h₃' =>
                simp only [GPath.toFlat, List.cons.injEq, FGen.c.injEq, FGen.g.injEq] at hw
                rcases hw with ⟨⟨rfl, rfl⟩, ⟨rfl, _⟩, ⟨_, rfl⟩, rfl⟩
                exact ⟨_, .r2 h₁' hm' h₃' hax hyb p₃, rfl⟩
  | r3 hm rest =>
    cases p with
    | nil _ => cases hw
    | cons l₁ p₁ =>
      cases l₁ with
      | c _ => cases hw
      | g h₁' =>
        cases p₁ with
        | nil _ => cases hw
        | cons l₂ p₂ =>
          cases l₂ with
          | g _ => cases hw
          | c h₂' =>
            cases p₂ with
            | nil _ => cases hw
            | cons l₃ p₃ =>
              cases l₃ with
              | c _ => cases hw
              | g h₃' =>
                simp only [GPath.toFlat, List.cons.injEq, FGen.c.injEq, FGen.g.injEq] at hw
                rcases hw with ⟨⟨rfl, rfl⟩, ⟨_, hba⟩, ⟨hbx, _⟩, rfl⟩
                subst hba; subst hbx
                exact ⟨_, .r3 h₁' p₃, rfl⟩
  | step l _ ih =>
    cases p with
    | nil _ => cases hw
    | cons l₁ p₁ =>
      cases l₁ <;> simp only [GPath.toFlat, List.cons.injEq] at hw <;> rcases hw with ⟨rfl, hrest⟩
      · rcases ih p₁ hrest with ⟨r, hr, rfl⟩
        exact ⟨_, .step _ hr, rfl⟩
      · rcases ih p₁ hrest with ⟨r, hr, rfl⟩
        exact ⟨_, .step _ hr, rfl⟩

private lemma toFlat_isIrr_iff {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {a b : C} (p : GPath C μ a b) :
    FIrr ht p.toFlat ↔ p.IsIrr ht :=
  ⟨fun hf q hq => hf q.toFlat (red1_toFlat hq),
   fun hp _ hq => let ⟨r, hr, _⟩ := fred1_of_toFlat p hq; hp r hr⟩

/-- Flat normal form `fnf ht w` on any `w : Tok C μ` (returns `(ofFlat w).nf.toFlat` when
`w` is a nonempty valid chain). -/
private noncomputable def fnf {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (w : Tok C μ) : Tok C μ := by
  classical
  exact match w with
  | [] => []
  | l :: ws =>
    if hc : WChain (l :: ws) then ((ofFlatAux l ws hc).nf ht).toFlat else l :: ws

private lemma fnf_toFlat {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {a b : C} (p : GPath C μ a b) :
    fnf ht p.toFlat = (p.nf ht).toFlat := by
  classical
  cases hp : p.toFlat with
  | nil =>
    cases p with
    | nil a =>
      change [] = ((GPath.nil a).nf ht).toFlat
      rw [GPath.nf_eq_self (GPath.isIrr_nil ht a)]; rfl
    | cons l _ => cases l <;> simp [GPath.toFlat] at hp
  | cons l ws =>
    have hc : WChain (l :: ws) := hp ▸ toFlat_wchain p
    simp only [fnf, dif_pos hc]
    have ha : l.src = a := toFlat_head_src p l (by simp [hp])
    have hb : ((l :: ws).getLast (List.cons_ne_nil l ws)).tgt = b :=
      toFlat_getLast_tgt p _ (hp.symm ▸ List.getLast?_eq_some_getLast (List.cons_ne_nil l ws))
    have hq : ∀ {a' b' : C} (q : GPath C μ a' b') (ha' : a' = a) (hb' : b' = b),
        q.toFlat = p.toFlat → (q.nf ht).toFlat = (p.nf ht).toFlat := by
      rintro _ _ q rfl rfl hqp
      rw [toFlat_inj hqp]
    exact hq (ofFlatAux l ws hc) ha hb ((toFlat_ofFlatAux l ws hc).trans hp.symm)

private lemma fnf_eq_of_fred1 {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {w q : Tok C μ} (hc : WChain w) (hr : FRed1 ht w q) :
    fnf ht w = fnf ht q := by
  cases w with
  | nil => cases hr
  | cons l ws =>
    let p := ofFlatAux l ws hc
    have hpf : p.toFlat = l :: ws := toFlat_ofFlatAux l ws hc
    rcases fred1_of_toFlat p (hpf ▸ hr) with ⟨r, hpr, hrf⟩
    rw [← hpf, fnf_toFlat, ← hrf, fnf_toFlat, GPath.nf_eq_of_redStar (.single hpr)]

private lemma fnf_eq_self {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {w : Tok C μ} (hi : FIrr ht w) : fnf ht w = w := by
  classical
  cases w with
  | nil => rfl
  | cons l ws =>
    by_cases hc : WChain (l :: ws)
    · simp only [fnf, dif_pos hc]
      have hpf := toFlat_ofFlatAux l ws hc
      have hirr : (ofFlatAux l ws hc).IsIrr ht :=
        (toFlat_isIrr_iff (ofFlatAux l ws hc)).1 (hpf.symm ▸ hi)
      rw [GPath.nf_eq_self hirr, hpf]
    · simp [fnf, dif_neg hc]

private lemma fnf_props {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {w : Tok C μ} (hne : w ≠ []) (hc : WChain w) :
    fnf ht w ≠ [] ∧ WChain (fnf ht w) ∧ FIrr ht (fnf ht w) ∧
      (fnf ht w).length ≤ w.length ∧
      ((fnf ht w).head?.map FGen.src = w.head?.map FGen.src) ∧
      ((fnf ht w).getLast?.map FGen.tgt = w.getLast?.map FGen.tgt) := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons l ws =>
    let p := ofFlatAux l ws hc
    have hpf : p.toFlat = l :: ws := toFlat_ofFlatAux l ws hc
    have hfnf : fnf ht (l :: ws) = (p.nf ht).toFlat :=
      (congrArg (fnf ht) hpf.symm).trans (fnf_toFlat ht p)
    have hpos : 0 < (p.nf ht).toFlat.length := by
      rw [toFlat_length]
      exact GPath.nf_pos_length (by rw [← toFlat_length, hpf]; simp)
    have hne' : (p.nf ht).toFlat ≠ [] := List.ne_nil_of_length_pos hpos
    have hlen : (p.nf ht).toFlat.length ≤ (l :: ws).length := by
      have h1 : p.toFlat.length = (l :: ws).length := congrArg List.length hpf
      rw [toFlat_length, ← h1, toFlat_length]
      exact p.nf_length_le ht
    rw [hfnf]
    refine ⟨hne', toFlat_wchain _, (toFlat_isIrr_iff _).2 (p.nf_isIrr ht), hlen, ?_, ?_⟩
    · rw [List.head?_eq_some_head hne']
      simp only [Option.map_some, List.head?_cons]
      exact congrArg some (toFlat_head_src (p.nf ht) _ (List.head?_eq_some_head hne'))
    · rw [List.getLast?_eq_some_getLast hne',
        List.getLast?_eq_some_getLast (List.cons_ne_nil l ws)]
      simp only [Option.map_some]
      exact congrArg some
        (toFlat_getLast_tgt (p.nf ht) _ (List.getLast?_eq_some_getLast hne'))

private lemma fnf_length_lt {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {w : Tok C μ} (hc : WChain w) (hni : ¬ FIrr ht w) :
    (fnf ht w).length < w.length := by
  cases w with
  | nil => exact (hni fun _ h => by cases h).elim
  | cons l ws =>
    let p := ofFlatAux l ws hc
    have hpf : p.toFlat = l :: ws := toFlat_ofFlatAux l ws hc
    rw [← hpf, fnf_toFlat, toFlat_length, toFlat_length]
    exact GPath.nf_length_lt_of_not_isIrr fun hi =>
      hni (hpf ▸ (toFlat_isIrr_iff p).2 hi)

private lemma fred1_wchain {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {w q : Tok C μ} (hc : WChain w) (hr : FRed1 ht w q) :
    WChain q := by
  cases w with
  | nil => cases hr
  | cons l ws =>
    let p := ofFlatAux l ws hc
    have hpf : p.toFlat = l :: ws := toFlat_ofFlatAux l ws hc
    rcases fred1_of_toFlat p (hpf ▸ hr) with ⟨r, _, hrf⟩
    exact hrf ▸ toFlat_wchain r

private lemma fnf_length_le_of_fred1 {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {w q : Tok C μ} (hc : WChain w) (hr : FRed1 ht w q) :
    (fnf ht w).length ≤ q.length := by
  have hne : q ≠ [] := by cases hr <;> simp
  rw [fnf_eq_of_fred1 hc hr]
  exact (fnf_props ht hne (fred1_wchain hc hr)).2.2.2.1

private lemma firr_nil {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) : FIrr (μ := μ) ht [] := fun _ h => by cases h

private lemma firr_single {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (l : FGen C μ) : FIrr ht [l] := by
  intro _ h; cases h with | step _ h' => cases h'

private lemma firr_gc {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {x y b : C} (hm : StrictMu μ x y) (hxb : TameLT x b) :
    FIrr ht [fg hm, .c x b hxb] := by
  intro _ h; cases h with | step _ h' => cases h' with | step _ h'' => cases h''

private lemma firr_cg {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {a x y : C} (hay : TameLT a y) (hm : StrictMu μ x y) :
    FIrr ht [.c a y hay, fg hm] := by
  intro _ h; cases h with | step _ h' => cases h' with | step _ h'' => cases h''

private lemma firr_sublist_left {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {u v : Tok C μ} (h : FIrr ht (u ++ v)) : FIrr ht u := by
  have happ : ∀ {p q : Tok C μ}, FRed1 ht p q → FRed1 ht (p ++ v) (q ++ v) := by
    intro p q hr
    induction hr with
    | r1 h1 h2 r => exact .r1 h1 h2 (r ++ v)
    | r2 h1 hm h2 hax hyb r => exact .r2 h1 hm h2 hax hyb (r ++ v)
    | r3 hm r => exact .r3 hm (r ++ v)
    | step l _ ih => exact .step l ih
  exact fun q hq => h (q ++ v) (happ hq)

private lemma firr_sublist_right {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {u v : Tok C μ} (h : FIrr ht (u ++ v)) : FIrr ht v := by
  induction u with
  | nil => exact h
  | cons l u ih => exact ih fun q hq => h (l :: q) (.step l hq)

private lemma fred1_subset_pair {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {x y : C} (hm : StrictMu μ x y) {p q : Tok C μ}
    (hr : FRed1 ht p q) (hp : ∀ l ∈ p, l = fc hm ∨ l = fg hm) :
    ∀ l ∈ q, l = fc hm ∨ l = fg hm := by
  induction hr with
  | @r1 a b d h1 h2 rest =>
    exfalso
    have h1m : FGen.c a b h1 = fc hm :=
      (hp _ (.head _)).resolve_right (by intro h; cases h)
    have h2m : FGen.c b d h2 = fc hm :=
      (hp _ (.tail _ (.head _))).resolve_right (by intro h; cases h)
    injection h1m with ha hb; injection h2m with hb' _
    exact hm.1 (hb'.symm.trans hb)
  | @r2 a x' y' b h1 hm' h2 _ _ rest =>
    have h1m : FGen.c a y' h1 = fc hm :=
      (hp _ (.head _)).resolve_right (by intro h; cases h)
    have h2m : FGen.c x' b h2 = fc hm :=
      (hp _ (.tail _ (.tail _ (.head _)))).resolve_right (by intro h; cases h)
    injection h1m with ha _; injection h2m with _ hb
    subst ha; subst hb
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hlr
    · exact Or.inl rfl
    · exact hp l (.tail _ (.tail _ (.tail _ hlr)))
  | r3 hm' rest =>
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hlr
    · exact hp _ (.head _)
    · exact hp l (.tail _ (.tail _ (.tail _ hlr)))
  | step l₀ _ ih =>
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hlr
    · exact hp _ (.head _)
    · exact ih (fun l' hl' => hp l' (.tail _ hl')) l hlr

private lemma fnf_subset_pair {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {x y : C} (hm : StrictMu μ x y) {w : Tok C μ}
    (hw : ∀ l ∈ w, l = fc hm ∨ l = fg hm) :
    ∀ l ∈ fnf ht w, l = fc hm ∨ l = fg hm := by
  classical
  cases w with
  | nil => intro l hl; cases hl
  | cons l₀ ws =>
    by_cases hc : WChain (l₀ :: ws)
    · simp only [fnf, dif_pos hc]
      let p := ofFlatAux l₀ ws hc
      have hpf : p.toFlat = l₀ :: ws := toFlat_ofFlatAux l₀ ws hc
      have hstar : ∀ {a b : C} {u v : GPath C μ a b}, u.RedStar ht v →
          (∀ l ∈ u.toFlat, l = fc hm ∨ l = fg hm) →
          ∀ l ∈ v.toFlat, l = fc hm ∨ l = fg hm := by
        intro a b u v hrs hsub
        induction hrs with
        | refl => exact hsub
        | tail _ hs ih => exact fred1_subset_pair hm (red1_toFlat hs) ih
      exact hstar (p.nf_redStar ht) (hpf.symm ▸ hw)
    · simpa [fnf, dif_neg hc] using hw

/-! #### Nondegenerate nerve simplices outside `baseSubcomplex` as token lists -/

private def tokSrc {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (w : Tok C μ) : Option C :=
  w.head?.map FGen.src

private def tokTgt {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (w : Tok C μ) : Option C :=
  w.getLast?.map FGen.tgt

private def tokHasG {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (w : Tok C μ) : Bool :=
  w.any FGen.isG

private def TokOk {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (w : Tok C μ) : Prop :=
  w ≠ [] ∧ WChain w ∧ FIrr ht w

private def TChain {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ts : List (Tok C μ)) : Prop :=
  List.IsChain (fun u v => tokTgt u = tokSrc v) ts

private lemma tchain_rel {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {a b : Tok C μ} {l : List (Tok C μ)} (h : TChain (a :: b :: l)) : tokTgt a = tokSrc b :=
  match h with | .cons_cons hr _ => hr

private lemma tameLE_of_lt {C : Type u} [SmallCategory C] {a b : C} (h : TameLT a b) :
    TameLE a b := h.2

private lemma getElem_cons_of_add1 {α : Type u} (a : α) (l : List α) {n : ℕ}
    (hn : n < (a :: l).length) (m : ℕ) (h : n = m + 1) :
    (a :: l)[n]'hn = l[m]'(by simp at hn; omega) := by subst h; rfl

private lemma getElem_cons_of_add2 {α : Type u} (a b : α) (l : List α) {n : ℕ}
    (hn : n < (a :: b :: l).length) (m : ℕ) (h : n = m + 2) :
    (a :: b :: l)[n]'hn = l[m]'(by simp at hn; omega) := by subst h; rfl

private lemma getElem_cons_of_add3 {α : Type u} (d a b : α) (l : List α) {n : ℕ}
    (hn : n < (d :: a :: b :: l).length) (m : ℕ) (h : n = m + 3) :
    (d :: a :: b :: l)[n]'hn = l[m]'(by simp at hn; omega) := by subst h; rfl

private def HasGToks {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ts : List (Tok C μ)) : Prop :=
  ∃ w ∈ ts, tokHasG w = true

private def NoGToks {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ts : List (Tok C μ)) : Prop :=
  ∀ w ∈ ts, tokHasG w = false

private def SigValid {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (ts : List (Tok C μ)) : Prop :=
  ts ≠ [] ∧ (∀ w ∈ ts, TokOk ht w) ∧ TChain ts ∧ HasGToks ts

private noncomputable def faceToks {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) : List (Tok C μ) → ℕ → List (Tok C μ)
  | [], _ => []
  | _ :: ws, 0 => ws
  | [_], _ + 1 => []
  | u :: v :: ws, 1 => fnf ht (u ++ v) :: ws
  | u :: v :: ws, k + 2 => u :: faceToks ht (v :: ws) (k + 1)

private lemma faceToks_zero {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (w : Tok C μ) (ws : List (Tok C μ)) :
    faceToks ht (w :: ws) 0 = ws := rfl

private lemma faceToks_last {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) :
    ∀ (pre : List (Tok C μ)) (w : Tok C μ),
      faceToks ht (pre ++ [w]) (pre.length + 1) = pre
  | [], _ => rfl
  | [_], _ => rfl
  | u :: v :: ps, w => congrArg (u :: ·) (faceToks_last ht (v :: ps) w)

private lemma faceToks_mid {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) :
    ∀ (pre : List (Tok C μ)) (u v : Tok C μ) (suf : List (Tok C μ)),
      faceToks ht (pre ++ u :: v :: suf) (pre.length + 1) =
        pre ++ fnf ht (u ++ v) :: suf
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | a :: b :: ps, u, v, suf => congrArg (a :: ·) (faceToks_mid ht (b :: ps) u v suf)

private lemma faceToks_length {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) :
    ∀ (ts : List (Tok C μ)) (i : ℕ), ts ≠ [] → i ≤ ts.length →
      (faceToks ht ts i).length = ts.length - 1
  | _ :: _, 0, _, _ => rfl
  | [_], _ + 1, _, _ => rfl
  | _ :: _ :: _, 1, _, _ => rfl
  | u :: v :: ws, k + 2, _, hi => by
      have ih := faceToks_length ht (v :: ws) (k + 1) (List.cons_ne_nil v ws) (by
        simp only [List.length_cons] at hi ⊢; omega)
      simp only [faceToks, List.length_cons, ih]; omega

private def simplexToToks {C : Type u} [SmallCategory C] {ht : IsTameCategory C}
    {μ : Set (Morphism C)} {d : ℕ} (F : ComposableArrows (NFCat ht μ) d) :
    List (Tok C μ) :=
  List.ofFn fun i : Fin d =>
    (F.map (homOfLE (show (i.castSucc : Fin (d + 1)) ≤ i.succ from Nat.le_succ i.1))).1.toFlat

private lemma nerve_nonDegenerate_iff {C : Type u} [SmallCategory C]
    {ht : IsTameCategory C} {μ : Set (Morphism C)} {d : ℕ}
    (F : (nerve (NFCat ht μ)).obj (op (SimplexCategory.mk d))) :
    F ∈ (nerve (NFCat ht μ)).nonDegenerate d ↔
      ∀ i : Fin d, (F.map (homOfLE (show (i.castSucc : Fin (d + 1)) ≤ i.succ from
        Nat.le_succ i.1))).1.length ≠ 0 := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate]
  cases d with
  | zero => simp [SSet.degenerate_zero]
  | succ m =>
    simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range]
    constructor
    · intro hnd i hnil
      have hψ : ∀ (j : Fin (m + 2)),
          i.succ.succAbove (i.predAbove j) = if j = i.succ then i.castSucc else j := by
        intro j
        apply Fin.ext
        by_cases h1 : j.1 ≤ i.1
        · have hle : j ≤ i.castSucc := Fin.le_def.2 h1
          have hne : j ≠ i.succ := fun h => by rw [h] at h1; exact Nat.not_succ_le_self i.1 h1
          rw [if_neg hne]
          have hpv : (i.predAbove j).1 = j.1 := by
            rw [Fin.predAbove_of_le_castSucc i j hle]; rfl
          have hlt2 : (i.predAbove j).castSucc < i.succ := by
            rw [Fin.lt_def]; change (i.predAbove j).1 < i.1 + 1; omega
          rw [Fin.succAbove_of_castSucc_lt i.succ _ hlt2]; exact hpv
        · have hlt1 : i.castSucc < j := Fin.lt_def.2 (Nat.lt_of_not_ge h1)
          have hpv : (i.predAbove j).1 = j.1 - 1 := by
            rw [Fin.predAbove_of_castSucc_lt i j hlt1]; rfl
          by_cases hji : j = i.succ
          · subst hji; rw [if_pos rfl]
            have hlt2 : (i.predAbove i.succ).castSucc < i.succ :=
              Fin.lt_def.2 (by simp only [Fin.val_castSucc, hpv, Fin.val_succ]; omega)
            rw [Fin.succAbove_of_castSucc_lt i.succ _ hlt2]
            exact hpv.trans (by change i.1 + 1 - 1 = i.1; omega)
          · rw [if_neg hji]
            have hjv : j.1 ≠ i.1 + 1 := fun h => hji (Fin.ext h)
            have hle2 : i.succ ≤ (i.predAbove j).castSucc := by
              rw [Fin.le_def]; change i.1 + 1 ≤ (i.predAbove j).1; omega
            rw [Fin.succAbove_of_le_castSucc i.succ _ hle2]
            change (i.predAbove j).1 + 1 = j.1; omega
      have hf_eq : F.obj i.castSucc = F.obj i.succ := by
        set φ := F.map (homOfLE (show (i.castSucc : Fin (m + 2)) ≤ i.succ from Nat.le_succ i.1))
        rcases hcs : F.obj i.castSucc with ⟨a⟩
        rcases hsu : F.obj i.succ with ⟨b⟩
        let hφ' : (⟨a⟩ : NFCat ht μ) ⟶ ⟨b⟩ := eqToHom hcs.symm ≫ φ ≫ eqToHom hsu
        have hlen' : hφ'.1.length = 0 := by
          have : ∀ {u₁ u₂ v₁ v₂ : NFCat ht μ} (e₁ : u₁ = u₂) (e₂ : v₁ = v₂) (g : u₂ ⟶ v₁),
              (eqToHom e₁ ≫ g ≫ eqToHom e₂).1.length = g.1.length := by
            rintro _ _ _ _ rfl rfl g; simp
          dsimp only [hφ']; exact (this hcs.symm hsu φ).trans hnil
        rcases hφ' with ⟨p, _⟩
        cases p with
        | nil => rfl
        | cons _ _ => simp [GPath.length] at hlen'
      have hφ_id : F.map (homOfLE (show (i.castSucc : Fin (m + 2)) ≤ i.succ from Nat.le_succ i.1)) =
          eqToHom hf_eq := by
        set φ := F.map (homOfLE (show (i.castSucc : Fin (m + 2)) ≤ i.succ from Nat.le_succ i.1))
        have hgen : ∀ {u v : NFCat ht μ} (he : u = v) (g : u ⟶ v),
            g.1.length = 0 → g = eqToHom he := by
          rintro ⟨a⟩ _ rfl ⟨p, _⟩ hl
          apply Subtype.ext
          cases p with
          | nil => rfl
          | cons _ _ => simp [GPath.length] at hl
        exact hgen hf_eq φ hnil
      refine hnd ⟨i, (nerve (NFCat ht μ)).δ i.succ F,
        ComposableArrows.ext (fun j => ?_) (fun k hk => ?_)⟩
      · change F.obj (i.succ.succAbove (i.predAbove j)) = F.obj j
        rw [hψ j]; split_ifs with hji
        · subst hji; exact hf_eq
        · rfl
      · let G : ComposableArrows (NFCat ht μ) (m + 1) := F
        set j₁ : Fin (m + 2) := ⟨k, Nat.lt_succ_of_lt hk⟩
        set j₂ : Fin (m + 2) := ⟨k + 1, Nat.succ_lt_succ hk⟩
        have hmap_eq : ∀ {a₁ a₂ b₁ b₂ : Fin (m + 2)} (ea : a₁ = a₂) (eb : b₁ = b₂)
            (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂),
            G.map (homOfLE h₁) =
              eqToHom (congrArg G.obj ea) ≫ G.map (homOfLE h₂) ≫
                eqToHom (congrArg G.obj eb.symm) := by
          rintro a _ b _ rfl rfl _ _; simp
        have hφ_id' : G.map (homOfLE (Nat.le_succ i.1 : i.castSucc ≤ i.succ)) = eqToHom hf_eq :=
          hφ_id
        have hgoal : ∀ (e₁ : G.obj (i.succ.succAbove (i.predAbove j₁)) = G.obj j₁)
            (e₂ : G.obj j₂ = G.obj (i.succ.succAbove (i.predAbove j₂)))
            (h₁ : i.succ.succAbove (i.predAbove j₁) ≤ i.succ.succAbove (i.predAbove j₂)),
            G.map (homOfLE h₁) = eqToHom e₁ ≫ G.map (homOfLE (Nat.le_succ k : j₁ ≤ j₂)) ≫
              eqToHom e₂ := by
          intro e₁ e₂ h₁
          by_cases h1 : j₂ = i.succ
          · have hj1 : j₁ = i.castSucc := Fin.ext (by
              have := congrArg Fin.val h1; change k + 1 = i.1 + 1 at this; change k = i.1; omega)
            have ea : i.succ.succAbove (i.predAbove j₁) = i.castSucc := by
              rw [hψ j₁, if_neg (by rw [hj1]; exact ne_of_lt (Fin.lt_def.2 (Nat.lt_succ_self i.1))),
                hj1]
            have eb : i.succ.succAbove (i.predAbove j₂) = i.castSucc := by rw [hψ j₂, if_pos h1]
            have hid : G.map (homOfLE (le_refl i.castSucc)) = 𝟙 _ := G.map_id i.castSucc
            rw [hmap_eq ea eb h₁ (le_refl i.castSucc), hid,
              hmap_eq hj1 h1 (Nat.le_succ k : j₁ ≤ j₂) (Nat.le_succ i.1 : i.castSucc ≤ i.succ),
              hφ_id']; simp
          · by_cases h2 : j₁ = i.succ
            · have ea : i.succ.succAbove (i.predAbove j₁) = i.castSucc := by rw [hψ j₁, if_pos h2]
              have eb : i.succ.succAbove (i.predAbove j₂) = j₂ := by rw [hψ j₂, if_neg h1]
              have hle_cj : i.castSucc ≤ j₂ := Fin.le_def.2 (by
                have := congrArg Fin.val h2; change k = i.1 + 1 at this; change i.1 ≤ k + 1; omega)
              have hle_sj : i.succ ≤ j₂ := Fin.le_def.2 (by
                have := congrArg Fin.val h2; change k = i.1 + 1 at this
                change i.1 + 1 ≤ k + 1; omega)
              have hcomp : G.map (homOfLE hle_cj) =
                  G.map (homOfLE (Nat.le_succ i.1 : i.castSucc ≤ i.succ)) ≫
                    G.map (homOfLE hle_sj) := by
                rw [← G.map_comp, homOfLE_comp]
              rw [hmap_eq ea eb h₁ hle_cj, hcomp, hφ_id',
                hmap_eq h2 rfl (Nat.le_succ k : j₁ ≤ j₂) hle_sj]; simp
            · have ea : i.succ.succAbove (i.predAbove j₁) = j₁ := by rw [hψ j₁, if_neg h2]
              have eb : i.succ.succAbove (i.predAbove j₂) = j₂ := by rw [hψ j₂, if_neg h1]
              exact hmap_eq ea eb h₁ (Nat.le_succ k : j₁ ≤ j₂)
        exact hgoal _ _ _
    · rintro h ⟨i, G, rfl⟩
      refine h i ?_
      change (G.map (homOfLE _)).1.length = 0
      have heq : i.predAbove i.castSucc = i.predAbove i.succ := by
        apply Fin.ext
        rw [Fin.predAbove_of_le_castSucc i i.castSucc le_rfl,
          Fin.predAbove_of_castSucc_lt i i.succ (Fin.lt_def.2 (Nat.lt_succ_self i.1))]
        rfl
      have hgen : ∀ {a b : Fin (m + 1)} (hab : a = b) (hle : a ≤ b),
          (G.map (homOfLE hle)).1.length = 0 := by
        rintro a _ rfl _
        exact congrArg (fun φ => φ.1.length) ((G : ComposableArrows (NFCat ht μ) m).map_id a)
      exact hgen heq _

private lemma notMem_baseSubcomplex_iff {C : Type u} [SmallCategory C]
    {ht : IsTameCategory C} {μ : Set (Morphism C)} {d : ℕ}
    (F : (nerve (NFCat ht μ)).obj (op (SimplexCategory.mk d))) :
    F ∉ (baseSubcomplex ht μ).obj (op (SimplexCategory.mk d)) ↔
      HasGToks (simplexToToks F) := by
  simp only [baseSubcomplex, HasGToks, simplexToToks, List.mem_ofFn, tokHasG]
  constructor
  · intro hnot
    by_contra hall
    apply hnot
    intro a b φ
    have hstep : ∀ k (hk : k < d),
        (F.map (homOfLE (show (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (d + 1)) ≤ ⟨k + 1,
          Nat.succ_lt_succ hk⟩
          from Nat.le_succ k))).1.hasG = false := by
      intro k hk
      have hne : (F.map (homOfLE (show (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (d + 1)) ≤
          ⟨k + 1, Nat.succ_lt_succ hk⟩ from Nat.le_succ k))).1.hasG ≠ true := fun ht' =>
        hall ⟨_, ⟨⟨k, hk⟩, rfl⟩, (toFlat_hasG _).trans ht'⟩
      exact Bool.eq_false_iff.2 hne
    have hle : a.1 ≤ b.1 := leOfHom φ
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
    have hind : ∀ (r : ℕ) (hr : a.1 + r ≤ d),
        (F.map (homOfLE (show a ≤ ⟨a.1 + r, Nat.lt_succ_of_le hr⟩ from
          Nat.le_add_right a.1 r))).1.hasG = false := by
      intro r
      induction r with
      | zero =>
        intro hr
        have ha : (⟨a.1 + 0, Nat.lt_succ_of_le hr⟩ : Fin (d + 1)) = a := Fin.ext rfl
        have : ∀ {x y : Fin (d + 1)} (h : x = y) (ψ : x ⟶ y), (F.map ψ).1.hasG = false := by
          rintro x _ rfl ψ
          rw [Subsingleton.elim ψ (𝟙 x), F.map_id]; rfl
        exact this ha.symm _
      | succ r ih =>
        intro hr
        have hfac : homOfLE (show a ≤ ⟨a.1 + (r + 1), Nat.lt_succ_of_le hr⟩ from
            Nat.le_add_right _ _) =
          homOfLE (show a ≤ ⟨a.1 + r, Nat.lt_succ_of_le (by omega)⟩ from Nat.le_add_right _ _) ≫
          homOfLE (show (⟨a.1 + r, Nat.lt_succ_of_le (by omega)⟩ : Fin (d + 1)) ≤
            ⟨a.1 + r + 1, Nat.lt_succ_of_le hr⟩ from Nat.le_succ _) := rfl
        rw [hfac, F.map_comp]
        refine GPath.nf_hasG_false ?_
        rw [GPath.hasG_append, ih (by omega), hstep (a.1 + r) (by omega)]
        rfl
    have hbm : (⟨a.1 + m, Nat.lt_succ_of_le (by omega)⟩ : Fin (d + 1)) = b := Fin.ext hm.symm
    have hfin := hind m (by omega)
    have : ∀ {x : Fin (d + 1)} (hx : x = b) (ψ : a ⟶ x) (φ' : a ⟶ b),
        (F.map ψ).1.hasG = false → (F.map φ').1.hasG = false := by
      rintro x rfl ψ φ' h; rwa [Subsingleton.elim φ' ψ]
    exact this hbm _ φ hfin
  · rintro ⟨_, ⟨i, rfl⟩, hg⟩ hmem
    have hf := hmem (homOfLE (show i.castSucc ≤ i.succ from Nat.le_succ i.1))
    rw [toFlat_hasG, hf] at hg
    cases hg

private lemma simplexToToks_valid {C : Type u} [SmallCategory C]
    {ht : IsTameCategory C} {μ : Set (Morphism C)}
    (s : (baseSubcomplex ht μ).N) : SigValid ht (simplexToToks s.simplex) := by
  have hnd := (nerve_nonDegenerate_iff (d := s.dim) s.simplex).1 s.nonDegenerate
  have hhg := (notMem_baseSubcomplex_iff s.simplex).1 s.notMem
  refine ⟨?_, ?_, ?_, hhg⟩
  · rcases hhg with ⟨w, hw, _⟩
    exact List.ne_nil_of_mem hw
  · intro w hw
    simp only [simplexToToks, List.mem_ofFn] at hw
    rcases hw with ⟨i, rfl⟩
    set p := (s.simplex.map (homOfLE (show i.castSucc ≤ i.succ from Nat.le_succ i.1)))
    refine ⟨?_, toFlat_wchain p.1, (toFlat_isIrr_iff p.1).2 p.2⟩
    exact fun hnil => hnd i (by rw [← toFlat_length, hnil]; rfl)
  · rw [TChain, List.isChain_iff_getElem]
    intro k hk
    simp only [simplexToToks, List.length_ofFn, List.getElem_ofFn] at hk ⊢
    set p₁ := s.simplex.map (homOfLE (show (⟨k, by omega⟩ : Fin (s.dim + 1)) ≤
      ⟨k + 1, by omega⟩ from Nat.le_succ k))
    set p₂ := s.simplex.map (homOfLE (show (⟨k + 1, by omega⟩ : Fin (s.dim + 1)) ≤
      ⟨k + 2, by omega⟩ from Nat.le_succ (k + 1)))
    have hne₁ : p₁.1.toFlat ≠ [] := fun hn =>
      hnd ⟨k, by omega⟩ (by rw [← toFlat_length, hn]; rfl)
    have hne₂ : p₂.1.toFlat ≠ [] := fun hn =>
      hnd ⟨k + 1, by omega⟩ (by rw [← toFlat_length, hn]; rfl)
    rw [tokTgt, tokSrc, List.getLast?_eq_some_getLast hne₁, List.head?_eq_some_head hne₂]
    simp only [Option.map_some]
    exact congrArg some ((toFlat_getLast_tgt p₁.1 _ (List.getLast?_eq_some_getLast hne₁)).trans
      (toFlat_head_src p₂.1 _ (List.head?_eq_some_head hne₂)).symm)

private def tokToHom {C : Type u} [SmallCategory C] {ht : IsTameCategory C}
    {μ : Set (Morphism C)} :
    ∀ (u : Tok C μ) (hu : TokOk ht u),
      (⟨(u.head hu.1).src⟩ : NFCat ht μ) ⟶ ⟨(u.getLast hu.1).tgt⟩
  | [], hu => (hu.1 rfl).elim
  | l :: ws, ⟨_, hwc, hirr⟩ =>
      ⟨ofFlatAux l ws hwc,
        (toFlat_isIrr_iff _).1 ((toFlat_ofFlatAux l ws hwc).symm ▸ hirr)⟩

private lemma tokToHom_toFlat {C : Type u} [SmallCategory C] {ht : IsTameCategory C}
    {μ : Set (Morphism C)} :
    ∀ (u : Tok C μ) (hu : TokOk ht u), (tokToHom u hu).1.toFlat = u
  | [], hu => (hu.1 rfl).elim
  | l :: ws, ⟨_, hwc, _⟩ => toFlat_ofFlatAux l ws hwc

private noncomputable def toksToSimplex {C : Type u} [SmallCategory C]
    {ht : IsTameCategory C} {μ : Set (Morphism C)}
    (ts : List (Tok C μ)) (hv : SigValid ht ts) :
    ComposableArrows (NFCat ht μ) ts.length := by
  have hd : 0 < ts.length := List.length_pos_of_ne_nil hv.1
  have hok : ∀ k (hk : k < ts.length), TokOk ht ts[k] := fun k hk =>
    hv.2.1 ts[k] (List.getElem_mem hk)
  let vObj : Fin (ts.length + 1) → NFCat ht μ := fun j =>
    if hj : j.1 < ts.length then
      ⟨(ts[j.1].head (hok j.1 hj).1).src⟩
    else
      ⟨(ts[ts.length - 1].getLast (hok (ts.length - 1) (by omega)).1).tgt⟩
  have hsrc : ∀ k (hk : k < ts.length),
      (vObj ⟨k, by omega⟩).obj = (ts[k].head (hok k hk).1).src := fun k hk => by
    simp [vObj, dif_pos hk]
  have htgt : ∀ k (hk : k < ts.length),
      (vObj ⟨k + 1, by omega⟩).obj = (ts[k].getLast (hok k hk).1).tgt := fun k hk => by
    by_cases hk1 : k + 1 < ts.length
    · simp only [vObj, dif_pos hk1]
      have hch := (List.isChain_iff_getElem.1 hv.2.2.1) k (by omega)
      rw [tokTgt, tokSrc, List.getLast?_eq_some_getLast (hok k hk).1,
        List.head?_eq_some_head (hok (k + 1) hk1).1] at hch
      exact (Option.some.inj hch).symm
    · have heq : k = ts.length - 1 := by omega
      simp only [vObj, dif_neg hk1]
      have hsub : ∀ (a b : ℕ) (ha : a < ts.length) (hb : b < ts.length), a = b →
          (ts[a]'ha |>.getLast (hok a ha).1).tgt = (ts[b]'hb |>.getLast (hok b hb).1).tgt := by
        rintro a _ _ _ rfl; rfl
      exact hsub _ _ (by omega) hk heq.symm
  refine ComposableArrows.mkOfObjOfMapSucc vObj fun i => ?_
  let k : ℕ := i.1
  have hk : k < ts.length := i.2
  set w := ts[k]
  have hw := hok k hk
  exact eqToHom (congrArg NFCat.mk (hsrc k hk)) ≫ tokToHom w hw ≫
    eqToHom (congrArg NFCat.mk (htgt k hk).symm)

private lemma simplexToToks_toksToSimplex {C : Type u} [SmallCategory C]
    {ht : IsTameCategory C} {μ : Set (Morphism C)}
    (ts : List (Tok C μ)) (hv : SigValid ht ts) :
    simplexToToks (toksToSimplex ts hv) = ts := by
  apply List.ext_getElem (by simp [simplexToToks])
  intro k hk₁ hk₂
  simp only [simplexToToks, List.getElem_ofFn]
  change ((toksToSimplex ts hv).map' k (k + 1) (by omega) (by omega)).1.toFlat = ts[k]
  unfold toksToSimplex
  rw [ComposableArrows.mkOfObjOfMapSucc_map_succ (i := k) (hi := hk₂)]
  dsimp only
  have hcast : ∀ {u₁ u₂ v₁ v₂ : NFCat ht μ} (e₁ : u₁ = u₂) (e₂ : v₁ = v₂) (φ : u₂ ⟶ v₁),
      (eqToHom e₁ ≫ φ ≫ eqToHom e₂).1.toFlat = φ.1.toFlat := by
    rintro _ _ _ _ rfl rfl φ; simp
  exact (hcast _ _ _).trans (tokToHom_toFlat _ _)

private lemma composableArrows_eq_of_simplexToToks {C : Type u} [SmallCategory C]
    {ht : IsTameCategory C} {μ : Set (Morphism C)} {d : ℕ}
    {F G : ComposableArrows (NFCat ht μ) d} (hd : 0 < d)
    (hndF : ∀ i : Fin d, (F.map (homOfLE (show i.castSucc ≤ i.succ from
      Nat.le_succ i.1))).1.length ≠ 0)
    (heq : simplexToToks F = simplexToToks G) : F = G := by
  have htok : ∀ k (hk : k < d),
      (F.map (homOfLE (show (⟨k, by omega⟩ : Fin (d + 1)) ≤ ⟨k + 1, by omega⟩ from
        Nat.le_succ k))).1.toFlat =
      (G.map (homOfLE (show (⟨k, by omega⟩ : Fin (d + 1)) ≤ ⟨k + 1, by omega⟩ from
        Nat.le_succ k))).1.toFlat := fun k hk => by
    have := congrArg (fun l => l[k]?) heq
    simpa [simplexToToks, hk] using this
  have hneF : ∀ k (hk : k < d),
      (F.map (homOfLE (show (⟨k, by omega⟩ : Fin (d + 1)) ≤ ⟨k + 1, by omega⟩ from
        Nat.le_succ k))).1.toFlat ≠ [] := fun k hk hn => by
    exact hndF ⟨k, hk⟩ (by rw [← toFlat_length, hn]; rfl)
  have hobj : ∀ j : Fin (d + 1), F.obj j = G.obj j := fun j => by
    by_cases hj : j.1 < d
    · have hne := hneF j.1 hj
      have hneG : (G.map (homOfLE (show (⟨j.1, by omega⟩ : Fin (d + 1)) ≤ ⟨j.1 + 1, by omega⟩
          from Nat.le_succ j.1))).1.toFlat ≠ [] := htok j.1 hj ▸ hne
      have hsF := toFlat_head_src _ _ (List.head?_eq_some_head hne)
      have hsG := toFlat_head_src _ _ (List.head?_eq_some_head hneG)
      have hhd : ((F.map (homOfLE (show (⟨j.1, by omega⟩ : Fin (d + 1)) ≤ ⟨j.1 + 1, by omega⟩
          from Nat.le_succ j.1))).1.toFlat.head hne) =
          ((G.map (homOfLE (show (⟨j.1, by omega⟩ : Fin (d + 1)) ≤ ⟨j.1 + 1, by omega⟩
          from Nat.le_succ j.1))).1.toFlat.head hneG) := by
        simp [htok j.1 hj]
      exact congrArg NFCat.mk (hsF.symm.trans ((congrArg FGen.src hhd).trans hsG))
    · have hj' : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by have := j.2; dsimp; omega)
      subst hj'
      have hk : d - 1 < d := by omega
      have hne := hneF (d - 1) hk
      have hneG := htok (d - 1) hk ▸ hne
      have htF := toFlat_getLast_tgt _ _ (List.getLast?_eq_some_getLast hne)
      have htG := toFlat_getLast_tgt _ _ (List.getLast?_eq_some_getLast hneG)
      have hls : ((F.map (homOfLE (show (⟨d - 1, by omega⟩ : Fin (d + 1)) ≤
          ⟨d - 1 + 1, by omega⟩ from Nat.le_succ _))).1.toFlat.getLast hne) =
          ((G.map (homOfLE (show (⟨d - 1, by omega⟩ : Fin (d + 1)) ≤
          ⟨d - 1 + 1, by omega⟩ from Nat.le_succ _))).1.toFlat.getLast hneG) := by
        simp [htok (d - 1) hk]
      have hidx : (⟨d - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ :=
        Fin.ext (by dsimp; omega)
      have h1 : (F.obj ⟨d, Nat.lt_succ_self d⟩).obj = _ :=
        (congrArg (fun i => (F.obj i).obj) hidx.symm).trans htF.symm
      have h2 : (G.obj ⟨d, Nat.lt_succ_self d⟩).obj = _ :=
        (congrArg (fun i => (G.obj i).obj) hidx.symm).trans htG.symm
      exact congrArg NFCat.mk (h1.trans ((congrArg FGen.tgt hls).trans h2.symm))
  refine ComposableArrows.ext hobj fun k hk => ?_
  have htf := htok k hk
  have hgen : ∀ {u₁ u₂ v₁ v₂ : NFCat ht μ} (hu : u₁ = u₂) (hv : v₁ = v₂)
      (φ : u₁ ⟶ v₁) (ψ : u₂ ⟶ v₂), φ.1.toFlat = ψ.1.toFlat →
      φ = eqToHom hu ≫ ψ ≫ eqToHom hv.symm := by
    rintro u _ v _ rfl rfl φ ψ h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact Subtype.ext (toFlat_inj h)
  exact hgen (hobj _) (hobj _) _ _ htf

private noncomputable def sigEquiv {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) :
    (baseSubcomplex ht μ).N ≃ { ts : List (Tok C μ) // SigValid ht ts } where
  toFun s := ⟨simplexToToks s.simplex, simplexToToks_valid s⟩
  invFun σ := SSet.Subcomplex.N.mk (n := σ.1.length) (toksToSimplex σ.1 σ.2)
    (by
      refine (nerve_nonDegenerate_iff (d := σ.1.length) (toksToSimplex σ.1 σ.2)).2 ?_
      intro i hnil
      have hst := simplexToToks_toksToSimplex σ.1 σ.2
      have hki : (simplexToToks (toksToSimplex σ.1 σ.2))[i.1]'(by simp [simplexToToks]) =
          σ.1[i.1]'i.2 := by simp [hst]
      simp only [simplexToToks, List.getElem_ofFn] at hki
      have hlen0 : (σ.1[i.1]).length = 0 := by rw [← hki, toFlat_length]; exact hnil
      exact (σ.2.2.1 σ.1[i.1] (List.getElem_mem i.2)).1 (List.eq_nil_of_length_eq_zero hlen0))
    (by
      exact (notMem_baseSubcomplex_iff (d := σ.1.length) (toksToSimplex σ.1 σ.2)).2
        ((simplexToToks_toksToSimplex σ.1 σ.2).symm ▸ σ.2.2.2.2))
  left_inv s := by
    have hst := simplexToToks_toksToSimplex (simplexToToks s.simplex) (simplexToToks_valid s)
    have hlen : (simplexToToks s.simplex).length = s.dim := by simp [simplexToToks]
    have hpos : 0 < s.dim := by
      rw [← hlen]; exact List.length_pos_of_ne_nil (simplexToToks_valid s).1
    rw [SSet.Subcomplex.N.eq_iff_sMk_eq]
    have hgen : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂)
        (F : (nerve (NFCat ht μ)).obj (op (SimplexCategory.mk d₁)))
        (G : (nerve (NFCat ht μ)).obj (op (SimplexCategory.mk d₂))),
        0 < d₂ →
        (∀ i : Fin d₂, (G.map (homOfLE (show i.castSucc ≤ i.succ from
          Nat.le_succ i.1))).1.length ≠ 0) →
        simplexToToks F = simplexToToks G →
        SSet.S.mk F = SSet.S.mk G := by
      rintro d _ rfl F G hdp hndG hfg
      congr 1
      exact (composableArrows_eq_of_simplexToToks hdp hndG hfg.symm).symm
    exact hgen _ s.dim hlen _ s.simplex hpos
      ((nerve_nonDegenerate_iff (d := s.dim) s.simplex).1 s.nonDegenerate) hst
  right_inv σ := Subtype.ext (simplexToToks_toksToSimplex σ.1 σ.2)

private lemma simplexToToks_δ {C : Type u} [SmallCategory C]
    {ht : IsTameCategory C} {μ : Set (Morphism C)} {d : ℕ}
    (F : (nerve (NFCat ht μ)).obj (op (SimplexCategory.mk (d + 1)))) (j : Fin (d + 2)) :
    simplexToToks ((nerve (NFCat ht μ)).δ j F) = faceToks ht (simplexToToks F) j.1 := by
  have hface_get : ∀ (ts : List (Tok C μ)) (m : ℕ) (hm : ts.length = m + 1)
      (i : ℕ) (hi : i ≤ m + 1) (k : ℕ) (hk : k < m),
      (faceToks ht ts i)[k]'(by
        rw [faceToks_length ht ts i (by intro h; simp [h] at hm) (by omega), hm]; omega) =
      if i = 0 then ts[k + 1]'(by omega)
      else if k + 1 < i then ts[k]'(by omega)
      else if k + 1 = i then fnf ht (ts[k]'(by omega) ++ ts[k + 1]'(by omega))
      else ts[k + 1]'(by omega) := by
    intro ts m hm i hi k hk
    induction ts generalizing m i k with
    | nil => simp at hm
    | cons u rest ih =>
      cases i with
      | zero => simp [faceToks]
      | succ i' =>
        cases rest with
        | nil => simp at hm; omega
        | cons v ws =>
          cases i' with
          | zero =>
            cases k with
            | zero => simp [faceToks]
            | succ k' => simp [faceToks]
          | succ i'' =>
            cases k with
            | zero => simp [faceToks]
            | succ k' =>
              cases m with
              | zero => omega
              | succ m' =>
                have hrec := ih m' (by simp at hm ⊢; omega) (i'' + 1)
                  (by simp at hm hi; omega) k' (by omega)
                simp only [faceToks, List.getElem_cons_succ, hrec]
                split_ifs with h1 h2 h3 h4 h5 <;> try rfl
                all_goals omega
  have hlenF : (simplexToToks F).length = d + 1 := by simp [simplexToToks]
  have hlenR : (faceToks ht (simplexToToks F) j.1).length = d := by
    rw [faceToks_length ht _ j.1 (by intro h; simp [h] at hlenF) (by rw [hlenF]; omega), hlenF]
    rfl
  apply List.ext_getElem (by rw [hlenR]; simp [simplexToToks])
  intro k hk₁ hk₂
  have hk : k < d := by simpa [simplexToToks] using hk₁
  rw [hface_get (simplexToToks F) d hlenF j.1 (by omega) k hk]
  simp only [simplexToToks, List.getElem_ofFn]
  have hδmap : (((nerve (NFCat ht μ)).δ j F).map
      (homOfLE (show (⟨k, by omega⟩ : Fin (d + 1)) ≤ ⟨k + 1, by omega⟩ from Nat.le_succ k))) =
      F.map (homOfLE (show j.succAbove ⟨k, by omega⟩ ≤ j.succAbove ⟨k + 1, by omega⟩ from
        (Fin.strictMono_succAbove j).monotone (Nat.le_succ k))) := rfl
  have hsame : ∀ (a₁ b₁ a₂ b₂ : Fin (d + 2)) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂),
      a₁ = a₂ → b₁ = b₂ → (F.map (homOfLE h₁)).1.toFlat = (F.map (homOfLE h₂)).1.toFlat := by
    rintro a b _ _ _ _ rfl rfl; rfl
  refine (congrArg (fun m => m.1.toFlat) hδmap).trans ?_
  have hsa_lt : ∀ (m : ℕ) (hm : m < d + 1), m < j.1 →
      j.succAbove ⟨m, hm⟩ = ⟨m, by omega⟩ := fun m hm hmj => by
    apply Fin.ext; rw [Fin.succAbove, if_pos (Fin.lt_def.2 hmj)]; rfl
  have hsa_ge : ∀ (m : ℕ) (hm : m < d + 1), j.1 ≤ m →
      j.succAbove ⟨m, hm⟩ = ⟨m + 1, by omega⟩ := fun m hm hmj => by
    apply Fin.ext; rw [Fin.succAbove, if_neg (by rw [Fin.lt_def]; dsimp; omega)]; rfl
  split_ifs with h0 hlt heq
  · exact hsame _ _ _ _ _ _ (hsa_ge k (by omega) (by omega))
      (hsa_ge (k + 1) (by omega) (by omega))
  · exact hsame _ _ _ _ _ _ (hsa_lt k (by omega) (by omega))
      (hsa_lt (k + 1) (by omega) (by omega))
  · have hcomp := hsame _ _ ⟨k, by omega⟩ ⟨k + 2, by omega⟩
      ((Fin.strictMono_succAbove j).monotone (Nat.le_succ k)) (Nat.le_add_right k 2)
      (hsa_lt k (by omega) (by omega)) (hsa_ge (k + 1) (by omega) (by omega))
    refine hcomp.trans ?_
    have hfac : homOfLE (show (⟨k, by omega⟩ : Fin (d + 2)) ≤ ⟨k + 2, by omega⟩ from
        Nat.le_add_right k 2) =
        homOfLE (show (⟨k, by omega⟩ : Fin (d + 2)) ≤ ⟨k + 1, by omega⟩ from Nat.le_succ k) ≫
        homOfLE (show (⟨k + 1, by omega⟩ : Fin (d + 2)) ≤ ⟨k + 2, by omega⟩ from
          Nat.le_succ (k + 1)) := rfl
    rw [hfac, F.map_comp]
    exact (fnf_toFlat ht _).symm.trans (congrArg (fnf ht) (toFlat_append _ _))
  · exact hsame _ _ _ _ _ _ (hsa_ge k (by omega) (by omega))
      (hsa_ge (k + 1) (by omega) (by omega))

/-! #### Period-4 single-arrow sequences and `SpecialRel` -/

private def gseqTok {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) (i : ℕ) : Tok C μ :=
  if i % 4 = 0 then [fg hm]
  else if i % 4 = 1 then [fc hm, fg hm]
  else if i % 4 = 2 then [fc hm]
  else [fg hm, fc hm]

private abbrev cseqTok {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) (i : ℕ) : Tok C μ :=
  gseqTok hm (i + 3)

private def gseqList {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) (s k : ℕ) : List (Tok C μ) :=
  (List.range k).map fun r => gseqTok hm (s + r)

private abbrev cseqList {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) (s k : ℕ) : List (Tok C μ) :=
  gseqList hm (s + 3) k

private def splitPair {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) (j : ℕ) : List (Tok C μ) :=
  if j % 2 = 0 then [[fg hm], [fc hm]] else [[fc hm], [fg hm]]

private lemma gseqList_append {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) (s a b : ℕ) :
    gseqList hm s (a + b) = gseqList hm s a ++ gseqList hm (s + a) b := by
  simp [gseqList, List.range_add, List.map_append, List.map_map, Function.comp_def, Nat.add_assoc]

private lemma gseqList_succ_left {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) (s k : ℕ) :
    gseqList hm s (k + 1) = gseqTok hm s :: gseqList hm (s + 1) k := by
  rw [Nat.add_comm k 1, gseqList_append]; rfl

private lemma gseqList_succ_right {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) (s k : ℕ) :
    gseqList hm s (k + 1) = gseqList hm s k ++ [gseqTok hm (s + k)] := by
  simp [gseqList, List.range_succ]

private lemma gseqTok_ok {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {x y : C} (hm : StrictMu μ x y) (i : ℕ) :
    TokOk ht (gseqTok hm i) := by
  have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · simp only [gseqTok, h, if_true]
    exact ⟨List.cons_ne_nil _ _, List.isChain_singleton _, firr_single ht _⟩
  · simp only [gseqTok, h]; dsimp
    exact ⟨List.cons_ne_nil _ _, List.IsChain.cons_cons rfl (List.isChain_singleton _),
      firr_cg ht (strictMu_lt hm) hm⟩
  · simp only [gseqTok, h]; dsimp
    exact ⟨List.cons_ne_nil _ _, List.isChain_singleton _, firr_single ht _⟩
  · simp only [gseqTok, h]; dsimp
    exact ⟨List.cons_ne_nil _ _, List.IsChain.cons_cons rfl (List.isChain_singleton _),
      firr_gc ht hm (strictMu_lt hm)⟩

private lemma gseqTok_link {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x y : C} (hm : StrictMu μ x y) (i : ℕ) :
    tokTgt (gseqTok hm i) = tokSrc (gseqTok hm (i + 1)) := by
  have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have h1 : (i + 1) % 4 = 1 := by omega
    simp [gseqTok, h, h1, tokTgt, tokSrc, FGen.src, FGen.tgt]
  · have h1 : (i + 1) % 4 = 2 := by omega
    simp [gseqTok, h, h1, tokTgt, tokSrc, FGen.src, FGen.tgt]
  · have h1 : (i + 1) % 4 = 3 := by omega
    simp [gseqTok, h, h1, tokTgt, tokSrc, FGen.src, FGen.tgt]
  · have h1 : (i + 1) % 4 = 0 := by omega
    simp [gseqTok, h, h1, tokTgt, tokSrc, FGen.src, FGen.tgt]

private lemma gseqTok_length {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x y : C} (hm : StrictMu μ x y) (i : ℕ) :
    (gseqTok hm i).length = if i % 2 = 0 then 1 else 2 := by
  have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have hp : i % 2 = 0 := by omega
    simp [gseqTok, h, hp]
  · have hp : i % 2 = 1 := by omega
    simp [gseqTok, h, hp]
  · have hp : i % 2 = 0 := by omega
    simp [gseqTok, h, hp]
  · have hp : i % 2 = 1 := by omega
    simp [gseqTok, h, hp]

private lemma gseqTok_pure {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x y : C} (hm : StrictMu μ x y) (i : ℕ) :
    ∀ l ∈ gseqTok hm i, l = fc hm ∨ l = fg hm := by
  have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> simp [gseqTok, h]

private lemma gseqTok_fnf_adj {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {x y : C} (hm : StrictMu μ x y) (i : ℕ) :
    fnf ht (gseqTok hm i ++ gseqTok hm (i + 1)) =
      if i % 4 = 0 ∨ i % 4 = 3 then [fg hm] else [fc hm] := by
  have hr2 : fnf ht [fc hm, fg hm, fc hm] = [fc hm] := by
    have hc : WChain [fc hm, fg hm, fc hm] :=
      .cons_cons rfl (.cons_cons rfl (List.isChain_singleton _))
    rw [fnf_eq_of_fred1 hc (.r2 (strictMu_lt hm) hm (strictMu_lt hm)
      (tameLE_refl x) (tameLE_refl y) [])]
    exact fnf_eq_self (firr_single ht _)
  have hr3 : fnf ht [fg hm, fc hm, fg hm] = [fg hm] := by
    have hc : WChain [fg hm, fc hm, fg hm] :=
      .cons_cons rfl (.cons_cons rfl (List.isChain_singleton _))
    rw [fnf_eq_of_fred1 hc (.r3 hm [])]
    exact fnf_eq_self (firr_single ht _)
  have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have h1 : (i + 1) % 4 = 1 := by omega
    simpa [gseqTok, h, h1] using hr3
  · have h1 : (i + 1) % 4 = 2 := by omega
    simpa [gseqTok, h, h1] using hr2
  · have h1 : (i + 1) % 4 = 3 := by omega
    simpa [gseqTok, h, h1] using hr2
  · have h1 : (i + 1) % 4 = 0 := by omega
    simpa [gseqTok, h, h1] using hr3

private lemma gseqTok_fnf_adj_length {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {x y : C} (hm : StrictMu μ x y) (i : ℕ) :
    (fnf ht (gseqTok hm i ++ gseqTok hm (i + 1))).length + 2 =
      (gseqTok hm i).length + (gseqTok hm (i + 1)).length := by
  rw [gseqTok_fnf_adj ht hm i, gseqTok_length, gseqTok_length]
  have hp : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hp with h | h
  · have h1 : (i + 1) % 2 = 1 := by omega
    split_ifs <;> simp_all
  · have h1 : (i + 1) % 2 = 0 := by omega
    split_ifs <;> simp_all

private lemma gseqTok_not_firr_adj {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {x y : C} (hm : StrictMu μ x y) (i : ℕ) :
    ¬ FIrr ht (gseqTok hm i ++ gseqTok hm (i + 1)) := by
  intro hi
  have heq := fnf_eq_self hi
  have hlen := gseqTok_fnf_adj_length ht hm i
  rw [heq, List.length_append] at hlen
  omega

private lemma gseqTok_fnf_same_odd {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {x y : C} (hm : StrictMu μ x y) (j : ℕ) :
    fnf ht (gseqTok hm (2 * j + 1) ++ gseqTok hm (2 * j + 1)) = gseqTok hm (2 * j + 1) := by
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hj | hj
  · have h1 : (2 * j + 1) % 4 = 1 := by omega
    simp only [gseqTok, h1]; dsimp
    have hc : WChain [fc hm, fg hm, fc hm, fg hm] :=
      .cons_cons rfl (.cons_cons rfl (.cons_cons rfl (List.isChain_singleton _)))
    rw [fnf_eq_of_fred1 hc (.r2 (strictMu_lt hm) hm (strictMu_lt hm)
      (tameLE_refl x) (tameLE_refl y) [fg hm])]
    exact fnf_eq_self (firr_cg ht (strictMu_lt hm) hm)
  · have h1 : (2 * j + 1) % 4 = 3 := by omega
    simp only [gseqTok, h1]; dsimp
    have hc : WChain [fg hm, fc hm, fg hm, fc hm] :=
      .cons_cons rfl (.cons_cons rfl (.cons_cons rfl (List.isChain_singleton _)))
    rw [fnf_eq_of_fred1 hc (.r3 hm [fc hm])]
    exact fnf_eq_self (firr_gc ht hm (strictMu_lt hm))

private def splitFst {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) (j : ℕ) : Tok C μ :=
  if j % 2 = 0 then [fg hm] else [fc hm]

private def splitSnd {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) (j : ℕ) : Tok C μ :=
  if j % 2 = 0 then [fc hm] else [fg hm]

private lemma splitPair_eq {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) (j : ℕ) :
    splitPair hm j = [splitFst hm j, splitSnd hm j] := by
  unfold splitPair splitFst splitSnd; split_ifs <;> rfl

private lemma splitFst_eq_gseq {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) (j : ℕ) :
    splitFst hm j = gseqTok hm (2 * j) := by
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hj | hj
  · have h : (2 * j) % 4 = 0 := by omega
    simp [splitFst, gseqTok, hj, h]
  · have h : (2 * j) % 4 = 2 := by omega
    simp [splitFst, gseqTok, hj, h]

private lemma splitSnd_eq_gseq {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) (j : ℕ) :
    splitSnd hm j = gseqTok hm (2 * j + 2) := by
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hj | hj
  · have h : (2 * j + 2) % 4 = 2 := by omega
    simp [splitSnd, gseqTok, hj, h]
  · have h : (2 * j + 2) % 4 = 0 := by omega
    simp [splitSnd, gseqTok, hj, h]

private lemma split_merge_eq_cseq {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) (j : ℕ) :
    splitFst hm j ++ splitSnd hm j = cseqTok hm (2 * j) := by
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hj | hj
  · have h : (2 * j + 3) % 4 = 3 := by omega
    simp [splitFst, splitSnd, cseqTok, gseqTok, hj, h]
  · have h : (2 * j + 3) % 4 = 1 := by omega
    simp [splitFst, splitSnd, cseqTok, gseqTok, hj, h]

private lemma splitSnd_cseq_eq_gseq {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x y : C} (hm : StrictMu μ x y) (j : ℕ) :
    splitSnd hm j ++ cseqTok hm (2 * j + 1) = gseqTok hm (2 * j + 1) := by
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hj | hj
  · have h1 : (2 * j + 4) % 4 = 0 := by omega
    have h2 : (2 * j + 1) % 4 = 1 := by omega
    simp [splitSnd, cseqTok, gseqTok, hj, h1, h2]
  · have h1 : (2 * j + 4) % 4 = 2 := by omega
    have h2 : (2 * j + 1) % 4 = 3 := by omega
    simp [splitSnd, cseqTok, gseqTok, hj, h1, h2]

private lemma cseq_even_eq_gseq_odd {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x y : C} (hm : StrictMu μ x y) (j : ℕ) :
    cseqTok hm (2 * j + 2) = gseqTok hm (2 * j + 1) := by
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hj | hj
  · have h1 : (2 * j + 5) % 4 = 1 := by omega
    have h2 : (2 * j + 1) % 4 = 1 := by omega
    simp [cseqTok, gseqTok, h1, h2]
  · have h1 : (2 * j + 5) % 4 = 3 := by omega
    have h2 : (2 * j + 1) % 4 = 3 := by omega
    simp [cseqTok, gseqTok, h1, h2]

private def IsPure {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} {x y : C}
    (hm : StrictMu μ x y) (ts : List (Tok C μ)) : Prop :=
  ∀ w ∈ ts, ∀ l ∈ w, l = fc hm ∨ l = fg hm

private lemma isPure_unique {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x₁ y₁ x₂ y₂ : C} {hm₁ : StrictMu μ x₁ y₁} {hm₂ : StrictMu μ x₂ y₂}
    {ts : List (Tok C μ)} (hg : HasGToks ts)
    (hp₁ : IsPure hm₁ ts) (hp₂ : IsPure hm₂ ts) : x₁ = x₂ ∧ y₁ = y₂ := by
  rcases hg with ⟨w, hw, hwg⟩
  rcases List.any_eq_true.1 hwg with ⟨l, hl, hlg⟩
  have h1 : l = fg hm₁ := (hp₁ w hw l hl).resolve_left fun hc => by rw [hc] at hlg; cases hlg
  have h2 : l = fg hm₂ := (hp₂ w hw l hl).resolve_left fun hc => by rw [hc] at hlg; cases hlg
  have h12 : fg hm₁ = fg hm₂ := h1.symm.trans h2
  injection h12 with hx hy
  exact ⟨hx, hy⟩

private lemma gseqList_tchain {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x y : C} (hm : StrictMu μ x y) (s k : ℕ) : TChain (gseqList hm s k) := by
  rw [TChain, List.isChain_iff_getElem]
  intro r hr
  simp only [gseqList, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range] at hr ⊢
  rw [show s + (r + 1) = (s + r) + 1 by omega]
  exact gseqTok_link hm (s + r)

private lemma gseqList_ok {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {x y : C} (hm : StrictMu μ x y) (s k : ℕ) :
    ∀ w ∈ gseqList hm s k, TokOk ht w := by
  intro w hw
  simp only [gseqList, List.mem_map, List.mem_range] at hw
  rcases hw with ⟨r, _, rfl⟩
  exact gseqTok_ok ht hm (s + r)

private lemma gseqList_pure {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x y : C} (hm : StrictMu μ x y) (s k : ℕ) : IsPure hm (gseqList hm s k) := by
  intro w hw l hl
  simp only [gseqList, List.mem_map, List.mem_range] at hw
  rcases hw with ⟨r, _, rfl⟩
  exact gseqTok_pure hm (s + r) l hl

/-- The 3 explicit special pair families on the single-arrow subcomplex `{c(x, y), g(y, x)}`. -/
private inductive SpecialRel {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} :
    List (Tok C μ) → List (Tok C μ) → ℕ → Prop where
  | spA {x y : C} (hm : StrictMu μ x y) (d : ℕ) (hd : 1 ≤ d) :
      SpecialRel (cseqList hm 0 d) ([fc hm] :: cseqList hm 0 d) 0
  | spB {x y : C} (hm : StrictMu μ x y) (j : ℕ) :
      SpecialRel (gseqList hm 0 (2 * j + 1))
        (gseqList hm 0 (2 * j) ++ splitPair hm j) (2 * j + 2)
  | spC {x y : C} (hm : StrictMu μ x y) (j m : ℕ) :
      SpecialRel (gseqList hm 0 (2 * j + 2) ++ cseqList hm (2 * j + 2) m)
        (gseqList hm 0 (2 * j) ++ splitPair hm j ++ cseqList hm (2 * j + 1) (m + 1))
        (2 * j + 2)

private def IsSpecial {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ts : List (Tok C μ)) : Prop :=
  (∃ u fi, SpecialRel ts u fi) ∨ (∃ s fi, SpecialRel s ts fi)

private lemma tchain_append_iff {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (a b : List (Tok C μ)) :
    TChain (a ++ b) ↔ TChain a ∧ TChain b ∧
      ∀ u ∈ a.getLast?, ∀ v ∈ b.head?, tokTgt u = tokSrc v :=
  List.isChain_append

private lemma specialRel_valid {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {s u : List (Tok C μ)} {fi : ℕ}
    (h : SpecialRel s u fi) :
    SigValid ht s ∧ SigValid ht u ∧
      ∃ (x y : C) (hm : StrictMu μ x y), IsPure hm s ∧ IsPure hm u := by
  have hfc_ok : ∀ {x y : C} (hm : StrictMu μ x y), TokOk ht [fc hm] := fun hm =>
    ⟨List.cons_ne_nil _ _, List.isChain_singleton _, firr_single ht _⟩
  have hfg_ok : ∀ {x y : C} (hm : StrictMu μ x y), TokOk ht [fg hm] := fun hm =>
    ⟨List.cons_ne_nil _ _, List.isChain_singleton _, firr_single ht _⟩
  have hsp_ok : ∀ {x y : C} (hm : StrictMu μ x y) (j : ℕ) (w : Tok C μ),
      w ∈ splitPair hm j → TokOk ht w := by
    intro x y hm j w hw
    unfold splitPair at hw; split_ifs at hw <;> simp at hw <;> rcases hw with rfl | rfl
    · exact hfg_ok hm
    · exact hfc_ok hm
    · exact hfc_ok hm
    · exact hfg_ok hm
  have hsp_ch : ∀ {x y : C} (hm : StrictMu μ x y) (j : ℕ), TChain (splitPair hm j) := by
    intro x y hm j
    unfold splitPair; split_ifs <;>
      exact List.IsChain.cons_cons (by simp [tokTgt, tokSrc, FGen.src, FGen.tgt])
        (List.isChain_singleton _)
  have hsp_pure : ∀ {x y : C} (hm : StrictMu μ x y) (j : ℕ), IsPure hm (splitPair hm j) := by
    intro x y hm j w hw l hl
    unfold splitPair at hw; split_ifs at hw <;> simp at hw
    all_goals rcases hw with rfl | rfl <;> simp at hl <;> subst hl <;> simp
  have hsp_g : ∀ {x y : C} (hm : StrictMu μ x y) (j : ℕ), HasGToks (splitPair hm j) := by
    intro x y hm j
    unfold splitPair; split_ifs
    · exact ⟨[fg hm], by simp, by simp [tokHasG, FGen.isG]⟩
    · exact ⟨[fg hm], by simp, by simp [tokHasG, FGen.isG]⟩
  have hsp_linkL : ∀ {x y : C} (hm : StrictMu μ x y) (j : ℕ),
      ∀ a ∈ (gseqList hm 0 (2 * j)).getLast?, ∀ b ∈ (splitPair hm j).head?,
        tokTgt a = tokSrc b := by
    intro x y hm j a ha b hb
    cases j with
    | zero => simp [gseqList] at ha
    | succ j' =>
      rw [show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, gseqList_succ_right] at ha
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.mem_def, Option.some.injEq, Nat.zero_add] at ha
      rw [splitPair_eq, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst ha; subst hb
      rw [splitFst_eq_gseq, show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega]
      exact gseqTok_link hm (2 * j' + 1)
  cases h with
  | @spA x y hm d hd =>
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
    have hcs : cseqList hm 0 (1 + d') = [fg hm, fc hm] :: gseqList hm 4 d' := by
      rw [Nat.add_comm 1 d']; exact gseqList_succ_left hm 3 d'
    have hgs : HasGToks (cseqList hm 0 (1 + d')) :=
      ⟨[fg hm, fc hm], by rw [hcs]; exact .head _, by simp [tokHasG, FGen.isG]⟩
    have hvs : SigValid ht (cseqList hm 0 (1 + d')) :=
      ⟨by rw [hcs]; simp, gseqList_ok ht hm 3 _, gseqList_tchain hm 3 _, hgs⟩
    have hvu : SigValid ht ([fc hm] :: cseqList hm 0 (1 + d')) :=
      ⟨List.cons_ne_nil _ _,
       fun w hw => (List.mem_cons.1 hw).elim (fun h => h ▸ hfc_ok hm) (gseqList_ok ht hm 3 _ w),
       by rw [hcs]; exact List.IsChain.cons_cons rfl (by rw [← hcs]; exact hvs.2.2.1),
       let ⟨w, hw, hg⟩ := hgs; ⟨w, .tail _ hw, hg⟩⟩
    exact ⟨hvs, hvu, x, y, hm, gseqList_pure hm 3 _, fun w hw l hl =>
      (List.mem_cons.1 hw).elim (fun h => by subst h; simp at hl; exact Or.inl hl)
        (fun h => gseqList_pure hm 3 _ w h l hl)⟩
  | @spB x y hm j =>
    have hgs : HasGToks (gseqList hm 0 (2 * j + 1)) :=
      ⟨[fg hm], by rw [gseqList_succ_left]; exact .head _, by simp [tokHasG, FGen.isG]⟩
    have hvs : SigValid ht (gseqList hm 0 (2 * j + 1)) :=
      ⟨by simp [gseqList], gseqList_ok ht hm 0 _, gseqList_tchain hm 0 _, hgs⟩
    have hvu : SigValid ht (gseqList hm 0 (2 * j) ++ splitPair hm j) :=
      ⟨by simp [splitPair_eq],
       fun w hw => (List.mem_append.1 hw).elim (gseqList_ok ht hm 0 _ w) (hsp_ok hm j w),
       (tchain_append_iff _ _).2 ⟨gseqList_tchain hm 0 _, hsp_ch hm j, hsp_linkL hm j⟩,
       let ⟨w, hw, hg⟩ := hsp_g hm j; ⟨w, List.mem_append_right _ hw, hg⟩⟩
    exact ⟨hvs, hvu, x, y, hm, gseqList_pure hm 0 _, fun w hw l hl =>
      (List.mem_append.1 hw).elim (fun h => gseqList_pure hm 0 _ w h l hl)
        (fun h => hsp_pure hm j w h l hl)⟩
  | @spC x y hm j m =>
    have hgs : HasGToks (gseqList hm 0 (2 * j + 2) ++ cseqList hm (2 * j + 2) m) :=
      ⟨[fg hm], List.mem_append_left _ (by
        rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, gseqList_succ_left]; exact .head _),
       by simp [tokHasG, FGen.isG]⟩
    have hvs : SigValid ht (gseqList hm 0 (2 * j + 2) ++ cseqList hm (2 * j + 2) m) :=
      ⟨by simp [gseqList],
       fun w hw => (List.mem_append.1 hw).elim (gseqList_ok ht hm 0 _ w)
         (gseqList_ok ht hm _ _ w),
       (tchain_append_iff _ _).2 ⟨gseqList_tchain hm 0 _, gseqList_tchain hm _ _, by
         intro a ha b hb
         cases m with
         | zero => simp [gseqList] at hb
         | succ m' =>
           rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, gseqList_succ_right] at ha
           rw [cseqList, gseqList_succ_left] at hb
           simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
             List.getLast?_singleton, List.head?_cons, Option.mem_def, Option.some.injEq,
             Nat.zero_add] at ha hb
           subst ha; subst hb
           change tokTgt (gseqTok hm (2 * j + 1)) = tokSrc (cseqTok hm (2 * j + 2))
           rw [cseq_even_eq_gseq_odd]
           rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hj | hj
           · have h1 : (2 * j + 1) % 4 = 1 := by omega
             simp [gseqTok, h1, tokTgt, tokSrc, FGen.src, FGen.tgt]
           · have h1 : (2 * j + 1) % 4 = 3 := by omega
             simp [gseqTok, h1, tokTgt, tokSrc, FGen.src, FGen.tgt]⟩,
       hgs⟩
    have hch1 : TChain (gseqList hm 0 (2 * j) ++ splitPair hm j) :=
      (tchain_append_iff _ _).2 ⟨gseqList_tchain hm 0 _, hsp_ch hm j, hsp_linkL hm j⟩
    have hvu : SigValid ht
        (gseqList hm 0 (2 * j) ++ splitPair hm j ++ cseqList hm (2 * j + 1) (m + 1)) :=
      ⟨by simp [gseqList],
       fun w hw => by
         rcases List.mem_append.1 hw with h1 | h2
         · exact (List.mem_append.1 h1).elim (gseqList_ok ht hm 0 _ w) (hsp_ok hm j w)
         · exact gseqList_ok ht hm _ _ w h2,
       (tchain_append_iff _ _).2 ⟨hch1, gseqList_tchain hm _ _, by
         intro a ha b hb
         rw [splitPair_eq] at ha
         rw [cseqList, gseqList_succ_left] at hb
         simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
           List.getLast?_cons_cons, List.getLast?_singleton, List.head?_cons,
           Option.mem_def, Option.some.injEq] at ha hb
         subst ha; subst hb
         rw [splitSnd_eq_gseq]
         change tokTgt (gseqTok hm (2 * j + 2)) = tokSrc (gseqTok hm (2 * j + 4))
         rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hj | hj
         · have h1 : (2 * j + 2) % 4 = 2 := by omega
           have h2 : (2 * j + 4) % 4 = 0 := by omega
           simp [gseqTok, h1, h2, tokTgt, tokSrc, FGen.src, FGen.tgt]
         · have h1 : (2 * j + 2) % 4 = 0 := by omega
           have h2 : (2 * j + 4) % 4 = 2 := by omega
           simp [gseqTok, h1, h2, tokTgt, tokSrc, FGen.src, FGen.tgt]⟩,
       let ⟨w, hw, hg⟩ := hsp_g hm j
       ⟨w, List.mem_append_left _ (List.mem_append_right _ hw), hg⟩⟩
    exact ⟨hvs, hvu, x, y, hm,
      fun w hw l hl => (List.mem_append.1 hw).elim (fun h => gseqList_pure hm 0 _ w h l hl)
        (fun h => gseqList_pure hm _ _ w h l hl),
      fun w hw l hl => by
        rcases List.mem_append.1 hw with h1 | h2
        · exact (List.mem_append.1 h1).elim (fun h => gseqList_pure hm 0 _ w h l hl)
            (fun h => hsp_pure hm j w h l hl)
        · exact gseqList_pure hm _ _ w h2 l hl⟩

/-- Tag `0..5` classifying all 6 special token-list shapes by first token & token-length pattern,
proving mutual disjointness and parameter uniqueness in one shot. -/
private lemma specialRel_disjoint_and_unique {C : Type u} [SmallCategory C]
    {μ : Set (Morphism C)} (ht : IsTameCategory C) :
    (∀ s u₁ fi₁ u₂ fi₂, SpecialRel (C := C) (μ := μ) s u₁ fi₁ → SpecialRel s u₂ fi₂ →
      u₁ = u₂ ∧ fi₁ = fi₂) ∧
    (∀ s₁ u fi₁ s₂ fi₂, SpecialRel (C := C) (μ := μ) s₁ u fi₁ → SpecialRel s₂ u fi₂ →
      s₁ = s₂ ∧ fi₁ = fi₂) ∧
    (∀ t u fi₁ s fi₂, SpecialRel (C := C) (μ := μ) t u fi₁ → ¬ SpecialRel s t fi₂) := by
  have hhead_spAL : ∀ {x y : C} (hm : StrictMu μ x y) (d : ℕ), 1 ≤ d →
      (cseqList hm 0 d)[0]? = some [fg hm, fc hm] := by
    intro x y hm d hd
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [Nat.add_comm 1 d', cseqList, gseqList_succ_left]; rfl
  have hhead_spBL : ∀ {x y : C} (hm : StrictMu μ x y) (j : ℕ),
      (gseqList hm 0 (2 * j + 1))[0]? = some [fg hm] := by
    intro x y hm j; rw [gseqList_succ_left]; rfl
  have hhead_spCL : ∀ {x y : C} (hm : StrictMu μ x y) (j m : ℕ),
      (gseqList hm 0 (2 * j + 2) ++ cseqList hm (2 * j + 2) m)[0]? = some [fg hm] := by
    intro x y hm j m
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, gseqList_succ_left]; rfl
  have hhead_spBR : ∀ {x y : C} (hm : StrictMu μ x y) (j : ℕ),
      (gseqList hm 0 (2 * j) ++ splitPair hm j)[0]? = some [fg hm] := by
    intro x y hm j
    cases j with
    | zero => simp [gseqList, splitPair]
    | succ j' =>
      rw [show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, gseqList_succ_left]; rfl
  have hhead_spCR : ∀ {x y : C} (hm : StrictMu μ x y) (j m : ℕ),
      (gseqList hm 0 (2 * j) ++ splitPair hm j ++ cseqList hm (2 * j + 1) (m + 1))[0]? =
        some [fg hm] := by
    intro x y hm j m
    rw [List.append_assoc]
    cases j with
    | zero => simp [gseqList, splitPair]
    | succ j' =>
      rw [show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, gseqList_succ_left]; rfl
  have hlen_spBL : ∀ {x y : C} (hm : StrictMu μ x y) (j k : ℕ) (hk : k < 2 * j + 1),
      ((gseqList hm 0 (2 * j + 1))[k]'(by simp [gseqList]; omega)).length =
        if k % 2 = 0 then 1 else 2 := by
    intro x y hm j k hk; simp [gseqList, gseqTok_length]
  have hlen_spCL : ∀ {x y : C} (hm : StrictMu μ x y) (j m k : ℕ) (hk : k < 2 * j + 2 + m),
      ((gseqList hm 0 (2 * j + 2) ++ cseqList hm (2 * j + 2) m)[k]'(by
        simp [gseqList]; omega)).length =
        if k < 2 * j + 2 then (if k % 2 = 0 then 1 else 2)
        else (if k % 2 = 0 then 2 else 1) := by
    intro x y hm j m k hk
    by_cases hlt : k < 2 * j + 2
    · rw [List.getElem_append_left (by simp [gseqList]; exact hlt), if_pos hlt]
      simp [gseqList, gseqTok_length]
    · rw [List.getElem_append_right (by simp [gseqList]; omega), if_neg hlt]
      simp only [cseqList, gseqList, List.length_map, List.length_range, List.getElem_map,
        List.getElem_range, gseqTok_length]
      have hp : (2 * j + 2 + 3 + (k - (2 * j + 2))) % 2 = (k + 1) % 2 := by omega
      rw [hp]
      by_cases hk0 : k % 2 = 0
      · have hk1 : (k + 1) % 2 = 1 := by omega
        simp [hk0, hk1]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp [hk0, hk1]
  have hlen_spBR : ∀ {x y : C} (hm : StrictMu μ x y) (j : ℕ),
      ((gseqList hm 0 (2 * j) ++ splitPair hm j)[2 * j + 1]'(by
        simp [gseqList, splitPair_eq])).length = 1 := by
    intro x y hm j
    rw [List.getElem_append_right (by simp [gseqList])]
    simp [gseqList, splitPair_eq, splitSnd]; split_ifs <;> rfl
  have hlen_spCR : ∀ {x y : C} (hm : StrictMu μ x y) (j m k : ℕ)
      (hk : k ≤ 2 * j + 1),
      ((gseqList hm 0 (2 * j) ++ splitPair hm j ++ cseqList hm (2 * j + 1) (m + 1))[k]'(by
        simp [cseqList, gseqList, splitPair_eq]; omega)).length =
        if k = 2 * j + 1 then 1 else (if k % 2 = 0 then 1 else 2) := by
    intro x y hm j m k hk
    rw [List.getElem_append_left (by simp [gseqList, splitPair_eq]; omega)]
    by_cases hk' : k < 2 * j
    · rw [List.getElem_append_left (by simp [gseqList]; exact hk'), if_neg (by omega)]
      simp [gseqList, gseqTok_length]
    · rw [List.getElem_append_right (by simp [gseqList]; omega)]
      rcases (show k = 2 * j ∨ k = 2 * j + 1 by omega) with rfl | rfl
      · simp [gseqList, splitPair_eq, splitFst]; split_ifs <;> rfl
      · simp [gseqList, splitPair_eq, splitSnd]; split_ifs <;> rfl
  have hsame_hm : ∀ {s₁ u₁ fi₁ s₂ u₂ fi₂}, SpecialRel s₁ u₁ fi₁ → SpecialRel s₂ u₂ fi₂ →
      (s₁ = s₂ ∨ u₁ = u₂ ∨ s₁ = u₂) →
      ∀ {x₁ y₁ x₂ y₂ : C} (hm₁ : StrictMu μ x₁ y₁) (hm₂ : StrictMu μ x₂ y₂),
        IsPure hm₁ s₁ → IsPure hm₁ u₁ → IsPure hm₂ s₂ → IsPure hm₂ u₂ →
        x₁ = x₂ ∧ y₁ = y₂ := by
    intro s₁ u₁ fi₁ s₂ u₂ fi₂ h1 _ heq x₁ y₁ x₂ y₂ hm₁ hm₂ ps1 pu1 ps2 pu2
    rcases specialRel_valid ht h1 with ⟨vs1, vu1, _⟩
    rcases heq with rfl | rfl | rfl
    · exact isPure_unique vs1.2.2.2 ps1 ps2
    · exact isPure_unique vu1.2.2.2 pu1 pu2
    · exact isPure_unique vs1.2.2.2 ps1 pu2
  have hlen_at : ∀ {a b : List (Tok C μ)} (h : a = b) (k : ℕ) (ha : k < a.length),
      (a[k]'ha).length = (b[k]'(h ▸ ha)).length := by
    rintro a _ rfl _ _; rfl
  have h0_len : ∀ {a b : List (Tok C μ)} (h : a = b) {v w : Tok C μ},
      a[0]? = some v → b[0]? = some w → v.length = w.length := by
    rintro a _ rfl v w hv hw; rw [hv] at hw; exact congrArg List.length (Option.some.inj hw)
  refine ⟨?_, ?_, ?_⟩
  · intro s u₁ fi₁ u₂ fi₂ h1 h2
    generalize heq0 : s = s' at h2
    have heq := heq0.symm; clear heq0
    cases h1 with
    | @spA x₁ y₁ hm₁ d₁ hd₁ =>
      cases h2 with
      | @spA x₂ y₂ hm₂ d₂ hd₂ =>
        have hp2 : IsPure hm₂ (cseqList hm₂ 0 d₂) := gseqList_pure hm₂ 3 d₂
        have ⟨hx, hy⟩ := isPure_unique (specialRel_valid ht (.spA hm₁ d₁ hd₁)).1.2.2.2
          (gseqList_pure hm₁ 3 d₁) (heq ▸ hp2)
        subst hx; subst hy
        have hd : d₁ = d₂ := by
          have := congrArg List.length heq.symm
          simpa [gseqList] using this
        subst hd; exact ⟨rfl, rfl⟩
      | spB hm₂ j₂ =>
        have := h0_len heq (hhead_spBL hm₂ j₂) (hhead_spAL hm₁ d₁ hd₁); simp at this
      | spC hm₂ j₂ m₂ =>
        have := h0_len heq (hhead_spCL hm₂ j₂ m₂) (hhead_spAL hm₁ d₁ hd₁); simp at this
    | @spB x₁ y₁ hm₁ j₁ =>
      cases h2 with
      | spA hm₂ d₂ hd₂ =>
        have := h0_len heq (hhead_spAL hm₂ d₂ hd₂) (hhead_spBL hm₁ j₁); simp at this
      | @spB x₂ y₂ hm₂ j₂ =>
        have ⟨hx, hy⟩ := isPure_unique (specialRel_valid ht (.spB hm₁ j₁)).1.2.2.2
          (gseqList_pure hm₁ 0 _) (heq ▸ gseqList_pure hm₂ 0 _)
        subst hx; subst hy
        have hj : j₁ = j₂ := by
          have := congrArg List.length heq; simp [gseqList] at this; omega
        subst hj; exact ⟨rfl, rfl⟩
      | spC hm₂ j₂ m₂ =>
        have hlen := congrArg List.length heq
        simp only [gseqList, List.length_append, List.length_map, List.length_range] at hlen
        have hmpos : 0 < m₂ := by omega
        have hk := hlen_at heq (2 * j₂ + 2) (by simp [gseqList]; omega)
        rw [hlen_spCL hm₂ j₂ m₂ (2 * j₂ + 2) (by omega),
          hlen_spBL hm₁ j₁ (2 * j₂ + 2) (by omega)] at hk
        have hp : (2 * j₂ + 2) % 2 = 0 := by omega
        simp [hp] at hk
    | @spC x₁ y₁ hm₁ j₁ m₁ =>
      cases h2 with
      | spA hm₂ d₂ hd₂ =>
        have := h0_len heq (hhead_spAL hm₂ d₂ hd₂) (hhead_spCL hm₁ j₁ m₁); simp at this
      | spB hm₂ j₂ =>
        have hlen := congrArg List.length heq
        simp only [gseqList, List.length_append, List.length_map, List.length_range] at hlen
        have hk := hlen_at heq (2 * j₁ + 2) (by simp [gseqList]; omega)
        rw [hlen_spBL hm₂ j₂ (2 * j₁ + 2) (by omega),
          hlen_spCL hm₁ j₁ m₁ (2 * j₁ + 2) (by omega)] at hk
        have hp : (2 * j₁ + 2) % 2 = 0 := by omega
        simp [hp] at hk
      | @spC x₂ y₂ hm₂ j₂ m₂ =>
        rcases specialRel_valid ht (.spC hm₁ j₁ m₁) with ⟨vs1, _, _⟩
        have p1 : IsPure hm₁ (gseqList hm₁ 0 (2 * j₁ + 2) ++ cseqList hm₁ (2 * j₁ + 2) m₁) :=
          fun w hw l hl => (List.mem_append.1 hw).elim (fun h => gseqList_pure hm₁ 0 _ w h l hl)
            (fun h => gseqList_pure hm₁ _ _ w h l hl)
        have p2 : IsPure hm₂ (gseqList hm₂ 0 (2 * j₂ + 2) ++ cseqList hm₂ (2 * j₂ + 2) m₂) :=
          fun w hw l hl => (List.mem_append.1 hw).elim (fun h => gseqList_pure hm₂ 0 _ w h l hl)
            (fun h => gseqList_pure hm₂ _ _ w h l hl)
        have ⟨hx, hy⟩ := isPure_unique vs1.2.2.2 p1 (heq ▸ p2)
        subst hx; subst hy
        have hlen := congrArg List.length heq
        simp only [gseqList, List.length_append, List.length_map, List.length_range] at hlen
        have hj : j₁ = j₂ := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hk := hlen_at heq (2 * j₁ + 2) (by simp [gseqList]; omega)
            rw [hlen_spCL hm₂ j₂ m₂ (2 * j₁ + 2) (by omega),
              hlen_spCL hm₁ j₁ m₁ (2 * j₁ + 2) (by omega)] at hk
            have hp : (2 * j₁ + 2) % 2 = 0 := by omega
            have h1 : 2 * j₁ + 2 < 2 * j₂ + 2 := by omega
            simp [hp, h1] at hk
          · have hk := hlen_at heq (2 * j₂ + 2) (by simp [gseqList]; omega)
            rw [hlen_spCL hm₂ j₂ m₂ (2 * j₂ + 2) (by omega),
              hlen_spCL hm₁ j₁ m₁ (2 * j₂ + 2) (by omega)] at hk
            have hp : (2 * j₂ + 2) % 2 = 0 := by omega
            have h1 : 2 * j₂ + 2 < 2 * j₁ + 2 := by omega
            simp [hp, h1] at hk
        subst hj
        have hm_eq : m₁ = m₂ := by omega
        subst hm_eq; exact ⟨rfl, rfl⟩
  · intro s₁ u fi₁ s₂ fi₂ h1 h2
    have hhead_spAR : ∀ {x y : C} (hm : StrictMu μ x y) (d : ℕ),
        ([fc hm] :: cseqList hm 0 d)[0]? = some [fc hm] := fun _ _ => rfl
    have hnot_fg_fc : ∀ {x₁ y₁ x₂ y₂ : C} (hm₁ : StrictMu μ x₁ y₁) (hm₂ : StrictMu μ x₂ y₂),
        some ([fg hm₁] : Tok C μ) ≠ some [fc hm₂] := by intro _ _ _ _ _ _ h; cases h
    generalize heq0 : u = u' at h2
    have heq := heq0.symm; clear heq0
    cases h1 with
    | @spA x₁ y₁ hm₁ d₁ hd₁ =>
      cases h2 with
      | @spA x₂ y₂ hm₂ d₂ hd₂ =>
        have hhd : fc hm₂ = fc hm₁ := by injection heq with h1 _; injection h1
        injection hhd with hx hy; subst hx; subst hy
        have hd : d₁ = d₂ := by
          have := congrArg List.length heq; simp [cseqList, gseqList] at this; omega
        subst hd; exact ⟨rfl, rfl⟩
      | spB hm₂ j₂ =>
        exact absurd ((hhead_spBR hm₂ j₂).symm.trans (heq ▸ hhead_spAR hm₁ d₁))
          (hnot_fg_fc hm₂ hm₁)
      | spC hm₂ j₂ m₂ =>
        exact absurd ((hhead_spCR hm₂ j₂ m₂).symm.trans (heq ▸ hhead_spAR hm₁ d₁))
          (hnot_fg_fc hm₂ hm₁)
    | @spB x₁ y₁ hm₁ j₁ =>
      cases h2 with
      | spA hm₂ d₂ hd₂ =>
        exact absurd ((hhead_spBR hm₁ j₁).symm.trans (heq.symm ▸ hhead_spAR hm₂ d₂))
          (hnot_fg_fc hm₁ hm₂)
      | @spB x₂ y₂ hm₂ j₂ =>
        have hlen := congrArg List.length heq
        simp only [gseqList, splitPair_eq, List.length_append, List.length_map,
          List.length_range, List.length_cons, List.length_nil] at hlen
        have hj : j₁ = j₂ := by omega
        subst hj
        have h1v := specialRel_valid ht (.spB hm₁ j₁)
        have h2v := specialRel_valid ht (.spB hm₂ j₁)
        have hhd : some ([fg hm₁] : Tok C μ) = some [fg hm₂] :=
          (hhead_spBR hm₁ j₁).symm.trans ((congrArg (fun l => l[0]?) heq.symm).trans
            (hhead_spBR hm₂ j₁))
        have hfg : fg hm₁ = fg hm₂ := by injection hhd with h1; injection h1
        injection hfg with hx hy; subst hx; subst hy; exact ⟨rfl, rfl⟩
      | spC hm₂ j₂ m₂ =>
        have hlen := congrArg List.length heq
        simp only [cseqList, gseqList, splitPair_eq, List.length_append, List.length_map,
          List.length_range, List.length_cons, List.length_nil] at hlen
        have hlt : j₂ < j₁ := by omega
        have hk := hlen_at heq (2 * j₂ + 1) (by simp [gseqList, splitPair_eq]; try omega)
        rw [hlen_spCR hm₂ j₂ m₂ (2 * j₂ + 1) le_rfl] at hk
        have hl : ((gseqList hm₁ 0 (2 * j₁) ++ splitPair hm₁ j₁)[2 * j₂ + 1]'(by
            simp [gseqList, splitPair_eq]; omega)).length = 2 := by
          rw [List.getElem_append_left (by simp [gseqList]; omega)]
          simp only [gseqList, List.getElem_map, List.getElem_range, Nat.zero_add, gseqTok_length]
          have hp : (2 * j₂ + 1) % 2 = 1 := by omega
          simp [hp]
        rw [hl] at hk; simp at hk
    | @spC x₁ y₁ hm₁ j₁ m₁ =>
      cases h2 with
      | spA hm₂ d₂ hd₂ =>
        exact absurd ((hhead_spCR hm₁ j₁ m₁).symm.trans (heq.symm ▸ hhead_spAR hm₂ d₂))
          (hnot_fg_fc hm₁ hm₂)
      | spB hm₂ j₂ =>
        have hlen := congrArg List.length heq
        simp only [cseqList, gseqList, splitPair_eq, List.length_append, List.length_map,
          List.length_range, List.length_cons, List.length_nil] at hlen
        have hk := hlen_at heq (2 * j₁ + 1) (by simp [gseqList, splitPair_eq]; try omega)
        rw [hlen_spCR hm₁ j₁ m₁ (2 * j₁ + 1) le_rfl] at hk
        have hl : ((gseqList hm₂ 0 (2 * j₂) ++ splitPair hm₂ j₂)[2 * j₁ + 1]'(by
            simp [gseqList, splitPair_eq]; omega)).length = 2 := by
          rw [List.getElem_append_left (by simp [gseqList]; omega)]
          simp only [gseqList, List.getElem_map, List.getElem_range, Nat.zero_add, gseqTok_length]
          have hp : (2 * j₁ + 1) % 2 = 1 := by omega
          simp [hp]
        rw [hl] at hk; simp at hk
      | @spC x₂ y₂ hm₂ j₂ m₂ =>
        have hhd := (hhead_spCR hm₁ j₁ m₁).symm.trans (heq.symm ▸ hhead_spCR hm₂ j₂ m₂)
        have hfg : fg hm₁ = fg hm₂ := by injection hhd with h1; injection h1
        injection hfg with hx hy; subst hx; subst hy
        have hlen := congrArg List.length heq
        simp only [cseqList, gseqList, splitPair_eq, List.length_append, List.length_map,
          List.length_range, List.length_cons, List.length_nil] at hlen
        have hj : j₁ = j₂ := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hk := hlen_at heq (2 * j₁ + 1) (by simp [gseqList, splitPair_eq]; try omega)
            rw [hlen_spCR hm₂ j₂ m₂ (2 * j₁ + 1) (by omega),
              hlen_spCR hm₁ j₁ m₁ (2 * j₁ + 1) le_rfl] at hk
            have hp : (2 * j₁ + 1) % 2 = 1 := by omega
            have hne' : 2 * j₁ + 1 ≠ 2 * j₂ + 1 := by omega
            rw [if_neg hne', if_pos rfl, if_neg (by omega)] at hk; cases hk
          · have hk := hlen_at heq (2 * j₂ + 1) (by simp [gseqList, splitPair_eq]; try omega)
            rw [hlen_spCR hm₂ j₂ m₂ (2 * j₂ + 1) le_rfl,
              hlen_spCR hm₁ j₁ m₁ (2 * j₂ + 1) (by omega)] at hk
            have hp : (2 * j₂ + 1) % 2 = 1 := by omega
            have hne' : 2 * j₂ + 1 ≠ 2 * j₁ + 1 := by omega
            rw [if_neg hne', if_pos rfl, if_neg (by omega)] at hk; cases hk
        subst hj
        have hm_eq : m₁ = m₂ := by omega
        subst hm_eq; exact ⟨rfl, rfl⟩
  · intro t u fi₁ s fi₂ h1 h2
    have hhead_spAR : ∀ {x y : C} (hm : StrictMu μ x y) (d : ℕ),
        ([fc hm] :: cseqList hm 0 d)[0]? = some [fc hm] := fun _ _ => rfl
    generalize heq0 : t = t' at h2
    have heq := heq0.symm; clear heq0
    cases h1 with
    | spA hm₁ d₁ hd₁ =>
      cases h2 with
      | spA hm₂ d₂ _ =>
        have := h0_len heq (hhead_spAR hm₂ d₂) (hhead_spAL hm₁ d₁ hd₁); simp at this
      | spB hm₂ j₂ =>
        have := h0_len heq (hhead_spBR hm₂ j₂) (hhead_spAL hm₁ d₁ hd₁); simp at this
      | spC hm₂ j₂ m₂ =>
        have := h0_len heq (hhead_spCR hm₂ j₂ m₂) (hhead_spAL hm₁ d₁ hd₁); simp at this
    | spB hm₁ j₁ =>
      cases h2 with
      | spA hm₂ d₂ _ =>
        have h := (hhead_spAR hm₂ d₂).symm.trans (heq ▸ hhead_spBL hm₁ j₁); cases h
      | spB hm₂ j₂ =>
        have := congrArg List.length heq
        simp [gseqList, splitPair_eq] at this; omega
      | spC hm₂ j₂ m₂ =>
        have hlen := congrArg List.length heq
        simp only [cseqList, gseqList, splitPair_eq, List.length_append, List.length_map,
          List.length_range, List.length_cons, List.length_nil] at hlen
        have hk := hlen_at heq (2 * j₂ + 1) (by simp [gseqList, splitPair_eq]; try omega)
        rw [hlen_spCR hm₂ j₂ m₂ (2 * j₂ + 1) le_rfl,
          hlen_spBL hm₁ j₁ (2 * j₂ + 1) (by omega)] at hk
        have hp : (2 * j₂ + 1) % 2 = 1 := by omega
        simp [hp] at hk
    | spC hm₁ j₁ m₁ =>
      cases h2 with
      | spA hm₂ d₂ _ =>
        have h := (hhead_spAR hm₂ d₂).symm.trans (heq ▸ hhead_spCL hm₁ j₁ m₁); cases h
      | spB hm₂ j₂ =>
        have hlen := congrArg List.length heq
        simp only [cseqList, gseqList, splitPair_eq, List.length_append, List.length_map,
          List.length_range, List.length_cons, List.length_nil] at hlen
        by_cases hle : j₂ ≤ j₁
        · have hk := hlen_at heq (2 * j₂ + 1) (by simp [gseqList, splitPair_eq]; try omega)
          rw [hlen_spBR hm₂ j₂, hlen_spCL hm₁ j₁ m₁ (2 * j₂ + 1) (by omega)] at hk
          have hp : (2 * j₂ + 1) % 2 = 1 := by omega
          have hlt : 2 * j₂ + 1 < 2 * j₁ + 2 := by omega
          simp [hp, hlt] at hk
        · have hlen := congrArg List.length heq
          simp only [cseqList, gseqList, splitPair_eq, List.length_append, List.length_map,
            List.length_range, List.length_cons, List.length_nil] at hlen
          have hk := hlen_at heq (2 * j₁ + 2) (by simp [gseqList, splitPair_eq]; omega)
          rw [hlen_spCL hm₁ j₁ m₁ (2 * j₁ + 2) (by omega)] at hk
          have hl : ((gseqList hm₂ 0 (2 * j₂) ++ splitPair hm₂ j₂)[2 * j₁ + 2]'(by
              simp [gseqList, splitPair_eq]; omega)).length = 1 := by
            by_cases hgt : j₁ + 1 < j₂
            · rw [List.getElem_append_left (by simp [gseqList]; omega)]
              simp only [gseqList, List.getElem_map, List.getElem_range, Nat.zero_add,
                gseqTok_length]
              have hp : (2 * j₁ + 2) % 2 = 0 := by omega
              simp [hp]
            · have he : j₂ = j₁ + 1 := by omega
              subst he
              have hhd : ∀ (L₁ : List (Tok C μ)) (k : ℕ)
                  (hk : k < (L₁ ++ splitPair hm₂ (j₁ + 1)).length), k = L₁.length →
                  (L₁ ++ splitPair hm₂ (j₁ + 1))[k]'hk = splitFst hm₂ (j₁ + 1) := by
                rintro L₁ _ _ rfl; simp [splitPair_eq]
              rw [hhd _ _ _ (by simp [gseqList]; omega)]
              simp [splitFst]; split_ifs <;> rfl
          rw [hl] at hk
          have hp : (2 * j₁ + 2) % 2 = 0 := by omega
          simp [hp] at hk

      | spC hm₂ j₂ m₂ =>
        have hlen := congrArg List.length heq
        simp only [cseqList, gseqList, splitPair_eq, List.length_append, List.length_map,
          List.length_range, List.length_cons, List.length_nil] at hlen
        by_cases hle : j₂ ≤ j₁
        · have hk := hlen_at heq (2 * j₂ + 1) (by simp [gseqList, splitPair_eq]; try omega)
          rw [hlen_spCR hm₂ j₂ m₂ (2 * j₂ + 1) le_rfl,
            hlen_spCL hm₁ j₁ m₁ (2 * j₂ + 1) (by omega)] at hk
          have hp : (2 * j₂ + 1) % 2 = 1 := by omega
          have hlt : 2 * j₂ + 1 < 2 * j₁ + 2 := by omega
          simp [hp, hlt] at hk
        · have hk := hlen_at heq (2 * j₁ + 2) (by simp [gseqList, splitPair_eq]; try omega)
          rw [hlen_spCR hm₂ j₂ m₂ (2 * j₁ + 2) (by omega),
            hlen_spCL hm₁ j₁ m₁ (2 * j₁ + 2) (by omega)] at hk
          have hp : (2 * j₁ + 2) % 2 = 0 := by omega
          have hne' : 2 * j₁ + 2 ≠ 2 * j₂ + 1 := by omega
          simp [hne', hp] at hk

private def totalLen {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ts : List (Tok C μ)) : ℕ :=
  ts.flatten.length

private lemma totalLen_nil {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} :
    totalLen (C := C) (μ := μ) [] = 0 := rfl

private lemma totalLen_cons {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (w : Tok C μ) (ws : List (Tok C μ)) :
    totalLen (w :: ws) = w.length + totalLen ws := by
  simp [totalLen]

private lemma totalLen_append {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (a b : List (Tok C μ)) : totalLen (a ++ b) = totalLen a + totalLen b := by
  simp [totalLen]

private lemma faceToks_mid_getElem {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (ts : List (Tok C μ)) (i : ℕ)
    (hi0 : 0 < i) (hilt : i < ts.length) :
    faceToks ht ts i = ts.take (i - 1) ++
      fnf ht (ts[i - 1]'(by omega) ++ ts[i]'hilt) :: ts.drop (i + 1) := by
  have hsplit : ts = ts.take (i - 1) ++ ts[i - 1]'(by omega) :: ts[i]'hilt :: ts.drop (i + 1) := by
    have h1 : ts = ts.take (i - 1) ++ ts.drop (i - 1) := (List.take_append_drop (i - 1) ts).symm
    have h2 : ts.drop (i - 1) = ts[i - 1]'(by omega) :: ts.drop i := by
      simpa [show i - 1 + 1 = i by omega] using List.drop_eq_getElem_cons (i := i - 1) (h :=
        by omega)
    have h3 : ts.drop i = ts[i]'hilt :: ts.drop (i + 1) :=
      List.drop_eq_getElem_cons hilt
    exact h1.trans (by rw [h2, h3])
  have hlen : (ts.take (i - 1)).length + 1 = i := by
    rw [List.length_take]; omega
  exact (congrArg (faceToks ht ts) hlen.symm).trans
    ((congrArg (fun l => faceToks ht l ((ts.take (i - 1)).length + 1)) hsplit).trans
      (faceToks_mid ht _ _ _ _))

private lemma faceToks_last_eq {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (ts : List (Tok C μ)) (hne : ts ≠ []) :
    faceToks ht ts ts.length = ts.dropLast := by
  have hsp : ts = ts.dropLast ++ [ts.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hlen : ts.length = ts.dropLast.length + 1 := by
    rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hne; omega
  rw [hlen]
  exact (congrArg (fun l => faceToks ht l (ts.dropLast.length + 1)) hsp).trans
    (faceToks_last ht _ _)

private lemma adj_wchain {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {ts : List (Tok C μ)}
    (hok : ∀ w ∈ ts, TokOk ht w) (hch : TChain ts)
    {k : ℕ} (hk : k + 1 < ts.length) :
    WChain (ts[k]'(by omega) ++ ts[k + 1]'hk) := by
  have h1 := hok _ (List.getElem_mem (show k < ts.length by omega))
  have h2 := hok _ (List.getElem_mem hk)
  refine wchain_append h1.2.1 h2.2.1 fun l₁ hl₁ l₂ hl₂ => ?_
  have hrel := (List.isChain_iff_getElem.1 hch) k (by omega)
  rw [tokTgt, tokSrc, hl₁, hl₂] at hrel
  exact Option.some.inj hrel

private lemma faceToks_totalLen_mid {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (ts : List (Tok C μ)) (i : ℕ)
    (hi0 : 0 < i) (hilt : i < ts.length) :
    totalLen (faceToks ht ts i) + (ts[i - 1]'(by omega)).length + (ts[i]'hilt).length =
      totalLen ts + (fnf ht (ts[i - 1]'(by omega) ++ ts[i]'hilt)).length := by
  have hsplit : ts = ts.take (i - 1) ++ ts[i - 1]'(by omega) :: ts[i]'hilt :: ts.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hilt,
      show ts[i - 1]'(by omega) :: ts.drop i = ts.drop (i - 1) from by
        simpa [show i - 1 + 1 = i by omega] using
          (List.drop_eq_getElem_cons (l := ts) (i := i - 1) (by omega)).symm,
      List.take_append_drop]
  rw [faceToks_mid_getElem ht ts i hi0 hilt]
  have htot : totalLen ts = totalLen (ts.take (i - 1) ++
      (ts[i - 1]'(by omega) :: ts[i]'hilt :: ts.drop (i + 1))) := congrArg totalLen hsplit
  rw [htot]
  simp only [totalLen_append, totalLen_cons]
  omega

private lemma faceToks_totalLen_le {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (ts : List (Tok C μ))
    (hok : ∀ w ∈ ts, TokOk ht w) (hch : TChain ts)
    (i : ℕ) (hi : i ≤ ts.length) :
    totalLen (faceToks ht ts i) ≤ totalLen ts := by
  by_cases hi0 : i = 0
  · subst hi0
    cases ts with | nil => simp [faceToks] | cons w ws => simp [faceToks, totalLen_cons]
  · by_cases hilt : i < ts.length
    · have hmid := faceToks_totalLen_mid ht ts i (by omega) hilt
      have hwc : WChain (ts[i - 1]'(by omega) ++ ts[i]'hilt) := by
        simpa [show i - 1 + 1 = i by omega] using adj_wchain hok hch (k := i - 1) (by omega)
      have hne : ts[i - 1]'(by omega) ++ ts[i]'hilt ≠ [] :=
        List.append_ne_nil_of_left_ne_nil (hok _ (List.getElem_mem _)).1 _
      have hle : (fnf ht (ts[i - 1]'(by omega) ++ ts[i]'hilt)).length ≤
          (ts[i - 1]'(by omega)).length + (ts[i]'hilt).length := by
        simpa using (fnf_props ht hne hwc).2.2.2.1
      omega
    · have hieq : i = ts.length := by omega
      subst hieq
      have hne_ts : ts ≠ [] := by intro h; subst h; exact hi0 rfl
      rw [faceToks_last_eq ht ts hne_ts]
      have htot : totalLen ts = totalLen (ts.dropLast ++ [ts.getLast hne_ts]) :=
        congrArg totalLen (List.dropLast_append_getLast hne_ts).symm
      rw [htot]; simp [totalLen_append, totalLen_cons]

private lemma specialRel_unique_face {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {s u : List (Tok C μ)} {fi : ℕ} (h : SpecialRel s u fi) :
    u.length = s.length + 1 ∧ fi ≤ u.length ∧ faceToks ht u fi = s ∧
      ∀ i ≤ u.length, faceToks ht u i = s → i = fi := by
  have ⟨vs, vu, _⟩ := specialRel_valid ht h
  cases h with
  | @spA x y hm d hd =>
    refine ⟨rfl, Nat.zero_le _, rfl, fun i hi hfi => ?_⟩
    by_contra hne
    have hpos : 0 < i := by omega
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
    have hcs : cseqList hm 0 (1 + d') = [fg hm, fc hm] :: gseqList hm 4 d' := by
      rw [Nat.add_comm 1 d']; exact gseqList_succ_left hm 3 d'
    by_cases hi1 : i = 1
    · subst hi1
      rw [hcs] at hfi
      simp only [faceToks, List.cons.injEq] at hfi
      have hred : fnf ht ([fc hm] ++ [fg hm, fc hm]) = [fc hm] := by
        have hwc : WChain [fc hm, fg hm, fc hm] :=
          .cons_cons rfl (.cons_cons rfl (List.isChain_singleton _))
        rw [show [fc hm] ++ [fg hm, fc hm] = [fc hm, fg hm, fc hm] from rfl,
          fnf_eq_of_fred1 hwc (.r2 (strictMu_lt hm) hm (strictMu_lt hm)
            (tameLE_refl x) (tameLE_refl y) [])]
        exact fnf_eq_self (firr_single ht _)
      rw [hred] at hfi; cases hfi.1
    · rw [hcs] at hfi
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
      simp only [faceToks, List.cons.injEq] at hfi
      have hfc := hfi.1; simp at hfc
  | @spB x y hm j =>
    have hulen : (gseqList hm 0 (2 * j) ++ splitPair hm j).length = 2 * j + 2 := by
      simp [gseqList, splitPair_eq]
    have hslen : (gseqList hm 0 (2 * j + 1)).length = 2 * j + 1 := by simp [gseqList]
    have hface : faceToks ht (gseqList hm 0 (2 * j) ++ splitPair hm j) (2 * j + 2) =
        gseqList hm 0 (2 * j + 1) := by
      rw [splitPair_eq, show gseqList hm 0 (2 * j) ++ [splitFst hm j, splitSnd hm j] =
        (gseqList hm 0 (2 * j) ++ [splitFst hm j]) ++ [splitSnd hm j] by simp]
      have hpl : (gseqList hm 0 (2 * j) ++ [splitFst hm j]).length + 1 = 2 * j + 2 := by
        simp [gseqList]
      rw [← hpl, faceToks_last, splitFst_eq_gseq, gseqList_succ_right, Nat.zero_add]
    refine ⟨by omega, by omega, hface, fun i hi hfi => ?_⟩
    have hutot : totalLen (gseqList hm 0 (2 * j) ++ splitPair hm j) =
        totalLen (gseqList hm 0 (2 * j + 1)) + 1 := by
      rw [gseqList_succ_right, Nat.zero_add, splitPair_eq, ← splitFst_eq_gseq]
      simp only [totalLen_append, totalLen_cons, totalLen_nil, splitSnd]
      split_ifs <;> simp <;> omega
    by_cases hi0 : i = 0
    · subst hi0
      cases j with
      | zero =>
        have hh : (faceToks ht (gseqList hm 0 (2 * 0) ++ splitPair hm 0) 0).head? =
            some [fc hm] := rfl
        have hr : (gseqList hm 0 (2 * 0 + 1)).head? = some [fg hm] := rfl
        rw [hfi, hr] at hh; simp at hh
      | succ j' =>
        rw [show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, gseqList_succ_left] at hfi
        rw [show 2 * j' + 1 = 2 * j' + 1 from rfl, gseqList_succ_left] at hfi
        rw [List.cons_append, List.cons_append, faceToks] at hfi
        have hh := congrArg List.head? hfi
        have hr : (gseqList hm 0 (2 * (j' + 1) + 1)).head? = some [fg hm] := by
          rw [gseqList_succ_left]; rfl
        simp only [List.head?_cons, gseqTok, show (0 + 1) % 4 = 1 from rfl,
          show 2 * j' + 1 + 1 + 1 = 2 * (j' + 1) + 1 by omega, hr] at hh
        simp at hh
    · by_cases hi_last : i = 2 * j + 2
      · exact hi_last
      · by_cases hi_pen : i = 2 * j + 1
        · subst hi_pen
          have hmid : faceToks ht (gseqList hm 0 (2 * j) ++ splitPair hm j) (2 * j + 1) =
              gseqList hm 0 (2 * j) ++ [cseqTok hm (2 * j)] := by
            rw [splitPair_eq]
            have hpl : (gseqList hm 0 (2 * j)).length + 1 = 2 * j + 1 := by simp [gseqList]
            rw [← hpl, faceToks_mid, split_merge_eq_cseq,
              fnf_eq_self (gseqTok_ok ht hm _).2.2]
          rw [hmid] at hfi
          have htot := congrArg totalLen hfi
          rw [gseqList_succ_right, Nat.zero_add] at htot
          simp only [totalLen_append, totalLen_cons, totalLen_nil, cseqTok, gseqTok_length] at htot
          have hp1 : (2 * j + 3) % 2 = 1 := by omega
          have hp2 : (2 * j) % 2 = 0 := by omega
          simp [hp1, hp2] at htot
        · have hilt : i ≤ 2 * j := by omega
          have hmid := faceToks_totalLen_mid ht (gseqList hm 0 (2 * j) ++ splitPair hm j) i
            (by omega) (by omega)
          have hu1 : (gseqList hm 0 (2 * j) ++ splitPair hm j)[i - 1]'(by omega) =
              gseqTok hm (i - 1) := by
            rw [List.getElem_append_left (by simp [gseqList]; omega)]; simp [gseqList]
          have hu2 : (gseqList hm 0 (2 * j) ++ splitPair hm j)[i]'(by omega) =
              gseqTok hm i := by
            by_cases hlt' : i < 2 * j
            · rw [List.getElem_append_left (by simp [gseqList]; exact hlt')]; simp [gseqList]
            · have hie : i = 2 * j := by omega
              subst hie
              rw [List.getElem_append_right (by simp [gseqList])]
              simp [gseqList, splitPair_eq, splitFst_eq_gseq]
          have hft : totalLen (faceToks ht (gseqList hm 0 (2 * j) ++ splitPair hm j) i) =
              totalLen (gseqList hm 0 (2 * j + 1)) := congrArg totalLen hfi
          have hadj := gseqTok_fnf_adj_length ht hm (i - 1)
          have hmid' : totalLen (gseqList hm 0 (2 * j + 1)) +
              (gseqTok hm (i - 1)).length + (gseqTok hm ((i - 1) + 1)).length =
              totalLen (gseqList hm 0 (2 * j) ++ splitPair hm j) +
                (fnf ht (gseqTok hm (i - 1) ++ gseqTok hm ((i - 1) + 1))).length := by
            have he : (i - 1) + 1 = i := by omega
            rw [he, ← hu1, ← hu2, ← hft]; exact hmid
          have hut' : totalLen (gseqList hm 0 (2 * j) ++ splitPair hm j) =
              totalLen (gseqList hm 0 (2 * j + 1)) + 1 := hutot
          omega
  | @spC x y hm j m =>
    set u := gseqList hm 0 (2 * j) ++ splitPair hm j ++ cseqList hm (2 * j + 1) (m + 1)
    set s := gseqList hm 0 (2 * j + 2) ++ cseqList hm (2 * j + 2) m
    have hulen : u.length = 2 * j + m + 3 := by simp [u, gseqList, splitPair_eq]; omega
    have hslen : s.length = 2 * j + m + 2 := by simp [s, gseqList]; omega
    have hface : faceToks ht u (2 * j + 2) = s := by
      have hu_sp : u = (gseqList hm 0 (2 * j) ++ [splitFst hm j]) ++
          splitSnd hm j :: cseqTok hm (2 * j + 1) :: cseqList hm (2 * j + 2) m := by
        have hcl : cseqList hm (2 * j + 1) (m + 1) =
            cseqTok hm (2 * j + 1) :: cseqList hm (2 * j + 2) m := by
          exact gseqList_succ_left hm (2 * j + 1 + 3) m
        simp [u, splitPair_eq, hcl, List.append_assoc]
      have hpl : (gseqList hm 0 (2 * j) ++ [splitFst hm j]).length + 1 = 2 * j + 2 := by
        simp [gseqList]
      rw [hu_sp, ← hpl, faceToks_mid, splitSnd_cseq_eq_gseq,
        fnf_eq_self (gseqTok_ok ht hm _).2.2, splitFst_eq_gseq]
      simp only [s, show 2 * j + 2 = (2 * j + 1) + 1 by omega, gseqList_succ_right,
        Nat.zero_add, List.append_assoc, List.cons_append, List.nil_append]
      simp [gseqList]
    have hutot : totalLen u = totalLen s := by
      have hmid := faceToks_totalLen_mid ht u (2 * j + 2) (by omega) (by omega)
      have hu1 : u[2 * j + 1]'(by omega) = splitSnd hm j := by
        simp only [u]
        rw [List.getElem_append_left (by simp [gseqList, splitPair_eq]),
          List.getElem_append_right (by simp [gseqList])]
        simp [gseqList, splitPair_eq]
      have hu2 : u[2 * j + 2]'(by omega) = cseqTok hm (2 * j + 1) := by
        simp only [u]
        rw [List.getElem_append_right (by simp [gseqList, splitPair_eq])]
        simp [gseqList, splitPair_eq, cseqList]
      have h12 : u[2 * j + 2 - 1]'(by omega) = splitSnd hm j := hu1
      rw [h12, hu2, hface, splitSnd_cseq_eq_gseq,
        fnf_eq_self (gseqTok_ok ht hm _).2.2, ← splitSnd_cseq_eq_gseq,
        List.length_append] at hmid
      omega
    refine ⟨by omega, by omega, hface, fun i hi hfi => ?_⟩
    by_cases hi0 : i = 0
    · subst hi0
      have htot := congrArg totalLen hfi
      cases hu0 : u with
      | nil => simp [hu0] at hulen
      | cons w₀ ws =>
        have hw0 : 0 < w₀.length := List.length_pos_of_ne_nil (vu.2.1 w₀ (hu0 ▸ .head _)).1
        rw [hu0, faceToks_zero] at htot
        have : totalLen u = w₀.length + totalLen ws := by rw [hu0, totalLen_cons]
        omega
    · by_cases hilast : i = u.length
      · subst hilast
        rw [faceToks_last_eq ht u vu.1] at hfi
        have htot := congrArg totalLen hfi
        have hlast_pos : 0 < (u.getLast vu.1).length :=
          List.length_pos_of_ne_nil (vu.2.1 _ (List.getLast_mem vu.1)).1
        have : totalLen u = totalLen u.dropLast + (u.getLast vu.1).length := by
          refine (congrArg totalLen (List.dropLast_append_getLast vu.1).symm).trans ?_
          simp [totalLen_append, totalLen_cons, totalLen_nil]
        omega
      · by_cases hipen : i = 2 * j + 1
        · subst hipen
          have hmid : faceToks ht u (2 * j + 1) =
              gseqList hm 0 (2 * j) ++ cseqTok hm (2 * j) :: cseqList hm (2 * j + 1) (m + 1) := by
            have hu_sp : u = gseqList hm 0 (2 * j) ++
                splitFst hm j :: splitSnd hm j :: cseqList hm (2 * j + 1) (m + 1) := by
              simp [u, splitPair_eq, List.append_assoc]
            have hpl : (gseqList hm 0 (2 * j)).length + 1 = 2 * j + 1 := by simp [gseqList]
            rw [hu_sp, ← hpl, faceToks_mid, split_merge_eq_cseq,
              fnf_eq_self (gseqTok_ok ht hm _).2.2]
          rw [hmid] at hfi
          have hkl := congrArg (fun l => (l[2 * j]?) |>.map List.length) hfi
          have hl1 : (gseqList hm 0 (2 * j) ++
              cseqTok hm (2 * j) :: cseqList hm (2 * j + 1) (m + 1))[2 * j]? =
              some (cseqTok hm (2 * j)) := by
            rw [List.getElem?_append_right (by simp [gseqList])]; simp [gseqList]
          have hl2 : s[2 * j]? = some (gseqTok hm (2 * j)) := by
            simp only [s]
            rw [List.getElem?_append_left (by simp [gseqList])]; simp [gseqList]
          rw [hl1, hl2] at hkl
          simp only [Option.map_some, Option.some.injEq, cseqTok, gseqTok_length] at hkl
          have hp1 : (2 * j + 3) % 2 = 1 := by omega
          have hp2 : (2 * j) % 2 = 0 := by omega
          simp [hp1, hp2] at hkl
        · by_cases hieq : i = 2 * j + 2
          · exact hieq
          · have hmid := faceToks_totalLen_mid ht u i (by omega) (by omega)
            have hadj : ∃ idx, u[i - 1]'(by omega) = gseqTok hm idx ∧
                u[i]'(by omega) = gseqTok hm (idx + 1) := by
              by_cases hle : i ≤ 2 * j
              · refine ⟨i - 1, ?_, ?_⟩
                · simp only [u]
                  rw [List.getElem_append_left (by simp [gseqList, splitPair_eq]; try omega),
                    List.getElem_append_left (by simp [gseqList]; omega)]
                  simp [gseqList]
                · rw [show i - 1 + 1 = i by omega]
                  by_cases hlt' : i < 2 * j
                  · simp only [u]
                    rw [List.getElem_append_left (by simp [gseqList, splitPair_eq]; try omega),
                      List.getElem_append_left (by simp [gseqList]; exact hlt')]
                    simp [gseqList]
                  · have hie : i = 2 * j := by omega
                    subst hie; simp only [u]
                    rw [List.getElem_append_left (by simp [gseqList, splitPair_eq]),
                      List.getElem_append_right (by simp [gseqList])]
                    simp [gseqList, splitPair_eq, splitFst_eq_gseq]
              · have hge : 2 * j + 3 ≤ i := by omega
                refine ⟨i + 1, ?_, ?_⟩
                · simp only [u]
                  rw [List.getElem_append_right (by simp [gseqList, splitPair_eq]; try omega)]
                  simp only [cseqList, gseqList, splitPair_eq, List.length_append, List.length_map,
                    List.length_range, List.length_cons, List.length_nil, List.getElem_map,
                    List.getElem_range]
                  congr 1; omega
                · simp only [u]
                  rw [List.getElem_append_right (by simp [gseqList, splitPair_eq]; try omega)]
                  simp only [cseqList, gseqList, splitPair_eq, List.length_append, List.length_map,
                    List.length_range, List.length_cons, List.length_nil, List.getElem_map,
                    List.getElem_range]
                  congr 1; omega
            rcases hadj with ⟨idx, h1, h2⟩
            rw [h1, h2, hfi, hutot] at hmid
            have hdrop := gseqTok_fnf_adj_length ht hm idx
            omega

/-! #### Brown's `M0Rel` and Anick chains -/

private def MinRedPrefix {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (prev w u : Tok C μ) : Prop :=
  u ≠ [] ∧ (∃ v, w = u ++ v) ∧ ¬ FIrr ht (prev ++ u) ∧
    ∀ p q, p ≠ [] → q ≠ [] → u = p ++ q → FIrr ht (prev ++ p)

private lemma minRedPrefix_unique {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {prev w u₁ u₂ : Tok C μ}
    (h₁ : MinRedPrefix ht prev w u₁) (h₂ : MinRedPrefix ht prev w u₂) : u₁ = u₂ := by
  rcases h₁ with ⟨hu₁, ⟨v₁, hv₁⟩, hn₁, hm₁⟩
  rcases h₂ with ⟨hu₂, ⟨v₂, hv₂⟩, hn₂, hm₂⟩
  have heq : u₁ ++ v₁ = u₂ ++ v₂ := hv₁.symm.trans hv₂
  by_cases hlen : u₁.length = u₂.length
  · exact (List.append_inj heq hlen).1
  · rcases Nat.lt_or_gt_of_ne hlen with hlt | hgt
    · have hp : u₂ = u₁ ++ (u₂.drop u₁.length) := by
        have h1 : u₂.take u₁.length = u₁ := by
          have := congrArg (List.take u₁.length) heq
          simpa [List.take_append_of_le_length (le_of_lt hlt)] using this.symm
        conv_lhs => rw [← List.take_append_drop u₁.length u₂, h1]
      have hne : u₂.drop u₁.length ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      exact (hn₁ (hm₂ u₁ _ hu₁ hne hp)).elim
    · have hp : u₁ = u₂ ++ (u₁.drop u₂.length) := by
        have h1 : u₁.take u₂.length = u₂ := by
          have := congrArg (List.take u₂.length) heq
          simpa [List.take_append_of_le_length (le_of_lt hgt)] using this
        conv_lhs => rw [← List.take_append_drop u₂.length u₁, h1]
      have hne : u₁.drop u₂.length ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      exact (hn₂ (hm₁ u₂ _ hu₂ hne hp)).elim

private lemma exists_minRedPrefix {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {prev w : Tok C μ}
    (hp : FIrr ht prev) (hn : ¬ FIrr ht (prev ++ w)) :
    ∃ u, MinRedPrefix ht prev w u := by
  suffices ∀ k ≤ w.length, ¬ FIrr ht (prev ++ w.take k) →
      ∃ u, MinRedPrefix ht prev w u by
    exact this w.length le_rfl (by simpa using hn)
  intro k
  induction k with
  | zero => intro _ h0; simp at h0; exact (h0 hp).elim
  | succ k ih =>
    intro hk hnk
    by_cases hprev : FIrr ht (prev ++ w.take k)
    · refine ⟨w.take (k + 1), ?_, ⟨w.drop (k + 1), (List.take_append_drop _ _).symm⟩, hnk, ?_⟩
      · intro h; have := congrArg List.length h
        rw [List.length_take, Nat.min_eq_left hk] at this; simp at this
      · intro p q _ hq hpq
        have hplen : p.length ≤ k := by
          have h1 := congrArg List.length hpq
          have h2 := List.length_pos_of_ne_nil hq
          rw [List.length_append, List.length_take, Nat.min_eq_left hk] at h1; omega
        have hsub : w.take k = p ++ (w.take k).drop p.length := by
          have h1 : (w.take k).take p.length = p := by
            rw [List.take_take, Nat.min_eq_left hplen]
            have := congrArg (List.take p.length) hpq
            rw [List.take_take, Nat.min_eq_left (by omega)] at this
            simpa using this
          conv_lhs => rw [← List.take_append_drop p.length (w.take k), h1]
        rw [hsub, ← List.append_assoc] at hprev
        exact firr_sublist_left hprev
    · exact ih (by omega) hprev

private def IsAnick {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (ts : List (Tok C μ)) : Prop :=
  ts ≠ [] ∧ (∀ w ∈ ts.head?, w.length = 1) ∧
    List.IsChain (fun prev w => MinRedPrefix ht prev w w) ts

private lemma isAnick_singleton {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (l : FGen C μ) : IsAnick ht [[l]] :=
  ⟨List.cons_ne_nil _ _, by simp, List.isChain_singleton _⟩

private lemma isAnick_snoc_iff {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (pre : List (Tok C μ)) (prev w : Tok C μ) :
    IsAnick ht (pre ++ [prev, w]) ↔
      IsAnick ht (pre ++ [prev]) ∧ MinRedPrefix ht prev w w := by
  have hhead : (pre ++ [prev, w]).head? = (pre ++ [prev]).head? := by cases pre <;> rfl
  have hch : List.IsChain (fun a b => MinRedPrefix ht a b b) (pre ++ [prev, w]) ↔
      List.IsChain (fun a b => MinRedPrefix ht a b b) (pre ++ [prev]) ∧
      MinRedPrefix ht prev w w := by
    rw [show pre ++ [prev, w] = (pre ++ [prev]) ++ [w] by simp, List.isChain_append]
    simp
  simp only [IsAnick, hhead, hch]
  constructor
  · rintro ⟨_, hh, hc, hm⟩; exact ⟨⟨by simp, hh, hc⟩, hm⟩
  · rintro ⟨⟨_, hh, hc⟩, hm⟩; exact ⟨by simp, hh, hc, hm⟩

private lemma isAnick_prefix {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {a b : List (Tok C μ)}
    (h : IsAnick ht (a ++ b)) (ha : a ≠ []) : IsAnick ht a :=
  ⟨ha, by have h2 := h.2.1; rwa [List.head?_append_of_ne_nil _ ha] at h2,
    (List.isChain_append.1 h.2.2).1⟩

private inductive M0Rel {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) : List (Tok C μ) → List (Tok C μ) → ℕ → Prop where
  | head (l : FGen C μ) (w : Tok C μ) (rest : List (Tok C μ))
      (hw : w ≠ []) (hirr : FIrr ht (l :: w)) :
      M0Rel ht ((l :: w) :: rest) ([l] :: w :: rest) 1
  | step (pre : List (Tok C μ)) (prev u v : Tok C μ) (rest : List (Tok C μ))
      (hpre : IsAnick ht (pre ++ [prev]))
      (hu : u ≠ []) (hv : v ≠ []) (hirr : FIrr ht (u ++ v))
      (hmin : MinRedPrefix ht prev (u ++ v) u) :
      M0Rel ht (pre ++ [prev, u ++ v] ++ rest) (pre ++ [prev, u, v] ++ rest) (pre.length + 2)

private lemma minRedPrefix_self_of {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {prev w u : Tok C μ} (h : MinRedPrefix ht prev w u) :
    MinRedPrefix ht prev u u :=
  ⟨h.1, ⟨[], (List.append_nil u).symm⟩, h.2.2.1, h.2.2.2⟩

private lemma minRedPrefix_of_self_append {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {prev u v : Tok C μ} (h : MinRedPrefix ht prev u u) :
    MinRedPrefix ht prev (u ++ v) u :=
  ⟨h.1, ⟨v, rfl⟩, h.2.2.1, h.2.2.2⟩

private lemma m0Rel_valid {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {s u : List (Tok C μ)} {fi : ℕ} (h : M0Rel ht s u fi) :
    s.flatten = u.flatten ∧ (SigValid ht s ↔ SigValid ht u) := by
  have hsplit_ok : ∀ (a b : Tok C μ), a ≠ [] → b ≠ [] →
      (TokOk ht (a ++ b) ↔
        TokOk ht a ∧ TokOk ht b ∧ FIrr ht (a ++ b) ∧ tokTgt a = tokSrc b) := by
    intro a b ha hb
    constructor
    · rintro ⟨_, hwc, hirr⟩
      rw [WChain, List.isChain_append] at hwc
      refine ⟨⟨ha, hwc.1, firr_sublist_left hirr⟩, ⟨hb, hwc.2.1, firr_sublist_right hirr⟩,
        hirr, ?_⟩
      rw [tokTgt, tokSrc, List.getLast?_eq_some_getLast ha, List.head?_eq_some_head hb]
      exact congrArg some (hwc.2.2 _ (List.getLast?_eq_some_getLast ha) _
        (List.head?_eq_some_head hb))
    · rintro ⟨⟨_, hwa, _⟩, ⟨_, hwb, _⟩, hirr, hlk⟩
      refine ⟨List.append_ne_nil_of_left_ne_nil ha b, ?_, hirr⟩
      rw [WChain, List.isChain_append]
      refine ⟨hwa, hwb, fun l₁ hl₁ l₂ hl₂ => ?_⟩
      rw [tokTgt, tokSrc, hl₁, hl₂] at hlk
      exact Option.some.inj hlk
  have hhasg_flat : ∀ ts : List (Tok C μ), HasGToks ts ↔ ts.flatten.any FGen.isG = true := by
    intro ts; simp [HasGToks, tokHasG, List.any_flatten]
  have hsrc_app : ∀ {a b : Tok C μ}, a ≠ [] → tokSrc (a ++ b) = tokSrc a := fun ha => by
    simp [tokSrc, List.head?_append_of_ne_nil _ ha]
  have htgt_app : ∀ {a b : Tok C μ}, b ≠ [] → tokTgt (a ++ b) = tokTgt b := fun hb => by
    simp [tokTgt, List.getLast?_append_of_ne_nil _ hb]
  cases h with
  | head l w rest hw hirr =>
    have hfl : ((l :: w) :: rest).flatten = ([l] :: w :: rest).flatten := by simp
    refine ⟨hfl, ?_⟩
    simp only [SigValid, hhasg_flat, hfl]
    have hsp := hsplit_ok [l] w (List.cons_ne_nil l []) hw
    simp only [List.singleton_append] at hsp
    constructor
    · rintro ⟨_, hok, hch, hg⟩
      rcases hsp.1 (hok _ (.head _)) with ⟨hl_ok, hw_ok, _, hlk⟩
      refine ⟨List.cons_ne_nil _ _, fun x hx => ?_, ?_, hg⟩
      · rcases List.mem_cons.1 hx with rfl | hx'
        · exact hl_ok
        · rcases List.mem_cons.1 hx' with rfl | hx''
          · exact hw_ok
          · exact hok x (.tail _ hx'')
      · cases rest with
        | nil => exact List.IsChain.cons_cons hlk (List.isChain_singleton _)
        | cons r rs =>
          have hr : tokTgt (l :: w) = tokSrc r := tchain_rel hch
          rw [show l :: w = [l] ++ w from rfl, htgt_app hw] at hr
          exact List.IsChain.cons_cons hlk (List.IsChain.cons_cons hr (List.IsChain.tail hch))
    · rintro ⟨_, hok, hch, hg⟩
      have hlw : TokOk ht (l :: w) := hsp.2
        ⟨hok _ (.head _), hok _ (.tail _ (.head _)), hirr, tchain_rel hch⟩
      refine ⟨List.cons_ne_nil _ _, fun x hx => ?_, ?_, hg⟩
      · rcases List.mem_cons.1 hx with rfl | hx'
        · exact hlw
        · exact hok x (.tail _ (.tail _ hx'))
      · cases rest with
        | nil => exact List.isChain_singleton _
        | cons r rs =>
          have htail := List.IsChain.tail hch
          have hr : tokTgt w = tokSrc r := tchain_rel htail
          have hr' : tokTgt (l :: w) = tokSrc r := by
            rw [show l :: w = [l] ++ w from rfl, htgt_app hw]; exact hr
          exact List.IsChain.cons_cons hr' (List.IsChain.tail htail)
  | step pre prev u v rest _ hu hv hirr _ =>
    have hfl : (pre ++ [prev, u ++ v] ++ rest).flatten =
        (pre ++ [prev, u, v] ++ rest).flatten := by simp [List.append_assoc]
    refine ⟨hfl, ?_⟩
    simp only [SigValid, hhasg_flat, hfl]
    have hsp := hsplit_ok u v hu hv
    constructor
    · rintro ⟨_, hok, hch, hg⟩
      have huv_ok : TokOk ht (u ++ v) := hok (u ++ v) (by simp)
      rcases hsp.1 huv_ok with ⟨hu_ok, hv_ok, _, hlk⟩
      refine ⟨by simp, fun x hx => ?_, ?_, hg⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (hp | rfl | rfl | rfl) | hr
        · exact hok x (by simp [hp])
        · exact hok x (by simp)
        · exact hu_ok
        · exact hv_ok
        · exact hok x (by simp [hr])
      · have hc1 := (tchain_append_iff pre ([prev, u ++ v] ++ rest)).1
          (by simpa [List.append_assoc] using hch)
        have hc2 := (tchain_append_iff [prev, u ++ v] rest).1 hc1.2.1
        have hpu : tokTgt prev = tokSrc u := by
          have := tchain_rel hc2.1; rwa [hsrc_app hu] at this
        have hvr : ∀ a ∈ ([prev, u, v] : List (Tok C μ)).getLast?, ∀ b ∈ rest.head?,
            tokTgt a = tokSrc b := fun a ha b hb => by
          simp at ha; subst ha
          have := hc2.2.2 (u ++ v) (by simp) b hb; rwa [htgt_app hv] at this
        have hmid : TChain ([prev, u, v] ++ rest) :=
          (tchain_append_iff [prev, u, v] rest).2
            ⟨List.IsChain.cons_cons hpu (List.IsChain.cons_cons hlk (List.isChain_singleton _)),
              hc2.2.1, hvr⟩
        have hfull := (tchain_append_iff pre ([prev, u, v] ++ rest)).2
          ⟨hc1.1, hmid, fun a ha b hb => by simp at hb; subst hb; exact hc1.2.2 a ha prev rfl⟩
        simpa [List.append_assoc] using hfull
    · rintro ⟨_, hok, hch, hg⟩
      have hu_ok : TokOk ht u := hok u (by simp)
      have hv_ok : TokOk ht v := hok v (by simp)
      have hc1 := (tchain_append_iff pre ([prev, u, v] ++ rest)).1
        (by simpa [List.append_assoc] using hch)
      have hc2 := (tchain_append_iff [prev, u, v] rest).1 hc1.2.1
      have huv_lk : tokTgt u = tokSrc v := tchain_rel (List.IsChain.tail hc2.1)
      have huv_ok : TokOk ht (u ++ v) := hsp.2 ⟨hu_ok, hv_ok, hirr, huv_lk⟩
      refine ⟨by simp, fun x hx => ?_, ?_, hg⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (hp | rfl | rfl) | hr
        · exact hok x (by simp [hp])
        · exact hok x (by simp)
        · exact huv_ok
        · exact hok x (by simp [hr])
      · have hpu : tokTgt prev = tokSrc (u ++ v) := by
          rw [hsrc_app hu]; exact tchain_rel hc2.1
        have hvr : ∀ a ∈ ([prev, u ++ v] : List (Tok C μ)).getLast?, ∀ b ∈ rest.head?,
            tokTgt a = tokSrc b := fun a ha b hb => by
          simp at ha; subst ha; rw [htgt_app hv]; exact hc2.2.2 v (by simp) b hb
        have hmid : TChain ([prev, u ++ v] ++ rest) :=
          (tchain_append_iff [prev, u ++ v] rest).2
            ⟨List.IsChain.cons_cons hpu (List.isChain_singleton _), hc2.2.1, hvr⟩
        have hfull := (tchain_append_iff pre ([prev, u ++ v] ++ rest)).2
          ⟨hc1.1, hmid, fun a ha b hb => by simp at hb; subst hb; exact hc1.2.2 a ha prev rfl⟩
        simpa [List.append_assoc] using hfull

private lemma m0Rel_props {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) :
    (∀ ts, SigValid (C := C) (μ := μ) ht ts →
      IsAnick ht ts ∨ (∃ u fi, M0Rel ht ts u fi) ∨ (∃ s fi, M0Rel ht s ts fi)) ∧
    (∀ s u fi, M0Rel (C := C) (μ := μ) ht s u fi → ¬ IsAnick ht s ∧ ¬ IsAnick ht u) ∧
    (∀ s u₁ fi₁ u₂ fi₂, M0Rel (C := C) (μ := μ) ht s u₁ fi₁ → M0Rel ht s u₂ fi₂ →
      u₁ = u₂ ∧ fi₁ = fi₂) ∧
    (∀ s₁ u fi₁ s₂ fi₂, M0Rel (C := C) (μ := μ) ht s₁ u fi₁ → M0Rel ht s₂ u fi₂ →
      s₁ = s₂ ∧ fi₁ = fi₂) ∧
    (∀ t u fi₁ s fi₂, M0Rel (C := C) (μ := μ) ht t u fi₁ → ¬ M0Rel ht s t fi₂) := by
  have hanick_adj : ∀ {ts : List (Tok C μ)} (han : IsAnick ht ts)
      (p : List (Tok C μ)) (prev w : Tok C μ) (r : List (Tok C μ)),
      ts = p ++ [prev, w] ++ r → MinRedPrefix ht prev w w := by
    intro ts han p prev w r heq
    have h1 : IsAnick ht (p ++ [prev, w]) :=
      isAnick_prefix ht (b := r) (heq ▸ han) (by simp)
    exact ((isAnick_snoc_iff ht p prev w).1 h1).2
  have hanick_head1 : ∀ {ts : List (Tok C μ)} (han : IsAnick ht ts) {w : Tok C μ}
      {ws : List (Tok C μ)}, ts = w :: ws → w.length = 1 := by
    intro ts han w ws heq; exact han.2.1 w (by simp [heq])
  have hnot_mrp_of_split : ∀ {prev u v : Tok C μ}, v ≠ [] →
      MinRedPrefix ht prev (u ++ v) u → ¬ MinRedPrefix ht prev (u ++ v) (u ++ v) := by
    intro prev u v hv hm hself
    have heq := minRedPrefix_unique hm hself
    have := congrArg List.length heq
    have hvp := List.length_pos_of_ne_nil hv
    rw [List.length_append] at this; omega
  have hnot_mrp_of_firr : ∀ {prev w : Tok C μ}, FIrr ht (prev ++ w) →
      ¬ MinRedPrefix ht prev w w := fun hf hm => hm.2.2.1 hf
  have hpre_eq : ∀ {p₁ p₂ : List (Tok C μ)} {a₁ b₁ a₂ b₂ : Tok C μ}
      {r₁ r₂ : List (Tok C μ)},
      p₁ ++ [a₁, b₁] ++ r₁ = p₂ ++ [a₂, b₂] ++ r₂ →
      IsAnick ht (p₁ ++ [a₁]) → IsAnick ht (p₂ ++ [a₂]) →
      ¬ MinRedPrefix ht a₁ b₁ b₁ → ¬ MinRedPrefix ht a₂ b₂ b₂ →
      p₁ = p₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ r₁ = r₂ := by
    intro p₁ p₂ a₁ b₁ a₂ b₂ r₁ r₂ heq ha₁ ha₂ hn₁ hn₂
    have hplen : p₁.length = p₂.length := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : ∃ q, p₂ ++ [a₂] = p₁ ++ [a₁, b₁] ++ q := by
          refine ⟨(p₂ ++ [a₂]).drop (p₁.length + 2), ?_⟩
          have ht1 : (p₂ ++ [a₂]).take (p₁.length + 2) = p₁ ++ [a₁, b₁] := by
            have hl2 : p₁.length + 2 ≤ (p₂ ++ [a₂]).length := by simp; omega
            have htk := congrArg (List.take (p₁.length + 2)) heq
            rw [show p₁ ++ [a₁, b₁] ++ r₁ = (p₁ ++ [a₁, b₁]) ++ r₁ from rfl,
              List.take_left' (by simp),
              show p₂ ++ [a₂, b₂] ++ r₂ = (p₂ ++ [a₂]) ++ (b₂ :: r₂) by simp [List.append_assoc],
              List.take_append_of_le_length hl2] at htk
            exact htk.symm
          conv_lhs => rw [← List.take_append_drop (p₁.length + 2) (p₂ ++ [a₂]), ht1]
        rcases hsub with ⟨q, hq⟩
        exact hn₁ (hanick_adj ha₂ p₁ a₁ b₁ q hq)
      · have hsub : ∃ q, p₁ ++ [a₁] = p₂ ++ [a₂, b₂] ++ q := by
          have hl2 : p₂.length + 2 ≤ (p₁ ++ [a₁]).length := by simp; omega
          refine ⟨(p₁ ++ [a₁]).drop (p₂.length + 2), ?_⟩
          have ht1 : (p₁ ++ [a₁]).take (p₂.length + 2) = p₂ ++ [a₂, b₂] := by
            have htk := congrArg (List.take (p₂.length + 2)) heq
            have hr1 : (p₁ ++ [a₁, b₁] ++ r₁).take (p₂.length + 2) =
                (p₁ ++ [a₁]).take (p₂.length + 2) := by
              rw [show p₁ ++ [a₁, b₁] ++ r₁ = (p₁ ++ [a₁]) ++ (b₁ :: r₁) by
                simp [List.append_assoc], List.take_append_of_le_length hl2]
            have hr2 : (p₂ ++ [a₂, b₂] ++ r₂).take (p₂.length + 2) = p₂ ++ [a₂, b₂] :=
              List.take_left' (by simp)
            rw [hr1, hr2] at htk
            exact htk
          conv_lhs => rw [← List.take_append_drop (p₂.length + 2) (p₁ ++ [a₁]), ht1]
        rcases hsub with ⟨q, hq⟩
        exact hn₂ (hanick_adj ha₁ p₂ a₂ b₂ q hq)
    rcases List.append_inj (by simpa [List.append_assoc] using heq) hplen with ⟨rfl, hrest⟩
    simp only [List.cons.injEq] at hrest
    exact ⟨rfl, hrest.1, hrest.2.1, hrest.2.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ts hv
    cases ts with
    | nil => exact (hv.1 rfl).elim
    | cons w₀ ws =>
      have hw₀ := hv.2.1 w₀ (.head _)
      cases w₀ with
      | nil => exact (hw₀.1 rfl).elim
      | cons l₀ ls =>
        cases ls with
        | cons l₁ ls' =>
          exact Or.inr (Or.inl ⟨_, 1, .head l₀ (l₁ :: ls') ws (List.cons_ne_nil _ _) hw₀.2.2⟩)
        | nil =>
          suffices ∀ (acc rem : List (Tok C μ)),
              [l₀] :: ws = acc ++ rem →
              IsAnick ht acc →
              (∀ w ∈ acc ++ rem, TokOk ht w) →
              IsAnick ht ([l₀] :: ws) ∨
                (∃ u fi, M0Rel ht ([l₀] :: ws) u fi) ∨
                (∃ s fi, M0Rel ht s ([l₀] :: ws) fi) by
            exact this [[l₀]] ws rfl (isAnick_singleton ht l₀) hv.2.1
          intro acc rem
          induction rem generalizing acc with
          | nil => intro heq han _; rw [List.append_nil] at heq; exact Or.inl (heq ▸ han)
          | cons w rs ih =>
            intro heq han hok
            have hsp : acc = acc.dropLast ++ [acc.getLast han.1] :=
              (List.dropLast_append_getLast han.1).symm
            set pre := acc.dropLast
            set prev := acc.getLast han.1
            have hprev_irr : FIrr ht prev :=
              (hok prev (List.mem_append_left _ (List.getLast_mem han.1))).2.2
            have hw_ok : TokOk ht w := hok w (List.mem_append_right _ (.head _))
            by_cases hfirr : FIrr ht (prev ++ w)
            · right; right
              cases hpre_eq' : pre with
              | nil =>
                have hacc : acc = [prev] := by rw [hsp, hpre_eq']; rfl
                have heq' : [l₀] :: ws = prev :: w :: rs := by rw [heq, hacc]; rfl
                injection heq' with hp hws
                exact ⟨(l₀ :: w) :: rs, 1, by
                  rw [hws]; exact .head l₀ w rs hw_ok.1 (by simpa [← hp] using hfirr)⟩
              | cons p₀ ps =>
                have hpre_ne : pre ≠ [] := hpre_eq' ▸ List.cons_ne_nil p₀ ps
                have hsp2 : pre = pre.dropLast ++ [pre.getLast hpre_ne] :=
                  (List.dropLast_append_getLast hpre_ne).symm
                have hacc2 : acc = pre.dropLast ++ [pre.getLast hpre_ne, prev] := by
                  calc acc = pre ++ [prev] := hsp
                    _ = (pre.dropLast ++ [pre.getLast hpre_ne]) ++ [prev] := by
                        exact congrArg (· ++ [prev]) hsp2
                    _ = pre.dropLast ++ [pre.getLast hpre_ne, prev] := by simp
                have han' : IsAnick ht (pre.dropLast ++ [pre.getLast hpre_ne, prev]) :=
                  hacc2 ▸ han
                rcases (isAnick_snoc_iff ht _ _ _).1 han' with ⟨han0, hmrp⟩
                have hprev_ne : prev ≠ [] :=
                  (hok prev (List.mem_append_left _ (List.getLast_mem han.1))).1
                have hts : [l₀] :: ws =
                    pre.dropLast ++ [pre.getLast hpre_ne, prev, w] ++ rs := by
                  rw [heq, hacc2]; simp [List.append_assoc]
                rw [hts]
                exact ⟨_, _, .step pre.dropLast (pre.getLast hpre_ne) prev w rs
                  han0 hprev_ne hw_ok.1 hfirr (minRedPrefix_of_self_append hmrp)⟩
            · rcases exists_minRedPrefix hprev_irr hfirr with ⟨u, hmu⟩
              rcases hmu.2.1 with ⟨v, hvw⟩
              by_cases hv0 : v = []
              · subst hv0; rw [List.append_nil] at hvw; subst hvw
                have han_next : IsAnick ht (acc ++ [w]) := by
                  rw [hsp, show pre ++ [prev] ++ [w] = pre ++ [prev, w] by simp]
                  exact (isAnick_snoc_iff ht pre prev w).2 ⟨hsp ▸ han, hmu⟩
                exact ih (acc ++ [w]) (by simpa [List.append_assoc] using heq)
                  han_next (by simpa [List.append_assoc] using hok)
              · right; left
                have hts : [l₀] :: ws = pre ++ [prev, u ++ v] ++ rs := by
                  rw [heq, hsp, hvw]; simp [List.append_assoc]
                rw [hts]
                exact ⟨_, _, .step pre prev u v rs (hsp ▸ han) hmu.1 hv0
                  (hvw ▸ hw_ok.2.2) (hvw ▸ hmu)⟩
  · intro s u fi h
    cases h with
    | head l w rest hw hirr =>
      refine ⟨fun hs => ?_, fun hu => ?_⟩
      · have h1 := hanick_head1 hs rfl
        have hwp := List.length_pos_of_ne_nil hw
        simp only [List.length_cons] at h1; omega
      · exact hnot_mrp_of_firr hirr (hanick_adj hu [] [l] w rest rfl)
    | step pre prev u v rest _ _ hv hirr hmin =>
      refine ⟨fun hs => hnot_mrp_of_split hv hmin (hanick_adj hs pre prev (u ++ v) rest rfl),
        fun hu => hnot_mrp_of_firr hirr (hanick_adj hu (pre ++ [prev]) u v rest
          (by simp [List.append_assoc]))⟩
  · intro s u₁ fi₁ u₂ fi₂ h1 h2
    generalize heq0 : s = s' at h2
    have heq := heq0.symm; clear heq0
    cases h1 with
    | head l₁ w₁ r₁ hw₁ _ =>
      cases h2 with
      | head l₂ w₂ r₂ _ _ =>
        simp only [List.cons.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
      | step pre₂ prev₂ _ _ _ hpre₂ _ _ _ _ =>
        have h1 := hpre₂.2.1 (l₁ :: w₁) (by cases pre₂ <;> simp at heq <;> simp [heq.1])
        have hwp := List.length_pos_of_ne_nil hw₁; simp only [List.length_cons] at h1; omega
    | step pre₁ prev₁ a₁ b₁ r₁ hpre₁ _ hb₁ _ hmin₁ =>
      cases h2 with
      | head l₂ w₂ r₂ hw₂ _ =>
        have h1 := hpre₁.2.1 (l₂ :: w₂) (by cases pre₁ <;> simp at heq <;> simp [← heq.1])
        have hwp := List.length_pos_of_ne_nil hw₂; simp only [List.length_cons] at h1; omega
      | step pre₂ prev₂ a₂ b₂ r₂ hpre₂ _ hb₂ _ hmin₂ =>
        rcases hpre_eq heq.symm hpre₁ hpre₂ (hnot_mrp_of_split hb₁ hmin₁)
          (hnot_mrp_of_split hb₂ hmin₂) with ⟨rfl, rfl, hab, rfl⟩
        have ha : a₁ = a₂ := minRedPrefix_unique hmin₁ (hab ▸ hmin₂)
        subst ha
        have hb : b₁ = b₂ := List.append_cancel_left hab
        subst hb; exact ⟨rfl, rfl⟩
  · intro s₁ u fi₁ s₂ fi₂ h1 h2
    generalize heq0 : u = u' at h2
    have heq := heq0.symm; clear heq0
    cases h1 with
    | head l₁ w₁ r₁ _ hirr₁ =>
      cases h2 with
      | head l₂ w₂ r₂ _ _ =>
        simp only [List.cons.injEq, and_true] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
      | step pre₂ prev₂ a₂ b₂ r₂ hpre₂ _ _ hirr₂ hmin₂ =>
        have han₂ : IsAnick ht ((pre₂ ++ [prev₂]) ++ [a₂]) := by
          rw [show (pre₂ ++ [prev₂]) ++ [a₂] = pre₂ ++ [prev₂, a₂] by simp]
          exact (isAnick_snoc_iff ht pre₂ prev₂ a₂).2 ⟨hpre₂, minRedPrefix_self_of hmin₂⟩
        rcases hpre_eq (p₁ := []) (a₁ := [l₁]) (b₁ := w₁) (r₁ := r₁)
          (p₂ := pre₂ ++ [prev₂]) (a₂ := a₂) (b₂ := b₂) (r₂ := r₂)
          (by simpa [List.append_assoc] using heq.symm)
          (isAnick_singleton ht l₁) han₂ (hnot_mrp_of_firr hirr₁)
          (hnot_mrp_of_firr hirr₂) with ⟨hbad, _⟩
        simp at hbad
    | step pre₁ prev₁ a₁ b₁ r₁ hpre₁ _ _ hirr₁ hmin₁ =>
      have han₁ : IsAnick ht ((pre₁ ++ [prev₁]) ++ [a₁]) := by
        rw [show (pre₁ ++ [prev₁]) ++ [a₁] = pre₁ ++ [prev₁, a₁] by simp]
        exact (isAnick_snoc_iff ht pre₁ prev₁ a₁).2 ⟨hpre₁, minRedPrefix_self_of hmin₁⟩
      cases h2 with
      | head l₂ w₂ r₂ _ hirr₂ =>
        rcases hpre_eq (p₁ := pre₁ ++ [prev₁]) (a₁ := a₁) (b₁ := b₁) (r₁ := r₁)
          (p₂ := []) (a₂ := [l₂]) (b₂ := w₂) (r₂ := r₂)
          (by simpa [List.append_assoc] using heq.symm)
          han₁ (isAnick_singleton ht l₂) (hnot_mrp_of_firr hirr₁)
          (hnot_mrp_of_firr hirr₂) with ⟨hbad, _⟩
        simp at hbad
      | step pre₂ prev₂ a₂ b₂ r₂ hpre₂ _ _ hirr₂ hmin₂ =>
        have han₂ : IsAnick ht ((pre₂ ++ [prev₂]) ++ [a₂]) := by
          rw [show (pre₂ ++ [prev₂]) ++ [a₂] = pre₂ ++ [prev₂, a₂] by simp]
          exact (isAnick_snoc_iff ht pre₂ prev₂ a₂).2 ⟨hpre₂, minRedPrefix_self_of hmin₂⟩
        rcases hpre_eq (p₁ := pre₁ ++ [prev₁]) (p₂ := pre₂ ++ [prev₂])
          (by simpa [List.append_assoc] using heq.symm) han₁ han₂
          (hnot_mrp_of_firr hirr₁) (hnot_mrp_of_firr hirr₂) with ⟨hpp, rfl, rfl, rfl⟩
        have hplen : pre₁.length = pre₂.length := by
          have := congrArg List.length hpp; simp at this; omega
        rcases List.append_inj hpp hplen with ⟨rfl, hprv⟩
        injection hprv with hprv'; subst hprv'; exact ⟨rfl, rfl⟩
  · intro t u fi₁ s fi₂ h1 h2
    generalize heq0 : t = t' at h2
    have heq := heq0.symm; clear heq0
    cases h1 with
    | head l₁ w₁ r₁ hw₁ _ =>
      cases h2 with
      | head l₂ _ _ _ _ =>
        injection heq with h0 _
        have hlen := congrArg List.length h0
        have hwp := List.length_pos_of_ne_nil hw₁
        simp only [List.length_cons, List.length_nil] at hlen; omega
      | step pre₂ prev₂ a₂ _ _ hpre₂ _ _ _ _ =>
        have h1 := hpre₂.2.1 (l₁ :: w₁) (by
          cases pre₂ <;> simp [List.append_assoc] at heq <;> simp [heq.1])
        have hwp := List.length_pos_of_ne_nil hw₁; simp only [List.length_cons] at h1; omega
    | step pre₁ prev₁ a₁ b₁ r₁ hpre₁ _ hb₁ _ hmin₁ =>
      cases h2 with
      | head l₂ w₂ r₂ _ hirr₂ =>
        rcases hpre_eq (p₁ := pre₁) (a₁ := prev₁) (b₁ := a₁ ++ b₁) (r₁ := r₁)
          (p₂ := []) (a₂ := [l₂]) (b₂ := w₂) (r₂ := r₂) heq.symm
          hpre₁ (isAnick_singleton ht l₂) (hnot_mrp_of_split hb₁ hmin₁)
          (hnot_mrp_of_firr hirr₂) with ⟨rfl, rfl, rfl, _⟩
        exact hmin₁.2.2.1 (firr_sublist_left (by simpa [List.append_assoc] using hirr₂))
      | step pre₂ prev₂ a₂ b₂ r₂ hpre₂ _ _ hirr₂ hmin₂ =>
        have han₂ : IsAnick ht ((pre₂ ++ [prev₂]) ++ [a₂]) := by
          rw [show (pre₂ ++ [prev₂]) ++ [a₂] = pre₂ ++ [prev₂, a₂] by simp]
          exact (isAnick_snoc_iff ht pre₂ prev₂ a₂).2 ⟨hpre₂, minRedPrefix_self_of hmin₂⟩
        rcases hpre_eq (p₁ := pre₁) (p₂ := pre₂ ++ [prev₂])
          (by simpa [List.append_assoc] using heq.symm) hpre₁ han₂
          (hnot_mrp_of_split hb₁ hmin₁) (hnot_mrp_of_firr hirr₂) with ⟨rfl, rfl, hba, _⟩
        exact hmin₁.2.2.1 (firr_sublist_left (by rw [List.append_assoc]; exact hba ▸ hirr₂))

private lemma gseqTok_mrp {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {x y : C} (hm : StrictMu μ x y) (i : ℕ) :
    MinRedPrefix ht (gseqTok hm i) (gseqTok hm (i + 1)) (gseqTok hm (i + 1)) := by
  refine ⟨(gseqTok_ok ht hm _).1, ⟨[], (List.append_nil _).symm⟩,
    gseqTok_not_firr_adj ht hm i, fun p q hp hq hpq => ?_⟩
  have hplen : p.length = 1 := by
    have h1 := congrArg List.length hpq
    have h2 := gseqTok_length hm (i + 1)
    have h3 := List.length_pos_of_ne_nil hp
    have h4 := List.length_pos_of_ne_nil hq
    rw [List.length_append, h2] at h1; split_ifs at h1 <;> omega
  have h2len : (gseqTok hm (i + 1)).length = 2 := by
    have h1 := congrArg List.length hpq
    have h2 := gseqTok_length hm (i + 1)
    have h4 := List.length_pos_of_ne_nil hq
    rw [List.length_append, hplen, h2] at h1
    by_cases hodd : (i + 1) % 2 = 0
    · rw [if_pos hodd] at h1; omega
    · rw [if_neg hodd] at h2; exact h2
  have hmod : i % 4 = 0 ∨ i % 4 = 2 := by
    have hgl := gseqTok_length hm (i + 1); rw [h2len] at hgl
    split_ifs at hgl with hodd
    · omega
    · omega
  rcases hmod with h | h
  · have h1 : (i + 1) % 4 = 1 := by omega
    simp only [gseqTok, h, h1] at hpq ⊢; dsimp at hpq ⊢
    cases p with
    | nil => simp at hplen
    | cons a ps =>
      cases ps with
      | cons _ _ => simp at hplen
      | nil =>
        injection hpq with ha _; subst ha
        exact firr_gc ht hm (strictMu_lt hm)
  · have h1 : (i + 1) % 4 = 3 := by omega
    simp only [gseqTok, h, h1] at hpq ⊢; dsimp at hpq ⊢
    cases p with
    | nil => simp at hplen
    | cons a ps =>
      cases ps with
      | cons _ _ => simp at hplen
      | nil =>
        injection hpq with ha _; subst ha
        exact firr_cg ht (strictMu_lt hm) hm

private lemma gseqList_isAnick {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {x y : C} (hm : StrictMu μ x y) (s k : ℕ)
    (hk : 1 ≤ k) (hs : s % 2 = 0) : IsAnick ht (gseqList hm s k) := by
  refine ⟨by simp [gseqList]; omega, ?_, ?_⟩
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm 1 k', gseqList_succ_left]
    simp [gseqTok_length, hs]
  · rw [List.isChain_iff_getElem]
    intro r hr
    simp only [gseqList, List.length_map, List.length_range, List.getElem_map,
      List.getElem_range] at hr ⊢
    rw [show s + (r + 1) = (s + r) + 1 by omega]
    exact gseqTok_mrp ht hm (s + r)

private lemma spAR_isAnick {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {x y : C} (hm : StrictMu μ x y) (d : ℕ) :
    IsAnick ht ([fc hm] :: cseqList hm 0 d) := by
  have heq : [fc hm] :: cseqList hm 0 d = gseqList hm 2 (d + 1) := by
    rw [gseqList_succ_left]; rfl
  rw [heq]
  exact gseqList_isAnick ht hm 2 (d + 1) (by omega) (by omega)

/-- `IsSpecial` is closed under `M0Rel`: every special simplex is either Anick or has its `M0Rel`
mate also special. -/
private lemma m0Rel_special_iff {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {s u : List (Tok C μ)} {fi : ℕ} (h : M0Rel ht s u fi) :
    IsSpecial s ↔ IsSpecial u := by
  rcases m0Rel_props ht with ⟨_, hna, hluniq, hruniq, _⟩
  have hsp_m0 : ∀ {ts : List (Tok C μ)}, IsSpecial ts →
      IsAnick ht ts ∨ (∃ u' fi', M0Rel ht ts u' fi' ∧ IsSpecial u') ∨
        (∃ s' fi', M0Rel ht s' ts fi' ∧ IsSpecial s') := by
    intro ts hsp
    have hlink_m0 : ∀ {x y : C} (hm : StrictMu μ x y) (j m : ℕ),
        M0Rel ht (gseqList hm 0 (2 * j) ++ cseqTok hm (2 * j) :: cseqList hm (2 * j + 1) m)
          (gseqList hm 0 (2 * j) ++ splitPair hm j ++ cseqList hm (2 * j + 1) m)
          (2 * j + 1) := by
      intro x y hm j m
      cases j with
      | zero =>
        have h0 : cseqTok hm 0 = fg hm :: [fc hm] := rfl
        simpa [gseqList, splitPair, h0] using
          M0Rel.head (fg hm) [fc hm] (cseqList hm 1 m) (List.cons_ne_nil _ _)
            (firr_gc ht hm (strictMu_lt hm))
      | succ j' =>
        have hgl : gseqList hm 0 (2 * (j' + 1)) =
            gseqList hm 0 (2 * j' + 1) ++ [gseqTok hm (2 * j' + 1)] := by
          rw [show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, gseqList_succ_right, Nat.zero_add]
        have han : IsAnick ht (gseqList hm 0 (2 * j' + 1) ++ [gseqTok hm (2 * j' + 1)]) := by
          rw [← hgl]; exact gseqList_isAnick ht hm 0 _ (by omega) rfl
        have hmrp : MinRedPrefix ht (gseqTok hm (2 * j' + 1))
            (splitFst hm (j' + 1) ++ splitSnd hm (j' + 1)) (splitFst hm (j' + 1)) := by
          refine ⟨by unfold splitFst; split_ifs <;> simp, ⟨_, rfl⟩, ?_, fun p q hp hq hpq => ?_⟩
          · rw [splitFst_eq_gseq, show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega]
            exact gseqTok_not_firr_adj ht hm (2 * j' + 1)
          · have h1 := congrArg List.length hpq
            have h2 : (splitFst hm (j' + 1)).length = 1 := by unfold splitFst; split_ifs <;> rfl
            have := List.length_pos_of_ne_nil hp; have := List.length_pos_of_ne_nil hq
            rw [h2, List.length_append] at h1; omega
        have hstep := M0Rel.step (gseqList hm 0 (2 * j' + 1)) (gseqTok hm (2 * j' + 1))
          (splitFst hm (j' + 1)) (splitSnd hm (j' + 1)) (cseqList hm (2 * (j' + 1) + 1) m)
          han (by unfold splitFst; split_ifs <;> simp) (by unfold splitSnd; split_ifs <;> simp)
          (by rw [split_merge_eq_cseq]; exact (gseqTok_ok ht hm _).2.2) hmrp
        have hidx : (gseqList hm 0 (2 * j' + 1)).length + 2 = 2 * (j' + 1) + 1 := by
          simp [gseqList]; omega
        rw [split_merge_eq_cseq, hidx] at hstep
        simpa [hgl, splitPair_eq, List.append_assoc] using hstep
    rcases hsp with ⟨u₀, fi₀, hs⟩ | ⟨s₀, fi₀, hu⟩
    · cases hs with
      | @spA x y hm d hd =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
        have hm0 := hlink_m0 hm 0 m
        simp only [gseqList, List.range_zero, List.map_nil, List.nil_append,
          Nat.mul_zero, Nat.zero_add] at hm0
        have hcs : cseqList hm 0 (1 + m) = cseqTok hm 0 :: cseqList hm 1 m := by
          rw [Nat.add_comm 1 m]; exact gseqList_succ_left hm 3 m
        rw [hcs]
        refine Or.inr (Or.inl ⟨_, 1, hm0, Or.inr ?_⟩)
        cases m with
        | zero =>
          exact ⟨_, 2, by simpa [gseqList] using SpecialRel.spB hm 0⟩
        | succ m' =>
          exact ⟨_, 2, by simpa [gseqList] using SpecialRel.spC hm 0 m'⟩
      | spB hm j =>
        exact Or.inl (gseqList_isAnick ht hm 0 (2 * j + 1) (by omega) rfl)
      | @spC x y hm j m =>
        cases m with
        | zero =>
          simpa [gseqList] using Or.inl (gseqList_isAnick ht hm 0 (2 * j + 2) (by omega) rfl)
        | succ m' =>
          have hm0 := hlink_m0 hm (j + 1) m'
          have hcs : cseqList hm (2 * j + 2) (m' + 1) =
              cseqTok hm (2 * (j + 1)) :: cseqList hm (2 * (j + 1) + 1) m' := by
            rw [cseqList, gseqList_succ_left]
            simp only [cseqList, cseqTok, show 2 * j + 2 + 3 = 2 * (j + 1) + 3 by omega,
              show 2 * (j + 1) + 1 + 3 = 2 * j + 2 + 3 + 1 by omega]
          rw [hcs, show 2 * j + 2 = 2 * (j + 1) by omega]
          refine Or.inr (Or.inl ⟨_, _, hm0, Or.inr ?_⟩)
          cases m' with
          | zero =>
            exact ⟨_, _, by simpa [gseqList] using SpecialRel.spB hm (j + 1)⟩
          | succ m'' =>
            exact ⟨_, _, SpecialRel.spC hm (j + 1) m''⟩
    · cases hu with
      | spA hm d _ => exact Or.inl (spAR_isAnick ht hm d)
      | @spB x y hm j =>
        have hm0 := hlink_m0 hm j 0
        simp only [cseqList, gseqList, List.range_zero, List.map_nil, List.append_nil] at hm0
        refine Or.inr (Or.inr ⟨_, _, by simpa [gseqList] using hm0, Or.inl ?_⟩)
        cases j with
        | zero =>
          exact ⟨_, 0, by simpa [cseqList, gseqList] using SpecialRel.spA hm 1 le_rfl⟩
        | succ j' =>
          have hsp' := SpecialRel.spC hm j' 1
          have heq : gseqList hm 0 (2 * j' + 2) ++ cseqList hm (2 * j' + 2) 1 =
              gseqList hm 0 (2 * (j' + 1)) ++ [cseqTok hm (2 * (j' + 1))] := by
            rw [show 2 * (j' + 1) = 2 * j' + 2 by omega]; rfl
          rw [heq] at hsp'; exact ⟨_, _, by simpa [gseqList] using hsp'⟩
      | @spC x y hm j m =>
        have hm0 := hlink_m0 hm j (m + 1)
        refine Or.inr (Or.inr ⟨_, _, hm0, Or.inl ?_⟩)
        cases j with
        | zero =>
          have heq : gseqList hm 0 0 ++ cseqTok hm 0 :: cseqList hm 1 (m + 1) =
              cseqList hm 0 (m + 2) := by
            simp only [gseqList, List.range_zero, List.map_nil, List.nil_append]
            exact (gseqList_succ_left hm 3 (m + 1)).symm
          exact ⟨_, 0, heq ▸ SpecialRel.spA hm (m + 2) (by omega)⟩
        | succ j' =>
          have hsp' := SpecialRel.spC hm j' (m + 2)
          have heq : gseqList hm 0 (2 * j' + 2) ++ cseqList hm (2 * j' + 2) (m + 2) =
              gseqList hm 0 (2 * (j' + 1)) ++
                cseqTok hm (2 * (j' + 1)) :: cseqList hm (2 * (j' + 1) + 1) (m + 1) := by
            rw [show 2 * (j' + 1) = 2 * j' + 2 by omega]
            congr 1
            exact gseqList_succ_left hm (2 * j' + 2 + 3) (m + 1)
          rw [heq] at hsp'; exact ⟨_, _, hsp'⟩
  rcases m0Rel_props ht with ⟨_, hna', hluniq', hruniq', hdisj⟩
  constructor
  · intro hs
    rcases hsp_m0 hs with han | ⟨u', fi', hm', hsu'⟩ | ⟨s', fi', hm', _⟩
    · exact ((hna s u fi h).1 han).elim
    · rcases hluniq s u fi u' fi' h hm' with ⟨rfl, _⟩; exact hsu'
    · exact (hdisj s u fi s' fi' h hm').elim
  · intro hu
    rcases hsp_m0 hu with han | ⟨u', fi', hm', _⟩ | ⟨s', fi', hm', hss'⟩
    · exact ((hna s u fi h).2 han).elim
    · exact (hdisj u u' fi' s fi hm' h).elim
    · rcases hruniq s u fi s' fi' h hm' with ⟨rfl, _⟩; exact hss'

private lemma m0Rel_unique_face {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {s u : List (Tok C μ)} {fi : ℕ}
    (hv : SigValid ht s) (h : M0Rel ht s u fi) :
    u.length = s.length + 1 ∧ fi ≤ u.length ∧ faceToks ht u fi = s ∧
      ∀ i ≤ u.length, faceToks ht u i = s → i = fi := by
  have ⟨hfl, hviff⟩ := m0Rel_valid h
  have hvu := hviff.1 hv
  have hutot : totalLen u = totalLen s := congrArg List.length hfl.symm
  have hnot_zero : faceToks ht u 0 = s → False := fun hfi => by
    cases hu : u with
    | nil => exact hvu.1 hu
    | cons w₀ ws =>
      rw [hu, faceToks_zero] at hfi
      have htot := congrArg totalLen hfi
      have hw0 := List.length_pos_of_ne_nil (hvu.2.1 w₀ (hu ▸ .head _)).1
      have : totalLen u = w₀.length + totalLen ws := by rw [hu, totalLen_cons]
      omega
  have hnot_last : faceToks ht u u.length = s → False := fun hfi => by
    rw [faceToks_last_eq ht u hvu.1] at hfi
    have htot := congrArg totalLen hfi
    have hwl := List.length_pos_of_ne_nil (hvu.2.1 _ (List.getLast_mem hvu.1)).1
    have : totalLen u = totalLen u.dropLast + (u.getLast hvu.1).length := by
      refine (congrArg totalLen (List.dropLast_append_getLast hvu.1).symm).trans ?_
      simp [totalLen_append, totalLen_cons, totalLen_nil]
    omega
  cases h with
  | head l w rest hw hirr =>
    have hface : faceToks ht ([l] :: w :: rest) 1 = (l :: w) :: rest := by
      change fnf ht ([l] ++ w) :: rest = (l :: w) :: rest
      rw [List.singleton_append, fnf_eq_self hirr]
    refine ⟨rfl, by simp, hface, fun i hi hfi => ?_⟩
    cases i with
    | zero => exact (hnot_zero hfi).elim
    | succ i' =>
      cases i' with
      | zero => rfl
      | succ k =>
        cases rest with
        | nil =>
          have hk0 : k = 0 := by change k + 2 ≤ 2 at hi; omega
          subst hk0
          have hf2 : faceToks ht [[l], w] 2 = [[l]] := rfl
          rw [hf2] at hfi
          injection hfi with h1; injection h1 with _ h2; exact (hw h2.symm).elim
        | cons r rs =>
          have hhd : (faceToks ht ([l] :: w :: r :: rs) (k + 2)).head? = some [l] := rfl
          rw [hfi] at hhd
          have h1 := congrArg List.length (Option.some.inj hhd)
          have h2 := List.length_pos_of_ne_nil hw
          simp only [List.length_cons, List.length_nil] at h1; omega
  | step pre prev a b rest hpre ha hb hirr hmin =>
    have hulen : (pre ++ [prev, a, b] ++ rest).length = pre.length + 3 + rest.length := by
      simp; omega
    have hslen : (pre ++ [prev, a ++ b] ++ rest).length = pre.length + 2 + rest.length := by
      simp; omega
    have hface : faceToks ht (pre ++ [prev, a, b] ++ rest) (pre.length + 2) =
        pre ++ [prev, a ++ b] ++ rest := by
      have hsp : pre ++ [prev, a, b] ++ rest = (pre ++ [prev]) ++ a :: b :: rest := by
        simp [List.append_assoc]
      have hpl : (pre ++ [prev]).length + 1 = pre.length + 2 := by simp
      rw [hsp, ← hpl, faceToks_mid, fnf_eq_self hirr]
      simp [List.append_assoc]
    refine ⟨by omega, by omega, hface, fun i hi hfi => ?_⟩
    by_cases hi0 : i = 0
    · subst hi0; exact (hnot_zero hfi).elim
    · by_cases hilast : i = (pre ++ [prev, a, b] ++ rest).length
      · subst hilast; exact (hnot_last hfi).elim
      · by_cases hilt : i < pre.length + 2
        · have han : IsAnick ht (pre ++ [prev, a]) :=
            (isAnick_snoc_iff ht pre prev a).2 ⟨hpre, minRedPrefix_self_of hmin⟩
          set uu := pre ++ [prev, a, b] ++ rest
          have hmid := faceToks_totalLen_mid ht uu i (by omega) (by omega)
          have hni : ¬ FIrr ht (uu[i - 1]'(by omega) ++ uu[i]'(by omega)) := by
            have h1 : uu[i - 1]'(by omega) = (pre ++ [prev, a])[i - 1]'(by simp; omega) := by
              simp only [uu, show pre ++ [prev, a, b] ++ rest =
                (pre ++ [prev, a]) ++ (b :: rest) by simp [List.append_assoc]]
              exact List.getElem_append_left (by simp; omega)
            have h2 : uu[i]'(by omega) = (pre ++ [prev, a])[i]'(by simp; omega) := by
              simp only [uu, show pre ++ [prev, a, b] ++ rest =
                (pre ++ [prev, a]) ++ (b :: rest) by simp [List.append_assoc]]
              exact List.getElem_append_left (by simp; omega)
            rw [h1, h2]
            have hrel := (List.isChain_iff_getElem.1 han.2.2) (i - 1) (by simp; omega)
            simpa [show i - 1 + 1 = i by omega] using hrel.2.2.1
          have hwc : WChain (uu[i - 1]'(by omega) ++ uu[i]'(by omega)) := by
            simpa [show i - 1 + 1 = i by omega] using
              adj_wchain hvu.2.1 hvu.2.2.1 (k := i - 1) (by omega)
          have hlt_nf : (fnf ht (uu[i - 1]'(by omega) ++ uu[i]'(by omega))).length <
              (uu[i - 1]'(by omega)).length + (uu[i]'(by omega)).length :=
            by simpa only [List.length_append] using fnf_length_lt hwc hni
          have hft : totalLen (faceToks ht uu i) = totalLen uu :=
            (congrArg totalLen hfi).trans hutot.symm
          omega
        · by_cases hieq : i = pre.length + 2
          · exact hieq
          · set uu := pre ++ [prev, a, b] ++ rest
            rw [faceToks_mid_getElem ht uu i (by omega) (by omega)] at hfi
            have hget := congrArg (fun l => l[pre.length + 1]?) hfi
            have hl1 : (uu.take (i - 1) ++
                fnf ht (uu[i - 1]'(by omega) ++
                  uu[i]'(by omega)) :: uu.drop (i + 1))[pre.length + 1]? =
                some a := by
              rw [List.getElem?_append_left (by rw [List.length_take]; omega),
                List.getElem?_take_of_lt (by omega)]
              simp only [uu, show pre ++ [prev, a, b] ++ rest =
                (pre ++ [prev]) ++ (a :: b :: rest) by simp [List.append_assoc]]
              rw [List.getElem?_append_right (by simp)]; simp
            have hl2 : (pre ++ [prev, a ++ b] ++ rest)[pre.length + 1]? = some (a ++ b) := by
              rw [show pre ++ [prev, a ++ b] ++ rest =
                (pre ++ [prev]) ++ ((a ++ b) :: rest) by simp [List.append_assoc],
                List.getElem?_append_right (by simp)]; simp
            rw [hl1, hl2] at hget
            have hab := congrArg List.length (Option.some.inj hget)
            have hbp := List.length_pos_of_ne_nil hb
            rw [List.length_append] at hab; omega

/-! #### Classification of Anick tokens and `AnickRel` -/

/-- Minimal reducible extension lemma: if `FIrr ht prev`, `FIrr ht w`, `MinRedPrefix ht prev w w`,
and `WChain (prev ++ w)` with `prev ≠ []`, classify `w` from the last letter of `prev`. -/
private lemma fred1_end_classify {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {prev w : Tok C μ}
    (hp_ne : prev ≠ []) (hp_irr : FIrr ht prev) (hw_irr : FIrr ht w)
    (hmrp : MinRedPrefix ht prev w w) :
    (∃ a b d h1 h2, prev.getLast hp_ne = .c a b h1 ∧ w = [.c b d h2]) ∨
    (∃ (a x y b : C) (h1 : TameLT a y) (hm : StrictMu μ x y) (h2 : TameLT x b),
      TameLE a x ∧ TameLE y b ∧
      prev.getLast hp_ne = .c a y h1 ∧ w = [fg hm, .c x b h2]) ∨
    (∃ (a x y b : C) (h1 : TameLT a y) (hm : StrictMu μ x y) (h2 : TameLT x b),
      TameLE a x ∧ TameLE y b ∧
      (∃ p₀ : Tok C μ, prev = p₀ ++ [.c a y h1, fg hm]) ∧ w = [.c x b h2]) ∨
    (∃ (x y : C) (hm : StrictMu μ x y), prev.getLast hp_ne = fg hm ∧ w = [fc hm, fg hm]) ∨
    (∃ (x y : C) (hm : StrictMu μ x y), (∃ p₀ : Tok C μ, prev = p₀ ++ [fg hm, fc hm]) ∧ w =
      [fg hm]) := by
  have hex : ∃ q, FRed1 ht (prev ++ w) q := by
    by_contra h; exact hmrp.2.2.1 fun q hq => h ⟨q, hq⟩
  rcases hex with ⟨q, hq⟩
  suffices ∀ (p : Tok C μ) (q : Tok C μ) (hne : p ≠ []), FIrr ht p →
      (∀ u v, u ≠ [] → v ≠ [] → w = u ++ v → FIrr ht (p ++ u)) →
      FRed1 ht (p ++ w) q →
      (∃ a b d h1 h2, p.getLast hne = .c a b h1 ∧ w = [.c b d h2]) ∨
      (∃ (a x y b : C) (h1 : TameLT a y) (hm : StrictMu μ x y) (h2 : TameLT x b),
        TameLE a x ∧ TameLE y b ∧
        p.getLast hne = .c a y h1 ∧ w = [fg hm, .c x b h2]) ∨
      (∃ (a x y b : C) (h1 : TameLT a y) (hm : StrictMu μ x y) (h2 : TameLT x b),
        TameLE a x ∧ TameLE y b ∧
        (∃ p₀ : Tok C μ, p = p₀ ++ [.c a y h1, fg hm]) ∧ w = [.c x b h2]) ∨
      (∃ (x y : C) (hm : StrictMu μ x y), p.getLast hne = fg hm ∧ w = [fc hm, fg hm]) ∨
      (∃ (x y : C) (hm : StrictMu μ x y), (∃ p₀ : Tok C μ, p = p₀ ++ [fg hm, fc hm]) ∧ w =
        [fg hm]) by
    exact this prev q hp_ne hp_irr hmrp.2.2.2 hq
  intro p
  induction p with
  | nil => intro _ hne; exact (hne rfl).elim
  | cons l₀ ps ih =>
    intro q _ hpi hmin hr
    cases ps with
    | nil =>
      cases hr with
      | step _ hr' => exact (hw_irr _ hr').elim
      | r1 h1 h2 rest =>
        cases rest with
        | nil => exact Or.inl ⟨_, _, _, h1, h2, rfl, rfl⟩
        | cons r₀ rs =>
          exact (hmin [.c _ _ h2] (r₀ :: rs) (by simp) (by simp) rfl _ (.r1 h1 h2 [])).elim
      | r2 h1 hm h2 hax hyb rest =>
        cases rest with
        | nil => exact Or.inr (Or.inl ⟨_, _, _, _, h1, hm, h2, hax, hyb, rfl, rfl⟩)
        | cons r₀ rs =>
          exact (hmin [fg hm, .c _ _ h2] (r₀ :: rs) (by simp) (by simp) rfl _
            (.r2 h1 hm h2 hax hyb [])).elim
      | r3 hm rest =>
        cases rest with
        | nil => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hm, rfl, rfl⟩)))
        | cons r₀ rs =>
          exact (hmin [fc hm, fg hm] (r₀ :: rs) (by simp) (by simp) rfl _ (.r3 hm [])).elim
    | cons l₁ ps' =>
      generalize he : (l₀ :: l₁ :: ps') ++ w = pw at hr
      cases hr with
      | step _ hr' =>
        injection he with _ he'
        have hsub := ih _ (List.cons_ne_nil l₁ ps')
          (fun q' hq' => hpi (l₀ :: q') (.step l₀ hq'))
          (fun u v hu hv hw q' hq' => hmin u v hu hv hw (l₀ :: q') (.step l₀ hq')) (he' ▸ hr')
        rcases hsub with h1 | h2 | ⟨a, x, y, b, h1, hm, h2, hax, hyb, ⟨p₀, hp₀⟩, hw⟩ |
            h4 | ⟨x, y, hm, ⟨p₀, hp₀⟩, hw⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl ⟨a, x, y, b, h1, hm, h2, hax, hyb,
            ⟨l₀ :: p₀, by simp [hp₀]⟩, hw⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, y, hm, ⟨l₀ :: p₀, by simp [hp₀]⟩, hw⟩)))
      | r1 h1 h2 _ =>
        injection he with e0 he1; injection he1 with e1 _
        rw [e0, e1] at hpi; exact (hpi _ (FRed1.r1 h1 h2 ps')).elim
      | r2 h1 hm h2 hax hyb rest =>
        injection he with e0 he1; injection he1 with e1 he2
        rw [e0, e1] at hpi hmin
        cases ps' with
        | cons l₂ ps'' =>
          injection he2 with e2 _; rw [e2] at hpi
          exact (hpi _ (FRed1.r2 h1 hm h2 hax hyb ps'')).elim
        | nil =>
          change w = _ at he2
          cases rest with
          | cons r₀ rs =>
            exact (hmin [.c _ _ h2] (r₀ :: rs) (by simp) (by simp) he2 _
              (FRed1.r2 h1 hm h2 hax hyb [])).elim
          | nil =>
            exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, h1, hm, h2, hax, hyb, ⟨[], by simp [e0, e1]⟩,
              he2⟩))
      | r3 hm rest =>
        injection he with e0 he1; injection he1 with e1 he2
        rw [e0, e1] at hpi hmin
        cases ps' with
        | cons l₂ ps'' =>
          injection he2 with e2 _; rw [e2] at hpi
          exact (hpi _ (FRed1.r3 hm ps'')).elim
        | nil =>
          change w = _ at he2
          cases rest with
          | cons r₀ rs =>
            exact (hmin [fg hm] (r₀ :: rs) (by simp) (by simp) he2 _
              (FRed1.r3 hm [])).elim
          | nil =>
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, hm, ⟨[], by simp [e0, e1]⟩, he2⟩)))

private lemma fred1_append_right {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} (p₀ : Tok C μ) {p q : Tok C μ} (h : FRed1 ht p q) :
    FRed1 ht (p₀ ++ p) (p₀ ++ q) := by
  induction p₀ with
  | nil => exact h
  | cons l ps ih => exact .step l ih

private lemma firr_snoc_fg_of_end_c {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {p₀ : Tok C μ} {a x y : C} (hay : TameLT a y)
    (hm : StrictMu μ x y) (hp : FIrr ht (p₀ ++ [.c a y hay]))
    (hno_r3 : p₀ = [] ∨ a ≠ x) :
    FIrr ht (p₀ ++ [.c a y hay, fg hm]) := by
  induction p₀ with
  | nil => exact firr_cg ht hay hm
  | cons l₀ ps ih =>
    have hax_ne : a ≠ x := hno_r3.resolve_left (List.cons_ne_nil _ _)
    intro q hr
    generalize he : (l₀ :: ps) ++ [.c a y hay, fg hm] = u at hr
    cases hr with
    | step _ hr' =>
      injection he with _ he'
      exact ih (fun q' hq' => hp (l₀ :: q') (.step l₀ hq')) (Or.inr hax_ne) _ (he' ▸ hr')
    | r1 h1 h2 _ =>
      cases ps with
      | nil =>
        injection he with e0 he1; injection he1 with e1 _
        rw [e0, e1] at hp; exact hp _ (FRed1.r1 h1 h2 [])
      | cons l₁ ps' =>
        injection he with e0 he1; injection he1 with e1 _
        rw [e0, e1] at hp
        exact hp _ (by simpa [List.append_assoc] using FRed1.r1 h1 h2 (ps' ++ [FGen.c a y hay]))
    | r2 h1 hm' h2 hax hyb _ =>
      cases ps with
      | nil =>
        injection he with _ he1; injection he1 with e1 _; cases e1
      | cons l₁ ps' =>
        cases ps' with
        | nil =>
          injection he with e0 he1; injection he1 with e1 he2; injection he2 with e2 _
          rw [e0, e1, e2] at hp; exact hp _ (FRed1.r2 h1 hm' h2 hax hyb [])
        | cons l₂ ps'' =>
          injection he with e0 he1; injection he1 with e1 he2; injection he2 with e2 _
          rw [e0, e1, e2] at hp
          exact hp _ (by
            simpa [List.append_assoc] using FRed1.r2 h1 hm' h2 hax hyb (ps'' ++ [FGen.c a y hay]))
    | r3 hm' _ =>
      cases ps with
      | nil =>
        injection he with _ he1; injection he1 with e1 he2; injection he2 with e2 _
        injection e1 with ea _; injection e2 with ex _; exact hax_ne (ea.trans ex.symm)
      | cons l₁ ps' =>
        cases ps' with
        | nil =>
          injection he with _ he1; injection he1 with _ he2
          injection he2 with e2 _; cases e2
        | cons l₂ ps'' =>
          injection he with e0 he1; injection he1 with e1 he2; injection he2 with e2 _
          rw [e0, e1, e2] at hp
          exact hp _ (by simpa [List.append_assoc] using FRed1.r3 hm' (ps'' ++ [FGen.c a y hay]))

private lemma mrp_single_of_not_firr {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {prev : Tok C μ} {l : FGen C μ}
    (hni : ¬ FIrr ht (prev ++ [l])) : MinRedPrefix ht prev [l] [l] := by
  refine ⟨List.cons_ne_nil l [], ⟨[], rfl⟩, hni, fun u v hu hv huv => ?_⟩
  have h1 := congrArg List.length huv
  have := List.length_pos_of_ne_nil hu
  have := List.length_pos_of_ne_nil hv
  simp at h1; omega

private lemma mrp_end_c_c {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (p₀ : Tok C μ) {a b d : C} (h1 : TameLT a b) (h2 : TameLT b d) :
    MinRedPrefix ht (p₀ ++ [.c a b h1]) [.c b d h2] [.c b d h2] :=
  mrp_single_of_not_firr fun hi =>
    hi _ (by simpa [List.append_assoc] using fred1_append_right p₀ (.r1 h1 h2 []))

private lemma mrp_end_c_gc {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {p₀ : Tok C μ} {a x y b : C}
    (h1 : TameLT a y) (hm : StrictMu μ x y) (h2 : TameLT x b)
    (hax : TameLE a x) (hyb : TameLE y b) (hf1 : FIrr ht (p₀ ++ [.c a y h1, fg hm])) :
    MinRedPrefix ht (p₀ ++ [.c a y h1]) [fg hm, .c x b h2] [fg hm, .c x b h2] := by
  refine ⟨by simp, ⟨[], rfl⟩, fun hi => hi _
    (by simpa [List.append_assoc] using fred1_append_right p₀ (.r2 h1 hm h2 hax hyb [])),
    fun u v hu hv huv => ?_⟩
  cases u with
  | nil => exact (hu rfl).elim
  | cons u₀ us =>
    cases us with
    | cons u₁ us' =>
      cases us' <;> simp at huv
      exact (hv huv.2.2).elim
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at huv
      rcases huv with ⟨rfl, _⟩
      simpa [List.append_assoc] using hf1

private lemma mrp_cg_c {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {x y b : C} (hm : StrictMu μ x y) (hxb : TameLT x b)
    (hyb : TameLE y b) :
    MinRedPrefix ht [fc hm, fg hm] [.c x b hxb] [.c x b hxb] :=
  mrp_single_of_not_firr fun hi =>
    hi _ (.r2 (strictMu_lt hm) hm hxb (tameLE_refl x) hyb [])

private lemma mrp_gc_g {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {x y : C} (hm : StrictMu μ x y) :
    MinRedPrefix ht [fg hm, fc hm] [fg hm] [fg hm] :=
  mrp_single_of_not_firr fun hi => hi _ (.r3 hm [])

private def AnickTokShape {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (w : Tok C μ) : Prop :=
  (∃ (a b : C) (h : TameLT a b), w = [.c a b h]) ∨
  (∃ (x y : C) (hm : StrictMu μ x y), w = [fg hm]) ∨
  (∃ (x y b : C) (hm : StrictMu μ x y) (hxb : TameLT x b), TameLE y b ∧ w = [fg hm, .c x b hxb]) ∨
  (∃ (x y : C) (hm : StrictMu μ x y), w = [fc hm, fg hm])

private lemma anickTokShape_len_le {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {w : Tok C μ} (h : AnickTokShape w) : w.length ≤ 2 := by
  rcases h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    simp

private lemma anick_step_props {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {prev w : Tok C μ}
    (hsh : AnickTokShape prev) (hp : TokOk ht prev) (hw : TokOk ht w)
    (hmrp : MinRedPrefix ht prev w w) :
    AnickTokShape w ∧
      (∀ {x y : C} (hm : StrictMu μ x y), w = [fg hm] → prev = [fg hm, fc hm]) ∧
      (∀ {x y : C} (hm : StrictMu μ x y), prev = [fg hm] → w = [fc hm, fg hm]) ∧
      (∀ {x y : C} (hm : StrictMu μ x y), prev = [fc hm, fg hm] →
        ∃ b hxb, TameLE y b ∧ w = [.c x b hxb]) := by
  have hcl := fred1_end_classify hp.1 hp.2.2 hw.2.2 hmrp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hcl with ⟨a, b, d, _, h2, _, rfl⟩ |
      ⟨_, x, y, b, _, hm, h2, _, hyb, _, rfl⟩ |
      ⟨_, x, _, b, _, _, h2, _, _, _, rfl⟩ |
      ⟨x, y, hm, _, rfl⟩ | ⟨x, y, hm, _, rfl⟩
    · exact Or.inl ⟨b, d, h2, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨x, y, b, hm, h2, hyb, rfl⟩))
    · exact Or.inl ⟨x, b, h2, rfl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨x, y, hm, rfl⟩))
    · exact Or.inr (Or.inl ⟨x, y, hm, rfl⟩)
  · intro x y hm hweq
    rcases hcl with ⟨_, _, _, _, _, _, hw'⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hw'⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hw'⟩ | ⟨_, _, _, _, hw'⟩ |
      ⟨x', y', hm', ⟨p₀, hp₀⟩, hw'⟩
    · simp [hweq] at hw'
    · simp [hweq] at hw'
    · simp [hweq] at hw'
    · simp [hweq] at hw'
    · have hlen : p₀ = [] := by
        have h1 := anickTokShape_len_le hsh
        rw [hp₀] at h1; simp at h1; exact h1
      subst hlen
      rw [hweq] at hw'
      simp only [List.cons.injEq, FGen.g.injEq, and_true] at hw'
      rcases hw' with ⟨rfl, rfl⟩; exact hp₀
  · intro x y hm hpeq
    rcases hcl with ⟨_, _, _, _, _, hl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hl, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, ⟨p₀, hp₀⟩, _⟩ | ⟨x', y', hm', hl, rfl⟩ |
      ⟨_, _, _, ⟨p₀, hp₀⟩, _⟩
    · simp [hpeq] at hl
    · simp [hpeq] at hl
    · have := congrArg List.length (hpeq.symm.trans hp₀); simp at this
    · simp only [hpeq, List.getLast_singleton, FGen.g.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩; rfl
    · have := congrArg List.length (hpeq.symm.trans hp₀); simp at this
  · intro x y hm hpeq
    rcases hcl with ⟨_, _, _, _, _, hl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hl, _⟩ |
      ⟨a, x', y', b, h1, hm', h2, _, hyb, ⟨p₀, hp₀⟩, rfl⟩ | ⟨x', y', hm', hl, rfl⟩ |
      ⟨_, _, _, ⟨p₀, hp₀⟩, _⟩
    · simp [hpeq] at hl
    · simp [hpeq] at hl
    · have hp0 : p₀ = [] := by
        have := congrArg List.length (hpeq.symm.trans hp₀); simp at this; exact this
      subst hp0
      have heq := hpeq.symm.trans hp₀
      simp only [List.nil_append, List.cons.injEq, FGen.c.injEq, FGen.g.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, _⟩, _⟩
      exact ⟨b, h2, hyb, rfl⟩
    · exfalso
      simp only [hpeq, List.getLast_cons_cons, List.getLast_singleton, FGen.g.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      have hred : FRed1 ht (prev ++ [fc hm]) [fc hm] := by
        rw [hpeq]
        exact FRed1.r2 (strictMu_lt hm) hm (strictMu_lt hm) (tameLE_refl x) (tameLE_refl y) []
      exact hmrp.2.2.2 [fc hm] [fg hm] (by simp) (by simp) rfl _ hred
    · have heq := hpeq.symm.trans hp₀
      have hp0 : p₀ = [] := by have := congrArg List.length heq; simp at this; exact this
      subst hp0; simp at heq

private lemma anickTok_classify {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {ts : List (Tok C μ)}
    (hok : ∀ w ∈ ts, TokOk ht w) (han : IsAnick ht ts) :
    ∀ w ∈ ts, AnickTokShape w := by
  induction ts using List.reverseRecOn with
  | nil => exact (han.1 rfl).elim
  | append_singleton init w ih =>
    cases init using List.reverseRecOn with
    | nil =>
      intro u hu
      simp only [List.nil_append, List.mem_singleton] at hu; rw [hu]
      have h1 : w.length = 1 := han.2.1 w rfl
      cases w with
      | nil => simp at h1
      | cons l ws =>
        cases ws with
        | cons _ _ => simp at h1
        | nil =>
          cases l with
          | c a b h => exact Or.inl ⟨a, b, h, rfl⟩
          | g x y hm => exact Or.inr (Or.inl ⟨x, y, hm, rfl⟩)
    | append_singleton pre prev =>
      have hsnoc : pre ++ [prev] ++ [w] = pre ++ [prev, w] := by simp [List.append_assoc]
      rcases (isAnick_snoc_iff ht pre prev w).1 (hsnoc ▸ han) with ⟨hpre, hmrp⟩
      have hih := ih (fun u hu => hok u (List.mem_append_left [w] hu)) hpre
      have hprev_sh : AnickTokShape prev := hih prev (by simp)
      have hw_sh : AnickTokShape w :=
        (anick_step_props hprev_sh (hok prev (by simp)) (hok w (by simp)) hmrp).1
      intro u hu
      rcases List.mem_append.1 hu with hui | huw
      · exact hih u hui
      · simp only [List.mem_singleton] at huw; subst huw; exact hw_sh

private lemma anick_adj_mrp {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {ts pre suf : List (Tok C μ)} {u v : Tok C μ}
    (han : IsAnick ht ts) (heq : ts = pre ++ u :: v :: suf) :
    MinRedPrefix ht u v v := by
  have hc := List.isChain_iff_getElem.1 (heq ▸ han.2.2) pre.length (by simp)
  have h1 : (pre ++ u :: v :: suf)[pre.length]'(by simp) = u := by
    rw [List.getElem_append_right (le_rfl)]; simp
  have h2 : (pre ++ u :: v :: suf)[pre.length + 1]'(by simp) = v := by
    rw [List.getElem_append_right (by omega)]; simp
  rwa [h1, h2] at hc

private lemma isAnick_of_adj {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {ts : List (Tok C μ)} (hne : ts ≠ [])
    (hh : ∀ w ∈ ts.head?, w.length = 1)
    (hadj : ∀ k (hk : k + 1 < ts.length),
      MinRedPrefix ht (ts[k]'(by omega)) (ts[k + 1]'hk) (ts[k + 1]'hk)) :
    IsAnick ht ts :=
  ⟨hne, hh, List.isChain_iff_getElem.2 hadj⟩

private lemma pure_anick_eq_gseqList {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {x y : C} (hm : StrictMu μ x y) (s : ℕ) (hs : s % 2 = 0) :
    ∀ (ts : List (Tok C μ)), (∀ w ∈ ts, TokOk ht w) → IsAnick ht ts → IsPure hm ts →
      ts.head? = some (gseqTok hm s) → ts = gseqList hm s ts.length := by
  intro ts
  induction ts using List.reverseRecOn with
  | nil => intro _ han; exact (han.1 rfl).elim
  | append_singleton init w ih =>
    intro hok han hpure hhead
    cases init using List.reverseRecOn with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhead
      simp [gseqList, hhead]
    | append_singleton pre prev =>
      have hsnoc : pre ++ [prev] ++ [w] = pre ++ [prev, w] := by simp [List.append_assoc]
      rcases (isAnick_snoc_iff ht pre prev w).1 (hsnoc ▸ han) with ⟨hpre, hmrp⟩
      have hhead' : (pre ++ [prev]).head? = some (gseqTok hm s) := by
        cases pre <;> simpa using hhead
      have heq_pre := ih (fun u hu => hok u (List.mem_append_left [w] hu)) hpre
        (fun u hu => hpure u (List.mem_append_left [w] hu)) hhead'
      set k := (pre ++ [prev]).length
      have hk : 1 ≤ k := by simp [k]
      have hprev_eq : prev = gseqTok hm (s + (k - 1)) := by
        have hg := congrArg (fun l => l.getLast?) heq_pre
        have hl : (pre ++ [prev]).getLast? = some prev := by simp
        have hr : (gseqList hm s k).getLast? = some (gseqTok hm (s + (k - 1))) := by
          obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hk
          rw [hk', Nat.add_comm 1 k', gseqList_succ_right, show k' + 1 - 1 = k' by omega]
          simp
        rw [hl, hr] at hg; exact Option.some.inj hg
      have hprev_sh : AnickTokShape prev :=
        anickTok_classify hok han prev (by simp)
      have hsp := anick_step_props hprev_sh (hok prev (by simp)) (hok w (by simp)) hmrp
      have hw_pure := hpure w (by simp)
      have hc_eq : ∀ {a b : C} (h : TameLT a b), FGen.c a b h ∈ w → a = x ∧ b = y := by
        intro a b h hmem
        rcases hw_pure _ hmem with hc | hg
        · injection hc with ha hb; exact ⟨ha, hb⟩
        · cases hg
      have hg_eq : ∀ {a b : C} (h : StrictMu μ a b), fg h ∈ w → a = x ∧ b = y := by
        intro a b h hmem
        rcases hw_pure _ hmem with hc | hg
        · cases hc
        · injection hg with ha hb; exact ⟨ha, hb⟩
      have hw_eq : w = gseqTok hm (s + k) := by
        have hmod : (s + (k - 1)) % 4 = 0 ∨ (s + (k - 1)) % 4 = 1 ∨
            (s + (k - 1)) % 4 = 2 ∨ (s + (k - 1)) % 4 = 3 := by omega
        rcases hmod with hm0 | hm1 | hm2 | hm3
        · have hp0 : prev = [fg hm] := by simp [hprev_eq, gseqTok, hm0]
          have h1 : (s + k) % 4 = 1 := by omega
          simp [gseqTok, h1, hsp.2.2.1 hm hp0]
        · have hp1 : prev = [fc hm, fg hm] := by simp [hprev_eq, gseqTok, hm1]
          rcases hsp.2.2.2 hm hp1 with ⟨b, hxb, _, rfl⟩
          rcases hc_eq hxb (.head _) with ⟨_, rfl⟩
          have h2 : (s + k) % 4 = 2 := by omega
          simp [gseqTok, h2]
        · have hp2 : prev = [fc hm] := by simp [hprev_eq, gseqTok, hm2]
          have h3 : (s + k) % 4 = 3 := by omega
          simp only [gseqTok, h3]; dsimp
          rcases fred1_end_classify (hok prev (by simp)).1 (hok prev (by simp)).2.2
            (hok w (by simp)).2.2 hmrp with
            ⟨a, b, d, h1, h2, hl, rfl⟩ |
            ⟨_, x', y', b, _, hm', h2, _, _, _, rfl⟩ |
            ⟨_, _, _, _, _, _, _, _, _, ⟨p₀, hp₀⟩, _⟩ |
            ⟨_, _, _, hl, _⟩ | ⟨_, _, _, ⟨p₀, hp₀⟩, _⟩
          · simp only [hp2, List.getLast_singleton, FGen.c.injEq] at hl
            rcases hl with ⟨rfl, rfl⟩
            rcases hc_eq h2 (.head _) with ⟨hyx, _⟩
            exact (hm.1 hyx.symm).elim
          · rcases hg_eq hm' (.head _) with ⟨rfl, rfl⟩
            rcases hc_eq h2 (.tail _ (.head _)) with ⟨_, rfl⟩
            rfl
          · have := congrArg List.length (hp2.symm.trans hp₀); simp at this
          · simp [hp2] at hl
          · have := congrArg List.length (hp2.symm.trans hp₀); simp at this
        · have hp3 : prev = [fg hm, fc hm] := by
            simp only [hprev_eq, gseqTok]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have h0 : (s + k) % 4 = 0 := by omega
          simp only [gseqTok, h0, if_true]
          rcases fred1_end_classify (hok prev (by simp)).1 (hok prev (by simp)).2.2
            (hok w (by simp)).2.2 hmrp with
            ⟨a, b, d, h1, h2, hl, rfl⟩ |
            ⟨_, x', y', b, _, hm', h2, _, _, _, rfl⟩ |
            ⟨_, _, _, _, _, _, _, _, _, ⟨p₀, hp₀⟩, _⟩ |
            ⟨_, _, _, hl, _⟩ | ⟨x', y', hm', _, rfl⟩
          · simp only [hp3, List.getLast_cons_cons, List.getLast_singleton, FGen.c.injEq] at hl
            rcases hl with ⟨rfl, rfl⟩
            rcases hc_eq h2 (.head _) with ⟨hyx, _⟩
            exact (hm.1 hyx.symm).elim
          · rcases hg_eq hm' (.head _) with ⟨rfl, rfl⟩
            rcases hc_eq h2 (.tail _ (.head _)) with ⟨_, rfl⟩
            exact (hmrp.2.2.2 [fg hm] [fc hm] (by simp) (by simp) rfl _
              (by rw [hp3]; exact .r3 hm [])).elim
          · have heq := hp3.symm.trans hp₀
            have hp0 : p₀ = [] := by have := congrArg List.length heq; simp at this; exact this
            subst hp0; simp at heq
          · simp [hp3] at hl
          · rcases hg_eq hm' (.head _) with ⟨rfl, rfl⟩; rfl
      have hlen : (pre ++ [prev] ++ [w]).length = k + 1 := by simp [k]
      rw [hlen, gseqList_succ_right, ← heq_pre, hw_eq]

private lemma pure_anick_isSpecial {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {x y : C} (hm : StrictMu μ x y) {ts : List (Tok C μ)}
    (hv : SigValid ht ts) (han : IsAnick ht ts) (hp : IsPure hm ts) :
    IsSpecial ts := by
  cases hts : ts with
  | nil => exact (hv.1 hts).elim
  | cons w₀ ws =>
    have h1 : w₀.length = 1 := han.2.1 w₀ (by simp [hts])
    have hl : w₀ = [fg hm] ∨ w₀ = [fc hm] := by
      cases w₀ with
      | nil => simp at h1
      | cons l ls =>
        cases ls with
        | cons _ _ => simp at h1
        | nil =>
          rcases hp [l] (hts ▸ .head _) l (.head _) with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
    rw [← hts]
    rcases hl with hw0 | hw0
    · have heq := pure_anick_eq_gseqList hm 0 rfl ts hv.2.1 han hp
        (by simp [hts, hw0, gseqTok])
      set n := ts.length
      have hn : 1 ≤ n := by simp [n, hts]
      by_cases hodd : n % 2 = 1
      · have hlen : n = 2 * (n / 2) + 1 := by omega
        have hsp' := SpecialRel.spB hm (n / 2)
        rw [← hlen, ← heq] at hsp'
        exact Or.inl ⟨_, _, hsp'⟩
      · have hlen : n = 2 * (n / 2 - 1) + 2 := by omega
        have heq' : ts = gseqList hm 0 (2 * (n / 2 - 1) + 2) ++
            cseqList hm (2 * (n / 2 - 1) + 2) 0 := by
          rw [heq, hlen]; simp [cseqList, gseqList]
        exact Or.inl ⟨_, 2 * (n / 2 - 1) + 2,
          by rw [heq']; exact SpecialRel.spC hm (n / 2 - 1) 0⟩
    · have heq := pure_anick_eq_gseqList hm 2 rfl ts hv.2.1 han hp
        (by simp [hts, hw0, gseqTok])
      have hlen : ts.length = ws.length + 1 := by simp [hts]
      rw [hlen, gseqList_succ_left] at heq
      have hws : 1 ≤ ws.length := by
        cases ws with
        | nil =>
          rcases hv.2.2.2 with ⟨u, hu, hug⟩
          rw [hts, hw0, List.mem_singleton] at hu; subst hu
          simp [tokHasG, FGen.isG] at hug
        | cons _ _ => simp
      have hsp' := SpecialRel.spA hm ws.length hws
      have heq' : ts = [fc hm] :: cseqList hm 0 ws.length := by
        rw [heq]; simp [gseqTok, cseqList]
      rw [← heq'] at hsp'
      exact Or.inr ⟨_, _, hsp'⟩

private lemma isSpecial_isPure {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ts : List (Tok C μ)} (h : IsSpecial ts) :
    ∃ (x y : C) (hm : StrictMu μ x y), IsPure hm ts := by
  have hsp : ∀ {x y : C} (hm : StrictMu μ x y) (j : ℕ), IsPure hm (splitPair hm j) := by
    intro x y hm j w hw l hl
    unfold splitPair at hw; split_ifs at hw <;> simp at hw
    all_goals rcases hw with rfl | rfl <;> simp at hl <;> subst hl <;> simp
  have happ : ∀ {x y : C} {hm : StrictMu μ x y} {a b : List (Tok C μ)},
      IsPure hm a → IsPure hm b → IsPure hm (a ++ b) := fun ha hb w hw => by
    rcases List.mem_append.1 hw with h1 | h2
    · exact ha w h1
    · exact hb w h2
  rcases h with ⟨_, _, hs⟩ | ⟨_, _, hu⟩
  · cases hs with
    | spA hm d _ => exact ⟨_, _, hm, gseqList_pure hm 3 d⟩
    | spB hm j => exact ⟨_, _, hm, gseqList_pure hm 0 _⟩
    | spC hm j m =>
      exact ⟨_, _, hm, happ (gseqList_pure hm 0 _) (gseqList_pure hm _ m)⟩
  · cases hu with
    | spA hm d _ =>
      refine ⟨_, _, hm, fun w hw => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hwr
      · intro l hl; simp at hl; exact Or.inl hl
      · exact gseqList_pure hm 3 d w hwr
    | spB hm j =>
      exact ⟨_, _, hm, happ (gseqList_pure hm 0 _) (hsp hm j)⟩
    | spC hm j m =>
      exact ⟨_, _, hm, happ (happ (gseqList_pure hm 0 _) (hsp hm j)) (gseqList_pure hm _ _)⟩

private lemma not_isSpecial_of_not_pure {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x y : C} (hm : StrictMu μ x y) {ts : List (Tok C μ)}
    (hg : ∃ w ∈ ts, fg hm ∈ w)
    (hbad : ∃ w ∈ ts, ∃ l ∈ w, l ≠ fc hm ∧ l ≠ fg hm) :
    ¬ IsSpecial ts := by
  intro hsp
  rcases isSpecial_isPure hsp with ⟨x', y', hm', hp⟩
  rcases hg with ⟨wg, hwg, hfg⟩
  have hxy : x = x' ∧ y = y' := by
    rcases hp wg hwg (fg hm) hfg with hc | hge
    · cases hc
    · injection hge with hx hy; exact ⟨hx, hy⟩
  rcases hxy with ⟨rfl, rfl⟩
  rcases hbad with ⟨wb, hwb, l, hl, h1, h2⟩
  rcases hp wb hwb l hl with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl

/-! #### Unique last-`g`-token decomposition and `AnickRel` -/

private lemma exists_lastGSplit {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} :
    ∀ (ts : List (Tok C μ)), HasGToks ts →
      ∃ pre tok suf, ts = pre ++ tok :: suf ∧ tokHasG tok = true ∧ NoGToks suf
  | [], ⟨_, h, _⟩ => by cases h
  | w :: ws, h => by
      by_cases hws : HasGToks ws
      · rcases exists_lastGSplit ws hws with ⟨pre, tok, suf, rfl, htok, hsuf⟩
        exact ⟨w :: pre, tok, suf, rfl, htok, hsuf⟩
      · have hno : NoGToks ws := fun u hu => by
          cases hug : tokHasG u with
          | false => rfl
          | true => exact (hws ⟨u, hu, hug⟩).elim
        have hw : tokHasG w = true := by
          rcases h with ⟨u, hu, hug⟩
          rcases List.mem_cons.1 hu with rfl | hur
          · exact hug
          · rw [hno u hur] at hug; cases hug
        exact ⟨[], w, ws, rfl, hw, hno⟩

private lemma lastGSplit_unique {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {pre₁ pre₂ suf₁ suf₂ : List (Tok C μ)} {tok₁ tok₂ : Tok C μ}
    (h1 : tokHasG tok₁ = true) (hs1 : NoGToks suf₁)
    (h2 : tokHasG tok₂ = true) (hs2 : NoGToks suf₂)
    (heq : pre₁ ++ tok₁ :: suf₁ = pre₂ ++ tok₂ :: suf₂) :
    pre₁ = pre₂ ∧ tok₁ = tok₂ ∧ suf₁ = suf₂ := by
  have hnot_lt : ∀ {p₁ p₂ s₁ s₂ : List (Tok C μ)} {t₁ t₂ : Tok C μ},
      NoGToks s₁ → tokHasG t₂ = true →
      p₁ ++ t₁ :: s₁ = p₂ ++ t₂ :: s₂ → ¬ (p₁.length < p₂.length) := by
    intro p₁ p₂ s₁ s₂ t₁ t₂ hns ht2 he hlt
    have hget := congrArg (fun l => l[p₂.length]?) he
    rw [List.getElem?_append_right (by omega),
      show p₂.length - p₁.length = (p₂.length - p₁.length - 1) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero] at hget
    have hmem : t₂ ∈ s₁ := List.mem_of_getElem? hget
    rw [hns t₂ hmem] at ht2; cases ht2
  have hlen : pre₁.length = pre₂.length :=
    Nat.le_antisymm (Nat.not_lt.1 (hnot_lt hs2 h1 heq.symm))
      (Nat.not_lt.1 (hnot_lt hs1 h2 heq))
  rcases List.append_inj heq hlen with ⟨rfl, hcons⟩
  injection hcons with htok hsuf
  exact ⟨rfl, htok, hsuf⟩

/-- Pairing on non-special Anick simplices, flipping the unique last `g`-containing token. -/
private inductive AnickRel {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) : List (Tok C μ) → List (Tok C μ) → ℕ → Prop where
  | gcSplit (pre suf : List (Tok C μ)) {x y b : C}
      (hm : StrictMu μ x y) (hxb : TameLT x b) (hyb : TameLT y b)
      (hsuf : NoGToks suf) (han : IsAnick ht (pre ++ [fg hm, .c x b hxb] :: suf)) :
      AnickRel ht (pre ++ [fg hm, .c x b hxb] :: suf)
        (pre ++ [fg hm, fc hm] :: [.c y b hyb] :: suf) (pre.length + 1)
  | gcAppG (pre : List (Tok C μ)) {x y : C} (hm : StrictMu μ x y)
      (han : IsAnick ht (pre ++ [[fg hm, fc hm]]))
      (hnsp : ¬ IsSpecial (pre ++ [[fg hm, fc hm]])) :
      AnickRel ht (pre ++ [[fg hm, fc hm]])
        (pre ++ [[fg hm, fc hm], [fg hm]]) (pre.length + 2)
  | cgAppC (pre : List (Tok C μ)) {x y : C} (hm : StrictMu μ x y)
      (han : IsAnick ht (pre ++ [[fc hm, fg hm]]))
      (hnsp : ¬ IsSpecial (pre ++ [[fc hm, fg hm]])) :
      AnickRel ht (pre ++ [[fc hm, fg hm]])
        (pre ++ [[fc hm, fg hm], [fc hm]]) (pre.length + 2)
  | cgSplit (pre suf : List (Tok C μ)) {x y b : C}
      (hm : StrictMu μ x y) (hxb : TameLT x b) (hyb : TameLT y b)
      (hsuf : NoGToks suf)
      (han : IsAnick ht (pre ++ [fc hm, fg hm] :: [.c x b hxb] :: suf)) :
      AnickRel ht (pre ++ [fc hm, fg hm] :: [.c x b hxb] :: suf)
        (pre ++ [fc hm, fg hm] :: [fc hm] :: [.c y b hyb] :: suf) (pre.length + 2)

private lemma anick_gc_swap {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {pre suf : List (Tok C μ)} {x y b₁ b₂ : C}
    (hm : StrictMu μ x y) (hxb₁ : TameLT x b₁) (hxb₂ : TameLT x b₂)
    (hyb₂ : TameLE y b₂)
    (hok : ∀ w ∈ pre ++ [fg hm, .c x b₁ hxb₁] :: suf, TokOk ht w)
    (_hsuf : NoGToks suf)
    (hsuf_hd : ∀ w ∈ suf.head?, ∃ d hbd, w = [.c b₂ d hbd])
    (han : IsAnick ht (pre ++ [fg hm, .c x b₁ hxb₁] :: suf)) :
    IsAnick ht (pre ++ [fg hm, .c x b₂ hxb₂] :: suf) := by
  have hpre_ne : pre ≠ [] := by
    intro h; subst h
    have := han.2.1 _ rfl; simp at this
  refine isAnick_of_adj (by simp) (fun w hw => ?_) (fun k hk => ?_)
  · cases pre with
    | nil => exact (hpre_ne rfl).elim
    | cons p₀ _ => exact han.2.1 w (by simpa using hw)
  · set ts₁ := pre ++ [fg hm, .c x b₁ hxb₁] :: suf
    set ts₂ := pre ++ [fg hm, .c x b₂ hxb₂] :: suf
    have hlen : ts₂.length = pre.length + 1 + suf.length := by simp [ts₂]; omega
    by_cases hk1 : k + 1 < pre.length
    · have h1 : ts₂[k]'(by omega) = ts₁[k]'(by simp [ts₁]; omega) := by
        simp only [ts₁, ts₂]
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      have h2 : ts₂[k + 1]'hk = ts₁[k + 1]'(by simp [ts₁]; omega) := by
        simp only [ts₁, ts₂]
        rw [List.getElem_append_left hk1, List.getElem_append_left hk1]
      rw [h1, h2]
      exact List.isChain_iff_getElem.1 han.2.2 k (by simp [ts₁]; omega)
    · by_cases hk2 : k + 1 = pre.length
      · have hu : ts₂[k]'(by omega) = pre[k]'(by omega) :=
          List.getElem_append_left (by omega)
        have hv : ts₂[k + 1]'hk = [fg hm, .c x b₂ hxb₂] := by
          simp only [ts₂, hk2]; rw [List.getElem_append_right le_rfl]; simp
        have hmrp₁ : MinRedPrefix ht (pre[k]'(by omega))
            [fg hm, .c x b₁ hxb₁] [fg hm, .c x b₁ hxb₁] := by
          have := List.isChain_iff_getElem.1 han.2.2 k (by simp [ts₁]; omega)
          have hu₁ : ts₁[k]'(by simp [ts₁]; omega) = pre[k]'(by omega) :=
            List.getElem_append_left (by omega)
          have hv₁ : ts₁[k + 1]'(by simp [ts₁]; omega) = [fg hm, .c x b₁ hxb₁] := by
            simp only [ts₁, hk2]; rw [List.getElem_append_right le_rfl]; simp
          rwa [hu₁, hv₁] at this
        have hok_p : TokOk ht (pre[k]'(by omega)) :=
          hok _ (List.mem_append_left _ (List.getElem_mem _))
        rcases fred1_end_classify hok_p.1 hok_p.2.2 (firr_gc ht hm hxb₁) hmrp₁ with
          ⟨_, _, _, _, _, _, hw⟩ | ⟨a, x', y', _, h1, hm', _, hax, _, hl, hw⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, hw⟩ | ⟨_, _, _, _, hw⟩ | ⟨_, _, _, _, hw⟩
        · simp at hw
        · simp only [List.cons.injEq, FGen.g.injEq, FGen.c.injEq] at hw
          rcases hw with ⟨⟨rfl, rfl⟩, _, _⟩
          have hsnoc : pre[k]'(by omega) = (pre[k]'(by omega)).dropLast ++ [.c a y h1] := by
            rw [← hl]; exact (List.dropLast_append_getLast hok_p.1).symm
          rw [hu, hv, hsnoc]
          have hf0 := hmrp₁.2.2.2 [fg hm] [.c x b₁ hxb₁] (by simp) (by simp) rfl
          rw [hsnoc, List.append_assoc] at hf0
          exact mrp_end_c_gc h1 hm hxb₂ hax hyb₂ hf0
        · simp at hw
        · simp at hw
        · simp at hw
      · by_cases hk3 : k = pre.length
        · subst hk3
          have hu : ts₂[pre.length]'(by omega) = [fg hm, .c x b₂ hxb₂] := by
            simp only [ts₂]; rw [List.getElem_append_right le_rfl]; simp
          rcases List.exists_cons_of_ne_nil (l :=
            suf) (fun hn => by simp [ts₂, hn] at hk) with ⟨s₀, ss, hs⟩
          have hv : ts₂[pre.length + 1]'hk = s₀ := by
            simp only [ts₂, hs]; rw [List.getElem_append_right (by omega)]; simp
          rcases hsuf_hd s₀ (by simp [hs]) with ⟨d, hbd, rfl⟩
          rw [hu, hv]
          exact mrp_end_c_c ht [fg hm] hxb₂ hbd
        · have h1 : ts₂[k]'(by omega) = ts₁[k]'(by simp [ts₁]; omega) := by
            simp only [ts₁, ts₂]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            rw [getElem_cons_of_add1 _ _ _ (k - pre.length - 1) (by omega),
              getElem_cons_of_add1 _ _ _ (k - pre.length - 1) (by omega)]
          have h2 : ts₂[k + 1]'hk = ts₁[k + 1]'(by simp [ts₁]; omega) := by
            simp only [ts₁, ts₂]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              getElem_cons_of_add1 _ _ _ (k - pre.length) (by omega),
              getElem_cons_of_add1 _ _ _ (k - pre.length) (by omega)]
          rw [h1, h2]
          exact List.isChain_iff_getElem.1 han.2.2 k (by simp [ts₁]; omega)

private lemma nogtoks_head_c {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {ts pre suf : List (Tok C μ)} {tok : Tok C μ} {b : C}
    (hv : SigValid ht ts) (han : IsAnick ht ts) (heq : ts = pre ++ tok :: suf)
    (htgt : tokTgt tok = some b) (hsuf : NoGToks suf) :
    ∀ w ∈ suf.head?, ∃ d hbd, w = [.c b d hbd] := by
  intro w hw
  cases hs : suf with
  | nil => simp [hs] at hw
  | cons s₀ ss =>
    rw [hs] at hw; injection hw with hw'; subst hw'
    have hsh := anickTok_classify hv.2.1 han s₀ (by simp [heq, hs])
    have hng : tokHasG s₀ = false := hsuf s₀ (by simp [hs])
    rcases hsh with ⟨a, d, had, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, rfl⟩
    · have htc : TChain (tok :: [.c a d had] :: ss) :=
        (tchain_append_iff pre _).1 (by have h0 := hv.2.2.1; rwa [heq, hs] at h0) |>.2.1
      have hlink : tokTgt tok = tokSrc [.c a d had] := tchain_rel htc
      rw [htgt] at hlink
      simp only [tokSrc, List.head?_cons, Option.map_some, FGen.src, Option.some.injEq] at hlink
      rcases hlink with rfl; exact ⟨d, had, rfl⟩
    · simp [tokHasG, FGen.isG] at hng
    · simp [tokHasG, FGen.isG] at hng
    · simp [tokHasG, FGen.isG] at hng

private lemma anickRel_valid {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {s u : List (Tok C μ)} {fi : ℕ} (h : AnickRel ht s u fi) :
    (SigValid ht s ↔ SigValid ht u) ∧
      (SigValid ht s → IsAnick ht s ∧ IsAnick ht u ∧ ¬ IsSpecial s ∧ ¬ IsSpecial u ∧
        totalLen u = totalLen s + 1) := by
  have hok_c : ∀ {a b : C} (hab : TameLT a b), TokOk (μ := μ) ht [.c a b hab] :=
    fun hab => ⟨by simp, List.isChain_singleton _, firr_single ht _⟩
  have hok_g : ∀ {x y : C} (hm : StrictMu μ x y), TokOk ht [fg hm] :=
    fun hm => ⟨by simp, List.isChain_singleton _, firr_single ht _⟩
  have hok_gc : ∀ {x y b : C} (hm : StrictMu μ x y) (hxb : TameLT x b),
      TokOk ht [fg hm, .c x b hxb] :=
    fun hm hxb => ⟨by simp, List.IsChain.cons_cons rfl (List.isChain_singleton _),
      firr_gc ht hm hxb⟩
  have hok_cg : ∀ {x y : C} (hm : StrictMu μ x y), TokOk ht [fc hm, fg hm] :=
    fun hm => ⟨by simp, List.IsChain.cons_cons rfl (List.isChain_singleton _),
      firr_cg ht (strictMu_lt hm) hm⟩
  have hiff : SigValid ht s ↔ SigValid ht u := by
    cases h with
    | @gcSplit pre suf x y b hm hxb hyb _ _ =>
      constructor <;> intro ⟨_, hok, htc, _⟩
      · rcases (tchain_append_iff pre _).1 htc with ⟨htp, hts, hlk⟩
        have hts' : TChain ([fg hm, fc hm] :: [.c y b hyb] :: suf) := by
          refine List.IsChain.cons_cons rfl ?_
          cases suf with
          | nil => exact List.isChain_singleton _
          | cons s₀ ss =>
            have hr : tokTgt [fg hm, .c x b hxb] = tokSrc s₀ := tchain_rel hts
            exact List.IsChain.cons_cons hr (List.IsChain.tail hts)
        refine ⟨by simp, fun w hw => ?_, (tchain_append_iff pre _).2 ⟨htp, hts', fun u hu v hv => by
          simp at hv; subst hv; exact hlk u hu [fg hm, .c x b hxb] (by simp)⟩,
          ⟨[fg hm, fc hm], by simp, by simp [tokHasG, FGen.isG]⟩⟩
        simp only [List.mem_append, List.mem_cons] at hw
        rcases hw with hp | rfl | rfl | hs
        · exact hok w (by simp [hp])
        · exact hok_gc hm (strictMu_lt hm)
        · exact hok_c hyb
        · exact hok w (by simp [hs])
      · rcases (tchain_append_iff pre _).1 htc with ⟨htp, hts, hlk⟩
        have hts' : TChain ([fg hm, .c x b hxb] :: suf) := by
          cases suf with
          | nil => exact List.isChain_singleton _
          | cons s₀ ss =>
            have htl := List.IsChain.tail hts
            have hr : tokTgt [.c y b hyb] = tokSrc s₀ := tchain_rel htl
            exact List.IsChain.cons_cons hr (List.IsChain.tail htl)
        refine ⟨by simp, fun w hw => ?_, (tchain_append_iff pre _).2 ⟨htp, hts', fun u hu v hv => by
          simp at hv; subst hv; exact hlk u hu [fg hm, fc hm] (by simp)⟩,
          ⟨[fg hm, .c x b hxb], by simp, by simp [tokHasG, FGen.isG]⟩⟩
        simp only [List.mem_append, List.mem_cons] at hw
        rcases hw with hp | rfl | hs
        · exact hok w (by simp [hp])
        · exact hok_gc hm hxb
        · exact hok w (by simp [hs])
    | gcAppG pre hm _ _ =>
      constructor <;> intro ⟨_, hok, htc, _⟩
      · rcases (tchain_append_iff pre _).1 htc with ⟨htp, _, hlk⟩
        refine ⟨by simp, fun w hw => ?_, (tchain_append_iff pre _).2
          ⟨htp, List.IsChain.cons_cons rfl (List.isChain_singleton _), fun a ha b hb =>
            hlk a ha _ (by simp at hb; simp [hb])⟩,
          ⟨[fg hm], by simp, by simp [tokHasG, FGen.isG]⟩⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with hp | rfl | rfl
        · exact hok w (by simp [hp])
        · exact hok_gc hm (strictMu_lt hm)
        · exact hok_g hm
      · rcases (tchain_append_iff pre _).1 htc with ⟨htp, _, hlk⟩
        refine ⟨by simp, fun w hw => hok w (by simp at hw ⊢; tauto),
          (tchain_append_iff pre _).2 ⟨htp, List.isChain_singleton _, fun a ha b hb =>
            hlk a ha _ (by simp at hb; simp [hb])⟩,
          ⟨[fg hm, fc hm], by simp, by simp [tokHasG, FGen.isG]⟩⟩
    | cgAppC pre hm _ _ =>
      constructor <;> intro ⟨_, hok, htc, _⟩
      · rcases (tchain_append_iff pre _).1 htc with ⟨htp, _, hlk⟩
        refine ⟨by simp, fun w hw => ?_, (tchain_append_iff pre _).2
          ⟨htp, List.IsChain.cons_cons rfl (List.isChain_singleton _), fun a ha b hb =>
            hlk a ha _ (by simp at hb; simp [hb])⟩,
          ⟨[fc hm, fg hm], by simp, by simp [tokHasG, FGen.isG]⟩⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with hp | rfl | rfl
        · exact hok w (by simp [hp])
        · exact hok_cg hm
        · exact hok_c (strictMu_lt hm)
      · rcases (tchain_append_iff pre _).1 htc with ⟨htp, _, hlk⟩
        refine ⟨by simp, fun w hw => hok w (by simp at hw ⊢; tauto),
          (tchain_append_iff pre _).2 ⟨htp, List.isChain_singleton _, fun a ha b hb =>
            hlk a ha _ (by simp at hb; simp [hb])⟩,
          ⟨[fc hm, fg hm], by simp, by simp [tokHasG, FGen.isG]⟩⟩
    | @cgSplit pre suf x y b hm hxb hyb _ _ =>
      constructor <;> intro ⟨_, hok, htc, _⟩
      · rcases (tchain_append_iff pre _).1 htc with ⟨htp, hts, hlk⟩
        have hts' : TChain ([fc hm, fg hm] :: [fc hm] :: [.c y b hyb] :: suf) := by
          refine List.IsChain.cons_cons rfl (List.IsChain.cons_cons rfl ?_)
          cases suf with
          | nil => exact List.isChain_singleton _
          | cons s₀ ss =>
            have htl := List.IsChain.tail hts
            have hr : tokTgt [.c x b hxb] = tokSrc s₀ := tchain_rel htl
            exact List.IsChain.cons_cons hr (List.IsChain.tail htl)
        refine ⟨by simp, fun w hw => ?_, (tchain_append_iff pre _).2 ⟨htp, hts', fun a ha b hb =>
          hlk a ha _ (by simp at hb; simp [hb])⟩,
          ⟨[fc hm, fg hm], by simp, by simp [tokHasG, FGen.isG]⟩⟩
        simp only [List.mem_append, List.mem_cons] at hw
        rcases hw with hp | rfl | rfl | rfl | hs
        · exact hok w (by simp [hp])
        · exact hok_cg hm
        · exact hok_c (strictMu_lt hm)
        · exact hok_c hyb
        · exact hok w (by simp [hs])
      · rcases (tchain_append_iff pre _).1 htc with ⟨htp, hts, hlk⟩
        have hts' : TChain ([fc hm, fg hm] :: [.c x b hxb] :: suf) := by
          refine List.IsChain.cons_cons rfl ?_
          cases suf with
          | nil => exact List.isChain_singleton _
          | cons s₀ ss =>
            have htl := List.IsChain.tail (List.IsChain.tail hts)
            have hr : tokTgt [.c y b hyb] = tokSrc s₀ := tchain_rel htl
            exact List.IsChain.cons_cons hr (List.IsChain.tail htl)
        refine ⟨by simp, fun w hw => ?_, (tchain_append_iff pre _).2 ⟨htp, hts', fun a ha b hb =>
          hlk a ha _ (by simp at hb; simp [hb])⟩,
          ⟨[fc hm, fg hm], by simp, by simp [tokHasG, FGen.isG]⟩⟩
        simp only [List.mem_append, List.mem_cons] at hw
        rcases hw with hp | rfl | rfl | hs
        · exact hok w (by simp [hp])
        · exact hok_cg hm
        · exact hok_c hxb
        · exact hok w (by simp [hs])
  refine ⟨hiff, fun hvs => ?_⟩
  have hvu := hiff.1 hvs
  cases h with
  | @gcSplit pre suf x y b hm hxb hyb hsuf han =>
    have hhd := nogtoks_head_c hvs han rfl (b := b) rfl hsuf
    have han_pre : IsAnick ht (pre ++ [[fg hm, .c x b hxb]]) := by
      have : pre ++ [fg hm, .c x b hxb] :: suf = (pre ++ [[fg hm, .c x b hxb]]) ++ suf := by
        simp [List.append_assoc]
      exact isAnick_prefix ht (this ▸ han) (by simp)
    have han0 : IsAnick ht (pre ++ [[fg hm, fc hm]]) :=
      anick_gc_swap hm hxb (strictMu_lt hm) (tameLE_refl y)
        (fun w hw => hvs.2.1 w (by simp at hw ⊢; tauto))
        (fun _ h => by cases h) (fun _ h => by simp at h) han_pre
    have han_u : IsAnick ht (pre ++ [fg hm, fc hm] :: [.c y b hyb] :: suf) := by
      refine isAnick_of_adj (by simp) (fun w hw => ?_) (fun k hk => ?_)
      · cases pre with
 | nil => simp at hw; subst hw; have := han.2.1 _ rfl; simp at this
 | cons p₀ _ => exact han.2.1 w (by simpa using hw)
      · set uu := pre ++ [fg hm, fc hm] :: [.c y b hyb] :: suf
        by_cases hk1 : k < pre.length
        · have h1 : uu[k]'(by omega) = (pre ++ [[fg hm, fc hm]])[k]'(by simp; omega) := by
            simp only [uu]
            rw [List.getElem_append_left hk1, List.getElem_append_left hk1]
          have h2 : uu[k + 1]'hk = (pre ++ [[fg hm, fc hm]])[k + 1]'(by simp; omega) := by
            by_cases hk1' : k + 1 < pre.length
            · simp only [uu]
              rw [List.getElem_append_left hk1', List.getElem_append_left hk1']
            · have he : k + 1 = pre.length := by omega
              simp only [uu, he]
              rw [List.getElem_append_right le_rfl, List.getElem_append_right le_rfl]; simp
          rw [h1, h2]; exact List.isChain_iff_getElem.1 han0.2.2 k (by simp; omega)
        · by_cases hk2 : k = pre.length
          · subst hk2
            have h1 : uu[pre.length]'(by omega) = [fg hm, fc hm] := by
              simp only [uu]; rw [List.getElem_append_right le_rfl]; simp
            have h2 : uu[pre.length + 1]'hk = [.c y b hyb] := by
              simp only [uu]; rw [List.getElem_append_right (by omega)]; simp
            rw [h1, h2]; exact mrp_end_c_c ht [fg hm] (strictMu_lt hm) hyb
          · by_cases hk3 : k = pre.length + 1
            · subst hk3
              have h1 : uu[pre.length + 1]'(by omega) = [.c y b hyb] := by
                simp only [uu]; rw [List.getElem_append_right (by omega)]; simp
              rcases List.exists_cons_of_ne_nil (l :=
                suf) (fun hn => by simp [uu, hn] at hk) with ⟨s₀, ss, hs⟩
              have h2 : uu[pre.length + 1 + 1]'hk = s₀ := by
                simp only [uu, hs]; rw [List.getElem_append_right (by omega)]
                exact getElem_cons_of_add2 _ _ (s₀ :: ss) _ 0 (by omega)
              rcases hhd s₀ (by simp [hs]) with ⟨d, hbd, rfl⟩
              rw [h1, h2]; exact mrp_end_c_c ht [] hyb hbd
            · set ss := pre ++ [fg hm, .c x b hxb] :: suf
              have h1 : uu[k]'(by omega) = ss[k - 1]'(by simp [ss, uu] at hk ⊢; omega) := by
                simp only [uu, ss]
                rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                rw [getElem_cons_of_add2 _ _ _ _ (k - pre.length - 2) (by omega),
                  getElem_cons_of_add1 _ _ _ (k - pre.length - 2) (by omega)]
              have h2 : uu[k + 1]'hk = ss[k]'(by simp [ss, uu] at hk ⊢; omega) := by
                simp only [uu, ss]
                rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                rw [getElem_cons_of_add2 _ _ _ _ (k - pre.length - 1) (by omega),
                  getElem_cons_of_add1 _ _ _ (k - pre.length - 1) (by omega)]
              rw [h1, h2]
              have := List.isChain_iff_getElem.1 han.2.2 (k - 1) (by simp [ss, uu] at hk ⊢; omega)
              simpa [show k - 1 + 1 = k by omega] using this
    have hns : ¬ IsSpecial (pre ++ [fg hm, .c x b hxb] :: suf) :=
      not_isSpecial_of_not_pure hm ⟨_, List.mem_append_right _ (.head _), by simp⟩
        ⟨[fg hm, .c x b hxb], by simp, .c x b hxb, by simp, fun he => by
            injection he with _ hby; exact hyb.1 hby.symm,
          by intro he; cases he⟩
    have hnu : ¬ IsSpecial (pre ++ [fg hm, fc hm] :: [.c y b hyb] :: suf) :=
      not_isSpecial_of_not_pure hm ⟨_, List.mem_append_right _ (.head _), by simp⟩
        ⟨[.c y b hyb], by simp, .c y b hyb, by simp, fun he => by
            injection he with hyx _; exact hm.1 hyx.symm,
          by intro he; cases he⟩
    refine ⟨han, han_u, hns, hnu, ?_⟩
    simp only [totalLen_append, totalLen_cons, List.length_cons, List.length_nil]; omega
  | gcAppG pre hm han hnsp =>
    have han_u : IsAnick ht (pre ++ [[fg hm, fc hm], [fg hm]]) :=
      (isAnick_snoc_iff ht pre [fg hm, fc hm] [fg hm]).2 ⟨han, mrp_gc_g ht hm⟩
    have hnu : ¬ IsSpecial (pre ++ [[fg hm, fc hm], [fg hm]]) := fun hsp => by
      rcases isSpecial_isPure hsp with ⟨_, _, hm', hp⟩
      exact hnsp (pure_anick_isSpecial hm' hvs han (fun w hw => hp w (by simp at hw ⊢; tauto)))
    refine ⟨han, han_u, hnsp, hnu, ?_⟩
    simp [totalLen_append, totalLen_cons, totalLen_nil]
  | cgAppC pre hm han hnsp =>
    have han_u : IsAnick ht (pre ++ [[fc hm, fg hm], [fc hm]]) :=
      (isAnick_snoc_iff ht pre [fc hm, fg hm] [fc hm]).2
        ⟨han, mrp_cg_c ht hm (strictMu_lt hm) (tameLE_refl _)⟩
    have hnu : ¬ IsSpecial (pre ++ [[fc hm, fg hm], [fc hm]]) := fun hsp => by
      rcases isSpecial_isPure hsp with ⟨_, _, hm', hp⟩
      exact hnsp (pure_anick_isSpecial hm' hvs han (fun w hw => hp w (by simp at hw ⊢; tauto)))
    refine ⟨han, han_u, hnsp, hnu, ?_⟩
    simp [totalLen_append, totalLen_cons, totalLen_nil]
  | @cgSplit pre suf x y b hm hxb hyb hsuf han =>
    have hhd := nogtoks_head_c hvs han (pre := pre ++ [[fc hm, fg hm]]) (tok := [.c x b hxb])
      (by simp [List.append_assoc]) (b := b) rfl hsuf
    have han_pre : IsAnick ht (pre ++ [[fc hm, fg hm]]) := by
      have : pre ++ [fc hm, fg hm] :: [.c x b hxb] :: suf =
          (pre ++ [[fc hm, fg hm]]) ++ ([.c x b hxb] :: suf) := by simp [List.append_assoc]
      exact isAnick_prefix ht (this ▸ han) (by simp)
    have han1 : IsAnick ht ((pre ++ [[fc hm, fg hm]]) ++ [[fc hm]]) := by
      rw [show (pre ++ [[fc hm, fg hm]]) ++ [[fc hm]] = pre ++ [[fc hm, fg hm], [fc hm]] by simp]
      exact (isAnick_snoc_iff ht pre [fc hm, fg hm] [fc hm]).2
        ⟨han_pre, mrp_cg_c ht hm (strictMu_lt hm) (tameLE_refl _)⟩
    have han_u : IsAnick ht (pre ++ [fc hm, fg hm] :: [fc hm] :: [.c y b hyb] :: suf) := by
      refine isAnick_of_adj (by simp) (fun w hw => ?_) (fun k hk => ?_)
      · cases pre with
 | nil => simp at hw; subst hw; have := han.2.1 _ rfl; simp at this
 | cons p₀ _ => exact han.2.1 w (by simpa using hw)
      · set uu := pre ++ [fc hm, fg hm] :: [fc hm] :: [.c y b hyb] :: suf
        by_cases hk1 : k ≤ pre.length
        · have h1 : uu[k]'(by omega) =
              ((pre ++ [[fc hm, fg hm]]) ++ [[fc hm]])[k]'(by simp; omega) := by
            simp only [uu, List.append_assoc, List.singleton_append]
            by_cases hlt : k < pre.length
            · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
            · have he : k = pre.length := by omega
              subst he; rw [List.getElem_append_right le_rfl, List.getElem_append_right le_rfl]
              simp
          have h2 : uu[k + 1]'hk =
              ((pre ++ [[fc hm, fg hm]]) ++ [[fc hm]])[k + 1]'(by simp; omega) := by
            simp only [uu, List.append_assoc, List.singleton_append]
            by_cases hlt : k + 1 < pre.length
            · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              by_cases he : k + 1 = pre.length
              · simp [show k + 1 - pre.length = 0 by omega]
              · simp [show k + 1 - pre.length = 1 by omega]
          rw [h1, h2]; exact List.isChain_iff_getElem.1 han1.2.2 k (by simp; omega)
        · by_cases hk2 : k = pre.length + 1
          · subst hk2
            have h1 : uu[pre.length + 1]'(by omega) = [fc hm] := by
              simp only [uu]; rw [List.getElem_append_right (by omega)]; simp
            have h2 : uu[pre.length + 1 + 1]'hk = [.c y b hyb] := by
              simp only [uu]; rw [List.getElem_append_right (by omega)]
              simp [show pre.length + 1 + 1 - pre.length = 2 by omega]
            rw [h1, h2]; exact mrp_end_c_c ht [] (strictMu_lt hm) hyb
          · by_cases hk3 : k = pre.length + 2
            · subst hk3
              have h1 : uu[pre.length + 2]'(by omega) = [.c y b hyb] := by
                simp only [uu]; rw [List.getElem_append_right (by omega)]; simp
              rcases List.exists_cons_of_ne_nil (l :=
                suf) (fun hn => by simp [uu, hn] at hk) with ⟨s₀, ss, hs⟩
              have h2 : uu[pre.length + 2 + 1]'hk = s₀ := by
                simp only [uu, hs]; rw [List.getElem_append_right (by omega)]
                exact getElem_cons_of_add3 _ _ _ (s₀ :: ss) _ 0 (by omega)
              rcases hhd s₀ (by simp [hs]) with ⟨d, hbd, rfl⟩
              rw [h1, h2]; exact mrp_end_c_c ht [] hyb hbd
            · set ss := pre ++ [fc hm, fg hm] :: [.c x b hxb] :: suf
              have h1 : uu[k]'(by omega) = ss[k - 1]'(by simp [ss, uu] at hk ⊢; omega) := by
                simp only [uu, ss]
                rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                rw [getElem_cons_of_add3 _ _ _ _ _ (k - pre.length - 3) (by omega),
                  getElem_cons_of_add2 _ _ _ _ (k - pre.length - 3) (by omega)]
              have h2 : uu[k + 1]'hk = ss[k]'(by simp [ss, uu] at hk ⊢; omega) := by
                simp only [uu, ss]
                rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                rw [getElem_cons_of_add3 _ _ _ _ _ (k - pre.length - 2) (by omega),
                  getElem_cons_of_add2 _ _ _ _ (k - pre.length - 2) (by omega)]
              rw [h1, h2]
              have := List.isChain_iff_getElem.1 han.2.2 (k - 1) (by simp [ss, uu] at hk ⊢; omega)
              simpa [show k - 1 + 1 = k by omega] using this
    have hns : ¬ IsSpecial (pre ++ [fc hm, fg hm] :: [.c x b hxb] :: suf) :=
      not_isSpecial_of_not_pure hm ⟨_, List.mem_append_right _ (.head _), by simp⟩
        ⟨[.c x b hxb], by simp, .c x b hxb, by simp, fun he => by
            injection he with _ hby; exact hyb.1 hby.symm,
          by intro he; cases he⟩
    have hnu : ¬ IsSpecial (pre ++ [fc hm, fg hm] :: [fc hm] :: [.c y b hyb] :: suf) :=
      not_isSpecial_of_not_pure hm ⟨_, List.mem_append_right _ (.head _), by simp⟩
        ⟨[.c y b hyb], by simp, .c y b hyb, by simp, fun he => by
            injection he with hyx _; exact hm.1 hyx.symm,
          by intro he; cases he⟩
    refine ⟨han, han_u, hns, hnu, ?_⟩
    simp only [totalLen_append, totalLen_cons, List.length_cons, List.length_nil]; omega

private lemma anickRel_gcSplit_of_right {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} (pre suf : List (Tok C μ)) {x y b : C}
    (hm : StrictMu μ x y) (hyb : TameLT y b) (hsuf : NoGToks suf)
    (hv : SigValid ht (pre ++ [fg hm, fc hm] :: [.c y b hyb] :: suf))
    (han : IsAnick ht (pre ++ [fg hm, fc hm] :: [.c y b hyb] :: suf)) :
    AnickRel ht (pre ++ [fg hm, .c x b (tameLT_trans ht (strictMu_lt hm) hyb)] :: suf)
      (pre ++ [fg hm, fc hm] :: [.c y b hyb] :: suf) (pre.length + 1) := by
  have hhd := nogtoks_head_c hv han (pre := pre ++ [[fg hm, fc hm]]) (tok := [.c y b hyb])
    (by simp [List.append_assoc]) (b := b) rfl hsuf
  have han_pre : IsAnick ht (pre ++ [[fg hm, fc hm]]) := by
    have : pre ++ [fg hm, fc hm] :: [.c y b hyb] :: suf =
        (pre ++ [[fg hm, fc hm]]) ++ ([.c y b hyb] :: suf) := by simp [List.append_assoc]
    exact isAnick_prefix ht (this ▸ han) (by simp)
  have hxb := tameLT_trans ht (strictMu_lt hm) hyb
  have han1 : IsAnick ht (pre ++ [[fg hm, .c x b hxb]]) :=
    anick_gc_swap hm (strictMu_lt hm) hxb (tameLE_of_lt hyb)
      (fun w hw => hv.2.1 w (by simp at hw ⊢; tauto))
      (fun _ h => by cases h) (fun _ h => by simp at h) han_pre
  have han_s : IsAnick ht (pre ++ [fg hm, .c x b hxb] :: suf) := by
    refine isAnick_of_adj (by simp) (fun w hw => ?_) (fun k hk => ?_)
    · cases pre with
 | nil => simp at hw; subst hw; have := han.2.1 _ rfl; simp at this
 | cons p₀ _ => exact han.2.1 w (by simpa using hw)
    · set ss := pre ++ [fg hm, .c x b hxb] :: suf
      by_cases hk1 : k < pre.length
      · have h1 : ss[k]'(by omega) = (pre ++ [[fg hm, .c x b hxb]])[k]'(by simp; omega) := by
          simp only [ss]; rw [List.getElem_append_left hk1, List.getElem_append_left hk1]
        have h2 : ss[k + 1]'hk = (pre ++ [[fg hm, .c x b hxb]])[k + 1]'(by simp; omega) := by
          by_cases hlt : k + 1 < pre.length
          · simp only [ss]; rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
          · have he : k + 1 = pre.length := by omega
            simp only [ss, he]
            rw [List.getElem_append_right le_rfl, List.getElem_append_right le_rfl]; simp
        rw [h1, h2]; exact List.isChain_iff_getElem.1 han1.2.2 k (by simp; omega)
      · by_cases hk2 : k = pre.length
        · subst hk2
          have h1 : ss[pre.length]'(by omega) = [fg hm, .c x b hxb] := by
            simp only [ss]; rw [List.getElem_append_right le_rfl]; simp
          rcases List.exists_cons_of_ne_nil (l :=
            suf) (fun hn => by simp [ss, hn] at hk) with ⟨s₀, st, hs⟩
          have h2 : ss[pre.length + 1]'hk = s₀ := by
            simp only [ss, hs]; rw [List.getElem_append_right (by omega)]
            exact getElem_cons_of_add1 _ (s₀ :: st) _ 0 (by omega)
          rcases hhd s₀ (by simp [hs]) with ⟨d, hbd, rfl⟩
          rw [h1, h2]; exact mrp_end_c_c ht [fg hm] hxb hbd
        · set uu := pre ++ [fg hm, fc hm] :: [.c y b hyb] :: suf
          have h1 : ss[k]'(by omega) = uu[k + 1]'(by simp [ss, uu] at hk ⊢; omega) := by
            simp only [ss, uu]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            rw [getElem_cons_of_add1 _ _ _ (k - pre.length - 1) (by omega),
              getElem_cons_of_add2 _ _ _ _ (k - pre.length - 1) (by omega)]
          have h2 : ss[k + 1]'hk = uu[k + 2]'(by simp [ss, uu] at hk ⊢; omega) := by
            simp only [ss, uu]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            rw [getElem_cons_of_add1 _ _ _ (k - pre.length) (by omega),
              getElem_cons_of_add2 _ _ _ _ (k - pre.length) (by omega)]
          rw [h1, h2]
          exact List.isChain_iff_getElem.1 han.2.2 (k + 1) (by simp [ss, uu] at hk ⊢; omega)
  exact .gcSplit pre suf hm hxb hyb hsuf han_s

private lemma anickRel_cgSplit_of_right {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} (pre suf : List (Tok C μ)) {x y b : C}
    (hm : StrictMu μ x y) (hyb : TameLT y b) (hsuf : NoGToks suf)
    (hv : SigValid ht (pre ++ [fc hm, fg hm] :: [fc hm] :: [.c y b hyb] :: suf))
    (han : IsAnick ht (pre ++ [fc hm, fg hm] :: [fc hm] :: [.c y b hyb] :: suf)) :
    AnickRel ht (pre ++ [fc hm, fg hm] ::
        [.c x b (tameLT_trans ht (strictMu_lt hm) hyb)] :: suf)
      (pre ++ [fc hm, fg hm] :: [fc hm] :: [.c y b hyb] :: suf) (pre.length + 2) := by
  have hhd := nogtoks_head_c hv han (pre := pre ++ [[fc hm, fg hm], [fc hm]])
    (tok := [.c y b hyb]) (by simp [List.append_assoc]) (b := b) rfl hsuf
  have han_pre : IsAnick ht (pre ++ [[fc hm, fg hm]]) := by
    have : pre ++ [fc hm, fg hm] :: [fc hm] :: [.c y b hyb] :: suf =
        (pre ++ [[fc hm, fg hm]]) ++ ([fc hm] :: [.c y b hyb] :: suf) := by
      simp [List.append_assoc]
    exact isAnick_prefix ht (this ▸ han) (by simp)
  have hxb := tameLT_trans ht (strictMu_lt hm) hyb
  have han_s : IsAnick ht (pre ++ [fc hm, fg hm] :: [.c x b hxb] :: suf) := by
    refine isAnick_of_adj (by simp) (fun w hw => ?_) (fun k hk => ?_)
    · cases pre with
 | nil => simp at hw; subst hw; have := han.2.1 _ rfl; simp at this
 | cons p₀ _ => exact han.2.1 w (by simpa using hw)
    · set ss := pre ++ [fc hm, fg hm] :: [.c x b hxb] :: suf
      by_cases hk1 : k < pre.length
      · have h1 : ss[k]'(by omega) = (pre ++ [[fc hm, fg hm]])[k]'(by simp; omega) := by
          simp only [ss]; rw [List.getElem_append_left hk1, List.getElem_append_left hk1]
        have h2 : ss[k + 1]'hk = (pre ++ [[fc hm, fg hm]])[k + 1]'(by simp; omega) := by
          by_cases hlt : k + 1 < pre.length
          · simp only [ss]; rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
          · have he : k + 1 = pre.length := by omega
            simp only [ss, he]
            rw [List.getElem_append_right le_rfl, List.getElem_append_right le_rfl]; simp
        rw [h1, h2]; exact List.isChain_iff_getElem.1 han_pre.2.2 k (by simp; omega)
      · by_cases hk2 : k = pre.length
        · subst hk2
          have h1 : ss[pre.length]'(by omega) = [fc hm, fg hm] := by
            simp only [ss]; rw [List.getElem_append_right le_rfl]; simp
          have h2 : ss[pre.length + 1]'hk = [.c x b hxb] := by
            simp only [ss]; rw [List.getElem_append_right (by omega)]; simp
          rw [h1, h2]; exact mrp_cg_c ht hm hxb (tameLE_of_lt hyb)
        · by_cases hk3 : k = pre.length + 1
          · subst hk3
            have h1 : ss[pre.length + 1]'(by omega) = [.c x b hxb] := by
              simp only [ss]; rw [List.getElem_append_right (by omega)]; simp
            rcases List.exists_cons_of_ne_nil (l :=
              suf) (fun hn => by simp [ss, hn] at hk) with ⟨s₀, st, hs⟩
            have h2 : ss[pre.length + 1 + 1]'hk = s₀ := by
              simp only [ss, hs]; rw [List.getElem_append_right (by omega)]
              exact getElem_cons_of_add2 _ _ (s₀ :: st) _ 0 (by omega)
            rcases hhd s₀ (by simp [hs]) with ⟨d, hbd, rfl⟩
            rw [h1, h2]; exact mrp_end_c_c ht [] hxb hbd
          · set uu := pre ++ [fc hm, fg hm] :: [fc hm] :: [.c y b hyb] :: suf
            have h1 : ss[k]'(by omega) = uu[k + 1]'(by simp [ss, uu] at hk ⊢; omega) := by
              simp only [ss, uu]
              rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              rw [getElem_cons_of_add2 _ _ _ _ (k - pre.length - 2) (by omega),
                getElem_cons_of_add3 _ _ _ _ _ (k - pre.length - 2) (by omega)]
            have h2 : ss[k + 1]'hk = uu[k + 2]'(by simp [ss, uu] at hk ⊢; omega) := by
              simp only [ss, uu]
              rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              rw [getElem_cons_of_add2 _ _ _ _ (k - pre.length - 1) (by omega),
                getElem_cons_of_add3 _ _ _ _ _ (k - pre.length - 1) (by omega)]
            rw [h1, h2]
            exact List.isChain_iff_getElem.1 han.2.2 (k + 1) (by simp [ss, uu] at hk ⊢; omega)
  exact .cgSplit pre suf hm hxb hyb hsuf han_s

private lemma anickRel_props {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) :
    (∀ ts : List (Tok C μ), SigValid ht ts → IsAnick ht ts → ¬ IsSpecial ts →
      (∃ u fi, AnickRel ht ts u fi) ∨ (∃ s fi, AnickRel ht s ts fi)) ∧
    (∀ (s u₁ : List (Tok C μ)) fi₁ u₂ fi₂,
      AnickRel ht s u₁ fi₁ → AnickRel ht s u₂ fi₂ → u₁ = u₂ ∧ fi₁ = fi₂) ∧
    (∀ (s₁ u : List (Tok C μ)) fi₁ s₂ fi₂,
      AnickRel ht s₁ u fi₁ → AnickRel ht s₂ u fi₂ → s₁ = s₂ ∧ fi₁ = fi₂) ∧
    (∀ (t u : List (Tok C μ)) fi₁ s fi₂,
      AnickRel ht t u fi₁ → AnickRel ht s t fi₂ → False) := by
  have hg_gc : ∀ {x y b : C} (hm : StrictMu μ x y) (hxb : TameLT x b),
      tokHasG [fg hm, .c x b hxb] = true := fun _ _ => by simp [tokHasG, FGen.isG]
  have hg_g : ∀ {x y : C} (hm : StrictMu μ x y), tokHasG [fg hm] = true :=
    fun _ => by simp [tokHasG, FGen.isG]
  have hg_cg : ∀ {x y : C} (hm : StrictMu μ x y), tokHasG [fc hm, fg hm] = true :=
    fun _ => by simp [tokHasG, FGen.isG]
  have hng_c : ∀ {a b : C} (hab : TameLT a b) {s : List (Tok C μ)}, NoGToks s →
      NoGToks ([.c a b hab] :: s) := by
    intro a b hab s hs w hw
    rcases List.mem_cons.1 hw with rfl | hwr
    · simp [tokHasG, FGen.isG]
    · exact hs w hwr
  have hng_nil : NoGToks (C := C) (μ := μ) [] := fun _ h => by cases h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ts hv han hnsp
    rcases exists_lastGSplit ts hv.2.2.2 with ⟨pre, tok, suf, rfl, htok, hsuf⟩
    rcases anickTok_classify hv.2.1 han tok (by simp) with
      ⟨a, b, h, rfl⟩ | ⟨x, y, hm, rfl⟩ | ⟨x, y, b, hm, hxb, hyb, rfl⟩ | ⟨x, y, hm, rfl⟩
    · simp [tokHasG, FGen.isG] at htok
    · cases suf with
      | cons s₀ ss =>
        have hmrp := anick_adj_mrp han rfl
        have hsp := anick_step_props (Or.inr (Or.inl ⟨x, y, hm, rfl⟩))
          (hv.2.1 _ (by simp)) (hv.2.1 _ (by simp)) hmrp
        have hs0 := hsp.2.2.1 hm rfl
        have hng := hsuf s₀ (.head _)
        simp [hs0, tokHasG, FGen.isG] at hng
      | nil =>
        cases pre using List.reverseRecOn with
        | nil =>
          exact (hnsp (Or.inl ⟨_, 2, by simpa [gseqList, gseqTok] using SpecialRel.spB hm 0⟩)).elim
        | append_singleton pre₀ prev =>
          have hsnoc : (pre₀ ++ [prev]) ++ [[fg hm]] = pre₀ ++ [prev, [fg hm]] := by
            simp [List.append_assoc]
          rcases (isAnick_snoc_iff ht pre₀ prev [fg hm]).1 (hsnoc ▸ han) with ⟨hpre₀, hmrp⟩
          have hp_eq : prev = [fg hm, fc hm] :=
            (anick_step_props (anickTok_classify hv.2.1 han prev (by simp))
              (hv.2.1 prev (by simp)) (hv.2.1 [fg hm] (by simp)) hmrp).2.1 hm rfl
          subst hp_eq
          have hnsp₀ : ¬ IsSpecial (pre₀ ++ [[fg hm, fc hm]]) := fun hsp => by
            rcases isSpecial_isPure hsp with ⟨x', y', hm', hp⟩
            have hxy : x = x' ∧ y = y' := by
              rcases hp [fg hm, fc hm] (by simp) (fg hm) (.head _) with hc | hge
              · cases hc
              · injection hge with hx hy; exact ⟨hx, hy⟩
            rcases hxy with ⟨rfl, rfl⟩
            refine hnsp (pure_anick_isSpecial hm hv han fun w hw => ?_)
            simp only [List.append_assoc, List.singleton_append, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with hp0 | rfl | rfl
            · exact hp w (by simp [hp0])
            · exact hp _ (by simp)
            · intro l hl; simp at hl; exact Or.inr hl
          exact Or.inr ⟨_, _, hsnoc ▸ AnickRel.gcAppG pre₀ hm hpre₀ hnsp₀⟩
    · rcases eq_or_ne y b with rfl | hyb_ne
      · cases suf with
        | nil => exact Or.inl ⟨_, _, .gcAppG pre hm han hnsp⟩
        | cons s₀ ss =>
          rcases nogtoks_head_c hv han rfl (b := y) rfl hsuf s₀ rfl with ⟨d, hyd, rfl⟩
          exact Or.inr ⟨_, _, anickRel_gcSplit_of_right pre ss hm hyd
            (fun w hw => hsuf w (.tail _ hw)) hv han⟩
      · exact Or.inl ⟨_, _, .gcSplit pre suf hm hxb ⟨hyb_ne, hyb⟩ hsuf han⟩
    · cases suf with
      | nil => exact Or.inl ⟨_, _, .cgAppC pre hm han hnsp⟩
      | cons s₀ ss =>
        have hmrp := anick_adj_mrp han rfl
        rcases (anick_step_props (Or.inr (Or.inr (Or.inr ⟨x, y, hm, rfl⟩)))
          (hv.2.1 _ (by simp)) (hv.2.1 _ (by simp)) hmrp).2.2.2 hm rfl with ⟨b, hxb, hyb, rfl⟩
        rcases eq_or_ne y b with rfl | hyb_ne
        · cases ss with
          | nil =>
            have han₀ : IsAnick ht (pre ++ [[fc hm, fg hm]]) :=
              ((isAnick_snoc_iff ht pre [fc hm, fg hm] [fc hm]).1 han).1
            have hnsp₀ : ¬ IsSpecial (pre ++ [[fc hm, fg hm]]) := fun hsp => by
              rcases isSpecial_isPure hsp with ⟨x', y', hm', hp⟩
              have hxy : x = x' ∧ y = y' := by
                rcases hp [fc hm, fg hm] (by simp) (fg hm) (by simp) with hc | hge
                · cases hc
                · injection hge with hx hy; exact ⟨hx, hy⟩
              rcases hxy with ⟨rfl, rfl⟩
              refine hnsp (pure_anick_isSpecial hm hv han fun w hw => ?_)
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with hp0 | rfl | rfl
              · exact hp w (by simp [hp0])
              · exact hp _ (by simp)
              · intro l hl; simp at hl; exact Or.inl hl
            exact Or.inr ⟨_, _, .cgAppC pre hm han₀ hnsp₀⟩
          | cons s₁ ss' =>
            have hsuf' : NoGToks (s₁ :: ss') := fun w hw => hsuf w (.tail _ hw)
            rcases nogtoks_head_c hv han (pre := pre ++ [[fc hm, fg hm]]) (tok := [fc hm])
              (by simp [List.append_assoc]) (b := y) rfl hsuf' s₁ rfl with ⟨d, hyd, rfl⟩
            exact Or.inr ⟨_, _, anickRel_cgSplit_of_right pre ss' hm hyd
              (fun w hw => hsuf' w (.tail _ hw)) hv han⟩
        · exact Or.inl ⟨_, _, .cgSplit pre ss hm hxb ⟨hyb_ne, hyb⟩
            (fun w hw => hsuf w (.tail _ hw)) han⟩
  · intro s u₁ fi₁ u₂ fi₂ h1 h2
    generalize heq0 : s = s' at h2
    have heq := heq0.symm; clear heq0
    cases h1 <;> cases h2
    · rename_i p₁ s₁ x₁ y₁ b₁ hm₁ hxb₁ hyb₁ hs₁ _ p₂ s₂ x₂ y₂ b₂ hm₂ hxb₂ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_gc hm₁ hxb₁) hs₁ (hg_gc hm₂ hxb₂) hs₂ heq.symm with
        ⟨rfl, htok, rfl⟩
      simp only [List.cons.injEq, FGen.g.injEq, FGen.c.injEq] at htok
      rcases htok with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩, _⟩; exact ⟨rfl, rfl⟩
    · rename_i p₁ s₁ _ _ _ hm₁ hxb₁ hyb₁ hs₁ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_gc hm₁ hxb₁) hs₁ (hg_gc hm₂ _) hng_nil heq.symm with
        ⟨_, htok, _⟩
      simp only [List.cons.injEq, FGen.g.injEq, FGen.c.injEq] at htok
      rcases htok with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩, _⟩; exact (hyb₁.1 rfl).elim
    · rename_i p₁ s₁ _ _ _ hm₁ hxb₁ _ hs₁ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_gc hm₁ hxb₁) hs₁ (hg_cg hm₂) hng_nil heq.symm with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ s₁ _ _ _ hm₁ hxb₁ _ hs₁ _ p₂ s₂ _ _ _ hm₂ hxb₂ _ hs₂ _
      rcases lastGSplit_unique (hg_gc hm₁ hxb₁) hs₁ (hg_cg hm₂) (hng_c hxb₂ hs₂) heq.symm with
        ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ s₂ _ _ _ hm₂ hxb₂ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_gc hm₁ _) hng_nil (hg_gc hm₂ hxb₂) hs₂ heq.symm with
        ⟨_, htok, _⟩
      simp only [List.cons.injEq, FGen.g.injEq, FGen.c.injEq] at htok
      rcases htok with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩, _⟩; exact (hyb₂.1 rfl).elim
    · rename_i p₁ _ _ hm₁ _ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_gc hm₁ _) hng_nil (hg_gc hm₂ _) hng_nil heq.symm with
        ⟨rfl, htok, _⟩
      simp only [List.cons.injEq, FGen.g.injEq] at htok
      rcases htok with ⟨⟨rfl, rfl⟩, _⟩; exact ⟨rfl, rfl⟩
    · rename_i p₁ _ _ hm₁ _ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_gc hm₁ _) hng_nil (hg_cg hm₂) hng_nil heq.symm with
        ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ s₂ _ _ _ hm₂ hxb₂ _ hs₂ _
      rcases lastGSplit_unique (hg_gc hm₁ _) hng_nil (hg_cg hm₂) (hng_c hxb₂ hs₂) heq.symm with
        ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ s₂ _ _ _ hm₂ hxb₂ _ hs₂ _
      rcases lastGSplit_unique (hg_cg hm₁) hng_nil (hg_gc hm₂ hxb₂) hs₂ heq.symm with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_cg hm₁) hng_nil (hg_gc hm₂ _) hng_nil heq.symm with
        ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_cg hm₁) hng_nil (hg_cg hm₂) hng_nil heq.symm with
        ⟨rfl, htok, _⟩
      simp only [List.cons.injEq, FGen.c.injEq] at htok
      rcases htok with ⟨⟨rfl, rfl⟩, _⟩; exact ⟨rfl, rfl⟩
    · rename_i p₁ _ _ hm₁ _ _ p₂ s₂ _ _ _ hm₂ hxb₂ _ hs₂ _
      rcases lastGSplit_unique (hg_cg hm₁) hng_nil (hg_cg hm₂) (hng_c hxb₂ hs₂) heq.symm with
        ⟨_, _, hs⟩
      simp at hs
    · rename_i p₁ s₁ _ _ _ hm₁ hxb₁ _ hs₁ _ p₂ s₂ _ _ _ hm₂ hxb₂ _ hs₂ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c hxb₁ hs₁) (hg_gc hm₂ hxb₂) hs₂ heq.symm with
        ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ s₁ _ _ _ hm₁ hxb₁ _ hs₁ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c hxb₁ hs₁) (hg_gc hm₂ _) hng_nil heq.symm with
        ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ s₁ _ _ _ hm₁ hxb₁ _ hs₁ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c hxb₁ hs₁) (hg_cg hm₂) hng_nil heq.symm with
        ⟨_, _, hs⟩
      simp at hs
    · rename_i p₁ s₁ _ _ _ hm₁ hxb₁ _ hs₁ _ p₂ s₂ _ _ _ hm₂ hxb₂ _ hs₂ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c hxb₁ hs₁) (hg_cg hm₂) (hng_c hxb₂ hs₂)
        heq.symm with ⟨rfl, htok, hs⟩
      simp only [List.cons.injEq, FGen.c.injEq] at htok hs
      rcases htok with ⟨⟨rfl, rfl⟩, _⟩
      rcases hs with ⟨⟨⟨_, rfl⟩, _⟩, rfl⟩; exact ⟨rfl, rfl⟩
  · intro s₁ u fi₁ s₂ fi₂ h1 h2
    generalize heq0 : u = u' at h2
    have heq := heq0.symm; clear heq0
    cases h1 <;> cases h2
    · rename_i p₁ s₁ _ _ _ hm₁ _ hyb₁ hs₁ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_gc hm₁ _) (hng_c hyb₁ hs₁) (hg_gc hm₂ _) (hng_c hyb₂ hs₂)
        heq.symm with ⟨rfl, htok, hs⟩
      simp only [List.cons.injEq, FGen.g.injEq, FGen.c.injEq] at htok hs
      rcases htok with ⟨⟨rfl, rfl⟩, _⟩
      rcases hs with ⟨⟨⟨_, rfl⟩, _⟩, rfl⟩; exact ⟨rfl, rfl⟩
    · rename_i p₁ s₁ _ _ _ hm₁ _ hyb₁ hs₁ _ p₂ _ _ hm₂ _ _
      have heq' : p₂ ++ [fg hm₂, fc hm₂] :: [[fg hm₂]] = _ := heq
      rcases lastGSplit_unique (hg_gc hm₁ _) (hng_c hyb₁ hs₁) (hg_g hm₂) hng_nil (pre₂ :=
        p₂ ++ [[fg hm₂, fc hm₂]])
        (by simpa [List.append_assoc] using heq'.symm) with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ s₁ _ _ _ hm₁ _ hyb₁ hs₁ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_gc hm₁ _) (hng_c hyb₁ hs₁) (hg_cg hm₂) (hng_c _ hng_nil)
        heq.symm with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ s₁ _ _ _ hm₁ _ hyb₁ hs₁ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_gc hm₁ _) (hng_c hyb₁ hs₁) (hg_cg hm₂)
        (hng_c _ (hng_c hyb₂ hs₂)) heq.symm with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (pre₁ :=
        p₁ ++ [[fg hm₁, fc hm₁]]) (hg_g hm₁) hng_nil (hg_gc hm₂ _) (hng_c hyb₂ hs₂)
        (by simpa [List.append_assoc] using heq.symm) with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ _ _ hm₂ _ _
      have hlen : p₁.length = p₂.length := by
        have := congrArg List.length heq; simp at this; omega
      rcases List.append_inj heq hlen.symm with ⟨rfl, htl⟩
      simp only [List.cons.injEq, FGen.g.injEq] at htl
      rcases htl with ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩; exact ⟨rfl, rfl⟩
    · rename_i p₁ _ _ hm₁ _ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (pre₁ :=
        p₁ ++ [[fg hm₁, fc hm₁]]) (hg_g hm₁) hng_nil (hg_cg hm₂) (hng_c _ hng_nil)
        (by simpa [List.append_assoc] using heq.symm) with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (pre₁ :=
        p₁ ++ [[fg hm₁, fc hm₁]]) (hg_g hm₁) hng_nil (hg_cg hm₂) (hng_c _ (hng_c hyb₂ hs₂))
        (by simpa [List.append_assoc] using heq.symm) with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c _ hng_nil) (hg_gc hm₂ _) (hng_c hyb₂ hs₂)
        heq.symm with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c _ hng_nil) (hg_g hm₂) hng_nil (pre₂ :=
        p₂ ++ [[fg hm₂, fc hm₂]])
        (by simpa [List.append_assoc] using heq.symm) with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c _ hng_nil) (hg_cg hm₂) (hng_c _ hng_nil)
        heq.symm with ⟨rfl, htok, _⟩
      simp only [List.cons.injEq, FGen.c.injEq] at htok
      rcases htok with ⟨⟨rfl, rfl⟩, _⟩; exact ⟨rfl, rfl⟩
    · rename_i p₁ _ _ hm₁ _ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c _ hng_nil) (hg_cg hm₂)
        (hng_c _ (hng_c hyb₂ hs₂)) heq.symm with ⟨_, _, hs⟩
      simp at hs
    · rename_i p₁ s₁ _ _ _ hm₁ _ hyb₁ hs₁ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c _ (hng_c hyb₁ hs₁)) (hg_gc hm₂ _)
        (hng_c hyb₂ hs₂) heq.symm with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ s₁ _ _ _ hm₁ _ hyb₁ hs₁ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c _ (hng_c hyb₁ hs₁)) (hg_g hm₂) hng_nil (pre₂ :=
        p₂ ++ [[fg hm₂, fc hm₂]])
        (by simpa [List.append_assoc] using heq.symm) with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ s₁ _ _ _ hm₁ _ hyb₁ hs₁ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c _ (hng_c hyb₁ hs₁)) (hg_cg hm₂)
        (hng_c _ hng_nil) heq.symm with ⟨_, _, hs⟩
      simp at hs
    · rename_i p₁ s₁ _ _ _ hm₁ _ hyb₁ hs₁ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c _ (hng_c hyb₁ hs₁)) (hg_cg hm₂)
        (hng_c _ (hng_c hyb₂ hs₂)) heq.symm with ⟨rfl, htok, hs⟩
      simp only [List.cons.injEq, FGen.c.injEq] at htok hs
      rcases htok with ⟨⟨rfl, rfl⟩, _⟩
      rcases hs with ⟨_, ⟨⟨_, rfl⟩, _⟩, rfl⟩; exact ⟨rfl, rfl⟩
  · intro t u fi₁ s fi₂ h1 h2
    generalize heq0 : t = t' at h2
    have heq := heq0.symm; clear heq0
    cases h1 <;> cases h2
    · rename_i p₁ s₁ _ _ _ hm₁ hxb₁ hyb₁ hs₁ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_gc hm₁ hxb₁) hs₁ (hg_gc hm₂ _) (hng_c hyb₂ hs₂)
        heq.symm with ⟨_, htok, _⟩
      simp only [List.cons.injEq, FGen.g.injEq, FGen.c.injEq] at htok
      rcases htok with ⟨⟨rfl, rfl⟩, ⟨_, rfl⟩, _⟩; exact hyb₁.1 rfl
    · rename_i p₁ s₁ _ _ _ hm₁ hxb₁ _ hs₁ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_gc hm₁ hxb₁) hs₁ (hg_g hm₂) hng_nil (pre₂ :=
        p₂ ++ [[fg hm₂, fc hm₂]])
        (by simpa [List.append_assoc] using heq.symm) with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ s₁ _ _ _ hm₁ hxb₁ _ hs₁ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_gc hm₁ hxb₁) hs₁ (hg_cg hm₂) (hng_c _ hng_nil)
        heq.symm with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ s₁ _ _ _ hm₁ hxb₁ _ hs₁ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_gc hm₁ hxb₁) hs₁ (hg_cg hm₂) (hng_c _ (hng_c hyb₂ hs₂))
        heq.symm with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_gc hm₁ _) hng_nil (hg_gc hm₂ _) (hng_c hyb₂ hs₂)
        heq.symm with ⟨_, _, hs⟩
      simp at hs
    · rename_i p₁ _ _ hm₁ _ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_gc hm₁ _) hng_nil (hg_g hm₂) hng_nil (pre₂ :=
        p₂ ++ [[fg hm₂, fc hm₂]])
        (by simpa [List.append_assoc] using heq.symm) with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_gc hm₁ _) hng_nil (hg_cg hm₂) (hng_c _ hng_nil)
        heq.symm with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_gc hm₁ _) hng_nil (hg_cg hm₂) (hng_c _ (hng_c hyb₂ hs₂))
        heq.symm with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_cg hm₁) hng_nil (hg_gc hm₂ _) (hng_c hyb₂ hs₂)
        heq.symm with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_cg hm₁) hng_nil (hg_g hm₂) hng_nil (pre₂ :=
        p₂ ++ [[fg hm₂, fc hm₂]])
        (by simpa [List.append_assoc] using heq.symm) with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ _ _ hm₁ _ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_cg hm₁) hng_nil (hg_cg hm₂) (hng_c _ hng_nil)
        heq.symm with ⟨_, _, hs⟩
      simp at hs
    · rename_i p₁ _ _ hm₁ _ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_cg hm₁) hng_nil (hg_cg hm₂) (hng_c _ (hng_c hyb₂ hs₂))
        heq.symm with ⟨_, _, hs⟩
      simp at hs
    · rename_i p₁ s₁ _ _ _ hm₁ hxb₁ _ hs₁ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c hxb₁ hs₁) (hg_gc hm₂ _) (hng_c hyb₂ hs₂)
        heq.symm with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ s₁ _ _ _ hm₁ hxb₁ _ hs₁ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c hxb₁ hs₁) (hg_g hm₂) hng_nil (pre₂ :=
        p₂ ++ [[fg hm₂, fc hm₂]])
        (by simpa [List.append_assoc] using heq.symm) with ⟨_, htok, _⟩
      simp at htok
    · rename_i p₁ s₁ _ _ _ hm₁ hxb₁ hyb₁ hs₁ _ p₂ _ _ hm₂ _ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c hxb₁ hs₁) (hg_cg hm₂) (hng_c _ hng_nil)
        heq.symm with ⟨_, htok, hs⟩
      simp only [List.cons.injEq, FGen.c.injEq] at htok hs
      rcases htok with ⟨⟨rfl, rfl⟩, _⟩
      rcases hs with ⟨⟨⟨_, rfl⟩, _⟩, _⟩; exact hyb₁.1 rfl
    · rename_i p₁ s₁ _ _ _ hm₁ hxb₁ hyb₁ hs₁ _ p₂ s₂ _ _ _ hm₂ _ hyb₂ hs₂ _
      rcases lastGSplit_unique (hg_cg hm₁) (hng_c hxb₁ hs₁) (hg_cg hm₂)
        (hng_c _ (hng_c hyb₂ hs₂)) heq.symm with ⟨_, htok, hs⟩
      simp only [List.cons.injEq, FGen.c.injEq] at htok hs
      rcases htok with ⟨⟨rfl, rfl⟩, _⟩
      rcases hs with ⟨⟨⟨_, rfl⟩, _⟩, _⟩; exact hyb₁.1 rfl

/-- In any valid Anick chain `ts`, merging `ts[i - 1]` and `ts[i]` drops `totalLen` by `≥ 2`
unless `ts[i] = [.c b d h2]` and `ts[i - 1]` is `[.c a b h1]` or `[fg hm, .c x b h1]` (with
`TameLE y b`), in which case `fnf` is the exact `R1` merge and `faceToks ht ts i` is still Anick. -/
private lemma anick_face_mid_dichotomy {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {ts : List (Tok C μ)} (hv : SigValid ht ts) (han : IsAnick ht ts)
    {i : ℕ} (hi0 : 0 < i) (hilt : i < ts.length) :
    totalLen (faceToks ht ts i) + 2 ≤ totalLen ts ∨
      (totalLen (faceToks ht ts i) + 1 = totalLen ts ∧ IsAnick ht (faceToks ht ts i) ∧
        ∃ (b d : C) (h2 : TameLT b d), ts[i]'hilt = [.c b d h2] ∧
          ((∃ (a : C) (h1 : TameLT a b), ts[i - 1]'(by omega) = [.c a b h1] ∧
              fnf ht (ts[i - 1]'(by omega) ++ ts[i]'hilt) =
                [.c a d (tameLT_trans ht h1 h2)]) ∨
           (∃ (x y : C) (hm : StrictMu μ x y) (h1 : TameLT x b),
             TameLE y b ∧ ts[i - 1]'(by omega) = [fg hm, .c x b h1] ∧
              fnf ht (ts[i - 1]'(by omega) ++ ts[i]'hilt) =
                [fg hm, .c x d (tameLT_trans ht h1 h2)]))) := by
  set u := ts[i - 1]'(by omega)
  set v := ts[i]'hilt
  have hmid := faceToks_totalLen_mid ht ts i hi0 hilt
  have hwc : WChain (u ++ v) := by
    have := adj_wchain hv.2.1 hv.2.2.1 (k := i - 1) (by omega)
    simpa [u, v, show i - 1 + 1 = i by omega] using this
  have hmrp : MinRedPrefix ht u v v := by
    have := List.isChain_iff_getElem.1 han.2.2 (i - 1) (by omega)
    simpa [u, v, show i - 1 + 1 = i by omega] using this
  have hu_ok : TokOk ht u := hv.2.1 u (List.getElem_mem _)
  have hv_ok : TokOk ht v := hv.2.1 v (List.getElem_mem _)
  have hu_sh : AnickTokShape u := anickTok_classify hv.2.1 han u (List.getElem_mem _)
  have hv_sh : AnickTokShape v := anickTok_classify hv.2.1 han v (List.getElem_mem _)
  have hsp := anick_step_props hu_sh hu_ok hv_ok hmrp
  have hdrop2 : ∀ {q : Tok C μ}, FRed1 ht (u ++ v) q → q.length + 2 ≤ (u ++ v).length →
      totalLen (faceToks ht ts i) + 2 ≤ totalLen ts := fun hr hql => by
    have hle := fnf_length_le_of_fred1 hwc hr
    have hmid' : totalLen (faceToks ht ts i) + u.length + v.length =
        totalLen ts + (fnf ht (u ++ v)).length := hmid
    rw [List.length_append] at hql; omega
  rcases hv_sh with ⟨b, d, h2, hv_eq⟩ | ⟨x, y, hm, hv_eq⟩ |
    ⟨x, y, b, hm, hxb, hyb, hv_eq⟩ | ⟨x, y, hm, hv_eq⟩
  · rcases hu_sh with ⟨a, b', h1, hu_eq⟩ | ⟨x, y, hm, hu_eq⟩ |
      ⟨x, y, b', hm, h1, hyb, hu_eq⟩ | ⟨x, y, hm, hu_eq⟩
    · have hbb : b' = b := by
        rw [hu_eq, hv_eq] at hwc; exact wchain_rel hwc
      cases hbb
      have hwc' : WChain ([.c a b h1, .c b d h2] : Tok C μ) :=
        List.IsChain.cons_cons rfl (List.isChain_singleton _)
      have hfnf : fnf ht (u ++ v) = [.c a d (tameLT_trans ht h1 h2)] := by
        rw [hu_eq, hv_eq]
        exact (fnf_eq_of_fred1 hwc' (.r1 h1 h2 [])).trans (fnf_eq_self (firr_single ht _))
      have htot : totalLen (faceToks ht ts i) + 1 = totalLen ts := by
        rw [show u.length = 1 by simp [hu_eq], show v.length = 1 by simp [hv_eq],
          show (fnf ht (u ++ v)).length = 1 by simp [hfnf]] at hmid
        omega
      refine Or.inr ⟨htot, ?_, b, d, h2, hv_eq, Or.inl ⟨a, h1, hu_eq, hfnf⟩⟩
      rw [faceToks_mid_getElem ht ts i hi0 hilt]
      set w' : Tok C μ := [.c a d (tameLT_trans ht h1 h2)]
      change IsAnick ht (ts.take (i - 1) ++ fnf ht (u ++ v) :: ts.drop (i + 1))
      rw [hfnf]
      refine isAnick_of_adj (by simp) (fun w hw => ?_) (fun k hk => ?_)
      · by_cases hi1 : i = 1
        · subst hi1
          have hh : w = w' := by simp at hw; exact hw.symm
          simp [hh, w']
        · have : (ts.take (i - 1) ++ w' :: ts.drop (i + 1)).head? = ts.head? := by
            cases ts with
            | nil => simp at hilt
            | cons t₀ tr =>
              have : i - 1 = (i - 2) + 1 := by omega
              simp [this]
          exact han.2.1 w (this ▸ hw)
      · set xs := ts.take (i - 1) ++ w' :: ts.drop (i + 1)
        have htl : (ts.take (i - 1)).length = i - 1 := List.length_take_of_le (by omega)
        by_cases hk1 : k + 1 < i - 1
        · have e1 : xs[k]'(by omega) = ts[k]'(by omega) := by
            simp only [xs]; rw [List.getElem_append_left (by omega), List.getElem_take]
          have e2 : xs[k + 1]'hk = ts[k + 1]'(by omega) := by
            simp only [xs]; rw [List.getElem_append_left (by omega), List.getElem_take]
          rw [e1, e2]; exact List.isChain_iff_getElem.1 han.2.2 k (by omega)
        · by_cases hk2 : k + 1 = i - 1
          · have e1 : xs[k]'(by omega) = ts[k]'(by omega) := by
              simp only [xs]; rw [List.getElem_append_left (by omega), List.getElem_take]
            have e2 : xs[k + 1]'hk = w' := by
              simp only [xs]; rw [List.getElem_append_right (by omega)]
              simp [htl, show k + 1 - (i - 1) = 0 by omega]
            rw [e1, e2]
            have hprev_mrp : MinRedPrefix ht (ts[k]'(by omega)) u u := by
              have := List.isChain_iff_getElem.1 han.2.2 k (by omega)
              simpa [u, show k + 1 = i - 1 from hk2] using this
            have hpk_ok := hv.2.1 (ts[k]'(by omega)) (List.getElem_mem _)
            rcases fred1_end_classify hpk_ok.1 hpk_ok.2.2 hu_ok.2.2 hprev_mrp with
              ⟨p, q, _, hp1, _, hl, hwe⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hwe⟩ |
              ⟨p, x', y', _, hp1, hm', _, hpx, hyb', ⟨p₀, hp₀⟩, hwe⟩ |
              ⟨_, _, _, _, hwe⟩ | ⟨_, _, _, _, hwe⟩
            · rw [hu_eq] at hwe; simp only [List.cons.injEq, FGen.c.injEq] at hwe
              rcases hwe with ⟨⟨rfl, _⟩, _⟩
              have hsn : ts[k]'(by omega) = (ts[k]'(by omega)).dropLast ++ [.c p a hp1] := by
                rw [← hl]; exact (List.dropLast_append_getLast hpk_ok.1).symm
              rw [hsn]; exact mrp_end_c_c ht _ hp1 (tameLT_trans ht h1 h2)
            · simp [hu_eq] at hwe
            · rw [hu_eq] at hwe; simp only [List.cons.injEq, FGen.c.injEq] at hwe
              rcases hwe with ⟨⟨rfl, rfl⟩, _⟩
              have hred0 : FRed1 ht [.c p y' hp1, fg hm', .c a d (tameLT_trans ht h1 h2)]
                  _ := FRed1.r2 hp1 hm' (tameLT_trans ht h1 h2) hpx
                    (tameLE_of_lt (tameLT_of_le_of_lt ht hyb' h2)) []
              rw [hp₀]; exact mrp_single_of_not_firr fun hi => hi _
                (by simpa [List.append_assoc, w'] using fred1_append_right p₀ hred0)
            · simp [hu_eq] at hwe
            · simp [hu_eq] at hwe
          · by_cases hk3 : k = i - 1
            · have e1 : xs[k]'(by omega) = w' := by
                simp only [xs]; rw [List.getElem_append_right (by omega)]
                simp [htl, show k - (i - 1) = 0 by omega]
              have hip1 : i + 1 < ts.length := by
                simp only [xs, List.length_append, htl, List.length_cons, List.length_drop] at hk
                omega
              have e2 : xs[k + 1]'hk = ts[i + 1]'hip1 := by
                simp only [xs]; rw [List.getElem_append_right (by omega)]
                simp [htl, show k + 1 - (i - 1) = 1 by omega]
              rw [e1, e2]
              have hnxt_mrp : MinRedPrefix ht v (ts[i + 1]'hip1) (ts[i + 1]'hip1) :=
                List.isChain_iff_getElem.1 han.2.2 i hip1
              have hnx_ok := hv.2.1 (ts[i + 1]'hip1) (List.getElem_mem _)
              rcases fred1_end_classify hv_ok.1 hv_ok.2.2 hnx_ok.2.2 hnxt_mrp with
                ⟨_, d', e, _, hde, hl, hwe⟩ |
                ⟨b', x', y', e, _, hm', hxe, hbx, hye, hl, hwe⟩ |
                ⟨_, _, _, _, _, _, _, _, _, ⟨p₀, hp₀⟩, _⟩ |
                ⟨_, _, _, hl, _⟩ | ⟨_, _, _, ⟨p₀, hp₀⟩, _⟩
              · simp only [hv_eq, List.getLast_singleton, FGen.c.injEq] at hl
                rcases hl with ⟨_, rfl⟩; rw [hwe]
                exact mrp_end_c_c ht [] (tameLT_trans ht h1 h2) hde
              · simp only [hv_eq, List.getLast_singleton, FGen.c.injEq] at hl
                rcases hl with ⟨rfl, rfl⟩; rw [hwe]
                exact mrp_end_c_gc (p₀ := []) (tameLT_trans ht h1 h2) hm' hxe
                  (tameLE_of_lt (tameLT_of_lt_of_le ht h1 hbx)) hye
                  (firr_snoc_fg_of_end_c _ hm' (firr_single ht _) (Or.inl rfl))
              · have := congrArg List.length (hv_eq.symm.trans hp₀); simp at this
              · simp [hv_eq] at hl
              · have := congrArg List.length (hv_eq.symm.trans hp₀); simp at this
            · have hklt : k + 2 < ts.length := by
                simp only [xs, List.length_append, htl, List.length_cons, List.length_drop] at hk
                omega
              have e1 : xs[k]'(by omega) = ts[k + 1]'(by omega) := by
                simp only [xs]; rw [List.getElem_append_right (by omega)]
                have : k - (i - 1) = (k - i) + 1 := by omega
                simp [htl, this, show i + 1 + (k - i) = k + 1 by omega]
              have e2 : xs[k + 1]'hk = ts[k + 2]'hklt := by
                simp only [xs]; rw [List.getElem_append_right (by omega)]
                have : k + 1 - (i - 1) = (k + 1 - i) + 1 := by omega
                simp [htl, this, show i + 1 + (k + 1 - i) = k + 2 by omega]
              rw [e1, e2]; exact List.isChain_iff_getElem.1 han.2.2 (k + 1) hklt
    · have := hsp.2.2.1 hm hu_eq; rw [hv_eq] at this; simp at this
    · have hbb : b' = b := by
        rw [hu_eq, hv_eq] at hwc
        exact wchain_rel (List.IsChain.tail hwc)
      cases hbb
      have hwc' : WChain ([fg hm, .c x b h1, .c b d h2] : Tok C μ) :=
        List.IsChain.cons_cons rfl (List.IsChain.cons_cons rfl (List.isChain_singleton _))
      have hfnf : fnf ht (u ++ v) = [fg hm, .c x d (tameLT_trans ht h1 h2)] := by
        rw [hu_eq, hv_eq]
        exact (fnf_eq_of_fred1 hwc' (.step (fg hm) (.r1 h1 h2 []))).trans
          (fnf_eq_self (firr_gc ht hm _))
      have htot : totalLen (faceToks ht ts i) + 1 = totalLen ts := by
        rw [show u.length = 2 by simp [hu_eq], show v.length = 1 by simp [hv_eq],
          show (fnf ht (u ++ v)).length = 2 by simp [hfnf]] at hmid
        omega
      have hi2 : 2 ≤ i := by
        by_contra hlt
        have hi1 : i = 1 := by omega
        subst hi1
        cases hts : ts with
        | nil => simp [hts] at hilt
        | cons t₀ tr =>
          have h1l := han.2.1 t₀ (by simp [hts])
          have : u = t₀ := by simp [u, hts]
          rw [← this, hu_eq] at h1l; simp at h1l
      refine Or.inr ⟨htot, ?_, b, d, h2, hv_eq, Or.inr ⟨x, y, hm, h1, hyb, hu_eq, hfnf⟩⟩
      rw [faceToks_mid_getElem ht ts i hi0 hilt]
      set w' : Tok C μ := [fg hm, .c x d (tameLT_trans ht h1 h2)]
      change IsAnick ht (ts.take (i - 1) ++ fnf ht (u ++ v) :: ts.drop (i + 1))
      rw [hfnf]
      refine isAnick_of_adj (by simp) (fun w hw => ?_) (fun k hk => ?_)
      · have : (ts.take (i - 1) ++ w' :: ts.drop (i + 1)).head? = ts.head? := by
          cases ts with
          | nil => simp at hilt
          | cons t₀ tr =>
            have : i - 1 = (i - 2) + 1 := by omega
            simp [this]
        exact han.2.1 w (this ▸ hw)
      · set xs := ts.take (i - 1) ++ w' :: ts.drop (i + 1)
        have htl : (ts.take (i - 1)).length = i - 1 := List.length_take_of_le (by omega)
        by_cases hk1 : k + 1 < i - 1
        · have e1 : xs[k]'(by omega) = ts[k]'(by omega) := by
            simp only [xs]; rw [List.getElem_append_left (by omega), List.getElem_take]
          have e2 : xs[k + 1]'hk = ts[k + 1]'(by omega) := by
            simp only [xs]; rw [List.getElem_append_left (by omega), List.getElem_take]
          rw [e1, e2]; exact List.isChain_iff_getElem.1 han.2.2 k (by omega)
        · by_cases hk2 : k + 1 = i - 1
          · have e1 : xs[k]'(by omega) = ts[k]'(by omega) := by
              simp only [xs]; rw [List.getElem_append_left (by omega), List.getElem_take]
            have e2 : xs[k + 1]'hk = w' := by
              simp only [xs]; rw [List.getElem_append_right (by omega)]
              simp [htl, show k + 1 - (i - 1) = 0 by omega]
            rw [e1, e2]
            have hprev_mrp : MinRedPrefix ht (ts[k]'(by omega)) u u := by
              have := List.isChain_iff_getElem.1 han.2.2 k (by omega)
              simpa [u, show k + 1 = i - 1 from hk2] using this
            have hpk_ok := hv.2.1 (ts[k]'(by omega)) (List.getElem_mem _)
            rcases fred1_end_classify hpk_ok.1 hpk_ok.2.2 hu_ok.2.2 hprev_mrp with
              ⟨_, _, _, _, _, _, hwe⟩ | ⟨p, x', y', _, hp1, hm', _, hpx, _, hl, hwe⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, hwe⟩ | ⟨_, _, _, _, hwe⟩ | ⟨_, _, _, _, hwe⟩
            · simp [hu_eq] at hwe
            · rw [hu_eq] at hwe
              simp only [List.cons.injEq, FGen.g.injEq, FGen.c.injEq] at hwe
              rcases hwe with ⟨⟨rfl, rfl⟩, _⟩
              have hsn : ts[k]'(by omega) = (ts[k]'(by omega)).dropLast ++ [.c p y hp1] := by
                rw [← hl]; exact (List.dropLast_append_getLast hpk_ok.1).symm
              have hf0 := hprev_mrp.2.2.2 [fg hm] [.c x b h1] (by simp) (by simp) (by simp [hu_eq])
              rw [hsn, List.append_assoc] at hf0
              rw [hsn]; exact mrp_end_c_gc hp1 hm (tameLT_trans ht h1 h2) hpx
                (tameLE_of_lt (tameLT_of_le_of_lt ht hyb h2)) hf0
            · simp [hu_eq] at hwe
            · simp [hu_eq] at hwe
            · simp [hu_eq] at hwe
          · by_cases hk3 : k = i - 1
            · have e1 : xs[k]'(by omega) = w' := by
                simp only [xs]; rw [List.getElem_append_right (by omega)]
                simp [htl, show k - (i - 1) = 0 by omega]
              have hip1 : i + 1 < ts.length := by
                simp only [xs, List.length_append, htl, List.length_cons, List.length_drop] at hk
                omega
              have e2 : xs[k + 1]'hk = ts[i + 1]'hip1 := by
                simp only [xs]; rw [List.getElem_append_right (by omega)]
                simp [htl, show k + 1 - (i - 1) = 1 by omega]
              rw [e1, e2]
              have hnxt_mrp : MinRedPrefix ht v (ts[i + 1]'hip1) (ts[i + 1]'hip1) :=
                List.isChain_iff_getElem.1 han.2.2 i hip1
              have hnx_ok := hv.2.1 (ts[i + 1]'hip1) (List.getElem_mem _)
              rcases fred1_end_classify hv_ok.1 hv_ok.2.2 hnx_ok.2.2 hnxt_mrp with
                ⟨_, d', e, _, hde, hl, hwe⟩ |
                ⟨b', x', y', e, _, hm', hxe, hbx, hye, hl, hwe⟩ |
                ⟨_, _, _, _, _, _, _, _, _, ⟨p₀, hp₀⟩, _⟩ |
                ⟨_, _, _, hl, _⟩ | ⟨_, _, _, ⟨p₀, hp₀⟩, _⟩
              · simp only [hv_eq, List.getLast_singleton, FGen.c.injEq] at hl
                rcases hl with ⟨_, rfl⟩; rw [hwe]
                exact mrp_end_c_c ht [fg hm] (tameLT_trans ht h1 h2) hde
              · simp only [hv_eq, List.getLast_singleton, FGen.c.injEq] at hl
                rcases hl with ⟨rfl, rfl⟩; rw [hwe]
                exact mrp_end_c_gc (p₀ := [fg hm]) (tameLT_trans ht h1 h2) hm' hxe
                  (tameLE_of_lt (tameLT_of_lt_of_le ht h1 hbx)) hye
                  (firr_snoc_fg_of_end_c _ hm' (firr_gc ht hm _)
                    (Or.inr (tameLT_of_lt_of_le ht h1 hbx).1))
              · have := congrArg List.length (hv_eq.symm.trans hp₀); simp at this
              · simp [hv_eq] at hl
              · have := congrArg List.length (hv_eq.symm.trans hp₀); simp at this
            · have hklt : k + 2 < ts.length := by
                simp only [xs, List.length_append, htl, List.length_cons, List.length_drop] at hk
                omega
              have e1 : xs[k]'(by omega) = ts[k + 1]'(by omega) := by
                simp only [xs]; rw [List.getElem_append_right (by omega)]
                have : k - (i - 1) = (k - i) + 1 := by omega
                simp [htl, this, show i + 1 + (k - i) = k + 1 by omega]
              have e2 : xs[k + 1]'hk = ts[k + 2]'hklt := by
                simp only [xs]; rw [List.getElem_append_right (by omega)]
                have : k + 1 - (i - 1) = (k + 1 - i) + 1 := by omega
                simp [htl, this, show i + 1 + (k + 1 - i) = k + 2 by omega]
              rw [e1, e2]; exact List.isChain_iff_getElem.1 han.2.2 (k + 1) hklt
    · rcases hsp.2.2.2 hm hu_eq with ⟨d', hxd, hyd, hv'⟩
      rw [hv_eq] at hv'; simp only [List.cons.injEq, FGen.c.injEq] at hv'
      rcases hv' with ⟨⟨rfl, rfl⟩, _⟩
      have hr0 := FRed1.r2 (ht := ht) (strictMu_lt hm) hm h2 (tameLE_refl _) hyd []
      exact Or.inl (hdrop2 (by rw [hu_eq, hv_eq]; exact hr0) (by simp [hu_eq, hv_eq]))
  · have hu_eq := hsp.2.1 hm hv_eq
    exact Or.inl (hdrop2 (by rw [hu_eq, hv_eq]; exact .r3 hm []) (by simp [hu_eq, hv_eq]))
  · rcases fred1_end_classify hu_ok.1 hu_ok.2.2 hv_ok.2.2 hmrp with
      ⟨_, _, _, _, _, _, hwe⟩ | ⟨a, x', y', b', h1, hm', h2, hax, hyb', hl, hwe⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hwe⟩ | ⟨_, _, _, _, hwe⟩ | ⟨_, _, _, _, hwe⟩
    · simp [hv_eq] at hwe
    · have hsn : u = u.dropLast ++ [.c a y' h1] := by
        rw [← hl]; exact (List.dropLast_append_getLast hu_ok.1).symm
      exact Or.inl (hdrop2 (by
        rw [hsn, hwe, List.append_assoc]
        exact fred1_append_right u.dropLast (.r2 h1 hm' h2 hax hyb' []))
        (by rw [hsn, hwe]; simp))
    · simp [hv_eq] at hwe
    · simp [hv_eq] at hwe
    · simp [hv_eq] at hwe
  · rcases fred1_end_classify hu_ok.1 hu_ok.2.2 hv_ok.2.2 hmrp with
      ⟨_, _, _, _, _, _, hwe⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hwe⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hwe⟩ | ⟨x', y', hm', hl, hwe⟩ | ⟨_, _, _, _, hwe⟩
    · simp [hv_eq] at hwe
    · simp [hv_eq] at hwe
    · simp [hv_eq] at hwe
    · have hsn : u = u.dropLast ++ [fg hm'] := by
        rw [← hl]; exact (List.dropLast_append_getLast hu_ok.1).symm
      exact Or.inl (hdrop2 (by
        rw [hsn, hwe, List.append_assoc]
        exact fred1_append_right u.dropLast (.r3 hm' []))
        (by rw [hsn, hwe]; simp))
    · simp [hv_eq] at hwe

private lemma faceToks_prefix_part {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (pre rest : List (Tok C μ)) (i : ℕ)
    (hpre : pre ≠ []) (hi : i < pre.length) :
    faceToks ht (pre ++ rest) i = faceToks ht pre i ++ rest := by
  by_cases hi0 : i = 0
  · subst hi0; cases pre with
    | nil => exact (hpre rfl).elim
    | cons p₀ ps => rfl
  · have hlt : i < (pre ++ rest).length := by simp; omega
    rw [faceToks_mid_getElem ht (pre ++ rest) i (by omega) hlt,
      faceToks_mid_getElem ht pre i (by omega) hi]
    have ht1 : (pre ++ rest).take (i - 1) = pre.take (i - 1) :=
      List.take_append_of_le_length (by omega)
    have hg1 : (pre ++ rest)[i - 1]'(by omega) = pre[i - 1]'(by omega) :=
      List.getElem_append_left (by omega)
    have hg2 : (pre ++ rest)[i]'hlt = pre[i]'hi := List.getElem_append_left hi
    have hd1 : (pre ++ rest).drop (i + 1) = pre.drop (i + 1) ++ rest :=
      List.drop_append_of_le_length (by omega)
    simp [ht1, hg1, hg2, hd1, List.append_assoc]

private lemma anickRel_unique_face {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {s u : List (Tok C μ)} {fi : ℕ}
    (hv : SigValid ht s) (h : AnickRel ht s u fi) :
    u.length = s.length + 1 ∧ fi ≤ u.length ∧ faceToks ht u fi = s ∧
      ∀ i ≤ u.length, faceToks ht u i = s → i = fi := by
  rcases anickRel_valid h with ⟨hviff, hprops⟩
  have hvu := hviff.1 hv
  rcases hprops hv with ⟨_, han_u, _, _, hutot⟩
  cases h with
  | @gcSplit pre suf x y b hm hxb hyb hsuf han_s =>
    set uu := pre ++ [fg hm, fc hm] :: [.c y b hyb] :: suf
    have hpre_ne : pre ≠ [] := by
      intro hp; subst hp; have := han_s.2.1 _ rfl; simp at this
    have hface : faceToks ht uu (pre.length + 1) = pre ++ [fg hm, .c x b hxb] :: suf := by
      simp only [uu]; rw [faceToks_mid]
      have hwc : WChain ([fg hm, fc hm] ++ [.c y b hyb]) :=
        List.IsChain.cons_cons rfl (List.IsChain.cons_cons rfl (List.isChain_singleton _))
      have hfnf : fnf ht ([fg hm, fc hm] ++ [.c y b hyb]) = [fg hm, .c x b hxb] :=
        (fnf_eq_of_fred1 hwc (.step (fg hm) (.r1 (strictMu_lt hm) hyb []))).trans
          (fnf_eq_self (firr_gc ht hm hxb))
      rw [hfnf]
    refine ⟨by simp [uu]; omega, by simp [uu], hface, fun i hi hfi => ?_⟩
    by_cases h1 : i < pre.length
    · rw [faceToks_prefix_part ht pre _ i hpre_ne h1] at hfi
      have hng : NoGToks ([.c y b hyb] :: suf) := fun w hw => by
        rcases List.mem_cons.1 hw with rfl | hr
        · simp [tokHasG, FGen.isG]
        · exact hsuf w hr
      rcases lastGSplit_unique (by simp [tokHasG, FGen.isG]) hng
        (by simp [tokHasG, FGen.isG]) hsuf hfi with ⟨_, htok, _⟩
      simp only [List.cons.injEq, FGen.c.injEq] at htok
      exact (hyb.1 htok.2.1.2).elim
    · by_cases h2 : i = pre.length
      · have hi0 : 0 < i := by have := List.length_pos_of_ne_nil hpre_ne; omega
        rcases anick_face_mid_dichotomy hvu han_u hi0 (by simp [uu]; omega) with
          hd2 | ⟨_, _, _, _, _, hvi, _⟩
        · rw [hfi] at hd2; omega
        · have : uu[i]'(by simp [uu]; omega) = [fg hm, fc hm] := by
            simp only [uu, h2]; rw [List.getElem_append_right le_rfl]; simp
          rw [this] at hvi; simp at hvi
      · by_cases h3 : i = pre.length + 1
        · exact h3
        · by_cases h4 : i = uu.length
          · subst h4
            rw [faceToks_last_eq ht uu hvu.1] at hfi
            have hget := congrArg (fun l => l[pre.length]?) hfi
            have hl1 : uu.dropLast[pre.length]? = some [fg hm, fc hm] := by
              rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by simp [uu])]
              simp only [uu]; rw [List.getElem?_append_right le_rfl]; simp
            have hl2 : (pre ++ [fg hm, .c x b hxb] :: suf)[pre.length]? =
                some [fg hm, .c x b hxb] := by
              rw [List.getElem?_append_right le_rfl]; simp
            rw [hl1, hl2] at hget
            simp only [Option.some.injEq, List.cons.injEq, FGen.c.injEq] at hget
            exact (hyb.1 hget.2.1.2).elim
          · rw [faceToks_mid_getElem ht uu i (by omega) (by omega)] at hfi
            have hget := congrArg (fun l => l[pre.length]?) hfi
            have hl1 : (uu.take (i - 1) ++ fnf ht (uu[i - 1]'(by omega) ++ uu[i]'(by omega)) ::
                uu.drop (i + 1))[pre.length]? = some [fg hm, fc hm] := by
              rw [List.getElem?_append_left (by rw [List.length_take]; simp [uu] at hi; omega),
                List.getElem?_take_of_lt (by omega)]
              simp only [uu]; rw [List.getElem?_append_right le_rfl]; simp
            have hl2 : (pre ++ [fg hm, .c x b hxb] :: suf)[pre.length]? =
                some [fg hm, .c x b hxb] := by
              rw [List.getElem?_append_right le_rfl]; simp
            rw [hl1, hl2] at hget
            simp only [Option.some.injEq, List.cons.injEq, FGen.c.injEq] at hget
            exact (hyb.1 hget.2.1.2).elim
  | @gcAppG pre x y hm han_s _ =>
    set uu := pre ++ [[fg hm, fc hm], [fg hm]]
    have hpre_ne : pre ≠ [] := by
      intro hp; subst hp; have := han_s.2.1 _ rfl; simp at this
    have hface : faceToks ht uu (pre.length + 2) = pre ++ [[fg hm, fc hm]] := by
      have hsp : uu = (pre ++ [[fg hm, fc hm]]) ++ [[fg hm]] := by simp [uu]
      have hpl : (pre ++ [[fg hm, fc hm]]).length + 1 = pre.length + 2 := by simp
      rw [hsp, ← hpl, faceToks_last]
    refine ⟨by simp [uu], by simp [uu], hface, fun i hi hfi => ?_⟩
    by_cases h1 : i < pre.length + 1
    · have hsp : uu = (pre ++ [[fg hm, fc hm]]) ++ [[fg hm]] := by simp [uu]
      rw [hsp, faceToks_prefix_part ht (pre ++ [[fg hm, fc hm]]) [[fg hm]] i (by simp)
        (by simp; omega)] at hfi
      have hg := congrArg List.getLast? hfi; simp at hg
    · by_cases h2 : i = pre.length + 1
      · have hilt' : i < uu.length := by rw [h2]; simp [uu]
        rcases anick_face_mid_dichotomy hvu han_u (by omega) hilt' with
          hd2 | ⟨_, _, _, _, _, hvi, _⟩
        · rw [hfi] at hd2; omega
        · have hue : uu[i]'hilt' = [fg hm] := by
            simp only [uu, h2]; rw [List.getElem_append_right (by omega)]; simp
          rw [hue] at hvi; simp at hvi
      · simp [uu] at hi; omega
  | @cgAppC pre x y hm han_s _ =>
    set uu := pre ++ [[fc hm, fg hm], [fc hm]]
    have hpre_ne : pre ≠ [] := by
      intro hp; subst hp; have := han_s.2.1 _ rfl; simp at this
    have hface : faceToks ht uu (pre.length + 2) = pre ++ [[fc hm, fg hm]] := by
      have hsp : uu = (pre ++ [[fc hm, fg hm]]) ++ [[fc hm]] := by simp [uu]
      have hpl : (pre ++ [[fc hm, fg hm]]).length + 1 = pre.length + 2 := by simp
      rw [hsp, ← hpl, faceToks_last]
    refine ⟨by simp [uu], by simp [uu], hface, fun i hi hfi => ?_⟩
    by_cases h1 : i < pre.length + 1
    · have hsp : uu = (pre ++ [[fc hm, fg hm]]) ++ [[fc hm]] := by simp [uu]
      rw [hsp, faceToks_prefix_part ht (pre ++ [[fc hm, fg hm]]) [[fc hm]] i (by simp)
        (by simp; omega)] at hfi
      have hg := congrArg List.getLast? hfi; simp at hg
    · by_cases h2 : i = pre.length + 1
      · have hilt' : i < uu.length := by rw [h2]; simp [uu]
        rcases anick_face_mid_dichotomy hvu han_u (by omega) hilt' with
          hd2 | ⟨_, _, _, _, _, _, hsub⟩
        · rw [hfi] at hd2; omega
        · have : uu[i - 1]'(by omega) = [fc hm, fg hm] := by
            simp only [uu, show i - 1 = pre.length by omega]
            rw [List.getElem_append_right le_rfl]; simp
          rcases hsub with ⟨_, _, hue, _⟩ | ⟨_, _, _, _, _, hue, _⟩ <;>
            rw [this] at hue <;> simp at hue
      · simp [uu] at hi; omega
  | @cgSplit pre suf x y b hm hxb hyb hsuf han_s =>
    set uu := pre ++ [fc hm, fg hm] :: [fc hm] :: [.c y b hyb] :: suf
    have hpre_ne : pre ≠ [] := by
      intro hp; subst hp; have := han_s.2.1 _ rfl; simp at this
    have hface : faceToks ht uu (pre.length + 2) =
        pre ++ [fc hm, fg hm] :: [.c x b hxb] :: suf := by
      have hsp : uu = (pre ++ [[fc hm, fg hm]]) ++ [fc hm] :: [.c y b hyb] :: suf := by
        simp [uu, List.append_assoc]
      have hpl : (pre ++ [[fc hm, fg hm]]).length + 1 = pre.length + 2 := by simp
      rw [hsp, ← hpl, faceToks_mid]
      have hwc : WChain ([fc hm] ++ [.c y b hyb]) :=
        List.IsChain.cons_cons rfl (List.isChain_singleton _)
      have hfnf : fnf ht ([fc hm] ++ [.c y b hyb]) = [.c x b hxb] :=
        (fnf_eq_of_fred1 hwc (.r1 (strictMu_lt hm) hyb [])).trans
          (fnf_eq_self (firr_single ht _))
      rw [hfnf]; simp [List.append_assoc]
    refine ⟨by simp [uu]; omega, by simp [uu], hface, fun i hi hfi => ?_⟩
    by_cases h1 : i < pre.length
    · rw [faceToks_prefix_part ht pre _ i hpre_ne h1] at hfi
      have hng1 : NoGToks ([fc hm] :: [.c y b hyb] :: suf) := fun w hw => by
        simp only [List.mem_cons] at hw
        rcases hw with rfl | rfl | hr
        · simp [tokHasG, FGen.isG]
        · simp [tokHasG, FGen.isG]
        · exact hsuf w hr
      have hng2 : NoGToks ([.c x b hxb] :: suf) := fun w hw => by
        rcases List.mem_cons.1 hw with rfl | hr
        · simp [tokHasG, FGen.isG]
        · exact hsuf w hr
      rcases lastGSplit_unique (by simp [tokHasG, FGen.isG]) hng1
        (by simp [tokHasG, FGen.isG]) hng2 hfi with ⟨_, _, hs⟩
      simp only [List.cons.injEq, FGen.c.injEq] at hs
      exact (hyb.1 hs.1.1.2).elim
    · by_cases h2 : i = pre.length
      · have hi0 : 0 < i := by have := List.length_pos_of_ne_nil hpre_ne; omega
        rcases anick_face_mid_dichotomy hvu han_u hi0 (by simp [uu]; omega) with
          hd2 | ⟨_, _, _, _, _, hvi, _⟩
        · rw [hfi] at hd2; omega
        · have : uu[i]'(by simp [uu]; omega) = [fc hm, fg hm] := by
            simp only [uu, h2]; rw [List.getElem_append_right le_rfl]; simp
          rw [this] at hvi; simp at hvi
      · by_cases h3 : i = pre.length + 1
        · have hilt' : i < uu.length := by rw [h3]; simp [uu]
          rcases anick_face_mid_dichotomy hvu han_u (by omega) hilt' with
            hd2 | ⟨_, _, _, _, _, _, hsub⟩
          · rw [hfi] at hd2; omega
          · have : uu[i - 1]'(by omega) = [fc hm, fg hm] := by
              simp only [uu, show i - 1 = pre.length by omega]
              rw [List.getElem_append_right le_rfl]; simp
            rcases hsub with ⟨_, _, hue, _⟩ | ⟨_, _, _, _, _, hue, _⟩ <;>
              rw [this] at hue <;> simp at hue
        · by_cases h4 : i = pre.length + 2
          · exact h4
          · by_cases h5 : i = uu.length
            · subst h5
              rw [faceToks_last_eq ht uu hvu.1] at hfi
              have hget := congrArg (fun l => l[pre.length + 1]?) hfi
              have hl1 : uu.dropLast[pre.length + 1]? = some [fc hm] := by
                rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by simp [uu])]
                simp only [uu]; rw [List.getElem?_append_right (by omega)]
                simp [show pre.length + 1 - pre.length = 1 by omega]
              have hl2 : (pre ++ [fc hm, fg hm] :: [.c x b hxb] :: suf)[pre.length + 1]? =
                  some [.c x b hxb] := by
                rw [List.getElem?_append_right (by omega)]; simp
              rw [hl1, hl2] at hget
              simp only [Option.some.injEq, List.cons.injEq, FGen.c.injEq] at hget
              exact (hyb.1 hget.1.2).elim
            · rw [faceToks_mid_getElem ht uu i (by omega) (by omega)] at hfi
              have hget := congrArg (fun l => l[pre.length + 1]?) hfi
              have hl1 : (uu.take (i - 1) ++ fnf ht (uu[i - 1]'(by omega) ++ uu[i]'(by omega)) ::
                  uu.drop (i + 1))[pre.length + 1]? = some [fc hm] := by
                rw [List.getElem?_append_left (by rw [List.length_take]; simp [uu] at hi; omega),
                  List.getElem?_take_of_lt (by omega)]
                simp only [uu]; rw [List.getElem?_append_right (by omega)]; simp
              have hl2 : (pre ++ [fc hm, fg hm] :: [.c x b hxb] :: suf)[pre.length + 1]? =
                  some [.c x b hxb] := by
                rw [List.getElem?_append_right (by omega)]; simp
              rw [hl1, hl2] at hget
              simp only [Option.some.injEq, List.cons.injEq, FGen.c.injEq] at hget
              exact (hyb.1 hget.1.2).elim

/-! #### Combined global proper Moss pairing `nfPairing` -/

private def PairRel {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (s u : List (Tok C μ)) (fi : ℕ) : Prop :=
  SpecialRel s u fi ∨ (¬ IsSpecial s ∧ M0Rel ht s u fi) ∨ AnickRel ht s u fi

private lemma pairRel_master {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) :
    (∀ (s u : List (Tok C μ)) fi, PairRel ht s u fi → (SigValid ht s ↔ SigValid ht u)) ∧
    (∀ ts : List (Tok C μ), SigValid ht ts →
      (∃ u fi, PairRel ht ts u fi) ∨ (∃ s fi, PairRel ht s ts fi)) ∧
    (∀ (s u₁ : List (Tok C μ)) fi₁ u₂ fi₂,
      SigValid ht s → PairRel ht s u₁ fi₁ → PairRel ht s u₂ fi₂ → u₁ = u₂ ∧ fi₁ = fi₂) ∧
    (∀ (s₁ u : List (Tok C μ)) fi₁ s₂ fi₂,
      SigValid ht u → PairRel ht s₁ u fi₁ → PairRel ht s₂ u fi₂ → s₁ = s₂ ∧ fi₁ = fi₂) ∧
    (∀ (t u : List (Tok C μ)) fi₁ s fi₂,
      SigValid ht t → PairRel ht t u fi₁ → PairRel ht s t fi₂ → False) ∧
    (∀ (s u : List (Tok C μ)) fi, SigValid ht s → PairRel ht s u fi →
      u.length = s.length + 1 ∧ fi ≤ u.length ∧ faceToks ht u fi = s ∧
        ∀ i ≤ u.length, faceToks ht u i = s → i = fi) := by
  rcases specialRel_disjoint_and_unique ht with ⟨hsp_l, hsp_r, hsp_d⟩
  rcases m0Rel_props ht with ⟨hm0_tot, hm0_na, hm0_l, hm0_r, hm0_d⟩
  rcases anickRel_props ht with ⟨han_tot, han_l, han_r, han_d⟩
  have hvalid : ∀ (s u : List (Tok C μ)) fi, PairRel ht s u fi → (SigValid ht s ↔ SigValid ht u) :=
    by
    rintro s u fi (hs | ⟨_, hm⟩ | ha)
    · exact ⟨fun _ => (specialRel_valid ht hs).2.1, fun _ => (specialRel_valid ht hs).1⟩
    · exact (m0Rel_valid hm).2
    · exact (anickRel_valid ha).1
  have hworld : ∀ (s u : List (Tok C μ)) fi, SigValid ht s → PairRel ht s u fi →
      (SpecialRel s u fi → IsSpecial s ∧ IsSpecial u) ∧
      (¬ IsSpecial s ∧ M0Rel ht s u fi →
        ¬ IsSpecial s ∧ ¬ IsSpecial u ∧ ¬ IsAnick ht s ∧ ¬ IsAnick ht u) ∧
      (AnickRel ht s u fi →
        ¬ IsSpecial s ∧ ¬ IsSpecial u ∧ IsAnick ht s ∧ IsAnick ht u) := by
    intro s u fi hvs _
    refine ⟨fun hs => ⟨Or.inl ⟨u, fi, hs⟩, Or.inr ⟨s, fi, hs⟩⟩,
      fun ⟨hn, hm⟩ => ⟨hn, fun hu => hn ((m0Rel_special_iff ht hm).2 hu),
        (hm0_na s u fi hm).1, (hm0_na s u fi hm).2⟩,
      fun ha => ?_⟩
    rcases (anickRel_valid ha).2 hvs with ⟨has, hau, hns, hnu, _⟩
    exact ⟨hns, hnu, has, hau⟩
  refine ⟨hvalid, ?_, ?_, ?_, ?_, ?_⟩
  · intro ts hv
    by_cases hsp : IsSpecial ts
    · rcases hsp with ⟨u, fi, hs⟩ | ⟨s, fi, hu⟩
      · exact Or.inl ⟨u, fi, Or.inl hs⟩
      · exact Or.inr ⟨s, fi, Or.inl hu⟩
    · rcases hm0_tot ts hv with han | ⟨u, fi, hm⟩ | ⟨s, fi, hm⟩
      · rcases han_tot ts hv han hsp with ⟨u, fi, ha⟩ | ⟨s, fi, ha⟩
        · exact Or.inl ⟨u, fi, Or.inr (Or.inr ha)⟩
        · exact Or.inr ⟨s, fi, Or.inr (Or.inr ha)⟩
      · exact Or.inl ⟨u, fi, Or.inr (Or.inl ⟨hsp, hm⟩)⟩
      · exact Or.inr ⟨s, fi, Or.inr (Or.inl
          ⟨fun hs => hsp ((m0Rel_special_iff ht hm).1 hs), hm⟩)⟩
  · rintro s u₁ fi₁ u₂ fi₂ hvs (h1 | ⟨hn1, h1⟩ | h1) (h2 | ⟨hn2, h2⟩ | h2)
    · exact hsp_l s u₁ fi₁ u₂ fi₂ h1 h2
    · exact (hn2 (Or.inl ⟨_, _, h1⟩)).elim
    · exact ((anickRel_valid h2).2 hvs |>.2.2.1 (Or.inl ⟨_, _, h1⟩)).elim
    · exact (hn1 (Or.inl ⟨_, _, h2⟩)).elim
    · exact hm0_l s u₁ fi₁ u₂ fi₂ h1 h2
    · exact ((hm0_na _ _ _ h1).1 ((anickRel_valid h2).2 hvs).1).elim
    · exact ((anickRel_valid h1).2 hvs |>.2.2.1 (Or.inl ⟨_, _, h2⟩)).elim
    · exact ((hm0_na _ _ _ h2).1 ((anickRel_valid h1).2 hvs).1).elim
    · exact han_l s u₁ fi₁ u₂ fi₂ h1 h2
  · intro s₁ u fi₁ s₂ fi₂ hvu hp1 hp2
    have hvs1 := (hvalid s₁ u fi₁ hp1).2 hvu
    have hvs2 := (hvalid s₂ u fi₂ hp2).2 hvu
    rcases hp1 with h1 | ⟨hn1, h1⟩ | h1 <;> rcases hp2 with h2 | ⟨hn2, h2⟩ | h2
    · exact hsp_r s₁ u fi₁ s₂ fi₂ h1 h2
    · exact (hn2 ((m0Rel_special_iff ht h2).2 (Or.inr ⟨_, _, h1⟩))).elim
    · exact ((anickRel_valid h2).2 hvs2 |>.2.2.2.1 (Or.inr ⟨_, _, h1⟩)).elim
    · exact (hn1 ((m0Rel_special_iff ht h1).2 (Or.inr ⟨_, _, h2⟩))).elim
    · exact hm0_r s₁ u fi₁ s₂ fi₂ h1 h2
    · exact ((hm0_na _ _ _ h1).2 ((anickRel_valid h2).2 hvs2).2.1).elim
    · exact ((anickRel_valid h1).2 hvs1 |>.2.2.2.1 (Or.inr ⟨_, _, h2⟩)).elim
    · exact ((hm0_na _ _ _ h2).2 ((anickRel_valid h1).2 hvs1).2.1).elim
    · exact han_r s₁ u fi₁ s₂ fi₂ h1 h2
  · intro t u fi₁ s fi₂ hvt hp1 hp2
    have hvs := (hvalid s t fi₂ hp2).2 hvt
    have hw1 := hworld t u fi₁ hvt hp1
    have hw2 := hworld s t fi₂ hvs hp2
    rcases hp1 with h1 | h1 | h1 <;> rcases hp2 with h2 | h2 | h2
    · exact hsp_d t u fi₁ s fi₂ h1 h2
    · exact (hw2.2.1 h2).2.1 (hw1.1 h1).1
    · exact (hw2.2.2 h2).2.1 (hw1.1 h1).1
    · exact (hw1.2.1 h1).1 (hw2.1 h2).2
    · exact hm0_d t u fi₁ s fi₂ h1.2 h2.2
    · exact (hw1.2.1 h1).2.2.1 (hw2.2.2 h2).2.2.2
    · exact (hw1.2.2 h1).1 (hw2.1 h2).2
    · exact (hw2.2.1 h2).2.2.2 (hw1.2.2 h1).2.2.1
    · exact han_d t u fi₁ s fi₂ h1 h2
  · rintro s u fi hvs (hs | ⟨_, hm⟩ | ha)
    · exact specialRel_unique_face ht hs
    · exact m0Rel_unique_face ht hvs hm
    · exact anickRel_unique_face ht hvs ha

private noncomputable def nfPairing {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) :
    (baseSubcomplex ht μ).Pairing :=
  let e := sigEquiv ht μ
  let hm := pairRel_master ht
  let hval := hm.1
  let htot := hm.2.1
  let hluniq := hm.2.2.1
  let hruniq := hm.2.2.2.1
  let hdisj := hm.2.2.2.2.1
  let setI : Set (baseSubcomplex ht μ).N := {x | ∃ s fi, PairRel ht s (e x).1 fi}
  let setII : Set (baseSubcomplex ht μ).N := {x | ∃ u fi, PairRel ht (e x).1 u fi}
  let toI : setII → setI := fun ⟨x, hx⟩ =>
    let u := hx.choose
    let fi := hx.choose_spec.choose
    have hpr : PairRel ht (e x).1 u fi := hx.choose_spec.choose_spec
    have hvu : SigValid ht u := (hval _ u fi hpr).1 (e x).2
    ⟨e.symm ⟨u, hvu⟩, ⟨(e x).1, fi, by simpa using hpr⟩⟩
  let toII : setI → setII := fun ⟨y, hy⟩ =>
    let s := hy.choose
    let fi := hy.choose_spec.choose
    have hpr : PairRel ht s (e y).1 fi := hy.choose_spec.choose_spec
    have hvs : SigValid ht s := (hval s _ fi hpr).2 (e y).2
    ⟨e.symm ⟨s, hvs⟩, ⟨(e y).1, fi, by simpa using hpr⟩⟩
  { I := setI
    II := setII
    inter := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and, setI, setII]
        rintro ⟨s, fi₂, h2⟩ ⟨u, fi₁, h1⟩
        exact hdisj (e x).1 u fi₁ s fi₂ (e x).2 h1 h2
    union := by
      ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, setI, setII]
      exact (htot (e x).1 (e x).2).symm
    p :=
        { toFun := toI
          invFun := toII
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext
            apply e.injective; apply Subtype.ext
            have h1 : PairRel ht (e x).1 hx.choose hx.choose_spec.choose :=
              hx.choose_spec.choose_spec
            set y : setI := toI ⟨x, hx⟩
            have hy_eq : (e y.1).1 = hx.choose := by simp [y, toI]
            have h2 : PairRel ht y.2.choose (e y.1).1 y.2.choose_spec.choose :=
              y.2.choose_spec.choose_spec
            have hvu : SigValid ht (e y.1).1 := (e y.1).2
            have heq : (e (toII y).1).1 = y.2.choose := by simp [toII]
            rw [heq]
            have h1' : PairRel ht (e x).1 (e y.1).1 hx.choose_spec.choose := by rwa [hy_eq]
            exact (hruniq _ _ _ _ _ hvu h2 h1').1
          right_inv := fun ⟨y, hy⟩ => by
            apply Subtype.ext
            apply e.injective; apply Subtype.ext
            have h1 : PairRel ht hy.choose (e y).1 hy.choose_spec.choose :=
              hy.choose_spec.choose_spec
            set x : setII := toII ⟨y, hy⟩
            have hx_eq : (e x.1).1 = hy.choose := by simp [x, toII]
            have h2 : PairRel ht (e x.1).1 x.2.choose x.2.choose_spec.choose :=
              x.2.choose_spec.choose_spec
            have hvs : SigValid ht (e x.1).1 := (e x.1).2
            have heq : (e (toI x).1).1 = x.2.choose := by simp [toI]
            rw [heq]
            have h1' : PairRel ht (e x.1).1 (e y).1 hy.choose_spec.choose := by rwa [hx_eq]
            exact (hluniq _ _ _ _ _ hvs h2 h1').1 } }

private lemma nfPairing_pairRel {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) (x : (nfPairing ht μ).II) :
    ∃ fi, PairRel ht ((sigEquiv ht μ x.1).1) ((sigEquiv ht μ ((nfPairing ht μ).p x).1).1) fi := by
  rcases x with ⟨x, hx⟩
  have hx' : ∃ u fi, PairRel ht (sigEquiv ht μ x).1 u fi := hx
  have hpr : PairRel ht (sigEquiv ht μ x).1 hx'.choose hx'.choose_spec.choose :=
    hx'.choose_spec.choose_spec
  have hvu : SigValid ht hx'.choose :=
    ((pairRel_master ht).1 _ _ _ hpr).1 (sigEquiv ht μ x).2
  have hpy : ((nfPairing ht μ).p ⟨x, hx⟩).1 = (sigEquiv ht μ).symm ⟨hx'.choose, hvu⟩ := rfl
  have heq : (sigEquiv ht μ ((nfPairing ht μ).p ⟨x, hx⟩).1).1 = hx'.choose := by
    rw [hpy]; exact congrArg Subtype.val ((sigEquiv ht μ).apply_symm_apply _)
  exact ⟨hx'.choose_spec.choose, by rwa [heq]⟩

private lemma sigEquiv_length {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) (a : (baseSubcomplex ht μ).N) :
    (sigEquiv ht μ a).1.length = a.dim := by
  change (simplexToToks a.simplex).length = a.dim
  simp [simplexToToks]

private lemma nfPairing_isProper {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) :
    (nfPairing ht μ).IsProper where
  isUniquelyCodimOneFace x := by
    rcases nfPairing_pairRel ht μ x with ⟨fi, hpr⟩
    have hvs : SigValid ht (sigEquiv ht μ x.1).1 := (sigEquiv ht μ x.1).2
    rcases (pairRel_master ht).2.2.2.2.2 _ _ fi hvs hpr with ⟨hlen, hfi, hface, huniq⟩
    have hdx : (sigEquiv ht μ x.1).1.length = x.1.dim := sigEquiv_length ht μ x.1
    have hdy : (sigEquiv ht μ ((nfPairing ht μ).p x).1).1.length =
        ((nfPairing ht μ).p x).1.dim := sigEquiv_length ht μ ((nfPairing ht μ).p x).1
    have hdim : ((nfPairing ht μ).p x).1.dim = x.1.dim + 1 := by omega
    have hpos : 0 < x.1.dim := by
      have := List.length_pos_of_ne_nil hvs.1; omega
    have hgen : ∀ (d₁ d₂ : ℕ) (hd : d₂ = d₁ + 1)
        (sx : (nerve (NFCat ht μ)).obj (op (SimplexCategory.mk d₁)))
        (sy : (nerve (NFCat ht μ)).obj (op (SimplexCategory.mk d₂)))
        (hdp : 0 < d₁) (hndx : sx ∈ (nerve (NFCat ht μ)).nonDegenerate d₁)
        (hfi' : fi ≤ d₁ + 1)
        (hfc : faceToks ht (simplexToToks sy) fi = simplexToToks sx)
        (hun : ∀ i ≤ d₁ + 1, faceToks ht (simplexToToks sy) i = simplexToToks sx → i = fi),
        SSet.S.IsUniquelyCodimOneFace (SSet.S.mk sx) (SSet.S.mk sy) := by
      rintro d _ rfl sx sy hdp hndx hfi' hfc hun
      rw [SSet.S.IsUniquelyCodimOneFace.iff]
      refine ⟨⟨fi, by omega⟩, ?_, fun j hj => ?_⟩
      · have hnd_sx := (nerve_nonDegenerate_iff (d := d) sx).1 hndx
        exact (composableArrows_eq_of_simplexToToks hdp hnd_sx
          ((simplexToToks_δ (d := d) sy ⟨fi, by omega⟩).trans hfc).symm).symm
      · apply Fin.ext
        exact hun j.1 (by omega)
          ((simplexToToks_δ (d := d) sy j).symm.trans (congrArg simplexToToks hj))
    exact hgen x.1.dim ((nfPairing ht μ).p x).1.dim hdim x.1.simplex
      ((nfPairing ht μ).p x).1.simplex hpos x.1.nonDegenerate (by omega) hface
      (fun i hi hif => huniq i (by omega) hif)

/-! #### Explicit 5-tuple `WeakRankFunction` proving regularity of `nfPairing` -/

private lemma flatten_length_eq_totalLen {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} :
    ∀ (ts : List (Tok C μ)), ts.flatten.length = totalLen ts
  | [] => rfl
  | w :: ws => by simp [totalLen_cons, flatten_length_eq_totalLen ws]

private lemma length_le_totalLen {C : Type u} [SmallCategory C] {μ : Set (Morphism C)} :
    ∀ {ts : List (Tok C μ)}, (∀ w ∈ ts, w ≠ []) → ts.length ≤ totalLen ts
  | [], _ => le_rfl
  | w :: ws, h => by
      have hw := List.length_pos_of_ne_nil (h w (.head _))
      have ih := length_le_totalLen (fun u hu => h u (.tail _ hu))
      rw [totalLen_cons, List.length_cons]; omega

private noncomputable def lastIdxP {α : Type u} (P : α → Prop) : List α → ℕ
  | [] => 0
  | a :: as =>
    let r := lastIdxP P as
    if r = 0 then @ite _ (P a) (Classical.propDecidable (P a)) 1 0 else r + 1

private lemma lastIdxP_nil {α : Type u} (P : α → Prop) : lastIdxP P [] = 0 := rfl

private lemma lastIdxP_cons {α : Type u} (P : α → Prop) (a : α) (as : List α) :
    lastIdxP P (a :: as) =
      if lastIdxP P as = 0 then @ite _ (P a) (Classical.propDecidable (P a)) 1 0
      else lastIdxP P as + 1 := rfl

private lemma lastIdxP_eq_zero_iff {α : Type u} (P : α → Prop) :
    ∀ (L : List α), lastIdxP P L = 0 ↔ ∀ a ∈ L, ¬ P a
  | [] => by simp [lastIdxP_nil]
  | a :: as => by
      classical
      rw [lastIdxP_cons]
      constructor
      · intro h x hx
        by_cases hr : lastIdxP P as = 0
        · simp only [hr, if_true] at h
          by_cases hpa : P a
          · simp [hpa] at h
          · rcases List.mem_cons.1 hx with rfl | hxr
            · exact hpa
            · exact (lastIdxP_eq_zero_iff P as).1 hr x hxr
        · simp [hr] at h
      · intro h
        have hr : lastIdxP P as = 0 :=
          (lastIdxP_eq_zero_iff P as).2 (fun x hx => h x (.tail _ hx))
        have hpa : ¬ P a := h a (.head _)
        simp [hr, hpa]

private lemma lastIdxP_le_length {α : Type u} (P : α → Prop) :
    ∀ (L : List α), lastIdxP P L ≤ L.length
  | [] => le_rfl
  | a :: as => by
      classical
      rw [lastIdxP_cons]; have ih := lastIdxP_le_length P as
      simp only [List.length_cons]
      by_cases hr : lastIdxP P as = 0
      · simp only [hr, if_true]; split_ifs <;> omega
      · simp only [hr, if_false]; omega

private lemma lastIdxP_append {α : Type u} (P : α → Prop) :
    ∀ (L₁ L₂ : List α), lastIdxP P (L₁ ++ L₂) =
      if lastIdxP P L₂ = 0 then lastIdxP P L₁ else L₁.length + lastIdxP P L₂
  | [], L₂ => by simp [lastIdxP_nil]
  | a :: as, L₂ => by
      classical
      rw [List.cons_append, lastIdxP_cons, lastIdxP_append P as L₂, List.length_cons]
      rw [show lastIdxP P (a :: as) =
        if lastIdxP P as = 0 then @ite _ (P a) (Classical.propDecidable (P a)) 1 0
        else lastIdxP P as + 1 from rfl]
      by_cases h2 : lastIdxP P L₂ = 0
      · simp only [h2, if_true]
      · simp only [h2, if_false]
        have hne : as.length + lastIdxP P L₂ ≠ 0 := by omega
        simp only [hne, if_false]; omega

private lemma lastIdxP_mem {α : Type u} (P : α → Prop) :
    ∀ {L : List α} (h : 0 < lastIdxP P L), ∃ a ∈ L, P a ∧
      L[lastIdxP P L - 1]'(by have := lastIdxP_le_length P L; omega) = a
  | [], h => by simp [lastIdxP_nil] at h
  | a :: as, h => by
      classical
      rw [lastIdxP_cons] at h
      by_cases hr : lastIdxP P as = 0
      · simp only [hr, if_true] at h
        by_cases hpa : P a
        · refine ⟨a, .head _, hpa, ?_⟩
          simp [lastIdxP_cons, hr, hpa]
        · simp [hpa] at h
      · rcases lastIdxP_mem P (L := as) (by omega) with ⟨b, hb, hpb, hget⟩
        refine ⟨b, .tail _ hb, hpb, ?_⟩
        have hidx : lastIdxP P (a :: as) - 1 = (lastIdxP P as - 1) + 1 := by
          rw [lastIdxP_cons, if_neg hr]; omega
        simp only [hidx, List.getElem_cons_succ]; exact hget

private lemma lastIdxP_tail_lt {α : Type u} (P : α → Prop) (a : α) (as : List α)
    (h : 0 < lastIdxP P (a :: as)) : lastIdxP P as < lastIdxP P (a :: as) := by
  classical
  rw [lastIdxP_cons] at h ⊢
  split_ifs at h ⊢ <;> omega

private def notPair {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (x y : C) (l : FGen C μ) : Prop :=
  (∀ h : TameLT x y, l ≠ .c x y h) ∧ (∀ hm : StrictMu μ x y, l ≠ .g x y hm)

private lemma notPair_iff {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x y : C} (hm : StrictMu μ x y) (l : FGen C μ) :
    notPair x y l ↔ l ≠ fc hm ∧ l ≠ fg hm :=
  ⟨fun h => ⟨h.1 (strictMu_lt hm), h.2 hm⟩,
   fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩

private noncomputable def lastGPair {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (fl : List (FGen C μ)) (hg : ∃ l ∈ fl, l.isG = true) : C × C := by
  have hpos : 0 < lastIdxP (fun l : FGen C μ => l.isG = true) fl := by
    by_contra h
    have h0 : lastIdxP (fun l : FGen C μ => l.isG = true) fl = 0 := by omega
    rcases hg with ⟨l, hl, hlg⟩
    exact (lastIdxP_eq_zero_iff (fun l : FGen C μ => l.isG = true) fl).1 h0 l hl hlg
  have hlt : lastIdxP (fun l : FGen C μ => l.isG = true) fl - 1 < fl.length := by
    have := lastIdxP_le_length (fun l : FGen C μ => l.isG = true) fl; omega
  exact match fl[lastIdxP (fun l : FGen C μ => l.isG = true) fl - 1]'hlt with
  | .g x y _ => (x, y)
  | .c a b _ => (a, b)

private lemma lastGPair_mem {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (fl : List (FGen C μ)) (hg : ∃ l ∈ fl, l.isG = true) :
    ∃ hm : StrictMu μ (lastGPair fl hg).1 (lastGPair fl hg).2, fg hm ∈ fl := by
  have hpos : 0 < lastIdxP (fun l : FGen C μ => l.isG = true) fl := by
    by_contra h
    rcases hg with ⟨l, hl, hlg⟩
    exact (lastIdxP_eq_zero_iff (fun l : FGen C μ => l.isG = true) fl).1 (by omega) l hl hlg
  rcases lastIdxP_mem (fun l : FGen C μ => l.isG = true) hpos with ⟨l, hl, hlg, hget⟩
  cases l with
  | c _ _ _ => simp [FGen.isG] at hlg
  | g x y hm =>
    have heq : lastGPair fl hg = (x, y) := by simp [lastGPair, hget]
    have h1 : (lastGPair fl hg).1 = x := congrArg Prod.fst heq
    have h2 : (lastGPair fl hg).2 = y := congrArg Prod.snd heq
    exact ⟨h1.symm ▸ h2.symm ▸ hm, by
      have : ∀ (x' y' : C) (e1 : x' = x) (e2 : y' = y) (hm' : StrictMu μ x' y'),
          fg hm' ∈ fl := by rintro _ _ rfl rfl _; exact hl
      exact this _ _ h1 h2 _⟩

private lemma lastGPair_eq_of_pure {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x y : C} (hm : StrictMu μ x y) {fl : List (FGen C μ)} (hg : ∃ l ∈ fl, l.isG = true)
    (hp : ∀ l ∈ fl, l = fc hm ∨ l = fg hm) :
    lastGPair fl hg = (x, y) := by
  rcases lastGPair_mem fl hg with ⟨hm', hmem⟩
  rcases hp _ hmem with hc | hge
  · cases hc
  · injection hge with hx hy; exact Prod.ext hx hy

private lemma lastGPair_append_right {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x y : C} (hm : StrictMu μ x y) (L₁ L₂ : List (FGen C μ))
    (h2 : fg hm ∈ L₂) (h2p : ∀ l ∈ L₂, l.isG = true → l = fg hm)
    (hg : ∃ l ∈ L₁ ++ L₂, l.isG = true) :
    lastGPair (L₁ ++ L₂) hg = (x, y) := by
  set P : FGen C μ → Prop := fun l => l.isG = true
  have hr2 : 0 < lastIdxP P L₂ := by
    by_contra h
    exact (lastIdxP_eq_zero_iff P L₂).1 (by omega) (fg hm) h2 rfl
  have happ : lastIdxP P (L₁ ++ L₂) = L₁.length + lastIdxP P L₂ := by
    rw [lastIdxP_append, if_neg (by omega)]
  rcases lastIdxP_mem P hr2 with ⟨l, hl, hlg, hget⟩
  have hle : l = fg hm := h2p l hl hlg
  subst hle
  have hget' : (L₁ ++ L₂)[lastIdxP P (L₁ ++ L₂) - 1]'(by
      have := lastIdxP_le_length P (L₁ ++ L₂); omega) = fg hm := by
    have hidx : lastIdxP P (L₁ ++ L₂) - 1 = L₁.length + (lastIdxP P L₂ - 1) := by omega
    simp only [hidx]
    rw [List.getElem_append_right (by omega)]
    simpa [show L₁.length + (lastIdxP P L₂ - 1) - L₁.length = lastIdxP P L₂ - 1 by omega]
      using hget
  unfold lastGPair; simp only [P] at hget'; simp [hget']

private lemma lastGPair_of_append_eq {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x y : C} (hm : StrictMu μ x y) {fl L₁ L₂ : List (FGen C μ)}
    (heq : fl = L₁ ++ L₂) (hg : ∃ l ∈ fl, l.isG = true)
    (h2 : fg hm ∈ L₂) (h2p : ∀ l ∈ L₂, l.isG = true → l = fg hm) :
    lastGPair fl hg = (x, y) := by
  subst heq; exact lastGPair_append_right hm L₁ L₂ h2 h2p hg

private lemma flatten_hasG {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ts : List (Tok C μ)} (h : HasGToks ts) : ∃ l ∈ ts.flatten, l.isG = true := by
  rcases h with ⟨w, hw, hwg⟩
  rcases List.any_eq_true.1 hwg with ⟨l, hl, hlg⟩
  exact ⟨l, List.mem_flatten.2 ⟨w, hw, hl⟩, hlg⟩

private lemma pLead_eq_zero_iff_isPure {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ts : List (Tok C μ)} (hg : ∃ l ∈ ts.flatten, l.isG = true) :
    lastIdxP (notPair (lastGPair ts.flatten hg).1 (lastGPair ts.flatten hg).2) ts.flatten = 0 ↔
      ∃ (x y : C) (hm : StrictMu μ x y), IsPure hm ts := by
  rw [lastIdxP_eq_zero_iff]
  constructor
  · intro h
    rcases lastGPair_mem ts.flatten hg with ⟨hm, _⟩
    refine ⟨_, _, hm, fun w hw l hl => ?_⟩
    have hnp := mt (notPair_iff hm l).2 (h l (List.mem_flatten.2 ⟨w, hw, hl⟩))
    by_cases h1 : l = fc hm
    · exact Or.inl h1
    · by_cases h2 : l = fg hm
      · exact Or.inr h2
      · exact (hnp ⟨h1, h2⟩).elim
  · rintro ⟨x, y, hm, hp⟩
    have hfl : ∀ l ∈ ts.flatten, l = fc hm ∨ l = fg hm := fun l hl => by
      rcases List.mem_flatten.1 hl with ⟨w, hw, hlw⟩
      exact hp w hw l hlw
    have hxy := lastGPair_eq_of_pure hm hg hfl
    intro l hl hnp
    rw [hxy, notPair_iff hm] at hnp
    rcases hfl l hl with rfl | rfl
    · exact hnp.1 rfl
    · exact hnp.2 rfl

private def IsGOdd {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (fl : List (FGen C μ)) : Prop :=
  fl.length % 3 = 1 ∧ ∃ (x y : C) (hm : StrictMu μ x y),
    ∀ k (hk : k < fl.length), fl[k]'hk = if k % 2 = 0 then fg hm else fc hm

private lemma gseqList_odd_isGOdd {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {x y : C} (hm : StrictMu μ x y) (j : ℕ) :
    IsGOdd (gseqList hm 0 (2 * j + 1)).flatten := by
  suffices ∀ n : ℕ, (gseqList hm 0 (2 * n + 1)).flatten.length = 3 * n + 1 ∧
      ∀ k (hk : k < (gseqList hm 0 (2 * n + 1)).flatten.length),
        (gseqList hm 0 (2 * n + 1)).flatten[k]'hk = if k % 2 = 0 then fg hm else fc hm by
    rcases this j with ⟨hlen, hget⟩
    exact ⟨by omega, x, y, hm, hget⟩
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [gseqList, gseqTok], fun k hk => ?_⟩
    have hk0 : k = 0 := by simp [gseqList, gseqTok] at hk; omega
    subst hk0; simp [gseqList, gseqTok]
  | succ m ih =>
    have hexp : (gseqList hm 0 (2 * (m + 1) + 1)).flatten =
        (gseqList hm 0 (2 * m + 1)).flatten ++
          (gseqTok hm (2 * m + 1) ++ gseqTok hm (2 * m + 2)) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
        gseqList_succ_right, gseqList_succ_right]
      simp [List.append_assoc]
    have htail : gseqTok hm (2 * m + 1) ++ gseqTok hm (2 * m + 2) =
        if m % 2 = 0 then [fc hm, fg hm, fc hm] else [fg hm, fc hm, fg hm] := by
      by_cases he : m % 2 = 0
      · have h1 : (2 * m + 1) % 4 = 1 := by omega
        have h2 : (2 * m + 2) % 4 = 2 := by omega
        simp [he, gseqTok, h1, h2]
      · have h1 : (2 * m + 1) % 4 = 3 := by omega
        have h2 : (2 * m + 2) % 4 = 0 := by omega
        simp only [he, if_false, gseqTok, h2, if_true]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
    have htlen : (gseqTok hm (2 * m + 1) ++ gseqTok hm (2 * m + 2)).length = 3 := by
      rw [htail]; split_ifs <;> rfl
    refine ⟨by rw [hexp, List.length_append, ih.1, htlen]; omega, fun k hk => ?_⟩
    simp only [hexp]
    by_cases hlt : k < (gseqList hm 0 (2 * m + 1)).flatten.length
    · rw [List.getElem_append_left hlt]; exact ih.2 k hlt
    · rw [List.getElem_append_right (Nat.not_lt.1 hlt)]
      have hd : k - (3 * m + 1) = 0 ∨ k - (3 * m + 1) = 1 ∨ k - (3 * m + 1) = 2 := by
        rw [hexp, List.length_append, ih.1, htlen] at hk; omega
      simp only [ih.1, htail]
      by_cases he : m % 2 = 0
      · rcases hd with h0 | h1 | h2
        · have : k % 2 = 1 := by omega
          simp [he, h0, this]
        · have : k % 2 = 0 := by omega
          simp [he, h1, this]
        · have : k % 2 = 1 := by omega
          simp [he, h2, this]
      · rcases hd with h0 | h1 | h2
        · have : k % 2 = 0 := by omega
          simp [he, h0, this]
        · have : k % 2 = 1 := by omega
          simp [he, h1, this]
        · have : k % 2 = 0 := by omega
          simp [he, h2, this]

private abbrev RankTy : Type := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

private def mkRank (a b c d e : ℕ) : RankTy :=
  toLex (a, toLex (b, toLex (c, toLex (d, e))))

private lemma mkRank_lt_1 {a₁ b₁ c₁ d₁ e₁ a₂ b₂ c₂ d₂ e₂ : ℕ} (h : a₁ < a₂) :
    mkRank a₁ b₁ c₁ d₁ e₁ < mkRank a₂ b₂ c₂ d₂ e₂ :=
  Prod.Lex.left _ _ h

private lemma mkRank_lt_2 {a b₁ c₁ d₁ e₁ b₂ c₂ d₂ e₂ : ℕ} (h : b₁ < b₂) :
    mkRank a b₁ c₁ d₁ e₁ < mkRank a b₂ c₂ d₂ e₂ :=
  Prod.Lex.right _ (Prod.Lex.left _ _ h)

private lemma mkRank_lt_3 {a b c₁ d₁ e₁ c₂ d₂ e₂ : ℕ} (h : c₁ < c₂) :
    mkRank a b c₁ d₁ e₁ < mkRank a b c₂ d₂ e₂ :=
  Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h))

private lemma mkRank_lt_4 {a b c d₁ e₁ d₂ e₂ : ℕ} (h : d₁ < d₂) :
    mkRank a b c d₁ e₁ < mkRank a b c d₂ e₂ :=
  Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h)))

private lemma mkRank_lt_5 {a b c d e₁ e₂ : ℕ} (h : e₁ < e₂) :
    mkRank a b c d e₁ < mkRank a b c d e₂ :=
  Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ h)))

private def IsSpA {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (s : List (Tok C μ)) : Prop :=
  ∃ (x y : C) (hm : StrictMu μ x y) (d : ℕ), 1 ≤ d ∧ s = cseqList hm 0 d

private def IsSpB {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (s : List (Tok C μ)) : Prop :=
  ∃ (x y : C) (hm : StrictMu μ x y) (j : ℕ), s = gseqList hm 0 (2 * j + 1)

private def IsSpC {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (s : List (Tok C μ)) : Prop :=
  ∃ (x y : C) (hm : StrictMu μ x y) (j m : ℕ),
    s = gseqList hm 0 (2 * j + 2) ++ cseqList hm (2 * j + 2) m

private noncomputable def rankToks {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (s : List (Tok C μ)) (hv : SigValid ht s) (fi : ℕ) : RankTy := by
  classical
  let fl := s.flatten
  let wlen := fl.length
  let W := if IsSpA s ∨ IsSpC s then wlen - 1 else wlen
  have hg := flatten_hasG hv.2.2.2
  let xy := lastGPair fl hg
  let pl := lastIdxP (notPair xy.1 xy.2) fl
  let lg1 := lastIdxP (fun l : FGen C μ => l.isG = true) fl
  exact
    if pl = 0 then
      if IsSpA s then mkRank W 0 1 0 0
      else if IsSpC s then mkRank W 0 2 fi 0
      else if IsSpB s then mkRank W 0 3 0 0
      else if IsGOdd fl then mkRank W 0 4 (W + 1 - fi) 0
      else mkRank W 0 0 (W + 1 - fi) 0
    else
      if IsAnick ht s then mkRank W pl lg1 0 (W + 1 - fi)
      else mkRank W pl lg1 1 (W + 1 - fi)

private lemma rankToks_fst {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (s : List (Tok C μ)) (hv : SigValid ht s) (fi : ℕ) :
    (ofLex (rankToks ht s hv fi)).1 =
      (by classical exact if IsSpA s ∨ IsSpC s then totalLen s - 1 else totalLen s) := by
  classical
  unfold rankToks
  dsimp only
  rw [flatten_length_eq_totalLen]
  split_ifs <;> rfl

private lemma rankToks_fst_le {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) (s : List (Tok C μ)) (hv : SigValid ht s) (fi : ℕ) :
    (ofLex (rankToks ht s hv fi)).1 ≤ totalLen s := by
  classical
  rw [rankToks_fst]; split_ifs <;> omega

private lemma rankToks_lt_of_fst_lt {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {x s : List (Tok C μ)} {hvx : SigValid ht x} {hvs : SigValid ht s}
    {fix fi : ℕ} (h : (ofLex (rankToks ht x hvx fix)).1 < (ofLex (rankToks ht s hvs fi)).1) :
    rankToks ht x hvx fix < rankToks ht s hvs fi :=
  Prod.Lex.left _ _ h

private lemma special_kind_disjoint {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    (ht : IsTameCategory C) {s : List (Tok C μ)} :
    ¬ (IsSpA s ∧ IsSpB s) ∧ ¬ (IsSpA s ∧ IsSpC s) ∧ ¬ (IsSpB s ∧ IsSpC s) := by
  rcases specialRel_disjoint_and_unique (μ := μ) ht with ⟨hl, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨_, _, hm₁, d, hd, rfl⟩, ⟨_, _, hm₂, j, heq⟩⟩
    have h1 := SpecialRel.spA hm₁ d hd
    have h2 : SpecialRel (cseqList hm₁ 0 d) _ (2 * j + 2) := heq ▸ SpecialRel.spB hm₂ j
    have := (hl _ _ _ _ _ h1 h2).2; omega
  · rintro ⟨⟨_, _, hm₁, d, hd, rfl⟩, ⟨_, _, hm₂, j, m, heq⟩⟩
    have h1 := SpecialRel.spA hm₁ d hd
    have h2 : SpecialRel (cseqList hm₁ 0 d) _ (2 * j + 2) := heq ▸ SpecialRel.spC hm₂ j m
    have := (hl _ _ _ _ _ h1 h2).2; omega
  · rintro ⟨⟨_, _, hm₁, j₁, rfl⟩, ⟨_, _, hm₂, j₂, m, heq⟩⟩
    have h1 := SpecialRel.spB hm₁ j₁
    have h2 : SpecialRel (gseqList hm₁ 0 (2 * j₁ + 1)) _ (2 * j₂ + 2) :=
      heq ▸ SpecialRel.spC hm₂ j₂ m
    rcases hl _ _ _ _ _ h1 h2 with ⟨hue, hfie⟩
    have hj : j₁ = j₂ := by omega
    subst hj
    have hlen := congrArg List.length hue
    simp [cseqList, gseqList, splitPair_eq] at hlen

private lemma rankToks_pure_fc_head {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {x y : C} (hm : StrictMu μ x y) {ts : List (Tok C μ)}
    (hv : SigValid ht ts) (fix : ℕ) (hp : IsPure hm ts)
    (hhd : ts.flatten.head? = some (fc hm)) :
    rankToks ht ts hv fix =
      mkRank (totalLen ts) 0 0 (totalLen ts + 1 - fix) 0 := by
  classical
  have hna : ¬ IsSpA ts := by
    rintro ⟨x', y', hm', d, hd, rfl⟩
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [Nat.add_comm 1 d', cseqList, gseqList_succ_left] at hhd
    simp [gseqTok] at hhd
  have hnb : ¬ IsSpB ts := by
    rintro ⟨x', y', hm', j, rfl⟩
    rw [gseqList_succ_left] at hhd; simp [gseqTok] at hhd
  have hnc : ¬ IsSpC ts := by
    rintro ⟨x', y', hm', j, m, rfl⟩
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, gseqList_succ_left] at hhd
    simp [gseqTok] at hhd
  have hng : ¬ IsGOdd ts.flatten := by
    rintro ⟨_, x', y', hm', hget⟩
    cases hfl : ts.flatten with
    | nil => simp [hfl] at hhd
    | cons l₀ ls =>
      have h0 := hget 0 (by simp [hfl])
      simp only [hfl, List.getElem_cons_zero, Nat.zero_mod, if_true] at h0
      simp only [hfl, List.head?_cons, Option.some.injEq] at hhd
      rw [hhd] at h0; cases h0
  have hpl : lastIdxP (notPair (lastGPair ts.flatten (flatten_hasG hv.2.2.2)).1
      (lastGPair ts.flatten (flatten_hasG hv.2.2.2)).2) ts.flatten = 0 :=
    (pLead_eq_zero_iff_isPure _).2 ⟨x, y, hm, hp⟩
  unfold rankToks; dsimp only
  rw [flatten_length_eq_totalLen]
  simp [hpl, hna, hnb, hnc, hng]

private lemma isPure_faceToks_mid {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {x y : C} (hm : StrictMu μ x y) {py : List (Tok C μ)}
    (hp : IsPure hm py) {i : ℕ} (hi0 : 0 < i) (hilt : i < py.length) :
    IsPure hm (faceToks ht py i) := by
  rw [faceToks_mid_getElem ht py i hi0 hilt]
  intro w hw
  simp only [List.mem_append, List.mem_cons] at hw
  rcases hw with ht1 | rfl | hd1
  · exact hp w (List.mem_of_mem_take ht1)
  · refine fnf_subset_pair hm fun l hl => ?_
    rcases List.mem_append.1 hl with h1 | h2
    · exact hp _ (List.getElem_mem _) l h1
    · exact hp _ (List.getElem_mem _) l h2
  · exact hp w (List.mem_of_mem_drop hd1)

private lemma rankToks_step_lt {C : Type u} [SmallCategory C] {μ : Set (Morphism C)}
    {ht : IsTameCategory C} {s py x px : List (Tok C μ)} {fi fix i : ℕ}
    (hvs : SigValid ht s) (hpr : PairRel ht s py fi)
    (hi : i ≤ py.length) (hne : i ≠ fi) (hx_eq : x = faceToks ht py i)
    (hvx : SigValid ht x) (hprx : PairRel ht x px fix) :
    rankToks ht x hvx fix < rankToks ht s hvs fi := by
  classical
  rcases pairRel_master ht with ⟨hval, _, _, _, hdisj, _⟩
  have hvpy : SigValid ht py := (hval s py fi hpr).1 hvs
  have hnot_I : ∀ {s₀ fi₀}, PairRel ht s₀ x fi₀ → False := fun h0 =>
    hdisj x px fix _ _ hvx hprx h0
  have hlt_of_tot : totalLen x < (ofLex (rankToks ht s hvs fi)).1 →
      rankToks ht x hvx fix < rankToks ht s hvs fi := fun h =>
    rankToks_lt_of_fst_lt ((rankToks_fst_le ht x hvx fix).trans_lt h)
  rcases hpr with hsp | ⟨hnsp, hm0⟩ | han_rel
  · cases hsp with
    | @spA a b hm d hd =>
      have hspA : IsSpA (cseqList hm 0 d) := ⟨a, b, hm, d, hd, rfl⟩
      rcases special_kind_disjoint ht (s := cseqList hm 0 d) with ⟨hnAB, hnAC, _⟩
      have hpl_s : lastIdxP (notPair (lastGPair (cseqList hm 0 d).flatten
          (flatten_hasG hvs.2.2.2)).1 (lastGPair (cseqList hm 0 d).flatten
          (flatten_hasG hvs.2.2.2)).2) (cseqList hm 0 d).flatten = 0 :=
        (pLead_eq_zero_iff_isPure _).2 ⟨a, b, hm, gseqList_pure hm 3 d⟩
      set Ws := totalLen (cseqList hm 0 d) - 1
      have hrs : rankToks ht (cseqList hm 0 d) hvs 0 = mkRank Ws 0 1 0 0 := by
        unfold rankToks; dsimp only; rw [flatten_length_eq_totalLen]; simp [hpl_s, hspA, Ws]
      have hpy_tot : totalLen ([fc hm] :: cseqList hm 0 d) = totalLen (cseqList hm 0 d) + 1 := by
        simp [totalLen_cons]; omega
      have hs_ge2 : 2 ≤ totalLen (cseqList hm 0 d) := by
        obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
        rw [Nat.add_comm 1 d', cseqList, gseqList_succ_left, totalLen_cons]
        exact Nat.le_add_right 2 _
      have hi0 : 0 < i := by omega
      by_cases hilast : i = d + 1
      · exfalso
        have hdl : ([fc hm] :: cseqList hm 0 d).dropLast = [fc hm] :: cseqList hm 0 (d - 1) := by
          obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
          rw [Nat.add_comm 1 d', cseqList, gseqList_succ_right, show d' + 1 - 1 = d' by omega]
          change ([fc hm] :: (cseqList hm 0 d' ++ [gseqTok hm (3 + d')])).dropLast = _
          rw [← List.cons_append, List.dropLast_append_of_ne_nil (by simp),
            List.dropLast_singleton, List.append_nil]
        have hxe : x = [fc hm] :: cseqList hm 0 (d - 1) := by
          rw [hx_eq, hilast, show d + 1 = ([fc hm] :: cseqList hm 0 d).length by
            simp [cseqList, gseqList], faceToks_last_eq ht _ (by simp), hdl]
        by_cases hd1 : d = 1
        · subst hd1; simp [cseqList, gseqList] at hxe
          rcases hvx.2.2.2 with ⟨w, hw, hwg⟩
          rw [hxe, List.mem_singleton] at hw; subst hw; simp [tokHasG, FGen.isG] at hwg
        · exact hnot_I (Or.inl (hxe.symm ▸ SpecialRel.spA hm (d - 1) (by omega)))
      · have hilt : i < ([fc hm] :: cseqList hm 0 d).length := by
          simp [cseqList, gseqList] at hi ⊢; omega
        have hpy_eq : [fc hm] :: cseqList hm 0 d = gseqList hm 2 (d + 1) := by
          rw [gseqList_succ_left]; rfl
        have hxtot : totalLen x = Ws := by
          rw [hx_eq]
          have hm1 := faceToks_totalLen_mid ht (gseqList hm 2 (d + 1)) i hi0
            (hpy_eq ▸ hilt)
          have hg1 : (gseqList hm 2 (d + 1))[i - 1]'(by
              have : i < d + 1 := by simpa [cseqList, gseqList] using hilt
              simp [gseqList]; omega) =
              gseqTok hm (2 + (i - 1)) := by simp [gseqList]
          have hg2 : (gseqList hm 2 (d + 1))[i]'(hpy_eq ▸ hilt) =
              gseqTok hm (2 + (i - 1) + 1) := by
            simp [gseqList, show 2 + (i - 1) + 1 = 2 + i by omega]
          have hfl := gseqTok_fnf_adj_length ht hm (2 + (i - 1))
          rw [hg1, hg2] at hm1
          rw [← hpy_eq, hpy_tot] at hm1; omega
        have hpure_x : IsPure hm x := by
          rw [hx_eq, hpy_eq]
          exact isPure_faceToks_mid hm (gseqList_pure hm 2 (d + 1)) hi0 (hpy_eq ▸ hilt)
        have hhd_x : x.flatten.head? = some (fc hm) := by
          rw [hx_eq, hpy_eq, faceToks_mid_getElem ht _ i hi0 (hpy_eq ▸ hilt)]
          by_cases hi1 : i = 1
          · subst hi1; simp only [Nat.sub_self, List.take_zero, List.nil_append,
              List.flatten_cons]
            have hfnf : fnf ht ((gseqList hm 2 (d + 1))[0]'(by simp [gseqList]) ++
                (gseqList hm 2 (d + 1))[1]'(by simp [gseqList]; omega)) = [fc hm] := by
              simpa [gseqList] using gseqTok_fnf_adj ht hm 2
            rw [hfnf]; rfl
          · have htk : (gseqList hm 2 (d + 1)).take (i - 1) =
                [fc hm] :: (cseqList hm 0 d).take (i - 2) := by
              rw [← hpy_eq, show i - 1 = (i - 2) + 1 by omega]; rfl
            simp [htk]
        rw [rankToks_pure_fc_head hm hvx fix hpure_x hhd_x, hxtot, hrs]
        exact mkRank_lt_3 (by omega)
    | @spC a b hm j m =>
      set ss := gseqList hm 0 (2 * j + 2) ++ cseqList hm (2 * j + 2) m
      set uu := gseqList hm 0 (2 * j) ++ splitPair hm j ++ cseqList hm (2 * j + 1) (m + 1)
      have hspC : IsSpC ss := ⟨a, b, hm, j, m, rfl⟩
      rcases special_kind_disjoint ht (s := ss) with ⟨_, hnAC, _⟩
      have hna_s : ¬ IsSpA ss := fun ha => hnAC ⟨ha, hspC⟩
      have hpure_s : IsPure hm ss := fun w hw => by
        rcases List.mem_append.1 hw with h1 | h2
        · exact gseqList_pure hm 0 _ w h1
        · exact gseqList_pure hm _ _ w h2
      have hpl_s : lastIdxP (notPair (lastGPair ss.flatten (flatten_hasG hvs.2.2.2)).1
          (lastGPair ss.flatten (flatten_hasG hvs.2.2.2)).2) ss.flatten = 0 :=
        (pLead_eq_zero_iff_isPure _).2 ⟨a, b, hm, hpure_s⟩
      set Ws := totalLen ss - 1
      have hrs : rankToks ht ss hvs (2 * j + 2) = mkRank Ws 0 2 (2 * j + 2) 0 := by
        unfold rankToks; dsimp only; rw [flatten_length_eq_totalLen]; simp [hpl_s, hna_s, hspC, Ws]
      have hs_ge3 : 3 ≤ totalLen ss := by
        have hgl : gseqList hm 0 (2 * j + 2) =
            gseqList hm 0 (2 * j) ++ [gseqTok hm (2 * j), gseqTok hm (2 * j + 1)] := by
          rw [show 2 * j + 2 = 2 * j + 1 + 1 by omega, gseqList_succ_right, gseqList_succ_right]
          simp [List.append_assoc]
        have h1 : (gseqTok hm (2 * j)).length = 1 := by
          rw [gseqTok_length]; simp [show (2 * j) % 2 = 0 by omega]
        have h2 : (gseqTok hm (2 * j + 1)).length = 2 := by
          rw [gseqTok_length]; simp [show (2 * j + 1) % 2 = 1 by omega]
        simp only [ss, hgl, totalLen_append, totalLen_cons, totalLen_nil]; omega
      have huu_tot : totalLen uu = totalLen ss := by
        have hgl : gseqList hm 0 (2 * j + 2) =
            gseqList hm 0 (2 * j) ++ [gseqTok hm (2 * j), gseqTok hm (2 * j + 1)] := by
          rw [show 2 * j + 2 = 2 * j + 1 + 1 by omega, gseqList_succ_right, gseqList_succ_right]
          simp [List.append_assoc]
        have hcl : cseqList hm (2 * j + 1) (m + 1) =
            cseqTok hm (2 * j + 1) :: cseqList hm (2 * j + 2) m := by
          exact gseqList_succ_left hm (2 * j + 1 + 3) m
        have h1 : (gseqTok hm (2 * j)).length = 1 := by
          rw [gseqTok_length]; simp [show (2 * j) % 2 = 0 by omega]
        have h2 : (gseqTok hm (2 * j + 1)).length = 2 := by
          rw [gseqTok_length]; simp [show (2 * j + 1) % 2 = 1 by omega]
        have h3 : (cseqTok hm (2 * j + 1)).length = 1 := by
          rw [cseqTok, gseqTok_length]; simp [show (2 * j + 1 + 3) % 2 = 0 by omega]
        have h4 : totalLen (splitPair hm j) = 2 := by
          unfold splitPair; split_ifs <;> rfl
        simp only [ss, uu, hgl, hcl, totalLen_append, totalLen_cons, totalLen_nil, h1, h2, h3, h4]
        omega
      have huu_len : uu.length = 2 * j + m + 3 := by
        simp [uu, gseqList, cseqList, splitPair_eq]; omega
      have hpure_u : IsPure hm uu := by
        intro w hw; simp only [uu, splitPair_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with (h1 | rfl | rfl) | h2
        · exact gseqList_pure hm 0 _ w h1
        · rw [splitFst_eq_gseq]; exact gseqTok_pure hm _
        · rw [splitSnd_eq_gseq]; exact gseqTok_pure hm _
        · exact gseqList_pure hm _ _ w h2
      by_cases hi0 : i = 0
      · subst hi0
        cases j with
        | zero =>
          have hu0 : uu = [fg hm] :: [fc hm] :: cseqList hm 1 (m + 1) := by
            simp [uu, gseqList, splitPair]
          have hxe : x = [fc hm] :: cseqList hm 1 (m + 1) := by rw [hx_eq, hu0]; rfl
          have hxtot : totalLen x = Ws := by
            have : totalLen uu = 1 + totalLen x := by rw [hu0, hxe, totalLen_cons]; rfl
            omega
          have hpure_x : IsPure hm x := fun w hw => hpure_u w (hu0 ▸ hxe ▸ .tail _ hw)
          rw [rankToks_pure_fc_head hm hvx fix hpure_x (by simp [hxe]), hxtot, hrs]
          exact mkRank_lt_3 (by omega)
        | succ j' =>
          have hu0 : uu = [fg hm] :: [fc hm, fg hm] ::
              (gseqList hm 2 (2 * j') ++ splitPair hm (j' + 1) ++
                cseqList hm (2 * (j' + 1) + 1) (m + 1)) := by
            simp only [uu, show 2 * (j' + 1) = (2 * j') + 1 + 1 by omega]
            rw [gseqList_succ_left, gseqList_succ_left]; simp [gseqTok, List.append_assoc]
          have hxe : x = [fc hm, fg hm] ::
              (gseqList hm 2 (2 * j') ++ splitPair hm (j' + 1) ++
                cseqList hm (2 * (j' + 1) + 1) (m + 1)) := by rw [hx_eq, hu0]; rfl
          have hxtot : totalLen x = Ws := by
            have : totalLen uu = 1 + totalLen x := by rw [hu0, hxe, totalLen_cons]; rfl
            omega
          have hpure_x : IsPure hm x := fun w hw => hpure_u w (hu0 ▸ hxe ▸ .tail _ hw)
          rw [rankToks_pure_fc_head hm hvx fix hpure_x (by simp [hxe]), hxtot, hrs]
          exact mkRank_lt_3 (by omega)
      · by_cases hi1 : i ≤ 2 * j
        · apply hlt_of_tot
          have hfst : (ofLex (rankToks ht ss hvs (2 * j + 2))).1 = Ws := by rw [hrs]; rfl
          rw [hfst, hx_eq]
          have hm1 := faceToks_totalLen_mid ht uu i (by omega) (by omega)
          have hg1 : uu[i - 1]'(by omega) = gseqTok hm (i - 1) := by
            simp only [uu, List.append_assoc]
            rw [List.getElem_append_left (by simp [gseqList]; omega)]; simp [gseqList]
          have hg2 : uu[i]'(by omega) = gseqTok hm i := by
            simp only [uu, List.append_assoc, splitPair_eq]
            by_cases hlt : i < 2 * j
            · rw [List.getElem_append_left (by simp [gseqList]; omega)]; simp [gseqList]
            · have he : i = 2 * j := by omega
              subst he; rw [List.getElem_append_right (by simp [gseqList])]
              simp [gseqList, splitFst_eq_gseq]
          have h1l := congrArg List.length hg1
          have h2l : (uu[i]'(by omega)).length = (gseqTok hm ((i - 1) + 1)).length := by
            rw [hg2, show i - 1 + 1 = i by omega]
          have hfl : (fnf ht (uu[i - 1]'(by omega) ++ uu[i]'(by omega))).length =
              (fnf ht (gseqTok hm (i - 1) ++ gseqTok hm ((i - 1) + 1))).length := by
            rw [hg1, hg2, show i - 1 + 1 = i by omega]
          have := gseqTok_fnf_adj_length ht hm (i - 1); omega
        · by_cases hi2 : i = 2 * j + 1
          · have hxe : x = gseqList hm 0 (2 * j) ++ cseqList hm (2 * j) (m + 2) := by
              rw [hx_eq, hi2]
              have hsp' : uu = gseqList hm 0 (2 * j) ++
                  splitFst hm j :: splitSnd hm j :: cseqList hm (2 * j + 1) (m + 1) := by
                simp [uu, splitPair_eq, List.append_assoc]
              have hlen_g : (gseqList hm 0 (2 * j)).length + 1 = 2 * j + 1 := by simp [gseqList]
              rw [hsp', ← hlen_g, faceToks_mid, split_merge_eq_cseq,
                fnf_eq_self (gseqTok_ok ht hm _).2.2]
              congr 1
              rw [show (gseqList hm 0 (2 * j)).length = 2 * j by simp [gseqList]]
              exact (gseqList_succ_left hm (2 * j + 3) (m + 1)).symm
            have hxtot : totalLen x = totalLen ss := by
              have hcl : cseqList hm (2 * j) (m + 2) =
                  cseqTok hm (2 * j) :: cseqList hm (2 * j + 1) (m + 1) :=
                gseqList_succ_left hm (2 * j + 3) (m + 1)
              have hc2 : (cseqTok hm (2 * j)).length = 2 := by
                rw [cseqTok, gseqTok_length]; simp [show (2 * j + 3) % 2 = 1 by omega]
              have hsp2 : totalLen (splitPair hm j) = 2 := by
                unfold splitPair; split_ifs <;> rfl
              rw [← huu_tot, hxe, hcl]
              simp [uu, totalLen_append, totalLen_cons, hc2, hsp2]
            have hpl_x : lastIdxP (notPair (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).1
                (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).2) x.flatten = 0 :=
              (pLead_eq_zero_iff_isPure _).2 ⟨a, b, hm, by
                rw [hxe]; intro w hw; rcases List.mem_append.1 hw with h1 | h2
                · exact gseqList_pure hm 0 _ w h1
                · exact gseqList_pure hm _ _ w h2⟩
            cases j with
            | zero =>
              have hxa : IsSpA x := ⟨a, b, hm, m + 2, by omega, by simpa [gseqList] using hxe⟩
              have hrx : rankToks ht x hvx fix = mkRank Ws 0 1 0 0 := by
                unfold rankToks; dsimp only; rw [flatten_length_eq_totalLen]
                simp [hpl_x, hxa, hxtot, Ws]
              rw [hrx, hrs]; exact mkRank_lt_3 (by omega)
            | succ j' =>
              have hxe' : x = gseqList hm 0 (2 * j' + 2) ++ cseqList hm (2 * j' + 2) (m + 2) := by
                simpa [show 2 * (j' + 1) = 2 * j' + 2 by omega] using hxe
              have hxc : IsSpC x := ⟨a, b, hm, j', m + 2, hxe'⟩
              have hnxa : ¬ IsSpA x := fun ha => (special_kind_disjoint ht).2.1 ⟨ha, hxc⟩
              have hfix : fix = 2 * j' + 2 := by
                have hsp_x : PairRel ht x _ (2 * j' + 2) := Or.inl (hxe' ▸ SpecialRel.spC hm j' _)
                exact ((pairRel_master ht).2.2.1 x _ _ _ _ hvx hprx hsp_x).2
              have hrx : rankToks ht x hvx fix = mkRank Ws 0 2 (2 * j' + 2) 0 := by
                unfold rankToks; dsimp only; rw [flatten_length_eq_totalLen]
                simp [hpl_x, hnxa, hxc, hxtot, hfix, Ws]
              rw [hrx, hrs]; exact mkRank_lt_4 (by omega)
          · by_cases hilast : i = 2 * j + m + 3
            · exfalso
              have hdl : uu.dropLast = gseqList hm 0 (2 * j) ++ splitPair hm j ++
                  cseqList hm (2 * j + 1) m := by
                have hcl : cseqList hm (2 * j + 1) (m + 1) =
                    cseqList hm (2 * j + 1) m ++ [gseqTok hm (2 * j + 1 + 3 + m)] :=
                  gseqList_succ_right hm (2 * j + 1 + 3) m
                simp only [uu, hcl, ← List.append_assoc]
                rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
                  List.dropLast_singleton, List.append_nil]
              have hxe : x = gseqList hm 0 (2 * j) ++ splitPair hm j ++
                  cseqList hm (2 * j + 1) m := by
                rw [hx_eq, hilast, ← huu_len, faceToks_last_eq ht uu hvpy.1, hdl]
              cases m with
              | zero =>
                have h0 : cseqList hm (2 * j + 1) 0 = [] := rfl
                rw [h0, List.append_nil] at hxe
                exact hnot_I (Or.inl (hxe.symm ▸ SpecialRel.spB hm j))
              | succ m' =>
                exact hnot_I (Or.inl (hxe.symm ▸ SpecialRel.spC hm j m'))
            · apply hlt_of_tot
              have hfst : (ofLex (rankToks ht ss hvs (2 * j + 2))).1 = Ws := by rw [hrs]; rfl
              rw [hfst, hx_eq]
              have hm1 := faceToks_totalLen_mid ht uu i (by omega) (by omega)
              have hplen : (gseqList hm 0 (2 * j) ++ splitPair hm j).length = 2 * j + 2 := by
                simp [gseqList, splitPair_eq]
              have hg1 : uu[i - 1]'(by omega) = gseqTok hm (i + 1) := by
                simp only [uu]
                rw [List.getElem_append_right (by rw [hplen]; omega)]
                simp only [cseqList, gseqList, List.getElem_map, List.getElem_range]
                have hi_ge : 2 * j + 3 ≤ i := by omega
                congr 1
                have heq_len : (List.map (fun r => gseqTok hm r) (List.range (2 * j)) ++
                    splitPair hm j).length = 2 * j + 2 := by simp [splitPair_eq]
                simp only [Nat.zero_add, heq_len]
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi_ge
                have hsub : 2 * j + 3 + r - 1 - (2 * j + 2) = r := by
                  have e1 : 2 * j + 3 + r = (2 * j + 2 + r) + 1 :=
                    Nat.add_right_comm (2 * j + 2) 1 r
                  rw [e1, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
                rw [hsub]; ring
              have hg2 : uu[i]'(by omega) = gseqTok hm (i + 1 + 1) := by
                simp only [uu]
                rw [List.getElem_append_right (by rw [hplen]; omega)]
                simp only [cseqList, gseqList, List.getElem_map, List.getElem_range]
                have hi_ge : 2 * j + 3 ≤ i := by omega
                congr 1
                have heq_len : (List.map (fun r => gseqTok hm r) (List.range (2 * j)) ++
                    splitPair hm j).length = 2 * j + 2 := by simp [splitPair_eq]
                simp only [Nat.zero_add, heq_len]
                obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi_ge
                have hsub : 2 * j + 3 + r - (2 * j + 2) = r + 1 := by
                  have e1 : 2 * j + 3 + r = (2 * j + 2) + (r + 1) :=
                    Nat.add_assoc (2 * j + 2) 1 r |>.trans (congrArg _ (Nat.add_comm 1 r))
                  rw [e1, Nat.add_sub_cancel_left]
                rw [hsub]; ring
              rw [hg1, hg2] at hm1
              have := gseqTok_fnf_adj_length ht hm (i + 1); omega
    | @spB a b hm j =>
      set ss := gseqList hm 0 (2 * j + 1)
      set uu := gseqList hm 0 (2 * j) ++ splitPair hm j
      have hspB : IsSpB ss := ⟨a, b, hm, j, rfl⟩
      rcases special_kind_disjoint ht (s := ss) with ⟨hnAB, _, hnBC⟩
      have hna_s : ¬ IsSpA ss := fun ha => hnAB ⟨ha, hspB⟩
      have hnc_s : ¬ IsSpC ss := fun hc => hnBC ⟨hspB, hc⟩
      have hpl_s : lastIdxP (notPair (lastGPair ss.flatten (flatten_hasG hvs.2.2.2)).1
          (lastGPair ss.flatten (flatten_hasG hvs.2.2.2)).2) ss.flatten = 0 :=
        (pLead_eq_zero_iff_isPure _).2 ⟨a, b, hm, gseqList_pure hm 0 _⟩
      set Ws := totalLen ss
      have hrs : rankToks ht ss hvs (2 * j + 2) = mkRank Ws 0 3 0 0 := by
        unfold rankToks; dsimp only; rw [flatten_length_eq_totalLen]
        simp [hpl_s, hna_s, hnc_s, hspB, Ws]
      have huu_tot : totalLen uu = Ws + 1 := by
        have hgl : ss = gseqList hm 0 (2 * j) ++ [gseqTok hm (2 * j)] := by
          simp [ss, gseqList_succ_right]
        have h1 : (gseqTok hm (2 * j)).length = 1 := by
          rw [gseqTok_length]; simp [show (2 * j) % 2 = 0 by omega]
        have h2 : totalLen (splitPair hm j) = 2 := by unfold splitPair; split_ifs <;> rfl
        have hws' : Ws = totalLen (gseqList hm 0 (2 * j)) + 1 := by
          change totalLen ss = _; rw [hgl, totalLen_append, totalLen_cons, totalLen_nil, h1]
        change totalLen (gseqList hm 0 (2 * j) ++ splitPair hm j) = _
        rw [totalLen_append, h2, hws']
      have huu_len : uu.length = 2 * j + 2 := by simp [uu, gseqList, splitPair_eq]
      have hpure_u : IsPure hm uu := by
        intro w hw; simp only [uu, splitPair_eq, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with h1 | rfl | rfl
        · exact gseqList_pure hm 0 _ w h1
        · rw [splitFst_eq_gseq]; exact gseqTok_pure hm _
        · rw [splitSnd_eq_gseq]; exact gseqTok_pure hm _
      by_cases hi0 : i = 0
      · subst hi0
        cases j with
        | zero =>
          have hxe : x = [[fc hm]] := by rw [hx_eq]; rfl
          rcases hvx.2.2.2 with ⟨w, hw, hwg⟩
          rw [hxe, List.mem_singleton] at hw; subst hw; simp [tokHasG, FGen.isG] at hwg
        | succ j' =>
          have hu0 : uu = [fg hm] :: [fc hm, fg hm] ::
              (gseqList hm 2 (2 * j') ++ splitPair hm (j' + 1)) := by
            simp only [uu, show 2 * (j' + 1) = (2 * j') + 1 + 1 by omega]
            rw [gseqList_succ_left, gseqList_succ_left]; simp [gseqTok]
          have hxe : x = [fc hm, fg hm] :: (gseqList hm 2 (2 * j') ++ splitPair hm (j' + 1)) := by
            rw [hx_eq, hu0]; rfl
          have hxtot : totalLen x = Ws := by
            have : totalLen uu = 1 + totalLen x := by rw [hu0, hxe, totalLen_cons]; rfl
            omega
          have hpure_x : IsPure hm x := fun w hw => hpure_u w (hu0 ▸ hxe ▸ .tail _ hw)
          rw [rankToks_pure_fc_head hm hvx fix hpure_x (by simp [hxe]), hxtot, hrs]
          exact mkRank_lt_3 (by omega)
      · by_cases hi1 : i ≤ 2 * j
        · apply hlt_of_tot
          have hfst : (ofLex (rankToks ht ss hvs (2 * j + 2))).1 = Ws := by rw [hrs]; rfl
          rw [hfst, hx_eq]
          have hm1 := faceToks_totalLen_mid ht uu i (by omega) (by omega)
          have hg1 : uu[i - 1]'(by omega) = gseqTok hm (i - 1) := by
            simp only [uu]; rw [List.getElem_append_left (by simp [gseqList]; omega)]
            simp [gseqList]
          have hg2 : uu[i]'(by omega) = gseqTok hm i := by
            simp only [uu, splitPair_eq]
            by_cases hlt : i < 2 * j
            · rw [List.getElem_append_left (by simp [gseqList]; omega)]; simp [gseqList]
            · have he : i = 2 * j := by omega
              subst he; rw [List.getElem_append_right (by simp [gseqList])]
              simp [gseqList, splitFst_eq_gseq]
          have h1l := congrArg List.length hg1
          have h2l : (uu[i]'(by omega)).length = (gseqTok hm ((i - 1) + 1)).length := by
            rw [hg2, show i - 1 + 1 = i by omega]
          have hfl : (fnf ht (uu[i - 1]'(by omega) ++ uu[i]'(by omega))).length =
              (fnf ht (gseqTok hm (i - 1) ++ gseqTok hm ((i - 1) + 1))).length := by
            rw [hg1, hg2, show i - 1 + 1 = i by omega]
          have := gseqTok_fnf_adj_length ht hm (i - 1); omega
        · have hi2 : i = 2 * j + 1 := by omega
          have hxe : x = gseqList hm 0 (2 * j) ++ [cseqTok hm (2 * j)] := by
            rw [hx_eq, hi2]
            have hsp' : uu = gseqList hm 0 (2 * j) ++ splitFst hm j :: splitSnd hm j :: [] := by
              simp [uu, splitPair_eq]
            have hlen_g : (gseqList hm 0 (2 * j)).length + 1 = 2 * j + 1 := by simp [gseqList]
            rw [hsp', ← hlen_g, faceToks_mid, split_merge_eq_cseq,
              fnf_eq_self (gseqTok_ok ht hm _).2.2]
          have hxtot : totalLen x = Ws + 1 := by
            have hc2 : (cseqTok hm (2 * j)).length = 2 := by
              rw [cseqTok, gseqTok_length]; simp [show (2 * j + 3) % 2 = 1 by omega]
            have hsp2 : totalLen (splitPair hm j) = 2 := by unfold splitPair; split_ifs <;> rfl
            rw [hxe]; have := huu_tot
            simp only [uu, totalLen_append, totalLen_cons, totalLen_nil, hc2, hsp2] at this ⊢
            omega
          have hpl_x : lastIdxP (notPair (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).1
              (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).2) x.flatten = 0 :=
            (pLead_eq_zero_iff_isPure _).2 ⟨a, b, hm, by
              rw [hxe]; intro w hw; simp at hw; rcases hw with h1 | rfl
              · exact gseqList_pure hm 0 _ w h1
              · exact gseqTok_pure hm _⟩
          cases j with
          | zero =>
            have hxa : IsSpA x := ⟨a, b, hm, 1, le_rfl, by simpa [cseqList, gseqList] using hxe⟩
            have hrx : rankToks ht x hvx fix = mkRank Ws 0 1 0 0 := by
              unfold rankToks; dsimp only; rw [flatten_length_eq_totalLen]
              simp [hpl_x, hxa, hxtot]
            rw [hrx, hrs]; exact mkRank_lt_3 (by omega)
          | succ j' =>
            have hxc : IsSpC x := ⟨a, b, hm, j', 1, by
              rw [hxe, show 2 * (j' + 1) = 2 * j' + 2 by omega]
              simp [cseqList, gseqList]⟩
            have hnxa : ¬ IsSpA x := fun ha => (special_kind_disjoint ht).2.1 ⟨ha, hxc⟩
            have hrx : rankToks ht x hvx fix = mkRank Ws 0 2 fix 0 := by
              unfold rankToks; dsimp only; rw [flatten_length_eq_totalLen]
              simp [hpl_x, hnxa, hxc, hxtot]
            rw [hrx, hrs]; exact mkRank_lt_3 (by omega)
  · have hfl_py : s.flatten = py.flatten := (m0Rel_valid hm0).1
    have hna_s : ¬ IsSpA s := fun ⟨_, _, hm, d, hd, he⟩ =>
      hnsp (Or.inl ⟨_, _, he ▸ SpecialRel.spA hm d hd⟩)
    have hnb_s : ¬ IsSpB s := fun ⟨_, _, hm, j, he⟩ =>
      hnsp (Or.inl ⟨_, _, he ▸ SpecialRel.spB hm j⟩)
    have hnc_s : ¬ IsSpC s := fun ⟨_, _, hm, j, m, he⟩ =>
      hnsp (Or.inl ⟨_, _, he ▸ SpecialRel.spC hm j m⟩)
    have hnan_s : ¬ IsAnick ht s := ((m0Rel_props ht).2.1 s py fi hm0).1
    set Ws := totalLen s
    have hWs_s : (ofLex (rankToks ht s hvs fi)).1 = Ws := by
      rw [rankToks_fst]; simp [hna_s, hnc_s, Ws]
    have hpy_tot : totalLen py = Ws := by
      rw [← flatten_length_eq_totalLen, ← hfl_py, flatten_length_eq_totalLen]
    have hWs_pos : 0 < Ws := by
      have := length_le_totalLen (ts := s) (fun w hw => (hvs.2.1 w hw).1)
      have := List.length_pos_of_ne_nil hvs.1; omega
    have htot_le : totalLen x ≤ Ws := by
      rw [hx_eq, ← hpy_tot]; exact faceToks_totalLen_le ht py hvpy.2.1 hvpy.2.2.1 i hi
    by_cases hlt : totalLen x < Ws
    · exact hlt_of_tot (hWs_s ▸ hlt)
    · have hxtot : totalLen x = Ws := by omega
      have hi0 : 0 < i := by
        by_contra h0; have hi0' : i = 0 := by omega
        cases hpy : py with
        | nil => exact hvpy.1 hpy
        | cons w₀ ws =>
          rw [hx_eq, hi0', hpy, faceToks_zero] at hxtot
          rw [hpy, totalLen_cons] at hpy_tot
          have := List.length_pos_of_ne_nil (hvpy.2.1 w₀ (hpy ▸ .head _)).1; omega
      have hilt : i < py.length := by
        by_contra hge; have hil' : i = py.length := by omega
        rw [hx_eq, hil', faceToks_last_eq ht py hvpy.1] at hxtot
        have hsp : py = py.dropLast ++ [py.getLast hvpy.1] :=
          (List.dropLast_append_getLast hvpy.1).symm
        have := List.length_pos_of_ne_nil (hvpy.2.1 _ (List.getLast_mem hvpy.1)).1
        have hpt : totalLen py = totalLen py.dropLast + (py.getLast hvpy.1).length := by
          conv_lhs => rw [hsp]
          simp [totalLen_append, totalLen_cons, totalLen_nil]
        omega
      have hwc : WChain (py[i - 1]'(by omega) ++ py[i]'hilt) := by
        simpa [show i - 1 + 1 = i by omega] using
          adj_wchain hvpy.2.1 hvpy.2.2.1 (k := i - 1) (by omega)
      have hfirr : FIrr ht (py[i - 1]'(by omega) ++ py[i]'hilt) := by
        by_contra hni
        have hfl : (fnf ht (py[i - 1]'(by omega) ++ py[i]'hilt)).length <
            (py[i - 1]'(by omega)).length + (py[i]'hilt).length :=
          by simpa only [List.length_append] using fnf_length_lt hwc hni
        have hm1 := faceToks_totalLen_mid ht py i hi0 hilt
        have hft : totalLen (faceToks ht py i) = Ws := hx_eq ▸ hxtot; omega
      have hx_fl : x.flatten = s.flatten := by
        have hsp : py.flatten = (py.take (i - 1)).flatten ++
            (py[i - 1]'(by omega) ++ (py[i]'hilt ++ (py.drop (i + 1)).flatten)) := by
          have hd2 : py.drop i = py[i]'hilt :: py.drop (i + 1) :=
            List.drop_eq_getElem_cons hilt
          have hd1 : py.drop (i - 1) = py[i - 1]'(by omega) :: py[i]'hilt :: py.drop (i + 1) := by
            rw [List.drop_eq_getElem_cons (by omega), show i - 1 + 1 = i by omega, hd2]
          have h1 : py = py.take (i - 1) ++
              (py[i - 1]'(by omega) :: py[i]'hilt :: py.drop (i + 1)) := by
            rw [← hd1]; exact (List.take_append_drop (i - 1) py).symm
          exact (congrArg List.flatten h1).trans (by
            rw [List.flatten_append, List.flatten_cons, List.flatten_cons])
        rw [hfl_py, hsp, hx_eq, faceToks_mid_getElem ht py i hi0 hilt, fnf_eq_self hfirr]
        simp [List.append_assoc]
      have htake_an : 1 ≤ fi ∧ fi ≤ py.length ∧ IsAnick ht (py.take fi) := by
        cases hm0 with
        | head l w rest _ _ =>
          exact ⟨le_rfl, by simp, by simpa using isAnick_singleton ht l⟩
        | step pre prev a b rest hpre _ _ _ hmin =>
          have htk : (pre ++ [prev, a, b] ++ rest).take (pre.length + 2) = pre ++ [prev, a] := by
            have : pre ++ [prev, a, b] ++ rest = (pre ++ [prev, a]) ++ (b :: rest) := by
              simp [List.append_assoc]
            rw [this, List.take_left' (by simp)]
          exact ⟨by omega, by simp,
            htk ▸ (isAnick_snoc_iff ht pre prev a).2 ⟨hpre, minRedPrefix_self_of hmin⟩⟩
      have hfi_lt_i : fi < i := by
        by_contra hge
        have hlt_fi : i < fi := by omega
        have h1 : (py.take fi)[i - 1]'(by rw [List.length_take]; omega) = py[i - 1]'(by omega) :=
          List.getElem_take
        have h2 : (py.take fi)[i]'(by rw [List.length_take]; omega) = py[i]'hilt :=
          List.getElem_take
        have hmrp := List.isChain_iff_getElem.1 htake_an.2.2.2.2 (i - 1)
          (by rw [List.length_take]; omega)
        simp only [show i - 1 + 1 = i by omega, h1, h2] at hmrp
        exact hmrp.2.2.1 hfirr
      have hfi_le_Ws : fi ≤ Ws := by
        have := length_le_totalLen (ts := py) (fun w hw => (hvpy.2.1 w hw).1); omega
      rcases hprx with hspx | ⟨hnspx, hm0x⟩ | hanx
      · have hsp_cases : IsSpA x ∨ IsSpC x ∨ IsSpB x := by
          cases hspx with
          | spA hm d hd => exact Or.inl ⟨_, _, hm, d, hd, rfl⟩
          | spC hm j m => exact Or.inr (Or.inl ⟨_, _, hm, j, m, rfl⟩)
          | spB hm j => exact Or.inr (Or.inr ⟨_, _, hm, j, rfl⟩)
        rcases hsp_cases with hxa | hxc | hxb
        · apply rankToks_lt_of_fst_lt
          rw [rankToks_fst, hWs_s]; simp [hxa, hxtot]; omega
        · apply rankToks_lt_of_fst_lt
          rw [rankToks_fst, hWs_s]; simp [hxc, hxtot]; omega
        · rcases hxb with ⟨_, _, hm, j, hxeq'⟩
          have hxb : IsSpB x := ⟨_, _, hm, j, hxeq'⟩
          have hx_fl' : x.flatten = (gseqList hm 0 (2 * j + 1)).flatten :=
            congrArg List.flatten hxeq'
          rcases special_kind_disjoint ht (s := x) with ⟨hnxAB, _, hnxBC⟩
          have hpl_x : lastIdxP (notPair (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).1
              (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).2) x.flatten = 0 :=
            (pLead_eq_zero_iff_isPure _).2 ⟨_, _, hm, hxeq'.symm ▸ gseqList_pure hm 0 _⟩
          have hpl_s : lastIdxP (notPair (lastGPair s.flatten (flatten_hasG hvs.2.2.2)).1
              (lastGPair s.flatten (flatten_hasG hvs.2.2.2)).2) s.flatten = 0 := by
            have hsm : ∀ (f₁ f₂ : List (FGen C μ)) (g₁ : ∃ l ∈ f₁, l.isG = true)
                (g₂ : ∃ l ∈ f₂, l.isG = true), f₁ = f₂ →
                lastIdxP (notPair (lastGPair f₁ g₁).1 (lastGPair f₁ g₁).2) f₁ =
                  lastIdxP (notPair (lastGPair f₂ g₂).1 (lastGPair f₂ g₂).2) f₂ := by
              rintro f _ _ _ rfl; rfl
            rw [← hsm _ _ _ _ hx_fl]; exact hpl_x
          have hgodd_s : IsGOdd s.flatten := (hx_fl.symm.trans hx_fl') ▸ gseqList_odd_isGOdd hm j
          have hrx : rankToks ht x hvx fix = mkRank Ws 0 3 0 0 := by
            unfold rankToks; dsimp only; rw [flatten_length_eq_totalLen]
            simp [hpl_x, show ¬ IsSpA x from fun h => hnxAB ⟨h, hxb⟩,
              show ¬ IsSpC x from fun h => hnxBC ⟨hxb, h⟩, hxb, hxtot]
          have hrs : rankToks ht s hvs fi = mkRank Ws 0 4 (Ws + 1 - fi) 0 := by
            unfold rankToks; dsimp only; rw [flatten_length_eq_totalLen]
            simp [hpl_s, hna_s, hnb_s, hnc_s, hgodd_s, Ws]
          rw [hrx, hrs]; exact mkRank_lt_3 (by omega)
      · have hnxa : ¬ IsSpA x := fun ⟨_, _, hm, d, hd, he⟩ =>
          hnspx (Or.inl ⟨_, _, he ▸ SpecialRel.spA hm d hd⟩)
        have hnxb : ¬ IsSpB x := fun ⟨_, _, hm, j, he⟩ =>
          hnspx (Or.inl ⟨_, _, he ▸ SpecialRel.spB hm j⟩)
        have hnxc : ¬ IsSpC x := fun ⟨_, _, hm, j, m, he⟩ =>
          hnspx (Or.inl ⟨_, _, he ▸ SpecialRel.spC hm j m⟩)
        have hnan_x : ¬ IsAnick ht x := ((m0Rel_props ht).2.1 x px fix hm0x).1
        have hxtk : x.take fi = py.take fi := by
          rw [hx_eq, faceToks_mid_getElem ht py i hi0 hilt,
            List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
            Nat.min_eq_left (by omega)]
        have hfix_gt : fi < fix := by
          have han_tk : IsAnick ht (x.take fi) := hxtk ▸ htake_an.2.2
          generalize hxeq' : x = x' at hm0x
          cases hm0x with
          | head l w rest hw _ =>
            exfalso
            obtain ⟨f', hf'⟩ := Nat.exists_eq_add_of_le htake_an.1
            have h1 := han_tk.2.1 (l :: w) (by rw [hxeq', hf', Nat.add_comm 1 f']; rfl)
            have h2 := List.length_pos_of_ne_nil hw; simp only [List.length_cons] at h1; omega
          | step pre' prev' a' b' rest' _ _ hb' _ hmin' =>
            by_contra hle
            have hpre_eq : x.take (pre'.length + 2) = pre' ++ [prev', a' ++ b'] := by
              rw [hxeq', show pre' ++ [prev', a' ++ b'] ++ rest' =
                (pre' ++ [prev', a' ++ b']) ++ rest' by simp [List.append_assoc]]
              exact List.take_left' (by simp)
            have han_sub : IsAnick ht (pre' ++ [prev', a' ++ b']) := by
              have hsp : x.take fi = x.take (pre'.length + 2) ++
                  (x.take fi).drop (pre'.length + 2) := by
                conv_lhs => rw [← List.take_append_drop (pre'.length + 2) (x.take fi)]
                rw [List.take_take, Nat.min_eq_left (by omega)]
              rw [hpre_eq] at hsp
              exact isAnick_prefix ht (hsp ▸ han_tk) (by simp)
            have hmrp' := ((isAnick_snoc_iff ht pre' prev' (a' ++ b')).1 han_sub).2
            have hae := minRedPrefix_unique hmin' hmrp'
            have h1 := congrArg List.length hae
            have h2 := List.length_pos_of_ne_nil hb'; rw [List.length_append] at h1; omega
        have hsub : Ws + 1 - fix < Ws + 1 - fi := by omega
        have hsame : ∀ (fl₁ fl₂ : List (FGen C μ)) (hg₁ : ∃ l ∈ fl₁, l.isG = true)
            (hg₂ : ∃ l ∈ fl₂, l.isG = true), fl₁ = fl₂ →
            lastIdxP (notPair (lastGPair fl₁ hg₁).1 (lastGPair fl₁ hg₁).2) fl₁ =
              lastIdxP (notPair (lastGPair fl₂ hg₂).1 (lastGPair fl₂ hg₂).2) fl₂ ∧
            lastIdxP (fun l : FGen C μ => l.isG = true) fl₁ =
              lastIdxP (fun l : FGen C μ => l.isG = true) fl₂ ∧
            (IsGOdd fl₁ ↔ IsGOdd fl₂) := by
          rintro fl _ _ _ rfl; exact ⟨rfl, rfl, Iff.rfl⟩
        rcases hsame x.flatten s.flatten (flatten_hasG hvx.2.2.2) (flatten_hasG hvs.2.2.2)
          hx_fl with ⟨hpl_eq, hlg_eq, hgo_eq⟩
        unfold rankToks
        simp only [hna_s, hnb_s, hnc_s, hnxa, hnxb, hnxc, hnan_s, hnan_x, or_self, if_false,
          flatten_length_eq_totalLen, hxtot, hpl_eq, hlg_eq, hgo_eq]
        split_ifs
        · exact mkRank_lt_4 hsub
        · exact mkRank_lt_4 hsub
        · exact mkRank_lt_5 hsub
      · rcases (anickRel_valid hanx).2 hvx with ⟨han_x, _, hnspx, _, _⟩
        have hnxa : ¬ IsSpA x := fun ⟨_, _, hm, d, hd, he⟩ =>
          hnspx (Or.inl ⟨_, _, he ▸ SpecialRel.spA hm d hd⟩)
        have hnxc : ¬ IsSpC x := fun ⟨_, _, hm, j, m, he⟩ =>
          hnspx (Or.inl ⟨_, _, he ▸ SpecialRel.spC hm j m⟩)
        have hpl_ne : lastIdxP (notPair (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).1
            (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).2) x.flatten ≠ 0 := fun h0 => by
          rcases (pLead_eq_zero_iff_isPure _).1 h0 with ⟨_, _, hm, hp⟩
          exact hnspx (pure_anick_isSpecial hm hvx han_x hp)
        have hsame : ∀ (fl₁ fl₂ : List (FGen C μ)) (hg₁ : ∃ l ∈ fl₁, l.isG = true)
            (hg₂ : ∃ l ∈ fl₂, l.isG = true), fl₁ = fl₂ →
            lastIdxP (notPair (lastGPair fl₁ hg₁).1 (lastGPair fl₁ hg₁).2) fl₁ =
              lastIdxP (notPair (lastGPair fl₂ hg₂).1 (lastGPair fl₂ hg₂).2) fl₂ ∧
            lastIdxP (fun l : FGen C μ => l.isG = true) fl₁ =
              lastIdxP (fun l : FGen C μ => l.isG = true) fl₂ := by
          rintro fl _ _ _ rfl; exact ⟨rfl, rfl⟩
        rcases hsame x.flatten s.flatten (flatten_hasG hvx.2.2.2) (flatten_hasG hvs.2.2.2)
          hx_fl with ⟨hpl_eq, hlg_eq⟩
        unfold rankToks
        simp only [hna_s, hnc_s, hnxa, hnxc, or_self, if_false, hnan_s, han_x, if_true,
          flatten_length_eq_totalLen, hxtot, ← hpl_eq, hpl_ne, ← hlg_eq]
        exact mkRank_lt_4 (by omega)
  · rcases (anickRel_valid han_rel).2 hvs with ⟨han_s, han_py, hnsp_s, _, hpy_tot⟩
    have hna_s : ¬ IsSpA s := fun ⟨_, _, hm, d, hd, he⟩ =>
      hnsp_s (Or.inl ⟨_, _, he ▸ SpecialRel.spA hm d hd⟩)
    have hnc_s : ¬ IsSpC s := fun ⟨_, _, hm, j, m, he⟩ =>
      hnsp_s (Or.inl ⟨_, _, he ▸ SpecialRel.spC hm j m⟩)
    set Ws := totalLen s
    have hWs_s : (ofLex (rankToks ht s hvs fi)).1 = Ws := by
      rw [rankToks_fst]; simp [hna_s, hnc_s, Ws]
    have hpl_s_pos : 0 < lastIdxP (notPair (lastGPair s.flatten (flatten_hasG hvs.2.2.2)).1
        (lastGPair s.flatten (flatten_hasG hvs.2.2.2)).2) s.flatten := by
      by_contra h0
      rcases (pLead_eq_zero_iff_isPure _).1 (Nat.eq_zero_of_not_pos h0) with ⟨_, _, hm, hp⟩
      exact hnsp_s (pure_anick_isSpecial hm hvs han_s hp)
    have hrs : rankToks ht s hvs fi = mkRank Ws
        (lastIdxP (notPair (lastGPair s.flatten (flatten_hasG hvs.2.2.2)).1
          (lastGPair s.flatten (flatten_hasG hvs.2.2.2)).2) s.flatten)
        (lastIdxP (fun l : FGen C μ => l.isG = true) s.flatten) 0 (Ws + 1 - fi) := by
      have hne_pl : lastIdxP (notPair (lastGPair s.flatten (flatten_hasG hvs.2.2.2)).1
          (lastGPair s.flatten (flatten_hasG hvs.2.2.2)).2) s.flatten ≠ 0 :=
        Nat.ne_of_gt hpl_s_pos
      unfold rankToks; dsimp only; rw [flatten_length_eq_totalLen]
      simp [hna_s, hnc_s, han_s, hne_pl, Ws]
    have hlt_of_pl : totalLen x = Ws →
        lastIdxP (notPair (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).1
          (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).2) x.flatten <
        lastIdxP (notPair (lastGPair s.flatten (flatten_hasG hvs.2.2.2)).1
          (lastGPair s.flatten (flatten_hasG hvs.2.2.2)).2) s.flatten →
        rankToks ht x hvx fix < rankToks ht s hvs fi := fun hxt hplt => by
      have hwx := rankToks_fst_le ht x hvx fix
      rw [hxt] at hwx
      by_cases hltw : (ofLex (rankToks ht x hvx fix)).1 < Ws
      · exact rankToks_lt_of_fst_lt (hWs_s ▸ hltw)
      · have heqw : (ofLex (rankToks ht x hvx fix)).1 = Ws := by omega
        have hwx' : (if IsSpA x ∨ IsSpC x then totalLen x - 1 else totalLen x) = Ws := by
          rw [← rankToks_fst ht x hvx fix, heqw]
        rw [hrs]; unfold rankToks; dsimp only; rw [flatten_length_eq_totalLen]
        simp only [hwx']
        split_ifs <;> exact mkRank_lt_2 (by omega)
    have hlt_of_lg : totalLen x = Ws →
        lastIdxP (notPair (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).1
          (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).2) x.flatten =
        lastIdxP (notPair (lastGPair s.flatten (flatten_hasG hvs.2.2.2)).1
          (lastGPair s.flatten (flatten_hasG hvs.2.2.2)).2) s.flatten →
        lastIdxP (fun l : FGen C μ => l.isG = true) x.flatten <
        lastIdxP (fun l : FGen C μ => l.isG = true) s.flatten →
        rankToks ht x hvx fix < rankToks ht s hvs fi := fun hxt hple hlglt => by
      have hwx := rankToks_fst_le ht x hvx fix
      rw [hxt] at hwx
      by_cases hltw : (ofLex (rankToks ht x hvx fix)).1 < Ws
      · exact rankToks_lt_of_fst_lt (hWs_s ▸ hltw)
      · have heqw : (ofLex (rankToks ht x hvx fix)).1 = Ws := by omega
        have hwx' : (if IsSpA x ∨ IsSpC x then totalLen x - 1 else totalLen x) = Ws := by
          rw [← rankToks_fst ht x hvx fix, heqw]
        have hpl_x_ne : lastIdxP (notPair (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).1
            (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).2) x.flatten ≠ 0 := by omega
        rw [hrs]; unfold rankToks; dsimp only; rw [flatten_length_eq_totalLen]
        rw [if_neg hpl_x_ne]; simp only [hwx', hple]
        split_ifs <;> exact mkRank_lt_3 hlglt
    have hhead1 : ∀ {p r : List (Tok C μ)}, IsAnick ht (p ++ r) → p ≠ [] →
        ∃ l₀ pt, p = [l₀] :: pt := by
      intro p r han' hpne
      cases p with
      | nil => exact (hpne rfl).elim
      | cons w₀ pt =>
        have h1 := han'.2.1 w₀ rfl
        cases w₀ with
        | nil => simp at h1
        | cons l₀ ls =>
          cases ls with
          | nil => exact ⟨l₀, pt, rfl⟩
          | cons _ _ => simp at h1
    have hng_fl : ∀ {sf : List (Tok C μ)}, NoGToks sf →
        lastIdxP (fun l : FGen C μ => l.isG = true) sf.flatten = 0 := fun hsf => by
      rw [lastIdxP_eq_zero_iff]
      intro l hl hlg
      rcases List.mem_flatten.1 hl with ⟨w, hw, hlw⟩
      have := hsf w hw
      have hany : tokHasG w = true := List.any_eq_true.2 ⟨l, hlw, hlg⟩
      rw [this] at hany; cases hany
    cases han_rel with
    | @gcAppG pre a b hm _ _ =>
      have hpt : _ = Ws + 1 := hpy_tot
      have hpre_ne : pre ≠ [] := by intro h; subst h; have := han_s.2.1 _ rfl; simp at this
      by_cases hi0 : i = 0
      · subst hi0
        rcases hhead1 han_s hpre_ne with ⟨l₀, pt, rfl⟩
        have hxe : x = pt ++ [[fg hm, fc hm], [fg hm]] := by rw [hx_eq]; rfl
        have hxtot : totalLen x = Ws := by
          simp only [hxe, Ws, totalLen_append, totalLen_cons, totalLen_nil,
            List.length_cons, List.length_nil]; omega
        have hxy_s : lastGPair (([l₀] :: pt) ++ [[fg hm, fc hm]]).flatten
            (flatten_hasG hvs.2.2.2) = (a, b) := by
          exact lastGPair_of_append_eq hm (by simp) (flatten_hasG hvs.2.2.2) (L₁ :=
            ([l₀] :: pt).flatten) (L₂ := [fg hm, fc hm]) (by simp) (fun l hl hlg => by
              simp at hl; rcases hl with rfl | rfl; rfl; cases hlg)
        have hxy_x : lastGPair x.flatten (flatten_hasG hvx.2.2.2) = (a, b) := by
          have : x.flatten = pt.flatten ++ [fg hm, fc hm, fg hm] := by simp [hxe]
          exact lastGPair_of_append_eq hm this (flatten_hasG hvx.2.2.2)
            (by simp) (fun l hl hlg => by
              simp at hl; rcases hl with rfl | rfl | rfl <;> first | rfl | cases hlg)
        have hnp_t1 : lastIdxP (notPair a b) [fg hm, fc hm] = 0 := by
          rw [lastIdxP_eq_zero_iff]; intro l hl hnp; rw [notPair_iff hm] at hnp
          simp at hl; rcases hl with rfl | rfl; exact hnp.2 rfl; exact hnp.1 rfl
        have hnp_t2 : lastIdxP (notPair a b) [fg hm, fc hm, fg hm] = 0 := by
          rw [lastIdxP_eq_zero_iff]; intro l hl hnp; rw [notPair_iff hm] at hnp
          simp at hl; rcases hl with rfl | rfl | rfl <;> simp at hnp
        refine hlt_of_pl hxtot ?_
        rw [hxy_s] at hpl_s_pos; rw [hxy_s, hxy_x]
        have hps : lastIdxP (notPair a b) (([l₀] :: pt) ++ [[fg hm, fc hm]]).flatten =
            lastIdxP (notPair a b) (l₀ :: pt.flatten) := by
          rw [show (([l₀] :: pt) ++ [[fg hm, fc hm]]).flatten =
            (l₀ :: pt.flatten) ++ [fg hm, fc hm] by simp, lastIdxP_append, if_pos hnp_t1]
        have hpx : lastIdxP (notPair a b) x.flatten = lastIdxP (notPair a b) pt.flatten := by
          rw [show x.flatten = pt.flatten ++ [fg hm, fc hm, fg hm] by simp [hxe],
            lastIdxP_append, if_pos hnp_t2]
        rw [hps, hpx]; rw [hps] at hpl_s_pos
        exact lastIdxP_tail_lt _ l₀ pt.flatten hpl_s_pos
      · by_cases hi1 : i < pre.length
        · rcases anick_face_mid_dichotomy hvpy han_py (by omega) (Nat.lt_trans hi1 (by simp)) with
            hd2 | ⟨htot1, han_x, _⟩
          · exact hlt_of_tot (by rw [hWs_s, hx_eq]; omega)
          · have hxtot : totalLen x = Ws := by rw [hx_eq]; omega
            have hxe : x = faceToks ht pre i ++ [[fg hm, fc hm], [fg hm]] := by
              rw [hx_eq]; exact faceToks_prefix_part ht pre _ i hpre_ne hi1
            by_cases hspx : IsSpecial x
            · rcases isSpecial_isPure hspx with ⟨_, _, hm', hp⟩
              have hpl0 : lastIdxP (notPair (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).1
                  (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).2) x.flatten = 0 :=
                (pLead_eq_zero_iff_isPure _).2 ⟨_, _, hm', hp⟩
              exact hlt_of_pl hxtot (hpl0 ▸ hpl_s_pos)
            · exfalso
              set pre' := faceToks ht pre i
              have han_x' : IsAnick ht (pre' ++ [[fg hm, fc hm], [fg hm]]) :=
                hxe ▸ hx_eq.symm ▸ han_x
              have han_p' : IsAnick ht (pre' ++ [[fg hm, fc hm]]) :=
                ((isAnick_snoc_iff ht pre' [fg hm, fc hm] [fg hm]).1 han_x').1
              have hnsp_p' : ¬ IsSpecial (pre' ++ [[fg hm, fc hm]]) := fun hsp => by
                rcases isSpecial_isPure hsp with ⟨a', b', hm', hp⟩
                have hab : a = a' ∧ b = b' := by
                  rcases hp [fg hm, fc hm] (by simp) (fg hm) (.head _) with hc | hg
                  · cases hc
                  · injection hg with e1 e2; exact ⟨e1, e2⟩
                rcases hab with ⟨rfl, rfl⟩
                refine hspx (pure_anick_isSpecial hm hvx (hx_eq.symm ▸ han_x) fun w hw => ?_)
                rw [hxe] at hw; simp at hw; rcases hw with hp' | rfl | rfl
                · exact hp w (by simp [hp'])
                · exact hp _ (by simp)
                · intro l hl; simp at hl; exact Or.inr hl
              exact hnot_I (Or.inr (Or.inr (hxe.symm ▸ AnickRel.gcAppG pre' hm han_p' hnsp_p')))
        · have hilt : i < (pre ++ [[fg hm, fc hm], [fg hm]]).length := by simp at hi ⊢; omega
          rcases anick_face_mid_dichotomy hvpy han_py (by omega) hilt with
            hd2 | ⟨_, _, _, _, _, hvi, _⟩
          · exact hlt_of_tot (by rw [hWs_s, hx_eq]; omega)
          · exfalso
            by_cases he : i = pre.length
            · have : (pre ++ [[fg hm, fc hm], [fg hm]])[i]'hilt = [fg hm, fc hm] := by
                subst he; rw [List.getElem_append_right le_rfl]; simp
              rw [this] at hvi; simp at hvi
            · have he2 : i = pre.length + 1 := by simp at hilt; omega
              have : (pre ++ [[fg hm, fc hm], [fg hm]])[i]'hilt = [fg hm] := by
                subst he2; rw [List.getElem_append_right (by omega)]; simp
              rw [this] at hvi; simp at hvi
    | @cgAppC pre a b hm _ _ =>
      have hpt : _ = Ws + 1 := hpy_tot
      have hpre_ne : pre ≠ [] := by intro h; subst h; have := han_s.2.1 _ rfl; simp at this
      by_cases hi0 : i = 0
      · subst hi0
        rcases hhead1 han_s hpre_ne with ⟨l₀, pt, rfl⟩
        have hxe : x = pt ++ [[fc hm, fg hm], [fc hm]] := by rw [hx_eq]; rfl
        have hxtot : totalLen x = Ws := by
          simp only [hxe, Ws, totalLen_append, totalLen_cons, totalLen_nil,
            List.length_cons, List.length_nil]; omega
        have hxy_s : lastGPair (([l₀] :: pt) ++ [[fc hm, fg hm]]).flatten
            (flatten_hasG hvs.2.2.2) = (a, b) := by
          exact lastGPair_of_append_eq hm (by simp) (flatten_hasG hvs.2.2.2) (L₁ :=
            ([l₀] :: pt).flatten) (L₂ := [fc hm, fg hm]) (by simp) (fun l hl hlg => by
              simp at hl; rcases hl with rfl | rfl; cases hlg; rfl)
        have hxy_x : lastGPair x.flatten (flatten_hasG hvx.2.2.2) = (a, b) := by
          have : x.flatten = pt.flatten ++ [fc hm, fg hm, fc hm] := by simp [hxe]
          exact lastGPair_of_append_eq hm this (flatten_hasG hvx.2.2.2)
            (by simp) (fun l hl hlg => by
              simp at hl; rcases hl with rfl | rfl | rfl <;> first | rfl | cases hlg)
        have hnp_t1 : lastIdxP (notPair a b) [fc hm, fg hm] = 0 := by
          rw [lastIdxP_eq_zero_iff]; intro l hl hnp; rw [notPair_iff hm] at hnp
          simp at hl; rcases hl with rfl | rfl <;> simp at hnp
        have hnp_t2 : lastIdxP (notPair a b) [fc hm, fg hm, fc hm] = 0 := by
          rw [lastIdxP_eq_zero_iff]; intro l hl hnp; rw [notPair_iff hm] at hnp
          simp at hl; rcases hl with rfl | rfl | rfl <;> simp at hnp
        refine hlt_of_pl hxtot ?_
        rw [hxy_s] at hpl_s_pos; rw [hxy_s, hxy_x]
        have hps : lastIdxP (notPair a b) (([l₀] :: pt) ++ [[fc hm, fg hm]]).flatten =
            lastIdxP (notPair a b) (l₀ :: pt.flatten) := by
          rw [show (([l₀] :: pt) ++ [[fc hm, fg hm]]).flatten =
            (l₀ :: pt.flatten) ++ [fc hm, fg hm] by simp, lastIdxP_append, if_pos hnp_t1]
        have hpx : lastIdxP (notPair a b) x.flatten = lastIdxP (notPair a b) pt.flatten := by
          rw [show x.flatten = pt.flatten ++ [fc hm, fg hm, fc hm] by simp [hxe],
            lastIdxP_append, if_pos hnp_t2]
        rw [hps, hpx]; rw [hps] at hpl_s_pos
        exact lastIdxP_tail_lt _ l₀ pt.flatten hpl_s_pos
      · by_cases hi1 : i < pre.length
        · rcases anick_face_mid_dichotomy hvpy han_py (by omega) (Nat.lt_trans hi1 (by simp)) with
            hd2 | ⟨htot1, han_x, _⟩
          · exact hlt_of_tot (by rw [hWs_s, hx_eq]; omega)
          · have hxtot : totalLen x = Ws := by rw [hx_eq]; omega
            have hxe : x = faceToks ht pre i ++ [[fc hm, fg hm], [fc hm]] := by
              rw [hx_eq]; exact faceToks_prefix_part ht pre _ i hpre_ne hi1
            by_cases hspx : IsSpecial x
            · rcases isSpecial_isPure hspx with ⟨_, _, hm', hp⟩
              have hpl0 : lastIdxP (notPair (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).1
                  (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).2) x.flatten = 0 :=
                (pLead_eq_zero_iff_isPure _).2 ⟨_, _, hm', hp⟩
              exact hlt_of_pl hxtot (hpl0 ▸ hpl_s_pos)
            · exfalso
              set pre' := faceToks ht pre i
              have han_x' : IsAnick ht (pre' ++ [[fc hm, fg hm], [fc hm]]) :=
                hxe ▸ hx_eq.symm ▸ han_x
              have han_p' : IsAnick ht (pre' ++ [[fc hm, fg hm]]) :=
                ((isAnick_snoc_iff ht pre' [fc hm, fg hm] [fc hm]).1 han_x').1
              have hnsp_p' : ¬ IsSpecial (pre' ++ [[fc hm, fg hm]]) := fun hsp => by
                rcases isSpecial_isPure hsp with ⟨a', b', hm', hp⟩
                have hab : a = a' ∧ b = b' := by
                  rcases hp [fc hm, fg hm] (by simp) (fg hm) (by simp) with hc | hg
                  · cases hc
                  · injection hg with e1 e2; exact ⟨e1, e2⟩
                rcases hab with ⟨rfl, rfl⟩
                refine hspx (pure_anick_isSpecial hm hvx (hx_eq.symm ▸ han_x) fun w hw => ?_)
                rw [hxe] at hw; simp at hw; rcases hw with hp' | rfl | rfl
                · exact hp w (by simp [hp'])
                · exact hp _ (by simp)
                · intro l hl; simp at hl; exact Or.inl hl
              exact hnot_I (Or.inr (Or.inr (hxe.symm ▸ AnickRel.cgAppC pre' hm han_p' hnsp_p')))
        · have hilt : i < (pre ++ [[fc hm, fg hm], [fc hm]]).length := by simp at hi ⊢; omega
          rcases anick_face_mid_dichotomy hvpy han_py (by omega) hilt with
            hd2 | ⟨_, _, _, _, _, hvi, hsub⟩
          · exact hlt_of_tot (by rw [hWs_s, hx_eq]; omega)
          · exfalso
            by_cases he : i = pre.length
            · have : (pre ++ [[fc hm, fg hm], [fc hm]])[i]'hilt = [fc hm, fg hm] := by
                subst he; rw [List.getElem_append_right le_rfl]; simp
              rw [this] at hvi; simp at hvi
            · have he2 : i = pre.length + 1 := by simp at hilt; omega
              have : (pre ++ [[fc hm, fg hm], [fc hm]])[i - 1]'(by omega) = [fc hm, fg hm] := by
                simp only [show i - 1 = pre.length by omega]
                rw [List.getElem_append_right le_rfl]; simp
              rcases hsub with ⟨_, _, hue, _⟩ | ⟨_, _, _, _, _, hue, _⟩ <;>
                rw [this] at hue <;> simp at hue
    | @gcSplit pre suf a b d hm had hbd hsuf _ =>
      have hpt : _ = Ws + 1 := hpy_tot
      set uu := pre ++ [fg hm, fc hm] :: [.c b d hbd] :: suf
      have hpre_ne : pre ≠ [] := by intro h; subst h; have := han_s.2.1 _ rfl; simp at this
      have hnp_ad : notPair a b (.c a d had) :=
        (notPair_iff hm _).2 ⟨fun h => by injection h with _ e; exact hbd.1 e.symm,
          by intro h; cases h⟩
      have hnp_bd : notPair a b (.c b d hbd) :=
        (notPair_iff hm _).2 ⟨fun h => by injection h with e _; exact hm.1 e.symm,
          by intro h; cases h⟩
      have hng_suf := hng_fl hsuf
      by_cases hi0 : i = 0
      · subst hi0
        rcases hhead1 han_s hpre_ne with ⟨l₀, pt, rfl⟩
        have hxe : x = pt ++ [fg hm, fc hm] :: [.c b d hbd] :: suf := by rw [hx_eq]; rfl
        have hxtot : totalLen x = Ws := by
          simp only [hxe, Ws, totalLen_append, totalLen_cons, List.length_cons, List.length_nil]
          omega
        have hxy_s : lastGPair (([l₀] :: pt) ++ [fg hm, .c a d had] :: suf).flatten
            (flatten_hasG hvs.2.2.2) = (a, b) := by
          have : (([l₀] :: pt) ++ [fg hm, .c a d had] :: suf).flatten =
              ([l₀] :: pt).flatten ++ ([fg hm, .c a d had] ++ suf.flatten) := by simp
          exact lastGPair_of_append_eq hm this (flatten_hasG hvs.2.2.2) (by simp) (fun l hl hlg =>
            by
            simp at hl; rcases hl with rfl | rfl | hs'
            · rfl
            · cases hlg
            · exact ((lastIdxP_eq_zero_iff _ _).1 hng_suf l (List.mem_flatten.2 hs') hlg).elim)
        have hxy_x : lastGPair x.flatten (flatten_hasG hvx.2.2.2) = (a, b) := by
          have : x.flatten = pt.flatten ++ ([fg hm, fc hm, .c b d hbd] ++ suf.flatten) :=
            by simp [hxe]
          exact lastGPair_of_append_eq hm this (flatten_hasG hvx.2.2.2) (by simp) (fun l hl hlg =>
            by
            simp at hl; rcases hl with rfl | rfl | rfl | hs'
            · rfl
            · cases hlg
            · cases hlg
            · exact ((lastIdxP_eq_zero_iff _ _).1 hng_suf l (List.mem_flatten.2 hs') hlg).elim)
        refine hlt_of_lg hxtot ?_ ?_
        · rw [hxy_s, hxy_x]; dsimp only
          have h1 : lastIdxP (notPair a b) [fg hm, .c a d had] = 2 := by
            simp [lastIdxP_cons, lastIdxP_nil, hnp_ad]
          have h2 : lastIdxP (notPair a b) [fg hm, fc hm, .c b d hbd] = 3 := by
            simp [lastIdxP_cons, lastIdxP_nil, hnp_bd]
          have hs_eq : (([l₀] :: pt) ++ [fg hm, .c a d had] :: suf).flatten =
              ((l₀ :: pt.flatten) ++ [fg hm, .c a d had]) ++ suf.flatten :=
                by simp [List.append_assoc]
          have hx_eq' : x.flatten =
              (pt.flatten ++ [fg hm, fc hm, .c b d hbd]) ++ suf.flatten :=
                by simp [hxe, List.append_assoc]
          by_cases hr : lastIdxP (notPair a b) suf.flatten = 0
          · have hL : lastIdxP (notPair a b) x.flatten = pt.flatten.length + 3 := by
              rw [hx_eq', lastIdxP_append, if_pos hr, lastIdxP_append, h2]; simp
            have hR : lastIdxP (notPair a b) (([l₀] :: pt) ++ [fg hm, .c a d had] :: suf).flatten =
                pt.flatten.length + 3 := by
              rw [hs_eq, lastIdxP_append, if_pos hr, lastIdxP_append, h1]; simp
            rw [hL, hR]
          · have hL : lastIdxP (notPair a b) x.flatten =
                (pt.flatten.length + 3) + lastIdxP (notPair a b) suf.flatten := by
              rw [hx_eq', lastIdxP_append, if_neg hr]; simp
            have hR : lastIdxP (notPair a b) (([l₀] :: pt) ++ [fg hm, .c a d had] :: suf).flatten =
                (pt.flatten.length + 3) + lastIdxP (notPair a b) suf.flatten := by
              rw [hs_eq, lastIdxP_append, if_neg hr]; simp
            rw [hL, hR]
        · have hs_eq : (([l₀] :: pt) ++ [fg hm, .c a d had] :: suf).flatten =
              ((l₀ :: pt.flatten) ++ [fg hm, .c a d had]) ++ suf.flatten :=
                by simp [List.append_assoc]
          have hx_eq' : x.flatten =
              (pt.flatten ++ [fg hm, fc hm, .c b d hbd]) ++ suf.flatten :=
                by simp [hxe, List.append_assoc]
          have hg1 : lastIdxP (fun l : FGen C μ => l.isG = true) [fg hm, .c a d had] = 1 := by
            simp [lastIdxP_cons, lastIdxP_nil, FGen.isG]
          have hg2 : lastIdxP (fun l : FGen C μ => l.isG = true)
              [fg hm, fc hm, .c b d hbd] = 1 := by
            simp [lastIdxP_cons, lastIdxP_nil, FGen.isG]
          rw [hx_eq', lastIdxP_append, if_pos hng_suf, lastIdxP_append, hg2,
            hs_eq, lastIdxP_append, if_pos hng_suf, lastIdxP_append, hg1]; simp
      · by_cases hi1 : i < pre.length
        · rcases anick_face_mid_dichotomy (i := i) hvpy han_py (by omega)
            (Nat.lt_trans hi1 (by simp [uu])) with
            hd2 | ⟨_, han_x, _⟩
          · exact hlt_of_tot (by rw [hWs_s, hx_eq]; omega)
          · exfalso
            have hxe : x = faceToks ht pre i ++ [fg hm, fc hm] :: [.c b d hbd] :: suf := by
              rw [hx_eq]; exact faceToks_prefix_part ht pre _ i hpre_ne hi1
            exact hnot_I (Or.inr (Or.inr (hxe.symm ▸ anickRel_gcSplit_of_right (faceToks ht pre i)
              suf
              hm hbd hsuf (hxe ▸ hvx) (by rw [← hxe, hx_eq]; exact han_x))))
        · by_cases hi2 : i = pre.length
          · rcases anick_face_mid_dichotomy (i := i) hvpy han_py (by omega)
              (by rw [hi2]; simp [uu]) with
              hd2 | ⟨_, _, _, _, _, hvi, _⟩
            · exact hlt_of_tot (by rw [hWs_s, hx_eq]; omega)
            · have : uu[i]'(by simp [uu]; omega) = [fg hm, fc hm] := by
                simp only [uu, hi2]; rw [List.getElem_append_right le_rfl]; simp
              rw [this] at hvi; simp at hvi
          · by_cases hilast : i = uu.length
            · rcases (show suf = [] ∨ ∃ s₀ st, suf = s₀ :: st by
                cases suf with | nil => exact Or.inl rfl | cons s₀ st => exact Or.inr ⟨s₀, st, rfl⟩)
                with hs | ⟨s₀, st, hs⟩
              · have hxe : x = pre ++ [[fg hm, fc hm]] := by
                  rw [hx_eq, hilast, faceToks_last_eq ht uu hvpy.1]
                  simp only [uu, hs]
                  rw [show pre ++ [[fg hm, fc hm], [FGen.c b d hbd]] =
                    (pre ++ [[fg hm, fc hm]]) ++ [[FGen.c b d hbd]] by simp,
                    List.dropLast_append_of_ne_nil (by simp)]; simp
                have hxtot : totalLen x = Ws := by
                  simp [hxe, Ws, hs, totalLen_append, totalLen_cons]

                have hxy_x : lastGPair x.flatten (flatten_hasG hvx.2.2.2) = (a, b) := by
                  have : x.flatten = pre.flatten ++ [fg hm, fc hm] := by simp [hxe]
                  exact lastGPair_of_append_eq hm this (flatten_hasG hvx.2.2.2) (by simp) (fun l hl
                    hlg => by
                    simp at hl; rcases hl with rfl | rfl; rfl; cases hlg)
                have hxy_s' : lastGPair (pre ++ [fg hm, .c a d had] :: suf).flatten
                    (flatten_hasG hvs.2.2.2) = (a, b) := by
                  have : (pre ++ [fg hm, .c a d had] :: suf).flatten =
                      pre.flatten ++ [fg hm, .c a d had] := by simp [hs]
                  exact lastGPair_of_append_eq hm this (flatten_hasG hvs.2.2.2) (by simp)
                    (fun l hl hlg => by simp at hl; rcases hl with rfl | rfl; rfl; cases hlg)
                refine hlt_of_pl hxtot ?_
                rw [hxy_s', hxy_x]; dsimp only
                have h1 : lastIdxP (notPair a b) [fg hm, .c a d had] = 2 := by
                  simp [lastIdxP_cons, lastIdxP_nil, hnp_ad]
                have h2 : lastIdxP (notPair a b) [fg hm, fc hm] = 0 := by
                  rw [lastIdxP_eq_zero_iff]; intro l hl hnp; rw [notPair_iff hm] at hnp
                  simp at hl; rcases hl with rfl | rfl <;> simp at hnp
                have hps : lastIdxP (notPair a b) (pre ++ [fg hm, .c a d had] :: suf).flatten =
                    pre.flatten.length + 2 := by
                  rw [show (pre ++ [fg hm, .c a d had] :: suf).flatten =
                    pre.flatten ++ [fg hm, .c a d had] by simp [hs], lastIdxP_append, h1]; simp
                have hpx : lastIdxP (notPair a b) x.flatten =
                    lastIdxP (notPair a b) pre.flatten := by
                  rw [show x.flatten = pre.flatten ++ [fg hm, fc hm] by simp [hxe],
                    lastIdxP_append, if_pos h2]
                have := lastIdxP_le_length (notPair a b) pre.flatten
                rw [hps, hpx]; omega
              · exfalso
                have hdl : ([.c b d hbd] :: s₀ :: st).dropLast =
                    [.c b d hbd] :: (s₀ :: st).dropLast :=
                  List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)
                have hxe : x = pre ++ [fg hm, fc hm] :: [.c b d hbd] :: (s₀ :: st).dropLast := by
                  rw [hx_eq, hilast, faceToks_last_eq ht uu hvpy.1]
                  simp only [uu, hs]
                  rw [show pre ++ [fg hm, fc hm] :: [.c b d hbd] :: s₀ :: st =
                    (pre ++ [[fg hm, fc hm]]) ++ ([.c b d hbd] :: s₀ :: st) by
                      simp [List.append_assoc],
                    List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), hdl]
                  simp [List.append_assoc]
                have han_x : IsAnick ht x := by
                  have hsp : uu = x ++ [uu.getLast hvpy.1] := by
                    rw [hx_eq, hilast, faceToks_last_eq ht uu hvpy.1]
                    exact (List.dropLast_append_getLast hvpy.1).symm
                  exact isAnick_prefix ht (hsp ▸ han_py) hvx.1
                have hsuf' : NoGToks (s₀ :: st).dropLast := fun w hw =>
                  hsuf w (hs ▸ List.dropLast_subset _ hw)
                exact hnot_I (Or.inr (Or.inr (hxe.symm ▸ anickRel_gcSplit_of_right pre _ hm hbd
                  hsuf' (hxe ▸ hvx) (hxe ▸ han_x))))
            · have hilt : i < uu.length := by omega
              rcases anick_face_mid_dichotomy hvpy han_py (by omega) hilt with
                hd2 | ⟨_, han_x, p, q, h2, hvi, hsub⟩
              · exact hlt_of_tot (by rw [hWs_s, hx_eq]; omega)
              · exfalso
                have hgt : pre.length + 1 < i := by omega
                have hfnf_ng : ∃ r hr, fnf ht (uu[i - 1]'(by omega) ++ uu[i]'hilt) =
                    [.c r q hr] := by
                  rcases hsub with ⟨r, h1, _, hf⟩ | ⟨_, _, hm', _, _, hue, _⟩
                  · exact ⟨r, tameLT_trans ht h1 h2, hf⟩
                  · exfalso
                    have hmem : uu[i - 1]'(by omega) ∈ ([.c b d hbd] :: suf) := by
                      have : uu[i - 1]'(by omega) =
                          ([.c b d hbd] :: suf)[i - 1 - (pre.length + 1)]'(by
                            simp [uu] at hilt; simp; omega) := by
                        simp only [uu, show pre ++ [fg hm, fc hm] :: [.c b d hbd] :: suf =
                          (pre ++ [[fg hm, fc hm]]) ++ ([.c b d hbd] :: suf) by
                            simp [List.append_assoc]]
                        rw [List.getElem_append_right (by simp; omega)]; simp
                      rw [this]; exact List.getElem_mem _
                    rcases List.mem_cons.1 hmem with he | hms
                    · rw [hue] at he; simp at he
                    · have := hsuf _ hms; rw [hue] at this; simp [tokHasG, FGen.isG] at this
                rcases hfnf_ng with ⟨r, hr, hfnf⟩
                have hng_rs : NoGToks ([.c b d hbd] :: suf) := fun w hw => by
                  rcases List.mem_cons.1 hw with rfl | hws
                  · simp [tokHasG, FGen.isG]
                  · exact hsuf w hws
                by_cases hi_hd : i = pre.length + 2
                · have hbr : r = b := by
                    have hue : uu[i - 1]'(by omega) = [.c b d hbd] := by
                      simp only [uu, show i - 1 = pre.length + 1 by omega]
                      rw [List.getElem_append_right (by omega)]; simp
                    rcases hsub with ⟨r', h1, hue', hf'⟩ | ⟨_, _, _, _, _, hue', _⟩
                    · have hrr : r = r' := by
                        have := hfnf.symm.trans hf'
                        simp only [List.cons.injEq, FGen.c.injEq] at this; exact this.1.1
                      rw [hue] at hue'; simp only [List.cons.injEq, FGen.c.injEq] at hue'
                      exact hrr.trans hue'.1.1.symm
                    · rw [hue] at hue'; simp at hue'
                  cases hbr
                  have hxe : x = pre ++ [fg hm, fc hm] :: [.c b q hr] :: suf.drop 1 := by
                    rw [hx_eq, faceToks_mid_getElem ht uu i (by omega) hilt, hfnf]
                    have htk : uu.take (i - 1) = pre ++ [[fg hm, fc hm]] := by
                      simp only [uu, show i - 1 = pre.length + 1 by omega,
                        show pre ++ [fg hm, fc hm] :: [.c b d hbd] :: suf =
                          (pre ++ [[fg hm, fc hm]]) ++ ([.c b d hbd] :: suf) by
                            simp [List.append_assoc]]
                      exact List.take_left' (by simp)
                    have hdp : uu.drop (i + 1) = suf.drop 1 := by
                      simp only [uu, hi_hd, show pre ++ [fg hm, fc hm] :: [.c b d hbd] :: suf =
                        (pre ++ [[fg hm, fc hm], [.c b d hbd]]) ++ suf by simp [List.append_assoc]]
                      rw [List.drop_append]; simp
                    simp [htk, hdp, List.append_assoc]
                  have hsuf' : NoGToks (suf.drop 1) := fun w hw => hsuf w (List.mem_of_mem_drop hw)
                  exact hnot_I (Or.inr (Or.inr (hxe.symm ▸ anickRel_gcSplit_of_right pre _ hm hr
                    hsuf' (hxe ▸ hvx) (by rw [← hxe, hx_eq]; exact han_x))))
                · set k := i - (pre.length + 2)
                  set suf' := suf.take (k - 1) ++ [.c r q hr] :: suf.drop (k + 1)
                  have hxe : x = pre ++ [fg hm, fc hm] :: [.c b d hbd] :: suf' := by
                    rw [hx_eq, faceToks_mid_getElem ht uu i (by omega) hilt, hfnf]
                    have hsp : uu = (pre ++ [[fg hm, fc hm], [.c b d hbd]]) ++ suf := by
                      simp [uu, List.append_assoc]
                    have htk : uu.take (i - 1) =
                        (pre ++ [[fg hm, fc hm], [.c b d hbd]]) ++ suf.take (k - 1) := by
                      rw [hsp, List.take_append]; congr 1
                      · exact List.take_of_length_le (by simp; omega)
                      · congr 1; simp; omega
                    have hdp : uu.drop (i + 1) = suf.drop (k + 1) := by
                      rw [hsp, List.drop_append,
                        List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
                      congr 1; simp; omega
                    simp [htk, hdp, suf', List.append_assoc]
                  have hsuf' : NoGToks suf' := fun w hw => by
                    simp only [suf', List.mem_append, List.mem_cons] at hw
                    rcases hw with h1 | rfl | h2
                    · exact hsuf w (List.mem_of_mem_take h1)
                    · simp [tokHasG, FGen.isG]
                    · exact hsuf w (List.mem_of_mem_drop h2)
                  exact hnot_I (Or.inr (Or.inr (hxe.symm ▸ anickRel_gcSplit_of_right pre suf' hm hbd
                    hsuf' (hxe ▸ hvx) (by rw [← hxe, hx_eq]; exact han_x))))
    | @cgSplit pre suf a b d hm had hbd hsuf _ =>
      have hpt : _ = Ws + 1 := hpy_tot
      set uu := pre ++ [fc hm, fg hm] :: [fc hm] :: [.c b d hbd] :: suf
      have hpre_ne : pre ≠ [] := by intro h; subst h; have := han_s.2.1 _ rfl; simp at this
      have hnp_ad : notPair a b (.c a d had) :=
        (notPair_iff hm _).2 ⟨fun h => by injection h with _ e; exact hbd.1 e.symm,
          by intro h; cases h⟩
      have hnp_bd : notPair a b (.c b d hbd) :=
        (notPair_iff hm _).2 ⟨fun h => by injection h with e _; exact hm.1 e.symm,
          by intro h; cases h⟩
      have hng_suf := hng_fl hsuf
      by_cases hi0 : i = 0
      · subst hi0
        rcases hhead1 han_s hpre_ne with ⟨l₀, pt, rfl⟩
        have hxe : x = pt ++ [fc hm, fg hm] :: [fc hm] :: [.c b d hbd] :: suf := by
          rw [hx_eq]; rfl
        have hxtot : totalLen x = Ws := by
          simp only [hxe, Ws, totalLen_append, totalLen_cons, List.length_cons, List.length_nil]
          omega
        have hxy_s : lastGPair (([l₀] :: pt) ++ [fc hm, fg hm] :: [.c a d had] :: suf).flatten
            (flatten_hasG hvs.2.2.2) = (a, b) := by
          have : (([l₀] :: pt) ++ [fc hm, fg hm] :: [.c a d had] :: suf).flatten =
              ([l₀] :: pt).flatten ++ ([fc hm, fg hm, .c a d had] ++ suf.flatten) := by simp
          exact lastGPair_of_append_eq hm this (flatten_hasG hvs.2.2.2) (by simp) (fun l hl hlg =>
            by
            simp at hl; rcases hl with rfl | rfl | rfl | hs'
            · cases hlg
            · rfl
            · cases hlg
            · exact ((lastIdxP_eq_zero_iff _ _).1 hng_suf l (List.mem_flatten.2 hs') hlg).elim)
        have hxy_x : lastGPair x.flatten (flatten_hasG hvx.2.2.2) = (a, b) := by
          have : x.flatten = pt.flatten ++ ([fc hm, fg hm, fc hm, .c b d hbd] ++ suf.flatten) :=
            by simp [hxe]
          exact lastGPair_of_append_eq hm this (flatten_hasG hvx.2.2.2) (by simp) (fun l hl hlg =>
            by
            simp at hl; rcases hl with rfl | rfl | rfl | rfl | hs'
            · cases hlg
            · rfl
            · cases hlg
            · cases hlg
            · exact ((lastIdxP_eq_zero_iff _ _).1 hng_suf l (List.mem_flatten.2 hs') hlg).elim)
        refine hlt_of_lg hxtot ?_ ?_
        · rw [hxy_s, hxy_x]; dsimp only
          have h1 : lastIdxP (notPair a b) [fc hm, fg hm, .c a d had] = 3 := by
            simp [lastIdxP_cons, lastIdxP_nil, hnp_ad]
          have h2 : lastIdxP (notPair a b) [fc hm, fg hm, fc hm, .c b d hbd] = 4 := by
            simp [lastIdxP_cons, lastIdxP_nil, hnp_bd]
          have hs_eq : (([l₀] :: pt) ++ [fc hm, fg hm] :: [.c a d had] :: suf).flatten =
              ((l₀ :: pt.flatten) ++ [fc hm, fg hm, .c a d had]) ++ suf.flatten :=
                by simp [List.append_assoc]
          have hx_eq' : x.flatten =
              (pt.flatten ++ [fc hm, fg hm, fc hm, .c b d hbd]) ++ suf.flatten :=
                by simp [hxe, List.append_assoc]
          by_cases hr : lastIdxP (notPair a b) suf.flatten = 0
          · have hL : lastIdxP (notPair a b) x.flatten = pt.flatten.length + 4 := by
              rw [hx_eq', lastIdxP_append, if_pos hr, lastIdxP_append, h2]; simp
            have hR : lastIdxP (notPair a b)
                (([l₀] :: pt) ++ [fc hm, fg hm] :: [.c a d had] :: suf).flatten =
                pt.flatten.length + 4 := by
              rw [hs_eq, lastIdxP_append, if_pos hr, lastIdxP_append, h1]; simp
            rw [hL, hR]
          · have hL : lastIdxP (notPair a b) x.flatten =
                (pt.flatten.length + 4) + lastIdxP (notPair a b) suf.flatten := by
              rw [hx_eq', lastIdxP_append, if_neg hr]; simp
            have hR : lastIdxP (notPair a b)
                (([l₀] :: pt) ++ [fc hm, fg hm] :: [.c a d had] :: suf).flatten =
                (pt.flatten.length + 4) + lastIdxP (notPair a b) suf.flatten := by
              rw [hs_eq, lastIdxP_append, if_neg hr]; simp
            rw [hL, hR]
        · have hs_eq : (([l₀] :: pt) ++ [fc hm, fg hm] :: [.c a d had] :: suf).flatten =
              ((l₀ :: pt.flatten) ++ [fc hm, fg hm, .c a d had]) ++ suf.flatten :=
                by simp [List.append_assoc]
          have hx_eq' : x.flatten =
              (pt.flatten ++ [fc hm, fg hm, fc hm, .c b d hbd]) ++ suf.flatten :=
                by simp [hxe, List.append_assoc]
          have hg1 : lastIdxP (fun l : FGen C μ => l.isG = true)
              [fc hm, fg hm, .c a d had] = 2 := by
            simp [lastIdxP_cons, lastIdxP_nil, FGen.isG]
          have hg2 : lastIdxP (fun l : FGen C μ => l.isG = true)
              [fc hm, fg hm, fc hm, .c b d hbd] = 2 := by
            simp [lastIdxP_cons, lastIdxP_nil, FGen.isG]
          rw [hx_eq', lastIdxP_append, if_pos hng_suf, lastIdxP_append, hg2,
            hs_eq, lastIdxP_append, if_pos hng_suf, lastIdxP_append, hg1]; simp
      · by_cases hi1 : i < pre.length
        · rcases anick_face_mid_dichotomy (i := i) hvpy han_py (by omega)
            (Nat.lt_trans hi1 (by simp [uu])) with
            hd2 | ⟨_, han_x, _⟩
          · exact hlt_of_tot (by rw [hWs_s, hx_eq]; omega)
          · exfalso
            have hxe : x = faceToks ht pre i ++
                [fc hm, fg hm] :: [fc hm] :: [.c b d hbd] :: suf := by
              rw [hx_eq]; exact faceToks_prefix_part ht pre _ i hpre_ne hi1
            exact hnot_I (Or.inr (Or.inr (hxe.symm ▸ anickRel_cgSplit_of_right (faceToks ht pre i)
              suf
              hm hbd hsuf (hxe ▸ hvx) (by rw [← hxe, hx_eq]; exact han_x))))
        · by_cases hi2 : i = pre.length ∨ i = pre.length + 1
          · rcases anick_face_mid_dichotomy (i := i) hvpy han_py (by omega)
              (by rcases hi2 with he | he <;> rw [he] <;> simp [uu]) with
              hd2 | ⟨_, _, _, _, _, hvi, hsub⟩
            · exact hlt_of_tot (by rw [hWs_s, hx_eq]; omega)
            · exfalso
              rcases hi2 with he | he
              · have : uu[i]'(by simp [uu]; omega) = [fc hm, fg hm] := by
                  simp only [uu, he]; rw [List.getElem_append_right le_rfl]; simp
                rw [this] at hvi; simp at hvi
              · have : uu[i - 1]'(by simp [uu]; omega) = [fc hm, fg hm] := by
                  simp only [uu, show i - 1 = pre.length by omega]
                  rw [List.getElem_append_right le_rfl]; simp
                rcases hsub with ⟨_, _, hue, _⟩ | ⟨_, _, _, _, _, hue, _⟩ <;>
                  rw [this] at hue <;> simp at hue
          · by_cases hilast : i = uu.length
            · have han_x : IsAnick ht x := by
                have hsp : uu = x ++ [uu.getLast hvpy.1] := by
                  rw [hx_eq, hilast, faceToks_last_eq ht uu hvpy.1]
                  exact (List.dropLast_append_getLast hvpy.1).symm
                exact isAnick_prefix ht (hsp ▸ han_py) hvx.1
              rcases (show suf = [] ∨ ∃ s₀ st, suf = s₀ :: st by
                cases suf with | nil => exact Or.inl rfl | cons s₀ st => exact Or.inr ⟨s₀, st, rfl⟩)
                with hs | ⟨s₀, st, hs⟩
              · have hxe : x = pre ++ [[fc hm, fg hm], [fc hm]] := by
                  rw [hx_eq, hilast, faceToks_last_eq ht uu hvpy.1]
                  simp only [uu, hs]
                  rw [show pre ++ [[fc hm, fg hm], [fc hm], [FGen.c b d hbd]] =
                    (pre ++ [[fc hm, fg hm], [fc hm]]) ++ [[FGen.c b d hbd]] by simp,
                    List.dropLast_append_of_ne_nil (by simp)]; simp
                have hxtot : totalLen x = Ws := by
                  simp [hxe, Ws, hs, totalLen_append, totalLen_cons]
                by_cases hspx : IsSpecial x
                · rcases isSpecial_isPure hspx with ⟨_, _, hm', hp⟩
                  have hpl0 : lastIdxP (notPair (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).1
                      (lastGPair x.flatten (flatten_hasG hvx.2.2.2)).2) x.flatten = 0 :=
                    (pLead_eq_zero_iff_isPure _).2 ⟨_, _, hm', hp⟩
                  exact hlt_of_pl hxtot (hpl0 ▸ hpl_s_pos)
                · exfalso
                  have han_p : IsAnick ht (pre ++ [[fc hm, fg hm]]) :=
                    ((isAnick_snoc_iff ht pre [fc hm, fg hm] [fc hm]).1 (hxe ▸ han_x)).1
                  have hnsp_p : ¬ IsSpecial (pre ++ [[fc hm, fg hm]]) := fun hsp => by
                    rcases isSpecial_isPure hsp with ⟨a', b', hm', hp⟩
                    have hab : a = a' ∧ b = b' := by
                      rcases hp [fc hm, fg hm] (by simp) (fg hm) (by simp) with hc | hg
                      · cases hc
                      · injection hg with e1 e2; exact ⟨e1, e2⟩
                    rcases hab with ⟨rfl, rfl⟩
                    refine hspx (pure_anick_isSpecial hm hvx han_x fun w hw => ?_)
                    rw [hxe] at hw; simp at hw; rcases hw with hp' | rfl | rfl
                    · exact hp w (by simp [hp'])
                    · exact hp _ (by simp)
                    · intro l hl; simp at hl; exact Or.inl hl
                  exact hnot_I (Or.inr (Or.inr (hxe.symm ▸ AnickRel.cgAppC pre hm han_p hnsp_p)))
              · exfalso
                have hdl : ([.c b d hbd] :: s₀ :: st).dropLast =
                    [.c b d hbd] :: (s₀ :: st).dropLast :=
                  List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)
                have hxe : x = pre ++ [fc hm, fg hm] :: [fc hm] ::
                    [.c b d hbd] :: (s₀ :: st).dropLast := by
                  rw [hx_eq, hilast, faceToks_last_eq ht uu hvpy.1]
                  simp only [uu, hs]
                  rw [show pre ++ [fc hm, fg hm] :: [fc hm] :: [.c b d hbd] :: s₀ :: st =
                    (pre ++ [[fc hm, fg hm], [fc hm]]) ++ ([.c b d hbd] :: s₀ :: st) by
                      simp [List.append_assoc],
                    List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), hdl]
                  simp [List.append_assoc]
                have hsuf' : NoGToks (s₀ :: st).dropLast := fun w hw =>
                  hsuf w (hs ▸ List.dropLast_subset _ hw)
                exact hnot_I (Or.inr (Or.inr (hxe.symm ▸ anickRel_cgSplit_of_right pre _ hm hbd
                  hsuf' (hxe ▸ hvx) (hxe ▸ han_x))))
            · have hilt : i < uu.length := by omega
              rcases anick_face_mid_dichotomy hvpy han_py (by omega) hilt with
                hd2 | ⟨_, han_x, p, q, h2, _, hsub⟩
              · exact hlt_of_tot (by rw [hWs_s, hx_eq]; omega)
              · exfalso
                have hfnf_ng : ∃ r hr, fnf ht (uu[i - 1]'(by omega) ++ uu[i]'hilt) =
                    [.c r q hr] := by
                  rcases hsub with ⟨r, h1, _, hf⟩ | ⟨_, _, _, _, _, hue, _⟩
                  · exact ⟨r, tameLT_trans ht h1 h2, hf⟩
                  · exfalso
                    have hmem : uu[i - 1]'(by omega) ∈ ([.c b d hbd] :: suf) := by
                      have : uu[i - 1]'(by omega) =
                          ([.c b d hbd] :: suf)[i - 1 - (pre.length + 2)]'(by
                            simp [uu] at hilt; simp; omega) := by
                        simp only [uu, show pre ++ [fc hm, fg hm] :: [fc hm] ::
                            [.c b d hbd] :: suf =
                          (pre ++ [[fc hm, fg hm], [fc hm]]) ++ ([.c b d hbd] :: suf) by
                            simp [List.append_assoc]]
                        rw [List.getElem_append_right (by simp; omega)]; simp
                      rw [this]; exact List.getElem_mem _
                    rcases List.mem_cons.1 hmem with he | hms
                    · rw [hue] at he; simp at he
                    · have := hsuf _ hms; rw [hue] at this; simp [tokHasG, FGen.isG] at this
                rcases hfnf_ng with ⟨r, hr, hfnf⟩
                by_cases hi_hd : i = pre.length + 3
                · have hbr : r = b := by
                    have hue : uu[i - 1]'(by omega) = [.c b d hbd] := by
                      simp only [uu, show i - 1 = pre.length + 2 by omega]
                      rw [List.getElem_append_right (by omega)]; simp
                    rcases hsub with ⟨r', h1, hue', hf'⟩ | ⟨_, _, _, _, _, hue', _⟩
                    · have hrr : r = r' := by
                        have := hfnf.symm.trans hf'
                        simp only [List.cons.injEq, FGen.c.injEq] at this; exact this.1.1
                      rw [hue] at hue'; simp only [List.cons.injEq, FGen.c.injEq] at hue'
                      exact hrr.trans hue'.1.1.symm
                    · rw [hue] at hue'; simp at hue'
                  cases hbr
                  have hxe : x = pre ++ [fc hm, fg hm] :: [fc hm] ::
                      [.c b q hr] :: suf.drop 1 := by
                    rw [hx_eq, faceToks_mid_getElem ht uu i (by omega) hilt, hfnf]
                    have htk : uu.take (i - 1) = pre ++ [[fc hm, fg hm], [fc hm]] := by
                      simp only [uu, show i - 1 = pre.length + 2 by omega,
                        show pre ++ [fc hm, fg hm] :: [fc hm] :: [.c b d hbd] :: suf =
                          (pre ++ [[fc hm, fg hm], [fc hm]]) ++ ([.c b d hbd] :: suf) by
                            simp [List.append_assoc]]
                      exact List.take_left' (by simp)
                    have hdp : uu.drop (i + 1) = suf.drop 1 := by
                      simp only [uu, hi_hd, show pre ++ [fc hm, fg hm] :: [fc hm] ::
                          [.c b d hbd] :: suf =
                        (pre ++ [[fc hm, fg hm], [fc hm], [.c b d hbd]]) ++ suf by
                          simp [List.append_assoc]]
                      rw [List.drop_append]; simp
                    simp [htk, hdp, List.append_assoc]
                  have hsuf' : NoGToks (suf.drop 1) := fun w hw => hsuf w (List.mem_of_mem_drop hw)
                  exact hnot_I (Or.inr (Or.inr (hxe.symm ▸ anickRel_cgSplit_of_right pre _ hm hr
                    hsuf' (hxe ▸ hvx) (by rw [← hxe, hx_eq]; exact han_x))))
                · set k := i - (pre.length + 3)
                  set suf' := suf.take (k - 1) ++ [.c r q hr] :: suf.drop (k + 1)
                  have hxe : x = pre ++ [fc hm, fg hm] :: [fc hm] :: [.c b d hbd] :: suf' := by
                    rw [hx_eq, faceToks_mid_getElem ht uu i (by omega) hilt, hfnf]
                    have hsp : uu = (pre ++ [[fc hm, fg hm], [fc hm], [.c b d hbd]]) ++ suf := by
                      simp [uu, List.append_assoc]
                    have htk : uu.take (i - 1) =
                        (pre ++ [[fc hm, fg hm], [fc hm], [.c b d hbd]]) ++ suf.take (k - 1) := by
                      rw [hsp, List.take_append]; congr 1
                      · exact List.take_of_length_le (by simp; omega)
                      · congr 1; simp; omega
                    have hdp : uu.drop (i + 1) = suf.drop (k + 1) := by
                      rw [hsp, List.drop_append,
                        List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
                      congr 1; simp; omega
                    simp [htk, hdp, suf', List.append_assoc]
                  have hsuf' : NoGToks suf' := fun w hw => by
                    simp only [suf', List.mem_append, List.mem_cons] at hw
                    rcases hw with h1 | rfl | h2
                    · exact hsuf w (List.mem_of_mem_take h1)
                    · simp [tokHasG, FGen.isG]
                    · exact hsuf w (List.mem_of_mem_drop h2)
                  exact hnot_I (Or.inr (Or.inr (hxe.symm ▸ anickRel_cgSplit_of_right pre suf' hm hbd
                    hsuf' (hxe ▸ hvx) (by rw [← hxe, hx_eq]; exact han_x))))

private noncomputable def nfWeakRank {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) :
    (nfPairing ht μ).WeakRankFunction RankTy where
  rank x :=
    rankToks ht (sigEquiv ht μ x.1).1 (sigEquiv ht μ x.1).2
      (nfPairing_pairRel ht μ x).choose
  lt {x y} hxy hdim := by
    let e := sigEquiv ht μ
    set fi := (nfPairing_pairRel ht μ y).choose
    have hpry : PairRel ht (e y.1).1 (e ((nfPairing ht μ).p y).1).1 fi :=
      (nfPairing_pairRel ht μ y).choose_spec
    set fix := (nfPairing_pairRel ht μ x).choose
    have hprx : PairRel ht (e x.1).1 (e ((nfPairing ht μ).p x).1).1 fix :=
      (nfPairing_pairRel ht μ x).choose_spec
    have hle : x.1.toN ≤ ((nfPairing ht μ).p y).1.toN := hxy.2.le
    rcases SSet.N.le_iff_exists_mono.1 hle with ⟨f, hf, hmap⟩
    have hpy_dim : ((nfPairing ht μ).p y).1.dim = x.1.dim + 1 := by
      have h1 : (e y.1).1.length = y.1.dim := sigEquiv_length ht μ y.1
      have h2 : (e ((nfPairing ht μ).p y).1).1.length = ((nfPairing ht μ).p y).1.dim :=
        sigEquiv_length ht μ ((nfPairing ht μ).p y).1
      have h3 := ((pairRel_master ht).2.2.2.2.2 _ _ fi (e y.1).2 hpry).1
      omega
    have hex_i : ∃ i ≤ (e ((nfPairing ht μ).p y).1).1.length,
        (e x.1).1 = faceToks ht (e ((nfPairing ht μ).p y).1).1 i := by
      have hgen : ∀ (d₁ d₂ : ℕ) (hd : d₂ = d₁ + 1)
          (sx : (nerve (NFCat ht μ)).obj (op (SimplexCategory.mk d₁)))
          (sy : (nerve (NFCat ht μ)).obj (op (SimplexCategory.mk d₂)))
          (g : SimplexCategory.mk d₁ ⟶ SimplexCategory.mk d₂) [Mono g],
          (nerve (NFCat ht μ)).map g.op sy = sx →
          ∃ i ≤ (simplexToToks sy).length,
            simplexToToks sx = faceToks ht (simplexToToks sy) i := by
        rintro d _ rfl sx sy g _ hg
        obtain ⟨j, rfl⟩ := SimplexCategory.eq_δ_of_mono g
        refine ⟨j.1, by simp [simplexToToks]; omega, ?_⟩
        rw [← hg]; exact simplexToToks_δ (d := d) sy j
      exact @hgen x.1.dim ((nfPairing ht μ).p y).1.dim hpy_dim x.1.simplex
        ((nfPairing ht μ).p y).1.simplex f hf hmap
    rcases hex_i with ⟨i, hi, hxe⟩
    have hne : i ≠ fi := fun he => by
      subst he
      have hfc := ((pairRel_master ht).2.2.2.2.2 _ _ fi (e y.1).2 hpry).2.2.1
      have hxy_eq : x = y :=
        Subtype.ext (e.injective (Subtype.ext (hxe.trans hfc)))
      exact hxy.1 hxy_eq
    exact rankToks_step_lt (e y.1).2 hpry hi hne hxe (e x.1).2 hprx

private lemma nfPairing_isRegular {C : Type u} [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) :
    (nfPairing ht μ).IsRegular :=
  @SSet.Subcomplex.Pairing.WeakRankFunction.isRegular _ _
    (nfPairing ht μ) RankTy _ _ (nfPairing_isProper ht μ) (nfWeakRank ht μ)

/-- For every small tame category `C` and every subset `μ` of morphisms of `C`, the classifying
space `BC[μ]` is homotopy equivalent to `BC`. -/
private theorem enhanced_homotopyEquiv (C : Type u) [SmallCategory C]
    (ht : IsTameCategory C) (μ : Set (Morphism C)) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (classifyingSpace (Enhanced C μ)) (classifyingSpace C)) := by
  have hsdr : IsTopSDR (SSet.toTop.map (baseSubcomplex ht μ).ι) :=
    @regularPairing_isTopSDR _ (baseSubcomplex ht μ)
      (nfPairing ht μ) (nfPairing_isRegular ht μ)
  let e₁ : ContinuousMap.HomotopyEquiv
      (classifyingSpace (Enhanced C μ)) (SSet.toTop.obj (nerve (NFCat ht μ))) :=
    (TopCat.homeoOfIso (SSet.toTop.mapIso (nerveEnhancedIso ht μ))).toHomotopyEquiv
  let e₂ : ContinuousMap.HomotopyEquiv
      (SSet.toTop.obj (nerve (NFCat ht μ)))
      (SSet.toTop.obj (baseSubcomplex ht μ : SSet.{u})) :=
    hsdr.homotopyEquiv
  let e₃ : ContinuousMap.HomotopyEquiv
      (SSet.toTop.obj (baseSubcomplex ht μ : SSet.{u})) (classifyingSpace C) :=
    (TopCat.homeoOfIso (SSet.toTop.mapIso (nerveBaseIso ht μ).symm)).toHomotopyEquiv
  exact ⟨(e₁.trans e₂).trans e₃⟩

end Proof

theorem OMA.solution : type_of% @OMA.S_mo_137201.main :=
  fun C _ _ ht μ _ => enhanced_homotopyEquiv C ht μ
