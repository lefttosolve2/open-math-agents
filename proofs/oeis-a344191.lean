import OMAStatements.S_oeis_a344191
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
open Finset
open scoped BigOperators

namespace CombCatalan

def q0 : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ _ r => q0 r + 1

def graft : BinaryTree Unit → BinaryTree Unit → BinaryTree Unit
  | .nil, s => s
  | .node _ l r, s => .node () l (graft r s)

def cut : BinaryTree Unit → ℕ → BinaryTree Unit × BinaryTree Unit
  | t, 0 => (.nil,t)
  | .nil, _ + 1 => (.nil,.nil)
  | .node _ l r, k + 1 => let (a,b) := cut r k; (.node () l a,b)

theorem q1 (t s : BinaryTree Unit) :
    (graft t s).numNodes = t.numNodes + s.numNodes := by
  induction t with
  | nil => simp [graft]
  | node x l r hl hr => simp [graft, hr]; omega

theorem q2 (t s : BinaryTree Unit) :
    q0 (graft t s) = q0 t + q0 s := by
  induction t with
  | nil => simp [graft, q0]
  | node x l r hl hr => simp [graft, q0, hr]; omega

theorem q3 (t s : BinaryTree Unit) :
    cut (graft t s) (q0 t) = (t,s) := by
  induction t with
  | nil => simp [graft, q0, cut]
  | node x l r hl hr => cases x; simp [graft, q0, cut, hr]

theorem q4 (t : BinaryTree Unit) (j : ℕ) (hj : j ≤ q0 t) :
    graft (cut t j).1 (cut t j).2 = t ∧ q0 (cut t j).1 = j := by
  induction t generalizing j with
  | nil =>
      have : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      exact ⟨rfl,rfl⟩
  | node x l r hl hr =>
      cases x
      cases j with
      | zero => exact ⟨rfl,rfl⟩
      | succ j =>
          have h := hr j (by simp [q0] at hj; omega)
          simp only [cut, graft, q0] at *
          cases hc : cut r j with
          | mk a b => simp [hc] at h ⊢; exact h

theorem q5 (t : BinaryTree Unit) : q0 t ≤ t.numNodes := by
  induction t with
  | nil => exact Nat.le_refl _
  | node x l r hl hr => simp [q0]; omega

def toTree (n : ℕ)
    (p : Σ t : ↥(BinaryTree.treesOfNumNodesEq n), Fin (q0 t.val + 1)) :
    ↥(BinaryTree.treesOfNumNodesEq (n+1)) := by
  obtain ⟨⟨t,ht⟩,⟨j,hj⟩⟩ := p
  have h := (q4 t j (Nat.le_of_lt_succ hj)).1
  have hn := q1 (cut t j).1 (cut t j).2
  rw [h] at hn
  exact ⟨.node () (cut t j).1 (cut t j).2, by simpa [← hn] using ht⟩

def q6 (n : ℕ) (p : ↥(BinaryTree.treesOfNumNodesEq (n+1))) :
    Σ t : ↥(BinaryTree.treesOfNumNodesEq n), Fin (q0 t.val + 1) := by
  obtain ⟨t,ht⟩ := p
  cases t with
  | nil => simp at ht
  | node x l r =>
      exact ⟨⟨graft l r, by simpa [q1] using ht⟩,
        ⟨q0 l, by rw [q2]; omega⟩⟩

def q7 (n : ℕ) :
    (Σ t : ↥(BinaryTree.treesOfNumNodesEq n), Fin (q0 t.val + 1)) ≃
      ↥(BinaryTree.treesOfNumNodesEq (n+1)) where
  toFun := toTree n
  invFun := q6 n
  left_inv := by
    rintro ⟨⟨t,ht⟩,⟨j,hj⟩⟩
    have h := q4 t j (Nat.le_of_lt_succ hj)
    apply Sigma.ext
    · exact Subtype.ext h.1
    · apply (Fin.heq_ext_iff (by
        change q0 (graft (cut t j).1 (cut t j).2) + 1 = q0 t + 1
        rw [h.1])).2
      exact h.2
  right_inv := by
    rintro ⟨t,ht⟩
    cases t with
    | nil => simp at ht
    | node x l r =>
      cases x
      apply Subtype.ext
      change BinaryTree.node () (cut (graft l r) (q0 l)).1
        (cut (graft l r) (q0 l)).2 = BinaryTree.node () l r
      simp [q3]

theorem q8 (n : ℕ) :
    (∑ s ∈ BinaryTree.treesOfNumNodesEq n, (q0 s + 1)) = catalan (n+1) := by
  classical
  have h := Fintype.card_congr (q7 n)
  rw [Fintype.card_sigma, Fintype.card_coe, BinaryTree.treesOfNumNodesEq_card_eq_catalan] at h
  simp only [Fintype.card_fin] at h
  exact (Finset.sum_attach _ (fun s => q0 s + 1)).symm.trans h

theorem q9 (n : ℕ) : (n+2)*catalan (n+1) = 2*(2*n+1)*catalan n := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0<n+1 by omega)
  rw [mul_left_comm (n+1) (2*(2*n+1))]; simpa [mul_assoc] using h

theorem qa (n : ℕ) :
    (n+2) * (∑ s ∈ BinaryTree.treesOfNumNodesEq n, (s.numNodes + 1 - q0 s)) =
      catalan n * (n^2+2) := by
  have hsum :
      (∑ s ∈ BinaryTree.treesOfNumNodesEq n, (s.numNodes + 1 - q0 s)) + catalan (n+1) =
        (n+2)*catalan n := by
    rw [← q8 n, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ BinaryTree.treesOfNumNodesEq n, (n+2) := by
        apply Finset.sum_congr rfl
        intro s hs
        have hn := BinaryTree.mem_treesOfNumNodesEq.mp hs
        have hle := q5 s
        omega
      _ = _ := by simp [BinaryTree.treesOfNumNodesEq_card_eq_catalan, mul_comm]
  have hh := congrArg ((n+2)*·) hsum
  rw [mul_add, q9] at hh
  have ringid : (n+2)*((n+2)*catalan n) =
      catalan n * (n^2+2) + 2*(2*n+1)*catalan n := by ring
  exact Nat.add_right_cancel (hh.trans ringid)

end CombCatalan

namespace CombInterval
open OMA.S_oeis_a344191

abbrev T := BinaryTree Unit
abbrev qb := List T

def spine : T → qb
  | .nil => []
  | .node _ l r => l :: spine r

def qc : qb → T
  | [] => .nil
  | t::s => .node () t (qc s)

@[simp] theorem qd (f : qb) : spine (qc f) = f := by
  induction f with
  | nil => rfl
  | cons x f ih => simp [spine,qc,ih]

@[simp] theorem qe (t : T) : qc (spine t) = t := by
  induction t with
  | nil => rfl
  | node u l r il ir => cases u; simp [spine,qc,ir]

inductive Split : qb → qb → Prop
  | here (x y : T) (f : qb) : Split (.node () x y :: f) (x :: y :: f)
  | there (x : T) {f g : qb} : Split f g → Split (x::f) (x::g)

theorem qf {s t : T} (h : RightArmRotation s t) : Split (spine s) (spine t) := by
  induction h with
  | root x y z => exact .here x y (spine z)
  | right l _ h => exact .there l h

theorem qg {f g : qb} (h : Split f g) : RightArmRotation (qc f) (qc g) := by
  induction h with
  | here x y f => exact .root x y (qc f)
  | there x h ih => exact .right x ih

def qh := Relation.ReflTransGen Split

theorem qi {s t : T} : Below s t ↔ qh (spine s) (spine t) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ rot ih => exact .tail ih (qf rot)
  · intro h
    have hm : ∀ f g, qh f g → Below (qc f) (qc g) := by
      intro f g h
      induction h with
      | refl => exact .refl
      | tail _ rot ih => exact .tail ih (qg rot)
    simpa using hm _ _ h

def qj (f : qb) : ℕ := (f.map BinaryTree.numLeaves).sum

@[simp] theorem qk : qj [] = 0 := rfl
@[simp] theorem leaves_cons (t : T) (f : qb) :
    qj (t::f) = t.numLeaves + qj f := rfl
@[simp] theorem ql (f g : qb) :
    qj (f++g) = qj f+qj g := by simp [qj]

theorem qm {a b c d : qb} (h₁ : a++b=c++d) (h₂ : qj a=qj c) :
    a=c ∧ b=d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl,h₁⟩
    | cons x c => have := x.numLeaves_pos; simp at h₂; omega
  | cons a f ih =>
    cases c with
    | nil => have := a.numLeaves_pos; simp at h₂; omega
    | cons c g =>
      have he := List.cons.inj h₁
      have hh := he.1
      subst c
      have hc : qj f=qj g := by simp at h₂; exact h₂
      obtain ⟨rfl,rfl⟩ := ih he.2 hc
      exact ⟨rfl,rfl⟩

def Cut : T → Type
  | .nil => Unit
  | .node _ l r => Option (Cut l × Cut r)

def qn : (t : T) → Cut t
  | .nil => ()
  | .node .. => none

def CutF : qb → Type
  | [] => Unit
  | t::f => Cut t × CutF f

def qo : (f : qb) → CutF f
  | [] => ()
  | t::f => (qn t,qo f)

def qp : (t : T) → Cut t → qb
  | .nil, _ => [.nil]
  | .node u l r, c => match c with
    | none => [.node u l r]
    | some (a,b) => qp l a ++ qp r b

def qq : (f : qb) → CutF f → qb
  | [], _ => []
  | t::f, (a,b) => qp t a ++ qq f b

@[simp] theorem render_zero (t : T) : qp t (qn t) = [t] := by cases t <;> rfl

@[simp] theorem qr (f : qb) : qq f (qo f) = f := by
  induction f with
  | nil => rfl
  | cons t f ih => simp [qq,qo,ih]

@[simp] theorem qs (t : T) (a : Cut t) : qj (qp t a) = t.numLeaves := by
  induction t with
  | nil => rfl
  | node u l r il ir =>
    change Option (Cut l × Cut r) at a
    cases a with
    | none => simp [qp]
    | some c => rcases c with ⟨a,b⟩; simp [qp,il,ir,BinaryTree.numLeaves]

theorem qt (t : T) (a : Cut t) : qp t a ≠ [] := by
  intro h
  have hp := t.numLeaves_pos
  rw [← qs t a,h,qk] at hp
  omega

theorem qu (t : T) : Function.Injective (qp t) := by
  induction t with
  | nil => intro a b h; change Unit at a b; cases a; cases b; rfl
  | node u l r il ir =>
    intro a b h
    change Option (Cut l × Cut r) at a b
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        rcases b with ⟨x,y⟩
        change [.node u l r] = qp l x ++ qp r y at h
        have lp : 0 < (qp l x).length := List.length_pos_iff.mpr (qt l x)
        have rp : 0 < (qp r y).length := List.length_pos_iff.mpr (qt r y)
        have len := congrArg List.length h
        simp at len
        omega
    | some a =>
      cases b with
      | none =>
        rcases a with ⟨x,y⟩
        change qp l x ++ qp r y = [.node u l r] at h
        have lp : 0 < (qp l x).length := List.length_pos_iff.mpr (qt l x)
        have rp : 0 < (qp r y).length := List.length_pos_iff.mpr (qt r y)
        have len := congrArg List.length h
        simp at len
        omega
      | some b =>
        rcases a with ⟨a₁,a₂⟩
        rcases b with ⟨b₁,b₂⟩
        change qp l a₁ ++ qp r a₂ = qp l b₁ ++ qp r b₂ at h
        obtain ⟨h₁,h₂⟩ := qm h (by simp)
        rw [il h₁,ir h₂]

theorem qv (f : qb) : Function.Injective (qq f) := by
  induction f with
  | nil => intro a b _; change Unit at a b; cases a; cases b; rfl
  | cons t f ih =>
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    change qp t a ++ qq f b = qp t a' ++ qq f b' at h
    obtain ⟨h₁,h₂⟩ := qm h (by simp)
    exact Prod.ext (qu t h₁) (ih h₂)

theorem qx {a b : qb} (h : Split a b) (c : qb) : Split (a++c) (b++c) := by
  induction h with
  | here x y f => exact .here x y (f++c)
  | there x _ ih => exact .there x ih

theorem qy {a b : qb} (h : Split a b) (c : qb) : Split (c++a) (c++b) := by
  induction c with
  | nil => exact h
  | cons x c ih => exact .there x ih

theorem qz {a b g : qb} (h : Split (a++b) g) :
    (∃ a', Split a a' ∧ g=a'++b) ∨ (∃ b', Split b b' ∧ g=a++b') := by
  induction a generalizing g with
  | nil => exact Or.inr ⟨g,h,rfl⟩
  | cons x a ih =>
    cases h with
    | here i j => exact Or.inl ⟨i::j::a,.here i j a,rfl⟩
    | there _ h =>
      rcases ih h with ⟨a',ha,rfl⟩ | ⟨b',hb,rfl⟩
      · exact Or.inl ⟨_ :: a',.there _ ha,rfl⟩
      · exact Or.inr ⟨b',hb,rfl⟩

theorem qA {a b : qb} (h : qh a b) (c : qb) :
    qh (a++c) (b++c) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (qx h c)

theorem qB {a b : qb} (h : qh a b) (c : qb) :
    qh (c++a) (c++b) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (qy h c)

theorem qC {a b c d : qb} (h : qh a b) (g : qh c d) :
    qh (a++c) (b++d) :=
  (qA h c).trans (qB g b)

def cutLe : (t : T) → Cut t → Cut t → Prop
  | .nil, _, _ => True
  | .node _ l r, a, b => match a,b with
    | none,_ => True
    | some _,none => False
    | some (x,y),some (z,w) => cutLe l x z ∧ cutLe r y w

def qD : (f : qb) → CutF f → CutF f → Prop
  | [], _, _ => True
  | t::f,(x,y),(z,w) => cutLe t x z ∧ qD f y w

theorem qE (t : T) (a : Cut t) : cutLe t a a := by
  induction t with
  | nil => trivial
  | node u l r il ir =>
    change Option (Cut l × Cut r) at a
    cases a with
    | none => trivial
    | some a => exact ⟨il a.1,ir a.2⟩

theorem qF (t : T) (a : Cut t) : cutLe t (qn t) a := by cases t <;> trivial

theorem qG (t : T) (a : Cut t) (h : cutLe t a (qn t)) :
    a=qn t := by
  cases t with
  | nil => change Unit at a; cases a; rfl
  | node u l r =>
    change Option (Cut l × Cut r) at a
    cases a with
    | none => rfl
    | some => exact h.elim

theorem qH (t : T) {a b c : Cut t}
    (h₁ : cutLe t a b) (h₂ : cutLe t b c) : cutLe t a c := by
  induction t with
  | nil => trivial
  | node u l r il ir =>
    change Option (Cut l × Cut r) at a b c
    rcases a with _ | a
    · trivial
    rcases b with _ | b
    · exact h₁.elim
    rcases c with _ | c
    · exact h₂.elim
    exact ⟨il h₁.1 h₂.1,ir h₁.2 h₂.2⟩

theorem qI (f : qb) (a : CutF f) : qD f a a := by
  induction f with
  | nil => trivial
  | cons t f ih => exact ⟨qE t a.1,ih a.2⟩

theorem qJ (f : qb) {a b c : CutF f}
    (h₁ : qD f a b) (h₂ : qD f b c) : qD f a c := by
  induction f with
  | nil => trivial
  | cons t f ih => exact ⟨qH t h₁.1 h₂.1,ih h₁.2 h₂.2⟩

theorem qK (f : qb) (a : CutF f) : qD f (qo f) a := by
  induction f with
  | nil => trivial
  | cons t f ih => exact ⟨qF t a.1,ih a.2⟩

theorem qL (f : qb) (a : CutF f) (h : qD f a (qo f)) :
    a=qo f := by
  induction f with
  | nil => change Unit at a; cases a; rfl
  | cons t f ih => exact Prod.ext (qG t a.1 h.1) (ih a.2 h.2)

theorem qM (t : T) {a b : Cut t} (h : cutLe t a b) :
    qh (qp t a) (qp t b) := by
  induction t with
  | nil => exact .refl
  | node u l r il ir =>
    cases u
    change Option (Cut l × Cut r) at a b
    rcases a with _ | a
    · rcases b with _ | ⟨x,y⟩
      · exact .refl
      · have hstart : qh [BinaryTree.node () l r] ([l]++[r]) :=
          .single (.here l r [])
        exact hstart.trans (qC
          (by simpa using il (qF l x))
          (by simpa using ir (qF r y)))
    · rcases b with _ | ⟨x,y⟩
      · exact h.elim
      · exact qC (il h.1) (ir h.2)

theorem qN (f : qb) {a b : CutF f} (h : qD f a b) :
    qh (qq f a) (qq f b) := by
  induction f with
  | nil => exact .refl
  | cons t f ih => exact qC (qM t h.1) (ih h.2)

theorem qO (t : T) (a : Cut t) {g : qb} (h : Split (qp t a) g) :
    ∃ b : Cut t, cutLe t a b ∧ g=qp t b := by
  induction t generalizing g with
  | nil =>
    change Split [BinaryTree.nil] g at h
    cases h with
    | there _ h => cases h
  | node u l r il ir =>
    cases u
    change Option (Cut l × Cut r) at a
    rcases a with _ | ⟨a,b⟩
    · change Split [BinaryTree.node () l r] g at h
      cases h with
      | here =>
        refine ⟨some (qn l,qn r), trivial, ?_⟩
        change l::r::[] = qp l (qn l) ++ qp r (qn r)
        simp
      | there _ step => cases step
    · change Split (qp l a ++ qp r b) g at h
      rcases qz h with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
      · obtain ⟨x,hxx,rfl⟩ := il a hx
        exact ⟨some (x,b),⟨hxx,qE r b⟩,rfl⟩
      · obtain ⟨y,hyy,rfl⟩ := ir b hy
        exact ⟨some (a,y),⟨qE l a,hyy⟩,rfl⟩

theorem qP (f : qb) (a : CutF f) {g : qb} (h : Split (qq f a) g) :
    ∃ b : CutF f, qD f a b ∧ g=qq f b := by
  induction f generalizing g with
  | nil => cases h
  | cons t f ih =>
    rcases a with ⟨a,b⟩
    change Split (qp t a ++ qq f b) g at h
    rcases qz h with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
    · obtain ⟨x,hxx,rfl⟩ := qO t a hx
      exact ⟨(x,b),⟨hxx,qI f b⟩,rfl⟩
    · obtain ⟨y,hyy,rfl⟩ := ih b hy
      exact ⟨(a,y),⟨qE t a,hyy⟩,rfl⟩

theorem qQ (f : qb) (a : CutF f) {g : qb}
    (h : qh (qq f a) g) : ∃ b, qD f a b ∧ g=qq f b := by
  induction h with
  | refl => exact ⟨a,qI f a,rfl⟩
  | tail _ step ih =>
    obtain ⟨b,hb,rfl⟩ := ih
    obtain ⟨c,hc,rfl⟩ := qP f b step
    exact ⟨c,qJ f hb hc,rfl⟩

theorem qR (f : qb) (a b : CutF f) :
    qh (qq f a) (qq f b) ↔ qD f a b := by
  refine ⟨fun h => ?_,qN f⟩
  obtain ⟨c,hc,hc'⟩ := qQ f a h
  simpa only [← qv f hc'] using hc

def qS {α : Type*} (r : α → α → Prop) (a : α) : Prop :=
  ∀ b c, r b a → r c a → r b c ∨ r c b

theorem qT {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    {z : α} {w : β} (rr : ∀ x, r x x) (ss : ∀ y, s y y) (rmin : ∀ x, r z x) (smin : ∀ y, s w y)
    (rz : ∀ x, r x z → x=z) (sz : ∀ y, s y w → y=w) (a : α) (b : β) :
    qS (fun x y : α×β => r x.1 y.1 ∧ s x.2 y.2) (a,b) ↔
      qS r a ∧ qS s b ∧ (a=z ∨ b=w) := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro x y hx hy
      rcases h (x,w) (y,w) ⟨hx,smin b⟩ ⟨hy,smin b⟩ with h'|h'
      · exact Or.inl h'.1
      · exact Or.inr h'.1
    · intro x y hx hy
      rcases h (z,x) (z,y) ⟨rmin a,hx⟩ ⟨rmin a,hy⟩ with h'|h'
      · exact Or.inl h'.2
      · exact Or.inr h'.2
    · have hr : r a a := rr a
      have hs : s b b := ss b
      rcases h (a,w) (z,b) ⟨hr,smin b⟩ ⟨rmin a,hs⟩ with h'|h'
      · exact Or.inl (rz _ h'.1)
      · exact Or.inr (sz _ h'.2)
  · rintro ⟨hr,hs,he⟩ ⟨a₁,b₁⟩ ⟨a₂,b₂⟩ ⟨ha₁,hb₁⟩ ⟨ha₂,hb₂⟩
    rcases he with rfl|rfl
    · have e₁ : a₁ = a := rz _ ha₁
      have e₂ : a₂ = a := rz _ ha₂
      subst a₁
      subst a₂
      exact (hs _ _ hb₁ hb₂).imp (fun hb => ⟨rmin _,hb⟩) (fun hb => ⟨rmin _,hb⟩)
    · have e₁ : b₁ = b := sz _ hb₁
      have e₂ : b₂ = b := sz _ hb₂
      subst b₁
      subst b₂
      exact (hr _ _ ha₁ ha₂).imp (fun ha => ⟨ha,smin _⟩) (fun ha => ⟨ha,smin _⟩)

theorem qU (t : T) : qS (cutLe t) (qn t) := by
  intro b c hb hc
  rw [qG t b hb,qG t c hc]
  exact Or.inl (qE t _)

theorem qV (f : qb) : qS (qD f) (qo f) := by
  intro b c hb hc
  rw [qL f b hb,qL f c hc]
  exact Or.inl (qI f _)

theorem qW (u : Unit) (l r : T) (a : Cut l) (b : Cut r) :
    qS (cutLe (.node u l r)) (some (a,b)) ↔
    qS (cutLe l) a ∧ qS (cutLe r) b ∧ (a=qn l ∨ b=qn r) := by
  refine Iff.trans ?_ (qT (qE l) (qE r)
    (qF l) (qF r) (qG l) (qG r) a b)
  constructor
  · intro h x y hx hy
    exact h (some x) (some y) hx hy
  · intro h x y hx hy
    change Option (Cut l × Cut r) at x y
    rcases x with _ | x
    · exact Or.inl trivial
    rcases y with _ | y
    · exact Or.inr trivial
    exact h x y hx hy

theorem qX (t : T) (f : qb) (a : Cut t) (b : CutF f) :
    qS (qD (t::f)) (a,b) ↔
    qS (cutLe t) a ∧ qS (qD f) b ∧ (a=qn t ∨ b=qo f) :=
  qT (qE t) (qI f) (qF t) (qK f)
    (qG t) (qL f) a b

abbrev qY (t : T) := {a : Cut t // qS (cutLe t) a ∧ a ≠ qn t}
abbrev qZ (f : qb) := {a : CutF f // qS (qD f) a ∧ a ≠ qo f}

noncomputable def eqSum {α β : Type*} {p : α → Prop} {q : β → Prop}
    {z : α} {w : β} (pz : p z) (qw : q w) :
    {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}
      ≃ Unit ⊕ ({a : α // p a ∧ a≠z} ⊕ {b : β // q b ∧ b≠w}) := by
  classical
  refine (Equiv.ofBijective (fun x =>
    match x with
    | .inl _ => (⟨(z,w),pz,qw,Or.inl rfl⟩ :
        {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)})
    | .inr (.inl a) => ⟨(a,w),a.prop.1,qw,Or.inr rfl⟩
    | .inr (.inr b) => ⟨(z,b),pz,b.prop.1,Or.inl rfl⟩) ⟨?_,?_⟩).symm
  · intro a b h
    rcases a with u| a <;> rcases b with v|b
    · cases u; cases v; rfl
    · rcases b with b|b
      · exact (b.prop.2 (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.1) h).symm).elim
      · exact (b.prop.2 (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.2) h).symm).elim
    · rcases a with a|a
      · exact (a.prop.2 (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.1) h)).elim
      · exact (a.prop.2 (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.2) h)).elim
    · rcases a with a|a <;> rcases b with b|b
      · congr 2
        exact Subtype.ext (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.1) h)
      · exact (a.prop.2 (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.1) h)).elim
      · exact (b.prop.2 (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.1) h).symm).elim
      · congr 2
        exact Subtype.ext (congrArg (fun (x : {v : α×β // p v.1 ∧ q v.2 ∧ (v.1=z ∨ v.2=w)}) =>
          x.val.2) h)
  · rintro ⟨⟨a,b⟩,ha,hb,he⟩
    by_cases ea : a=z
    · by_cases eb : b=w
      · exact ⟨.inl (),Subtype.ext (Prod.ext ea.symm eb.symm)⟩
      · exact ⟨.inr (.inr ⟨b,hb,eb⟩),Subtype.ext (Prod.ext ea.symm rfl)⟩
    · have eb := he.resolve_left ea
      exact ⟨.inr (.inl ⟨a,ha,ea⟩),Subtype.ext (Prod.ext rfl eb.symm)⟩

private noncomputable def z0 (t : T) : Fintype (Cut t) := by
  induction t with
  | nil => exact inferInstanceAs (Fintype Unit)
  | node u l r il ir =>
    letI := il
    letI := ir
    exact inferInstanceAs (Fintype (Option (Cut l × Cut r)))

private noncomputable def z1 (f : qb) : Fintype (CutF f) := by
  induction f with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons t f ih =>
    letI := z0 t
    letI := ih
    exact inferInstanceAs (Fintype (Cut t × CutF f))

noncomputable def z2 (u : Unit) (l r : T) :
  qY (.node u l r) ≃
    {p : Cut l × Cut r // qS (cutLe l) p.1 ∧ qS (cutLe r) p.2 ∧
                         (p.1=qn l ∨ p.2=qn r)} where
  toFun p := by
    obtain ⟨c,hc,ne⟩ := p
    change Option (Cut l × Cut r) at c
    rcases c with _|⟨a,b⟩
    · exact (ne rfl).elim
    · exact ⟨(a,b),(qW u l r a b).1 hc⟩
  invFun p := ⟨some p.val,(qW u l r p.val.1 p.val.2).2 p.prop, Option.some_ne_none _⟩
  left_inv p := by
    obtain ⟨c,hc,ne⟩ := p
    change Option (Cut l × Cut r) at c
    rcases c with _|⟨a,b⟩
    · exact (ne rfl).elim
    · rfl
  right_inv p := by rcases p with ⟨⟨a,b⟩,hp⟩; rfl

theorem z3 (t : T) : Nat.card (qY t) = t.numNodes := by
  classical
  induction t with
  | nil =>
    have : IsEmpty (qY (.nil : T)) := ⟨fun a => a.prop.2 (by let a' : Unit := a.val; cases e : a'; exact e)⟩
    simp [BinaryTree.numNodes]
  | node u l r il ir =>
    letI := z0 l
    letI := z0 r
    have h := Nat.card_congr ((z2 u l r).trans
      (eqSum (qU l) (qU r)))
    have hu : Nat.card Unit = 1 := Nat.card_unique
    rw [Nat.card_sum,Nat.card_sum,hu,il,ir] at h
    rw [h]
    simp [BinaryTree.numNodes, Nat.add_comm]

noncomputable def z4 {α : Type*} {p : α → Prop} {z : α} (h : p z) :
    {a : α // p a} ≃ Unit ⊕ {a : α // p a ∧ a≠z} := by
  classical
  refine (Equiv.ofBijective (fun x =>
    match x with
    | Sum.inl _ => (⟨z,h⟩ : {a : α // p a})
    | Sum.inr a => ⟨a.val,a.prop.1⟩) ⟨?_,?_⟩).symm
  · intro a b he
    rcases a with a|a <;> rcases b with b|b
    · cases a; cases b; rfl
    · exact (b.prop.2 (congrArg Subtype.val he).symm).elim
    · exact (a.prop.2 (congrArg Subtype.val he)).elim
    · have hv := congrArg (fun x : {a : α // p a} => x.val) he
      have e : a = b := Subtype.ext hv
      exact congrArg Sum.inr e
  · rintro ⟨a,ha⟩
    by_cases eq : a=z
    · exact ⟨.inl (),Subtype.ext eq.symm⟩
    · exact ⟨.inr ⟨a,ha,eq⟩,rfl⟩

def z5 (f : qb) : ℕ := (f.map BinaryTree.numNodes).sum

theorem z6 (f : qb) : Nat.card (qZ f) = z5 f := by
  classical
  induction f with
  | nil =>
    have : IsEmpty (qZ []) := ⟨fun a => a.prop.2 (by let a' : Unit := a.val; cases e : a'; exact e)⟩
    simp [z5]
  | cons t f ih =>
    letI := z0 t
    letI := z1 f
    letI := z1 (t::f)
    have hu : Nat.card Unit = 1 := Nat.card_unique
    have h₁ := Nat.card_congr (z4 (qV (t::f)))
    rw [Nat.card_sum,hu] at h₁
    let e : {x : CutF (t::f) // qS (qD (t::f)) x} ≃
      {v : Cut t × CutF f // qS (cutLe t) v.1 ∧ qS (qD f) v.2 ∧
                         (v.1=qn t ∨ v.2=qo f)} :=
      Equiv.subtypeEquivRight (fun x => qX t f x.1 x.2)
    have h₂ := Nat.card_congr (e.trans (eqSum (qU t) (qV f)))
    rw [Nat.card_sum,Nat.card_sum,hu,z3,ih] at h₂
    rw [h₁] at h₂
    change 1+Nat.card (qZ (t::f)) = 1+(t.numNodes+z5 f) at h₂
    change Nat.card (qZ (t::f)) = t.numNodes + z5 f
    omega

theorem z7 (f : qb) :
    Nat.card {a : CutF f // qS (qD f) a} = 1+z5 f := by
  letI := z1 f
  have hu : Nat.card Unit = 1 := Nat.card_unique
  rw [Nat.card_congr (z4 (qV f)), Nat.card_sum, hu,
    z6]

theorem z8 {f g : qb} (h : Split f g) : qj f = qj g := by
  induction h with
  | here x y f => simp [BinaryTree.numLeaves, Nat.add_assoc]
  | there x _ ih => simp [ih]

theorem z9 {f g : qb} (h : qh f g) : qj f = qj g := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (z8 step)

theorem za (s : T) : qj (spine s) = s.numNodes := by
  induction s with
  | nil => rfl
  | node u l r il ir =>
    simp [spine,ir,BinaryTree.numLeaves_eq_numNodes_succ,BinaryTree.numNodes]
    omega

theorem zb {s t : T} (h : Below s t) : s.numNodes = t.numNodes := by
  rw [← za s,← za t]
  exact z9 (qi.mp h)

theorem zc (s : T) : z5 (spine s)+(spine s).length = s.numNodes := by
  induction s with
  | nil => rfl
  | node u l r il ir =>
    simp [spine,z5] at *
    omega

theorem zd (s : T) (a : CutF (spine s)) :
    IsLinearInterval s (qc (qq (spine s) a)) ↔
      qS (qD (spine s)) a := by
  let f := spine s
  have eq : qq f (qo f) = f := qr f
  have h (b : CutF f) : Below s (qc (qq f b)) := by
    apply qi.mpr
    rw [qd]
    simpa only [qr] using qN f (qK f b)
  constructor
  · rintro ⟨_,ho⟩ b c hb hc
    refine (ho _ _ (h b) ?_ (h c) ?_).imp (fun h => ?_) (fun h => ?_)
    · simpa only [qi,qd] using qN f hb
    · simpa only [qi,qd] using qN f hc
    · exact (qR f b c).mp (by simpa only [qi,qd] using h)
    · exact (qR f c b).mp (by simpa only [qi,qd] using h)
  · refine fun ho => ⟨h a,?_⟩
    intro u v hu hut hv hvt
    have hu' : qh (qq f (qo f)) (spine u) := by simpa only [eq] using qi.mp hu
    have hv' : qh (qq f (qo f)) (spine v) := by simpa only [eq] using qi.mp hv
    obtain ⟨b,_,hb⟩ := qQ f (qo f) hu'
    obtain ⟨c,_,hc⟩ := qQ f (qo f) hv'
    have hb' := (qR f b a).mp (by simpa only [qi,qd,hb] using hut)
    have hc' := (qR f c a).mp (by simpa only [qi,qd,hc] using hvt)
    simpa only [qi,hb,hc,qR] using ho b c hb' hc'

noncomputable def ze (s : T) :
    {t : T // IsLinearInterval s t} ≃ {a : CutF (spine s) // qS (qD (spine s)) a} := by
  refine (Equiv.ofBijective (fun a : {a : CutF (spine s) // qS (qD (spine s)) a} =>
    (⟨qc (qq (spine s) a.val),(zd s a.val).2 a.prop⟩ :
      {t : T // IsLinearInterval s t})) ⟨?_,?_⟩).symm
  · intro a b h
    apply Subtype.ext
    apply qv
    have q := congrArg (fun t : {t : T // IsLinearInterval s t} => spine t.val) h
    simpa using q
  · rintro ⟨t,ht⟩
    have hf : qh (qq (spine s) (qo (spine s))) (spine t) := by
      simpa using qi.mp ht.1
    obtain ⟨a,_,ha⟩ := qQ _ _ hf
    have e : qc (qq (spine s) a) = t := by rw [← ha,qe]
    exact ⟨⟨a,(zd s a).1 (e.symm ▸ ht)⟩,Subtype.ext e⟩

theorem zf (s : T) :
    Nat.card {t : T // IsLinearInterval s t} = s.numNodes+1-(spine s).length := by
  rw [Nat.card_congr (ze s),z7]
  have h := zc s
  omega

end CombInterval

namespace OMA.S_oeis_a344191

open scoped BigOperators

def fiber (n : ℕ) (s : BinaryTree Unit) : Set (BinaryTree Unit) :=
  {t | t.numNodes = n ∧ IsLinearInterval s t}

theorem zg (n : ℕ) (s : BinaryTree Unit) : (fiber n s).Finite :=
  (BinaryTree.treesOfNumNodesEq n).finite_toSet.subset (fun _ ht =>
    BinaryTree.mem_treesOfNumNodesEq.mpr ht.1)

def zh (n : ℕ) : ↑(linearIntervals n) ≃
    Σ s : ↥(BinaryTree.treesOfNumNodesEq n), ↑(fiber n s.val) where
  toFun p := ⟨⟨p.val.1, BinaryTree.mem_treesOfNumNodesEq.mpr p.property.1⟩,
    ⟨p.val.2, p.property.2⟩⟩
  invFun q := ⟨(q.1.val, q.2.val), BinaryTree.mem_treesOfNumNodesEq.mp q.1.property, q.2.property⟩
  left_inv := by rintro ⟨⟨s,t⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨s,hs⟩,⟨t,ht⟩⟩; rfl

theorem zi (n : ℕ)
    (h : ∀ s, s.numNodes = n → (fiber n s).ncard = s.numNodes+1-CombCatalan.q0 s) :
    (n + 2) * (linearIntervals n).ncard = catalan n * (n ^ 2 + 2) := by
  classical
  let (s : ↥(BinaryTree.treesOfNumNodesEq n)) : Fintype (fiber n s.val) :=
    (zg n s.val).fintype
  let : Fintype (linearIntervals n) := Fintype.ofEquiv _ (zh n).symm
  have hc := Fintype.card_congr (zh n)
  rw [Fintype.card_sigma] at hc
  have he : (linearIntervals n).ncard =
      ∑ s ∈ BinaryTree.treesOfNumNodesEq n, (s.numNodes+1-CombCatalan.q0 s) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, hc]
    calc
      _ = ∑ s : ↥(BinaryTree.treesOfNumNodesEq n), (s.val.numNodes+1-CombCatalan.q0 s.val) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [← h s.val (BinaryTree.mem_treesOfNumNodesEq.mp s.property)]
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      _ = _ := Finset.sum_attach (BinaryTree.treesOfNumNodesEq n) (fun s => s.numNodes+1-CombCatalan.q0 s)
  rw [he, CombCatalan.qa]

end OMA.S_oeis_a344191

private theorem zj (s : BinaryTree Unit) :
    (CombInterval.spine s).length = CombCatalan.q0 s := by
  induction s with
  | nil => rfl
  | node u l r il ir => simp [CombInterval.spine,CombCatalan.q0,ir]

open OMA.S_oeis_a344191 in
theorem OMA.solution : type_of% @OMA.S_oeis_a344191.main := by
  intro n
  apply zi n
  intro s hs
  have eq : fiber n s = {t | IsLinearInterval s t} := by
    ext t
    change (t.numNodes=n ∧ IsLinearInterval s t) ↔ IsLinearInterval s t
    exact ⟨And.right, fun h => ⟨(CombInterval.zb h.1).symm.trans hs,h⟩⟩
  rw [eq, ← Nat.card_coe_set_eq, ← zj]
  exact CombInterval.zf s
