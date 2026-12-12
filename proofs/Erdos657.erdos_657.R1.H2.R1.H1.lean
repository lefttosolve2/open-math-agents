import OMAReductions.R_Erdos657_erdos_657_R1_H2_R1
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

-- Proof of step Erdos657.erdos_657.R1.H2.R1.H1

namespace Erdos657CodingGrowth

open Finset
open scoped EuclideanGeometry BigOperators ComplexConjugate

noncomputable section

section SC133

def tri {X : Type*} (I : Finset X) : Finset (X × X × X) :=
  I ×ˢ (I ×ˢ I)

def typ {X Y : Type*} (d : X → X → Y) (p : X × X × X) : Y × Y × Y :=
  (d p.1 p.2.1, d p.1 p.2.2, d p.2.1 p.2.2)

def matching {X Y : Type*} [DecidableEq Y] (I : Finset X) (d : X → X → Y) :
    Finset ((X × X × X) × (X × X × X)) :=
  ((tri I) ×ˢ (tri I)).filter fun p => typ d p.1 = typ d p.2

private theorem sum_sq_le_sum_mul_sum_of_sq_le_mul_real {G : Type*}
    (S : Finset G) (f g u : G → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ i ∈ S, 0 ≤ g i)
    (h : ∀ i ∈ S, u i ^ 2 ≤ f i * g i) :
    (∑ i ∈ S, u i) ^ 2 ≤ (∑ i ∈ S, f i) * (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hga : 0 ≤ g a := hg a (mem_insert_self a s)
    have hua : u a ^ 2 ≤ f a * g a := h a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, 0 ≤ g i := fun i hi => hg i (mem_insert_of_mem hi)
    have hus : ∀ i ∈ s, u i ^ 2 ≤ f i * g i := fun i hi => h i (mem_insert_of_mem hi)
    have hih := ih hfs hgs hus
    set A : ℝ := ∑ i ∈ s, f i
    set B : ℝ := ∑ i ∈ s, g i
    set U : ℝ := ∑ i ∈ s, u i
    have hA : 0 ≤ A := sum_nonneg hfs
    have hB : 0 ≤ B := sum_nonneg hgs
    have hprod : u a ^ 2 * U ^ 2 ≤ (f a * g a) * (A * B) :=
      mul_le_mul hua hih (sq_nonneg U) (mul_nonneg hfa hga)
    have hcross_sq : (2 * (u a * U)) ^ 2 ≤ (f a * B + g a * A) ^ 2 := by
      nlinarith [hprod, sq_nonneg (f a * B - g a * A)]
    have hcross : 2 * (u a * U) ≤ f a * B + g a * A := by
      nlinarith [hcross_sq, mul_nonneg hfa hB, mul_nonneg hga hA]
    rw [sum_insert ha, sum_insert ha, sum_insert ha]
    nlinarith [hua, hih, hcross]

theorem holder_real {G : Type*} (S : Finset G) (u k l t : G → ℝ)
    (hk : ∀ i ∈ S, 0 ≤ k i)
    (hl : ∀ i ∈ S, 0 ≤ l i) (ht : ∀ i ∈ S, 0 ≤ t i)
    (h : ∀ i ∈ S, u i ^ 2 ≤ k i * l i * t i) :
    (∑ i ∈ S, u i) ^ 4 ≤ ((∑ i ∈ S, k i) * (∑ i ∈ S, l i)) *
      ((∑ i ∈ S, t i) * (∑ i ∈ S, (u i) ^ 2)) := by
  let a := fun i => Real.sqrt (k i * l i)
  let b := fun i => Real.sqrt (t i * (u i) ^ 2)
  have h₁ : (∑ i ∈ S, a i) ^ 2 ≤ (∑ i ∈ S, k i) * (∑ i ∈ S, l i) :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul_real S k l a hk hl
      (fun i hi => le_of_eq (Real.sq_sqrt (mul_nonneg (hk i hi) (hl i hi))))
  have h₂ : (∑ i ∈ S, b i) ^ 2 ≤ (∑ i ∈ S, t i) * (∑ i ∈ S, (u i) ^ 2) :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul_real S t (fun i => u i ^ 2) b ht (fun _ _ => sq_nonneg _)
      (fun i hi => le_of_eq (Real.sq_sqrt (mul_nonneg (ht i hi) (sq_nonneg _))))
  have h₃ : (∑ i ∈ S, u i) ^ 2 ≤ (∑ i ∈ S, a i) * (∑ i ∈ S, b i) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul_real S a b u
      (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    intro i hi
    rw [← Real.sqrt_mul (mul_nonneg (hk i hi) (hl i hi)), ← mul_assoc]
    apply Real.le_sqrt_of_sq_le
    rw [pow_two (u i ^ 2)]
    exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h₃ 2).trans
  rw [mul_pow]
  exact mul_le_mul h₁ h₂ (sq_nonneg _) ((sq_nonneg _).trans h₁)

theorem holder {G : Type*} (S : Finset G) (u k l t : G → ℕ)
    (h : ∀ i ∈ S, u i ^ 2 ≤ k i * l i * t i) :
    (∑ i ∈ S, u i) ^ 4 ≤ ((∑ i ∈ S, k i) * (∑ i ∈ S, l i)) *
      ((∑ i ∈ S, t i) * (∑ i ∈ S, (u i) ^ 2)) := by
  have e := holder_real S (fun i => (u i : ℝ)) (fun i => (k i : ℝ))
    (fun i => (l i : ℝ)) (fun i => (t i : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
    (fun _ _ => Nat.cast_nonneg _)
    (fun i hi => by exact_mod_cast h i hi)
  exact_mod_cast e

end SC133

section SC107
open scoped Classical

def collision {X Y : Type*} [DecidableEq Y] (Q : Finset X) (g : X → Y) : Finset (X × X) :=
  (Q ×ˢ Q).filter fun p => g p.1 = g p.2

theorem cauchy {X Y : Type*} [DecidableEq Y] (Q : Finset X) (g : X → Y) :
    Q.card ^ 2 ≤ (Q.image g).card * (collision Q g).card := by
  let F := fun y => Q.filter fun x => g x = y
  let T := fun y => F y ×ˢ F y
  have hd : (Q.image g : Set Y).PairwiseDisjoint T := by
    intro x _ y _ hne
    refine disjoint_left.mpr ?_
    intro p hp hq
    exact hne ((mem_filter.mp (mem_product.mp hp).1).2.symm.trans
      (mem_filter.mp (mem_product.mp hq).1).2)
  have hs : (Q.image g).biUnion T ⊆ collision Q g := by
    apply biUnion_subset.mpr
    intro y _ p hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨ha, he⟩ := mem_filter.mp ha
    obtain ⟨hb, hf⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, he.trans hf.symm⟩
  have sc : ∑ y ∈ Q.image g, (F y).card ^ 2 ≤ (collision Q g).card := by
    have h := card_le_card hs
    rw [card_biUnion hd] at h
    simpa only [T, card_product, pow_two] using h
  have hc := sq_sum_le_card_mul_sum_sq (s := Q.image g) (f := fun y => (F y).card)
  have he : ∑ y ∈ Q.image g, (F y).card = Q.card := (card_eq_sum_card_image g Q).symm
  rw [he, Nat.cast_id] at hc
  exact hc.trans (Nat.mul_le_mul_left _ sc)

end SC107

section SC134

def rows {X G : Type*} (I : Finset X) (c : X → X → G) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, c x y = c x z → y = z

def consistent {X G : Type*} (I : Finset X) (c : X → X → G) (op : G → G → G) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, c y z = op (c x y) (c x z)

def third {X G : Type*} (c : X → X → G) (p : X × X × X) : G :=
  c p.2.1 p.2.2

def slice {X G : Type*} [DecidableEq G] (I : Finset X) (c : X → X → G) (t : G) :
    Finset (X × X × X) :=
  (tri I).filter fun p => third c p = t

def count {X Y G : Type*} [DecidableEq Y] [DecidableEq G]
    (I : Finset X) (d : X → X → Y) (c : X → X → G) (t : G) :
    Finset ((X × X × X) × (X × X × X)) :=
  (matching I d).filter fun p => third c p.1 = t

def menu {Z G : Type*} [DecidableEq G] (R : Finset (Z × G)) (t : G) : Finset (Z × G) :=
  R.filter fun p => p.2 = t

theorem slice_bound {X G : Type*} [DecidableEq G] {I : Finset X} {c : X → X → G}
    (hr : rows I c) (t : G) : (slice I c t).card ≤ I.card ^ 2 := by
  classical
  rw [pow_two, ← card_product]
  apply card_le_card_of_injOn (fun p => (p.1, p.2.1))
  · intro p hp
    obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨hx, (mem_product.mp hy).1⟩
  · rintro ⟨x, y, z⟩ hp ⟨x', y', z'⟩ hq he
    change (x, y) = (x', y') at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hp, ha⟩ := mem_filter.mp hp
    obtain ⟨hq, hb⟩ := mem_filter.mp hq
    obtain ⟨hy, hz⟩ := mem_product.mp (mem_product.mp hp).2
    have hz' := (mem_product.mp (mem_product.mp hq).2).2
    exact congrArg (fun w => (x, y, w)) (hr y hy z hz z' hz' (ha.trans hb.symm))

end SC134

section SC139_140

def pieces {X G : Type*} [DecidableEq G] (U : Finset (X × X × X)) (c : X → X → G) (t : G) :
    Finset (X × X × X) :=
  U.filter fun p => third c p = t

def fits {X Y G : Type*} (U : Finset (X × X × X)) (d : X → X → Y) (c : X → X → G)
    (K : Finset ((Y × Y) × G)) (L : Finset (Y × G)) : Prop :=
  ∀ p ∈ U, ((d p.1 p.2.1, d p.1 p.2.2), third c p) ∈ K ∧
    (d p.2.1 p.2.2, third c p) ∈ L

theorem pieces_types {X Y G : Type*} [DecidableEq Y] [DecidableEq G]
    {U : Finset (X × X × X)} {d : X → X → Y} {c : X → X → G}
    {K : Finset ((Y × Y) × G)} {L : Finset (Y × G)}
    (h : fits U d c K L) (t : G) :
    ((pieces U c t).image (typ d)).card ≤ (menu K t).card * (menu L t).card := by
  let f := fun p : ((Y × Y) × G) × Y × G => (p.1.1.1, p.1.1.2, p.2.1)
  rw [← card_product]
  apply le_trans _ (card_image_le (f := f))
  apply card_le_card
  intro u hu
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
  obtain ⟨hp, ht⟩ := mem_filter.mp hp
  obtain ⟨a, b⟩ := h p hp
  exact mem_image.mpr ⟨(((d p.1 p.2.1, d p.1 p.2.2), third c p), (d p.2.1 p.2.2, third c p)),
    mem_product.mpr ⟨mem_filter.mpr ⟨a, ht⟩, mem_filter.mpr ⟨b, ht⟩⟩, rfl⟩

theorem pieces_per {X Y G : Type*} [DecidableEq Y] [DecidableEq G]
    {I : Finset X} {U : Finset (X × X × X)}
    {d : X → X → Y} {c : X → X → G}
    {K : Finset ((Y × Y) × G)} {L : Finset (Y × G)}
    (hu : U ⊆ tri I) (h : fits U d c K L) (t : G) :
    (pieces U c t).card ^ 2 ≤ (menu K t).card * (menu L t).card *
      (count I d c t).card := by
  apply (cauchy (pieces U c t) (typ d)).trans
  apply Nat.mul_le_mul (pieces_types h t)
  apply card_le_card
  intro p hp
  obtain ⟨hp, he⟩ := mem_filter.mp hp
  obtain ⟨ha, hb⟩ := mem_product.mp hp
  obtain ⟨ha, ht⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hu ha, hu (mem_filter.mp hb).1⟩, he⟩, ht⟩

theorem sum_menu {Z G : Type*} [DecidableEq G] (S : Finset G) (M : Finset (Z × G)) :
    (∑ t ∈ S, (menu M t).card) ≤ M.card := by
  unfold menu
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

theorem sc139_main {X Y G : Type*} [DecidableEq Y] [DecidableEq G]
    {I : Finset X} {U : Finset (X × X × X)}
    {d : X → X → Y} {c : X → X → G}
    {K : Finset ((Y × Y) × G)} {L : Finset (Y × G)}
    (hu : U ⊆ tri I) (hr : rows I c) (h : fits U d c K L) :
    U.card ^ 3 ≤ K.card * L.card * (matching I d).card * I.card ^ 2 := by
  by_cases he : U.card = 0
  · simp [he]
  let S := U.image (third c)
  have b : (∑ t ∈ S, (count I d c t).card) ≤ (matching I d).card := by
    unfold count
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  have m : ∑ t ∈ S, (pieces U c t).card = U.card :=
    (card_eq_sum_card_image (third c) U).symm
  have p : (∑ t ∈ S, (pieces U c t).card ^ 2) ≤ I.card ^ 2 * U.card := by
    calc
      _ ≤ ∑ t ∈ S, I.card ^ 2 * (pieces U c t).card := by
        apply sum_le_sum
        intro t _
        have hs : pieces U c t ⊆ slice I c t := filter_subset_filter _ hu
        rw [pow_two (pieces U c t).card]
        exact Nat.mul_le_mul_right _ ((card_le_card hs).trans (slice_bound hr t))
      _ = _ := by rw [← mul_sum, m]
  have u := holder S (fun t => (pieces U c t).card)
    (fun t => (menu K t).card) (fun t => (menu L t).card)
    (fun t => (count I d c t).card) (fun t _ => pieces_per hu h t)
  rw [m] at u
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero he)
  rw [← pow_succ]
  apply u.trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul (sum_menu S K) (sum_menu S L))
    (Nat.mul_le_mul b p)).trans
  exact le_of_eq (by ring)

theorem sc140_three {X Y G : Type*} [DecidableEq Y] [DecidableEq G]
    {I : Finset X} {c : X → X → G} {d : X → X → Y}
    {op : G → G → G} (U : Finset (X × X × X)) (R S L : Finset (Y × G))
    (hu : U ⊆ tri I) (hr : rows I c) (hc : consistent I c op)
    (h : ∀ p ∈ U, (d p.1 p.2.1, c p.1 p.2.1) ∈ R ∧
      (d p.1 p.2.2, c p.1 p.2.2) ∈ S ∧ (d p.2.1 p.2.2, c p.2.1 p.2.2) ∈ L) :
    U.card ^ 3 ≤ R.card * S.card * L.card * (matching I d).card * I.card ^ 2 := by
  let K := (R ×ˢ S).image fun p => ((p.1.1, p.2.1), op p.1.2 p.2.2)
  have hf : fits U d c K L := by
    intro p hp
    obtain ⟨a, b, e⟩ := h p hp
    obtain ⟨hx, hyz⟩ := mem_product.mp (hu hp)
    obtain ⟨hy, hz⟩ := mem_product.mp hyz
    refine ⟨mem_image.mpr ⟨((d p.1 p.2.1, c p.1 p.2.1), (d p.1 p.2.2, c p.1 p.2.2)),
      mem_product.mpr ⟨a, b⟩, ?_⟩, e⟩
    exact Prod.ext rfl (hc _ hx _ hy _ hz).symm
  have hk : K.card ≤ R.card * S.card := by rw [← card_product]; exact card_image_le
  exact (sc139_main hu hr hf).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)))

theorem sc140_main {X Y G : Type*} [DecidableEq Y] [DecidableEq G]
    {I : Finset X} {c : X → X → G} {d : X → X → Y}
    {op : G → G → G} (U : Finset (X × X × X)) (R : Finset (Y × G))
    (hu : U ⊆ tri I) (hr : rows I c) (hc : consistent I c op)
    (h : ∀ p ∈ U, (d p.1 p.2.1, c p.1 p.2.1) ∈ R ∧
      (d p.1 p.2.2, c p.1 p.2.2) ∈ R ∧ (d p.2.1 p.2.2, c p.2.1 p.2.2) ∈ R) :
    U.card ^ 3 ≤ R.card ^ 3 * (matching I d).card * I.card ^ 2 := by
  rw [pow_succ R.card 2, pow_two R.card]
  exact sc140_three U R R R hu hr hc h

end SC139_140

section SC141_143
open scoped Classical

def miss {X C : Type*} (E : C → X → X → Prop) (S : Finset C) (P : Finset X) :
    Finset (X × X) :=
  (P ×ˢ P).filter fun p => ¬ ∃ i ∈ S, E i p.1 p.2

def triangles {X C : Type*} (E : C → X → X → Prop) (i : C) (P : Finset X) :
    Finset (X × X × X) :=
  (tri P).filter fun p => E i p.1 p.2.1 ∧ E i p.1 p.2.2 ∧ E i p.2.1 p.2.2

def loss {X C : Type*} (E : C → X → X → Prop) (S : Finset C) (P : Finset X) : ℕ :=
  P.card * (miss E S P).card + ∑ i ∈ S, (triangles E i P).card

def bad {X C : Type*} (E : C → X → X → Prop) (S : Finset C) (P : Finset X) (x : X) :
    Finset X :=
  P.filter fun y => ¬ ∃ i ∈ S, E i x y

def neighbors {X C : Type*} (E : C → X → X → Prop) (i : C) (P : Finset X) (x : X) :
    Finset X :=
  P.filter (E i x)

def starts {X C : Type*} (E : C → X → X → Prop) (i : C) (P : Finset X) (x : X) :
    Finset (X × X) :=
  (P ×ˢ P).filter fun p => E i x p.1 ∧ E i x p.2 ∧ E i p.1 p.2

def cost {X C : Type*} (E : C → X → X → Prop) (S : Finset C) (P : Finset X) (x : X) : ℕ :=
  P.card * (bad E S P x).card + ∑ i ∈ S, (starts E i P x).card

theorem sum_cost {X C : Type*} (E : C → X → X → Prop) (S : Finset C) (P : Finset X) :
    ∑ x ∈ P, cost E S P x = loss E S P := by
  unfold cost loss
  rw [sum_add_distrib, ← mul_sum, sum_comm (s := P) (t := S)]
  congr 1
  · simp only [miss, bad, card_filter, sum_product]
  · apply sum_congr rfl
    intro i _
    simp only [starts, triangles, tri, card_filter, sum_product]

theorem good {X C : Type*} (E : C → X → X → Prop) (S : Finset C) {P : Finset X}
    (hne : P.Nonempty) :
    ∃ x ∈ P, P.card * cost E S P x ≤ loss E S P := by
  obtain ⟨x, hx, hmin⟩ := exists_min_image P (cost E S P) hne
  refine ⟨x, hx, ?_⟩
  rw [← sum_cost, ← Nat.nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun y hy => hmin y hy

theorem discard {X C : Type*} (E : C → X → X → Prop) (S : Finset C) (P : Finset X)
    (i : C) (x : X) :
    (miss E (S.erase i) (neighbors E i P x)).card ≤
      (miss E S P).card + (starts E i P x).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro p hp
  obtain ⟨hp, hb⟩ := mem_filter.mp hp
  obtain ⟨h₁, h₂⟩ := mem_product.mp hp
  obtain ⟨hy, ha⟩ := mem_filter.mp h₁
  obtain ⟨hz, hc⟩ := mem_filter.mp h₂
  by_cases he : E i p.1 p.2
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hy, hz⟩, ha, hc, he⟩)
  · apply mem_union_left
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hy, hz⟩, ?_⟩
    rintro ⟨j, hj, hj'⟩
    have hn : j ≠ i := fun e => he (e ▸ hj')
    exact hb ⟨j, mem_erase.mpr ⟨hn, hj⟩, hj'⟩

theorem smaller {X C : Type*} {E : C → X → X → Prop} {S : Finset C} {P : Finset X}
    {i : C} {x : X} (hi : i ∈ S) (hx : P.card * cost E S P x ≤ loss E S P) :
    loss E (S.erase i) (neighbors E i P x) ≤ 2 * loss E S P := by
  have h₁ : P.card * (starts E i P x).card ≤ loss E S P := by
    apply le_trans _ hx
    apply Nat.mul_le_mul_left
    apply le_trans _ (Nat.le_add_left _ _)
    exact single_le_sum (f := fun j => (starts E j P x).card) (fun _ _ => Nat.zero_le _) hi
  have h₂ : (∑ j ∈ S.erase i, (triangles E j (neighbors E i P x)).card) ≤
      ∑ j ∈ S, (triangles E j P).card := by
    apply le_trans _
      (sum_le_sum_of_subset_of_nonneg (erase_subset i S) (fun _ _ _ => Nat.zero_le _))
    apply sum_le_sum
    intro j _
    apply card_le_card
    apply filter_subset_filter
    have h : neighbors E i P x ⊆ P := filter_subset _ _
    exact product_subset_product h (product_subset_product h h)
  unfold loss
  apply (Nat.add_le_add (Nat.mul_le_mul (card_filter_le _ _)
    (discard E S P i x)) h₂).trans
  rw [mul_add]
  unfold loss at h₁
  omega

def coeff (k : ℕ) : ℕ :=
  16 ^ k * (k.factorial) ^ 3

theorem coeff_large (k : ℕ) : 2 ≤ coeff (k + 1) := by
  have h : 1 ≤ ((k + 1).factorial) ^ 3 := pow_pos (Nat.factorial_pos _) _
  have a : 1 ≤ 16 ^ k := pow_pos (by decide : 0 < (16 : ℕ)) _
  unfold coeff
  rw [pow_succ]
  exact le_trans (by decide : 2 ≤ 1 * 16 * 1) (Nat.mul_le_mul (Nat.mul_le_mul_right _ a) h)

theorem coeff_step (k : ℕ) : (2 * (k + 1)) ^ 3 * (coeff k * 2) = coeff (k + 1) := by
  rw [coeff, coeff, Nat.factorial_succ, pow_succ]
  ring

theorem dense_bad {X C : Type*} {E : C → X → X → Prop} {S : Finset C} {P : Finset X} {x : X}
    (h : 2 * loss E S P < P.card ^ 3) (hx : P.card * cost E S P x ≤ loss E S P) :
    2 * (bad E S P x).card < P.card := by
  by_contra! he
  have hc : P.card * (P.card * (bad E S P x).card) ≤ loss E S P :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hx
  apply not_le_of_gt h
  calc
    _ = P.card * (P.card * P.card) := by ring
    _ ≤ P.card * (P.card * (2 * (bad E S P x).card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
    _ = 2 * (P.card * (P.card * (bad E S P x).card)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 hc

theorem pick {X C : Type*} {E : C → X → X → Prop} {S : Finset C} {P : Finset X} {x : X}
    (hs : S.Nonempty) (hb : 2 * (bad E S P x).card < P.card) :
    ∃ i ∈ S, P.card ≤ (2 * S.card) * (neighbors E i P x).card := by
  obtain ⟨i, hi, hmax⟩ := exists_max_image S (fun j => (neighbors E j P x).card) hs
  refine ⟨i, hi, ?_⟩
  have sub : P ⊆ bad E S P x ∪ S.biUnion (fun j => neighbors E j P x) := by
    intro y hy
    by_cases he : ∃ j ∈ S, E j x y
    · obtain ⟨j, hj, h⟩ := he
      exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hy, h⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hy, he⟩)
  have b : (S.biUnion (fun j => neighbors E j P x)).card ≤
      S.card * (neighbors E i P x).card :=
    card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hmax)
  have tot := (card_le_card sub).trans (card_union_le _ _)
  rw [mul_assoc]
  omega

theorem ramsey {X C : Type*} (E : C → X → X → Prop) (S : Finset C) (P : Finset X) :
    P.card ^ 3 ≤ coeff S.card * loss E S P := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hs
    · rw [he]
      simp [loss, miss, coeff]
      exact le_of_eq (by ring)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr hs)
    rw [hk]
    by_cases h : 2 * loss E S P < P.card ^ 3
    · have hp : P.Nonempty := by
        apply card_pos.mp
        by_contra! hn
        have hz : P.card = 0 := by omega
        simp [hz] at h
      obtain ⟨x, _, hx⟩ := good E S hp
      obtain ⟨i, hi, hd⟩ := pick hs (dense_bad h hx)
      have r := ih (S.erase i) (erase_ssubset hi) (neighbors E i P x)
      rw [card_erase_of_mem hi, hk, Nat.succ_sub_one] at r
      rw [hk] at hd
      calc
        _ ≤ ((2 * (k + 1)) * (neighbors E i P x).card) ^ 3 := Nat.pow_le_pow_left hd _
        _ = _ := mul_pow _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _ (r.trans (Nat.mul_le_mul_left _ (smaller hi hx)))
        _ = _ := by rw [← mul_assoc (coeff k), ← mul_assoc, coeff_step]
    · exact le_trans (le_of_not_gt h) (Nat.mul_le_mul_right _ (coeff_large k))

theorem many_tri {X C : Type*} {P : Finset X} {S : Finset C} {E : C → X → X → Prop}
    (tight : 2 * coeff S.card * (miss E S P).card < P.card ^ 2) :
    ∃ i ∈ S, P.card ^ 3 ≤ (2 * coeff S.card * S.card) * (triangles E i P).card := by
  have a := ramsey E S P
  unfold loss at a
  rw [mul_add] at a
  have b := Nat.mul_le_mul_left P.card tight.le
  have t : P.card ^ 3 ≤ 2 * coeff S.card * ∑ i ∈ S, (triangles E i P).card := by
    nlinarith only [a, b]
  have hs : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with e | h
    · rw [e] at t
      simp at t
      simp [t] at tight
    · exact h
  obtain ⟨i, hi, hm⟩ := exists_max_image S (fun j => (triangles E j P).card) hs
  refine ⟨i, hi, t.trans ?_⟩
  rw [mul_assoc (2 * coeff S.card)]
  exact Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ hm)

theorem sc143_bound {X C : Type*} {P : Finset X} {S : Finset C} {E : C → X → X → Prop} {r : ℕ}
    (tight : 2 * coeff S.card * (miss E S P).card < P.card ^ 2)
    (T : ℕ) (local_bound : ∀ i ∈ S, (triangles E i P).card ^ 3 ≤ r ^ 3 * T * P.card ^ 2) :
    P.card ^ 7 ≤ (2 * coeff S.card * S.card * r) ^ 3 * T := by
  obtain ⟨i, hi, hm⟩ := many_tri tight
  have hp : 0 < P.card ^ 2 := lt_of_le_of_lt (Nat.zero_le _) tight
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = (P.card ^ 3) ^ 3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hm 3
    _ = _ := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (local_bound i hi)
    _ = _ := by ring

def hitRel {X Y C : Type*} {G : C → Type*} (d : X → X → Y) (c : ∀ i, X → X → G i)
    (R : ∀ i, Finset (Y × G i)) (i : C) (x y : X) : Prop :=
  (d x y, c i x y) ∈ R i

theorem menus {X Y C : Type*} {G : C → Type*} {r : ℕ}
    (P : Finset X) (S : Finset C) (d : X → X → Y)
    (c : ∀ i, X → X → G i) (op : ∀ i, G i → G i → G i)
    (R : ∀ i, Finset (Y × G i)) (hr : ∀ i ∈ S, rows P (c i))
    (hc : ∀ i ∈ S, consistent P (c i) (op i)) (size : ∀ i ∈ S, (R i).card ≤ r) :
    P.card ^ 2 ≤ 2 * coeff S.card * (miss (hitRel d c R) S P).card ∨
      P.card ^ 7 ≤ (2 * coeff S.card * S.card * r) ^ 3 * (matching P d).card := by
  apply or_iff_not_imp_left.mpr
  intro h
  apply sc143_bound (lt_of_not_ge h)
  intro i hi
  have b := sc140_main (triangles (hitRel d c R) i P) (R i) (filter_subset _ _)
    (hr i hi) (hc i hi) (d := d) (fun p hp => (mem_filter.mp hp).2)
  exact b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (size i hi) _)))

end SC141_143

section TriangleMoves
open scoped Classical

def proper {X : Type*} [MetricSpace X] (P : Finset X) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P,
    x ≠ y → y ≠ z → x ≠ z →
      ¬ (dist x y = dist y z ∨ dist y z = dist z x ∨ dist z x = dist x y)

def radii {X : Type*} [MetricSpace X] (P : Finset X) : Finset ℝ :=
  P.offDiag.image fun e => dist e.1 e.2

abbrev Motion := Bool × ℂ × ℂ

def flip (s : Bool) (z : ℂ) : ℂ :=
  if s then conj z else z

def act (g : Motion) (x : ℂ) : ℂ :=
  g.2.1 * flip g.1 x + g.2.2

def valid (g : Motion) : Prop :=
  ‖g.2.1‖ = 1

theorem motion_isometry {g : Motion} (v : valid g) (x y : ℂ) :
    dist (act g x) (act g y) = dist x y := by
  unfold valid at v
  rw [dist_eq_norm, act, act, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, v, one_mul,
    dist_eq_norm]
  cases g.1 <;> simp [flip, ← map_sub]

theorem flip_sep {x y : ℂ} (s : Bool) (n : x ≠ y) : flip s x ≠ flip s y := by
  cases s <;> simp [flip, n]
  intro e
  apply n
  simpa using congrArg (starRingEnd ℂ) e

theorem motion_unique {x y : ℂ} {g h : Motion} (n : x ≠ y) (s : g.1 = h.1)
    (p : act g x = act h x) (q : act g y = act h y) : g = h := by
  unfold act at p q
  rw [s] at p q
  have a : (g.2.1 - h.2.1) * (flip h.1 x - flip h.1 y) = 0 := by linear_combination p - q
  have b := sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_right (sub_ne_zero.mpr (flip_sep _ n)))
  rw [b] at p
  exact Prod.ext s (Prod.ext b (add_left_cancel p))

theorem mirror (a b : ℂ) (p : ‖a‖ = ‖b‖) (q : ‖a - 1‖ = ‖b - 1‖) :
    ∃ s, flip s a = b := by
  have u := congrArg (fun t : ℝ => t ^ 2) p
  have v := congrArg (fun t : ℝ => t ^ 2) q
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero] at u v
  have r : a.re = b.re := by linarith only [u, v]
  rw [r] at u
  have i : a.im ^ 2 = b.im ^ 2 := by linarith only [u]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp i with t | t
  · exact ⟨false, Complex.ext r t⟩
  · refine ⟨true, Complex.ext ?_ ?_⟩ <;> simp [flip, r, t]

theorem transport {x y z a b c : ℂ} (n : x ≠ y) (p : dist x y = dist a b)
    (q : dist x z = dist a c) (r : dist y z = dist b c) :
    ∃ g : Motion, valid g ∧ act g x = a ∧ act g y = b ∧ act g z = c := by
  have hx : y - x ≠ 0 := sub_ne_zero.mpr n.symm
  have ha : b - a ≠ 0 := sub_ne_zero.mpr (dist_ne_zero.mp (p ▸ dist_ne_zero.mpr n)).symm
  rw [dist_comm, dist_comm a, dist_eq_norm, dist_eq_norm] at p q
  rw [dist_comm, dist_comm b, dist_eq_norm, dist_eq_norm] at r
  obtain ⟨s, e⟩ := mirror ((z - x) / (y - x)) ((c - a) / (b - a))
    (by rw [norm_div, norm_div, q, p]) (by
      rw [div_sub_one hx, div_sub_one ha, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
        norm_div, norm_div, r, p])
  let d := flip s y - flip s x
  have dn : d ≠ 0 := sub_ne_zero.mpr (flip_sep _ n.symm)
  have eq : (flip s z - flip s x) / d = (c - a) / (b - a) := by
    cases s <;> simpa [flip, d] using e
  let u := (b - a) / d
  have norm : ‖u‖ = 1 := by
    have nd : ‖d‖ = ‖y - x‖ := by cases s <;> simp [d, flip, ← map_sub]
    rw [show u = (b - a) / d from rfl, norm_div, nd, p, div_self (norm_ne_zero_iff.mpr ha)]
  have k : u * d = b - a := div_mul_cancel₀ _ dn
  have l : u * (flip s z - flip s x) = c - a := by
    unfold u
    rw [div_mul_eq_mul_div]
    exact (show (b - a) * (flip s z - flip s x) / d = c - a by
      rw [mul_comm, (div_eq_div_iff dn ha).mp eq, mul_div_cancel_right₀ _ dn])
  refine ⟨(s, u, a - u * flip s x), norm, ?_, ?_, ?_⟩
  · change u * flip s x + (a - u * flip s x) = a
    abel
  · change u * flip s y + (a - u * flip s x) = b
    unfold d at k
    linear_combination k
  · change u * flip s z + (a - u * flip s x) = c
    linear_combination l

abbrev Flag := ℂ × ℂ × ℂ
abbrev Double := Flag × Flag

def hit (P : Finset ℂ) (g : Motion) : Finset ℂ :=
  P.filter fun x => act g x ∈ P

def realizes (g : Motion) (p : Double) : Prop :=
  valid g ∧ act g p.1.1 = p.2.1 ∧ act g p.1.2.1 = p.2.2.1 ∧ act g p.1.2.2 = p.2.2.2

def equal (P : Finset ℂ) : Finset Double :=
  matching P dist

def twice (P : Finset ℂ) : Finset Double :=
  (equal P).filter fun p => p.1.1 = p.1.2.1

def mainPairs (P : Finset ℂ) : Finset Double :=
  (equal P).filter fun p => p.1.1 ≠ p.1.2.1

theorem mem_equal {P : Finset ℂ} {p q : Flag} :
    (p, q) ∈ equal P ↔ (p ∈ tri P ∧ q ∈ tri P) ∧ typ dist p = typ dist q := by
  simp only [equal, matching, mem_filter, mem_product]

theorem pin_pt {P : Finset ℂ} {x y z : ℂ} (pr : proper P)
    (u : x ∈ P) (v : y ∈ P) (w : z ∈ P) (e : dist x y = dist x z) : y = z := by
  by_cases a : x = y
  · subst y
    rw [dist_self] at e
    exact dist_eq_zero.mp e.symm
  by_cases b : x = z
  · subst z
    rw [dist_self] at e
    exact (dist_eq_zero.mp e).symm
  by_contra n
  exact pr x u y v z w a n b (Or.inr (Or.inr ((dist_comm _ _).trans e.symm)))

theorem tri_size (P : Finset ℂ) : (tri P).card = P.card ^ 3 := by
  rw [tri, card_product, card_product]
  ring

theorem repeated {P : Finset ℂ} (pr : proper P) : (twice P).card ≤ P.card ^ 3 := by
  rw [← tri_size]
  have simple (u v w a b c : ℂ) (h : ((u, v, w), a, b, c) ∈ twice P) :
      u = v ∧ a = b ∧ u ∈ P ∧ w ∈ P ∧ a ∈ P ∧ c ∈ P ∧ dist u w = dist a c := by
    obtain ⟨m, e⟩ := mem_filter.mp h
    change u = v at e
    subst v
    simp only [equal, matching, tri, typ, mem_filter, mem_product, Prod.mk.injEq, dist_self] at m
    exact ⟨rfl, dist_eq_zero.mp m.2.1.symm, m.1.1.1, m.1.1.2.2, m.1.2.1, m.1.2.2.2, m.2.2.1⟩
  apply card_le_card_of_injOn (fun p : Double => (p.1.1, p.1.2.2, p.2.1))
  · rintro ⟨⟨u, v, w⟩, a, b, c⟩ h
    obtain ⟨_, _, p, q, r, _⟩ := simple _ _ _ _ _ _ h
    exact mem_product.mpr ⟨p, mem_product.mpr ⟨q, r⟩⟩
  · rintro ⟨⟨u, v, w⟩, a, b, c⟩ h ⟨⟨i, j, k⟩, l, m, n⟩ g e
    obtain ⟨rfl, rfl, _, _, p, q, t⟩ := simple _ _ _ _ _ _ h
    obtain ⟨rfl, rfl, _, _, _, s, z⟩ := simple _ _ _ _ _ _ g
    dsimp only at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rw [pin_pt pr p q s (t.symm.trans z)]

theorem exist_move {P : Finset ℂ} (p : Double) (h : p ∈ mainPairs P) : ∃ g, realizes g p := by
  rcases p with ⟨⟨x, y, z⟩, a, b, c⟩
  obtain ⟨k, n⟩ := mem_filter.mp h
  have w := (mem_equal.mp k).2
  simp only [typ, Prod.mk.injEq] at w
  exact transport n w.1 w.2.1 w.2.2

def scarce (P : Finset ℂ) (H : ℕ) : Prop :=
  ∀ R : Finset Motion,
    (∀ g ∈ R, valid g ∧ P.card ≤ H * (hit P g).card) → H * R.card ≤ P.card

def key (f : Double → Motion) (p : Double) : Bool × ℂ × ℂ × ℂ :=
  ((f p).1, p.1.1, p.1.2.1, p.2.1)

theorem agree_pair {P : Finset ℂ} {S : Finset Double} {f : Double → Motion}
    (pr : proper P) (sub : S ⊆ mainPairs P)
    (spec : ∀ p ∈ S, realizes (f p) p) {p q : Double}
    (u : p ∈ S) (v : q ∈ S) (e : key f p = key f q) : f p = f q := by
  obtain ⟨_, x, y, _⟩ := spec p u
  obtain ⟨_, a, b, _⟩ := spec q v
  obtain ⟨m, n⟩ := mem_filter.mp (sub u)
  have h := (mem_filter.mp (sub v)).1
  obtain ⟨⟨_, k⟩, d⟩ := mem_equal.mp m
  obtain ⟨⟨_, l⟩, r⟩ := mem_equal.mp h
  simp only [key, Prod.mk.injEq] at e
  simp only [tri, mem_product] at k l
  simp only [typ, Prod.mk.injEq] at d r
  have w : p.2.2.1 = q.2.2.1 := by
    apply pin_pt pr k.1 k.2.1 l.2.1
    rw [← d.1, e.2.1, e.2.2.1, r.1, e.2.2.2]
  apply motion_unique n e.1
  · rw [x, e.2.1, a, e.2.2.2]
  · rw [y, e.2.2.1, b, w]

theorem light {P : Finset ℂ} {H : ℕ} {S : Finset Double} {f : Double → Motion}
    (pr : proper P) (sub : S ⊆ mainPairs P)
    (spec : ∀ p ∈ S, realizes (f p) p) (sm : ∀ p ∈ S, H * (hit P (f p)).card ≤ P.card) :
    H * S.card ≤ 2 * P.card ^ 4 := by
  let U := (univ : Finset Bool) ×ˢ tri P
  have into : Set.MapsTo (key f) S U := by
    intro p hp
    obtain ⟨⟨h, k⟩, _⟩ := mem_equal.mp (mem_filter.mp (sub hp)).1
    simp only [tri, mem_product] at h k
    exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨h.1, mem_product.mpr ⟨h.2.1, k.1⟩⟩⟩
  have w (r : Bool × ℂ × ℂ × ℂ) (_ : r ∈ U) :
      H * (S.filter fun p => key f p = r).card ≤ P.card := by
    let F := S.filter fun p => key f p = r
    rcases F.eq_empty_or_nonempty with empty | ⟨q, hq⟩
    · rw [show (S.filter fun p => key f p = r) = ∅ from empty, card_empty, mul_zero]
      exact Nat.zero_le _
    obtain ⟨h, e⟩ := mem_filter.mp hq
    have same (p : Double) (hp : p ∈ F) : f p = f q :=
      agree_pair pr sub spec (mem_filter.mp hp).1 h ((mem_filter.mp hp).2.trans e.symm)
    apply le_trans _ (sm q h)
    apply Nat.mul_le_mul_left
    apply card_le_card_of_injOn (fun p : Double => p.1.2.2)
    · intro p hp
      have b := (mem_filter.mp hp).1
      obtain ⟨⟨m, k⟩, _⟩ := mem_equal.mp (mem_filter.mp (sub b)).1
      simp only [tri, mem_product] at m k
      apply mem_filter.mpr
      exact ⟨m.2.2, by rw [← same p hp, (spec p b).2.2.2]; exact k.2.2⟩
    · intro p hp t ht z
      have a := spec p (mem_filter.mp hp).1
      have b := spec t (mem_filter.mp ht).1
      have g := (mem_filter.mp hp).2.trans (mem_filter.mp ht).2.symm
      simp only [key, Prod.mk.injEq] at g
      change p.1.2.2 = t.1.2.2 at z
      refine Prod.ext (Prod.ext g.2.1 (Prod.ext g.2.2.1 z)) (Prod.ext g.2.2.2 (Prod.ext ?_ ?_))
      · rw [← a.2.2.1, ← b.2.2.1, same p hp, same t ht, g.2.2.1]
      · rw [← a.2.2.2, ← b.2.2.2, same p hp, same t ht, z]
  rw [card_eq_sum_card_fiberwise into, mul_sum]
  apply (sum_le_sum w).trans
  rw [sum_const, Nat.nsmul_eq_mul, show U.card = 2 * P.card ^ 3 by
    rw [show U = (univ : Finset Bool) ×ˢ tri P from rfl, card_product, tri_size]; simp]
  exact le_of_eq (by ring)

theorem heavy {P : Finset ℂ} {H : ℕ} {S : Finset Double} {f : Double → Motion}
    (cap : scarce P H) (sub : S ⊆ mainPairs P)
    (spec : ∀ p ∈ S, realizes (f p) p) (big : ∀ p ∈ S, P.card ≤ H * (hit P (f p)).card) :
    H * S.card ≤ P.card ^ 4 := by
  have b : H * (S.image f).card ≤ P.card := by
    apply cap
    intro g hg
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hg
    exact ⟨(spec p hp).1, big p hp⟩
  have a : S.card ≤ ((S.image f) ×ˢ tri P).card := by
    apply card_le_card_of_injOn (fun p : Double => (f p, p.1))
    · intro p hp
      exact mem_product.mpr ⟨mem_image_of_mem _ hp, (mem_equal.mp (mem_filter.mp (sub hp)).1).1.1⟩
    · intro p hp q hq e
      obtain ⟨u, v⟩ := Prod.mk.inj e
      obtain ⟨_, x, y, z⟩ := spec p hp
      obtain ⟨_, i, j, k⟩ := spec q hq
      refine Prod.ext v (Prod.ext ?_ (Prod.ext ?_ ?_))
      · rw [← x, ← i, u, v]
      · rw [← y, ← j, u, v]
      · rw [← z, ← k, u, v]
  rw [card_product, tri_size] at a
  apply (Nat.mul_le_mul_left H a).trans
  rw [← mul_assoc, pow_succ' P.card 3]
  exact Nat.mul_le_mul_right _ b

theorem matching_bound {P : Finset ℂ} {H : ℕ} (pr : proper P) (cap : scarce P H) :
    H * (matching P dist).card ≤ 3 * P.card ^ 4 + H * P.card ^ 3 := by
  choose! f h using (fun p hp => exist_move (P := P) p hp)
  let U := (mainPairs P).filter fun p => P.card ≤ H * (hit P (f p)).card
  let V := (mainPairs P).filter fun p => ¬ P.card ≤ H * (hit P (f p)).card
  have a : H * U.card ≤ P.card ^ 4 := heavy (f := f) cap (filter_subset _ _)
    (fun p hp => h p (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
  have b : H * V.card ≤ 2 * P.card ^ 4 := light (f := f) pr (filter_subset _ _)
    (fun p hp => h p (mem_filter.mp hp).1)
    (fun _ hp => (lt_of_not_ge (mem_filter.mp hp).2).le)
  have c : U.card + V.card = (mainPairs P).card := card_filter_add_card_filter_not _
  have d : (twice P).card + (mainPairs P).card = (matching P dist).card :=
    card_filter_add_card_filter_not _
  rw [← d, ← c, mul_add, mul_add]
  have e := Nat.mul_le_mul_left H (repeated pr)
  omega

theorem matching_small {P : Finset ℂ} {H : ℕ} (pr : proper P) (cap : scarce P H)
    (n : H ≤ P.card) :
    H * (matching P dist).card ≤ 4 * P.card ^ 4 := by
  have h := Nat.mul_le_mul_right (P.card ^ 3) n
  rw [← pow_succ'] at h
  change H * P.card ^ 3 ≤ P.card ^ 4 at h
  exact (matching_bound pr cap).trans (by omega)

theorem force_growth {s n R T : ℕ} (big : 4 * s ^ 3 < n) (u : n ^ 7 ≤ R ^ 3 * T)
    (v : (4 * s ^ 3 + 1) * T ≤ 4 * n ^ 4) : s * n < R := by
  by_contra! low
  have a := u.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left low 3))
  rw [mul_pow, mul_comm (s ^ 3), mul_assoc] at a
  have eq : n ^ 7 = n ^ 3 * n ^ 4 := pow_add n 3 4
  rw [eq] at a
  have p := Nat.le_of_mul_le_mul_left a (pow_pos (show 0 < n by omega) 3)
  have c := Nat.mul_le_mul_left 4 p
  rw [← mul_assoc] at c
  rw [add_mul, one_mul] at v
  have t : 0 < n ^ 4 := pow_pos (by omega) _
  have gt : 0 < T := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at p; omega)
  omega

end TriangleMoves

section SC146_147
open scoped Classical

def threshold (k s : ℕ) : ℕ :=
  4 * (2 * coeff k * k * s) ^ 3 + 1

theorem outside {C : Type*} {G : C → Type*} {s : ℕ}
    (P : Finset ℂ) (S : Finset C) (pr : proper P)
    (c : ∀ i, ℂ → ℂ → G i) (op : ∀ i, G i → G i → G i)
    (R : ∀ i, Finset (ℝ × G i)) (hr : ∀ i ∈ S, rows P (c i))
    (hc : ∀ i ∈ S, consistent P (c i) (op i))
    (size : ∀ i ∈ S, (R i).card ≤ s * P.card)
    (cap : scarce P (threshold S.card s))
    (big : threshold S.card s ≤ P.card) :
    P.card ^ 2 ≤ 2 * coeff S.card * (miss (hitRel dist c R) S P).card := by
  rcases menus P S dist c op R hr hc size with h | h
  · exact h
  have f := force_growth (s := 2 * coeff S.card * S.card * s) big h
    (matching_small pr cap big)
  rw [mul_assoc (2 * coeff S.card * S.card)] at f
  exact False.elim (lt_irrefl _ f)

theorem missed {C : Type*} {G : C → Type*} {s b : ℕ}
    (P : Finset ℂ) (S : Finset C) (pr : proper P)
    (c : ∀ i, ℂ → ℂ → G i) (op : ∀ i, G i → G i → G i)
    (R : ∀ i, Finset (ℝ × G i)) (hr : ∀ i ∈ S, rows P (c i))
    (hc : ∀ i ∈ S, consistent P (c i) (op i))
    (size : ∀ i ∈ S, (R i).card ≤ s * P.card)
    (cap : scarce P (threshold S.card s))
    (big : threshold S.card s ≤ P.card) (hover : 2 * coeff S.card * b < P.card) :
    b * P.card < (miss (hitRel dist c R) S P).card := by
  have a := outside P S pr c op R hr hc size cap big
  by_contra! h
  have gt := Nat.mul_lt_mul_of_pos_right hover (lt_of_le_of_lt (Nat.zero_le _) hover)
  rw [mul_assoc (2 * coeff S.card)] at gt
  rw [pow_two] at a
  exact gt.not_ge (a.trans (Nat.mul_le_mul_left _ h))

def combined {G : Type*} (P : Finset ℂ) (W : ℝ → Finset G)
    (E : Finset (ℝ × G)) : Finset (ℝ × G) :=
  ((insert 0 (radii P)).biUnion fun l => ({l} : Finset ℝ) ×ˢ W l) ∪ E

theorem combined_size {G : Type*} {P : Finset ℂ} {s m e : ℕ}
    {W : ℝ → Finset G} {E : Finset (ℝ × G)}
    (hn : 1 ≤ P.card) (hd : (radii P).card ≤ s * P.card)
    (hw : ∀ l, (W l).card ≤ m) (he : E.card ≤ e * P.card) :
    (combined P W E).card ≤ (m * (s + 1) + e) * P.card := by
  unfold combined
  apply (card_union_le _ _).trans
  rw [add_mul]
  apply Nat.add_le_add _ he
  apply card_biUnion_le.trans
  apply le_trans (b := (insert 0 (radii P)).card * m)
  · apply sum_le_card_nsmul
    intro l _
    rw [card_product, card_singleton, one_mul]
    exact hw l
  · rw [mul_comm _ m, mul_assoc, add_mul, one_mul]
    exact Nat.mul_le_mul_left _ ((card_insert_le _ _).trans (Nat.add_le_add hd hn))

theorem combined_uses {G : Type*} {P : Finset ℂ} {W : ℝ → Finset G} {E : Finset (ℝ × G)}
    {x y : ℂ} {a : G} (hx : x ∈ P) (hy : y ∈ P)
    (h : a ∈ W (dist x y) ∨ (dist x y, a) ∈ E) :
    (dist x y, a) ∈ combined P W E := by
  rcases h with h | h
  · apply mem_union_left
    refine mem_biUnion.mpr ⟨dist x y, ?_, mem_product.mpr ⟨mem_singleton_self _, h⟩⟩
    by_cases hn : x = y
    · simp [hn]
    · exact mem_insert_of_mem (mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hn⟩, rfl⟩)
  · exact mem_union_right _ h

theorem sc147_grow {C : Type*} {G : C → Type*} {s b e m : ℕ}
    (P : Finset ℂ) (S : Finset C) (pr : proper P)
    (c : ∀ i, ℂ → ℂ → G i) (op : ∀ i, G i → G i → G i)
    (W : ∀ i, ℝ → Finset (G i)) (E : ∀ i, Finset (ℝ × G i)) (B : Finset (ℂ × ℂ))
    (hr : ∀ i ∈ S, rows P (c i)) (hc : ∀ i ∈ S, consistent P (c i) (op i))
    (hw : ∀ i ∈ S, ∀ l, (W i l).card ≤ m)
    (he : (∑ i ∈ S, (E i).card) ≤ e * P.card) (hb : B.card ≤ b * P.card)
    (cover : ∀ x ∈ P, ∀ y ∈ P, (x, y) ∈ B ∨
      ∃ i ∈ S, c i x y ∈ W i (dist x y) ∨ (dist x y, c i x y) ∈ E i)
    (cap : scarce P (threshold S.card (m * (s + 1) + e)))
    (big : threshold S.card (m * (s + 1) + e) ≤ P.card) (hover : 2 * coeff S.card * b < P.card) :
    s * P.card < (radii P).card := by
  by_contra! hd
  let R := fun i => combined P (W i) (E i)
  have hs : ∀ i ∈ S, (R i).card ≤ (m * (s + 1) + e) * P.card := by
    intro i hi
    have h := single_le_sum (f := fun j => (E j).card) (fun _ _ => Nat.zero_le _) hi
    have hpos : 1 ≤ threshold S.card (m * (s + 1) + e) := Nat.le_add_left 1 _
    exact combined_size (hpos.trans big) hd (hw i hi) (h.trans he)
  have tm := missed P S pr c op R hr hc hs cap big hover
  apply tm.not_ge
  apply le_trans _ hb
  apply card_le_card
  rintro ⟨x, y⟩ hp
  obtain ⟨hp, hb'⟩ := mem_filter.mp hp
  obtain ⟨hx, hy⟩ := mem_product.mp hp
  rcases cover x hx y hy with h | ⟨i, hi, h⟩
  · exact h
  exact False.elim (hb' ⟨i, hi, combined_uses hx hy h⟩)

end SC146_147

section PlanarBridge
open scoped Classical

def isoCtoR2 : ℂ ≃ᵢ ℝ² :=
  Complex.orthonormalBasisOneI.repr.toIsometryEquiv

private theorem flip_involutive (s : Bool) (z : ℂ) : flip s (flip s z) = z := by
  cases s <;> simp [flip]

def motionToIsoC (g : Motion) (hv : valid g) : ℂ ≃ᵢ ℂ :=
  have hu : g.2.1 ≠ 0 := norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)
  { toFun := act g
    invFun := fun z => flip g.1 (g.2.1⁻¹ * (z - g.2.2))
    left_inv := fun z => by
      dsimp [act]
      rw [add_sub_cancel_right, inv_mul_cancel_left₀ hu, flip_involutive]
    right_inv := fun z => by
      dsimp [act]
      rw [flip_involutive, mul_inv_cancel_left₀ hu, sub_add_cancel]
    isometry_toFun := Isometry.of_dist_eq (motion_isometry hv) }

def motionToIsoR2 (g : Motion) (hv : valid g) : ℝ² ≃ᵢ ℝ² :=
  (isoCtoR2.symm.trans (motionToIsoC g hv)).trans isoCtoR2

theorem motionToIsoR2_apply (g : Motion) (hv : valid g) (x : ℝ²) :
    motionToIsoR2 g hv x = isoCtoR2 (act g (isoCtoR2.symm x)) :=
  rfl

theorem motionToIsoR2_eq_iff {g₁ g₂ : Motion} (hv₁ : valid g₁) (hv₂ : valid g₂)
    (heq : motionToIsoR2 g₁ hv₁ = motionToIsoR2 g₂ hv₂) : g₁ = g₂ := by
  have hact (z : ℂ) : act g₁ z = act g₂ z := by
    have hz := congrArg (fun f : ℝ² ≃ᵢ ℝ² => isoCtoR2.symm (f (isoCtoR2 z))) heq
    simpa [motionToIsoR2_apply] using hz
  have h0 := hact 0
  have h1 := hact 1
  have hI := hact Complex.I
  have hf0 (s : Bool) : flip s 0 = 0 := by cases s <;> simp [flip]
  have hf1 (s : Bool) : flip s 1 = 1 := by cases s <;> simp [flip]
  have ht : g₁.2.2 = g₂.2.2 := by simpa [act, hf0] using h0
  have hu : g₁.2.1 = g₂.2.1 := by
    have h1' : g₁.2.1 + g₁.2.2 = g₂.2.1 + g₂.2.2 := by simpa [act, hf1] using h1
    rw [ht] at h1'
    exact add_right_cancel h1'
  have hu_ne : g₂.2.1 ≠ 0 := norm_ne_zero_iff.mp (hv₂.symm ▸ one_ne_zero)
  have hflipI : flip g₁.1 Complex.I = flip g₂.1 Complex.I := by
    unfold act at hI
    rw [hu, ht] at hI
    exact mul_left_cancel₀ hu_ne (add_right_cancel hI)
  have hs : g₁.1 = g₂.1 := by
    cases h₁ : g₁.1 <;> cases h₂ : g₂.1
    · rfl
    · have him := congrArg Complex.im hflipI
      simp [h₁, h₂, flip] at him
      linarith
    · have him := congrArg Complex.im hflipI
      simp [h₁, h₂, flip] at him
      linarith
    · rfl
  exact Prod.ext hs (Prod.ext hu ht)

theorem hit_card_eq (A : Finset ℝ²) (g : Motion) (hv : valid g) :
    (hit (A.image isoCtoR2.symm) g).card =
      (A.filter fun x => motionToIsoR2 g hv x ∈ A).card := by
  have him :
      (hit (A.image isoCtoR2.symm) g).image isoCtoR2 =
        A.filter (fun x => motionToIsoR2 g hv x ∈ A) := by
    ext x
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hit, Finset.mem_filter] at hz
      rcases hz with ⟨hzP, hgzP⟩
      rcases Finset.mem_image.mp hzP with ⟨y, hy, hyz⟩
      rcases Finset.mem_image.mp hgzP with ⟨w, hw, hwz⟩
      have hxz : isoCtoR2 z = y := by
        rw [← hyz, IsometryEquiv.apply_symm_apply]
      rw [hxz]
      refine ⟨hy, ?_⟩
      rw [motionToIsoR2_apply, hyz]
      have hew : isoCtoR2 (act g z) = w := by
        rw [← hwz, IsometryEquiv.apply_symm_apply]
      rwa [hew]
    · rintro ⟨hx, hfx⟩
      refine ⟨isoCtoR2.symm x, ?_, IsometryEquiv.apply_symm_apply _ _⟩
      rw [hit, Finset.mem_filter]
      refine ⟨Finset.mem_image_of_mem _ hx, ?_⟩
      have heq : act g (isoCtoR2.symm x) = isoCtoR2.symm (motionToIsoR2 g hv x) := by
        rw [motionToIsoR2_apply, IsometryEquiv.symm_apply_apply]
      rw [heq]
      exact Finset.mem_image_of_mem _ hfx
  rw [← him, card_image_of_injective _ isoCtoR2.injective]

theorem scarce_of_planar {A : Finset ℝ²} {n H : ℕ} (hcard : A.card = n)
    (hscarce : ∀ R : Finset (ℝ² ≃ᵢ ℝ²),
      (∀ f ∈ R, n ≤ H * (A.filter fun x => f x ∈ A).card) → H * R.card ≤ n) :
    scarce (A.image isoCtoR2.symm) H := by
  let P := A.image isoCtoR2.symm
  have hPcard : P.card = n := (card_image_of_injective A isoCtoR2.symm.injective).trans hcard
  intro Rmot hRmot
  let toIso (g : Motion) : ℝ² ≃ᵢ ℝ² :=
    if hv : valid g then motionToIsoR2 g hv else IsometryEquiv.refl ℝ²
  have hinj : Set.InjOn toIso (Rmot : Set Motion) := by
    intro g₁ hg₁ g₂ hg₂ heq
    have hv₁ := (hRmot g₁ hg₁).1
    have hv₂ := (hRmot g₂ hg₂).1
    simp only [toIso, dif_pos hv₁, dif_pos hv₂] at heq
    exact motionToIsoR2_eq_iff hv₁ hv₂ heq
  have hR_le : H * (Rmot.image toIso).card ≤ n := by
    apply hscarce
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
    obtain ⟨hv, hhit⟩ := hRmot g hg
    simp only [toIso, dif_pos hv]
    rw [← hit_card_eq A g hv, ← hPcard]
    exact hhit
  rw [card_image_of_injOn hinj] at hR_le
  rwa [hPcard]

theorem proper_of_isoscelesFree {A : Finset ℝ²} (hiso : (A : Set ℝ²).IsIsoscelesFree) :
    proper (A.image isoCtoR2.symm) := by
  intro x hx y hy z hz hxy hyz hxz
  obtain ⟨ax, hax, rfl⟩ := mem_image.mp hx
  obtain ⟨ay, hay, rfl⟩ := mem_image.mp hy
  obtain ⟨az, haz, rfl⟩ := mem_image.mp hz
  have hne_xy : ax ≠ ay := fun e => hxy (e ▸ rfl)
  have hne_yz : ay ≠ az := fun e => hyz (e ▸ rfl)
  have hne_xz : ax ≠ az := fun e => hxz (e ▸ rfl)
  have hnot := hiso hax hay haz hne_xy hne_yz hne_xz
  simpa [_root_.IsIsosceles, isoCtoR2.symm.dist_eq] using hnot

theorem radii_card_eq (A : Finset ℝ²) :
    (radii (A.image isoCtoR2.symm)).card = distinctDistances A := by
  suffices h : radii (A.image isoCtoR2.symm) = distanceSet A by
    unfold distinctDistances
    rw [h]
  ext r
  rw [radii, distanceSet, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    rw [Finset.mem_offDiag] at hxy
    rcases hxy with ⟨hx, hy, hne⟩
    rcases Finset.mem_image.mp hx with ⟨ax, hax, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨ay, hay, rfl⟩
    dsimp at hne ⊢
    refine ⟨(ax, ay), Finset.mem_offDiag.mpr ⟨hax, hay, fun e => hne (congrArg isoCtoR2.symm e)⟩, ?_⟩
    exact (isoCtoR2.symm.dist_eq ax ay).symm
  · rintro ⟨⟨ax, ay⟩, hxy, rfl⟩
    rw [Finset.mem_offDiag] at hxy
    rcases hxy with ⟨hax, hay, hne⟩
    refine ⟨(isoCtoR2.symm ax, isoCtoR2.symm ay),
      Finset.mem_offDiag.mpr ⟨Finset.mem_image_of_mem _ hax, Finset.mem_image_of_mem _ hay,
        fun e => hne (isoCtoR2.symm.injective e)⟩, ?_⟩
    exact isoCtoR2.symm.dist_eq ax ay

end PlanarBridge

end
end Erdos657CodingGrowth

theorem OMA.solution : OMA.R_Erdos657_erdos_657_R1_H2_R1.H1 := by
  intro M k m e b n K H hHn hKb A hcard hiso hscarce hcode
  obtain ⟨c, op, W, E, B, hrows, hcons, hW, hE, hB, hcover⟩ := hcode
  let eIso := Erdos657CodingGrowth.isoCtoR2
  let P : Finset ℂ := A.image eIso.symm
  have hPcard : P.card = n := (Finset.card_image_of_injective A eIso.symm.injective).trans hcard
  have hpr : Erdos657CodingGrowth.proper P :=
    Erdos657CodingGrowth.proper_of_isoscelesFree hiso
  have hcap_n : Erdos657CodingGrowth.scarce P
      (Erdos657CodingGrowth.threshold k (m * (M + 1) + e)) :=
    Erdos657CodingGrowth.scarce_of_planar hcard hscarce
  let S : Finset (Fin k) := Finset.univ
  have hScard : S.card = k := Finset.card_fin k
  let c' : Fin k → ℂ → ℂ → ℕ := fun i x y => c i (eIso x) (eIso y)
  let B' : Finset (ℂ × ℂ) := B.image fun pq => (eIso.symm pq.1, eIso.symm pq.2)
  have memA {z : ℂ} (hz : z ∈ P) : eIso z ∈ A := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    simpa using ha
  have hr' : ∀ i ∈ S, Erdos657CodingGrowth.rows P (c' i) := by
    intro i _ x hx y hy z hz heq
    exact eIso.injective (hrows i (eIso x) (memA hx) (eIso y) (memA hy) (eIso z) (memA hz) heq)
  have hc' : ∀ i ∈ S, Erdos657CodingGrowth.consistent P (c' i) (op i) := by
    intro i _ x hx y hy z hz
    exact hcons i (eIso x) (memA hx) (eIso y) (memA hy) (eIso z) (memA hz)
  have hw' : ∀ i ∈ S, ∀ l, (W i l).card ≤ m := fun i _ l => hW i l
  have he' : (∑ i ∈ S, (E i).card) ≤ e * P.card := by
    simpa [S, hPcard] using hE
  have hb' : B'.card ≤ b * P.card := by
    rw [hPcard]
    exact Finset.card_image_le.trans hB
  have hcover' : ∀ x ∈ P, ∀ y ∈ P, (x, y) ∈ B' ∨
      ∃ i ∈ S, c' i x y ∈ W i (dist x y) ∨ (dist x y, c' i x y) ∈ E i := by
    intro x hx y hy
    have hdxy : dist (eIso x) (eIso y) = dist x y := eIso.dist_eq x y
    rcases hcover (eIso x) (memA hx) (eIso y) (memA hy) with hmemB | ⟨i, hWi⟩
    · left
      refine Finset.mem_image.mpr ⟨(eIso x, eIso y), hmemB, ?_⟩
      simp
    · right
      refine ⟨i, Finset.mem_univ i, ?_⟩
      simpa [c', hdxy] using hWi
  have hcap : Erdos657CodingGrowth.scarce P
      (Erdos657CodingGrowth.threshold S.card (m * (M + 1) + e)) := by
    rwa [hScard]
  have hbig : Erdos657CodingGrowth.threshold S.card (m * (M + 1) + e) ≤ P.card := by
    rw [hScard, hPcard]
    exact hHn
  have hover : 2 * Erdos657CodingGrowth.coeff S.card * b < P.card := by
    rw [hScard, hPcard]
    exact hKb
  have hlt := Erdos657CodingGrowth.sc147_grow P S hpr c' op W E B'
    hr' hc' hw' he' hb' hcover' hcap hbig hover
  rw [hPcard, Erdos657CodingGrowth.radii_card_eq] at hlt
  exact Nat.le_of_lt hlt
