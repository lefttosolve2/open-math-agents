import FormalConjectures.ErdosProblems.«107»
import Mathlib.Data.Nat.Choose.Sum

/-!
The upper bound is the cup and cap recurrence from Erdős and Szekeres (1935).
https://www.numdam.org/item/CM_1935__2__463_0/

The q89 bound uses their binomial blocks (1960, Section 2).
https://users.renyi.hu/~p_erdos/1960-09.pdf
-/

open Finset
open scoped Classical EuclideanGeometry

theorem OMA.finite_image_pullback {α β : Type*} [DecidableEq β] (L : α → β) (X : Finset α) (Z : Finset β)
    (hZ : Z ⊆ X.image L) (hL : Set.InjOn L (X : Set α)) :
    ∃ Y ⊆ X, Y.image L = Z ∧ Y.card = Z.card := by
  classical
  let Y := X.filter fun y => L y ∈ Z
  have hYX : Y ⊆ X := Finset.filter_subset _ _
  have hYZ : Y.image L = Z := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hy).2
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hZ hz)
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hz⟩, rfl⟩
  refine ⟨Y, hYX, hYZ, ?_⟩
  rw [← hYZ, Finset.card_image_of_injOn (hL.mono hYX)]

theorem OMA.planar_coordinates (X : Finset (ℝ^2)) :
    ∃ x y : (ℝ^2) →ₗ[ℝ] ℝ, Set.InjOn x (X : Set (ℝ^2)) ∧
      ∀ p q, x p = x q → y p = y q → p = q := by
  classical
  let bad := (X ×ˢ X).image fun uv : (ℝ^2) × (ℝ^2) =>
    (uv.2 0 - uv.1 0) / (uv.1 1 - uv.2 1)
  obtain ⟨t, ht⟩ := bad.exists_notMem
  let x : (ℝ^2) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + t • EuclideanSpace.projₗ 1
  let y : (ℝ^2) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1
  have hjoint (p q : ℝ^2) (hx : x p = x q) (hy : y p = y q) : p = q := by
    change p 0 + t * p 1 = q 0 + t * q 1 at hx
    change p 1 = q 1 at hy
    apply PiLp.ext
    intro i
    fin_cases i
    · change p 0 = q 0
      rw [hy] at hx
      exact add_right_cancel hx
    · exact hy
  refine ⟨x, y, ?_, hjoint⟩
  intro p hp q hq hx
  by_cases hy : y p = y q
  · exact hjoint p q hx hy
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    change p 0 + t * p 1 = q 0 + t * q 1 at hx
    change p 1 ≠ q 1 at hy
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    nlinarith only [hx]

noncomputable def OMA.planar_slope (x y : (ℝ^2) → ℝ) (p q : ℝ^2) : ℝ :=
  (y q - y p) / (x q - x p)

theorem OMA.planar_convex_of_increasing_slopes (Y : Finset (ℝ^2))
    (x y : (ℝ^2) →ₗ[ℝ] ℝ) (hinj : Set.InjOn x (Y : Set (ℝ^2)))
    (hslope : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, x a < x b → x b < x c →
      OMA.planar_slope x y a b < OMA.planar_slope x y b c) :
    ConvexIndependent ℝ (Subtype.val : ↥(Y : Set (ℝ^2)) → ℝ^2) := by
  classical
  have hsupport (p : ℝ^2) (hp : p ∈ Y) : ∃ L : (ℝ^2) →ₗ[ℝ] ℝ,
      ∀ q ∈ Y, q ≠ p → L p < L q := by
    let A := Y.filter fun q => x q < x p
    let B := Y.filter fun q => x p < x q
    by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image A (fun a => OMA.planar_slope x y a p) hA
        obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image B (OMA.planar_slope x y p) hB
        obtain ⟨haY, hap⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbY, hpb⟩ := Finset.mem_filter.mp hb
        obtain ⟨s, h₁, h₂⟩ := exists_between (hslope a haY p hp b hbY hap hpb)
        refine ⟨y - s • x, fun q hq hqp => ?_⟩
        change y p - s * x p < y q - s * x q
        have hne : x q ≠ x p := fun h => hqp (hinj hq hp h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hs := (hmax q (Finset.mem_filter.mpr ⟨hq, hlt⟩)).trans_lt h₁
          have hs' := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hs
          linarith
        · have hs := h₂.trans_le (hmin q (Finset.mem_filter.mpr ⟨hq, hgt⟩))
          have hs' := (lt_div_iff₀ (sub_pos.mpr hgt)).mp hs
          linarith
      · refine ⟨-x, fun q hq hqp => ?_⟩
        change -x p < -x q
        have hne : x q ≠ x p := fun h => hqp (hinj hq hp h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact neg_lt_neg hlt
        · exact (hB ⟨q, Finset.mem_filter.mpr ⟨hq, hgt⟩⟩).elim
    · refine ⟨x, fun q hq hqp => ?_⟩
      have hne : x q ≠ x p := fun h => hqp (hinj hq hp h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hA ⟨q, Finset.mem_filter.mpr ⟨hq, hlt⟩⟩).elim
      · exact hgt
  rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
  intro p hp h
  obtain ⟨L, hL⟩ := hsupport p hp
  have hsub : (Y : Set (ℝ^2)) \ {p} ⊆ {q | L p < L q} :=
    fun q hq => hL q hq.1 hq.2
  have he := (convexHull_min hsub (convex_halfSpace_gt L.isLinear (L p))) h
  exact (lt_irrefl (L p)) he

namespace ErdosSzekeresUpper

private abbrev q0 := ℝ × ℝ

private def q1 (a b c : q0) : ℝ :=
  (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

private def q2 (up : Bool) (a b c : q0) : Prop :=
  if up then 0 < q1 a b c else q1 a b c < 0

private def q3 (up : Bool) : List q0 → Prop
  | a :: b :: c :: l => q2 up a b c ∧ q3 up (b :: c :: l)
  | _ => True

private def q4 (up : Bool) (X : Finset q0) (l : List q0) : Prop :=
  (∀ p ∈ l, p ∈ X) ∧ l.Pairwise (fun p q => p.1 < q.1) ∧ q3 up l

private def q5 (up : Bool) (X : Finset q0) (k : ℕ) : Prop :=
  ∃ l, q4 up X l ∧ l.length = k

private theorem q6 {up : Bool} {X Y : Finset q0} {l : List q0}
    (hl : q4 up X l) (hXY : X ⊆ Y) : q4 up Y l :=
  ⟨fun p hp => hXY (hl.1 p hp), hl.2⟩

private theorem q7 {up : Bool} {a b c : q0} (l : List q0)
    (hl : q3 up (l ++ [a, b])) (hc : q2 up a b c) :
    q3 up (l ++ [a, b, c]) := by
  induction l with
  | nil => simpa [q3] using hc
  | cons x l ih =>
    cases l with
    | nil =>
      have h := (show q2 up x a b ∧ q3 up [a, b] from hl).1
      exact ⟨h, ih (by trivial)⟩
    | cons y l =>
      cases l with
      | nil =>
        exact ⟨(show q2 up x y a ∧ q3 up [y, a, b] from hl).1,
          ih (show q3 up [y, a, b] from hl.2)⟩
      | cons z l =>
        exact ⟨(show q2 up x y z ∧ q3 up ((y :: z :: l) ++ [a, b]) from hl).1,
          ih (show q3 up ((y :: z :: l) ++ [a, b]) from hl.2)⟩

private theorem q8 {up : Bool} {X : Finset q0} {a b c : q0} {l : List q0}
    (hl : q4 up X (l ++ [a, b])) (hc : c ∈ X) (hbc : b.1 < c.1) (ht : q2 up a b c) :
    q4 up X (l ++ [a, b, c]) := by
  rw [show l ++ [a, b, c] = (l ++ [a, b]) ++ [c] by simp]
  refine ⟨?_, List.pairwise_append.2 ⟨hl.2.1, by simp, ?_⟩, ?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact hl.1 p hp
    · simpa using (List.mem_singleton.1 hp ▸ hc)
  · intro p hp q hq
    have hqc := List.mem_singleton.1 hq
    subst q
    rw [show l ++ [a, b] = (l ++ [a]) ++ [b] by simp] at hp
    rcases List.mem_append.1 hp with hp | hp
    · have hsort := hl.2.1
      rw [show l ++ [a,b] = (l ++ [a]) ++ [b] by simp] at hsort
      exact ((List.pairwise_append.1 hsort).2.2 _ hp _ (by simp)).trans hbc
    · simpa [List.mem_singleton.1 hp] using hbc
  · simpa using q7 l hl.2.2 ht

private theorem q9 {l : List q0} (h : 2 ≤ l.length) :
    ∃ pre a b, l = pre ++ [a, b] := by
  have hrevlen : 2 ≤ l.reverse.length := by simpa using h
  cases hr : l.reverse with
  | nil => simp [hr] at hrevlen
  | cons b r =>
    cases r with
    | nil => simp [hr] at hrevlen
    | cons a pre =>
      exact ⟨pre.reverse, a, b, by
        simpa [List.reverse_cons, List.append_assoc] using congrArg List.reverse hr⟩

private def q10 (s : ℕ) (X : Finset q0) (p : q0) : Prop :=
  ∃ pre a, q4 true X (pre ++ [a, p]) ∧ pre.length = s

private theorem q11 (s : ℕ) (X : Finset q0) :
    ¬ q5 true {p ∈ X | ¬ q10 s X p} (s + 2) := by
  rintro ⟨l, hl, hlen⟩
  obtain ⟨pre, a, p, rfl⟩ := q9 (by omega : 2 ≤ l.length)
  have hp := Finset.mem_filter.1 (hl.1 p (by simp))
  have hpre : pre.length = s := by simpa using hlen
  exact hp.2 ⟨pre, a, q6 hl (Finset.filter_subset _ _), hpre⟩

private theorem q12 (s t : ℕ) (X : Finset q0)
    (hgen : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X,
      a.1 < b.1 → b.1 < c.1 → q1 a b c ≠ 0)
    (hc : ¬ q5 true X (s + 3)) (hd : ¬ q5 false X (t + 3)) :
    ¬ q5 false {p ∈ X | q10 s X p} (t + 2) := by
  rintro ⟨l, hl, hlen⟩
  cases l with
  | nil => simp at hlen
  | cons p l =>
    cases l with
    | nil => simp at hlen
    | cons q tail =>
      obtain ⟨hp, pre, a, hcup, hpre⟩ := Finset.mem_filter.1 (hl.1 p (by simp))
      have hq := (Finset.mem_filter.1 (hl.1 q (by simp))).1
      have ha := hcup.1 a (by simp)
      have hap : a.1 < p.1 :=
        (List.pairwise_cons.1 (List.pairwise_append.1 hcup.2.1).2.1).1 p (by simp)
      have hpq : p.1 < q.1 := (List.pairwise_cons.1 hl.2.1).1 q (by simp)
      by_cases hturn : 0 < q1 a p q
      · apply hc
        exact ⟨pre ++ [a, p, q],
          q8 hcup hq hpq (by simpa [q2] using hturn), by simp [hpre]⟩
      · apply hd
        have hneg : q1 a p q < 0 :=
          lt_of_le_of_ne (le_of_not_gt hturn) (hgen a ha p hp q hq hap hpq)
        have hlX := q6 hl (Finset.filter_subset _ _)
        refine ⟨a :: p :: q :: tail,
          ⟨?_, List.pairwise_cons.2 ⟨?_, hlX.2.1⟩, ?_⟩, ?_⟩
        · intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact ha
          · exact hlX.1 b hb
        · intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact hap
          · exact hap.trans ((List.pairwise_cons.1 hlX.2.1).1 _ hb)
        · change q2 false a p q ∧ q3 false (p :: q :: tail)
          exact ⟨by simpa [q2] using hneg, hlX.2.2⟩
        · simp only [List.length_cons] at hlen ⊢
          omega

private theorem q13 {X : Finset q0}
    (hx : Set.InjOn Prod.fst (X : Set q0)) (hX : 1 < X.card) (up : Bool) :
    q5 up X 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hX
  have hne : a.1 ≠ b.1 := fun he => hab (hx ha hb he)
  have hseq {a b : q0} (ha : a ∈ X) (hb : b ∈ X) (hab : a.1 < b.1) :
      q5 up X 2 := by
    refine ⟨[a, b], ⟨?_, ?_, trivial⟩, rfl⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ha
      · exact hb
    · simp [hab]
  rcases lt_or_gt_of_ne hne with h | h
  · exact hseq ha hb h
  · exact hseq hb ha h

private theorem q14 (s t : ℕ) (X : Finset q0)
    (hx : Set.InjOn Prod.fst (X : Set q0))
    (hgen : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X,
      a.1 < b.1 → b.1 < c.1 → q1 a b c ≠ 0)
    (hc : ¬ q5 true X (s + 2)) (hd : ¬ q5 false X (t + 2)) :
    X.card ≤ (s + t).choose s := by
  induction s generalizing t X with
  | zero =>
    simpa using (le_of_not_gt fun h => hc (q13 hx h true))
  | succ s ih =>
    induction t generalizing X with
    | zero =>
      simpa using (le_of_not_gt fun h => hd (q13 hx h false))
    | succ t jt =>
      let T := X.filter (q10 s X)
      let U := X.filter (fun p => ¬ q10 s X p)
      have hTX : T ⊆ X := Finset.filter_subset _ _
      have hUX : U ⊆ X := Finset.filter_subset _ _
      have hT : T.card ≤ (s + 1 + t).choose (s + 1) := by
        apply jt T (hx.mono hTX)
        · exact fun a ha b hb c hc hab hbc => hgen a (hTX ha) b (hTX hb) c (hTX hc) hab hbc
        · rintro ⟨l, hl, hlen⟩
          exact hc ⟨l, q6 hl hTX, hlen⟩
        · exact q12 s t X hgen hc hd
      have hU : U.card ≤ (s + (t + 1)).choose s := by
        apply ih (t + 1) U (hx.mono hUX)
        · exact fun a ha b hb c hc hab hbc => hgen a (hUX ha) b (hUX hb) c (hUX hc) hab hbc
        · exact q11 s X
        · rintro ⟨l, hl, hlen⟩
          exact hd ⟨l, q6 hl hUX, hlen⟩
      have hpart : T.card + U.card = X.card :=
        Finset.card_filter_add_card_filter_not (q10 s X)
      have hchoose :
          ((s + 1) + (t + 1)).choose (s + 1) =
            (s + (t + 1)).choose s + (s + 1 + t).choose (s + 1) := by
        rw [show (s + 1) + (t + 1) = (s + (t + 1)) + 1 by omega,
          Nat.choose_succ_succ', show s + (t + 1) = s + 1 + t by omega]
      rw [hchoose, ← hpart]
      exact (Nat.add_le_add hT hU).trans_eq (Nat.add_comm _ _)

private def q15 (up : Bool) (a b c : q0) : ℝ :=
  (if up then 1 else -1) * q1 a b c

private theorem q16 (up : Bool) (a b c : q0) :
    q2 up a b c ↔ 0 < q15 up a b c := by
  cases up <;> simp [q2, q15]

private theorem q17 {up : Bool} {a b c d : q0}
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (h₁ : q2 up a b c) (h₂ : q2 up b c d) :
    q2 up a b d ∧ q2 up a c d := by
  rw [q16] at h₁ h₂
  simp only [q16]
  have hleft :
      (c.1 - b.1) * q15 up a b d =
        (d.1 - b.1) * q15 up a b c + (b.1 - a.1) * q15 up b c d := by
    unfold q15 q1
    ring
  have hright :
      (c.1 - b.1) * q15 up a c d =
        (c.1 - a.1) * q15 up b c d + (d.1 - c.1) * q15 up a b c := by
    unfold q15 q1
    ring
  constructor
  · apply (mul_pos_iff_of_pos_left (sub_pos.mpr hbc)).mp
    rw [hleft]
    exact add_pos (mul_pos (sub_pos.mpr (hbc.trans hcd)) h₁) (mul_pos (sub_pos.mpr hab) h₂)
  · apply (mul_pos_iff_of_pos_left (sub_pos.mpr hbc)).mp
    rw [hright]
    exact add_pos (mul_pos (sub_pos.mpr (hab.trans hbc)) h₂) (mul_pos (sub_pos.mpr hcd) h₁)

private theorem q18 {up : Bool} {a : q0} {l : List q0}
    (h : q3 up (a :: l)) : q3 up l := by
  rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩
  · trivial
  · trivial
  · exact h.2

private theorem q19 {a b : q0} {l : List q0}
    (h : (a :: b :: l).Pairwise (fun p q => p.1 < q.1)) : a.1 < b.1 :=
  (List.pairwise_cons.1 h).1 b (by simp)

private theorem q20 {up : Bool} {p : q0} {l : List q0} (pre : List q0)
    (hs : (pre ++ p :: l).Pairwise (fun a b => a.1 < b.1))
    (ht : q3 up (pre ++ p :: l)) : q3 up (pre ++ l) := by
  induction pre with
  | nil => exact q18 ht
  | cons a pre ih =>
    cases pre with
    | nil =>
      rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩
      · trivial
      · trivial
      · have hs' : (a :: p :: b :: c :: l).Pairwise (fun u v => u.1 < v.1) := hs
        have ht' : q3 up (a :: p :: b :: c :: l) := ht
        have hp := q17 (q19 hs') (q19 hs'.tail)
          (q19 hs'.tail.tail) ht'.1 ht'.2.1
        exact ⟨hp.2, ht'.2.2⟩
    | cons b pre =>
      cases pre with
      | nil =>
        cases l with
        | nil => trivial
        | cons c l =>
          have hs' : (a :: b :: p :: c :: l).Pairwise (fun u v => u.1 < v.1) := hs
          have ht' : q3 up (a :: b :: p :: c :: l) := ht
          have hp := q17 (q19 hs') (q19 hs'.tail)
            (q19 hs'.tail.tail) ht'.1 ht'.2.1
          exact ⟨hp.1, ih hs'.tail ht'.2⟩
      | cons c pre =>
        have ht' : q3 up (a :: b :: c :: (pre ++ p :: l)) := ht
        exact ⟨ht'.1, ih hs.tail ht'.2⟩

private theorem q21 {up : Bool} {l₁ l₂ : List q0} (h : List.Sublist l₁ l₂)
    (pre : List q0) (hs : (pre ++ l₂).Pairwise (fun a b => a.1 < b.1))
    (ht : q3 up (pre ++ l₂)) : q3 up (pre ++ l₁) := by
  induction h generalizing pre with
  | slnil => exact ht
  | cons a h ih =>
    apply ih pre
    · apply List.Pairwise.sublist _ hs
      exact (List.Sublist.refl _).append (List.Sublist.cons _ (List.Sublist.refl _))
    · exact q20 pre hs ht
  | cons_cons a h ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      ih (pre ++ [a]) (by simpa only [List.append_assoc, List.singleton_append] using hs)
        (by simpa only [List.append_assoc, List.singleton_append] using ht)

private theorem q22 {up : Bool} {X : Finset q0} {l : List q0}
    (h : q4 up X l) {a b c : q0} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) : q2 up a b c := by
  let r : q0 → q0 → Prop := fun a b => a.1 < b.1
  let : Std.Antisymm r := ⟨fun _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  let : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  have htri : [a, b, c].Pairwise r := by simp [r, hab, hbc, hab.trans hbc]
  have hsub : [a, b, c] ⊆ l := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hsublist : List.Sublist [a, b, c] l :=
    List.sublist_of_subperm_of_pairwise (List.subperm_of_subset htri.nodup hsub) htri h.2.1
  have hh := q21 hsublist [] h.2.1 h.2.2
  exact hh.1

private theorem q23 (X : Finset ℝ²)
    (hX : EuclideanGeometry.NonTrilinear (X : Set ℝ²))
    (x y : ℝ² →ₗ[ℝ] ℝ) (hjoint : ∀ p q, x p = x q → y p = y q → p = q) :
    ∀ a ∈ X.image (x.prod y), ∀ b ∈ X.image (x.prod y), ∀ c ∈ X.image (x.prod y),
      a.1 < b.1 → b.1 < c.1 → q1 a b c ≠ 0 := by
  intro u hu v hv w hw hab hbc he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hw
  change x a < x b at hab
  change x b < x c at hbc
  change (x b - x a) * (y c - y b) - (y b - y a) * (x c - x b) = 0 at he
  have hnab : a ≠ b := fun h => hab.ne (congrArg x h)
  have hnbc : b ≠ c := fun h => hbc.ne (congrArg x h)
  have hnac : a ≠ c := fun h => (hab.trans hbc).ne (congrArg x h)
  apply hX ha hb hc hnab hnbc hnac
  let r := (x b - x a) / (x c - x b)
  have hden := sub_ne_zero.mpr hbc.ne'
  have hxb : x b - x a = r * (x c - x b) := by
    dsimp [r]
    rw [div_mul_cancel₀ _ hden]
  have hyb : y b - y a = r * (y c - y b) := by
    dsimp [r]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hden).2
    linarith only [he]
  have hdiff : b - a = r • (c - b) := by
    apply hjoint
    · simpa only [map_sub, map_smul, smul_eq_mul] using hxb
    · simpa only [map_sub, map_smul, smul_eq_mul] using hyb
  apply (collinear_iff_of_mem (show b ∈ ({a, b, c} : Set ℝ²) by simp)).mpr
  refine ⟨c - b, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨-r, ?_⟩
    change _ = (-r) • (c - b) + b
    rw [neg_smul, ← hdiff]
    abel
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

private theorem q24 {up : Bool} {X : Finset ℝ²} {n : ℕ}
    (x y : ℝ² →ₗ[ℝ] ℝ) (hx : Set.InjOn x (X : Set ℝ²))
    (hxy : ∀ p q, x p = x q → y p = y q → p = q)
    (h : q5 up (X.image (x.prod y)) n) :
    EuclideanGeometry.HasConvexNGon n (X : Set ℝ²) := by
  obtain ⟨l, hl, hlen⟩ := h
  let L := x.prod y
  have hL : Function.Injective L := by
    intro a b he
    exact hxy a b (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hsub : l.toFinset ⊆ X.image L := by
    intro p hp
    exact hl.1 p (List.mem_toFinset.1 hp)
  obtain ⟨Y, hYX, hY, hYcard⟩ := OMA.finite_image_pullback L X l.toFinset hsub hL.injOn
  have hnodup : l.Nodup := by
    apply hl.2.1.imp
    intro a b hab he
    subst b
    exact (lt_irrefl _) hab
  have hmem : ∀ a ∈ Y, L a ∈ l := by
    intro a ha
    apply List.mem_toFinset.1
    rw [← hY]
    exact Finset.mem_image.2 ⟨a, ha, rfl⟩
  refine ⟨Y, hYcard.trans ((List.toFinset_card_of_nodup hnodup).trans hlen), hYX, ?_⟩
  have hYC : ConvexIndependent ℝ (Subtype.val : ↥(Y : Set ℝ²) → ℝ²) := by
    cases up with
    | true =>
      apply OMA.planar_convex_of_increasing_slopes Y x y (hx.mono hYX)
      intro a ha b hb c hc hab hbc
      have ht := q22 hl (hmem a ha) (hmem b hb) (hmem c hc) hab hbc
      change 0 < (x b - x a) * (y c - y b) - (y b - y a) * (x c - x b) at ht
      unfold OMA.planar_slope
      apply (div_lt_div_iff₀ (sub_pos.2 hab) (sub_pos.2 hbc)).2
      linarith only [ht]
    | false =>
      apply OMA.planar_convex_of_increasing_slopes Y x (-y) (hx.mono hYX)
      intro a ha b hb c hc hab hbc
      have ht := q22 hl (hmem a ha) (hmem b hb) (hmem c hc) hab hbc
      change (x b - x a) * (y c - y b) - (y b - y a) * (x c - x b) < 0 at ht
      change (-y b - -y a) / (x b - x a) < (-y c - -y b) / (x c - x b)
      apply (div_lt_div_iff₀ (sub_pos.2 hab) (sub_pos.2 hbc)).2
      linarith only [ht]
  exact convexIndependent_set_iff_notMem_convexHull_sdiff.1 hYC

theorem q25 (n : ℕ) (hn : 3 ≤ n) :
    (2 * n - 4).choose (n - 2) + 1 ∈ Erdos107.cardSet n := by
  intro X hXcard hX
  obtain ⟨x, y, hx, hxy⟩ := OMA.planar_coordinates X
  let L := x.prod y
  have hL : Function.Injective L := by
    intro a b h
    exact hxy a b (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hinj : Set.InjOn Prod.fst (↑(X.image L) : Set q0) := by
    intro u hu v hv he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
    exact congrArg L (hx ha hb he)
  have hg := q23 X hX x y hxy
  have hseq : q5 true (X.image L) n ∨ q5 false (X.image L) n := by
    by_contra! h
    let s := n - 2
    have hs : s + 2 = n := by dsimp [s]; omega
    have hs' : s + s = 2 * n - 4 := by dsimp [s]; omega
    have hle := q14 s s (X.image L) hinj hg
      (by simpa only [hs] using h.1) (by simpa only [hs] using h.2)
    rw [Finset.card_image_of_injective _ hL, hXcard, hs'] at hle
    exact (Nat.not_succ_le_self _) hle
  rcases hseq with h | h
  · exact q24 x y hx hxy h
  · exact q24 x y hx hxy h

end ErdosSzekeresUpper

open Finset EuclideanGeometry
open scoped BigOperators

namespace ErdosSzekeresLower

private abbrev q0 := ℝ × ℝ

private def q1 (a b c : q0) : ℝ :=
  (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)

private def q26 (up : Bool) (S : Finset q0) : Prop :=
  ∀ ⦃a b c : q0⦄, a ∈ S → b ∈ S → c ∈ S → a.1 < b.1 → b.1 < c.1 →
    if up then 0 < q1 a b c else q1 a b c < 0

private lemma q27 {up : Bool} {T S : Finset q0} (h : q26 up S) (hT : T ⊆ S) :
    q26 up T := by
  intro a b c ha hb hc hab hbc
  exact h (hT ha) (hT hb) (hT hc) hab hbc

private def q28 (W : ℕ) (B : ℝ) (S : Finset q0) : Prop :=
  ∀ p ∈ S, ∃ i : ℕ, i < W ∧ p.1 = (i : ℝ) ∧ 0 ≤ p.2 ∧ p.2 ≤ B

private structure q29 (r s : ℕ) (B : ℝ) (S : Finset q0) : Prop where
  card : S.card = (r + s).choose r
  box : q28 ((r + s).choose r) B S
  inj : Set.InjOn Prod.fst (S : Set q0)
  nonzero : ∀ ⦃a b c : q0⦄, a ∈ S → b ∈ S → c ∈ S → a.1 < b.1 → b.1 < c.1 →
    q1 a b c ≠ 0
  chain_card : ∀ (up : Bool) (T : Finset q0), T ⊆ S → q26 up T →
    T.card ≤ if up then s + 1 else r + 1

private def q30 (W U : ℕ) (B : ℝ) : ℝ := ((W : ℝ) + (U : ℝ) + 2) * (B + 1)

private def q31 (W U : ℕ) (B : ℝ) (p : q0) : q0 := (p.1 + W, p.2 + q30 W U B)

private lemma q32 (W U : ℕ) (B : ℝ) : Function.Injective (q31 W U B) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (add_right_cancel h1) (add_right_cancel h2)

private lemma q33 (W U : ℕ) (B : ℝ) (a b c : q0) :
    q1 (q31 W U B a) (q31 W U B b) (q31 W U B c) = q1 a b c := by
  unfold q1 q31
  dsimp only
  ring

private lemma q34 {W U : ℕ} {B : ℝ} {a b : q0} :
    (q31 W U B a).1 < (q31 W U B b).1 ↔ a.1 < b.1 := by
  simp [q31]

private lemma q35 {W : ℕ} {B : ℝ} {S : Finset q0} (hbox : q28 W B S)
    {p : q0} (hp : p ∈ S) :
    0 ≤ p.1 ∧ p.1 < (W : ℝ) ∧ 0 ≤ p.2 ∧ p.2 ≤ B := by
  obtain ⟨i, hi, he, hy₀, hy₁⟩ := hbox p hp
  exact ⟨he ▸ Nat.cast_nonneg i, he ▸ (by exact_mod_cast hi), hy₀, hy₁⟩

private lemma q36 {W : ℕ} {B : ℝ} {S : Finset q0} (hbox : q28 W B S)
    {a b : q0} (ha : a ∈ S) (hb : b ∈ S) (hab : a.1 < b.1) :
    1 ≤ b.1 - a.1 ∧ b.2 - a.2 ≤ B := by
  obtain ⟨i, _, hi, ha₀, _⟩ := hbox a ha
  obtain ⟨j, _, hj, _, hb₁⟩ := hbox b hb
  have hij : i < j := by
    rw [hi, hj] at hab
    exact_mod_cast hab
  have h : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
  constructor <;> linarith

private lemma q37 {W : ℕ} {B C : ℝ} {S : Finset q0} (hbox : q28 W B S) (h : B ≤ C) :
    q28 W C S := by
  intro p hp
  obtain ⟨i, hi, hx, hy, hB⟩ := hbox p hp
  exact ⟨i, hi, hx, hy, hB.trans h⟩

private lemma q38 {W U : ℕ} {B : ℝ} {L R : Finset q0}
    (hL : q28 W B L) (hR : q28 U B R) {a b : q0} (ha : a ∈ L) (hb : b ∈ R) :
    a.1 < (q31 W U B b).1 ∧ (q31 W U B b).1 - a.1 ≤ (W : ℝ) + (U : ℝ) ∧
      q30 W U B - B ≤ (q31 W U B b).2 - a.2 := by
  obtain ⟨ha₀, ha₁, -, ha₂⟩ := q35 hL ha
  obtain ⟨hb₀, hb₁, hb₂, -⟩ := q35 hR hb
  unfold q31
  dsimp only
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma q39 (W U : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    B * ((W : ℝ) + (U : ℝ)) < q30 W U B - B := by
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  dsimp [q30]
  linarith

private lemma q40 {W U : ℕ} {B : ℝ} {L R : Finset q0}
    (hL : q28 W B L) (hR : q28 U B R) (hB : 0 ≤ B) {a b c : q0}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ R) (hab : a.1 < b.1) :
    0 < q1 a b (q31 W U B c) := by
  obtain ⟨hx, hy⟩ := q36 hL ha hb hab
  obtain ⟨hsep, hdx, hdy⟩ := q38 hL hR hb hc
  have hgap := q39 W U hB
  have hprod : 0 ≤ B * ((W : ℝ) + (U : ℝ)) := mul_nonneg hB (by positivity)
  have hl := mul_le_mul hx hdy (hprod.trans hgap.le) (by linarith)
  have hr := mul_le_mul hy hdx (by linarith) hB
  unfold q1
  linarith

private lemma q41 {W U : ℕ} {B : ℝ} {L R : Finset q0}
    (hL : q28 W B L) (hR : q28 U B R) (hB : 0 ≤ B) {a b c : q0}
    (ha : a ∈ L) (hb : b ∈ R) (hc : c ∈ R) (hbc : b.1 < c.1) :
    q1 a (q31 W U B b) (q31 W U B c) < 0 := by
  obtain ⟨hx, hy⟩ := q36 hR hb hc hbc
  obtain ⟨hsep, hdx, hdy⟩ := q38 hL hR ha hb
  have hgap := q39 W U hB
  have hprod : 0 ≤ B * ((W : ℝ) + (U : ℝ)) := mul_nonneg hB (by positivity)
  have hl := mul_le_mul hdy hx (by norm_num) (by linarith)
  have hr := mul_le_mul hy hdx (by linarith) hB
  change ((q31 W U B b).1 - a.1) * ((q31 W U B c).2 - (q31 W U B b).2) -
    ((q31 W U B b).2 - a.2) * ((q31 W U B c).1 - (q31 W U B b).1) < 0
  have hyShift : (q31 W U B c).2 - (q31 W U B b).2 = c.2 - b.2 := by unfold q31; simp
  have hxShift : (q31 W U B c).1 - (q31 W U B b).1 = c.1 - b.1 := by unfold q31; simp
  rw [hyShift, hxShift]
  linarith

private lemma q42 {T S : Finset q0} {f : q0 → q0}
    (hf : Function.Injective f) (hx : ∀ a b, (f a).1 < (f b).1 ↔ a.1 < b.1)
    (up : Bool) (ho : ∀ a b c, (if up then 0 < q1 (f a) (f b) (f c) else q1 (f a) (f b) (f c) < 0) →
      (if up then 0 < q1 a b c else q1 a b c < 0))
    (hT : T ⊆ S.image f) (ht : q26 up T) :
    ∃ A ⊆ S, A.card = T.card ∧ q26 up A := by
  classical
  let A := S.filter fun p => f p ∈ T
  have hA : A ⊆ S := Finset.filter_subset _ _
  have him : A.image f = T := by
    ext p
    constructor
    · intro hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact (Finset.mem_filter.1 ha).2
    · intro hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hT hp)
      exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, hp⟩, rfl⟩
  refine ⟨A, hA, ?_, ?_⟩
  · rw [← him, Finset.card_image_of_injective _ hf]
  · intro a b c ha hb hc hab hbc
    have hh := ht (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 (Finset.mem_filter.1 hc).2
      ((hx _ _).2 hab) ((hx _ _).2 hbc)
    exact ho _ _ _ hh

private lemma q43 (r s : ℕ) :
    ((r + 1) + s).choose (r + 1) + (r + (s + 1)).choose r =
      ((r + 1) + (s + 1)).choose (r + 1) := by
  rw [show (r + 1) + (s + 1) = (r + s + 1) + 1 by omega,
    Nat.choose_succ_succ, show r + 1 + s = r + s + 1 by omega,
    show r + (s + 1) = r + s + 1 by omega, add_comm]

private lemma q44 {r s : ℕ} {A B : ℝ} {L R : Finset q0}
    (hA : 0 ≤ A) (hL : q29 (r + 1) s A L) (hR : q29 r (s + 1) B R) :
    ∃ M ≥ (0 : ℝ), ∃ S, q29 (r + 1) (s + 1) M S := by
  classical
  let W := ((r + 1) + s).choose (r + 1)
  let U := (r + (s + 1)).choose r
  let C := max A B
  let f := q31 W U C
  let Q := L ∪ R.image f
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  have hRnonneg : 0 ≤ q30 W U C := by unfold q30; positivity
  have hlbox : q28 W C L := q37 hL.box (le_max_left _ _)
  have hrbox : q28 U C R := q37 hR.box (le_max_right _ _)
  have hsep {x y : q0} (hx : x ∈ L) (hy : y ∈ R) : x.1 < (f y).1 :=
    (q38 hlbox hrbox hx hy).1
  have hMem {x : q0} (hx : x ∈ Q) : x ∈ L ∨ ∃ y ∈ R, f y = x :=
    (Finset.mem_union.1 hx).imp_right Finset.mem_image.1
  have hdisj : Disjoint L (R.image f) := by
    refine Finset.disjoint_left.2 fun a ha hb => ?_
    obtain ⟨b, hbR, rfl⟩ := Finset.mem_image.1 hb
    exact (lt_irrefl _) (hsep ha hbR)
  have hW : W + U = ((r + 1) + (s + 1)).choose (r + 1) := q43 r s
  refine ⟨C + q30 W U C, add_nonneg hC hRnonneg, Q, ?_, ?_, ?_, ?_, ?_⟩
  · change (L ∪ R.image f).card = _
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (q32 _ _ _),
      hL.card, hR.card]
    exact hW
  · intro a ha
    rw [← hW]
    rcases hMem ha with haL | ⟨b, hbR, rfl⟩
    · obtain ⟨i, hi, hx, h₀, h₁⟩ := hlbox a haL
      exact ⟨i, by omega, hx, h₀, by linarith⟩
    · obtain ⟨i, hi, hx, h₀, h₁⟩ := hrbox b hbR
      exact ⟨i + W, by omega, by simp [f, q31, hx], add_nonneg h₀ hRnonneg,
        by change b.2 + q30 W U C ≤ C + q30 W U C; linarith⟩
  · intro a ha b hb hab
    rcases hMem ha with haL | ⟨a', haR, rfl⟩ <;> rcases hMem hb with hbL | ⟨b', hbR, rfl⟩
    · exact hL.inj haL hbL hab
    · exact ((hsep haL hbR).ne hab).elim
    · exact ((hsep hbL haR).ne hab.symm).elim
    · exact congrArg f (hR.inj haR hbR (add_right_cancel hab))
  · intro a b c ha hb hc hab hbc
    rcases hMem ha with haL | ⟨a', haR, rfl⟩ <;>
      rcases hMem hb with hbL | ⟨b', hbR, rfl⟩ <;>
      rcases hMem hc with hcL | ⟨c', hcR, rfl⟩
    · exact hL.nonzero haL hbL hcL hab hbc
    · exact (q40 hlbox hrbox hC haL hbL hcR hab).ne'
    · exact ((hsep hcL hbR).not_gt hbc).elim
    · exact (q41 hlbox hrbox hC haL hbR hcR (q34.1 hbc)).ne
    · exact ((hsep hbL haR).not_gt hab).elim
    · exact ((hsep hbL haR).not_gt hab).elim
    · exact ((hsep hcL hbR).not_gt hbc).elim
    · change q1 (q31 W U C a') (q31 W U C b') (q31 W U C c') ≠ 0
      rw [q33]
      exact hR.nonzero haR hbR hcR (q34.1 hab) (q34.1 hbc)
  · intro up T hT ht
    let L' := T ∩ L
    let R' := T ∩ R.image f
    have hleft (p : q0) (hp : p ∈ L') : p ∈ T ∧ p ∈ L := Finset.mem_inter.1 hp
    have hright (p : q0) (hp : p ∈ R') : p ∈ T ∧ ∃ q ∈ R, f q = p :=
      ⟨(Finset.mem_inter.1 hp).1, Finset.mem_image.1 (Finset.mem_inter.1 hp).2⟩
    have hboth : T.card ≤ L'.card + R'.card := by
      have hh : T ⊆ L' ∪ R' := by
        intro x hx
        rcases Finset.mem_union.1 (hT hx) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hx, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hx, h⟩)
      exact (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
    have hlc : L'.card ≤ if up then s + 1 else r + 2 :=
      hL.chain_card up L' Finset.inter_subset_right (q27 ht Finset.inter_subset_left)
    obtain ⟨Z, hZ, hcZ, hChainZ⟩ :=
      q42 (q32 W U C) (fun _ _ => q34)
        up (by simp only [q33]; exact fun _ _ _ h => h)
        (show R' ⊆ R.image f from Finset.inter_subset_right)
        (q27 ht (show R' ⊆ T from Finset.inter_subset_left))
    have hrc : R'.card ≤ if up then s + 2 else r + 1 :=
      hcZ ▸ hR.chain_card up Z hZ hChainZ
    have hcup (hu : up = true) (hne : L'.Nonempty) : R'.card ≤ 1 := by
      obtain ⟨a, ha⟩ := hne
      obtain ⟨haT, haL⟩ := hleft a ha
      refine Finset.card_le_one_iff.2 fun {b c} hb hc => ?_
      obtain ⟨hbT, b', hbR, rfl⟩ := hright b hb
      obtain ⟨hcT, c', hcR, rfl⟩ := hright c hc
      by_contra hne'
      have hn : b'.1 ≠ c'.1 := fun he => hne' (congrArg f (hR.inj hbR hcR he))
      have hbad {p q : q0} (hp : p ∈ R) (hq : q ∈ R) (hpT : f p ∈ T)
          (hqT : f q ∈ T) (hpq : p.1 < q.1) : False := by
        have hlt := ht haT hpT hqT (hsep haL hp) (q34.2 hpq)
        rw [hu, if_pos rfl] at hlt
        exact (q41 hlbox hrbox hC haL hp hq hpq).not_gt hlt
      exact (lt_or_gt_of_ne hn).elim (hbad hbR hcR hbT hcT) (hbad hcR hbR hcT hbT)
    have hcap (hu : up = false) (hne : R'.Nonempty) : L'.card ≤ 1 := by
      obtain ⟨c, hc⟩ := hne
      obtain ⟨hcT, c', hcR, rfl⟩ := hright c hc
      refine Finset.card_le_one_iff.2 fun {a b} ha hb => ?_
      obtain ⟨haT, haL⟩ := hleft a ha
      obtain ⟨hbT, hbL⟩ := hleft b hb
      by_contra hne'
      have hn : a.1 ≠ b.1 := fun h => hne' (hL.inj haL hbL h)
      have hbad {p q : q0} (hp : p ∈ L) (hq : q ∈ L) (hpT : p ∈ T)
          (hqT : q ∈ T) (hpq : p.1 < q.1) : False := by
        have hlt := ht hpT hqT hcT hpq (hsep hq hcR)
        simp only [hu, Bool.false_eq_true, if_false] at hlt
        exact (q40 hlbox hrbox hC hp hq hcR hpq).not_gt hlt
      exact (lt_or_gt_of_ne hn).elim (hbad haL hbL haT hbT) (hbad hbL haL hbT haT)
    cases up
    · rcases R'.eq_empty_or_nonempty with he | hn
      · simp only [he, Finset.card_empty, add_zero] at hboth
        simp only [Bool.false_eq_true, if_false] at hlc ⊢
        omega
      · have := hcap rfl hn
        simp only [Bool.false_eq_true, if_false] at hrc ⊢
        omega
    · rcases L'.eq_empty_or_nonempty with he | hn
      · simp only [he, Finset.card_empty, zero_add] at hboth
        simp only [if_true] at hrc ⊢
        omega
      · have := hcup rfl hn
        simp only [if_true] at hlc ⊢
        omega

private lemma q45 (r s : ℕ) (hcard : (r + s).choose r = 1) :
    q29 r s 0 ({0} : Finset q0) := by
  refine ⟨by simp [hcard], ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain rfl := Finset.mem_singleton.1 ha
    exact ⟨0, by simp [hcard], by norm_num, le_rfl, le_rfl⟩
  · intro a ha b hb _
    exact (Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm
  · intro a b c ha hb _ hab _
    obtain rfl := Finset.mem_singleton.1 ha
    obtain rfl := Finset.mem_singleton.1 hb
    exact False.elim ((lt_irrefl _) hab)
  · intro up T hT _
    have h : T.card ≤ 1 := by simpa using Finset.card_le_card hT
    split <;> omega

private lemma q46 (r s : ℕ) : ∃ B ≥ (0 : ℝ), ∃ S, q29 r s B S := by
  induction r generalizing s with
  | zero => exact ⟨0, le_rfl, {0}, q45 0 s (by simp)⟩
  | succ r ihr =>
    induction s with
    | zero => exact ⟨0, le_rfl, {0}, q45 (r + 1) 0 (by simp)⟩
    | succ s ihs =>
      obtain ⟨A, hA, L, hL⟩ := ihs
      obtain ⟨B, _, R, hR⟩ := ihr (s + 1)
      exact q44 hA hL hR

/-- The point on the q47 with the same abscissa as b records the orientation of a,b,c. -/
private lemma q47 {K : Set q0} (hK : Convex ℝ K) {a b c : q0} (ha : a ∈ K) (hc : c ∈ K)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    ∃ p ∈ K, p.1 = b.1 ∧ q1 a b c = (c.1 - a.1) * (p.2 - b.2) := by
  have hden : 0 < c.1 - a.1 := by linarith
  let t := (b.1 - a.1) / (c.1 - a.1)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hab.le) hden.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have he : t * (c.1 - a.1) = b.1 - a.1 := div_mul_cancel₀ _ hden.ne'
  let p := (1 - t) • a + t • c
  refine ⟨p, hK ha hc (sub_nonneg.2 ht1) ht0 (by ring), ?_, ?_⟩
  · change (1 - t) * a.1 + t * c.1 = b.1
    linarith only [he]
  · change q1 a b c = (c.1 - a.1) * ((1 - t) * a.2 + t * c.2 - b.2)
    unfold q1
    linear_combination -(c.2 - a.2) * he

private lemma q48 {K : Set q0} (hK : Convex ℝ K) {p b q : q0}
    (hp : p ∈ K) (hq : q ∈ K) (hpx : p.1 = b.1) (hqx : q.1 = b.1)
    (hpy : p.2 < b.2) (hqy : b.2 < q.2) : b ∈ K := by
  have hden : 0 < q.2 - p.2 := by linarith
  let t := (b.2 - p.2) / (q.2 - p.2)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hpy.le) hden.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have he : t * (q.2 - p.2) = b.2 - p.2 := div_mul_cancel₀ _ hden.ne'
  have hm : (1 - t) • p + t • q ∈ K := hK hp hq (sub_nonneg.2 ht1) ht0 (by ring)
  have heq : (1 - t) • p + t • q = b := by
    apply Prod.ext
    · change (1 - t) * p.1 + t * q.1 = b.1
      rw [hpx, hqx]
      ring
    · change (1 - t) * p.2 + t * q.2 = b.2
      linarith only [he]
  exact heq ▸ hm

private lemma q49 {T : Finset q0}
    (hconv : ConvexIndependent ℝ ((↑) : ↥(T : Set q0) → q0))
    {a b c d e : q0} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T) (he : e ∈ T)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) (hdb : d.1 < b.1) (hbe : b.1 < e.1)
    (hneg : q1 a b c < 0) (hpos : 0 < q1 d b e) : False := by
  let K := convexHull ℝ ((T : Set q0) \ {b})
  have hK : Convex ℝ K := convex_convexHull _ _
  have hmem (u : q0) (hu : u ∈ T) (hne : u.1 ≠ b.1) : u ∈ K :=
    subset_convexHull _ _ ⟨hu, fun heq => hne (congrArg Prod.fst heq)⟩
  obtain ⟨p, hp, hpx, hpo⟩ := q47 hK (hmem a ha hab.ne) (hmem c hc hbc.ne') hab hbc
  obtain ⟨q, hq, hqx, hqo⟩ := q47 hK (hmem d hd hdb.ne) (hmem e he hbe.ne') hdb hbe
  have hpy : p.2 < b.2 := by
    have hneg' : (c.1 - a.1) * (p.2 - b.2) < 0 := hpo ▸ hneg
    have hden : 0 < c.1 - a.1 := by linarith
    exact sub_neg.1 (neg_of_mul_neg_right hneg' hden.le)
  have hqy : b.2 < q.2 := by
    have hpos' : 0 < (e.1 - d.1) * (q.2 - b.2) := hqo ▸ hpos
    have hden : 0 < e.1 - d.1 := by linarith
    exact sub_pos.1 (pos_of_mul_pos_right hpos' hden.le)
  exact (convexIndependent_set_iff_notMem_convexHull_sdiff.1 hconv) b hb
    (q48 hK hp hq hpx hqx hpy hqy)

private def q50 (T : Finset q0) (b : q0) : Prop :=
  ∀ ⦃a c : q0⦄, a ∈ T → c ∈ T → a.1 < b.1 → b.1 < c.1 → 0 < q1 a b c

private lemma q51 {K : Set q0} (h : Collinear ℝ K) {a b c : q0}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) : q1 a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem ha).1 h
  obtain ⟨s, hs⟩ := hv b hb
  obtain ⟨t, ht⟩ := hv c hc
  change b = s • v + a at hs
  change c = t • v + a at ht
  rw [hs, ht]
  unfold q1
  change (s * v.1 + a.1 - a.1) * (t * v.2 + a.2 - (s * v.2 + a.2)) -
    (s * v.2 + a.2 - a.2) * (t * v.1 + a.1 - (s * v.1 + a.1)) = 0
  ring


private noncomputable def q52 (m : ℕ) : ℝ := 1 / (10 * (2 * (m : ℝ) + 1))

private lemma q53 (m : ℕ) : 0 < q52 m := by unfold q52; positivity

private lemma q54 (m : ℕ) : q52 m ≤ 1 / 10 := by
  unfold q52
  apply (div_le_iff₀ (by positivity)).2
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

private noncomputable def q55 (m W : ℕ) (B : ℝ) : ℝ :=
  q52 m / ((B + 2) * ((W : ℝ) + 2))

private lemma q56 (m W : ℕ) {B : ℝ} (hB : 0 ≤ B) : 0 < q55 m W B :=
  div_pos (q53 m) (by positivity)

private noncomputable def q57 (m i W : ℕ) (B : ℝ) (p : q0) : q0 :=
  ((i : ℝ) + q55 m W B * p.1, -(i : ℝ)^2 + q55 m W B * (p.2 + (B + 1) * p.1))

private lemma q58 (m i W : ℕ) {B : ℝ} (hB : 0 ≤ B) (a b : q0) :
    (q57 m i W B a).1 < (q57 m i W B b).1 ↔ a.1 < b.1 := by
  change (i : ℝ) + q55 m W B * a.1 < (i : ℝ) + q55 m W B * b.1 ↔ a.1 < b.1
  rw [add_lt_add_iff_left, mul_lt_mul_iff_of_pos_left (q56 m W hB)]

private lemma q59 (m i W : ℕ) {B : ℝ} (hB : 0 ≤ B) {a b : q0}
    (h : (q57 m i W B a).1 = (q57 m i W B b).1) : a.1 = b.1 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ((q58 m i W hB a b).2 hlt).ne h
  · exact ((q58 m i W hB b a).2 hlt).ne h.symm

private lemma q60 (m i W : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Function.Injective (q57 m i W B) := by
  intro a b he
  have hx := q59 m i W hB (congrArg Prod.fst he)
  have hy := congrArg Prod.snd he
  change -(i : ℝ)^2 + q55 m W B * (a.2 + (B + 1) * a.1) =
    -(i : ℝ)^2 + q55 m W B * (b.2 + (B + 1) * b.1) at hy
  rw [add_right_inj, mul_right_inj' (q56 m W hB).ne', hx, add_left_inj] at hy
  exact Prod.ext hx hy

private lemma q61 (m i W : ℕ) (B : ℝ) (a b c : q0) :
    q1 (q57 m i W B a) (q57 m i W B b) (q57 m i W B c) =
      (q55 m W B)^2 * q1 a b c := by
  unfold q1 q57
  dsimp only
  ring

private def q62 (m i : ℕ) (p : q0) : Prop :=
  (i : ℝ) ≤ p.1 ∧ p.1 ≤ (i : ℝ) + q52 m ∧
    -(i : ℝ)^2 ≤ p.2 ∧ p.2 ≤ -(i : ℝ)^2 + q52 m

private lemma q63 (m i : ℕ) {W : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {S : Finset q0} (hbox : q28 W B S) {a : q0} (ha : a ∈ S) :
    q62 m i (q57 m i W B a) := by
  obtain ⟨hx₀, hx, hy₀, hy⟩ := q35 hbox ha
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  let t := q55 m W B
  let d := (B + 2) * ((W : ℝ) + 2)
  have ht : 0 < t := q56 m W hB
  have hd : 0 < d := by dsimp [d]; positivity
  have htd : t * d = q52 m := div_mul_cancel₀ _ hd.ne'
  have hxd : a.1 ≤ d := by
    dsimp [d]
    nlinarith only [hx, hW, hB, mul_nonneg hB hW]
  have hyd : a.2 + (B + 1) * a.1 ≤ d := by
    have h := mul_le_mul_of_nonneg_left hx.le (show 0 ≤ B + 1 by positivity)
    dsimp [d]
    linarith only [h, hy, hB, hW]
  have hx₁ := mul_le_mul_of_nonneg_left hxd ht.le
  have hy₁ := mul_le_mul_of_nonneg_left hyd ht.le
  rw [htd] at hx₁ hy₁
  have hx₂ : 0 ≤ t * a.1 := mul_nonneg ht.le hx₀
  have hy₂ : 0 ≤ t * (a.2 + (B + 1) * a.1) := by positivity
  change (i : ℝ) ≤ (i : ℝ) + t * a.1 ∧
    (i : ℝ) + t * a.1 ≤ (i : ℝ) + q52 m ∧
    -(i : ℝ)^2 ≤ -(i : ℝ)^2 + t * (a.2 + (B + 1) * a.1) ∧
    -(i : ℝ)^2 + t * (a.2 + (B + 1) * a.1) ≤ -(i : ℝ)^2 + q52 m
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private noncomputable def q64 (a b : q0) : ℝ := (b.2 - a.2) / (b.1 - a.1)

private lemma q65 {a b c : q0} (hab : a.1 < b.1) (hbc : b.1 < c.1) :
    q1 a b c = (b.1 - a.1) * (c.1 - b.1) * (q64 b c - q64 a b) := by
  unfold q1 q64
  field_simp [sub_ne_zero.mpr hab.ne', sub_ne_zero.mpr hbc.ne']

private lemma q66 {a b c : q0} (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (hs : q64 a b < q64 b c) : 0 < q1 a b c := by
  rw [q65 hab hbc]
  exact mul_pos (mul_pos (sub_pos.2 hab) (sub_pos.2 hbc)) (sub_pos.2 hs)

private lemma q67 {a b c : q0} (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (hs : q64 b c < q64 a b) : q1 a b c < 0 := by
  rw [q65 hab hbc]
  exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.2 hab) (sub_pos.2 hbc)) (sub_neg.2 hs)

private lemma q68 (m i : ℕ) {W : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {S : Finset q0} (hbox : q28 W B S) {a b : q0} (ha : a ∈ S) (hb : b ∈ S)
    (hab : (q57 m i W B a).1 < (q57 m i W B b).1) :
    0 < q64 (q57 m i W B a) (q57 m i W B b) := by
  have hd := (q36 hbox ha hb ((q58 m i W hB a b).1 hab)).1
  obtain ⟨-, -, -, ha'⟩ := q35 hbox ha
  obtain ⟨-, -, hb', -⟩ := q35 hbox hb
  have hy : 0 < b.2 - a.2 + (B + 1) * (b.1 - a.1) := by
    have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ B + 1 by positivity)
    linarith
  have h := mul_pos (q56 m W hB) hy
  unfold q64
  refine div_pos ?_ (sub_pos.2 hab)
  change -(i : ℝ)^2 + q55 m W B * (b.2 + (B + 1) * b.1) -
    (-(i : ℝ)^2 + q55 m W B * (a.2 + (B + 1) * a.1)) > 0
  linarith only [h]

private lemma q69 {m i j : ℕ} {a b : q0}
    (hij : i < j) (hjm : j ≤ m) (ha : q62 m i a) (hb : q62 m j b) :
    a.1 < b.1 ∧ -(i : ℝ) - (j : ℝ) - 1 / 4 < q64 a b ∧
      q64 a b < -(i : ℝ) - (j : ℝ) + 1 / 4 := by
  obtain ⟨hax₀, hax₁, hay₀, hay₁⟩ := ha
  obtain ⟨hbx₀, hbx₁, hby₀, hby₁⟩ := hb
  let d := q52 m
  let τ := (i : ℝ) + (j : ℝ)
  have hd := q54 m
  have hd0 := (q53 m).le
  have hgap : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
  have hix : (i : ℝ) ≤ m := by exact_mod_cast (hij.le.trans hjm)
  have hjx : (j : ℝ) ≤ m := by exact_mod_cast hjm
  have ht₀ : 0 ≤ τ := by dsimp [τ]; positivity
  have ht₁ : τ ≤ 2 * (m : ℝ) := by dsimp [τ]; linarith
  have hdx : (9 : ℝ) / 10 ≤ b.1 - a.1 := by linarith
  have hdx0 : 0 < b.1 - a.1 := by linarith
  let ex := b.1 - (j : ℝ) - (a.1 - (i : ℝ))
  let ey := b.2 + (j : ℝ)^2 - (a.2 + (i : ℝ)^2)
  have hex : -d ≤ ex ∧ ex ≤ d := by dsimp [ex, d]; constructor <;> linarith
  have hey : -d ≤ ey ∧ ey ≤ d := by dsimp [ey, d]; constructor <;> linarith
  have heql : b.2 - a.2 + τ * (b.1 - a.1) = ey + τ * ex := by dsimp [τ, ey, ex]; ring
  have htd : τ * d ≤ (2 * (m : ℝ)) * d := mul_le_mul_of_nonneg_right ht₁ hd0
  have htExL := mul_le_mul_of_nonneg_left hex.1 ht₀
  have htExR := mul_le_mul_of_nonneg_left hex.2 ht₀
  have hdelta : d * (10 * (2 * (m : ℝ) + 1)) = 1 := by
    dsimp [d, q52]
    exact div_mul_cancel₀ _ (by positivity)
  have hErrL : -(1 : ℝ) / 10 ≤ b.2 - a.2 + τ * (b.1 - a.1) := by
    rw [heql]
    linarith only [hdelta, htd, hey.1, htExL]
  have hErrR : b.2 - a.2 + τ * (b.1 - a.1) ≤ (1 : ℝ) / 10 := by
    rw [heql]
    linarith only [hdelta, htd, hey.2, htExR]
  refine ⟨sub_pos.1 hdx0, ?_, ?_⟩
  · unfold q64
    apply (lt_div_iff₀ hdx0).2
    dsimp [τ] at hErrL
    linarith only [hErrL, hdx]
  · unfold q64
    apply (div_lt_iff₀ hdx0).2
    dsimp [τ] at hErrR
    linarith only [hErrR, hdx]

private lemma q70 {m i j : ℕ} {a b : q0}
    (hij : i < j) (hjm : j ≤ m) (ha : q62 m i a) (hb : q62 m j b) :
    q64 a b < 0 := by
  have h := (q69 hij hjm ha hb).2.2
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  linarith

private lemma q71 {m i j k : ℕ} {a b c : q0}
    (hij : i < j) (hjk : j < k) (hkm : k ≤ m)
    (ha : q62 m i a) (hb : q62 m j b) (hc : q62 m k c) :
    q1 a b c < 0 := by
  obtain ⟨hab, hl, -⟩ := q69 hij (hjk.le.trans hkm) ha hb
  obtain ⟨hbc, -, hh⟩ := q69 hjk hkm hb hc
  have hi : (i : ℝ) + 1 ≤ k := by exact_mod_cast (hij.trans hjk)
  exact q67 hab hbc (by linarith)


private structure q72 (m : ℕ) (Q : Fin (m + 1) → Finset q0) : Prop where
  card : ∀ i, (Q i).card = m.choose i.val
  near : ∀ i, ∀ p ∈ Q i, q62 m i.val p
  inj : ∀ i, Set.InjOn Prod.fst (Q i : Set q0)
  nonzero : ∀ i, ∀ ⦃a b c : q0⦄, a ∈ Q i → b ∈ Q i → c ∈ Q i → a.1 < b.1 → b.1 < c.1 →
    q1 a b c ≠ 0
  pos : ∀ i, ∀ ⦃a b : q0⦄, a ∈ Q i → b ∈ Q i → a.1 < b.1 → 0 < q64 a b
  chain : ∀ i (up : Bool) (T : Finset q0), T ⊆ Q i → q26 up T →
    T.card ≤ if up then m - i.val + 1 else i.val + 1

private lemma q73 (m : ℕ) : ∃ Q, q72 m Q := by
  classical
  have hex (i : Fin (m + 1)) := q46 i.val (m - i.val)
  choose B hB S hS using hex
  let W (i : Fin (m + 1)) := (i.val + (m - i.val)).choose i.val
  let f (i : Fin (m + 1)) := q57 m i.val (W i) (B i)
  let Q (i : Fin (m + 1)) := (S i).image (f i)
  have hf (i : Fin (m + 1)) : Function.Injective (f i) := q60 m _ _ (hB i)
  have hmem {i : Fin (m + 1)} {a : q0} (ha : a ∈ Q i) :
      ∃ b ∈ S i, f i b = a := Finset.mem_image.1 ha
  refine ⟨Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change ((S i).image (f i)).card = _
    have hi : i.val + (m - i.val) = m := by have := i.isLt; omega
    rw [Finset.card_image_of_injective _ (hf i), (hS i).card, hi]
  · intro i a ha
    obtain ⟨b, hb, rfl⟩ := hmem ha
    exact q63 m _ (hB i) (hS i).box hb
  · intro i a ha b hb he
    obtain ⟨a', ha', rfl⟩ := hmem ha
    obtain ⟨b', hb', rfl⟩ := hmem hb
    exact congrArg (f i) ((hS i).inj ha' hb' (q59 m _ _ (hB i) he))
  · intro i a b c ha hb hc hab hbc
    obtain ⟨a', ha', rfl⟩ := hmem ha
    obtain ⟨b', hb', rfl⟩ := hmem hb
    obtain ⟨c', hc', rfl⟩ := hmem hc
    change q1 (q57 m i.val (W i) (B i) a') (q57 m i.val (W i) (B i) b')
      (q57 m i.val (W i) (B i) c') ≠ 0
    rw [q61]
    exact mul_ne_zero (pow_ne_zero _ (q56 m _ (hB i)).ne')
      ((hS i).nonzero ha' hb' hc' ((q58 m _ _ (hB i) _ _).1 hab)
        ((q58 m _ _ (hB i) _ _).1 hbc))
  · intro i a b ha hb hab
    obtain ⟨a', ha', rfl⟩ := hmem ha
    obtain ⟨b', hb', rfl⟩ := hmem hb
    exact q68 m _ (hB i) (hS i).box ha' hb' hab
  · intro i up T hT ht
    obtain ⟨Z, hZ, hcZ, hchain⟩ := q42 (hf i) (q58 m _ _ (hB i))
      up (fun a b c h => by
        change (if up then 0 < q1 (q57 m i.val (W i) (B i) a) (q57 m i.val (W i) (B i) b)
          (q57 m i.val (W i) (B i) c) else q1 (q57 m i.val (W i) (B i) a)
          (q57 m i.val (W i) (B i) b) (q57 m i.val (W i) (B i) c) < 0) at h
        rw [q61] at h
        have hk : 0 < (q55 m (W i) (B i)) ^ 2 := pow_pos (q56 m _ (hB i)) _
        cases up
        · exact neg_of_mul_neg_right h hk.le
        · exact (mul_pos_iff_of_pos_left hk).1 h) hT ht
    rw [← hcZ]
    exact (hS i).chain_card up Z hZ hchain

private lemma q74 {m : ℕ} {Q : Fin (m + 1) → Finset q0} (hQ : q72 m Q)
    {i j : Fin (m + 1)} {a b : q0} (hi : i < j) (ha : a ∈ Q i) (hb : b ∈ Q j) :
    a.1 < b.1 :=
  (q69 hi (by have := j.isLt; omega) (hQ.near i a ha) (hQ.near j b hb)).1

private lemma q75 {m : ℕ} {Q : Fin (m + 1) → Finset q0} (hQ : q72 m Q)
    {i j : Fin (m + 1)} {a b : q0} (hi : i < j) (ha : a ∈ Q i) (hb : b ∈ Q j) :
    q64 a b < 0 :=
  q70 hi (by have := j.isLt; omega) (hQ.near i a ha) (hQ.near j b hb)

private lemma q76 {m : ℕ} {Q : Fin (m + 1) → Finset q0} (hQ : q72 m Q)
    {i j k : Fin (m + 1)} {a b c : q0}
    (hij : i < j) (hjk : j < k) (ha : a ∈ Q i) (hb : b ∈ Q j) (hc : c ∈ Q k) :
    q1 a b c < 0 :=
  q71 hij hjk (by have := k.isLt; omega) (hQ.near i a ha) (hQ.near j b hb) (hQ.near k c hc)

private lemma q77 {m : ℕ} {Q : Fin (m + 1) → Finset q0} (hQ : q72 m Q)
    {i j : Fin (m + 1)} {a b c : q0}
    (hij : i < j) (ha : a ∈ Q i) (hb : b ∈ Q j) (hc : c ∈ Q j) (hbc : b.1 < c.1) :
    0 < q1 a b c :=
  q66 (q74 hQ hij ha hb) hbc
    ((q75 hQ hij ha hb).trans (hQ.pos j hb hc hbc))

private lemma q78 {m : ℕ} {Q : Fin (m + 1) → Finset q0} (hQ : q72 m Q)
    {i j : Fin (m + 1)} {a b c : q0}
    (hij : i < j) (ha : a ∈ Q i) (hb : b ∈ Q i) (hc : c ∈ Q j) (hab : a.1 < b.1) :
    q1 a b c < 0 :=
  q67 hab (q74 hQ hij hb hc)
    ((q75 hQ hij hb hc).trans (hQ.pos i ha hb hab))

private lemma q79 {m : ℕ} {Q : Fin (m + 1) → Finset q0} (hQ : q72 m Q)
    {i : Fin (m + 1)} {T : Finset q0} (hT : T ⊆ Q i) (hne : T.Nonempty)
    (hc : ConvexIndependent ℝ ((↑) : ↥(T : Set q0) → q0)) : T.card ≤ m + 1 := by
  classical
  obtain ⟨z, hz, hzmin⟩ := Finset.exists_min_image T Prod.fst hne
  let A := T.filter (q50 T)
  let D := T.filter fun p => ¬ q50 T p
  let D' := insert z D
  have hA : A ⊆ T := Finset.filter_subset _ _
  have hD : D ⊆ T := Finset.filter_subset _ _
  have hD' : D' ⊆ T := Finset.insert_subset_iff.2 ⟨hz, hD⟩
  have hzlow : q50 T z := by
    intro a c ha _ hab _
    exact ((hzmin a ha).not_gt hab).elim
  have hzD : z ∉ D := fun h => (Finset.mem_filter.1 h).2 hzlow
  have ha : q26 true A := by
    intro a b c ha hb hc hab hbc
    exact (Finset.mem_filter.1 hb).2 (hA ha) (hA hc) hab hbc
  have hd : q26 false D' := by
    intro a b c ha hb hcc hab hbc
    have hn : ¬ q50 T b := by
      rcases Finset.mem_insert.1 hb with he | he
      · subst b
        exact ((hzmin a (hD' ha)).not_gt hab).elim
      · exact (Finset.mem_filter.1 he).2
    unfold q50 at hn
    push Not at hn
    obtain ⟨x, y, hx, hy, hxb, hby, hxy⟩ := hn
    have hneg : q1 x b y < 0 :=
      lt_of_le_of_ne hxy (hQ.nonzero i (hT hx) (hT (hD' hb)) (hT hy) hxb hby)
    change q1 a b c < 0
    by_contra! hp
    have hp' := lt_of_le_of_ne hp (hQ.nonzero i (hT (hD' ha)) (hT (hD' hb)) (hT (hD' hcc)) hab hbc).symm
    exact q49 hc hx (hD' hb) hy (hD' ha) (hD' hcc) hxb hby hab hbc hneg hp'
  have hcA : A.card ≤ m - i.val + 1 := hQ.chain i true A (hA.trans hT) ha
  have hcD : D'.card ≤ i.val + 1 := hQ.chain i false D' (hD'.trans hT) hd
  have hsum : A.card + D.card = T.card := Finset.card_filter_add_card_filter_not (q50 T)
  rw [show D'.card = D.card + 1 from Finset.card_insert_of_notMem hzD] at hcD
  have hi := i.isLt
  omega


private noncomputable def q80 {m : ℕ} (Q : Fin (m + 1) → Finset q0) : Finset q0 :=
  by classical exact univ.biUnion Q

private lemma q81 {m : ℕ} {Q : Fin (m + 1) → Finset q0} {p : q0} :
    p ∈ q80 Q ↔ ∃ i, p ∈ Q i := by
  classical
  simp [q80, Finset.mem_biUnion]

private lemma q82 {m : ℕ} {Q : Fin (m + 1) → Finset q0} (hQ : q72 m Q) :
    (q80 Q).card = 2 ^ m := by
  classical
  have hdis : (↑(univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint Q := by
    intro i _ j _ hij
    apply Finset.disjoint_left.2
    intro p hp hq
    rcases lt_or_gt_of_ne hij with h | h
    · exact (lt_irrefl _) (q74 hQ h hp hq)
    · exact (lt_irrefl _) (q74 hQ h hq hp)
  unfold q80
  rw [Finset.card_biUnion hdis]
  simp only [hQ.card]
  rw [Fin.sum_univ_eq_sum_range, Nat.sum_range_choose]

private lemma q83 {m : ℕ} {Q : Fin (m + 1) → Finset q0} (hQ : q72 m Q) :
    Set.InjOn Prod.fst (q80 Q : Set q0) := by
  intro a ha b hb he
  obtain ⟨i, hi⟩ := q81.1 ha
  obtain ⟨j, hj⟩ := q81.1 hb
  rcases lt_trichotomy i j with h | rfl | h
  · exact ((q74 hQ h hi hj).ne he).elim
  · exact hQ.inj i hi hj he
  · exact ((q74 hQ h hj hi).ne he.symm).elim

private lemma q84 {m : ℕ} {Q : Fin (m + 1) → Finset q0} (hQ : q72 m Q)
    {a b c : q0} (ha : a ∈ q80 Q) (hb : b ∈ q80 Q) (hc : c ∈ q80 Q)
    (hab : a.1 < b.1) (hbc : b.1 < c.1) : q1 a b c ≠ 0 := by
  obtain ⟨i, hi⟩ := q81.1 ha
  obtain ⟨j, hj⟩ := q81.1 hb
  obtain ⟨k, hk⟩ := q81.1 hc
  have hij : i ≤ j := le_of_not_gt fun h => (q74 hQ h hj hi).not_gt hab
  have hjk : j ≤ k := le_of_not_gt fun h => (q74 hQ h hk hj).not_gt hbc
  rcases eq_or_lt_of_le hij with rfl | h
  · rcases eq_or_lt_of_le hjk with rfl | h'
    · exact hQ.nonzero i hi hj hk hab hbc
    · exact (q78 hQ h' hi hj hk hab).ne
  · rcases eq_or_lt_of_le hjk with rfl | h'
    · exact (q77 hQ h hi hj hk hbc).ne'
    · exact (q76 hQ h h' hi hj hk).ne

/-- Earlier and later occupied blocks force the end chains and allow one point per middle block. -/
private lemma q85 {m : ℕ} {Q : Fin (m + 1) → Finset q0} (hQ : q72 m Q)
    {T : Finset q0} (hT : T ⊆ q80 Q)
    (hconv : ConvexIndependent ℝ ((↑) : ↥(T : Set q0) → q0)) : T.card ≤ m + 1 := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  let B (i : Fin (m + 1)) := T ∩ Q i
  let I : Finset (Fin (m + 1)) := univ.filter fun i => (B i).Nonempty
  have hIn {i : Fin (m + 1)} (h : (B i).Nonempty) : i ∈ I :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  have hProp {i : Fin (m + 1)} (h : i ∈ I) : (B i).Nonempty := (Finset.mem_filter.1 h).2
  have hLoc {p : q0} (hp : p ∈ T) : ∃ i ∈ I, p ∈ B i := by
    obtain ⟨i, hi⟩ := q81.1 (hT hp)
    have hh : p ∈ B i := Finset.mem_inter.2 ⟨hp, hi⟩
    exact ⟨i, hIn ⟨p, hh⟩, hh⟩
  have hTne := hne
  obtain ⟨p, hp⟩ := hTne
  obtain ⟨i, hi, _⟩ := hLoc hp
  let hI : I.Nonempty := ⟨i, hi⟩
  let a := I.min' hI
  let b := I.max' hI
  have ha : a ∈ I := Finset.min'_mem I hI
  have hb : b ∈ I := Finset.max'_mem I hI
  have hlo {i : Fin (m + 1)} (hi : i ∈ I) : a ≤ i := Finset.min'_le I i hi
  have hhi {i : Fin (m + 1)} (hi : i ∈ I) : i ≤ b := Finset.le_max' I i hi
  rcases eq_or_lt_of_le (hlo hb) with he | hlt
  · have hs : T ⊆ Q a := by
      intro x hx
      obtain ⟨j, hj, hmem⟩ := hLoc hx
      have heq : j = a := le_antisymm ((hhi hj).trans he.ge) (hlo hj)
      subst j
      exact (Finset.mem_inter.1 hmem).2
    exact q79 hQ hs hne hconv
  obtain ⟨p, hp⟩ := hProp ha
  obtain ⟨q, hq⟩ := hProp hb
  obtain ⟨hpT, hpQ⟩ := Finset.mem_inter.1 hp
  obtain ⟨hqT, hqQ⟩ := Finset.mem_inter.1 hq
  have hA : q26 false (B a) := by
    intro x y z hx hy hz hxy hyz
    obtain ⟨hxT, hxQ⟩ := Finset.mem_inter.1 hx
    obtain ⟨hyT, hyQ⟩ := Finset.mem_inter.1 hy
    obtain ⟨hzT, hzQ⟩ := Finset.mem_inter.1 hz
    change q1 x y z < 0
    by_contra! h
    have hpos := lt_of_le_of_ne h (hQ.nonzero a hxQ hyQ hzQ hxy hyz).symm
    exact q49 hconv hxT hyT hqT hxT hzT hxy (q74 hQ hlt hyQ hqQ)
      hxy hyz (q78 hQ hlt hxQ hyQ hqQ hxy) hpos
  have hB : q26 true (B b) := by
    intro x y z hx hy hz hxy hyz
    obtain ⟨hxT, hxQ⟩ := Finset.mem_inter.1 hx
    obtain ⟨hyT, hyQ⟩ := Finset.mem_inter.1 hy
    obtain ⟨hzT, hzQ⟩ := Finset.mem_inter.1 hz
    change 0 < q1 x y z
    by_contra! h
    have hneg := lt_of_le_of_ne h (hQ.nonzero b hxQ hyQ hzQ hxy hyz)
    exact q49 hconv hxT hyT hzT hpT hzT hxy hyz (q74 hQ hlt hpQ hyQ)
      hyz hneg (q77 hQ hlt hpQ hyQ hzQ hyz)
  have hab {i : Fin (m + 1)} (hai : a < i) (hib : i < b) : (B i).card ≤ 1 := by
    refine Finset.card_le_one_iff.2 fun {x y} hx hy => ?_
    obtain ⟨hxT, hxQ⟩ := Finset.mem_inter.1 hx
    obtain ⟨hyT, hyQ⟩ := Finset.mem_inter.1 hy
    by_contra hne'
    have hneq : x.1 ≠ y.1 := fun he => hne' (hQ.inj i hxQ hyQ he)
    have hbad {x y : q0} (hxT : x ∈ T) (hyT : y ∈ T) (hxQ : x ∈ Q i) (hyQ : y ∈ Q i)
        (hxy : x.1 < y.1) : False :=
      q49 hconv hpT hxT hqT hpT hyT (q74 hQ hai hpQ hxQ)
        (q74 hQ hib hxQ hqQ) (q74 hQ hai hpQ hxQ) hxy
        (q76 hQ hai hib hpQ hxQ hqQ) (q77 hQ hai hpQ hxQ hyQ hxy)
    exact (lt_or_gt_of_ne hneq).elim (hbad hxT hyT hxQ hyQ) (hbad hyT hxT hyQ hxQ)
  let M := Finset.Ioo a b
  have hsub : T ⊆ (B a ∪ B b) ∪ M.biUnion B := by
    intro x hx
    obtain ⟨i, hi, hBi⟩ := hLoc hx
    rcases eq_or_lt_of_le (hlo hi) with rfl | hai
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hBi)
    rcases eq_or_lt_of_le (hhi hi) with rfl | hib
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hBi)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_Ioo.2 ⟨hai, hib⟩, hBi⟩)
  have hmid : (M.biUnion B).card ≤ M.card := by
    have h := Finset.card_biUnion_le_card_mul M B 1 (fun i hi =>
      hab (Finset.mem_Ioo.1 hi).1 (Finset.mem_Ioo.1 hi).2)
    simpa using h
  have hM : M.card = b.val - a.val - 1 := Fin.card_Ioo a b
  have hAc : (B a).card ≤ a.val + 1 := hQ.chain a false (B a) Finset.inter_subset_right hA
  have hBc : (B b).card ≤ m - b.val + 1 := hQ.chain b true (B b) Finset.inter_subset_right hB
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hh := Finset.card_union_le (B a) (B b)
  have hbval := b.isLt
  have habval : a.val < b.val := hlt
  omega

private lemma q86 {S : Finset q0}
    (hex : Set.InjOn Prod.fst (S : Set q0))
    (hdet : ∀ ⦃a b c⦄, a ∈ S → b ∈ S → c ∈ S → a.1 < b.1 → b.1 < c.1 → q1 a b c ≠ 0)
    {a b c : q0} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ¬ Collinear ℝ ({a, b, c} : Set q0) := by
  have habx : a.1 ≠ b.1 := fun h => hab (hex ha hb h)
  have hacx : a.1 ≠ c.1 := fun h => hac (hex ha hc h)
  have hbcx : b.1 ≠ c.1 := fun h => hbc (hex hb hc h)
  intro h
  have hbad {x y z : q0} (hx : x ∈ ({a, b, c} : Set q0))
      (hy : y ∈ ({a, b, c} : Set q0)) (hz : z ∈ ({a, b, c} : Set q0))
      (hxy : x.1 < y.1) (hyz : y.1 < z.1) : False := by
    have hsub : ({a, b, c} : Set q0) ⊆ (S : Set q0) := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    exact (hdet (hsub hx) (hsub hy) (hsub hz) hxy hyz) (q51 h hx hy hz)
  rcases lt_or_gt_of_ne habx with h1 | h1
  · rcases lt_or_gt_of_ne hbcx with h2 | h2
    · exact hbad (by simp) (by simp) (by simp) h1 h2
    rcases lt_or_gt_of_ne hacx with h3 | h3
    · exact hbad (by simp) (by simp) (by simp) h3 h2
    · exact hbad (by simp) (by simp) (by simp) h3 h1
  · rcases lt_or_gt_of_ne hacx with h3 | h3
    · exact hbad (by simp) (by simp) (by simp) h1 h3
    rcases lt_or_gt_of_ne hbcx with h2 | h2
    · exact hbad (by simp) (by simp) (by simp) h2 h3
    · exact hbad (by simp) (by simp) (by simp) h2 h1

private noncomputable def q87 : ℝ² ≃ₗ[ℝ] q0 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.piFinTwo ℝ (fun _ => ℝ))

theorem q88 (m : ℕ) :
    ∃ X : Finset ℝ², X.card = 2 ^ m ∧ NonTrilinear (X : Set ℝ²) ∧
      ∀ Y ⊆ X, ConvexIndep (Y : Set ℝ²) → Y.card ≤ m + 1 := by
  classical
  obtain ⟨Q, hQ⟩ := q73 m
  let S := q80 Q
  let e := q87
  let X := S.image e.symm
  have hXcard : X.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ e.symm.injective, q82 hQ]
  have hInv {x : ℝ²} (hx : x ∈ X) : e x ∈ S := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    simpa using hp
  refine ⟨X, hXcard, ?_, ?_⟩
  · intro a ha b hb c hc hab hbc hac
    have htri := q86 (q83 hQ)
      (fun {x y z} hx hy hz hxy hyz => q84 hQ hx hy hz hxy hyz)
      (hInv ha) (hInv hb) (hInv hc)
      (fun he => hab (e.injective he)) (fun he => hac (e.injective he)) (fun he => hbc (e.injective he))
    apply affineIndependent_iff_not_collinear_set.1
    apply AffineIndependent.of_comp e.toAffineMap
    have hvec : (e : ℝ² → q0) ∘ ![a, b, c] = ![e a, e b, e c] := by
      funext i
      fin_cases i <;> rfl
    change AffineIndependent ℝ ((e : ℝ² → q0) ∘ ![a, b, c])
    rw [hvec]
    exact affineIndependent_iff_not_collinear_set.2 htri
  · intro Y hY hc
    let T := Y.image e
    have hT : T ⊆ S := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact hInv (hY hq)
    have hTc : ConvexIndependent ℝ ((↑) : ↥(T : Set q0) → q0) := by
      rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
      intro p hp hpHull
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      apply hc q hq
      have himage : e.symm '' ((T : Set q0) \ {e q}) ⊆ (Y : Set ℝ²) \ {q} := by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu.1
        refine ⟨by simpa using hv, ?_⟩
        simpa using show e v ≠ e q from hu.2
      apply convexHull_mono himage
      change q ∈ convexHull ℝ (e.symm.toLinearMap '' ((T : Set q0) \ {e q}))
      rw [← e.symm.toLinearMap.image_convexHull]
      exact ⟨e q, hpHull, e.symm_apply_apply q⟩
    have h := q85 hQ hT hTc
    change (Y.image e).card ≤ _ at h
    rwa [Finset.card_image_of_injective _ e.injective] at h


theorem q89 {n : ℕ} (hn : 3 ≤ n) (hne : (Erdos107.cardSet n).Nonempty) :
    2 ^ (n - 2) + 1 ≤ Erdos107.f n := by
  have hf : Erdos107.f n ∈ Erdos107.cardSet n := Nat.sInf_mem hne
  by_contra! h
  obtain ⟨X, hXcard, hX, hXconv⟩ := q88 (n - 2)
  have hsmall : Erdos107.f n ≤ X.card := by omega
  obtain ⟨X', hSub, hCard⟩ := Finset.exists_subset_card_eq hsmall
  have hX' : NonTrilinear (X' : Set ℝ²) := Set.Triplewise.mono hSub hX
  obtain ⟨Y, hYn, hY, hconv⟩ := hf X' hCard hX'
  have hYS : Y ⊆ X := fun _ hy => hSub (hY hy)
  have hh := hXconv Y hYS hconv
  omega

end ErdosSzekeresLower

theorem OMA.solution : type_of% @Erdos107.variants.ersz_bounds := by
  intro n hn
  have h := ErdosSzekeresUpper.q25 n hn
  exact ⟨ErdosSzekeresLower.q89 hn ⟨_, h⟩, Nat.sInf_le h⟩