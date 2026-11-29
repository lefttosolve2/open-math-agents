import OMAStatements.S_oeis_a344191
import Mathlib

/-!
# OEIS A344191: Linear intervals in Pallo's comb poset

This file proves the exact formula
`(n + 2) * (linearIntervals n).ncard = catalan n * (n ^ 2 + 2)`
for the number of linear intervals (including singletons) in Pallo's comb poset on
binary trees with `n` internal nodes.

## Proof outline
1. Decompose each binary tree `s` into its right-spine list `toSpine s` of left subtrees.
   Right-arm rotations correspond to replacing one internal node `.node () x y` in the spine
   with the two adjacent entries `x, y`, preserving `numNodes` and increasing `rightSpineLen` by `1`.
2. Show that `Below` distributes cleanly across spine concatenation (`below_ofSpine_append_iff`),
   and cancels on the left and right (`below_ofSpine_append_left`, `below_ofSpine_append_right`).
3. Deduce that a linear interval starting at `ofSpine (xs ++ ys)` splits exclusively in either
   `xs` or `ys`, so the set of upper endpoints `linearSet s` satisfies
   `ncard (linearSet (ofSpine (xs ++ ys))) + 1 = ncard (linearSet (ofSpine xs)) + ncard (linearSet (ofSpine ys))`.
4. By structural induction on singletons and spine lists,
   `(linearSet s).ncard = 1 + (s.numNodes - rightSpineLen s)`.
5. Sum over the finite set `trees n` of binary trees with `n` nodes, proving
   `(trees n).card = catalan n` and
   `∑ s ∈ trees n, rightSpineLen s = catalan (n + 1) - catalan n`,
   then apply `(n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n`.
-/

namespace OMA.A344191Proof

open OMA.S_oeis_a344191

private def rightSpineLen : BinaryTree Unit → ℕ
  | .nil => 0
  | .node () _ r => 1 + rightSpineLen r

private def toSpine : BinaryTree Unit → List (BinaryTree Unit)
  | .nil => []
  | .node () l r => l :: toSpine r

private def ofSpine : List (BinaryTree Unit) → BinaryTree Unit
  | [] => .nil
  | l :: rs => .node () l (ofSpine rs)

private lemma toSpine_ofSpine (xs : List (BinaryTree Unit)) : toSpine (ofSpine xs) = xs := by
  induction xs with
  | nil => rfl
  | cons l rs ih => simp [ofSpine, toSpine, ih]

private lemma ofSpine_toSpine (t : BinaryTree Unit) : ofSpine (toSpine t) = t := by
  induction t with
  | nil => rfl
  | node u l r _ ihr =>
    cases u
    simp [toSpine, ofSpine, ihr]

private lemma toSpine_injective : Function.Injective toSpine :=
  Function.LeftInverse.injective ofSpine_toSpine

private lemma ofSpine_injective : Function.Injective ofSpine :=
  Function.LeftInverse.injective toSpine_ofSpine

private lemma toSpine_length (t : BinaryTree Unit) : (toSpine t).length = rightSpineLen t := by
  induction t with
  | nil => rfl
  | node u l r _ ihr =>
    cases u
    simp [toSpine, rightSpineLen, ihr]
    omega

private lemma rightSpineLen_ofSpine (xs : List (BinaryTree Unit)) :
    rightSpineLen (ofSpine xs) = xs.length := by
  rw [← toSpine_length, toSpine_ofSpine]

private lemma numNodes_ofSpine_append (xs ys : List (BinaryTree Unit)) :
    (ofSpine (xs ++ ys)).numNodes = (ofSpine xs).numNodes + (ofSpine ys).numNodes := by
  induction xs with
  | nil => simp [ofSpine, BinaryTree.numNodes]
  | cons a xs ih =>
    simp [ofSpine, BinaryTree.numNodes, ih]
    omega

private lemma numNodes_ofSpine_eq_zero_iff (xs : List (BinaryTree Unit)) :
    (ofSpine xs).numNodes = 0 ↔ xs = [] := by
  cases xs with
  | nil => simp [ofSpine, BinaryTree.numNodes]
  | cons a xs =>
    simp [ofSpine, BinaryTree.numNodes]

private lemma sum_numNodes_toSpine (t : BinaryTree Unit) :
    ((toSpine t).map BinaryTree.numNodes).sum + rightSpineLen t = t.numNodes := by
  induction t with
  | nil => simp [toSpine, rightSpineLen, BinaryTree.numNodes]
  | node u l r _ ihr =>
    cases u
    simp [toSpine, rightSpineLen, BinaryTree.numNodes]
    omega

private lemma rightSpineLen_le_numNodes (t : BinaryTree Unit) :
    rightSpineLen t ≤ t.numNodes := by
  have h := sum_numNodes_toSpine t
  omega

private lemma rightArmRotation_numNodes_eq {s t : BinaryTree Unit}
    (h : RightArmRotation s t) : s.numNodes = t.numNodes := by
  induction h with
  | root x y z =>
    simp [BinaryTree.numNodes]
    omega
  | right left _ ih =>
    simp [BinaryTree.numNodes, ih]

private lemma below_numNodes_eq {s t : BinaryTree Unit} (h : Below s t) :
    s.numNodes = t.numNodes := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (rightArmRotation_numNodes_eq hstep)

private lemma rightArmRotation_rightSpineLen_eq {s t : BinaryTree Unit}
    (h : RightArmRotation s t) : rightSpineLen t = rightSpineLen s + 1 := by
  induction h with
  | root x y z =>
    simp [rightSpineLen]
    omega
  | right left _ ih =>
    simp [rightSpineLen, ih]
    omega

private lemma below_rightSpineLen_le {s t : BinaryTree Unit} (h : Below s t) :
    rightSpineLen s ≤ rightSpineLen t := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    rw [rightArmRotation_rightSpineLen_eq hstep]
    omega

private lemma below_eq_of_rightSpineLen_eq {s t : BinaryTree Unit}
    (h : Below s t) (hlen : rightSpineLen s = rightSpineLen t) : s = t := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact heq
  | inr hstep =>
    rcases hstep with ⟨u, hrot, hbelow⟩
    have h1 := rightArmRotation_rightSpineLen_eq hrot
    have h2 := below_rightSpineLen_le hbelow
    omega

private lemma below_antisymm {s t : BinaryTree Unit} (h1 : Below s t) (h2 : Below t s) :
    s = t :=
  below_eq_of_rightSpineLen_eq h1
    (le_antisymm (below_rightSpineLen_le h1) (below_rightSpineLen_le h2))

private lemma rightArmRotation_iff (s t : BinaryTree Unit) :
    RightArmRotation s t ↔
      ∃ (pre post : List (BinaryTree Unit)) (x y : BinaryTree Unit),
        toSpine s = pre ++ (.node () x y) :: post ∧
        toSpine t = pre ++ x :: y :: post := by
  constructor
  · intro h
    induction h with
    | root x y z =>
      exact ⟨[], toSpine z, x, y, rfl, rfl⟩
    | right left _ ih =>
      rcases ih with ⟨pre, post, x, y, hs, ht⟩
      exact ⟨left :: pre, post, x, y, by simp [toSpine, hs], by simp [toSpine, ht]⟩
  · rintro ⟨pre, post, x, y, hs, ht⟩
    have hrot : RightArmRotation (ofSpine (pre ++ (.node () x y) :: post))
        (ofSpine (pre ++ x :: y :: post)) := by
      clear hs ht
      induction pre with
      | nil =>
        simpa [ofSpine] using RightArmRotation.root x y (ofSpine post)
      | cons a pre ih =>
        exact RightArmRotation.right a ih
    rwa [← hs, ← ht, ofSpine_toSpine, ofSpine_toSpine] at hrot

private lemma rightArmRotation_ofSpine_append_left {xs xs' : List (BinaryTree Unit)}
    (ys : List (BinaryTree Unit)) (h : RightArmRotation (ofSpine xs) (ofSpine xs')) :
    RightArmRotation (ofSpine (xs ++ ys)) (ofSpine (xs' ++ ys)) := by
  rw [rightArmRotation_iff] at h ⊢
  rcases h with ⟨pre, post, x, y, hs, ht⟩
  rw [toSpine_ofSpine] at hs ht
  refine ⟨pre, post ++ ys, x, y, ?_, ?_⟩
  · rw [toSpine_ofSpine, hs]
    simp [List.append_assoc]
  · rw [toSpine_ofSpine, ht]
    simp [List.append_assoc]

private lemma rightArmRotation_ofSpine_append_right (xs : List (BinaryTree Unit))
    {ys ys' : List (BinaryTree Unit)} (h : RightArmRotation (ofSpine ys) (ofSpine ys')) :
    RightArmRotation (ofSpine (xs ++ ys)) (ofSpine (xs ++ ys')) := by
  rw [rightArmRotation_iff] at h ⊢
  rcases h with ⟨pre, post, x, y, hs, ht⟩
  rw [toSpine_ofSpine] at hs ht
  refine ⟨xs ++ pre, post, x, y, ?_, ?_⟩
  · rw [toSpine_ofSpine, hs]
    simp [List.append_assoc]
  · rw [toSpine_ofSpine, ht]
    simp [List.append_assoc]

private lemma below_ofSpine_append_of_left {xs xs' : List (BinaryTree Unit)}
    (ys : List (BinaryTree Unit)) (h : Below (ofSpine xs) (ofSpine xs')) :
    Below (ofSpine (xs ++ ys)) (ofSpine (xs' ++ ys)) := by
  have hgen : ∀ u, Below (ofSpine xs) u →
      Below (ofSpine (xs ++ ys)) (ofSpine (toSpine u ++ ys)) := by
    intro u hu
    induction hu with
    | refl =>
      rw [toSpine_ofSpine]
      exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      have hstep' : RightArmRotation (ofSpine (toSpine b)) (ofSpine (toSpine c)) := by
        rwa [ofSpine_toSpine, ofSpine_toSpine]
      exact rightArmRotation_ofSpine_append_left ys hstep'
  simpa [toSpine_ofSpine] using hgen (ofSpine xs') h

private lemma below_ofSpine_append_of_right (xs : List (BinaryTree Unit))
    {ys ys' : List (BinaryTree Unit)} (h : Below (ofSpine ys) (ofSpine ys')) :
    Below (ofSpine (xs ++ ys)) (ofSpine (xs ++ ys')) := by
  have hgen : ∀ u, Below (ofSpine ys) u →
      Below (ofSpine (xs ++ ys)) (ofSpine (xs ++ toSpine u)) := by
    intro u hu
    induction hu with
    | refl =>
      rw [toSpine_ofSpine]
      exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      refine Relation.ReflTransGen.tail ih ?_
      have hstep' : RightArmRotation (ofSpine (toSpine b)) (ofSpine (toSpine c)) := by
        rwa [ofSpine_toSpine, ofSpine_toSpine]
      exact rightArmRotation_ofSpine_append_right xs hstep'
  simpa [toSpine_ofSpine] using hgen (ofSpine ys') h

private lemma below_ofSpine_append {xs xs' ys ys' : List (BinaryTree Unit)}
    (hx : Below (ofSpine xs) (ofSpine xs')) (hy : Below (ofSpine ys) (ofSpine ys')) :
    Below (ofSpine (xs ++ ys)) (ofSpine (xs' ++ ys')) :=
  Relation.ReflTransGen.trans (below_ofSpine_append_of_left ys hx)
    (below_ofSpine_append_of_right xs' hy)

private lemma rightArmRotation_ofSpine_append_cases {xs ys zs : List (BinaryTree Unit)}
    (h : RightArmRotation (ofSpine (xs ++ ys)) (ofSpine zs)) :
    (∃ xs', RightArmRotation (ofSpine xs) (ofSpine xs') ∧ zs = xs' ++ ys) ∨
    (∃ ys', RightArmRotation (ofSpine ys) (ofSpine ys') ∧ zs = xs ++ ys') := by
  rw [rightArmRotation_iff] at h
  rcases h with ⟨pre, post, x, y, hs, ht⟩
  rw [toSpine_ofSpine] at hs ht
  rw [List.append_eq_append_iff] at hs
  rcases hs with ⟨mid, hpre, hys⟩ | ⟨mid, hxs, hmid⟩
  · right
    refine ⟨mid ++ x :: y :: post, ?_, ?_⟩
    · rw [rightArmRotation_iff]
      exact ⟨mid, post, x, y, by rw [toSpine_ofSpine, hys], by rw [toSpine_ofSpine]⟩
    · rw [ht, hpre]
      simp [List.append_assoc]
  · cases mid with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hxs hmid
      right
      refine ⟨x :: y :: post, ?_, ?_⟩
      · rw [rightArmRotation_iff]
        exact ⟨[], post, x, y, by simp [toSpine_ofSpine, hmid], by simp [toSpine_ofSpine]⟩
      · rw [ht, hxs]
    | cons a mid' =>
      simp only [List.cons_append, List.cons.injEq] at hmid
      rcases hmid with ⟨rfl, rfl⟩
      left
      refine ⟨pre ++ x :: y :: mid', ?_, ?_⟩
      · rw [rightArmRotation_iff]
        exact ⟨pre, mid', x, y, by rw [toSpine_ofSpine, hxs], by rw [toSpine_ofSpine]⟩
      · rw [ht]
        simp [List.append_assoc]

private lemma below_ofSpine_append_iff (xs ys zs : List (BinaryTree Unit)) :
    Below (ofSpine (xs ++ ys)) (ofSpine zs) ↔
      ∃ xs' ys', Below (ofSpine xs) (ofSpine xs') ∧ Below (ofSpine ys) (ofSpine ys') ∧
        zs = xs' ++ ys' := by
  constructor
  · intro h
    have hgen : ∀ t, Below (ofSpine (xs ++ ys)) t →
        ∃ xs' ys', Below (ofSpine xs) (ofSpine xs') ∧ Below (ofSpine ys) (ofSpine ys') ∧
          toSpine t = xs' ++ ys' := by
      intro t ht
      induction ht with
      | refl =>
        exact ⟨xs, ys, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, toSpine_ofSpine _⟩
      | @tail b c _ hstep ih =>
        rcases ih with ⟨xs', ys', hx, hy, hu⟩
        have hstep' : RightArmRotation (ofSpine (xs' ++ ys')) (ofSpine (toSpine c)) := by
          rwa [← hu, ofSpine_toSpine, ofSpine_toSpine]
        rcases rightArmRotation_ofSpine_append_cases hstep' with
          ⟨xs'', hrot, hz⟩ | ⟨ys'', hrot, hz⟩
        · exact ⟨xs'', ys', Relation.ReflTransGen.tail hx hrot, hy, hz⟩
        · exact ⟨xs', ys'', hx, Relation.ReflTransGen.tail hy hrot, hz⟩
    simpa [toSpine_ofSpine] using hgen (ofSpine zs) h
  · rintro ⟨xs', ys', hx, hy, rfl⟩
    exact below_ofSpine_append hx hy

private lemma below_ofSpine_append_eq_self_right {xs rest : List (BinaryTree Unit)}
    (h : Below (ofSpine xs) (ofSpine (xs ++ rest))) : rest = [] := by
  have hnum := below_numNodes_eq h
  rw [numNodes_ofSpine_append] at hnum
  have hzero : (ofSpine rest).numNodes = 0 := by omega
  exact (numNodes_ofSpine_eq_zero_iff rest).mp hzero

private lemma below_ofSpine_append_eq_self_left {rest ys : List (BinaryTree Unit)}
    (h : Below (ofSpine ys) (ofSpine (rest ++ ys))) : rest = [] := by
  have hnum := below_numNodes_eq h
  rw [numNodes_ofSpine_append] at hnum
  have hzero : (ofSpine rest).numNodes = 0 := by omega
  exact (numNodes_ofSpine_eq_zero_iff rest).mp hzero

private lemma append_eq_of_below_left {xs xs' a b : List (BinaryTree Unit)}
    (hx : Below (ofSpine xs) (ofSpine xs')) (heq : xs ++ b = xs' ++ a) :
    xs' = xs ∧ a = b := by
  have hlen : xs.length ≤ xs'.length := by
    simpa [rightSpineLen_ofSpine] using below_rightSpineLen_le hx
  rw [List.append_eq_append_iff] at heq
  rcases heq with ⟨rest, hxs', ha⟩ | ⟨rest, hxs, hb⟩
  · have hr : rest = [] := below_ofSpine_append_eq_self_right (by rwa [← hxs'])
    subst hr
    simp only [List.append_nil, List.nil_append] at hxs' ha
    exact ⟨hxs', ha.symm⟩
  · have hr : rest = [] := by
      have h := congrArg List.length hxs
      simp at h
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hr
    simp only [List.append_nil, List.nil_append] at hxs hb
    exact ⟨hxs.symm, hb⟩

private lemma append_eq_of_below_right {ys ys' a b : List (BinaryTree Unit)}
    (hy : Below (ofSpine ys) (ofSpine ys')) (heq : b ++ ys = a ++ ys') :
    ys' = ys ∧ a = b := by
  have hlen : ys.length ≤ ys'.length := by
    simpa [rightSpineLen_ofSpine] using below_rightSpineLen_le hy
  rw [List.append_eq_append_iff] at heq
  rcases heq with ⟨rest, ha, hys⟩ | ⟨rest, hb, hys'⟩
  · have hr : rest = [] := by
      have h := congrArg List.length hys
      simp at h
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hr
    simp only [List.append_nil, List.nil_append] at ha hys
    exact ⟨hys.symm, ha⟩
  · have hr : rest = [] := below_ofSpine_append_eq_self_left (by rwa [← hys'])
    subst hr
    simp only [List.append_nil, List.nil_append] at hb hys'
    exact ⟨hys', hb.symm⟩

private lemma below_ofSpine_append_left (xs a b : List (BinaryTree Unit)) :
    Below (ofSpine (xs ++ a)) (ofSpine (xs ++ b)) ↔ Below (ofSpine a) (ofSpine b) := by
  constructor
  · intro h
    rw [below_ofSpine_append_iff] at h
    rcases h with ⟨xs', a', hx, ha, heq⟩
    rcases append_eq_of_below_left hx heq with ⟨_, rfl⟩
    exact ha
  · intro h
    exact below_ofSpine_append_of_right xs h

private lemma below_ofSpine_append_right (a b ys : List (BinaryTree Unit)) :
    Below (ofSpine (a ++ ys)) (ofSpine (b ++ ys)) ↔ Below (ofSpine a) (ofSpine b) := by
  constructor
  · intro h
    rw [below_ofSpine_append_iff] at h
    rcases h with ⟨a', ys', ha, hy, heq⟩
    rcases append_eq_of_below_right hy heq with ⟨_, rfl⟩
    exact ha
  · intro h
    exact below_ofSpine_append_of_left ys h

private lemma rightArmRotation_append_ne {xs xs₁ ys ys₁ : List (BinaryTree Unit)}
    (hx : RightArmRotation (ofSpine xs) (ofSpine xs₁))
    (_hy : RightArmRotation (ofSpine ys) (ofSpine ys₁)) :
    xs₁ ++ ys ≠ xs ++ ys₁ := by
  intro heq
  rw [rightArmRotation_iff] at hx
  rcases hx with ⟨pre, post, x, y, hxs, hxs₁⟩
  rw [toSpine_ofSpine] at hxs hxs₁
  rw [hxs, hxs₁] at heq
  simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append,
    List.cons.injEq] at heq
  have hnum : x.numNodes = (BinaryTree.node () x y).numNodes := congrArg BinaryTree.numNodes heq.1
  simp [BinaryTree.numNodes] at hnum
  omega

private lemma isLinearInterval_ofSpine_append_iff (xs ys zs : List (BinaryTree Unit)) :
    IsLinearInterval (ofSpine (xs ++ ys)) (ofSpine zs) ↔
      (∃ xs', zs = xs' ++ ys ∧ IsLinearInterval (ofSpine xs) (ofSpine xs')) ∨
      (∃ ys', zs = xs ++ ys' ∧ IsLinearInterval (ofSpine ys) (ofSpine ys')) := by
  constructor
  · rintro ⟨hbelow, hlin⟩
    rw [below_ofSpine_append_iff] at hbelow
    rcases hbelow with ⟨xs', ys', hx, hy, rfl⟩
    by_cases hxeq : xs' = xs
    · right
      refine ⟨ys', by simp [hxeq], hy, ?_⟩
      intro u v hsu hut hsv hvt
      rw [← ofSpine_toSpine u] at hsu hut
      rw [← ofSpine_toSpine v] at hsv hvt
      have hcomp := hlin (ofSpine (xs ++ toSpine u)) (ofSpine (xs ++ toSpine v))
        (below_ofSpine_append_of_right xs hsu)
        (by rw [hxeq]; exact below_ofSpine_append_of_right xs hut)
        (below_ofSpine_append_of_right xs hsv)
        (by rw [hxeq]; exact below_ofSpine_append_of_right xs hvt)
      rcases hcomp with huv | hvu
      · left
        rw [below_ofSpine_append_left, ofSpine_toSpine, ofSpine_toSpine] at huv
        exact huv
      · right
        rw [below_ofSpine_append_left, ofSpine_toSpine, ofSpine_toSpine] at hvu
        exact hvu
    · by_cases hyeq : ys' = ys
      · left
        refine ⟨xs', by simp [hyeq], hx, ?_⟩
        intro u v hsu hut hsv hvt
        rw [← ofSpine_toSpine u] at hsu hut
        rw [← ofSpine_toSpine v] at hsv hvt
        have hcomp := hlin (ofSpine (toSpine u ++ ys)) (ofSpine (toSpine v ++ ys))
          (below_ofSpine_append_of_left ys hsu)
          (by rw [hyeq]; exact below_ofSpine_append_of_left ys hut)
          (below_ofSpine_append_of_left ys hsv)
          (by rw [hyeq]; exact below_ofSpine_append_of_left ys hvt)
        rcases hcomp with huv | hvu
        · left
          rw [below_ofSpine_append_right, ofSpine_toSpine, ofSpine_toSpine] at huv
          exact huv
        · right
          rw [below_ofSpine_append_right, ofSpine_toSpine, ofSpine_toSpine] at hvu
          exact hvu
      · exfalso
        have hxstep : ∃ xs₁, RightArmRotation (ofSpine xs) (ofSpine xs₁) ∧
            Below (ofSpine xs₁) (ofSpine xs') := by
          cases Relation.ReflTransGen.cases_head hx with
          | inl h => exact absurd (ofSpine_injective h).symm hxeq
          | inr h =>
            rcases h with ⟨u, hrot, hb⟩
            change Below u (ofSpine xs') at hb
            exact ⟨toSpine u, by simpa [ofSpine_toSpine] using hrot,
              by simpa [ofSpine_toSpine] using hb⟩
        have hystep : ∃ ys₁, RightArmRotation (ofSpine ys) (ofSpine ys₁) ∧
            Below (ofSpine ys₁) (ofSpine ys') := by
          cases Relation.ReflTransGen.cases_head hy with
          | inl h => exact absurd (ofSpine_injective h).symm hyeq
          | inr h =>
            rcases h with ⟨u, hrot, hb⟩
            change Below u (ofSpine ys') at hb
            exact ⟨toSpine u, by simpa [ofSpine_toSpine] using hrot,
              by simpa [ofSpine_toSpine] using hb⟩
        rcases hxstep with ⟨xs₁, hxrot, hxb⟩
        rcases hystep with ⟨ys₁, hyrot, hyb⟩
        have hu1 : RightArmRotation (ofSpine (xs ++ ys)) (ofSpine (xs₁ ++ ys)) :=
          rightArmRotation_ofSpine_append_left ys hxrot
        have hv1 : RightArmRotation (ofSpine (xs ++ ys)) (ofSpine (xs ++ ys₁)) :=
          rightArmRotation_ofSpine_append_right xs hyrot
        have hcomp := hlin (ofSpine (xs₁ ++ ys)) (ofSpine (xs ++ ys₁))
          (Relation.ReflTransGen.single hu1)
          (below_ofSpine_append hxb hy)
          (Relation.ReflTransGen.single hv1)
          (below_ofSpine_append hx hyb)
        have hlen : rightSpineLen (ofSpine (xs₁ ++ ys)) = rightSpineLen (ofSpine (xs ++ ys₁)) := by
          rw [rightArmRotation_rightSpineLen_eq hu1, rightArmRotation_rightSpineLen_eq hv1]
        have heq : ofSpine (xs₁ ++ ys) = ofSpine (xs ++ ys₁) := by
          rcases hcomp with huv | hvu
          · exact below_eq_of_rightSpineLen_eq huv hlen
          · exact (below_eq_of_rightSpineLen_eq hvu hlen.symm).symm
        exact rightArmRotation_append_ne hxrot hyrot (ofSpine_injective heq)
  · rintro (⟨xs', rfl, hx, hlin⟩ | ⟨ys', rfl, hy, hlin⟩)
    · refine ⟨below_ofSpine_append_of_left ys hx, ?_⟩
      have hfactor : ∀ u, Below (ofSpine (xs ++ ys)) u → Below u (ofSpine (xs' ++ ys)) →
          ∃ u', toSpine u = u' ++ ys ∧ Below (ofSpine xs) (ofSpine u') ∧
            Below (ofSpine u') (ofSpine xs') := by
        intro u hsu hut
        rw [← ofSpine_toSpine u] at hsu hut
        rw [below_ofSpine_append_iff] at hsu
        rcases hsu with ⟨u₁, v₁, hu₁, hv₁, hu_eq⟩
        rw [hu_eq, below_ofSpine_append_iff] at hut
        rcases hut with ⟨u₂, v₂, hu₂, hv₂, hxs'_eq⟩
        have hv_total : Below (ofSpine ys) (ofSpine v₂) := Relation.ReflTransGen.trans hv₁ hv₂
        rcases append_eq_of_below_right hv_total hxs'_eq with ⟨hv2_eq, hu2_eq⟩
        rw [hv2_eq] at hv₂
        have hv1_eq : v₁ = ys := ofSpine_injective (below_antisymm hv₁ hv₂).symm
        rw [hv1_eq] at hu_eq
        rw [hu2_eq] at hu₂
        exact ⟨u₁, hu_eq, hu₁, hu₂⟩
      intro u v hsu hut hsv hvt
      rcases hfactor u hsu hut with ⟨u', hu', hxu, hux⟩
      rcases hfactor v hsv hvt with ⟨v', hv', hxv, hvx⟩
      rcases hlin (ofSpine u') (ofSpine v') hxu hux hxv hvx with huv | hvu
      · left
        rw [← ofSpine_toSpine u, ← ofSpine_toSpine v, hu', hv', below_ofSpine_append_right]
        exact huv
      · right
        rw [← ofSpine_toSpine u, ← ofSpine_toSpine v, hu', hv', below_ofSpine_append_right]
        exact hvu
    · refine ⟨below_ofSpine_append_of_right xs hy, ?_⟩
      have hfactor : ∀ u, Below (ofSpine (xs ++ ys)) u → Below u (ofSpine (xs ++ ys')) →
          ∃ u', toSpine u = xs ++ u' ∧ Below (ofSpine ys) (ofSpine u') ∧
            Below (ofSpine u') (ofSpine ys') := by
        intro u hsu hut
        rw [← ofSpine_toSpine u] at hsu hut
        rw [below_ofSpine_append_iff] at hsu
        rcases hsu with ⟨u₁, v₁, hu₁, hv₁, hu_eq⟩
        rw [hu_eq, below_ofSpine_append_iff] at hut
        rcases hut with ⟨u₂, v₂, hu₂, hv₂, hys'_eq⟩
        have hu_total : Below (ofSpine xs) (ofSpine u₂) := Relation.ReflTransGen.trans hu₁ hu₂
        rcases append_eq_of_below_left hu_total hys'_eq with ⟨hu2_eq, hv2_eq⟩
        rw [hu2_eq] at hu₂
        have hu1_eq : u₁ = xs := ofSpine_injective (below_antisymm hu₁ hu₂).symm
        rw [hu1_eq] at hu_eq
        rw [hv2_eq] at hv₂
        exact ⟨v₁, hu_eq, hv₁, hv₂⟩
      intro u v hsu hut hsv hvt
      rcases hfactor u hsu hut with ⟨u', hu', hyu, huy⟩
      rcases hfactor v hsv hvt with ⟨v', hv', hyv, hvy⟩
      rcases hlin (ofSpine u') (ofSpine v') hyu huy hyv hvy with huv | hvu
      · left
        rw [← ofSpine_toSpine u, ← ofSpine_toSpine v, hu', hv', below_ofSpine_append_left]
        exact huv
      · right
        rw [← ofSpine_toSpine u, ← ofSpine_toSpine v, hu', hv', below_ofSpine_append_left]
        exact hvu

private def linearSet (s : BinaryTree Unit) : Set (BinaryTree Unit) :=
  {t | IsLinearInterval s t}

private lemma self_mem_linearSet (s : BinaryTree Unit) : s ∈ linearSet s := by
  refine ⟨Relation.ReflTransGen.refl, ?_⟩
  intro u v hsu hus hsv hvs
  have hu : s = u := below_antisymm hsu hus
  have hv : s = v := below_antisymm hsv hvs
  subst hu; subst hv
  exact Or.inl Relation.ReflTransGen.refl

private lemma linearSet_ofSpine_append_finite_and_ncard (xs ys : List (BinaryTree Unit))
    (hx : (linearSet (ofSpine xs)).Finite) (hy : (linearSet (ofSpine ys)).Finite) :
    (linearSet (ofSpine (xs ++ ys))).Finite ∧
    (linearSet (ofSpine (xs ++ ys))).ncard + 1 =
      (linearSet (ofSpine xs)).ncard + (linearSet (ofSpine ys)).ncard := by
  let f : BinaryTree Unit → BinaryTree Unit := fun t => ofSpine (toSpine t ++ ys)
  let g : BinaryTree Unit → BinaryTree Unit := fun t => ofSpine (xs ++ toSpine t)
  have hf_inj : Function.Injective f := by
    intro a b h
    have := ofSpine_injective h
    exact toSpine_injective (List.append_cancel_right this)
  have hg_inj : Function.Injective g := by
    intro a b h
    have := ofSpine_injective h
    exact toSpine_injective (List.append_cancel_left this)
  have hunion : linearSet (ofSpine (xs ++ ys)) =
      (f '' linearSet (ofSpine xs)) ∪ (g '' linearSet (ofSpine ys)) := by
    ext t
    rw [← ofSpine_toSpine t]
    simp only [linearSet, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, f, g]
    rw [isLinearInterval_ofSpine_append_iff]
    constructor
    · rintro (⟨xs', h1, h2⟩ | ⟨ys', h1, h2⟩)
      · left
        exact ⟨ofSpine xs', h2, by rw [toSpine_ofSpine, ← h1]⟩
      · right
        exact ⟨ofSpine ys', h2, by rw [toSpine_ofSpine, ← h1]⟩
    · rintro (⟨a, ha, hfa⟩ | ⟨b, hb, hgb⟩)
      · left
        exact ⟨toSpine a, (ofSpine_injective hfa).symm, by simpa [ofSpine_toSpine] using ha⟩
      · right
        exact ⟨toSpine b, (ofSpine_injective hgb).symm, by simpa [ofSpine_toSpine] using hb⟩
  have hinter : (f '' linearSet (ofSpine xs)) ∩ (g '' linearSet (ofSpine ys)) =
      {ofSpine (xs ++ ys)} := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff, f, g]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, heq⟩⟩
      have hlist : xs ++ toSpine b = toSpine a ++ ys := ofSpine_injective heq
      have ha' : Below (ofSpine xs) (ofSpine (toSpine a)) := by
        simpa [ofSpine_toSpine] using ha.1
      rcases append_eq_of_below_left ha' hlist with ⟨ha_eq, _⟩
      rw [ha_eq]
    · rintro rfl
      exact ⟨⟨ofSpine xs, self_mem_linearSet _, by rw [toSpine_ofSpine]⟩,
        ⟨ofSpine ys, self_mem_linearSet _, by rw [toSpine_ofSpine]⟩⟩
  have hfin_f : (f '' linearSet (ofSpine xs)).Finite := hx.image f
  have hfin_g : (g '' linearSet (ofSpine ys)).Finite := hy.image g
  constructor
  · rw [hunion]
    exact hfin_f.union hfin_g
  · rw [hunion]
    have hcard := Set.ncard_union_add_ncard_inter (f '' linearSet (ofSpine xs))
      (g '' linearSet (ofSpine ys)) hfin_f hfin_g
    rw [hinter, Set.ncard_singleton, Set.ncard_image_of_injective _ hf_inj,
      Set.ncard_image_of_injective _ hg_inj] at hcard
    exact hcard

private lemma linearSet_singleton_finite_and_ncard (a : BinaryTree Unit) :
    (linearSet (ofSpine [a])).Finite ∧ (linearSet (ofSpine [a])).ncard = 1 + a.numNodes := by
  induction a with
  | nil =>
    have hset : linearSet (ofSpine [.nil]) = {ofSpine [.nil]} := by
      ext t
      simp only [linearSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        cases Relation.ReflTransGen.cases_head h.1 with
        | inl heq => exact heq.symm
        | inr hstep =>
          rcases hstep with ⟨u, hrot, _⟩
          rw [rightArmRotation_iff] at hrot
          rcases hrot with ⟨pre, post, x, y, hs, _⟩
          rw [toSpine_ofSpine] at hs
          cases pre with
          | nil => simp at hs
          | cons p pre' =>
            simp at hs
      · rintro rfl
        exact self_mem_linearSet _
    rw [hset]
    exact ⟨Set.finite_singleton _, by simp [BinaryTree.numNodes]⟩
  | node u x y ihx ihy =>
    cases u
    have hrot0 : RightArmRotation (ofSpine [.node () x y]) (ofSpine [x, y]) := by
      simpa [ofSpine] using RightArmRotation.root x y .nil
    have hunique : ∀ v, RightArmRotation (ofSpine [.node () x y]) v → v = ofSpine [x, y] := by
      intro v hrot
      rw [rightArmRotation_iff] at hrot
      rcases hrot with ⟨pre, post, x', y', hs, ht⟩
      rw [toSpine_ofSpine] at hs
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, BinaryTree.node.injEq] at hs
        rcases hs with ⟨⟨_, rfl, rfl⟩, rfl⟩
        apply toSpine_injective
        rw [ht, toSpine_ofSpine]
        rfl
      | cons p pre' =>
        simp at hs
    have hset : linearSet (ofSpine [.node () x y]) =
        insert (ofSpine [.node () x y]) (linearSet (ofSpine [x, y])) := by
      ext t
      simp only [linearSet, Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨hbelow, hlin⟩
        cases Relation.ReflTransGen.cases_head hbelow with
        | inl heq => exact Or.inl heq.symm
        | inr hstep =>
          rcases hstep with ⟨v, hrot, hvt⟩
          rw [hunique v hrot] at hvt
          right
          refine ⟨hvt, ?_⟩
          intro u₁ u₂ hu₁ hu₁t hu₂ hu₂t
          exact hlin u₁ u₂
            (Relation.ReflTransGen.head hrot0 hu₁) hu₁t
            (Relation.ReflTransGen.head hrot0 hu₂) hu₂t
      · rintro (rfl | ⟨hbelow, hlin⟩)
        · exact self_mem_linearSet _
        · refine ⟨Relation.ReflTransGen.head hrot0 hbelow, ?_⟩
          intro u₁ u₂ hu₁ hu₁t hu₂ hu₂t
          cases Relation.ReflTransGen.cases_head hu₁ with
          | inl heq =>
            subst heq
            exact Or.inl hu₂
          | inr h1 =>
            rcases h1 with ⟨v₁, hr₁, hv₁⟩
            rw [hunique v₁ hr₁] at hv₁
            cases Relation.ReflTransGen.cases_head hu₂ with
            | inl heq =>
              subst heq
              exact Or.inr hu₁
            | inr h2 =>
              rcases h2 with ⟨v₂, hr₂, hv₂⟩
              rw [hunique v₂ hr₂] at hv₂
              exact hlin u₁ u₂ hv₁ hu₁t hv₂ hu₂t
    have hnotmem : ofSpine [.node () x y] ∉ linearSet (ofSpine [x, y]) := by
      intro hmem
      have hlen := below_rightSpineLen_le hmem.1
      simp [rightSpineLen_ofSpine] at hlen
    have hxy := linearSet_ofSpine_append_finite_and_ncard [x] [y] ihx.1 ihy.1
    change (linearSet (ofSpine [x, y])).Finite ∧
      (linearSet (ofSpine [x, y])).ncard + 1 =
        (linearSet (ofSpine [x])).ncard + (linearSet (ofSpine [y])).ncard at hxy
    rw [hset]
    constructor
    · exact hxy.1.insert _
    · rw [Set.ncard_insert_of_notMem hnotmem hxy.1]
      have hcard := hxy.2
      rw [ihx.2, ihy.2] at hcard
      simp [BinaryTree.numNodes]
      omega

private lemma linearSet_ofSpine_finite_and_ncard (xs : List (BinaryTree Unit)) :
    (linearSet (ofSpine xs)).Finite ∧
    (linearSet (ofSpine xs)).ncard = 1 + (xs.map BinaryTree.numNodes).sum := by
  induction xs with
  | nil =>
    have hset : linearSet (ofSpine []) = {.nil} := by
      ext t
      simp only [linearSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        cases Relation.ReflTransGen.cases_head h.1 with
        | inl heq => exact heq.symm
        | inr hstep =>
          rcases hstep with ⟨u, hrot, _⟩
          rw [rightArmRotation_iff] at hrot
          rcases hrot with ⟨pre, post, x, y, hs, _⟩
          rw [toSpine_ofSpine] at hs
          cases pre <;> simp at hs
      · rintro rfl
        exact self_mem_linearSet .nil
    rw [hset]
    exact ⟨Set.finite_singleton _, by simp⟩
  | cons a rs ih =>
    have ha := linearSet_singleton_finite_and_ncard a
    have happ := linearSet_ofSpine_append_finite_and_ncard [a] rs ha.1 ih.1
    change (linearSet (ofSpine (a :: rs))).Finite ∧
      (linearSet (ofSpine (a :: rs))).ncard + 1 =
        (linearSet (ofSpine [a])).ncard + (linearSet (ofSpine rs)).ncard at happ
    refine ⟨happ.1, ?_⟩
    have hcard := happ.2
    rw [ha.2, ih.2] at hcard
    simp
    omega

private lemma linearSet_finite_and_ncard (s : BinaryTree Unit) :
    (linearSet s).Finite ∧ (linearSet s).ncard = 1 + (s.numNodes - rightSpineLen s) := by
  have h := linearSet_ofSpine_finite_and_ncard (toSpine s)
  rw [ofSpine_toSpine] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have hsum := sum_numNodes_toSpine s
  omega

private noncomputable def trees : ℕ → Finset (BinaryTree Unit)
  | 0 => {.nil}
  | n + 1 =>
    open Classical in
    (Finset.range (n + 1)).attach.biUnion fun ⟨i, hi⟩ =>
      have : i < n + 1 := Finset.mem_range.mp hi
      have : n - i < n + 1 := by omega
      (trees i ×ˢ trees (n - i)).image fun p => .node () p.1 p.2

private lemma trees_zero : trees 0 = {.nil} := by
  rw [trees]

private lemma trees_succ (n : ℕ) :
    trees (n + 1) =
      open Classical in
      (Finset.range (n + 1)).biUnion fun i =>
        (trees i ×ˢ trees (n - i)).image fun p => .node () p.1 p.2 := by
  classical
  conv_lhs => rw [trees]
  ext t
  simp

private lemma mem_trees_iff (n : ℕ) (t : BinaryTree Unit) :
    t ∈ trees n ↔ t.numNodes = n := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    cases n with
    | zero =>
      rw [trees_zero, Finset.mem_singleton]
      cases t with
      | nil => simp [BinaryTree.numNodes]
      | node u l r => simp [BinaryTree.numNodes]
    | succ n =>
      classical
      rw [trees_succ]
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨i, hi, l, r, ⟨hl, hr⟩, rfl⟩
        rw [ih i (by omega) l] at hl
        rw [ih (n - i) (by omega) r] at hr
        simp [BinaryTree.numNodes, hl, hr]
        omega
      · intro hnum
        cases t with
        | nil => simp [BinaryTree.numNodes] at hnum
        | node u l r =>
          cases u
          simp [BinaryTree.numNodes] at hnum
          refine ⟨l.numNodes, by omega, l, r, ?_, rfl⟩
          exact ⟨(ih l.numNodes (by omega) l).mpr rfl,
            (ih (n - l.numNodes) (by omega) r).mpr (by omega)⟩

private lemma trees_succ_biUnion_sum {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : BinaryTree Unit → α) :
    ∑ t ∈ trees (n + 1), f t =
      ∑ i ∈ Finset.range (n + 1), ∑ l ∈ trees i, ∑ r ∈ trees (n - i), f (.node () l r) := by
  classical
  rw [trees_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image]
    · rw [Finset.sum_product]
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp at heq
      ext <;> tauto
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at ht₁ ht₂
    rcases ht₁ with ⟨l₁, r₁, ⟨hl₁, _⟩, rfl⟩
    rcases ht₂ with ⟨l₂, r₂, ⟨hl₂, _⟩, heq⟩
    simp at heq
    rcases heq with ⟨rfl, rfl⟩
    rw [mem_trees_iff] at hl₁ hl₂
    exact hij (hl₁.symm.trans hl₂)

private lemma catalan_succ_range (n : ℕ) :
    catalan (n + 1) = ∑ i ∈ Finset.range (n + 1), catalan i * catalan (n - i) := by
  rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j)]

private lemma trees_card (n : ℕ) : (trees n).card = catalan n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [trees_zero]; simp [catalan_zero]
    | succ n =>
      have hsum := trees_succ_biUnion_sum n (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
      rw [hsum, catalan_succ_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp [ih i (by omega), ih (n - i) (by omega)]

private lemma sum_rightSpineLen_trees (n : ℕ) :
    ∑ s ∈ trees n, rightSpineLen s + catalan n = catalan (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [trees_zero]
      simp [rightSpineLen, catalan_zero, catalan_one]
    | succ n =>
      rw [trees_succ_biUnion_sum]
      have hinner : ∀ i ∈ Finset.range (n + 1),
          ∑ l ∈ trees i, ∑ r ∈ trees (n - i), rightSpineLen (.node () l r) =
            catalan i * catalan (n - i + 1) := by
        intro i hi
        rw [Finset.mem_range] at hi
        have h1 : ∀ l ∈ trees i,
            ∑ r ∈ trees (n - i), rightSpineLen (.node () l r) = catalan (n - i + 1) := by
          intro l _
          simp only [rightSpineLen, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
            mul_one, trees_card]
          have := ih (n - i) (by omega)
          omega
        rw [Finset.sum_congr rfl h1]
        simp [trees_card]
      rw [Finset.sum_congr rfl hinner]
      have hcat := catalan_succ_range (n + 1)
      rw [Finset.sum_range_succ] at hcat
      simp only [Nat.sub_self, catalan_zero, mul_one] at hcat
      have hshift : ∑ i ∈ Finset.range (n + 1), catalan i * catalan (n - i + 1) =
          ∑ i ∈ Finset.range (n + 1), catalan i * catalan (n + 1 - i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        congr 2
        omega
      rw [hshift, hcat]

private lemma ncard_biUnion_finset {α β : Type*} (s : Finset α) (f : α → Set β)
    (hdisj : Set.PairwiseDisjoint (s : Set α) f) (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ (s : Set α), f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    have hfin_a : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfin_s : (⋃ b ∈ (s : Set α), f b).Finite :=
      s.finite_toSet.biUnion fun b hb => hfin b (Finset.mem_insert_of_mem hb)
    have hdisj_as : Disjoint (f a) (⋃ b ∈ (s : Set α), f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
        (fun heq => ha (heq ▸ hb))
    rw [Set.ncard_union_eq hdisj_as hfin_a hfin_s]
    congr 1
    exact ih (hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx))
      (fun b hb => hfin b (Finset.mem_insert_of_mem hb))

private lemma linearIntervals_ncard (n : ℕ) :
    (linearIntervals n).ncard = ∑ s ∈ trees n, (1 + (n - rightSpineLen s)) := by
  have hbi : linearIntervals n =
      ⋃ s ∈ (trees n : Set (BinaryTree Unit)), (fun t => (s, t)) '' linearSet s := by
    ext ⟨s, t⟩
    simp only [linearIntervals, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe,
      mem_trees_iff, Set.mem_image, Prod.mk.injEq, linearSet]
    constructor
    · rintro ⟨hs, _, hlin⟩
      exact ⟨s, hs, t, hlin, rfl, rfl⟩
    · rintro ⟨s', hs', t', hlin, rfl, rfl⟩
      exact ⟨hs', (below_numNodes_eq hlin.1).symm.trans hs', hlin⟩
  rw [hbi]
  have hfin : ∀ s ∈ trees n, ((fun t => (s, t)) '' linearSet s).Finite := fun s _ =>
    (linearSet_finite_and_ncard s).1.image _
  have hdisj : Set.PairwiseDisjoint (trees n : Set (BinaryTree Unit))
      (fun s => (fun t => (s, t)) '' linearSet s) := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨a, b⟩ h₁ h₂
    simp only [Set.mem_image, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨_, _, rfl, _⟩
    rcases h₂ with ⟨_, _, heq, _⟩
    exact hne heq.symm
  rw [ncard_biUnion_finset (trees n) _ hdisj hfin]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Set.ncard_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  rw [(linearSet_finite_and_ncard s).2, (mem_trees_iff n s).mp hs]

private lemma succ_two_mul_catalan_succ (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h1 : (n + 2) * catalan (n + 1) = (n + 1).centralBinom :=
    succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 : (n + 1) * catalan n = n.centralBinom :=
    succ_mul_catalan_eq_centralBinom n
  have hcb1 : (n + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
    have h2n : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [h2n]
    have ha : (2 * n + 2) * Nat.choose (2 * n + 1) n = (n + 1) * Nat.choose (2 * n + 2) (n + 1) := by
      have := Nat.add_one_mul_choose_eq (2 * n + 1) n
      linarith
    have hb : (2 * n + 1) * Nat.choose (2 * n) n = (n + 1) * Nat.choose (2 * n + 1) (n + 1) := by
      have := Nat.add_one_mul_choose_eq (2 * n) n
      linarith
    have hc : Nat.choose (2 * n + 1) n = Nat.choose (2 * n + 1) (n + 1) := by
      rw [← Nat.choose_symm (by omega : n ≤ 2 * n + 1)]
      congr 1
      omega
    nlinarith
  have hmul : (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * (2 * (2 * n + 1) * catalan n) := by
    calc (n + 1) * ((n + 2) * catalan (n + 1))
        = (n + 1) * (n + 1).centralBinom := by rw [h1]
      _ = 2 * (2 * n + 1) * n.centralBinom := hcb1
      _ = 2 * (2 * n + 1) * ((n + 1) * catalan n) := by rw [h2]
      _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hmul

theorem main_proof :
    ∀ n : ℕ, (n + 2) * (linearIntervals n).ncard = catalan n * (n ^ 2 + 2) := by
  intro n
  have hcard := linearIntervals_ncard n
  have hlinear_eq :
      (linearIntervals n).ncard + ∑ s ∈ trees n, rightSpineLen s = (n + 1) * catalan n := by
    rw [hcard, ← Finset.sum_add_distrib]
    have hcongr : ∑ s ∈ trees n, (1 + (n - rightSpineLen s) + rightSpineLen s) =
        ∑ _s ∈ trees n, (n + 1) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hle := rightSpineLen_le_numNodes s
      rw [(mem_trees_iff n s).mp hs] at hle
      omega
    rw [hcongr, Finset.sum_const, smul_eq_mul, trees_card]
    ring
  have hspine := sum_rightSpineLen_trees n
  have hcat := succ_two_mul_catalan_succ n
  have hcomb : (linearIntervals n).ncard + catalan (n + 1) = (n + 2) * catalan n := by
    linarith
  have hmul : (n + 2) * ((linearIntervals n).ncard + catalan (n + 1)) =
      (n + 2) * ((n + 2) * catalan n) := congrArg (fun k => (n + 2) * k) hcomb
  rw [mul_add, hcat] at hmul
  have hfinal : (n + 2) * (linearIntervals n).ncard + 2 * (2 * n + 1) * catalan n =
      catalan n * (n ^ 2 + 2) + 2 * (2 * n + 1) * catalan n := by
    calc (n + 2) * (linearIntervals n).ncard + 2 * (2 * n + 1) * catalan n
        = (n + 2) * ((n + 2) * catalan n) := hmul
      _ = catalan n * (n ^ 2 + 2) + 2 * (2 * n + 1) * catalan n := by ring
  omega

end OMA.A344191Proof

open OMA.A344191Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a344191.main :=
  main_proof
