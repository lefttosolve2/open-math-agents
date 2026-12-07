import OMAStatements.S_mo_199381
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Probability.ProductMeasure

namespace Mo199381Proof

open Filter MeasureTheory Set Topology OMA.S_mo_199381
open scoped ENNReal

/-! ### 1. The non-free Gromov hyperbolic group `G = (Z/3Z) * (Z/3Z)` -/

inductive Gen : Type
  | a1 | a2 | b1 | b2
  deriving DecidableEq

instance : Fintype Gen where
  elems := {.a1, .a2, .b1, .b2}
  complete x := by cases x <;> simp

instance : TopologicalSpace Gen := ⊥
instance : DiscreteTopology Gen := ⟨rfl⟩
instance : MeasurableSpace Gen := ⊤
instance : BorelSpace Gen := ⟨(borel_eq_top_of_discrete (α := Gen)).symm⟩

def fac : Gen → Bool
  | .a1 | .a2 => false
  | .b1 | .b2 => true

def invGen : Gen → Gen
  | .a1 => .a2
  | .a2 => .a1
  | .b1 => .b2
  | .b2 => .b1

@[simp] theorem invGen_invGen (s : Gen) : invGen (invGen s) = s := by cases s <;> rfl
@[simp] theorem fac_invGen (s : Gen) : fac (invGen s) = fac s := by cases s <;> rfl

theorem eq_or_eq_invGen {s t : Gen} (h : fac s = fac t) : s = t ∨ s = invGen t := by
  cases s <;> cases t <;> simp [fac, invGen] at h ⊢

def IsAlt : List Gen → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => fac x ≠ fac y ∧ IsAlt (y :: rest)

theorem IsAlt.tail {x : Gen} {xs : List Gen} (h : IsAlt (x :: xs)) : IsAlt xs := by
  cases xs with
  | nil => trivial
  | cons y ys => exact h.2

def stepList (s : Gen) : List Gen → List Gen
  | [] => [s]
  | x :: xs =>
    if fac s = fac x then
      if s = x then invGen s :: xs else xs
    else s :: x :: xs

theorem stepList_isAlt (s : Gen) : ∀ {l : List Gen}, IsAlt l → IsAlt (stepList s l)
  | [], _ => trivial
  | [x], _ => by
    dsimp [stepList]
    split_ifs with h1 h2
    · trivial
    · trivial
    · exact ⟨h1, trivial⟩
  | x :: y :: rest, ⟨hxy, hrest⟩ => by
    dsimp [stepList]
    split_ifs with h1 h2
    · exact ⟨by simpa [fac_invGen, h1] using hxy, hrest⟩
    · exact hrest
    · exact ⟨h1, hxy, hrest⟩

theorem stepList_inv (s : Gen) : ∀ {l : List Gen}, IsAlt l → stepList (invGen s) (stepList s l) = l
  | [], _ => by cases s <;> rfl
  | x :: xs, hl => by
    cases xs with
    | nil => cases s <;> cases x <;> rfl
    | cons y ys =>
      have hxy : fac x ≠ fac y := hl.1
      cases s <;> cases x <;> cases y <;> simp_all [stepList, fac, invGen]

theorem stepList_cube (s : Gen) :
    ∀ {l : List Gen}, IsAlt l → stepList s (stepList s (stepList s l)) = l
  | [], _ => by cases s <;> rfl
  | [x], _ => by cases s <;> cases x <;> rfl
  | x :: y :: xs, hl => by
    have hxy : fac x ≠ fac y := hl.1
    cases s <;> cases x <;> cases y <;> simp_all [stepList, fac, invGen]

abbrev AltWord : Type := {l : List Gen // IsAlt l}

def stepPerm (s : Gen) : Equiv.Perm AltWord where
  toFun w := ⟨stepList s w.1, stepList_isAlt s w.2⟩
  invFun w := ⟨stepList (invGen s) w.1, stepList_isAlt (invGen s) w.2⟩
  left_inv w := Subtype.ext (stepList_inv s w.2)
  right_inv w := Subtype.ext (by simpa using stepList_inv (invGen s) w.2)

theorem stepPerm_inv (s : Gen) : (stepPerm s)⁻¹ = stepPerm (invGen s) := by
  ext w; rfl

theorem stepPerm_sq (s : Gen) : stepPerm s * stepPerm s = stepPerm (invGen s) := by
  have hcube : stepPerm s * (stepPerm s * stepPerm s) = 1 :=
    Equiv.ext fun w => Subtype.ext (stepList_cube s w.2)
  calc stepPerm s * stepPerm s
      = (stepPerm s)⁻¹ * (stepPerm s * (stepPerm s * stepPerm s)) := by group
    _ = (stepPerm s)⁻¹ := by rw [hcube, mul_one]
    _ = stepPerm (invGen s) := stepPerm_inv s

abbrev G : Type := ↥(Subgroup.closure (Set.range stepPerm))

def gen (s : Gen) : G := ⟨stepPerm s, Subgroup.subset_closure ⟨s, rfl⟩⟩

theorem gen_inv (s : Gen) : (gen s)⁻¹ = gen (invGen s) :=
  Subtype.ext (stepPerm_inv s)

theorem gen_sq (s : Gen) : gen s * gen s = gen (invGen s) :=
  Subtype.ext (stepPerm_sq s)

theorem gen_cube (s : Gen) : gen s ^ 3 = 1 := by
  rw [pow_succ, pow_two, gen_sq, ← gen_inv, inv_mul_cancel]

def eval (g : G) : AltWord := g.1 ⟨[], trivial⟩

@[simp] theorem eval_one : (eval 1).1 = [] := rfl

@[simp] theorem eval_gen_mul (s : Gen) (g : G) :
    (eval (gen s * g)).1 = stepList s (eval g).1 := rfl

def wordOf : List Gen → G
  | [] => 1
  | s :: xs => gen s * wordOf xs

theorem eval_wordOf : ∀ {l : List Gen}, IsAlt l → (eval (wordOf l)).1 = l
  | [], _ => rfl
  | [s], _ => rfl
  | s :: t :: rest, ⟨hst, hrest⟩ => by
    change stepList s (eval (wordOf (t :: rest))).1 = s :: t :: rest
    rw [eval_wordOf hrest]; simp [stepList, hst]

theorem wordOf_stepList (s : Gen) :
    ∀ {l : List Gen}, IsAlt l → wordOf (stepList s l) = gen s * wordOf l
  | [], _ => by simp [stepList, wordOf]
  | x :: xs, _ => by
    dsimp [stepList]
    split_ifs with h1 h2
    · subst h2; simp [wordOf, ← mul_assoc, gen_sq]
    · have hs : s = invGen x := (eq_or_eq_invGen h1).resolve_left h2
      subst hs; simp [wordOf, ← mul_assoc, ← gen_inv]
    · rfl

theorem wordOf_eval (g : G) : wordOf (eval g).1 = g := by
  refine Subgroup.closure_induction (p := fun p hp => wordOf (eval ⟨p, hp⟩).1 = ⟨p, hp⟩)
    (fun p ⟨s, hs⟩ => ?_) rfl (fun p q hp hq ihp ihq => ?_) (fun p hp ih => ?_) g.2
  · subst hs; rfl
  · change wordOf (eval (⟨p, hp⟩ * ⟨q, hq⟩)).1 = ⟨p, hp⟩ * ⟨q, hq⟩
    rw [← ihp]
    generalize (eval ⟨p, hp⟩).1 = lp
    induction lp with
    | nil => simpa [wordOf] using ihq
    | cons s xs ih =>
      simp only [wordOf, mul_assoc, eval_gen_mul]
      rw [wordOf_stepList s (eval _).2, ih]
  · have hmul : (⟨p⁻¹, Subgroup.inv_mem _ hp⟩ : G) * ⟨p, hp⟩ = 1 := by ext; simp
    rw [← ih] at hmul
    generalize (eval ⟨p, hp⟩).1 = lp at hmul
    have hinv : ∀ l : List Gen, ∀ q : G,
        wordOf (eval ((wordOf l)⁻¹ * q)).1 = (wordOf l)⁻¹ * wordOf (eval q).1 := by
      intro l
      induction l with
      | nil => intro q; simp [wordOf]
      | cons s xs ihx =>
        intro q
        simp only [wordOf, mul_inv_rev, mul_assoc, gen_inv]
        have := ihx (gen (invGen s) * q)
        rw [eval_gen_mul, wordOf_stepList (invGen s) (eval q).2] at this
        simpa [mul_assoc] using this
    have hq := hinv lp 1
    simp only [mul_one, wordOf] at hq
    have heq : (wordOf lp)⁻¹ = ⟨p⁻¹, Subgroup.inv_mem _ hp⟩ :=
      mul_right_cancel ((inv_mul_cancel (wordOf lp)).trans hmul.symm)
    rw [← heq]; simpa [eval_one, wordOf] using hq

def S : Set G := Set.range gen

theorem S_finiteSymmGen : IsFiniteSymmGenSet S := by
  refine ⟨Set.finite_range gen, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩; exact ⟨invGen s, (gen_inv s).symm⟩
  · rw [eq_top_iff]
    intro g _
    rw [← wordOf_eval g]
    generalize (eval g).1 = l
    induction l with
    | nil => exact Subgroup.one_mem _
    | cons s xs ih => exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨s, rfl⟩) ih

/-! ### 2. `G` is not a free group (free groups have no nontrivial 3-torsion) -/

private theorem reduce_append_length_le {α : Type} [DecidableEq α] (l : List (α × Bool)) :
    (FreeGroup.reduce l).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [FreeGroup.reduce.cons]
    cases hr : FreeGroup.reduce xs with
    | nil => simp
    | cons b ys =>
      rw [hr] at ih; dsimp; split_ifs
      · simp only [List.length_cons] at ih ⊢; omega
      · simp only [List.length_cons] at ih ⊢; omega

private theorem reduce_eq_self_of_chain {α : Type} [DecidableEq α] :
    ∀ {l : List (α × Bool)},
      List.IsChain (fun p q : α × Bool => ¬(p.1 = q.1 ∧ (!p.2) = q.2)) l →
      FreeGroup.reduce l = l
  | [], _ => rfl
  | [a], _ => rfl
  | a :: b :: rest, h => by
    have hab := List.IsChain.rel h
    have hrest := List.IsChain.tail h
    have ih : FreeGroup.reduce (b :: rest) = b :: rest := reduce_eq_self_of_chain hrest
    rw [FreeGroup.reduce.cons, ih]; dsimp
    split_ifs with hc
    · exfalso; apply hab
      exact ⟨hc.1, by cases a.2 <;> cases b.2 <;> simp_all⟩
    · rfl

private theorem isChain_append_two {α : Type} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, List.IsChain R l₁ → List.IsChain R l₂ →
      (∀ p ∈ l₁.getLast?, ∀ q ∈ l₂.head?, R p q) → List.IsChain R (l₁ ++ l₂)
  | [], l₂, _, h₂, _ => h₂
  | [a], [], _, _, _ => List.IsChain.singleton a
  | [a], b :: bs, _, h₂, h => List.IsChain.cons_cons (h a rfl b rfl) h₂
  | a :: a' :: as, l₂, h₁, h₂, h =>
    List.IsChain.cons_cons (List.IsChain.rel h₁)
      (isChain_append_two (List.IsChain.tail h₁) h₂ (by simpa using h))

private theorem freeGroup_no_three_torsion {α : Type} [DecidableEq α] (w : FreeGroup α)
    (hw : w ^ 3 = 1) : w = 1 := by
  suffices ∀ n : ℕ, ∀ v : FreeGroup α, (FreeGroup.toWord v).length = n → v ^ 3 = 1 → v = 1 from
    this (FreeGroup.toWord w).length w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hlen hv
    rcases eq_or_ne v 1 with rfl | hne
    · rfl
    · have hne_l : FreeGroup.toWord v ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hne
      cases hcons : FreeGroup.toWord v with
      | nil => exact (hne_l hcons).elim
      | cons a rest =>
        cases hrev : rest.reverse with
        | nil =>
          have hrest : rest = [] := by simpa using congrArg List.reverse hrev
          subst hrest
          have hred : FreeGroup.reduce [a, a, a] = [a, a, a] :=
            reduce_eq_self_of_chain (List.IsChain.cons_cons (by simp) (List.IsChain.cons_cons (by simp) (List.IsChain.singleton a)))
          have hv_mk : v = FreeGroup.mk [a] := by rw [← hcons, FreeGroup.mk_toWord]
          have h3 : FreeGroup.toWord (v ^ 3) = [a, a, a] := by
            rw [hv_mk, pow_succ, pow_two, FreeGroup.mul_mk, FreeGroup.mul_mk, FreeGroup.toWord_mk]
            exact hred
          rw [hv, FreeGroup.toWord_one] at h3; simp at h3
        | cons b mid =>
          have hrest : rest = mid.reverse ++ [b] := by
            simpa using congrArg List.reverse hrev
          have hvw : FreeGroup.toWord v = a :: (mid.reverse ++ [b]) :=
            hcons.trans (by rw [hrest])
          by_cases hcancel : b.1 = a.1 ∧ (!b.2) = a.2
          · let u : FreeGroup α := FreeGroup.mk mid.reverse
            have hbinv : (FreeGroup.mk [a])⁻¹ = FreeGroup.mk [b] := by
              rcases a with ⟨xa, ba⟩; rcases b with ⟨xb, bb⟩
              dsimp at hcancel; rcases hcancel with ⟨h1, h2⟩; subst h1
              cases ba <;> cases bb <;> simp_all <;> rfl
            have hv_conj : v = FreeGroup.mk [a] * u * (FreeGroup.mk [a])⁻¹ := by
              change v = FreeGroup.mk [a] * FreeGroup.mk mid.reverse * (FreeGroup.mk [a])⁻¹
              rw [hbinv, FreeGroup.mul_mk, FreeGroup.mul_mk, ← FreeGroup.mk_toWord (x := v), hvw]
              exact congrArg FreeGroup.mk (by simp)
            have hu3 : u ^ 3 = 1 := by
              have hconj : (FreeGroup.mk [a] * u * (FreeGroup.mk [a])⁻¹) ^ 3 =
                  FreeGroup.mk [a] * u ^ 3 * (FreeGroup.mk [a])⁻¹ := by
                set ga := FreeGroup.mk [a]
                calc (ga * u * ga⁻¹) ^ 3
                    = (ga * u * ga⁻¹) * (ga * u * ga⁻¹) * (ga * u * ga⁻¹) := by rw [pow_succ, pow_two]
                  _ = ga * (u * (u * u)) * ga⁻¹ := by
                      simp only [mul_assoc, inv_mul_cancel_left]
                  _ = ga * u ^ 3 * ga⁻¹ := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
              rw [← hv_conj, hv] at hconj
              calc u ^ 3 = (FreeGroup.mk [a])⁻¹ * (FreeGroup.mk [a] * u ^ 3 * (FreeGroup.mk [a])⁻¹) * FreeGroup.mk [a] := by group
                _ = (FreeGroup.mk [a])⁻¹ * 1 * FreeGroup.mk [a] := by rw [← hconj]
                _ = 1 := by group
            have hulen : (FreeGroup.toWord u).length < n := by
              have hle : (FreeGroup.toWord u).length ≤ mid.reverse.length := by
                simpa [u, FreeGroup.toWord_mk] using reduce_append_length_le mid.reverse
              have hn : n = mid.reverse.length + 2 := by rw [← hlen, hvw]; simp
              omega
            rw [hv_conj, ih _ hulen u rfl hu3, mul_one, mul_inv_cancel]
          · have hvr : List.IsChain (fun p q : α × Bool => ¬(p.1 = q.1 ∧ (!p.2) = q.2))
                (FreeGroup.toWord v) := by
              have hred : FreeGroup.reduce (FreeGroup.toWord v) = FreeGroup.toWord v := by simp
              generalize FreeGroup.toWord v = lv at hred ⊢
              clear *- hred
              induction lv with
              | nil => exact List.IsChain.nil
              | cons x xs ihx =>
                cases xs with
                | nil => exact List.IsChain.singleton x
                | cons y ys =>
                  have htail : FreeGroup.reduce (y :: ys) = y :: ys := by
                    rw [FreeGroup.reduce.cons] at hred
                    have hlen := reduce_append_length_le (y :: ys)
                    cases hr : FreeGroup.reduce (y :: ys) with
                    | nil => rw [hr] at hred; simp at hred
                    | cons z zs =>
                      rw [hr] at hred hlen; dsimp at hred
                      split_ifs at hred with hc
                      · have := congrArg List.length hred; simp at this hlen; omega
                      · exact List.cons.inj hred |>.2
                  refine List.IsChain.cons_cons ?_ (ihx htail)
                  rw [FreeGroup.reduce.cons] at hred; rw [htail] at hred; dsimp at hred
                  rintro ⟨h1, h2⟩
                  have hbool : x.2 = !y.2 := by rw [← h2, Bool.not_not]
                  rw [if_pos ⟨h1, hbool⟩] at hred
                  have hlen2 := congrArg List.length hred
                  simp only [List.length_cons] at hlen2; omega
            have hlast : (FreeGroup.toWord v).getLast? = some b := by
              rw [hvw, ← List.cons_append, List.getLast?_concat]
            have hhead : (FreeGroup.toWord v).head? = some a := by rw [hvw]; simp
            have h2 := isChain_append_two hvr hvr (by
              intro p hp q hq
              rw [hlast, Option.mem_some_iff] at hp; rw [hhead, Option.mem_some_iff] at hq
              subst hp; subst hq; exact hcancel)
            have hlast2 : (FreeGroup.toWord v ++ FreeGroup.toWord v).getLast? = some b := by
              rw [List.getLast?_append_of_ne_nil _ hne_l, hlast]
            have h3c := isChain_append_two h2 hvr (by
              intro p hp q hq
              rw [hlast2, Option.mem_some_iff] at hp; rw [hhead, Option.mem_some_iff] at hq
              subst hp; subst hq; exact hcancel)
            have h3 : FreeGroup.toWord (v ^ 3) =
                FreeGroup.toWord v ++ FreeGroup.toWord v ++ FreeGroup.toWord v := by
              conv_lhs => rw [← FreeGroup.mk_toWord (x := v)]
              rw [pow_succ, pow_two, FreeGroup.mul_mk, FreeGroup.mul_mk,
                FreeGroup.toWord_mk, reduce_eq_self_of_chain h3c]
            rw [hv, FreeGroup.toWord_one] at h3; simp [hvw] at h3

theorem not_isFreeGroup_G : ¬ IsFreeGroup G := by
  intro hfree
  classical
  let e := IsFreeGroup.toFreeGroup G
  have h3 : (e (gen .a1)) ^ 3 = 1 := by rw [← map_pow, gen_cube, map_one]
  have h1 : e (gen .a1) = 1 := freeGroup_no_three_torsion _ h3
  have ha : gen .a1 = 1 := e.injective (h1.trans (map_one e).symm)
  have := congrArg (fun g => (eval g).1) ha
  simp [eval, gen, stepPerm, stepList] at this

/-! ### 3. Exact word metric and Gromov hyperbolicity (`delta = 1/2`) -/

theorem stepList_length_le (s : Gen) (l : List Gen) :
    (stepList s l).length ≤ l.length + 1 := by
  cases l with
  | nil => simp [stepList]
  | cons x xs => dsimp [stepList]; split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem prod_mem_S_length_le :
    ∀ {l : List Gen} {m : List G}, (∀ s ∈ m, s ∈ S) → l = (eval m.prod).1 → l.length ≤ m.length := by
  intro l m hm hl
  subst hl
  induction m with
  | nil => simp
  | cons g gs ih =>
    rcases hm g List.mem_cons_self with ⟨s, rfl⟩
    have ih' := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    simp only [List.prod_cons, eval_gen_mul, List.length_cons]
    exact (stepList_length_le s _).trans (Nat.succ_le_succ ih')

theorem wordOf_eq_map_prod (l : List Gen) : wordOf l = (l.map gen).prod := by
  induction l with
  | nil => rfl
  | cons s xs ih => simp [wordOf, ih]

theorem wordDist_eq (x y : G) : wordDist S x y = (eval (x⁻¹ * y)).1.length := by
  let k := (eval (x⁻¹ * y)).1.length
  have hmem : k ∈ {n : ℕ | ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.length = n ∧ x * l.prod = y} := by
    refine ⟨(eval (x⁻¹ * y)).1.map gen, ?_, by simp [k], ?_⟩
    · intro g hg; rcases List.mem_map.mp hg with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
    · rw [← wordOf_eq_map_prod, wordOf_eval, mul_inv_cancel_left]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨k, hmem⟩ ?_)
  rintro n ⟨m, hm, rfl, hxy⟩
  have hprod : m.prod = x⁻¹ * y := by rw [← hxy, inv_mul_cancel_left]
  rw [← hprod]
  exact prod_mem_S_length_le hm rfl

theorem isAlt_append_mid : ∀ {u v : List Gen} (s : Gen),
    IsAlt u → IsAlt v → (∀ a ∈ u.getLast?, fac a ≠ fac s) → (∀ b ∈ v.head?, fac s ≠ fac b) →
    IsAlt (u ++ s :: v)
  | [], [], s, _, _, _, _ => trivial
  | [], b :: vs, s, _, hv, _, hb => ⟨hb b rfl, hv⟩
  | [a], v, s, _, hv, ha, hb => ⟨ha a rfl, isAlt_append_mid (u := []) s trivial hv (by simp) hb⟩
  | a :: a' :: us, v, s, ⟨haa', hu⟩, hv, ha, hb =>
    ⟨haa', isAlt_append_mid s hu hv (by simpa using ha) hb⟩

theorem isAlt_revInv : ∀ {u : List Gen}, IsAlt u → IsAlt (u.reverse.map invGen)
  | [], _ => trivial
  | [a], _ => trivial
  | a :: b :: us, ⟨hab, hu⟩ => by
    have ih := isAlt_revInv hu
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    have hlast : ∀ c ∈ ((b :: us).reverse.map invGen).getLast?, fac c ≠ fac (invGen a) := by
      intro c hc
      simp [List.getLast?_eq_head?_reverse] at hc
      subst hc; simpa [fac_invGen] using hab.symm
    simpa using isAlt_append_mid (u := (b :: us).reverse.map invGen) (v := [])
      (invGen a) ih trivial hlast (by simp)

theorem wordOf_inv_eq (u : List Gen) : (wordOf u)⁻¹ = wordOf (u.reverse.map invGen) := by
  have hAppend : ∀ l₁ l₂ : List Gen, wordOf (l₁ ++ l₂) = wordOf l₁ * wordOf l₂ := by
    intro l₁ l₂; simp [wordOf_eq_map_prod]
  induction u with
  | nil => rfl
  | cons s xs ih =>
    simp [wordOf, mul_inv_rev, ih, hAppend, gen_inv]

def twoGP : List Gen → List Gen → ℕ
  | [], _ => 0
  | _, [] => 0
  | s :: us, t :: vs =>
    if s = t then 2 + twoGP us vs
    else if fac s = fac t then 1
    else 0

theorem wordDist_wordOf : ∀ {u v : List Gen}, IsAlt u → IsAlt v →
    wordDist S (wordOf u) (wordOf v) + twoGP u v = u.length + v.length
  | [], v, _, hv => by simp [wordDist_eq, wordOf, eval_wordOf hv, twoGP]
  | u, [], hu, _ => by
    cases u with
    | nil => simp [wordDist_eq, wordOf, twoGP]
    | cons s us =>
      have hru := isAlt_revInv hu
      rw [wordDist_eq, wordOf, mul_one, wordOf_inv_eq (s :: us), eval_wordOf hru]
      simp [twoGP]
  | s :: us, t :: vs, hu, hv => by
    dsimp [twoGP]
    split_ifs with hst hfac
    · subst hst
      have hw : wordDist S (wordOf (s :: us)) (wordOf (s :: vs)) =
          wordDist S (wordOf us) (wordOf vs) := by
        simp [wordDist_eq, wordOf, mul_assoc]
      have ih := wordDist_wordOf hu.tail hv.tail
      rw [hw]; change wordDist S (wordOf us) (wordOf vs) + (2 + twoGP us vs) = (us.length + 1) + (vs.length + 1); omega
    · have ht : t = invGen s := by
        rcases eq_or_eq_invGen hfac.symm with rfl | rfl
        · exact (hst rfl).elim
        · rfl
      subst ht
      have hprod' : (wordOf (s :: us))⁻¹ * wordOf (invGen s :: vs) =
          wordOf (us.reverse.map invGen ++ s :: vs) := by
        have hgs : (gen s)⁻¹ * gen (invGen s) = gen s := by rw [gen_inv, gen_sq, invGen_invGen]
        calc (wordOf (s :: us))⁻¹ * wordOf (invGen s :: vs)
            = (wordOf us)⁻¹ * ((gen s)⁻¹ * gen (invGen s)) * wordOf vs := by
              simp [wordOf, mul_inv_rev, mul_assoc]
          _ = wordOf (us.reverse.map invGen) * (gen s * wordOf vs) := by
              rw [hgs, wordOf_inv_eq, mul_assoc]
          _ = wordOf (us.reverse.map invGen ++ s :: vs) := by simp [wordOf_eq_map_prod]
      have halt : IsAlt (us.reverse.map invGen ++ s :: vs) := by
        refine isAlt_append_mid s (isAlt_revInv hu.tail) hv.tail ?_ ?_
        · intro c hc
          cases us with
          | nil => simp at hc
          | cons u0 ur =>
            simp [List.getLast?_eq_head?_reverse] at hc
            subst hc; simpa [fac_invGen] using hu.1.symm
        · intro c hc
          cases vs with
          | nil => simp at hc
          | cons v0 vr =>
            simp at hc; subst hc; simpa [fac_invGen] using hv.1
      rw [wordDist_eq, hprod', eval_wordOf halt]
      simp; omega
    · have hprod' : (wordOf (s :: us))⁻¹ * wordOf (t :: vs) =
          wordOf (us.reverse.map invGen ++ invGen s :: t :: vs) := by
        calc (wordOf (s :: us))⁻¹ * wordOf (t :: vs)
            = wordOf (us.reverse.map invGen) * (gen (invGen s) * (gen t * wordOf vs)) := by
              simp [wordOf, mul_inv_rev, mul_assoc, wordOf_inv_eq, gen_inv]
          _ = wordOf (us.reverse.map invGen ++ invGen s :: t :: vs) := by
              simp [wordOf_eq_map_prod]
      have halt : IsAlt (us.reverse.map invGen ++ invGen s :: t :: vs) := by
        refine isAlt_append_mid (invGen s) (isAlt_revInv hu.tail) hv ?_ ?_
        · intro c hc
          cases us with
          | nil => simp at hc
          | cons u0 ur =>
            simp [List.getLast?_eq_head?_reverse] at hc
            subst hc; simpa [fac_invGen] using hu.1.symm
        · intro c hc; simp at hc; subst hc; simpa [fac_invGen] using hfac
      rw [wordDist_eq, hprod', eval_wordOf halt]
      simp; omega

theorem gromovProd_one_eq (x y : G) :
    gromovProd S 1 x y = (twoGP (eval x).1 (eval y).1 : ℝ) / 2 := by
  have h := wordDist_wordOf (eval x).2 (eval y).2
  rw [wordOf_eval, wordOf_eval] at h
  have hx : wordDist S 1 x = (eval x).1.length := by simp [wordDist_eq]
  have hy : wordDist S 1 y = (eval y).1.length := by simp [wordDist_eq]
  have hcast : (wordDist S x y : ℝ) + (twoGP (eval x).1 (eval y).1 : ℝ) =
      (wordDist S 1 x : ℝ) + (wordDist S 1 y : ℝ) := by
    rw [hx, hy]; exact_mod_cast h
  unfold gromovProd
  linarith

theorem twoGP_hyperbolic : ∀ u v w : List Gen,
    min (twoGP u v) (twoGP v w) ≤ twoGP u w + 1
  | [], _, _ => by simp [twoGP]
  | _, [], _ => by simp [twoGP]
  | u, v, [] => by cases u <;> cases v <;> simp [twoGP]
  | a :: us, b :: vs, c :: ws => by
    by_cases hab : a = b
    · subst hab
      by_cases hac : a = c
      · subst hac
        have ih := twoGP_hyperbolic us vs ws
        simp only [twoGP, ↓reduceIte]; omega
      · have hle : twoGP (a :: vs) (c :: ws) ≤ 1 := by
          dsimp [twoGP]; split_ifs <;> omega
        omega
    · have hle : twoGP (a :: us) (b :: vs) ≤ 1 := by
        dsimp [twoGP]; split_ifs <;> omega
      omega

theorem S_gromovHyperbolic : IsGromovHyperbolic S := by
  refine ⟨1 / 2, by norm_num, fun o x y z => ?_⟩
  have hinv : ∀ a b : G, gromovProd S o a b = gromovProd S 1 (o⁻¹ * a) (o⁻¹ * b) := by
    intro a b; simp [gromovProd, wordDist_eq]
  rw [hinv x y, hinv y z, hinv x z, gromovProd_one_eq, gromovProd_one_eq, gromovProd_one_eq]
  have h : min (twoGP (eval (o⁻¹ * x)).1 (eval (o⁻¹ * y)).1 : ℝ)
      (twoGP (eval (o⁻¹ * y)).1 (eval (o⁻¹ * z)).1 : ℝ) ≤
      (twoGP (eval (o⁻¹ * x)).1 (eval (o⁻¹ * z)).1 : ℝ) + 1 := by
    exact_mod_cast twoGP_hyperbolic _ _ _
  have hmin : min ((twoGP (eval (o⁻¹ * x)).1 (eval (o⁻¹ * y)).1 : ℝ) / 2)
      ((twoGP (eval (o⁻¹ * y)).1 (eval (o⁻¹ * z)).1 : ℝ) / 2) =
      min (twoGP (eval (o⁻¹ * x)).1 (eval (o⁻¹ * y)).1 : ℝ)
        (twoGP (eval (o⁻¹ * y)).1 (eval (o⁻¹ * z)).1 : ℝ) / 2 := by
    rcases le_total (twoGP (eval (o⁻¹ * x)).1 (eval (o⁻¹ * y)).1 : ℝ)
      (twoGP (eval (o⁻¹ * y)).1 (eval (o⁻¹ * z)).1 : ℝ) with hle | hle
    · rw [min_eq_left hle, min_eq_left (by linarith)]
    · rw [min_eq_right hle, min_eq_right (by linarith)]
  linarith

/-! ### 4. Gromov boundary identification with infinite alternating words `AltStream` -/

abbrev AltStream : Type := {f : ℕ → Gen // ∀ n : ℕ, fac (f n) ≠ fac (f (n + 1))}

def prefList (f : AltStream) (n : ℕ) : List Gen := (List.range n).map f.1

theorem prefList_isAlt (f : AltStream) : ∀ n : ℕ, IsAlt (prefList f n) := by
  suffices ∀ (k m : ℕ), IsAlt ((List.range' m k).map f.1) from
    fun n => by simpa [prefList, List.range_eq_range'] using this n 0
  intro k
  induction k with
  | zero => intro _; trivial
  | succ k ih =>
    intro m
    cases k with
    | zero => trivial
    | succ k' => exact ⟨f.2 m, ih (m + 1)⟩

theorem twoGP_prefList_self (f : AltStream) {m n : ℕ} (h : m ≤ n) :
    twoGP (prefList f m) (prefList f n) = 2 * m := by
  suffices ∀ (a b c : ℕ), a ≤ b →
      twoGP ((List.range' c a).map f.1) ((List.range' c b).map f.1) = 2 * a by
    simpa [prefList, List.range_eq_range'] using this m n 0 h
  intro a
  induction a with
  | zero => intro _ _ _; simp [twoGP]
  | succ a ih =>
    intro b c hab
    cases b with
    | zero => omega
    | succ b =>
      have := ih b (c + 1) (by omega)
      simp [List.range'_succ, twoGP, this]; omega

def stdRay (f : AltStream) : GeodesicRay S :=
  ⟨fun n => wordOf (prefList f n), fun m n => by
    rcases le_total m n with h | h
    · have hw := wordDist_wordOf (prefList_isAlt f m) (prefList_isAlt f n)
      rw [twoGP_prefList_self f h] at hw
      simp only [prefList, List.length_map, List.length_range] at hw
      rw [max_eq_right h, min_eq_left h]
      exact Nat.eq_sub_of_add_eq (by dsimp [prefList] at hw ⊢; zify [h] at hw ⊢; linarith)
    · have hw := wordDist_wordOf (prefList_isAlt f n) (prefList_isAlt f m)
      have hsym : wordDist S (wordOf (prefList f m)) (wordOf (prefList f n)) =
          wordDist S (wordOf (prefList f n)) (wordOf (prefList f m)) := by
        have h1 := wordDist_eq (wordOf (prefList f m)) (wordOf (prefList f n))
        have h2 := wordDist_eq (wordOf (prefList f n)) (wordOf (prefList f m))
        have h3 : ((wordOf (prefList f m))⁻¹ * wordOf (prefList f n))⁻¹ =
            (wordOf (prefList f n))⁻¹ * wordOf (prefList f m) := by group
        rw [h1, h2, ← h3]
        set q := (wordOf (prefList f m))⁻¹ * wordOf (prefList f n)
        conv_rhs => rw [← wordOf_eval q, wordOf_inv_eq, eval_wordOf (isAlt_revInv (eval q).2)]
        simp
      rw [hsym, max_eq_left h, min_eq_right h]
      rw [twoGP_prefList_self f h] at hw
      simp only [prefList, List.length_map, List.length_range] at hw
      exact Nat.eq_sub_of_add_eq (by dsimp [prefList] at hw ⊢; zify [h] at hw ⊢; linarith)⟩

def actGenStream (s : Gen) (f : AltStream) : AltStream :=
  if hfac : fac s = fac (f.1 0) then
    if s = f.1 0 then
      ⟨fun i => match i with | 0 => invGen s | j + 1 => f.1 (j + 1), fun n => by
        cases n with
        | zero => simpa [fac_invGen, hfac] using f.2 0
        | succ m => exact f.2 (m + 1)⟩
    else
      ⟨fun i => f.1 (i + 1), fun n => f.2 (n + 1)⟩
  else
    ⟨fun i => match i with | 0 => s | j + 1 => f.1 j, fun n => by
      cases n with
      | zero => exact hfac
      | succ m => exact f.2 m⟩

def cocycleGen (s : Gen) (f : AltStream) : ℤ :=
  if fac s = fac (f.1 0) then
    if s = f.1 0 then 0 else -1
  else 1

theorem prefList_succ_cons (f : AltStream) (n : ℕ) :
    prefList f (n + 1) = f.1 0 :: prefList ⟨fun i => f.1 (i + 1), fun m => f.2 (m + 1)⟩ n := by
  simp [prefList, List.range_succ_eq_map, Function.comp_def]

theorem gen_mul_stdRay (s : Gen) (f : AltStream) (n : ℕ) (hn : 1 ≤ n) :
    gen s * (stdRay f).1 n =
      (stdRay (actGenStream s f)).1 (Int.toNat ((n : ℤ) + cocycleGen s f)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  dsimp [stdRay, actGenStream, cocycleGen]
  rw [prefList_succ_cons]
  split_ifs with hfac heq
  · have hidx : Int.toNat ((m : ℤ) + 1 + 0) = m + 1 := by omega
    rw [hidx, prefList_succ_cons]
    subst heq; simp [wordOf, ← mul_assoc, gen_sq]
  · have hidx : Int.toNat ((m : ℤ) + 1 + -1) = m := by omega
    rw [hidx]
    have hs : s = invGen (f.1 0) := (eq_or_eq_invGen hfac).resolve_left heq
    subst hs; simp [wordOf, ← mul_assoc, ← gen_inv]
  · have hidx : Int.toNat ((m : ℤ) + 1 + 1) = m + 2 := by omega
    rw [hidx, prefList_succ_cons, prefList_succ_cons]
    rfl

theorem mul_stdRay_eventual (g : G) (f : AltStream) :
    ∃ (f' : AltStream) (p k₀ : ℕ),
      ∀ n : ℕ, k₀ ≤ n → g * (stdRay f).1 n = (stdRay f').1 (n + p - k₀) := by
  rw [← wordOf_eval g]
  generalize (eval g).1 = l
  induction l with
  | nil => exact ⟨f, 0, 0, fun n _ => by simp [wordOf]⟩
  | cons s xs ih =>
    rcases ih with ⟨f', p, k₀, hih⟩
    refine ⟨actGenStream s f', Int.toNat ((p + 1 : ℤ) + cocycleGen s f'), k₀ + 1, fun n hn => ?_⟩
    have h1 := hih n (by omega)
    have hpos : 1 ≤ n + p - k₀ := by omega
    simp only [wordOf, mul_assoc, h1, gen_mul_stdRay s f' _ hpos]
    refine congrArg (stdRay (actGenStream s f')).1 (Int.ofNat.inj ?_)
    have hc : -1 ≤ cocycleGen s f' := by dsimp [cocycleGen]; split_ifs <;> omega
    set c := cocycleGen s f'; clear_value c
    have hp0 : (0 : ℤ) ≤ (p + 1 : ℤ) + c := by linarith
    have hto : ((Int.toNat ((p + 1 : ℤ) + c) : ℕ) : ℤ) = (p + 1 : ℤ) + c := Int.toNat_of_nonneg hp0
    have h1 : k₀ ≤ n + p := by linarith
    have h1z : ((n + p - k₀ : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) - (k₀ : ℤ) := by zify [h1]
    have h2 : k₀ + 1 ≤ n + Int.toNat ((p + 1 : ℤ) + c) := by
      exact_mod_cast (show ((k₀ + 1 : ℕ) : ℤ) ≤ ((n + Int.toNat ((p + 1 : ℤ) + c) : ℕ) : ℤ) by
        push_cast; linarith)
    have h2z : ((n + Int.toNat ((p + 1 : ℤ) + c) - (k₀ + 1) : ℕ) : ℤ) =
        (n : ℤ) + ((Int.toNat ((p + 1 : ℤ) + c) : ℕ) : ℤ) - ((k₀ + 1 : ℕ) : ℤ) := by zify [h2]
    change ((Int.toNat (((n + p - k₀ : ℕ) : ℤ) + c) : ℕ) : ℤ) =
      ((n + Int.toNat ((p + 1 : ℤ) + c) - (k₀ + 1) : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg (by linarith), h1z, h2z, hto]; push_cast; ring

theorem ray_eq_shifted_stdRay (r : GeodesicRay S) :
    ∃ (f : AltStream) (p k₀ : ℕ),
      ∀ n : ℕ, k₀ ≤ n → r.1 n = (stdRay f).1 (n + p - k₀) := by
  have hstep : ∀ n : ℕ, ∃ s : Gen, r.1 (n + 1) = r.1 n * gen s := by
    intro n
    have hd : (eval ((r.1 n)⁻¹ * r.1 (n + 1))).1.length = 1 := by
      rw [← wordDist_eq, r.2 n (n + 1)]; omega
    cases hl : (eval ((r.1 n)⁻¹ * r.1 (n + 1))).1 with
    | nil => simp [hl] at hd
    | cons s rest =>
      have : rest = [] := by simpa [hl] using hd
      subst this
      refine ⟨s, ?_⟩
      have hw := wordOf_eval ((r.1 n)⁻¹ * r.1 (n + 1))
      rw [hl] at hw; simp [wordOf] at hw
      rw [hw, mul_inv_cancel_left]
  choose t ht using hstep
  have halt : ∀ n : ℕ, fac (t n) ≠ fac (t (n + 1)) := by
    intro n hf
    have hmul : r.1 (n + 2) = r.1 n * (gen (t n) * gen (t (n + 1))) := by
      rw [ht (n + 1), ht n, mul_assoc]
    have hd : wordDist S (r.1 n) (r.1 (n + 2)) = 2 := by rw [r.2]; omega
    rw [wordDist_eq, hmul, inv_mul_cancel_left] at hd
    rcases eq_or_eq_invGen hf with heq | heq
    · rw [← heq, gen_sq] at hd; simp [eval, gen, stepPerm, stepList] at hd
    · rw [heq, ← gen_inv, inv_mul_cancel] at hd; simp at hd
  let tStream : AltStream := ⟨t, halt⟩
  have hr : ∀ n : ℕ, r.1 n = r.1 0 * (stdRay tStream).1 n := by
    intro n
    induction n with
    | zero => simp [stdRay, prefList, wordOf]
    | succ n ih =>
      have hpref : prefList tStream (n + 1) = prefList tStream n ++ [t n] := by
        simp [prefList, List.range_succ, tStream]
      rw [ht n, ih]; simp [stdRay, hpref, wordOf_eq_map_prod, mul_assoc]
  rcases mul_stdRay_eventual (r.1 0) tStream with ⟨f, p, k₀, hf⟩
  exact ⟨f, p, k₀, fun n hn => (hr n).trans (hf n hn)⟩

theorem twoGP_prefList_eq_of_lt (f₁ f₂ : AltStream) {k m n : ℕ}
    (hk : ∀ i < k, f₁.1 i = f₂.1 i) (hdiff : f₁.1 k ≠ f₂.1 k)
    (hm : k < m) (hn : k < n) :
    twoGP (prefList f₁ m) (prefList f₂ n) ≤ 2 * k + 1 := by
  suffices ∀ (j c a b : ℕ),
      (∀ i < j, f₁.1 (c + i) = f₂.1 (c + i)) → f₁.1 (c + j) ≠ f₂.1 (c + j) →
      j < a → j < b →
      twoGP ((List.range' c a).map f₁.1) ((List.range' c b).map f₂.1) ≤ 2 * j + 1 by
    simpa [prefList, List.range_eq_range'] using this k 0 m n (by simpa using hk) (by simpa using hdiff) hm hn
  intro j
  induction j with
  | zero =>
    intro c a b _ hne ha hb
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [Nat.add_zero] at hne
        simp only [List.range'_succ, List.map_cons, twoGP, hne, ↓reduceIte]
        split_ifs <;> omega
  | succ j ih =>
    intro c a b hpre hne ha hb
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        have h0 : f₁.1 c = f₂.1 c := by simpa using hpre 0 (by omega)
        have hsub := ih (c + 1) a b
          (fun i hi => by rw [Nat.add_assoc, Nat.add_comm 1 i]; exact hpre (i + 1) (by omega))
          (by rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hne) (by omega) (by omega)
        simp only [List.range'_succ, List.map_cons, twoGP, h0, ↓reduceIte]; omega

theorem twoGP_prefList_ge (f₁ f₂ : AltStream) {k m n : ℕ}
    (hk : ∀ i < k, f₁.1 i = f₂.1 i) (hm : k ≤ m) (hn : k ≤ n) :
    2 * k ≤ twoGP (prefList f₁ m) (prefList f₂ n) := by
  suffices ∀ (j c a b : ℕ),
      (∀ i < j, f₁.1 (c + i) = f₂.1 (c + i)) → j ≤ a → j ≤ b →
      2 * j ≤ twoGP ((List.range' c a).map f₁.1) ((List.range' c b).map f₂.1) by
    simpa [prefList, List.range_eq_range'] using this k 0 m n (by simpa using hk) hm hn
  intro j
  induction j with
  | zero => intro _ _ _ _ _ _; omega
  | succ j ih =>
    intro c a b hpre ha hb
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        have h0 : f₁.1 c = f₂.1 c := by simpa using hpre 0 (by omega)
        have hsub := ih (c + 1) a b
          (fun i hi => by rw [Nat.add_assoc, Nat.add_comm 1 i]; exact hpre (i + 1) (by omega))
          (by omega) (by omega)
        simp only [List.range'_succ, List.map_cons, twoGP, h0, ↓reduceIte]; omega

theorem rayBoundedDist_stdRay_iff (f₁ f₂ : AltStream) :
    RayBoundedDist S (stdRay f₁) (stdRay f₂) ↔ f₁ = f₂ := by
  refine ⟨fun ⟨C, hC⟩ => Subtype.ext (funext fun k => ?_), fun h => ⟨0, fun n => by simp [h, wordDist_eq]⟩⟩
  classical
  by_contra hne
  have hex : ∃ k, f₁.1 k ≠ f₂.1 k := ⟨k, hne⟩
  let k₀ := Nat.find hex
  have hk₀ : f₁.1 k₀ ≠ f₂.1 k₀ := Nat.find_spec hex
  have hpre : ∀ i < k₀, f₁.1 i = f₂.1 i := fun i hi => of_not_not (Nat.find_min hex hi)
  let n := k₀ + C + 2
  have hgp := twoGP_prefList_eq_of_lt f₁ f₂ hpre hk₀ (m := n) (n := n) (by omega) (by omega)
  have hw := wordDist_wordOf (prefList_isAlt f₁ n) (prefList_isAlt f₂ n)
  simp only [prefList, List.length_map, List.length_range] at hw
  have hle : wordDist S (wordOf (prefList f₁ n)) (wordOf (prefList f₂ n)) ≤ C := hC n
  have hn_def : n = k₀ + C + 2 := rfl
  dsimp [prefList] at hgp hw hle
  zify at hgp hw hle hn_def; linarith

theorem rayBoundedDist_symm {r₁ r₂ : GeodesicRay S} (h : RayBoundedDist S r₁ r₂) :
    RayBoundedDist S r₂ r₁ := by
  rcases h with ⟨C, hC⟩
  refine ⟨C, fun n => ?_⟩
  have hsym : wordDist S (r₂.1 n) (r₁.1 n) = wordDist S (r₁.1 n) (r₂.1 n) := by
    rw [wordDist_eq, wordDist_eq]
    have hinv : ((r₁.1 n)⁻¹ * r₂.1 n)⁻¹ = (r₂.1 n)⁻¹ * r₁.1 n := by group
    rw [← hinv]
    set q := (r₁.1 n)⁻¹ * r₂.1 n
    conv_lhs => rw [← wordOf_eval q, wordOf_inv_eq]
    rw [eval_wordOf (isAlt_revInv (eval q).2)]; simp
  rw [hsym]; exact hC n

theorem rayBoundedDist_trans {r₁ r₂ r₃ : GeodesicRay S}
    (h₁₂ : RayBoundedDist S r₁ r₂) (h₂₃ : RayBoundedDist S r₂ r₃) : RayBoundedDist S r₁ r₃ := by
  rcases h₁₂ with ⟨C₁, h₁⟩; rcases h₂₃ with ⟨C₂, h₂⟩
  refine ⟨C₁ + C₂, fun n => ?_⟩
  have htri : wordDist S (r₁.1 n) (r₃.1 n) ≤
      wordDist S (r₁.1 n) (r₂.1 n) + wordDist S (r₂.1 n) (r₃.1 n) := by
    let l₁ := (eval ((r₁.1 n)⁻¹ * r₂.1 n)).1.map gen
    let l₂ := (eval ((r₂.1 n)⁻¹ * r₃.1 n)).1.map gen
    refine Nat.sInf_le ⟨l₁ ++ l₂, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h <;>
        (rcases List.mem_map.mp h with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩)
    · simp [l₁, l₂, wordDist_eq]
    · simp [l₁, l₂, List.prod_append, ← wordOf_eq_map_prod, wordOf_eval, ← mul_assoc]
  exact htri.trans (Nat.add_le_add (h₁ n) (h₂ n))

theorem ray_boundedDist_shifted_stdRay {r : GeodesicRay S} {f : AltStream} (p k₀ : ℕ)
    (hr : ∀ n : ℕ, k₀ ≤ n → r.1 n = (stdRay f).1 (n + p - k₀)) :
    RayBoundedDist S r (stdRay f) := by
  let B := Finset.sup (Finset.range k₀) (fun n => wordDist S (r.1 n) ((stdRay f).1 n))
  refine ⟨max B (p + k₀), fun n => ?_⟩
  by_cases hn : n < k₀
  · exact (Finset.le_sup (f := fun m => wordDist S (r.1 m) ((stdRay f).1 m))
      (Finset.mem_range.mpr hn)).trans (le_max_left _ _)
  · rw [hr n (by omega), (stdRay f).2]
    have : max (n + p - k₀) n - min (n + p - k₀) n ≤ p + k₀ := by omega
    exact this.trans (le_max_right _ _)

theorem quot_eq_iff (r₁ r₂ : GeodesicRay S) :
    Quot.mk (RayBoundedDist S) r₁ = Quot.mk (RayBoundedDist S) r₂ ↔ RayBoundedDist S r₁ r₂ := by
  refine ⟨?_, Quot.sound⟩
  let rel : Quot (RayBoundedDist S) → Quot (RayBoundedDist S) → Prop :=
    Quot.lift (fun a => Quot.lift (fun b => RayBoundedDist S a b)
      (fun b₁ b₂ hb => propext ⟨fun h => rayBoundedDist_trans h hb,
        fun h => rayBoundedDist_trans h (rayBoundedDist_symm hb)⟩))
      (fun a₁ a₂ ha => funext fun q => Quot.inductionOn q fun b => propext
        ⟨fun h => rayBoundedDist_trans (rayBoundedDist_symm ha) h,
         fun h => rayBoundedDist_trans ha h⟩)
  intro h
  have hr : rel (Quot.mk _ r₁) (Quot.mk _ r₁) := ⟨0, fun n => by simp [wordDist_eq]⟩
  have hr' : rel (Quot.mk _ r₁) (Quot.mk _ r₂) := h ▸ hr
  exact hr'

def toBdryFun (f : AltStream) : GromovBoundary S := Quot.mk (RayBoundedDist S) (stdRay f)

noncomputable def toBdryEquiv : AltStream ≃ GromovBoundary S :=
  Equiv.ofBijective toBdryFun
    ⟨fun f₁ f₂ h => (rayBoundedDist_stdRay_iff f₁ f₂).mp ((quot_eq_iff _ _).mp h),
     fun ξ => by
      refine Quot.inductionOn ξ fun r => ?_
      rcases ray_eq_shifted_stdRay r with ⟨f, p, k₀, hr⟩
      exact ⟨f, (Quot.sound (ray_boundedDist_shifted_stdRay p k₀ hr)).symm⟩⟩

theorem ray_of_toBdry {r : GeodesicRay S} {f : AltStream}
    (h : Quot.mk (RayBoundedDist S) r = toBdryEquiv f) :
    ∃ p k₀ : ℕ, ∀ n : ℕ, k₀ ≤ n → r.1 n = (stdRay f).1 (n + p - k₀) := by
  rcases ray_eq_shifted_stdRay r with ⟨f', p, k₀, hr⟩
  have hbd : RayBoundedDist S (stdRay f') (stdRay f) :=
    rayBoundedDist_trans (rayBoundedDist_symm (ray_boundedDist_shifted_stdRay p k₀ hr))
      ((quot_eq_iff _ _).mp h)
  have hff : f' = f := (rayBoundedDist_stdRay_iff f' f).mp hbd
  subst hff; exact ⟨p, k₀, hr⟩

/-! ### 5. Homeomorphism `AltStream ≃ₜ GromovBoundary S` and infinite boundary -/

theorem isOpen_altStream_iff (V : Set AltStream) :
    IsOpen V ↔ ∀ f ∈ V, ∃ k : ℕ, ∀ f' : AltStream, (∀ i < k, f'.1 i = f.1 i) → f' ∈ V := by
  rw [isOpen_induced_iff]
  refine ⟨fun ⟨W, hW, hpre⟩ f hf => ?_, fun h => ?_⟩
  · rw [← hpre] at hf
    rw [isOpen_pi_iff] at hW
    rcases hW f.1 hf with ⟨I, u, hu, hsub⟩
    refine ⟨I.sup id + 1, fun f' hf' => ?_⟩
    rw [← hpre]; apply hsub
    intro i hi
    have hlt : i < I.sup id + 1 :=
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    rw [hf' i hlt]; exact (hu i hi).2
  · refine ⟨{g : ℕ → Gen | ∃ f ∈ V, ∃ k : ℕ,
        (∀ f' : AltStream, (∀ i < k, f'.1 i = f.1 i) → f' ∈ V) ∧ ∀ i < k, g i = f.1 i}, ?_, ?_⟩
    · rw [isOpen_pi_iff]
      rintro g ⟨f, hf, k, hk, hgf⟩
      refine ⟨Finset.range k, fun i => {f.1 i}, fun i _ => ⟨isOpen_discrete _, hgf i (Finset.mem_range.mp ‹_›)⟩, ?_⟩
      intro g' hg'
      exact ⟨f, hf, k, hk, fun i hi => hg' i (Finset.mem_range.mpr hi)⟩
    · ext f
      refine ⟨fun ⟨f₀, _, k, hk, hff⟩ => hk f hff, fun hf => ?_⟩
      rcases h f hf with ⟨k, hk⟩
      exact ⟨f, hf, k, hk, fun _ _ => rfl⟩

theorem gromovBoundary_isOpen_iff (U : Set (GromovBoundary S)) :
    @IsOpen (GromovBoundary S) (gromovBoundaryTopology S) U ↔ IsOpen (toBdryEquiv ⁻¹' U) := by
  let genSet : Set (Set (GromovBoundary S)) :=
    {W | ∀ ξ ∈ W, ∃ R : ℝ, ∀ η : GromovBoundary S,
      (∃ r₁ r₂ : GeodesicRay S,
        Quot.mk (RayBoundedDist S) r₁ = ξ ∧
        Quot.mk (RayBoundedDist S) r₂ = η ∧
        ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → R ≤ gromovProd S 1 (r₁.1 m) (r₂.1 n)) → η ∈ W}
  have hmem : ∀ W : Set (GromovBoundary S), W ∈ genSet ↔ IsOpen (toBdryEquiv ⁻¹' W) := by
    intro W
    rw [isOpen_altStream_iff]
    refine ⟨fun hW f hf => ?_, fun hW ξ hξ => ?_⟩
    · rcases hW (toBdryEquiv f) hf with ⟨R, hR⟩
      let k := Nat.ceil (max R 0)
      refine ⟨k, fun f' hf' => hR (toBdryEquiv f') ⟨stdRay f, stdRay f', rfl, rfl, k, ?_⟩⟩
      intro m n hm hn
      have hgp := twoGP_prefList_ge f f' (fun i hi => (hf' i hi).symm) hm hn
      have heval : ∀ g : AltStream, ∀ j, (eval ((stdRay g).1 j)).1 = prefList g j :=
        fun g j => eval_wordOf (prefList_isAlt g j)
      rw [gromovProd_one_eq, heval, heval]
      have hkR : R ≤ (k : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
      have hgp' : (2 * k : ℝ) ≤ (twoGP (prefList f m) (prefList f' n) : ℝ) := by exact_mod_cast hgp
      linarith
    · let f := toBdryEquiv.symm ξ
      have hξf : toBdryEquiv f = ξ := toBdryEquiv.apply_symm_apply ξ
      rcases hW f (by simpa [hξf] using hξ) with ⟨k, hk⟩
      refine ⟨(k : ℝ) + 1, fun η ⟨r₁, r₂, hr₁, hr₂, N, hN⟩ => ?_⟩
      let f' := toBdryEquiv.symm η
      have hηf : toBdryEquiv f' = η := toBdryEquiv.apply_symm_apply η
      rw [← hηf]
      apply hk f'
      intro i hi
      classical
      by_contra hne
      have hex : ∃ j, f.1 j ≠ f'.1 j := ⟨i, fun h => hne h.symm⟩
      let j₀ := Nat.find hex
      have hj₀ : f.1 j₀ ≠ f'.1 j₀ := Nat.find_spec hex
      have hpre : ∀ j < j₀, f.1 j = f'.1 j := fun j hj => of_not_not (Nat.find_min hex hj)
      have hjle : j₀ < k := lt_of_le_of_lt (Nat.find_min' hex (fun h => hne h.symm)) hi
      rcases ray_of_toBdry (hr₁.trans hξf.symm) with ⟨p₁, k₁, hsh₁⟩
      rcases ray_of_toBdry (hr₂.trans hηf.symm) with ⟨p₂, k₂, hsh₂⟩
      let M := N + k₁ + k₂ + k + 2
      have hbound := hN M M (by omega) (by omega)
      rw [hsh₁ M (by omega), hsh₂ M (by omega), gromovProd_one_eq] at hbound
      dsimp [stdRay] at hbound
      rw [eval_wordOf (prefList_isAlt f _), eval_wordOf (prefList_isAlt f' _)] at hbound
      have hup := twoGP_prefList_eq_of_lt f f' hpre hj₀
        (m := M + p₁ - k₁) (n := M + p₂ - k₂) (by omega) (by omega)
      have hup' : (twoGP (prefList f (M + p₁ - k₁)) (prefList f' (M + p₂ - k₂)) : ℝ) ≤
          2 * (j₀ : ℝ) + 1 := by exact_mod_cast hup
      have hjk : (j₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjle
      linarith
  refine ⟨fun h => ?_, fun h => TopologicalSpace.isOpen_generateFrom_of_mem ((hmem U).mpr h)⟩
  induction h with
  | basic W hW => exact (hmem W).mp hW
  | univ => exact isOpen_univ
  | inter W₁ W₂ _ _ ih₁ ih₂ => exact ih₁.inter ih₂
  | sUnion S' _ ih =>
    rw [preimage_sUnion]; exact isOpen_biUnion ih

def nextGen (x : Gen) (b : Bool) : Gen :=
  match fac x, b with
  | false, false => .b1
  | false, true => .b2
  | true, false => .a1
  | true, true => .a2

theorem fac_nextGen (x : Gen) (b : Bool) : fac (nextGen x b) ≠ fac x := by
  cases x <;> cases b <;> simp [nextGen, fac]

def bitOfGen : Gen → Bool
  | .a1 | .b1 => false
  | .a2 | .b2 => true

theorem nextGen_bitOfGen {x y : Gen} (h : fac x ≠ fac y) : nextGen x (bitOfGen y) = y := by
  cases x <;> cases y <;> simp_all [nextGen, bitOfGen, fac]

theorem bitOfGen_nextGen (x : Gen) (b : Bool) : bitOfGen (nextGen x b) = b := by
  cases x <;> cases b <;> rfl

def encodeSeq (g₀ : Gen) (ε : ℕ → Bool) : ℕ → Gen
  | 0 => g₀
  | n + 1 => nextGen (encodeSeq g₀ ε n) (ε n)

def encodeEquiv : (Gen × (ℕ → Bool)) ≃ AltStream where
  toFun p := ⟨encodeSeq p.1 p.2, fun n => (fac_nextGen _ _).symm⟩
  invFun f := (f.1 0, fun n => bitOfGen (f.1 (n + 1)))
  left_inv := fun ⟨g₀, ε⟩ => by
    ext
    · rfl
    · rename_i n; exact bitOfGen_nextGen _ _
  right_inv f := Subtype.ext (funext fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      have ih' : encodeSeq (f.1 0) (fun k => bitOfGen (f.1 (k + 1))) n = f.1 n := ih
      change nextGen (encodeSeq (f.1 0) (fun k => bitOfGen (f.1 (k + 1))) n) (bitOfGen (f.1 (n + 1))) = f.1 (n + 1)
      rw [ih']; exact nextGen_bitOfGen (f.2 n))

theorem encodeSeq_continuous (n : ℕ) : Continuous (fun p : Gen × (ℕ → Bool) => encodeSeq p.1 p.2 n) := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih =>
    have h2 : Continuous (fun p : Gen × (ℕ → Bool) => p.2 n) :=
      (continuous_apply n).comp continuous_snd
    have hng : Continuous (fun q : Gen × Bool => nextGen q.1 q.2) := continuous_of_discreteTopology
    exact hng.comp (ih.prodMk h2)

def encodeHomeo : (Gen × (ℕ → Bool)) ≃ₜ AltStream where
  toEquiv := encodeEquiv
  continuous_toFun := Continuous.subtype_mk (continuous_pi encodeSeq_continuous) _
  continuous_invFun := by
    refine Continuous.prodMk ((continuous_apply 0).comp continuous_subtype_val) (continuous_pi fun n => ?_)
    exact (continuous_of_discreteTopology (f := bitOfGen)).comp
      ((continuous_apply (n + 1)).comp continuous_subtype_val)

theorem infinite_gromovBoundary : Infinite (GromovBoundary S) := by
  exact Infinite.of_injective (fun k : ℕ => toBdryEquiv (encodeEquiv (.a1, fun n => decide (n = k))))
    (fun k₁ k₂ h => by
      have hp := encodeEquiv.injective (toBdryEquiv.injective h)
      have hfn := congrArg (fun p : Gen × (ℕ → Bool) => p.2 k₁) hp
      simpa using hfn.symm)

/-! ### 6. Critical exponent `criticalExponent S = Real.log 2` -/

def encodeWord (g₀ : Gen) : List Bool → List Gen
  | [] => [g₀]
  | b :: bs =>
    let rest := encodeWord (nextGen g₀ b) bs
    g₀ :: rest

theorem encodeWord_isAlt (g₀ : Gen) : ∀ bs : List Bool, IsAlt (encodeWord g₀ bs)
  | [] => trivial
  | [b] => ⟨(fac_nextGen g₀ b).symm, trivial⟩
  | b :: b' :: bs => ⟨(fac_nextGen g₀ b).symm, encodeWord_isAlt (nextGen g₀ b) (b' :: bs)⟩

theorem encodeWord_length (g₀ : Gen) : ∀ bs : List Bool, (encodeWord g₀ bs).length = bs.length + 1
  | [] => rfl
  | b :: bs => by simp [encodeWord, encodeWord_length (nextGen g₀ b) bs]

def sphereEquiv (n : ℕ) : (Gen × (Fin n → Bool)) ≃ {g : G // wordDist S 1 g = n + 1} where
  toFun p := ⟨wordOf (encodeWord p.1 (List.ofFn p.2)), by
    rw [wordDist_eq, inv_one, one_mul, eval_wordOf (encodeWord_isAlt _ _),
      encodeWord_length, List.length_ofFn]⟩
  invFun g :=
    let l := (eval g.1).1
    (l.headD .a1, fun i => bitOfGen (l.tail.getD i.1 .a1))
  left_inv := fun ⟨g₀, v⟩ => by
    have hdec : ∀ (x : Gen) (bs : List Bool), (encodeWord x bs).tail.map bitOfGen = bs := by
      intro x bs
      induction bs generalizing x with
      | nil => rfl
      | cons b bs ih =>
        cases bs with
        | nil => simp [encodeWord, bitOfGen_nextGen]
        | cons b' bs' =>
          have := ih (nextGen x b)
          simp only [encodeWord, List.tail_cons, List.map_cons, bitOfGen_nextGen]
          exact congrArg (b :: ·) this
    have hhead : ∀ (x : Gen) (bs : List Bool), (encodeWord x bs).headD .a1 = x := by
      intro x bs; cases bs <;> rfl
    apply Prod.ext
    · dsimp; rw [eval_wordOf (encodeWord_isAlt _ _), hhead]
    · funext i
      dsimp
      rw [eval_wordOf (encodeWord_isAlt _ _)]
      have hlen : i.1 < (encodeWord g₀ (List.ofFn v)).tail.length := by
        simp [encodeWord_length]
      have hm := congrArg (fun l : List Bool => l[i.1]?) (hdec g₀ (List.ofFn v))
      simp only [List.getElem?_map, List.getElem?_eq_getElem hlen, Option.map_some,
        List.getElem?_ofFn, dif_pos i.2, Option.some.injEq] at hm
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some, hm]
  right_inv := fun ⟨g, hg⟩ => by
    apply Subtype.ext
    have hl : (eval g).1.length = n + 1 := by simpa [wordDist_eq] using hg
    have hfn : List.ofFn (fun i : Fin n => bitOfGen ((eval g).1.tail.getD i.1 .a1)) =
        (eval g).1.tail.map bitOfGen := by
      apply List.ext_getElem (by simp [hl])
      intro i h1 h2
      have htl : i < (eval g).1.tail.length := by simp [hl] at h1 ⊢; omega
      simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl,
        Option.getD_some, List.getElem_map]
    have hrec : ∀ {l : List Gen}, IsAlt l → l ≠ [] →
        encodeWord (l.headD .a1) (l.tail.map bitOfGen) = l := by
      intro l halt hne
      induction l with
      | nil => exact (hne rfl).elim
      | cons x xs ih =>
        cases xs with
        | nil => rfl
        | cons y ys =>
          have := ih halt.tail (List.cons_ne_nil y ys)
          simp only [List.headD_cons, List.tail_cons, List.map_cons, encodeWord,
            nextGen_bitOfGen halt.1]
          exact congrArg (x :: ·) this
    dsimp
    rw [hfn, hrec (eval g).2 (by intro h; simp [h] at hl), wordOf_eval]

theorem summable_poincare_iff {s : ℝ} (_hs : 0 < s) :
    Summable (fun x : G => Real.exp (-s * (wordDist S 1 x : ℝ))) ↔ Real.log 2 < s := by
  let e : (Σ n : ℕ, {x : G // wordDist S 1 x = n}) ≃ G :=
    { toFun := fun p => p.2.1
      invFun := fun x => ⟨wordDist S 1 x, ⟨x, rfl⟩⟩
      left_inv := fun ⟨_, _, rfl⟩ => rfl
      right_inv := fun _ => rfl }
  have hfib : ∀ n : ℕ, Summable (fun x : {x : G // wordDist S 1 x = n} =>
      Real.exp (-s * (wordDist S 1 x.1 : ℝ))) := by
    intro n
    cases n with
    | zero =>
      have hsub : Subsingleton {x : G // wordDist S 1 x = 0} := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
        apply Subtype.ext
        have ha' : (eval a).1 = [] := List.eq_nil_of_length_eq_zero (by simpa [wordDist_eq] using ha)
        have hb' : (eval b).1 = [] := List.eq_nil_of_length_eq_zero (by simpa [wordDist_eq] using hb)
        calc a = wordOf (eval a).1 := (wordOf_eval a).symm
          _ = wordOf (eval b).1 := by rw [ha', hb']
          _ = b := wordOf_eval b⟩
      exact Summable.of_finite
    | succ m =>
      let _ : Fintype {x : G // wordDist S 1 x = m + 1} := Fintype.ofEquiv _ (sphereEquiv m)
      exact Summable.of_finite
  rw [← e.summable_iff]
  change Summable (fun p : Σ n : ℕ, {x : G // wordDist S 1 x = n} =>
      Real.exp (-s * (wordDist S 1 (e p) : ℝ))) ↔ _
  rw [summable_sigma_of_nonneg (fun _ => (Real.exp_pos _).le)]
  rw [and_iff_right (show ∀ x : ℕ, Summable (fun y : {z : G // wordDist S 1 z = x} =>
      Real.exp (-s * (wordDist S 1 (e ⟨x, y⟩) : ℝ))) from hfib)]
  have hslice : ∀ m : ℕ,
      (∑' x : {x : G // wordDist S 1 x = m + 1}, Real.exp (-s * (wordDist S 1 x.1 : ℝ))) =
        (4 * Real.exp (-s)) * (2 * Real.exp (-s)) ^ m := by
    intro m
    let _ : Fintype {x : G // wordDist S 1 x = m + 1} := Fintype.ofEquiv _ (sphereEquiv m)
    rw [tsum_fintype]
    have hconst : ∀ x : {x : G // wordDist S 1 x = m + 1},
        Real.exp (-s * (wordDist S 1 x.1 : ℝ)) = Real.exp (-s * ((m + 1 : ℕ) : ℝ)) :=
      fun x => by rw [x.2]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card {x : G // wordDist S 1 x = m + 1} = 4 * 2 ^ m := by
      rw [← Fintype.card_congr (sphereEquiv m), Fintype.card_prod, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]; rfl
    rw [hcard, nsmul_eq_mul]
    have hexp : Real.exp (-s * ((m + 1 : ℕ) : ℝ)) = Real.exp (-s) * (Real.exp (-s)) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp, mul_pow]; push_cast; ring
  rw [← summable_nat_add_iff 1]
  have hcongr : (fun m : ℕ => ∑' x : {x : G // wordDist S 1 x = m + 1},
      Real.exp (-s * (wordDist S 1 (e ⟨m + 1, x⟩) : ℝ))) =
      fun m : ℕ => (4 * Real.exp (-s)) * (2 * Real.exp (-s)) ^ m :=
    funext fun m => hslice m
  rw [hcongr]
  rw [summable_mul_left_iff (ne_of_gt (by positivity)),
    summable_geometric_iff_norm_lt_one, Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (Real.log_lt_iff_lt_exp (by norm_num)).mpr ?_
    calc (2 : ℝ) = 2 * (Real.exp (-s) * Real.exp s) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ = (2 * Real.exp (-s)) * Real.exp s := by ring
      _ < 1 * Real.exp s := mul_lt_mul_of_pos_right h (Real.exp_pos s)
      _ = Real.exp s := one_mul _
  · have hlt : (2 : ℝ) < Real.exp s := (Real.log_lt_iff_lt_exp (by norm_num)).mp h
    calc 2 * Real.exp (-s) < Real.exp s * Real.exp (-s) :=
          mul_lt_mul_of_pos_right hlt (Real.exp_pos (-s))
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem criticalExponent_eq : criticalExponent S = Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hset : {s : ℝ | 0 < s ∧ Summable (fun x : G => Real.exp (-s * (wordDist S 1 x : ℝ)))} =
      Set.Ioi (Real.log 2) := by
    ext s
    refine ⟨fun ⟨hs, hsum⟩ => (summable_poincare_iff hs).mp hsum,
      fun hs => ⟨hlog.trans hs, (summable_poincare_iff (hlog.trans hs)).mpr hs⟩⟩
  unfold criticalExponent
  rw [hset, csInf_Ioi]

/-! ### 7. Exact continuous cocycle and Busemann identity -/

theorem actGenStream_continuous (s : Gen) : Continuous (actGenStream s) := by
  rw [continuous_def]
  intro V hV
  rw [isOpen_altStream_iff] at hV ⊢
  intro f hf
  rcases hV (actGenStream s f) hf with ⟨k, hk⟩
  refine ⟨k + 2, fun f' hf' => hk (actGenStream s f') fun i hi => ?_⟩
  have h0 : f'.1 0 = f.1 0 := hf' 0 (by omega)
  dsimp [actGenStream]
  by_cases hfac : fac s = fac (f.1 0)
  · have hfac' : fac s = fac (f'.1 0) := by rwa [h0]
    simp only [hfac, ↓reduceDIte, h0]
    split_ifs
    · cases i with
      | zero => rfl
      | succ j => exact hf' (j + 1) (by omega)
    · exact hf' (i + 1) (by omega)
  · have hfac' : fac s ≠ fac (f'.1 0) := by rwa [h0]
    simp only [hfac, hfac', ↓reduceDIte]
    cases i with
    | zero => rfl
    | succ j => exact hf' j (by omega)

theorem cocycleGen_continuous (s : Gen) : Continuous (fun f : AltStream => cocycleGen s f) := by
  have h0 : Continuous (fun f : AltStream => f.1 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have hg : Continuous (fun x : Gen => (if fac s = fac x then if s = x then (0 : ℤ) else -1 else 1)) :=
    continuous_of_discreteTopology
  exact hg.comp h0

theorem toBdry_actGenStream (s : Gen) (f : AltStream) :
    toBdryEquiv (actGenStream s f) = boundaryAction S (gen s) (toBdryEquiv f) := by
  symm
  let r : GeodesicRay S :=
    ⟨fun n => gen s * (stdRay f).1 n, fun m n => by
      rw [wordDist_eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← wordDist_eq, (stdRay f).2]⟩
  change Quot.mk (RayBoundedDist S) r = Quot.mk (RayBoundedDist S) (stdRay (actGenStream s f))
  refine Quot.sound (ray_boundedDist_shifted_stdRay (Int.toNat (1 + cocycleGen s f)) 1 ?_)
  intro n hn
  have h := gen_mul_stdRay s f n hn
  have hc : -1 ≤ cocycleGen s f := by dsimp [cocycleGen]; split_ifs <;> omega
  convert h using 2; omega

def actList : List Gen → AltStream → AltStream
  | [], f => f
  | s :: xs, f => actGenStream s (actList xs f)

def cocycleList : List Gen → AltStream → ℤ
  | [], _ => 0
  | s :: xs, f => cocycleGen s (actList xs f) + cocycleList xs f

def cocycle (g : G) (f : AltStream) : ℤ := cocycleList (eval g).1 f

theorem actList_continuous : ∀ m : List Gen, Continuous (actList m)
  | [] => continuous_id
  | t :: ts => (actGenStream_continuous t).comp (actList_continuous ts)

theorem cocycleList_continuous : ∀ l : List Gen, Continuous (cocycleList l)
  | [] => continuous_const
  | s :: xs => ((cocycleGen_continuous s).comp (actList_continuous xs)).add (cocycleList_continuous xs)

theorem cocycle_continuous (g : G) : Continuous (cocycle g) := cocycleList_continuous _

theorem wordOf_mul_stdRay : ∀ (l : List Gen) (f : AltStream) (n : ℕ), l.length ≤ n →
    wordOf l * (stdRay f).1 n =
      (stdRay (actList l f)).1 (Int.toNat ((n : ℤ) + cocycleList l f))
  | [], f, n, _ => by simp [wordOf, actList, cocycleList]
  | s :: xs, f, n, hn => by
    have hbound : ∀ m : List Gen, -(m.length : ℤ) ≤ cocycleList m f := by
      intro m; induction m with
      | nil => simp [cocycleList]
      | cons t ts ih =>
        have hc : -1 ≤ cocycleGen t (actList ts f) := by dsimp [cocycleGen]; split_ifs <;> omega
        simp only [cocycleList, List.length_cons]; push_cast; linarith
    have hxs := hbound xs
    have hpos : 1 ≤ Int.toNat ((n : ℤ) + cocycleList xs f) := by
      simp only [List.length_cons] at hn; omega
    simp only [wordOf, mul_assoc, wordOf_mul_stdRay xs f n (by simp at hn; omega)]
    rw [gen_mul_stdRay s (actList xs f) _ hpos]
    simp only [actList, cocycleList]
    refine congrArg (stdRay (actGenStream s (actList xs f))).1 (Int.ofNat.inj ?_)
    have hc : -1 ≤ cocycleGen s (actList xs f) := by dsimp [cocycleGen]; split_ifs <;> omega
    simp only [List.length_cons] at hn
    set c1 := cocycleGen s (actList xs f); set c2 := cocycleList xs f
    have h1 : (0 : ℤ) ≤ (n : ℤ) + c2 := by linarith
    have h2 : (0 : ℤ) ≤ (Int.toNat ((n : ℤ) + c2) : ℤ) + c1 := by
      rw [Int.toNat_of_nonneg h1]; linarith
    change ((Int.toNat ((Int.toNat ((n : ℤ) + c2) : ℤ) + c1) : ℕ) : ℤ) =
      ((Int.toNat ((n : ℤ) + (c1 + c2)) : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg (by linarith)]
    ring

theorem busemann_eq (g : G) (f : AltStream) :
    busemannInf S (toBdryEquiv f) g⁻¹ 1 = (cocycle g f : ℝ) ∧
    busemannSup S (toBdryEquiv f) g⁻¹ 1 = (cocycle g f : ℝ) := by
  have hev : ∀ r : GeodesicRay S, Quot.mk (RayBoundedDist S) r = toBdryEquiv f →
      ∀ᶠ n : ℕ in atTop,
        (wordDist S (r.1 n) g⁻¹ : ℝ) - (wordDist S (r.1 n) 1 : ℝ) = (cocycle g f : ℝ) := by
    intro r hr
    rcases ray_of_toBdry hr with ⟨p, k₀, hsh⟩
    refine eventually_atTop.mpr ⟨k₀ + (eval g).1.length + 1, fun n hn => ?_⟩
    rw [hsh n (by omega)]
    set m := n + p - k₀
    have hm : (eval g).1.length ≤ m := by omega
    have hd1 : wordDist S ((stdRay f).1 m) 1 = m := by
      simpa [stdRay, prefList, wordOf] using (stdRay f).2 m 0
    have hdg : wordDist S ((stdRay f).1 m) g⁻¹ = Int.toNat ((m : ℤ) + cocycle g f) := by
      have hsym : wordDist S ((stdRay f).1 m) g⁻¹ = wordDist S 1 (g * (stdRay f).1 m) := by
        rw [wordDist_eq, wordDist_eq]
        have hinv : (((stdRay f).1 m)⁻¹ * g⁻¹)⁻¹ = 1⁻¹ * (g * (stdRay f).1 m) := by group
        rw [← hinv]
        set q := ((stdRay f).1 m)⁻¹ * g⁻¹
        have hq : q⁻¹ = wordOf ((eval q).1.reverse.map invGen) := by
          conv_lhs => rw [← wordOf_eval q]
          exact wordOf_inv_eq _
        rw [hq, eval_wordOf (isAlt_revInv (eval q).2)]; simp
      rw [hsym]
      conv_lhs => rw [← wordOf_eval g]
      rw [wordOf_mul_stdRay (eval g).1 f m hm]
      have h0 := (stdRay (actList (eval g).1 f)).2 0 (Int.toNat ((m : ℤ) + cocycle g f))
      simp only [max_eq_right (Nat.zero_le _), min_eq_left (Nat.zero_le _), Nat.sub_zero] at h0
      have h00 : (stdRay (actList (eval g).1 f)).1 0 = 1 := rfl
      rw [h00] at h0; exact h0
    rw [hdg, hd1]
    have hbound : ∀ l : List Gen, -(l.length : ℤ) ≤ cocycleList l f := by
      intro l; induction l with
      | nil => simp [cocycleList]
      | cons t ts ih =>
        have hc : -1 ≤ cocycleGen t (actList ts f) := by dsimp [cocycleGen]; split_ifs <;> omega
        simp only [cocycleList, List.length_cons]; push_cast; linarith
    have hnn : 0 ≤ (m : ℤ) + cocycle g f := by
      have := hbound (eval g).1; dsimp [cocycle]; omega
    have hnat : ((Int.toNat ((m : ℤ) + cocycle g f) : ℕ) : ℤ) = (m : ℤ) + cocycle g f :=
      Int.toNat_of_nonneg hnn
    have hreal : ((Int.toNat ((m : ℤ) + cocycle g f) : ℕ) : ℝ) = (m : ℝ) + (cocycle g f : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hev_sSup : ∀ r : GeodesicRay S, Quot.mk (RayBoundedDist S) r = toBdryEquiv f →
      sSup {b : ℝ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        b ≤ (wordDist S (r.1 n) g⁻¹ : ℝ) - (wordDist S (r.1 n) 1 : ℝ)} = (cocycle g f : ℝ) := by
    intro r hr
    rcases eventually_atTop.mp (hev r hr) with ⟨N₀, hN₀⟩
    have hset : {b : ℝ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        b ≤ (wordDist S (r.1 n) g⁻¹ : ℝ) - (wordDist S (r.1 n) 1 : ℝ)} =
        Set.Iic (cocycle g f : ℝ) := by
      ext b; refine ⟨fun ⟨N, hN⟩ => ?_, fun hb => ⟨N₀, fun n hn => by rwa [hN₀ n hn]⟩⟩
      simpa [hN₀ (max N N₀) (le_max_right _ _)] using hN (max N N₀) (le_max_left _ _)
    rw [hset, csSup_Iic]
  have hev_sInf : ∀ r : GeodesicRay S, Quot.mk (RayBoundedDist S) r = toBdryEquiv f →
      sInf {b : ℝ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (wordDist S (r.1 n) g⁻¹ : ℝ) - (wordDist S (r.1 n) 1 : ℝ) ≤ b} = (cocycle g f : ℝ) := by
    intro r hr
    rcases eventually_atTop.mp (hev r hr) with ⟨N₀, hN₀⟩
    have hset : {b : ℝ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (wordDist S (r.1 n) g⁻¹ : ℝ) - (wordDist S (r.1 n) 1 : ℝ) ≤ b} =
        Set.Ici (cocycle g f : ℝ) := by
      ext b; refine ⟨fun ⟨N, hN⟩ => ?_, fun hb => ⟨N₀, fun n hn => by rwa [hN₀ n hn]⟩⟩
      simpa [hN₀ (max N N₀) (le_max_right _ _)] using hN (max N N₀) (le_max_left _ _)
    rw [hset, csInf_Ici]
  have hset_inf : {t : ℝ | ∃ r : GeodesicRay S, Quot.mk (RayBoundedDist S) r = toBdryEquiv f ∧
      sSup {b : ℝ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        b ≤ (wordDist S (r.1 n) g⁻¹ : ℝ) - (wordDist S (r.1 n) 1 : ℝ)} = t} =
      {(cocycle g f : ℝ)} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨r, hr, ht⟩ => ht.symm.trans (hev_sSup r hr),
      fun ht => ⟨stdRay f, rfl, (hev_sSup (stdRay f) rfl).trans ht.symm⟩⟩
  have hset_sup : {t : ℝ | ∃ r : GeodesicRay S, Quot.mk (RayBoundedDist S) r = toBdryEquiv f ∧
      sInf {b : ℝ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (wordDist S (r.1 n) g⁻¹ : ℝ) - (wordDist S (r.1 n) 1 : ℝ) ≤ b} = t} =
      {(cocycle g f : ℝ)} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨r, hr, ht⟩ => ht.symm.trans (hev_sInf r hr),
      fun ht => ⟨stdRay f, rfl, (hev_sInf (stdRay f) rfl).trans ht.symm⟩⟩
  exact ⟨by rw [busemannInf, hset_inf, csInf_singleton], by rw [busemannSup, hset_sup, csSup_singleton]⟩

/-! ### 8. Patterson-Sullivan conformal measure and everywhere continuous Radon-Nikodym derivative -/

noncomputable def muBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure muBool := by
  refine ⟨?_⟩
  simp only [muBool, Measure.smul_apply, Measure.coe_add, Pi.add_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, one_div]
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

noncomputable def muGen : Measure Gen :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac .a1 + Measure.dirac .a2 + Measure.dirac .b1 + Measure.dirac .b2)

instance : IsProbabilityMeasure muGen := by
  refine ⟨?_⟩
  simp only [muGen, Measure.smul_apply, Measure.coe_add, Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_div]
  rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

noncomputable def muStream : Measure AltStream :=
  Measure.map encodeHomeo (muGen.prod (Measure.infinitePi (fun _ : ℕ => muBool)))

instance : IsProbabilityMeasure muStream :=
  Measure.isProbabilityMeasure_map encodeHomeo.continuous.measurable.aemeasurable

def cyl (l : List Gen) : Set AltStream :=
  {f : AltStream | ∀ i : Fin l.length, f.1 i.1 = l[i.1]}

theorem isOpen_cyl (l : List Gen) : IsOpen (cyl l) := by
  rw [isOpen_altStream_iff]
  intro f hf
  exact ⟨l.length, fun f' hf' i => (hf' i.1 i.2).trans (hf i)⟩

theorem muStream_cyl_cons (x : Gen) (xs : List Gen) (halt : IsAlt (x :: xs)) :
    muStream (cyl (x :: xs)) = (1 / 4 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ xs.length := by
  have hmeas : MeasurableSet (cyl (x :: xs)) := (isOpen_cyl _).measurableSet
  unfold muStream
  rw [Measure.map_apply encodeHomeo.continuous.measurable hmeas]
  let bits : ℕ → Bool := fun i =>
    if h : i < xs.length then bitOfGen (xs[i]'h) else false
  have hpre : encodeHomeo ⁻¹' cyl (x :: xs) =
      ({x} : Set Gen) ×ˢ ((Finset.range xs.length : Set ℕ).pi fun i => {bits i}) := by
    ext ⟨g₀, ε⟩
    simp only [mem_preimage, cyl, Set.mem_ofPred_eq, mem_prod, mem_singleton_iff, Set.mem_pi,
      Finset.mem_coe, Finset.mem_range]
    refine ⟨fun h => ?_, fun ⟨hg, hε⟩ i => ?_⟩
    · have hg : g₀ = x := by simpa [encodeHomeo, encodeEquiv, encodeSeq] using h ⟨0, by simp⟩
      refine ⟨hg, fun i hi => ?_⟩
      have hcur : encodeSeq g₀ ε (i + 1) = xs[i]'hi := by
        simpa [encodeHomeo, encodeEquiv] using h ⟨i + 1, by simp [hi]⟩
      dsimp [encodeSeq] at hcur
      have hbit := congrArg bitOfGen hcur
      rw [bitOfGen_nextGen] at hbit
      simp only [bits, dif_pos hi, hbit]
    · subst hg
      obtain ⟨j, hj⟩ := i
      induction j with
      | zero => rfl
      | succ j ih =>
        have hjlt : j < xs.length := by simp at hj; omega
        have hprev : encodeSeq g₀ ε j = (g₀ :: xs)[j]'(by simp; omega) := ih (by simp; omega)
        have hchain : fac ((g₀ :: xs)[j]'(by simp; omega)) ≠ fac (xs[j]'hjlt) := by
          have haux : ∀ (k : ℕ) (a : Gen) (l : List Gen) (hk : k < l.length),
              IsAlt (a :: l) → fac ((a :: l)[k]'(Nat.lt_succ_of_lt hk)) ≠ fac (l[k]'hk) := by
            intro k; induction k with
            | zero => intro a l hk ha; cases l with | nil => simp at hk | cons y ys => exact ha.1
            | succ m ihm =>
              intro a l hk ha; cases l with
              | nil => simp at hk
              | cons y ys => exact ihm y ys (Nat.lt_of_succ_lt_succ hk) ha.tail
          exact haux j g₀ xs hjlt halt
        change nextGen (encodeSeq g₀ ε j) (ε j) = xs[j]'hjlt
        rw [hprev, hε j hjlt]; simp only [bits, dif_pos hjlt]
        exact nextGen_bitOfGen hchain
  rw [hpre, Measure.prod_prod]
  have hgx : muGen {x} = 1 / 4 := by
    cases x <;> simp [muGen]
  have hpi : Measure.infinitePi (fun _ : ℕ => muBool)
      ((Finset.range xs.length : Set ℕ).pi fun i => {bits i}) = (1 / 2 : ℝ≥0∞) ^ xs.length := by
    rw [Measure.infinitePi_pi _ (fun i _ => MeasurableSet.singleton _)]
    have hb : ∀ b : Bool, muBool {b} = 1 / 2 := fun b => by cases b <;> simp [muBool]
    simp [hb]
  rw [hgx, hpi]

theorem muStream_cyl_cons_zero (x : Gen) (xs : List Gen) (hh : ¬ IsAlt (x :: xs)) :
    muStream (cyl (x :: xs)) = 0 := by
  have hempty : cyl (x :: xs) = ∅ := by
    ext f
    simp only [cyl, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hf
    apply hh
    have heq : x :: xs = prefList f (xs.length + 1) :=
      List.ext_getElem (by simp [prefList]) fun i h1 h2 => by
        simpa [prefList] using (hf ⟨i, h1⟩).symm
    rw [heq]; exact prefList_isAlt f _
  simp [hempty]

private theorem actGenStream_head (t : Gen) (f : AltStream) :
    (actGenStream t f).1 0 =
      (if fac t = fac (f.1 0) then (if t = f.1 0 then invGen t else f.1 1) else t) := by
  dsimp [actGenStream]; split_ifs <;> rfl

theorem map_actGenStream (s : Gen) :
    Measure.map (actGenStream (invGen s)) muStream =
      muStream.withDensity (fun f => ENNReal.ofReal ((2 : ℝ) ^ (-cocycleGen s f))) := by
  have hact_inv : ∀ f : AltStream, actGenStream s (actGenStream (invGen s) f) = f := by
    intro f; ext n
    have h0 := f.2 0
    cases n with
    | zero =>
      generalize hx : f.1 0 = x at h0 ⊢
      generalize hy : f.1 1 = y at h0 ⊢
      cases s <;> cases x <;> cases y <;> simp_all [actGenStream, fac, invGen]
    | succ m =>
      generalize hx : f.1 0 = x at h0 ⊢
      generalize hy : f.1 1 = y at h0 ⊢
      cases m <;> cases s <;> cases x <;> cases y <;> simp_all [actGenStream, fac, invGen]
  let C : Set (Set AltStream) := {E | ∃ l : List Gen, E = cyl l}
  have hpi : IsPiSystem C := by
    rintro _ ⟨l₁, rfl⟩ _ ⟨l₂, rfl⟩ ⟨f, hf₁, hf₂⟩
    by_cases hle : l₁.length ≤ l₂.length
    · refine ⟨l₂, Set.ext fun g => ⟨fun hg => hg.2, fun hg => ⟨fun i => ?_, hg⟩⟩⟩
      have : l₁[i.1] = l₂[i.1]'(lt_of_lt_of_le i.2 hle) :=
        (hf₁ i).symm.trans (hf₂ ⟨i.1, lt_of_lt_of_le i.2 hle⟩)
      rw [this]; exact hg ⟨i.1, lt_of_lt_of_le i.2 hle⟩
    · refine ⟨l₁, Set.ext fun g => ⟨fun hg => hg.1, fun hg => ⟨hg, fun i => ?_⟩⟩⟩
      have hlt : i.1 < l₁.length := by omega
      have : l₂[i.1] = l₁[i.1]'hlt := (hf₂ i).symm.trans (hf₁ ⟨i.1, hlt⟩)
      rw [this]; exact hg ⟨i.1, hlt⟩
  have : Countable (List Gen) := inferInstance
  have hC_cnt : C.Countable := by
    refine (Set.countable_range cyl).mono ?_
    rintro _ ⟨l, rfl⟩; exact ⟨l, rfl⟩
  have htop_eq : (inferInstance : TopologicalSpace AltStream) = TopologicalSpace.generateFrom C := by
    apply le_antisymm
    · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
      rintro _ ⟨l, rfl⟩; exact isOpen_cyl l
    · intro V hV
      rw [isOpen_altStream_iff] at hV
      have hU : V = ⋃ f : V, cyl (prefList f.1 (Classical.choose (hV f.1 f.2))) := by
        ext g; simp only [mem_iUnion]
        refine ⟨fun hg => ⟨⟨g, hg⟩, fun i => ?_⟩, fun ⟨⟨f, hf⟩, hgf⟩ => ?_⟩
        · dsimp [cyl] at i ⊢
          have h1 : (prefList g (Classical.choose (hV g hg)))[i.1] = g.1 i.1 := by
            simp only [prefList, List.getElem_map, List.getElem_range]
          exact h1.symm
        · exact (Classical.choose_spec (hV f hf)) g fun i hi => by
            have hlt : i < (prefList f (Classical.choose (hV f hf))).length := by simp only [prefList, List.length_map, List.length_range]; exact hi
            have h1 := hgf ⟨i, hlt⟩
            have h2 : (prefList f (Classical.choose (hV f hf)))[i] = f.1 i := by
              simp only [prefList, List.getElem_map, List.getElem_range]
            exact h1.trans h2
      rw [hU]
      exact @isOpen_iUnion _ _ (TopologicalSpace.generateFrom C) _ fun f =>
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, rfl⟩
  have : SecondCountableTopology AltStream := ⟨⟨C, hC_cnt, htop_eq⟩⟩
  have hgen : (inferInstance : MeasurableSpace AltStream) = MeasurableSpace.generateFrom C := by
    rw [← borel_eq_generateFrom_of_subbasis htop_eq]
    exact BorelSpace.measurable_eq
  have hcyl_eq : ∀ (x : Gen) (xs : List Gen),
      Measure.map (actGenStream (invGen s)) muStream (cyl (x :: xs)) =
        muStream.withDensity (fun f => ENNReal.ofReal ((2 : ℝ) ^ (-cocycleGen s f)))
          (cyl (x :: xs)) := by
    intro x xs
    have hmeas : MeasurableSet (cyl (x :: xs)) := (isOpen_cyl _).measurableSet
    rw [Measure.map_apply (actGenStream_continuous _).measurable hmeas, withDensity_apply _ hmeas]
    have hconst : ∀ f ∈ cyl (x :: xs), cocycleGen s f =
        (if fac s = fac x then if s = x then 0 else -1 else 1) := by
      intro f hf
      have h0 : f.1 0 = x := hf ⟨0, by simp⟩
      simp [cocycleGen, h0]
    rw [setLIntegral_congr_fun hmeas (fun f hf => by rw [hconst f hf]), setLIntegral_const]
    by_cases halt : IsAlt (x :: xs)
    · rw [muStream_cyl_cons x xs halt]
      by_cases hfac : fac s = fac x
      · by_cases hsx : s = x
        · subst hsx
          have hpre : actGenStream (invGen s) ⁻¹' cyl (s :: xs) = cyl (invGen s :: xs) := by
            ext f
            refine ⟨fun hf i => ?_, fun hf i => ?_⟩
            · have hfx := hact_inv f
              obtain ⟨j, hj⟩ := i
              cases j with
              | zero =>
                change f.1 0 = invGen s
                have h0 : (actGenStream (invGen s) f).1 0 = s := hf ⟨0, by simp⟩
                rw [actGenStream_head] at h0
                have h01 := f.2 0
                revert h0 h01; generalize f.1 0 = q; generalize f.1 1 = r
                cases s <;> cases q <;> cases r <;> decide
              | succ m =>
                have h0 : (actGenStream (invGen s) f).1 0 = s := hf ⟨0, by simp⟩
                have hm : (actGenStream (invGen s) f).1 (m + 1) = xs[m]'(by simp at hj; omega) :=
                  hf ⟨m + 1, by simp at hj ⊢; omega⟩
                have hf0 : f.1 0 = invGen s := by
                  rw [actGenStream_head] at h0
                  have h01 := f.2 0
                  revert h0 h01; generalize f.1 0 = q; generalize f.1 1 = r
                  cases s <;> cases q <;> cases r <;> decide
                simpa [actGenStream, hf0] using hm
            · have hf0 : f.1 0 = invGen s := hf ⟨0, by simp⟩
              obtain ⟨j, hj⟩ := i
              cases j with
              | zero => simp [actGenStream, hf0]
              | succ m => simpa [actGenStream, hf0] using hf ⟨m + 1, by simp at hj ⊢; omega⟩
          have halt' : IsAlt (invGen s :: xs) := by
            cases xs with
            | nil => trivial
            | cons y ys => exact ⟨by simpa [fac_invGen] using halt.1, halt.2⟩
          rw [hpre, muStream_cyl_cons _ _ halt']
          simp [mul_comm]
        · have hs : s = invGen x := (eq_or_eq_invGen hfac).resolve_left hsx
          subst hs
          have hnsx : invGen x ≠ x := by cases x <;> decide
          simp only [fac_invGen, ↓reduceIte, hnsx, neg_neg, zpow_one]
          cases xs with
          | nil =>
            obtain ⟨y₁, y₂, hyne, hyiff⟩ :
                ∃ y₁ y₂ : Gen, y₁ ≠ y₂ ∧ ∀ y : Gen, fac y ≠ fac x ↔ y = y₁ ∨ y = y₂ := by
              cases x
              · exact ⟨.b1, .b2, by decide, fun y => by cases y <;> decide⟩
              · exact ⟨.b1, .b2, by decide, fun y => by cases y <;> decide⟩
              · exact ⟨.a1, .a2, by decide, fun y => by cases y <;> decide⟩
              · exact ⟨.a1, .a2, by decide, fun y => by cases y <;> decide⟩
            have hpre : actGenStream x ⁻¹' cyl [x] = cyl [y₁] ∪ cyl [y₂] := by
              ext f
              have h1cyl : ∀ (g : AltStream) (z : Gen), g ∈ cyl [z] ↔ g.1 0 = z := fun g z =>
                ⟨fun h => h ⟨0, by simp⟩, fun h ⟨j, hj⟩ => by have : j = 0 := Nat.lt_one_iff.mp hj; subst this; exact h⟩
              simp only [mem_preimage, mem_union, h1cyl, ← hyiff (f.1 0), actGenStream_head]
              have h01 := f.2 0
              revert h01; generalize f.1 0 = q; generalize f.1 1 = r
              cases x <;> cases q <;> cases r <;> decide
            have hdisj : Disjoint (cyl [y₁]) (cyl [y₂]) :=
              Set.disjoint_left.mpr fun f h1 h2 =>
                hyne ((h1 ⟨0, by simp⟩).symm.trans (h2 ⟨0, by simp⟩))
            rw [invGen_invGen, hpre, measure_union hdisj (isOpen_cyl _).measurableSet,
              muStream_cyl_cons y₁ [] trivial, muStream_cyl_cons y₂ [] trivial]
            simp only [List.length_nil, pow_zero, mul_one, ENNReal.ofReal_ofNat]
            calc (1 / 4 : ℝ≥0∞) + 1 / 4 = 2 * (1 / 4) := by rw [two_mul]
              _ = 2 * (1 / 4) := rfl
          | cons y ys =>
            have hpre : actGenStream x ⁻¹' cyl (x :: y :: ys) = cyl (y :: ys) := by
              ext f
              have hxy : fac x ≠ fac y := halt.1
              refine ⟨fun hf i => ?_, fun hf i => ?_⟩
              · have h0 : (actGenStream x f).1 0 = x := hf ⟨0, by simp⟩
                have h1 : (actGenStream x f).1 (i.1 + 1) = (y :: ys)[i.1] :=
                  hf ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
                have hfx : fac x ≠ fac (f.1 0) := by
                  rw [actGenStream_head] at h0; have h01 := f.2 0
                  revert h0 h01; generalize f.1 0 = q; generalize f.1 1 = r
                  cases x <;> cases q <;> cases r <;> decide
                simpa [actGenStream, hfx] using h1
              · have hf0 : f.1 0 = y := hf ⟨0, by simp⟩
                have hfx : fac x ≠ fac (f.1 0) := by rwa [hf0]
                obtain ⟨j, hj⟩ := i
                cases j with
                | zero => simp [actGenStream, hfx]
                | succ m =>
                  have hm : m < (y :: ys).length := by simp at hj ⊢; omega
                  simpa [actGenStream, hfx] using hf ⟨m, hm⟩
            rw [invGen_invGen, hpre, muStream_cyl_cons y ys halt.tail]
            simp only [ENNReal.ofReal_ofNat, List.length_cons, pow_succ]
            rw [mul_comm (2 : ℝ≥0∞), mul_assoc, mul_assoc]
            congr 1; rw [show (1 / 2 : ℝ≥0∞) * 2 = 1 from by
              simp [ENNReal.inv_mul_cancel], mul_one]
      · simp only [hfac, ↓reduceIte, zpow_neg_one]
        have hpre : actGenStream (invGen s) ⁻¹' cyl (x :: xs) = cyl (s :: x :: xs) := by
          ext f
          refine ⟨fun hf i => ?_, fun hf i => ?_⟩
          · obtain ⟨j, hj⟩ := i
            have h0 : (actGenStream (invGen s) f).1 0 = x := hf ⟨0, by simp⟩
            have hfs : f.1 0 = s := by
              rw [actGenStream_head] at h0; have h01 := f.2 0
              revert h0 h01 hfac; generalize f.1 0 = q; generalize f.1 1 = r
              cases s <;> cases x <;> cases q <;> cases r <;> decide
            cases j with
            | zero => exact hfs
            | succ m =>
              have hmlt : m < (x :: xs).length := by simp at hj ⊢; omega
              have hm := hf ⟨m, hmlt⟩
              have heq : invGen s ≠ f.1 0 := by rw [hfs]; cases s <;> decide
              have hff : fac (invGen s) = fac (f.1 0) := by rw [hfs, fac_invGen]
              simpa [actGenStream, hff, heq] using hm
          · have hfs : f.1 0 = s := hf ⟨0, by simp⟩
            have heq : invGen s ≠ f.1 0 := by rw [hfs]; cases s <;> decide
            have hff : fac (invGen s) = fac (f.1 0) := by rw [hfs, fac_invGen]
            have hilt : i.1 + 1 < (s :: x :: xs).length := Nat.succ_lt_succ i.2
            simpa [actGenStream, hff, heq] using hf ⟨i.1 + 1, hilt⟩
        rw [hpre, muStream_cyl_cons s (x :: xs) ⟨hfac, halt⟩]
        have hhalf : ENNReal.ofReal ((2 : ℝ)⁻¹) = 1 / 2 := by
          rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
        rw [hhalf, List.length_cons, pow_succ]; ring
    · rw [muStream_cyl_cons_zero x xs halt, mul_zero]
      have hempty : cyl (x :: xs) = ∅ := by
        ext f; simp only [mem_empty_iff_false, iff_false]
        intro hf; apply halt
        have heq : x :: xs = prefList f (xs.length + 1) :=
          List.ext_getElem (by simp [prefList]) fun i h1 _ => by
            simpa [prefList] using (hf ⟨i, h1⟩).symm
        rw [heq]; exact prefList_isAlt f _
      simp [hempty]
  have huniv : Measure.map (actGenStream (invGen s)) muStream Set.univ =
      muStream.withDensity (fun f => ENNReal.ofReal ((2 : ℝ) ^ (-cocycleGen s f))) Set.univ := by
    have hpart : (Set.univ : Set AltStream) =
        cyl [.a1] ∪ cyl [.a2] ∪ cyl [.b1] ∪ cyl [.b2] := by
      ext f
      have h1cyl : ∀ z : Gen, f ∈ cyl [z] ↔ f.1 0 = z := fun z =>
        ⟨fun h => h ⟨0, by simp⟩, fun h ⟨j, hj⟩ => by have : j = 0 := Nat.lt_one_iff.mp hj; subst this; exact h⟩
      simp only [mem_univ, mem_union, h1cyl, true_iff]
      cases f.1 0 <;> simp
    have hd : ∀ a b : Gen, a ≠ b → Disjoint (cyl [a]) (cyl [b]) := fun a b hab =>
      Set.disjoint_left.mpr fun f ha hb => hab ((ha ⟨0, by simp⟩).symm.trans (hb ⟨0, by simp⟩))
    have hm : ∀ a : Gen, MeasurableSet (cyl [a]) := fun a => (isOpen_cyl [a]).measurableSet
    have hsum : ∀ μ : Measure AltStream,
        μ Set.univ = μ (cyl [.a1]) + μ (cyl [.a2]) + μ (cyl [.b1]) + μ (cyl [.b2]) := by
      intro μ
      have h3 : Disjoint (cyl [.a1] ∪ cyl [.a2] ∪ cyl [.b1]) (cyl [.b2]) :=
        ((hd .a1 .b2 (by decide)).union_left (hd .a2 .b2 (by decide))).union_left (hd .b1 .b2 (by decide))
      have h2 : Disjoint (cyl [.a1] ∪ cyl [.a2]) (cyl [.b1]) :=
        (hd .a1 .b1 (by decide)).union_left (hd .a2 .b1 (by decide))
      have h1 : Disjoint (cyl [.a1]) (cyl [.a2]) := hd .a1 .a2 (by decide)
      rw [hpart, measure_union h3 (hm .b2), measure_union h2 (hm .b1), measure_union h1 (hm .a2)]
    rw [hsum, hsum, hcyl_eq, hcyl_eq, hcyl_eq, hcyl_eq]
  have : IsFiniteMeasure (Measure.map (actGenStream (invGen s)) muStream) :=
    ⟨by simp [Measure.map_apply (actGenStream_continuous _).measurable MeasurableSet.univ]⟩
  refine ext_of_generate_finite C hgen hpi (fun E hE => ?_) huniv
  rcases hE with ⟨l, rfl⟩
  cases l with
  | nil =>
    have : cyl [] = Set.univ := by ext f; simp [cyl]
    rw [this]; exact huniv
  | cons x xs => exact hcyl_eq x xs

theorem map_actList : ∀ l : List Gen,
    Measure.map (actList (l.reverse.map invGen)) muStream =
      muStream.withDensity (fun f => ENNReal.ofReal ((2 : ℝ) ^ (-cocycleList l f)))
  | [] => by simp [actList, cocycleList]
  | s :: xs => by
    have hcomp : ∀ m₁ m₂ : List Gen, actList (m₁ ++ m₂) = actList m₁ ∘ actList m₂ := by
      intro m₁ m₂; funext f; induction m₁ with
      | nil => rfl
      | cons t ts ih => change actGenStream t (actList (ts ++ m₂) f) = actGenStream t ((actList ts ∘ actList m₂) f); rw [ih]
    have hact_inv : ∀ t : Gen, ∀ f : AltStream, actGenStream t (actGenStream (invGen t) f) = f := by
      intro t f; ext n
      have h0 := f.2 0
      cases n with
      | zero =>
        generalize hx : f.1 0 = x at h0 ⊢; generalize hy : f.1 1 = y at h0 ⊢
        cases t <;> cases x <;> cases y <;> simp_all [actGenStream, fac, invGen]
      | succ m =>
        generalize hx : f.1 0 = x at h0 ⊢; generalize hy : f.1 1 = y at h0 ⊢
        cases m <;> cases t <;> cases x <;> cases y <;> simp_all [actGenStream, fac, invGen]
    have hlist_inv : ∀ m : List Gen, ∀ f : AltStream,
        actList m (actList (m.reverse.map invGen) f) = f := by
      intro m; induction m with
      | nil => intro _; rfl
      | cons t ts ih =>
        intro f
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, hcomp,
          Function.comp_apply, actList]
        rw [ih, hact_inv]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, hcomp, actList]
    rw [← Measure.map_map (actList_continuous _).measurable (actGenStream_continuous _).measurable,
      map_actGenStream s]
    ext E hE
    have hm1 := (actList_continuous (xs.reverse.map invGen)).measurable
    have hm2 : Measurable (fun f : AltStream =>
        ENNReal.ofReal ((2 : ℝ) ^ (-cocycleGen s f))) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_of_discreteTopology (f := fun z : ℤ => (2 : ℝ) ^ (-z))).comp
          (cocycleGen_continuous s)).measurable
    have hm3 : Measurable (fun f : AltStream =>
        ENNReal.ofReal ((2 : ℝ) ^ (-cocycleList xs f))) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_of_discreteTopology (f := fun z : ℤ => (2 : ℝ) ^ (-z))).comp
          (cocycleList_continuous xs)).measurable
    rw [Measure.map_apply hm1 hE, withDensity_apply _ (hm1 hE), withDensity_apply _ hE]
    let φ : AltStream → ℝ≥0∞ := fun f => ENNReal.ofReal ((2 : ℝ) ^ (-cocycleGen s (actList xs f)))
    have hφ : Measurable φ := hm2.comp (actList_continuous xs).measurable
    have hsub : ∫⁻ f in E, φ f ∂(Measure.map (actList (xs.reverse.map invGen)) muStream) =
        ∫⁻ f in actList (xs.reverse.map invGen) ⁻¹' E,
          ENNReal.ofReal ((2 : ℝ) ^ (-cocycleGen s f)) ∂muStream := by
      rw [Measure.restrict_map hm1 hE, lintegral_map hφ hm1]
      simp_rw [φ, hlist_inv]
    rw [← hsub, map_actList xs, restrict_withDensity hE, lintegral_withDensity_eq_lintegral_mul _ hm3 hφ]
    refine lintegral_congr fun f => ?_
    dsimp [Pi.mul_apply, φ]
    rw [← ENNReal.ofReal_mul (by positivity), ← zpow_add₀ (by norm_num)]
    simp [cocycleList, add_comm]

theorem toBdry_actList : ∀ (l : List Gen) (f : AltStream),
    toBdryEquiv (actList l f) = boundaryAction S (wordOf l) (toBdryEquiv f)
  | [], f => by
    change toBdryEquiv f = Quot.mk (RayBoundedDist S) ⟨fun n => 1 * (stdRay f).1 n, _⟩
    simp_rw [one_mul]; rfl
  | s :: xs, f => by
    have hcomp : ∀ (g₁ g₂ : G) (ξ : GromovBoundary S),
        boundaryAction S g₁ (boundaryAction S g₂ ξ) = boundaryAction S (g₁ * g₂) ξ := by
      intro g₁ g₂ ξ; refine Quot.inductionOn ξ fun r => ?_
      apply Quot.sound; refine ⟨0, fun n => by simp [mul_assoc, wordDist_eq]⟩
    simp only [actList, wordOf, toBdry_actGenStream, toBdry_actList xs f, hcomp]

theorem bdry_measurable :
    @Measurable AltStream (GromovBoundary S) _ (gromovBoundaryMeasurableSpace S) toBdryEquiv := by
  let _ : TopologicalSpace (GromovBoundary S) := gromovBoundaryTopology S
  let _ : MeasurableSpace (GromovBoundary S) := gromovBoundaryMeasurableSpace S
  have : BorelSpace (GromovBoundary S) := ⟨rfl⟩
  have hcont : Continuous toBdryEquiv :=
    continuous_def.mpr fun U hU => (gromovBoundary_isOpen_iff U).mp hU
  exact hcont.measurable

theorem bdry_symm_measurable :
    @Measurable (GromovBoundary S) AltStream (gromovBoundaryMeasurableSpace S) _ toBdryEquiv.symm := by
  let _ : TopologicalSpace (GromovBoundary S) := gromovBoundaryTopology S
  let _ : MeasurableSpace (GromovBoundary S) := gromovBoundaryMeasurableSpace S
  have : BorelSpace (GromovBoundary S) := ⟨rfl⟩
  have hcont : Continuous toBdryEquiv.symm :=
    continuous_def.mpr fun V hV => (gromovBoundary_isOpen_iff _).mpr (by simpa using hV)
  exact hcont.measurable

noncomputable def nuPS : @Measure (GromovBoundary S) (gromovBoundaryMeasurableSpace S) :=
  @Measure.map _ _ _ (gromovBoundaryMeasurableSpace S) toBdryEquiv muStream

noncomputable def densityFn (g : G) (ζ : GromovBoundary S) : ℝ :=
  Real.exp (-criticalExponent S * (cocycle g (toBdryEquiv.symm ζ) : ℝ))

theorem densityFn_eq_zpow (g : G) (f : AltStream) :
    densityFn g (toBdryEquiv f) = (2 : ℝ) ^ (-cocycle g f) := by
  unfold densityFn
  rw [Equiv.symm_apply_apply, criticalExponent_eq]
  have : -Real.log 2 * (cocycle g f : ℝ) = (-cocycle g f : ℤ) * Real.log 2 := by push_cast; ring
  rw [this, mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_intCast]

theorem densityFn_continuous (g : G) :
    @Continuous (GromovBoundary S) ℝ (gromovBoundaryTopology S) _ (densityFn g) := by
  let _ : TopologicalSpace (GromovBoundary S) := gromovBoundaryTopology S
  have hsymm : Continuous toBdryEquiv.symm :=
    continuous_def.mpr fun V hV => (gromovBoundary_isOpen_iff _).mpr (by simpa using hV)
  have hcoc : Continuous (fun ζ : GromovBoundary S => (cocycle g (toBdryEquiv.symm ζ) : ℝ)) :=
    (continuous_of_discreteTopology (f := fun z : ℤ => (z : ℝ))).comp ((cocycle_continuous g).comp hsymm)
  exact Real.continuous_exp.comp (continuous_const.mul hcoc)

theorem pullback_nuPS_eq (g : G) :
    pullbackMeasure S g nuPS =
      @Measure.withDensity _ (gromovBoundaryMeasurableSpace S) nuPS
        (fun ζ => ENNReal.ofReal (densityFn g ζ)) := by
  let _ : TopologicalSpace (GromovBoundary S) := gromovBoundaryTopology S
  let _ : MeasurableSpace (GromovBoundary S) := gromovBoundaryMeasurableSpace S
  have : BorelSpace (GromovBoundary S) := ⟨rfl⟩
  have hcomm : boundaryAction S g⁻¹ ∘ toBdryEquiv =
      toBdryEquiv ∘ actList ((eval g).1.reverse.map invGen) := by
    ext f
    simp only [Function.comp_apply, toBdry_actList, ← wordOf_inv_eq, wordOf_eval]
  have hact_m : Measurable (boundaryAction S g⁻¹) := by
    have h : boundaryAction S g⁻¹ =
        toBdryEquiv ∘ actList ((eval g).1.reverse.map invGen) ∘ toBdryEquiv.symm := by
      ext ξ; simpa using congrFun hcomm (toBdryEquiv.symm ξ)
    rw [h]
    exact bdry_measurable.comp ((actList_continuous _).measurable.comp bdry_symm_measurable)
  change Measure.map (boundaryAction S g⁻¹) (Measure.map toBdryEquiv muStream) = _
  rw [Measure.map_map hact_m bdry_measurable, hcomm,
    ← Measure.map_map bdry_measurable
      (by
        exact (actList_continuous _).measurable),
    map_actList (eval g).1]
  ext E hE
  have hd_m : Measurable (fun ζ : GromovBoundary S => ENNReal.ofReal (densityFn g ζ)) :=
    ENNReal.measurable_ofReal.comp (densityFn_continuous g).measurable
  have hpre_int : ∫⁻ ζ in E, ENNReal.ofReal (densityFn g ζ) ∂(Measure.map toBdryEquiv muStream) =
      ∫⁻ f in toBdryEquiv ⁻¹' E, ENNReal.ofReal (densityFn g (toBdryEquiv f)) ∂muStream := by
    rw [Measure.restrict_map bdry_measurable hE,
      lintegral_map hd_m bdry_measurable]
  rw [Measure.map_apply bdry_measurable hE, withDensity_apply _ (bdry_measurable hE),
    withDensity_apply _ hE]
  change _ = ∫⁻ ζ in E, ENNReal.ofReal (densityFn g ζ) ∂(Measure.map toBdryEquiv muStream)
  rw [hpre_int]
  refine setLIntegral_congr_fun (bdry_measurable hE) fun f _ => ?_
  rw [densityFn_eq_zpow]; rfl

theorem rnDeriv_nuPS_ae (g : G) :
    let _ : MeasurableSpace (GromovBoundary S) := gromovBoundaryMeasurableSpace S
    Measure.rnDeriv (pullbackMeasure S g nuPS) nuPS =ᵐ[nuPS]
      fun ζ => ENNReal.ofReal (densityFn g ζ) := by
  let _ : TopologicalSpace (GromovBoundary S) := gromovBoundaryTopology S
  let _ : MeasurableSpace (GromovBoundary S) := gromovBoundaryMeasurableSpace S
  have : BorelSpace (GromovBoundary S) := ⟨rfl⟩
  have : IsProbabilityMeasure nuPS :=
    Measure.isProbabilityMeasure_map bdry_measurable.aemeasurable
  have hd_m : Measurable (fun ζ : GromovBoundary S => ENNReal.ofReal (densityFn g ζ)) :=
    ENNReal.measurable_ofReal.comp (densityFn_continuous g).measurable
  rw [pullback_nuPS_eq g]
  exact Measure.rnDeriv_withDensity nuPS hd_m

theorem nuPS_isPattersonSullivan : IsPattersonSullivanMeasure S nuPS := by
  let _ : TopologicalSpace (GromovBoundary S) := gromovBoundaryTopology S
  let _ : MeasurableSpace (GromovBoundary S) := gromovBoundaryMeasurableSpace S
  have : BorelSpace (GromovBoundary S) := ⟨rfl⟩
  have : IsProbabilityMeasure nuPS :=
    Measure.isProbabilityMeasure_map bdry_measurable.aemeasurable
  refine ⟨inferInstance, ?_, 1, le_rfl, fun g => ?_⟩
  · intro U hU ⟨ξ, hξ⟩
    let f := toBdryEquiv.symm ξ
    have hf : f ∈ toBdryEquiv ⁻¹' U := by simpa [f] using hξ
    have hopen : IsOpen (toBdryEquiv ⁻¹' U) := (gromovBoundary_isOpen_iff U).mp hU
    rw [isOpen_altStream_iff] at hopen
    rcases hopen f hf with ⟨k, hk⟩
    have hsub : cyl (prefList f (k + 1)) ⊆ toBdryEquiv ⁻¹' U := fun f' hf' =>
      hk f' fun i hi => by simpa [prefList] using hf' ⟨i, by simp [prefList]; omega⟩
    have hpos : muStream (cyl (prefList f (k + 1))) ≠ 0 := by
      rw [prefList_succ_cons, muStream_cyl_cons _ _ (by rw [← prefList_succ_cons]; exact prefList_isAlt f (k + 1))]
      simp
    rw [show nuPS U = muStream (toBdryEquiv ⁻¹' U) from Measure.map_apply bdry_measurable hU.measurableSet]
    exact fun h0 => hpos (measure_mono_null hsub h0)
  · refine ⟨by rw [pullback_nuPS_eq g]; exact withDensity_absolutelyContinuous _ _, ?_⟩
    filter_upwards [rnDeriv_nuPS_ae g] with ζ hζ
    rw [hζ, inv_one, one_mul, one_mul]
    have hb := busemann_eq g (toBdryEquiv.symm ζ)
    rw [Equiv.apply_symm_apply] at hb
    rw [hb.1, hb.2]
    exact ⟨le_rfl, le_rfl⟩

theorem hasContinuousRNDeriv_all (g : G) : HasContinuousRNDeriv S nuPS g :=
  ⟨densityFn g, densityFn_continuous g, rnDeriv_nuPS_ae g⟩

theorem gen_a1_mul_b1_ne_one : gen .a1 * gen .b1 ≠ (1 : G) := by
  intro h
  have := congrArg (fun g => (eval g).1) h
  simp [eval, gen, stepPerm, stepList, fac] at this

end Mo199381Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199381.main) := fun hmain =>
  hmain Mo199381Proof.G Mo199381Proof.S Mo199381Proof.nuPS
    Mo199381Proof.S_finiteSymmGen Mo199381Proof.S_gromovHyperbolic
    Mo199381Proof.infinite_gromovBoundary Mo199381Proof.not_isFreeGroup_G
    Mo199381Proof.nuPS_isPattersonSullivan
    (Mo199381Proof.gen .a1 * Mo199381Proof.gen .b1)
    Mo199381Proof.gen_a1_mul_b1_ne_one
    (Mo199381Proof.hasContinuousRNDeriv_all _)
