import OMAStatements.S_mo_287147
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Chain
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Disproof of MathOverflow 287147

We construct a locally finite unit-edge graph `Y` consisting of:
* a root vertex with `4` unit self-loops,
* a rooted `9`-ary tree attached to the root, and
* at every non-root tree vertex, a subdivided petal cycle of length `10`.

Its universal cover `X` is a proper geodesic simplicial `Real`-tree (hence a proper `CAT(-1)`
metric space), and its deck-transformation group `Gamma < Isom(X)` is a discrete subgroup acting
freely with exact integer orbit displacements. A free-product Poincare series computation shows
that `Gamma` is of divergence type with critical exponent `delta(Gamma) in [log 7, log 8)`, whence
`dim_H(Lambda_rad(Gamma)) <= log 8`. On the other hand, every ray of the `9`-ary tree is
accumulated (non-radially) by petal-return loops in `Gamma`, yielding a compact Cantor subset of
`Lambda(Gamma)` of Hausdorff dimension at least `log 9 > log 8`.
-/

namespace MO287147

open scoped Classical BigOperators ENNReal
open OMA.S_mo_287147

/-! ### Section 1: The hyperbolic distance triangle inequality -/

private noncomputable def mink (p : HyperbolicPlane) : ℝ × ℝ × ℝ :=
  (p.1.1 / p.1.2,
   (p.1.1 ^ 2 + p.1.2 ^ 2 - 1) / (2 * p.1.2),
   (p.1.1 ^ 2 + p.1.2 ^ 2 + 1) / (2 * p.1.2))

private def mB (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.2.2 * v.2.2 - u.1 * v.1 - u.2.1 * v.2.1

private lemma mB_mink_self (p : HyperbolicPlane) : mB (mink p) (mink p) = 1 := by
  have hp : p.1.2 ≠ 0 := ne_of_gt p.2
  simp only [mB, mink]
  field_simp
  ring

private lemma mB_mink_eq (p q : HyperbolicPlane) :
    mB (mink p) (mink q) =
      1 + ((p.1.1 - q.1.1) ^ 2 + (p.1.2 - q.1.2) ^ 2) / (2 * p.1.2 * q.1.2) := by
  have hp : p.1.2 ≠ 0 := ne_of_gt p.2
  have hq : q.1.2 ≠ 0 := ne_of_gt q.2
  simp only [mB, mink]
  field_simp
  ring

private lemma one_le_mB_mink (p q : HyperbolicPlane) : 1 ≤ mB (mink p) (mink q) := by
  rw [mB_mink_eq]
  have h : 0 ≤ ((p.1.1 - q.1.1) ^ 2 + (p.1.2 - q.1.2) ^ 2) / (2 * p.1.2 * q.1.2) :=
    div_nonneg (by positivity) (by have := p.2; have := q.2; positivity)
  linarith

private lemma hypDist_nonneg (p q : HyperbolicPlane) : 0 ≤ hypDist p q :=
  Real.arcosh_nonneg (by simpa [mB_mink_eq] using one_le_mB_mink p q)

private lemma hypDist_comm (p q : HyperbolicPlane) : hypDist p q = hypDist q p := by
  simp only [hypDist]
  congr 1
  have hp : p.1.2 ≠ 0 := ne_of_gt p.2
  have hq : q.1.2 ≠ 0 := ne_of_gt q.2
  ring

private lemma cosh_hypDist (p q : HyperbolicPlane) :
    Real.cosh (hypDist p q) = mB (mink p) (mink q) := by
  rw [hypDist, mB_mink_eq, Real.cosh_arcosh (by simpa [mB_mink_eq] using one_le_mB_mink p q)]

private lemma sinh_hypDist (p q : HyperbolicPlane) :
    Real.sinh (hypDist p q) = √(mB (mink p) (mink q) ^ 2 - 1) := by
  have hd : 0 ≤ hypDist p q := hypDist_nonneg p q
  have hs : 0 ≤ Real.sinh (hypDist p q) := Real.sinh_nonneg_iff.mpr hd
  rw [← Real.sqrt_sq hs, ← cosh_hypDist]
  congr 1
  linarith [Real.cosh_sq_sub_sinh_sq (hypDist p q)]

private lemma hypDist_triangle (p q r : HyperbolicPlane) :
    hypDist p r ≤ hypDist p q + hypDist q r := by
  set u := mink p
  set v := mink q
  set w := mink r
  have hu : mB u u = 1 := mB_mink_self p
  have hv : mB v v = 1 := mB_mink_self q
  have hw : mB w w = 1 := mB_mink_self r
  have hgram : (mB u v ^ 2 - 1) * (mB w v ^ 2 - 1) - (mB u w - mB u v * mB w v) ^ 2 =
      (u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) - u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
        u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)) ^ 2 := by
    have h1 : mB u u = 1 := hu
    have h2 : mB v v = 1 := hv
    have h3 : mB w w = 1 := hw
    simp only [mB] at h1 h2 h3 ⊢
    linear_combination
      ((w.2.2 * v.2.2 - w.1 * v.1 - w.2.1 * v.2.1) ^ 2 -
        (v.2.2 ^ 2 - v.1 ^ 2 - v.2.1 ^ 2) * (w.2.2 ^ 2 - w.1 ^ 2 - w.2.1 ^ 2)) * h1 +
      ((u.2.2 * w.2.2 - u.1 * w.1 - u.2.1 * w.2.1) ^ 2 -
        (w.2.2 ^ 2 - w.1 ^ 2 - w.2.1 ^ 2)) * h2 +
      ((u.2.2 * v.2.2 - u.1 * v.1 - u.2.1 * v.2.1) ^ 2 - 1) * h3
  have hle : (mB u w - mB u v * mB w v) ^ 2 ≤ (mB u v ^ 2 - 1) * (mB w v ^ 2 - 1) := by
    nlinarith [sq_nonneg (u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
      u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) + u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1))]
  have ha : 0 ≤ mB u v ^ 2 - 1 := by nlinarith [one_le_mB_mink p q]
  have hb : 0 ≤ mB w v ^ 2 - 1 := by nlinarith [one_le_mB_mink r q]
  have hdiff : mB u w - mB u v * mB w v ≤ √(mB u v ^ 2 - 1) * √(mB w v ^ 2 - 1) := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le hle
  have hcosh : Real.cosh (hypDist p r) ≤ Real.cosh (hypDist p q + hypDist q r) := by
    have hsym : mB w v = mB v w := by simp [mB]; ring
    rw [Real.cosh_add, cosh_hypDist, cosh_hypDist, cosh_hypDist, sinh_hypDist, sinh_hypDist]
    rw [← hsym]
    linarith
  have habs := Real.cosh_le_cosh.mp hcosh
  rwa [abs_of_nonneg (hypDist_nonneg p r),
    abs_of_nonneg (add_nonneg (hypDist_nonneg p q) (hypDist_nonneg q r))] at habs

/-! ### Section 2: Locally finite graph `Y` and reduced walks -/

private inductive V : Type
  | root : V
  | node : List (Fin 9) → ℕ → V
  deriving DecidableEq

private def treeV : List (Fin 9) → V
  | [] => V.root
  | a :: w => V.node (a :: w) 0

private def petalNext (j : ℕ) : ℕ :=
  if j + 1 = 10 then 0 else j + 1

private inductive DEdge : Type
  | rootLoop : Fin 4 → Bool → DEdge
  | treeDown : List (Fin 9) → Fin 9 → DEdge
  | treeUp : List (Fin 9) → Fin 9 → DEdge
  | petalFwd : List (Fin 9) → Fin 10 → DEdge
  | petalBwd : List (Fin 9) → Fin 10 → DEdge
  deriving DecidableEq

private def DEdge.valid : DEdge → Prop
  | rootLoop _ _ => True
  | treeDown _ _ => True
  | treeUp _ _ => True
  | petalFwd w _ => w ≠ []
  | petalBwd w _ => w ≠ []

private def DEdge.src : DEdge → V
  | rootLoop _ _ => V.root
  | treeDown w _ => treeV w
  | treeUp w i => V.node (w ++ [i]) 0
  | petalFwd w j => V.node w j.1
  | petalBwd w j => V.node w (petalNext j.1)

private def DEdge.dst : DEdge → V
  | rootLoop _ _ => V.root
  | treeDown w i => V.node (w ++ [i]) 0
  | treeUp w _ => treeV w
  | petalFwd w j => V.node w (petalNext j.1)
  | petalBwd w j => V.node w j.1

private def DEdge.rev : DEdge → DEdge
  | rootLoop c b => rootLoop c (!b)
  | treeDown w i => treeUp w i
  | treeUp w i => treeDown w i
  | petalFwd w j => petalBwd w j
  | petalBwd w j => petalFwd w j

@[simp] private lemma DEdge.rev_rev (e : DEdge) : e.rev.rev = e := by
  cases e <;> simp [DEdge.rev]

private lemma DEdge.rev_ne_self (e : DEdge) : e.rev ≠ e := by
  cases e <;> simp [DEdge.rev]

@[simp] private lemma DEdge.src_rev (e : DEdge) : e.rev.src = e.dst := by
  cases e <;> rfl

@[simp] private lemma DEdge.dst_rev (e : DEdge) : e.rev.dst = e.src := by
  cases e <;> rfl

@[simp] private lemma DEdge.valid_rev (e : DEdge) : e.rev.valid ↔ e.valid := by
  cases e <;> rfl

private lemma treeV_eq_root_iff (w : List (Fin 9)) : treeV w = V.root ↔ w = [] := by
  cases w <;> simp [treeV]

private lemma treeV_eq_node_iff (w u : List (Fin 9)) (k : ℕ) :
    treeV w = V.node u k ↔ w ≠ [] ∧ w = u ∧ k = 0 := by
  cases w <;> simp [treeV, eq_comm]

private lemma finite_outEdges (v : V) :
    Set.Finite {e : DEdge | e.valid ∧ e.src = v} := by
  cases v with
  | root =>
    let S : Finset DEdge :=
      (Finset.univ.biUnion fun c : Fin 4 => {DEdge.rootLoop c false, DEdge.rootLoop c true}) ∪
      (Finset.univ.image fun i : Fin 9 => DEdge.treeDown [] i)
    refine S.finite_toSet.subset ?_
    rintro e ⟨-, hs⟩
    cases e with
    | rootLoop c b => cases b <;> simp [S]
    | treeDown w i =>
      simp only [DEdge.src, treeV_eq_root_iff] at hs; subst hs; simp [S]
    | treeUp _ _ => simp [DEdge.src] at hs
    | petalFwd _ _ => simp [DEdge.src] at hs
    | petalBwd _ _ => simp [DEdge.src] at hs
  | node w k =>
    let S : Finset DEdge :=
      (Finset.univ.image fun i : Fin 9 => DEdge.treeDown w i) ∪
      (match w.reverse with
       | [] => ∅
       | i :: r => {DEdge.treeUp r.reverse i}) ∪
      (Finset.univ.image fun j : Fin 10 => DEdge.petalFwd w j) ∪
      (Finset.univ.image fun j : Fin 10 => DEdge.petalBwd w j)
    refine S.finite_toSet.subset ?_
    rintro e ⟨hv, hs⟩
    cases e with
    | rootLoop c b => simp [DEdge.src] at hs
    | treeDown u i =>
      simp only [DEdge.src, treeV_eq_node_iff] at hs
      rcases hs with ⟨-, rfl, rfl⟩
      simp [S]
    | treeUp u i =>
      simp only [DEdge.src, V.node.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩
      simp [S]
    | petalFwd u j =>
      simp only [DEdge.src, V.node.injEq] at hs
      rcases hs with ⟨rfl, -⟩
      simp [S]
    | petalBwd u j =>
      simp only [DEdge.src, V.node.injEq] at hs
      rcases hs with ⟨rfl, -⟩
      simp [S]

private def IsRedWalk : V → List DEdge → Prop
  | _, [] => True
  | v, [e] => e.valid ∧ e.src = v
  | v, e₁ :: e₂ :: rest =>
      e₁.valid ∧ e₁.src = v ∧ e₂ ≠ e₁.rev ∧ IsRedWalk e₁.dst (e₂ :: rest)

private def endVert : V → List DEdge → V
  | v, [] => v
  | _, e :: rest => endVert e.dst rest

private lemma isRedWalk_cons_iff {v : V} {e : DEdge} {l : List DEdge} :
    IsRedWalk v (e :: l) ↔
      e.valid ∧ e.src = v ∧ IsRedWalk e.dst l ∧ ∀ e' rest, l = e' :: rest → e' ≠ e.rev := by
  cases l with
  | nil => simp [IsRedWalk]
  | cons e₂ rest =>
    simp only [IsRedWalk, List.cons.injEq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h4, fun _ _ h => h.1 ▸ h3⟩
    · rintro ⟨h1, h2, h4, h3⟩; exact ⟨h1, h2, h3 e₂ rest ⟨rfl, rfl⟩, h4⟩

private lemma isRedWalk_take {v : V} {l : List DEdge} (hl : IsRedWalk v l) (k : ℕ) :
    IsRedWalk v (l.take k) := by
  induction k generalizing v l with
  | zero => simp [IsRedWalk]
  | succ k ih =>
    cases l with
    | nil => simp [IsRedWalk]
    | cons e rest =>
      rcases isRedWalk_cons_iff.mp hl with ⟨hv, hs, hr, hne⟩
      refine isRedWalk_cons_iff.mpr ⟨hv, hs, ih hr, ?_⟩
      intro e' r' h
      cases k with
      | zero => simp at h
      | succ k' =>
        cases rest with
        | nil => simp at h
        | cons e₂ r₂ =>
          simp only [List.take_succ_cons, List.cons.injEq] at h
          exact h.1 ▸ hne e₂ r₂ rfl

private lemma isRedWalk_append_iff {v : V} {l₁ l₂ : List DEdge} :
    IsRedWalk v (l₁ ++ l₂) ↔
      IsRedWalk v l₁ ∧ IsRedWalk (endVert v l₁) l₂ ∧
        ∀ e₁ e₂, l₁.getLast? = some e₁ → l₂.head? = some e₂ → e₂ ≠ e₁.rev := by
  induction l₁ generalizing v with
  | nil => simp [IsRedWalk, endVert]
  | cons e rest ih =>
    simp only [List.cons_append, isRedWalk_cons_iff, endVert]
    rw [ih]
    cases rest with
    | nil =>
      cases l₂ <;> simp [IsRedWalk, endVert]
      tauto
    | cons e' r' =>
      simp only [List.cons_append, List.cons.injEq, List.getLast?_cons_cons]
      tauto

private lemma endVert_append (v : V) (l₁ l₂ : List DEdge) :
    endVert v (l₁ ++ l₂) = endVert (endVert v l₁) l₂ := by
  induction l₁ generalizing v with
  | nil => rfl
  | cons e rest ih => exact ih e.dst

private lemma finite_redWalks_len (v : V) (n : ℕ) :
    Set.Finite {l : List DEdge | IsRedWalk v l ∧ l.length = n} := by
  induction n generalizing v with
  | zero =>
    refine (Set.finite_singleton []).subset ?_
    rintro l ⟨-, hl⟩
    simp [List.eq_nil_of_length_eq_zero hl]
  | succ n ih =>
    refine ((finite_outEdges v).biUnion fun e _ =>
      (ih e.dst).image fun rest => e :: rest).subset ?_
    rintro l ⟨hl, hlen⟩
    cases l with
    | nil => simp at hlen
    | cons e rest =>
      rw [isRedWalk_cons_iff] at hl
      simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨e, ⟨hl.1, hl.2.1⟩, rest, ⟨hl.2.2.1, by simpa using hlen⟩, rfl⟩

private def stepCons (e : DEdge) : List DEdge → List DEdge
  | [] => [e]
  | e' :: rest => if e' = e.rev then rest else e :: e' :: rest

private lemma isRedWalk_stepCons {e : DEdge} {l : List DEdge}
    (he : e.valid) (hl : IsRedWalk e.dst l) :
    IsRedWalk e.src (stepCons e l) ∧ endVert e.src (stepCons e l) = endVert e.dst l := by
  cases l with
  | nil => simp [stepCons, IsRedWalk, endVert, he]
  | cons e' rest =>
    simp only [stepCons]
    split_ifs with h
    · subst h
      have hr : IsRedWalk e.rev.dst rest := (isRedWalk_cons_iff.mp hl).2.2.1
      rw [e.dst_rev] at hr
      exact ⟨hr, by change endVert e.src rest = endVert e.rev.dst rest; rw [e.dst_rev]⟩
    · exact ⟨isRedWalk_cons_iff.mpr ⟨he, rfl, hl, fun _ _ hc => by cases hc; exact h⟩, rfl⟩

private lemma stepCons_rev_cancel {e : DEdge} {l : List DEdge}
    (hl : IsRedWalk e.dst l) : stepCons e.rev (stepCons e l) = l := by
  cases l with
  | nil => simp [stepCons]
  | cons e' rest =>
    simp only [stepCons]
    split_ifs with h
    · subst h
      rw [isRedWalk_cons_iff] at hl
      cases rest with
      | nil => rfl
      | cons e₂ r₂ =>
        have hne : e₂ ≠ e := by simpa using hl.2.2.2 e₂ r₂ rfl
        simp only [DEdge.rev_rev, hne, ↓reduceIte]
    · simp only [DEdge.rev_rev, ↓reduceIte]

private def redMul (l₁ l₂ : List DEdge) : List DEdge :=
  l₁.foldr stepCons l₂

private lemma isRedWalk_redMul {u v : V} {l₁ l₂ : List DEdge}
    (h₁ : IsRedWalk u l₁) (he : endVert u l₁ = v) (h₂ : IsRedWalk v l₂) :
    IsRedWalk u (redMul l₁ l₂) ∧ endVert u (redMul l₁ l₂) = endVert v l₂ := by
  induction l₁ generalizing u with
  | nil => subst he; exact ⟨h₂, rfl⟩
  | cons e rest ih =>
    rcases isRedWalk_cons_iff.mp h₁ with ⟨hev, hsrc, hrest, -⟩
    subst hsrc
    rcases ih hrest he with ⟨hm, hem⟩
    rcases isRedWalk_stepCons hev hm with ⟨hs, hes⟩
    exact ⟨hs, hes.trans hem⟩

private lemma stepCons_redMul {e : DEdge} {l₁ l₂ : List DEdge} {w : V}
    (h₁ : IsRedWalk e.dst l₁) (he : endVert e.dst l₁ = w) (h₂ : IsRedWalk w l₂) :
    stepCons e (redMul l₁ l₂) = redMul (stepCons e l₁) l₂ := by
  cases l₁ with
  | nil => rfl
  | cons e' rest =>
    simp only [stepCons, redMul, List.foldr_cons]
    split_ifs with h
    · subst h
      have hrest : IsRedWalk e.rev.dst rest := (isRedWalk_cons_iff.mp h₁).2.2.1
      have hm : IsRedWalk e.rev.dst (redMul rest l₂) := (isRedWalk_redMul hrest he h₂).1
      have hsc := stepCons_rev_cancel (e := e.rev) (l := redMul rest l₂) hm
      rw [DEdge.rev_rev] at hsc
      exact hsc
    · rfl

private lemma redMul_assoc {u v w : V} {l₁ l₂ l₃ : List DEdge}
    (h₁ : IsRedWalk u l₁) (he₁ : endVert u l₁ = v)
    (h₂ : IsRedWalk v l₂) (he₂ : endVert v l₂ = w) (h₃ : IsRedWalk w l₃) :
    redMul l₁ (redMul l₂ l₃) = redMul (redMul l₁ l₂) l₃ := by
  induction l₁ generalizing u with
  | nil => rfl
  | cons e rest ih =>
    rcases isRedWalk_cons_iff.mp h₁ with ⟨-, hsrc, hrest, -⟩
    subst hsrc
    simp only [redMul, List.foldr_cons]
    change stepCons e (redMul rest (redMul l₂ l₃)) = redMul (stepCons e (redMul rest l₂)) l₃
    rw [ih hrest he₁]
    rcases isRedWalk_redMul hrest he₁ h₂ with ⟨hm, hem⟩
    exact stepCons_redMul hm (hem.trans he₂) h₃

private def revWalk (l : List DEdge) : List DEdge :=
  (l.map DEdge.rev).reverse

private lemma isRedWalk_revWalk {u v : V} {l : List DEdge}
    (hl : IsRedWalk u l) (he : endVert u l = v) :
    IsRedWalk v (revWalk l) ∧ endVert v (revWalk l) = u := by
  induction l generalizing u with
  | nil => subst he; simp [revWalk, IsRedWalk, endVert]
  | cons e rest ih =>
    rw [isRedWalk_cons_iff] at hl
    rcases hl with ⟨hev, rfl, hrest, hne⟩
    rcases ih hrest he with ⟨hrev, herev⟩
    simp only [revWalk, List.map_cons, List.reverse_cons]
    refine ⟨isRedWalk_append_iff.mpr ⟨hrev, ?_, ?_⟩, ?_⟩
    · change IsRedWalk (endVert v (revWalk rest)) [e.rev]
      rw [herev]; exact ⟨e.valid_rev.mpr hev, e.src_rev⟩
    · intro e₁ e₂ hlast hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      rw [← hhead]
      cases rest with
      | nil => simp at hlast
      | cons e' r' =>
        simp only [List.map_cons, List.reverse_cons] at hlast
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton, Option.some.injEq] at hlast
        rw [← hlast]
        intro hc
        rw [DEdge.rev_rev] at hc
        exact hne e' r' rfl hc.symm
    · change endVert v (revWalk rest ++ [e.rev]) = e.src
      rw [endVert_append, herev]; exact e.dst_rev

private lemma revWalk_revWalk (l : List DEdge) : revWalk (revWalk l) = l := by
  simp [revWalk, List.map_reverse, List.map_map, Function.comp_def]

private lemma redMul_revWalk_left {u v : V} {l : List DEdge}
    (hl : IsRedWalk u l) (he : endVert u l = v) : redMul (revWalk l) l = [] := by
  induction l generalizing u with
  | nil => rfl
  | cons e rest ih =>
    rw [isRedWalk_cons_iff] at hl
    rcases hl with ⟨-, rfl, hrest, -⟩
    have hfold : ∀ a b c : List DEdge, redMul (a ++ b) c = redMul a (redMul b c) := by
      intro a b c; simp [redMul, List.foldr_append]
    simp only [revWalk, List.map_cons, List.reverse_cons]
    rw [hfold]
    change redMul (revWalk rest) (stepCons e.rev (e :: rest)) = []
    have hsc : stepCons e.rev (e :: rest) = rest := by simp [stepCons]
    rw [hsc]
    exact ih hrest he

private lemma redMul_revWalk_right {u v : V} {l : List DEdge}
    (hl : IsRedWalk u l) (he : endVert u l = v) : redMul l (revWalk l) = [] := by
  rcases isRedWalk_revWalk hl he with ⟨hr, her⟩
  simpa [revWalk_revWalk] using redMul_revWalk_left hr her

/-! ### Section 3: The universal-cover simplicial `Real`-tree `TreeAt v` -/

private def ValidCoord (v : V) (p : List DEdge × ℝ) : Prop :=
  IsRedWalk v p.1 ∧ ((p.1 = [] ∧ p.2 = 0) ∨ (p.1 ≠ [] ∧ 0 < p.2 ∧ p.2 ≤ 1))

private def TreeAt (v : V) : Type :=
  {p : List DEdge × ℝ // ValidCoord v p}

private def baseAt (v : V) : TreeAt v :=
  ⟨([], 0), ⟨trivial, Or.inl ⟨rfl, rfl⟩⟩⟩

private noncomputable def normT {v : V} (x : TreeAt v) : ℝ :=
  if x.1.1 = [] then 0 else ((x.1.1.length : ℝ) - 1) + x.1.2

private lemma normT_nonneg {v : V} (x : TreeAt v) : 0 ≤ normT x := by
  rcases x.2.2 with ⟨h1, _⟩ | ⟨h1, h2, _⟩
  · simp [normT, h1]
  · have hlen : (1 : ℝ) ≤ x.1.1.length := by exact_mod_cast List.length_pos_iff.mpr h1
    simp only [normT, h1, ↓reduceIte]; linarith

private lemma normT_bounds {v : V} {x : TreeAt v} (hne : x.1.1 ≠ []) :
    (x.1.1.length : ℝ) - 1 < normT x ∧ normT x ≤ x.1.1.length := by
  rcases x.2.2 with ⟨h1, _⟩ | ⟨_, h2, h3⟩
  · exact absurd h1 hne
  · simp only [normT, hne, ↓reduceIte]; constructor <;> linarith

private lemma normT_le_length {v : V} (x : TreeAt v) : normT x ≤ x.1.1.length := by
  by_cases h : x.1.1 = []
  · simp [normT, h]
  · exact (normT_bounds h).2

private def lcp : List DEdge → List DEdge → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a = b then lcp as bs + 1 else 0

private lemma lcp_comm (a b : List DEdge) : lcp a b = lcp b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [lcp, ih ys, eq_comm]

private lemma lcp_self (a : List DEdge) : lcp a a = a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [lcp, ih]

private lemma lcp_le_min (a b : List DEdge) : lcp a b ≤ min a.length b.length := by
  induction a generalizing b with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases b with
    | nil => simp [lcp]
    | cons y ys =>
      simp only [lcp]
      split_ifs
      · have := ih ys; simp only [List.length_cons]; omega
      · omega

private lemma lcp_eq_length_iff_take (a b : List DEdge) (k : ℕ) :
    k ≤ lcp a b ↔ k ≤ a.length ∧ k ≤ b.length ∧ a.take k = b.take k := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    cases a with
    | nil => simp [lcp]
    | cons x xs =>
      cases b with
      | nil => simp [lcp]
      | cons y ys =>
        simp only [lcp, List.length_cons, List.take_succ_cons, List.cons.injEq]
        by_cases h : x = y
        · subst h; simp [ih xs ys]
        · simp [h]

private lemma lcp_take_left (a b : List DEdge) (k : ℕ) :
    lcp (a.take k) b = min k (lcp a b) := by
  induction k generalizing a b with
  | zero => simp [lcp]
  | succ k ih =>
    cases a with
    | nil => simp [lcp]
    | cons x xs =>
      cases b with
      | nil => simp [lcp]
      | cons y ys =>
        simp only [List.take_succ_cons, lcp]
        split_ifs
        · rw [ih]; omega
        · omega

private lemma lcp_ultrametric (a b c : List DEdge) :
    min (lcp a b) (lcp b c) ≤ lcp a c := by
  set k := min (lcp a b) (lcp b c)
  have h1 := (lcp_eq_length_iff_take a b k).mp (Nat.min_le_left _ _)
  have h2 := (lcp_eq_length_iff_take b c k).mp (Nat.min_le_right _ _)
  exact (lcp_eq_length_iff_take a c k).mpr ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

private noncomputable def branchT {v : V} (x y : TreeAt v) : ℝ :=
  if lcp x.1.1 y.1.1 = min x.1.1.length y.1.1.length then
    min (normT x) (normT y)
  else
    (lcp x.1.1 y.1.1 : ℝ)

private lemma branchT_comm {v : V} (x y : TreeAt v) : branchT x y = branchT y x := by
  simp only [branchT, lcp_comm x.1.1 y.1.1, min_comm x.1.1.length y.1.1.length,
    min_comm (normT x) (normT y)]

private lemma branchT_self {v : V} (x : TreeAt v) : branchT x x = normT x := by
  simp [branchT, lcp_self]

private lemma branchT_nonneg {v : V} (x y : TreeAt v) : 0 ≤ branchT x y := by
  simp only [branchT]
  split_ifs
  · exact le_min (normT_nonneg x) (normT_nonneg y)
  · exact Nat.cast_nonneg _

private lemma branchT_le_left {v : V} (x y : TreeAt v) : branchT x y ≤ normT x := by
  simp only [branchT]
  split_ifs with h
  · exact min_le_left _ _
  · have hlt : lcp x.1.1 y.1.1 < x.1.1.length := by
      have := lcp_le_min x.1.1 y.1.1; omega
    have hne : x.1.1 ≠ [] := by intro he; simp [he] at hlt
    have hle : (lcp x.1.1 y.1.1 : ℝ) ≤ (x.1.1.length : ℝ) - 1 := by
      have : lcp x.1.1 y.1.1 + 1 ≤ x.1.1.length := hlt
      exact_mod_cast (show (lcp x.1.1 y.1.1 : ℤ) ≤ (x.1.1.length : ℤ) - 1 by omega)
    linarith [(normT_bounds hne).1]

private lemma branchT_le_min {v : V} (x y : TreeAt v) :
    branchT x y ≤ min (normT x) (normT y) :=
  le_min (branchT_le_left x y) (by rw [branchT_comm]; exact branchT_le_left y x)

private lemma branchT_le_lcp {v : V} (x y : TreeAt v) :
    branchT x y ≤ (lcp x.1.1 y.1.1 : ℝ) := by
  simp only [branchT]
  split_ifs with h
  · rw [h]
    rcases le_total x.1.1.length y.1.1.length with hle | hle
    · rw [min_eq_left hle]; exact le_trans (min_le_left _ _) (normT_le_length x)
    · rw [min_eq_right hle]; exact le_trans (min_le_right _ _) (normT_le_length y)
  · exact le_rfl

private lemma eq_of_branchT_eq_normT {v : V} {x y : TreeAt v}
    (hx : branchT x y = normT x) (hy : branchT x y = normT y) : x = y := by
  have hnx : normT x = normT y := hx.symm.trans hy
  simp only [branchT] at hx
  split_ifs at hx with h
  · by_cases he : x.1.1 = []
    · have h0 : normT y = 0 := by rw [← hnx]; simp [normT, he]
      have hey : y.1.1 = [] := by
        by_contra hne
        have := (normT_bounds hne).1
        have hlen : (1 : ℝ) ≤ y.1.1.length := by exact_mod_cast List.length_pos_iff.mpr hne
        linarith
      have htx : x.1.2 = 0 := by
        rcases x.2.2 with ⟨-, h0⟩ | ⟨hc, -⟩
        · exact h0
        · exact absurd he hc
      have hty : y.1.2 = 0 := by
        rcases y.2.2 with ⟨-, h0⟩ | ⟨hc, -⟩
        · exact h0
        · exact absurd hey hc
      exact Subtype.ext (Prod.ext (he.trans hey.symm) (htx.trans hty.symm))
    · have hey : y.1.1 ≠ [] := by
        intro h0
        have : normT x = 0 := by rw [hnx]; simp [normT, h0]
        have := (normT_bounds he).1
        have hlen : (1 : ℝ) ≤ x.1.1.length := by exact_mod_cast List.length_pos_iff.mpr he
        linarith
      have hbx := normT_bounds he
      have hby := normT_bounds hey
      have hlen : x.1.1.length = y.1.1.length := by
        have h1 : (x.1.1.length : ℝ) - 1 < y.1.1.length := by linarith
        have h2 : (y.1.1.length : ℝ) - 1 < x.1.1.length := by linarith
        have h1' : (x.1.1.length : ℤ) - 1 < y.1.1.length := by exact_mod_cast h1
        have h2' : (y.1.1.length : ℤ) - 1 < x.1.1.length := by exact_mod_cast h2
        omega
      have hlcp : x.1.1.length ≤ lcp x.1.1 y.1.1 := by omega
      have htk := ((lcp_eq_length_iff_take x.1.1 y.1.1 x.1.1.length).mp hlcp).2.2
      rw [List.take_length, hlen, List.take_length] at htk
      have ht : x.1.2 = y.1.2 := by
        simp only [normT, he, hey, ↓reduceIte, hlen] at hnx; linarith
      exact Subtype.ext (Prod.ext htk ht)
  · have hlt : lcp x.1.1 y.1.1 < x.1.1.length := by
      have := lcp_le_min x.1.1 y.1.1; omega
    have hne : x.1.1 ≠ [] := by intro he; simp [he] at hlt
    have hle : (lcp x.1.1 y.1.1 : ℝ) ≤ (x.1.1.length : ℝ) - 1 := by
      exact_mod_cast (show (lcp x.1.1 y.1.1 : ℤ) ≤ (x.1.1.length : ℤ) - 1 by omega)
    linarith [(normT_bounds hne).1]

private lemma branchT_iff_ge {v : V} (x y : TreeAt v) (r : ℝ) (_ : 0 ≤ r) :
    r ≤ branchT x y ↔
      r ≤ normT x ∧ r ≤ normT y ∧ ⌈r⌉₊ ≤ lcp x.1.1 y.1.1 := by
  constructor
  · intro h
    refine ⟨le_trans h (branchT_le_left x y),
      le_trans h (by rw [branchT_comm]; exact branchT_le_left y x), ?_⟩
    exact Nat.ceil_le.mpr (le_trans h (branchT_le_lcp x y))
  · rintro ⟨hx, hy, hl⟩
    simp only [branchT]
    split_ifs
    · exact le_min hx hy
    · exact le_trans (Nat.le_ceil r) (by exact_mod_cast hl)

private lemma branchT_ultrametric {v : V} (x y z : TreeAt v) :
    min (branchT x y) (branchT y z) ≤ branchT x z := by
  set r := min (branchT x y) (branchT y z)
  have hr : 0 ≤ r := le_min (branchT_nonneg x y) (branchT_nonneg y z)
  have h1 := (branchT_iff_ge x y r hr).mp (min_le_left _ _)
  have h2 := (branchT_iff_ge y z r hr).mp (min_le_right _ _)
  exact (branchT_iff_ge x z r hr).mpr
    ⟨h1.1, h2.2.1, le_trans (le_min h1.2.2 h2.2.2) (lcp_ultrametric x.1.1 y.1.1 z.1.1)⟩

private noncomputable instance instMetricSpaceTreeAt (v : V) : MetricSpace (TreeAt v) where
  dist x y := normT x + normT y - 2 * branchT x y
  dist_self x := by simp [branchT_self]; ring
  dist_comm x y := by simp [branchT_comm x y]; ring
  dist_triangle x y z := by
    have hu := branchT_ultrametric x y z
    have h1 := branchT_le_left y x
    have h2 := branchT_le_left y z
    rw [branchT_comm] at h1
    rcases le_total (branchT x y) (branchT y z) with h | h
    · rw [min_eq_left h] at hu; linarith
    · rw [min_eq_right h] at hu; linarith
  eq_of_dist_eq_zero {x y} h := by
    have h1 := branchT_le_left x y
    have h2 : branchT x y ≤ normT y := by rw [branchT_comm]; exact branchT_le_left y x
    exact eq_of_branchT_eq_normT (by linarith) (by linarith)

private lemma dist_treeAt {v : V} (x y : TreeAt v) :
    dist x y = normT x + normT y - 2 * branchT x y := rfl

private lemma dist_baseAt {v : V} (x : TreeAt v) : dist (baseAt v) x = normT x := by
  have hb : branchT (baseAt v) x = 0 :=
    le_antisymm (le_trans (branchT_le_left _ _) (by simp [baseAt, normT])) (branchT_nonneg _ _)
  rw [dist_treeAt, hb]; simp [baseAt, normT]

private lemma treeAt_four_point {v : V} (a b c d : TreeAt v) :
    dist a c + dist b d ≤ max (dist a b + dist c d) (dist a d + dist b c) := by
  suffices h : min (branchT a b + branchT c d) (branchT a d + branchT b c) ≤
      branchT a c + branchT b d by
    simp only [dist_treeAt]
    rcases min_le_iff.mp h with h1 | h2
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  have u1 := branchT_ultrametric a b c
  have u2 := branchT_ultrametric b c d
  have u3 := branchT_ultrametric c d a
  have u4 := branchT_ultrametric d a b
  simp only [branchT_comm c a, branchT_comm d b, branchT_comm d a] at u1 u2 u3 u4 ⊢
  rcases le_total (branchT a b) (branchT b c) with h1 | h1 <;>
    rcases le_total (branchT c d) (branchT a d) with h2 | h2 <;>
    rcases le_total (branchT a b) (branchT c d) with h3 | h3 <;>
    rcases le_total (branchT b c) (branchT a d) with h4 | h4
  all_goals
    simp only [min_def] at u1 u2 u3 u4 ⊢
    split_ifs at u1 u2 u3 u4 ⊢ <;> linarith

private noncomputable def walkPt {v : V} (l : List DEdge) (hl : IsRedWalk v l) (s : ℝ) :
    TreeAt v :=
  if hs : s ≤ 0 then baseAt v
  else if hle : s ≤ l.length then
    ⟨(l.take ⌈s⌉₊, s - ((⌈s⌉₊ : ℝ) - 1)), by
      have hspos : 0 < s := not_le.mp hs
      have hkpos : 1 ≤ ⌈s⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hspos).ne'
      have hkle : ⌈s⌉₊ ≤ l.length := Nat.ceil_le.mpr hle
      refine ⟨isRedWalk_take hl ⌈s⌉₊, Or.inr ⟨?_, ?_, ?_⟩⟩
      · intro he
        have := congrArg List.length he
        rw [List.length_take, Nat.min_eq_left hkle, List.length_nil] at this
        omega
      · have hlt : (⌈s⌉₊ : ℝ) - 1 < s := by
          have := Nat.ceil_lt_add_one hspos.le; linarith
        linarith
      · have := Nat.le_ceil s; linarith⟩
  else baseAt v

private lemma normT_walkPt {v : V} (l : List DEdge) (hl : IsRedWalk v l) {s : ℝ}
    (hs0 : 0 ≤ s) (hsl : s ≤ l.length) : normT (walkPt l hl s) = s := by
  by_cases h0 : s ≤ 0
  · have : s = 0 := le_antisymm h0 hs0
    subst this; simp [walkPt, baseAt, normT]
  · have hspos : 0 < s := not_le.mp h0
    have hkpos : 1 ≤ ⌈s⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hspos).ne'
    have hkle : ⌈s⌉₊ ≤ l.length := Nat.ceil_le.mpr hsl
    have hne : l.take ⌈s⌉₊ ≠ [] := by
      intro he; have := congrArg List.length he
      rw [List.length_take, Nat.min_eq_left hkle, List.length_nil] at this; omega
    simp only [walkPt, h0, hsl, ↓reduceDIte, normT, hne, ↓reduceIte, List.length_take,
      Nat.min_eq_left hkle]
    ring

private lemma walkPt_self {v : V} (x : TreeAt v) :
    walkPt x.1.1 x.2.1 (normT x) = x := by
  by_cases hne : x.1.1 = []
  · have ht0 : x.1.2 = 0 :=
      x.2.2.elim (fun h => h.2) (fun h => False.elim (h.1 hne))
    have hn : normT x = 0 := by simp [normT, hne]
    apply Subtype.ext
    rw [hn]; simp [walkPt, baseAt]
    exact Prod.ext hne.symm ht0.symm
  ·
    rcases x.2.2.resolve_left (fun h => hne h.1) with ⟨_, ht0, ht1⟩
    set n := x.1.1.length
    have hlen : 1 ≤ n := List.length_pos_iff.mpr hne
    have hnx : normT x = ((n : ℝ) - 1) + x.1.2 := by simp [normT, hne, n]
    have hspos : 0 < normT x := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hlen
      linarith
    have hsle : normT x ≤ x.1.1.length := by change normT x ≤ n; linarith
    have hceil : ⌈normT x⌉₊ = n := by
      refine le_antisymm (Nat.ceil_le.mpr hsle) ?_
      by_contra hlt
      have h1 := Nat.le_ceil (normT x)
      have h2 : (⌈normT x⌉₊ : ℝ) ≤ (n : ℝ) - 1 := by
        exact_mod_cast (show (⌈normT x⌉₊ : ℤ) ≤ (n : ℤ) - 1 by omega)
      linarith
    have hnle : ¬ (normT x ≤ 0) := not_le.mpr hspos
    have hval : (walkPt x.1.1 x.2.1 (normT x)).1 =
        (x.1.1.take ⌈normT x⌉₊, normT x - ((⌈normT x⌉₊ : ℝ) - 1)) := by
      have hw : ∀ (l : List DEdge) (hl : IsRedWalk v l) (s : ℝ) (h1 : ¬ s ≤ 0) (h2 : s ≤ l.length),
          (walkPt l hl s).1 = (l.take ⌈s⌉₊, s - ((⌈s⌉₊ : ℝ) - 1)) := by
        intro l hl s h1 h2; simp only [walkPt, h1, h2, ↓reduceDIte]
      exact hw x.1.1 x.2.1 (normT x) hnle hsle
    apply Subtype.ext
    rw [hval, hceil]
    exact Prod.ext List.take_length (by linarith)

private lemma branchT_walkPt {v : V} (x y : TreeAt v) {s : ℝ}
    (hs0 : 0 ≤ s) (hsx : s ≤ normT x) :
    branchT (walkPt x.1.1 x.2.1 s) y = min s (branchT x y) := by
  have hsl : s ≤ x.1.1.length := le_trans hsx (normT_le_length x)
  have hn : normT (walkPt x.1.1 x.2.1 s) = s := normT_walkPt x.1.1 x.2.1 hs0 hsl
  refine le_antisymm ?_ ?_
  · set r := branchT (walkPt x.1.1 x.2.1 s) y
    have hr0 : 0 ≤ r := branchT_nonneg _ _
    rcases (branchT_iff_ge _ y r hr0).mp le_rfl with ⟨hr1, hr2, hr3⟩
    rw [hn] at hr1
    refine le_min hr1 ((branchT_iff_ge x y r hr0).mpr ⟨le_trans hr1 hsx, hr2, ?_⟩)
    by_cases hspos : s ≤ 0
    · have : r = 0 := le_antisymm (le_trans hr1 hspos) hr0
      simp [this]
    · simp only [walkPt, hspos, hsl, ↓reduceDIte, lcp_take_left] at hr3
      exact le_trans hr3 (Nat.min_le_right _ _)
  · set r := min s (branchT x y)
    have hr0 : 0 ≤ r := le_min hs0 (branchT_nonneg x y)
    have hrs : r ≤ s := min_le_left _ _
    rcases (branchT_iff_ge x y r hr0).mp (min_le_right _ _) with ⟨_, hry, hrl⟩
    refine (branchT_iff_ge _ y r hr0).mpr ⟨by linarith, hry, ?_⟩
    by_cases hspos : s ≤ 0
    · have : r = 0 := le_antisymm (le_trans hrs hspos) hr0
      simp [this]
    · simp only [walkPt, hspos, hsl, ↓reduceDIte, lcp_take_left]
      exact le_min (Nat.ceil_mono hrs) hrl

private lemma dist_walkPt {v : V} (l : List DEdge) (hl : IsRedWalk v l) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) l.length) (ht : t ∈ Set.Icc (0 : ℝ) l.length) :
    dist (walkPt l hl s) (walkPt l hl t) = |s - t| := by
  by_cases hne : l = []
  · subst hne
    simp only [List.length_nil, Nat.cast_zero, Set.mem_Icc] at hs ht
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    simp [hs0, ht0]
  · let top : TreeAt v := ⟨(l, 1), hl, Or.inr ⟨hne, zero_lt_one, le_rfl⟩⟩
    have hnt : normT top = l.length := by simp [top, normT, hne]
    have h1 : branchT (walkPt top.1.1 top.2.1 s) (walkPt top.1.1 top.2.1 t) = min s t := by
      have hs' : s ≤ normT top := hnt.symm ▸ hs.2
      have ht' : t ≤ normT top := hnt.symm ▸ ht.2
      rw [branchT_walkPt top _ hs.1 hs', branchT_comm,
        branchT_walkPt top top ht.1 ht', branchT_self, min_eq_left ht']
    change normT (walkPt l hl s) + normT (walkPt l hl t) -
      2 * branchT (walkPt top.1.1 top.2.1 s) (walkPt top.1.1 top.2.1 t) = |s - t|
    rw [normT_walkPt l hl hs.1 hs.2, normT_walkPt l hl ht.1 ht.2, h1]
    rcases le_total s t with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

private noncomputable def geodSeg {v : V} (x y : TreeAt v) (s : ℝ) : TreeAt v :=
  let b := branchT x y
  if s ≤ normT x - b then
    walkPt x.1.1 x.2.1 (normT x - s)
  else
    walkPt y.1.1 y.2.1 (s - normT x + 2 * b)

private lemma isGeodesicSeg_geodSeg {v : V} (x y : TreeAt v) :
    IsGeodesicSeg x y (geodSeg x y) := by
  set b := branchT x y
  have hbx : b ≤ normT x := branchT_le_left x y
  have hby : b ≤ normT y := by dsimp [b]; rw [branchT_comm]; exact branchT_le_left y x
  have hb0 : 0 ≤ b := branchT_nonneg x y
  have hd : dist x y = normT x + normT y - 2 * b := rfl
  refine ⟨?_, ?_, ?_⟩
  · have h : (0 : ℝ) ≤ normT x - b := by linarith
    simp [geodSeg, b, h, walkPt_self]
  · by_cases h : dist x y ≤ normT x - b
    · have hby' : normT y = b := by linarith
      have hd' : dist x y = normT x - b := by linarith
      have heq : walkPt x.1.1 x.2.1 b = y := by
        refine eq_of_dist_eq_zero ?_
        rw [dist_treeAt, normT_walkPt x.1.1 x.2.1 hb0 (le_trans hbx (normT_le_length x)),
          branchT_walkPt x y hb0 hbx, min_eq_left le_rfl, hby']
        ring
      simp only [geodSeg, show b = branchT x y from rfl] at *
      rw [if_pos h, show normT x - dist x y = b by linarith, heq]
    · simp only [geodSeg, show b = branchT x y from rfl] at *
      rw [if_neg h, show dist x y - normT x + 2 * b = normT y by linarith, walkPt_self]
  · rintro s ⟨hs0, hsd⟩ t ⟨ht0, htd⟩
    have haux : ∀ u v', u ∈ Set.Icc (0 : ℝ) (dist x y) → v' ∈ Set.Icc (0 : ℝ) (dist x y) →
        u ≤ v' → dist (geodSeg x y u) (geodSeg x y v') = v' - u := by
      rintro u w ⟨hu0, hud⟩ ⟨hw0, hwd⟩ huw
      by_cases hu : u ≤ normT x - b <;> by_cases hw : w ≤ normT x - b
      · simp only [geodSeg, show branchT x y = b from rfl, hu, hw, ↓reduceIte]
        rw [dist_walkPt x.1.1 x.2.1
          ⟨by linarith, le_trans (by linarith) (normT_le_length x)⟩
          ⟨by linarith, le_trans (by linarith) (normT_le_length x)⟩,
          abs_of_nonneg (by linarith)]
        ring
      · simp only [geodSeg, show branchT x y = b from rfl, hu, hw, ↓reduceIte]
        set p := normT x - u
        set q := w - normT x + 2 * b
        have hp0 : 0 ≤ p := by linarith
        have hpx : p ≤ normT x := by linarith
        have hq0 : 0 ≤ q := by linarith
        have hqy : q ≤ normT y := by linarith
        have hbr : branchT (walkPt x.1.1 x.2.1 p) (walkPt y.1.1 y.2.1 q) = b := by
          rw [branchT_walkPt x _ hp0 hpx, branchT_comm x,
            branchT_walkPt y x hq0 hqy, branchT_comm y x,
            min_eq_right (by linarith : b ≤ q), min_eq_right (by linarith : b ≤ p)]
        rw [dist_treeAt, normT_walkPt x.1.1 x.2.1 hp0 (le_trans hpx (normT_le_length x)),
          normT_walkPt y.1.1 y.2.1 hq0 (le_trans hqy (normT_le_length y)), hbr]
        simp only [p, q]; ring
      · linarith
      · simp only [geodSeg, show branchT x y = b from rfl, hu, hw, ↓reduceIte]
        rw [dist_walkPt y.1.1 y.2.1
          ⟨by linarith, le_trans (by linarith) (normT_le_length y)⟩
          ⟨by linarith, le_trans (by linarith) (normT_le_length y)⟩,
          abs_of_nonpos (by linarith)]
        ring
    rcases le_total s t with h | h
    · rw [haux s t ⟨hs0, hsd⟩ ⟨ht0, htd⟩ h, abs_of_nonpos (by linarith)]; ring
    · rw [dist_comm, haux t s ⟨ht0, htd⟩ ⟨hs0, hsd⟩ h, abs_of_nonneg (by linarith)]

private lemma isCATMinusOne_treeAt (v : V) : IsCATMinusOne (TreeAt v) := by
  refine ⟨fun x y => ⟨geodSeg x y, isGeodesicSeg_geodSeg x y⟩, ?_⟩
  intro x y z γxy _ γzx x' y' z' cxy _ czx hxy _ hzx hdxy hdyz hdzx hcxy _ hczx s hs t ht
  set p := γxy s
  set q := γzx (dist z x - t)
  set p' := cxy s
  set q' := czx (hypDist z' x' - t)
  have hdxp : dist x p = s := by
    have h0 := hxy.2.2 0 ⟨le_rfl, dist_nonneg⟩ s hs
    rw [hxy.1, abs_of_nonpos (by linarith [hs.1])] at h0
    dsimp [p]; linarith
  have hdpy : dist p y = dist x y - s := by
    have h0 := hxy.2.2 s hs (dist x y) ⟨dist_nonneg, le_rfl⟩
    rw [hxy.2.1, abs_of_nonpos (by linarith [hs.2])] at h0
    dsimp [p]; linarith
  have hdxq : dist x q = t := by
    have hsub : dist z x - t ∈ Set.Icc (0 : ℝ) (dist z x) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h0 := hzx.2.2 (dist z x - t) hsub (dist z x) ⟨dist_nonneg, le_rfl⟩
    rw [hzx.2.1, dist_comm q x, abs_of_nonpos (by linarith [ht.1])] at h0
    linarith
  have hdqz : dist q z = dist z x - t := by
    have hsub : dist z x - t ∈ Set.Icc (0 : ℝ) (dist z x) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h0 := hzx.2.2 0 ⟨le_rfl, dist_nonneg⟩ (dist z x - t) hsub
    rw [hzx.1, dist_comm z q, abs_of_nonpos (by linarith [hsub.1])] at h0
    linarith
  have hs' : s ∈ Set.Icc (0 : ℝ) (hypDist x' y') := ⟨hs.1, hdxy.symm ▸ hs.2⟩
  have ht' : hypDist z' x' - t ∈ Set.Icc (0 : ℝ) (hypDist z' x') :=
    ⟨by linarith [ht.2, hdzx], by linarith [ht.1]⟩
  have hx'p' : hypDist x' p' = s := by
    rw [← hcxy.1, hcxy.2.2 0 ⟨le_rfl, hypDist_nonneg _ _⟩ s hs',
      abs_of_nonpos (by linarith [hs.1])]; ring
  have hp'y' : hypDist p' y' = dist x y - s := by
    rw [← hcxy.2.1, hcxy.2.2 s hs' (hypDist x' y') ⟨hypDist_nonneg _ _, le_rfl⟩,
      abs_of_nonpos (by linarith [hs'.2]), hdxy]; ring
  have hx'q' : hypDist x' q' = t := by
    rw [← hczx.2.1, hypDist_comm, hczx.2.2 _ ht' (hypDist z' x') ⟨hypDist_nonneg _ _, le_rfl⟩,
      abs_of_nonpos (by linarith [ht.1])]; ring
  have hq'z' : hypDist q' z' = dist z x - t := by
    rw [← hczx.1, hypDist_comm, hczx.2.2 0 ⟨le_rfl, hypDist_nonneg _ _⟩ _ ht',
      abs_of_nonpos (by linarith [ht'.1]), hdzx]; ring
  have hfp1 := treeAt_four_point x p y z
  have hfp2 := treeAt_four_point x p z q
  have hxz : dist x z = dist z x := dist_comm x z
  have hzq : dist z q = dist q z := dist_comm z q
  rw [hdxp, hdpy, hxz] at hfp1
  rw [hdxp, hdxq, hzq, hdqz, hxz] at hfp2
  have ht1 : hypDist x' p' ≤ hypDist x' q' + hypDist q' p' := hypDist_triangle x' q' p'
  have ht2 : hypDist x' q' ≤ hypDist x' p' + hypDist p' q' := hypDist_triangle x' p' q'
  have ht3 : hypDist y' z' ≤ hypDist y' p' + hypDist p' q' + hypDist q' z' :=
    le_trans (hypDist_triangle y' q' z')
      (add_le_add (hypDist_triangle y' p' q') le_rfl)
  rw [hypDist_comm q' p'] at ht1
  rw [hypDist_comm y' p'] at ht3
  rcases le_max_iff.mp hfp2 with h2 | h2
  · linarith
  · rcases le_max_iff.mp hfp1 with h1 | h1
    · linarith
    · linarith

private instance instProperSpaceTreeAt (v : V) : ProperSpace (TreeAt v) where
  isCompact_closedBall x r := by
    obtain ⟨N, hN⟩ := exists_nat_ge (normT x + max r 0)
    let W : Set {l : List DEdge // IsRedWalk v l} :=
      {w | w.1.length < N + 2}
    have hWfin : W.Finite := by
      have hU : Set.Finite (⋃ n ∈ Finset.range (N + 2),
          {l : List DEdge | IsRedWalk v l ∧ l.length = n}) :=
        (Finset.range (N + 2)).finite_toSet.biUnion fun n _ => finite_redWalks_len v n
      refine (hU.preimage Subtype.val_injective.injOn).subset fun w hw => ?_
      exact Set.mem_iUnion₂.mpr ⟨w.1.length, Finset.mem_range.mpr hw, w.2, rfl⟩
    let K : Set (TreeAt v) := {baseAt v} ∪
      ⋃ w ∈ W, walkPt w.1 w.2 '' Set.Icc (0 : ℝ) w.1.length
    have hKcomp : IsCompact K := by
      refine isCompact_singleton.union (hWfin.isCompact_biUnion fun w _ => ?_)
      refine isCompact_Icc.image_of_continuousOn ?_
      rw [Metric.continuousOn_iff]
      intro s hs ε hε
      exact ⟨ε, hε, fun t ht hst => by
        rw [dist_walkPt w.1 w.2 ht hs]; simpa [Real.dist_eq] using hst⟩
    refine hKcomp.of_isClosed_subset Metric.isClosed_closedBall ?_
    intro y hy
    rw [Metric.mem_closedBall] at hy
    have hny : normT y ≤ N := by
      have h1 : dist (baseAt v) y ≤ dist (baseAt v) x + dist x y := dist_triangle _ _ _
      rw [dist_baseAt, dist_baseAt, dist_comm x y] at h1
      linarith [le_max_left r 0]
    rcases y.2.2 with ⟨he, ht⟩ | ⟨hne, _, _⟩
    · left
      have : y = baseAt v := Subtype.ext (Prod.ext he ht)
      exact this
    · right
      have hly : y.1.1.length < N + 2 := by
        have := (normT_bounds hne).1
        have h' : (y.1.1.length : ℝ) < (N : ℝ) + 1 := by linarith
        have h'' : y.1.1.length < N + 1 := by exact_mod_cast h'
        omega
      exact Set.mem_iUnion₂.mpr ⟨⟨y.1.1, y.2.1⟩, hly, normT y,
        ⟨normT_nonneg y, normT_le_length y⟩, walkPt_self y⟩

/-! ### Section 4: Edge isometries and the discrete deck group `Gamma` -/

private noncomputable def stepFun (e : DEdge) (he : e.valid) (x : TreeAt e.dst) : TreeAt e.src :=
  match hx : x.1.1 with
  | [] => ⟨([e], 1), ⟨⟨he, rfl⟩, Or.inr ⟨by simp, zero_lt_one, le_rfl⟩⟩⟩
  | e₁ :: rest =>
    if h : e₁ = e.rev then
      match rest with
      | [] =>
        if ht : x.1.2 = 1 then baseAt e.src
        else ⟨([e], 1 - x.1.2), by
          rcases x.2.2 with ⟨hc, _⟩ | ⟨_, h0, h1⟩
          · exact absurd hx (by simp [hc])
          · have hlt : x.1.2 < 1 := lt_of_le_of_ne h1 ht
            exact ⟨⟨he, rfl⟩, Or.inr ⟨by simp, by linarith, by linarith⟩⟩⟩
      | e₂ :: r₂ =>
        ⟨(e₂ :: r₂, x.1.2), by
          have hw : IsRedWalk e.dst (e₁ :: e₂ :: r₂) := hx ▸ x.2.1
          rw [h] at hw
          have hr : IsRedWalk e.src (e₂ :: r₂) := by simpa using (isRedWalk_cons_iff.mp hw).2.2.1
          rcases x.2.2 with ⟨hc, _⟩ | ⟨_, h0, h1⟩
          · exact absurd hx (by simp [hc])
          · exact ⟨hr, Or.inr ⟨by simp, h0, h1⟩⟩⟩
    else
      ⟨(e :: e₁ :: rest, x.1.2), by
        have hw : IsRedWalk e.dst (e₁ :: rest) := hx ▸ x.2.1
        have hw' : IsRedWalk e.src (e :: e₁ :: rest) :=
          isRedWalk_cons_iff.mpr ⟨he, rfl, hw, fun _ _ hc => by cases hc; exact h⟩
        rcases x.2.2 with ⟨hc, _⟩ | ⟨_, h0, h1⟩
        · exact absurd hx (by simp [hc])
        · exact ⟨hw', Or.inr ⟨by simp, h0, h1⟩⟩⟩

private lemma stepFun_fst_nil (e : DEdge) (he : e.valid) {x : TreeAt e.dst} (hx : x.1.1 = []) :
    (stepFun e he x).1 = ([e], 1) := by
  rcases x with ⟨⟨l, t⟩, hl, hc⟩; simp only at hx; subst hx; rfl

private lemma stepFun_eq_rev_one (e : DEdge) (he : e.valid) {x : TreeAt e.dst}
    (hx : x.1.1 = [e.rev]) (ht : x.1.2 = 1) :
    stepFun e he x = baseAt e.src := by
  rcases x with ⟨⟨l, t⟩, hl, hc⟩; simp only at hx ht; subst hx ht; simp [stepFun]

private lemma stepFun_fst_rev_lt (e : DEdge) (he : e.valid) {x : TreeAt e.dst}
    (hx : x.1.1 = [e.rev]) (ht : x.1.2 ≠ 1) :
    (stepFun e he x).1 = ([e], 1 - x.1.2) := by
  rcases x with ⟨⟨l, t⟩, hl, hc⟩; simp only at hx ht; subst hx; simp [stepFun, ht]

private lemma stepFun_fst_rev_cons (e : DEdge) (he : e.valid) {x : TreeAt e.dst}
    {e₂ : DEdge} {r₂ : List DEdge} (hx : x.1.1 = e.rev :: e₂ :: r₂) :
    (stepFun e he x).1 = (e₂ :: r₂, x.1.2) := by
  rcases x with ⟨⟨l, t⟩, hl, hc⟩; simp only at hx; subst hx; simp [stepFun]

private lemma stepFun_fst_other (e : DEdge) (he : e.valid) {x : TreeAt e.dst}
    {e₁ : DEdge} {r : List DEdge} (hx : x.1.1 = e₁ :: r) (hne : e₁ ≠ e.rev) :
    (stepFun e he x).1 = (e :: e₁ :: r, x.1.2) := by
  rcases x with ⟨⟨l, t⟩, hl, hc⟩; simp only at hx; subst hx; simp [stepFun, hne]

private noncomputable def stepFunV (e : DEdge) {u w : V}
    (he : e.valid) (hs : e.src = u) (hd : e.dst = w) (x : TreeAt w) : TreeAt u :=
  hs ▸ stepFun e he (hd.symm ▸ x)

private lemma stepFunV_rev_cancel (e : DEdge) {u w : V}
    (he : e.valid) (hs : e.src = u) (hd : e.dst = w) (x : TreeAt w) :
    stepFunV e.rev (e.valid_rev.mpr he) (e.src_rev.trans hd) (e.dst_rev.trans hs)
      (stepFunV e he hs hd x) = x := by
  subst hs hd
  have hcast : ∀ {a b : V} (hab : a = b) (y : TreeAt a), (hab ▸ y : TreeAt b).1 = y.1 := by
    intro a b hab y; subst hab; rfl
  apply Subtype.ext
  rw [stepFunV, hcast, stepFunV]
  set z : TreeAt e.rev.dst := e.dst_rev.symm ▸ stepFun e he x
  have hz : z.1 = (stepFun e he x).1 := hcast _ _
  have he' : e.rev.valid := e.valid_rev.mpr he
  cases hlx : x.1.1 with
  | nil =>
    have htx : x.1.2 = 0 := by
      rcases x.2.2 with ⟨-, h⟩ | ⟨hc, -⟩
      · exact h
      · exact absurd hlx hc
    have hz1 : z.1 = ([e], 1) := hz.trans (stepFun_fst_nil e he hlx)
    rw [stepFun_eq_rev_one e.rev he' (by simp [hz1]) (congrArg Prod.snd hz1)]
    exact Prod.ext hlx.symm htx.symm
  | cons e₁ rest =>
    have htb : 0 < x.1.2 ∧ x.1.2 ≤ 1 := by
      rcases x.2.2 with ⟨hc, -⟩ | ⟨-, h0, h1⟩
      · simp [hlx] at hc
      · exact ⟨h0, h1⟩
    by_cases h : e₁ = e.rev
    · subst h
      cases rest with
      | nil =>
        by_cases ht : x.1.2 = 1
        · have hz1 : z.1 = ([], 0) := hz.trans (by rw [stepFun_eq_rev_one e he hlx ht]; rfl)
          rw [stepFun_fst_nil e.rev he' (congrArg Prod.fst hz1)]
          exact Prod.ext hlx.symm ht.symm
        · have hz1 : z.1 = ([e], 1 - x.1.2) := hz.trans (stepFun_fst_rev_lt e he hlx ht)
          have hne1 : z.1.2 ≠ 1 := by rw [congrArg Prod.snd hz1]; intro hc; linarith [htb.1]
          rw [stepFun_fst_rev_lt e.rev he' (by simpa using congrArg Prod.fst hz1) hne1,
            congrArg Prod.snd hz1, sub_sub_cancel]
          exact Prod.ext hlx.symm rfl
      | cons e₂ r₂ =>
        have hne : e₂ ≠ e.rev.rev := by
          have hw := hlx ▸ x.2.1
          exact (isRedWalk_cons_iff.mp hw).2.2.2 e₂ r₂ rfl
        have hz1 : z.1 = (e₂ :: r₂, x.1.2) := hz.trans (stepFun_fst_rev_cons e he hlx)
        rw [stepFun_fst_other e.rev he' (congrArg Prod.fst hz1) hne, congrArg Prod.snd hz1]
        exact Prod.ext hlx.symm rfl
    · have hz1 : z.1 = (e :: e₁ :: rest, x.1.2) := hz.trans (stepFun_fst_other e he hlx h)
      rw [stepFun_fst_rev_cons e.rev he' (by simpa using congrArg Prod.fst hz1),
        congrArg Prod.snd hz1]
      exact Prod.ext hlx.symm rfl

private lemma normT_of_val {v : V} {x : TreeAt v} {l : List DEdge} {t : ℝ}
    (h : x.1 = (l, t)) : normT x = if l = [] then 0 else ((l.length : ℝ) - 1) + t := by
  simp [normT, congrArg Prod.fst h, congrArg Prod.snd h]

private lemma stepFun_norm_pos {e : DEdge} (he : e.valid) {x : TreeAt e.dst}
    (hx : ∀ r, x.1.1 ≠ e.rev :: r) :
    normT (stepFun e he x) = normT x + 1 ∧ ∃ r, (stepFun e he x).1.1 = e :: r := by
  cases hl : x.1.1 with
  | nil =>
    have hs := stepFun_fst_nil e he hl
    rw [normT_of_val hs]
    exact ⟨by simp [normT, hl], [], congrArg Prod.fst hs⟩
  | cons e₁ rest =>
    have hne : e₁ ≠ e.rev := fun hc => hx rest (hl.trans (by rw [hc]))
    have hs := stepFun_fst_other e he hl hne
    rw [normT_of_val hs]
    exact ⟨by simp [normT, hl]; ring, e₁ :: rest, congrArg Prod.fst hs⟩

private lemma branchT_of_lists {v : V} (x y : TreeAt v) {la lb : List DEdge}
    (ha : x.1.1 = la) (hb : y.1.1 = lb) :
    branchT x y = if lcp la lb = min la.length lb.length then min (normT x) (normT y)
      else (lcp la lb : ℝ) := by
  simp [branchT, ha, hb]

private lemma dist_stepFun (e : DEdge) (he : e.valid) (x y : TreeAt e.dst) :
    dist (stepFun e he x) (stepFun e he y) = dist x y := by
  have hAA : ∀ a b : TreeAt e.dst, (∀ r, a.1.1 ≠ e.rev :: r) → (∀ r, b.1.1 ≠ e.rev :: r) →
      dist (stepFun e he a) (stepFun e he b) = dist a b := by
    intro a b ha hb
    have hna := (stepFun_norm_pos he ha).1
    have hnb := (stepFun_norm_pos he hb).1
    have hlist : ∀ u : TreeAt e.dst, (∀ r, u.1.1 ≠ e.rev :: r) →
        (stepFun e he u).1.1 = e :: u.1.1 := by
      intro u hu
      cases hl : u.1.1 with
      | nil => exact congrArg Prod.fst (stepFun_fst_nil e he hl)
      | cons e₁ r =>
        exact congrArg Prod.fst (stepFun_fst_other e he hl fun hc => hu r (hl.trans (by rw [hc])))
    have hbr : branchT (stepFun e he a) (stepFun e he b) = branchT a b + 1 := by
      rw [branchT_of_lists _ _ (hlist a ha) (hlist b hb)]
      have hl : lcp (e :: a.1.1) (e :: b.1.1) = lcp a.1.1 b.1.1 + 1 := by simp [lcp]
      have hm : min (e :: a.1.1).length (e :: b.1.1).length =
          min a.1.1.length b.1.1.length + 1 := by simp only [List.length_cons]; omega
      rw [hl, hm, hna, hnb]
      have hiff : (lcp a.1.1 b.1.1 + 1 = min a.1.1.length b.1.1.length + 1) ↔
          (lcp a.1.1 b.1.1 = min a.1.1.length b.1.1.length) := by omega
      simp only [hiff, branchT]
      split_ifs
      · rcases le_total (normT a) (normT b) with h | h
        · rw [min_eq_left h, min_eq_left (by linarith)]
        · rw [min_eq_right h, min_eq_right (by linarith)]
      · push_cast; rfl
    rw [dist_treeAt, dist_treeAt, hna, hnb, hbr]; ring
  have hAB : ∀ a b : TreeAt e.dst, (∀ r, a.1.1 ≠ e.rev :: r) → (∃ r, b.1.1 = e.rev :: r) →
      dist (stepFun e he a) (stepFun e he b) = dist a b := by
    intro a b ha ⟨rb, hrb⟩
    rcases stepFun_norm_pos he ha with ⟨hna, ra, hra⟩
    have hbr0 : branchT a b = 0 := by
      refine le_antisymm (le_trans (branchT_le_lcp a b) ?_) (branchT_nonneg a b)
      have : lcp a.1.1 b.1.1 = 0 := by
        rw [hrb]
        cases hl : a.1.1 with
        | nil => rfl
        | cons ea ra' =>
          simp [lcp, show ea ≠ e.rev from fun hc => ha ra' (hl.trans (by rw [hc]))]
      simp [this]
    cases rb with
    | nil =>
      have hnb : normT b = b.1.2 := by simp [normT, hrb]
      by_cases htb : b.1.2 = 1
      · rw [stepFun_eq_rev_one e he hrb htb, dist_comm, dist_baseAt, hna, dist_treeAt,
          hbr0, hnb, htb]; ring
      · have hsb := stepFun_fst_rev_lt e he hrb htb
        have hsbn : normT (stepFun e he b) = 1 - b.1.2 := by rw [normT_of_val hsb]; simp
        have hsbr : branchT (stepFun e he a) (stepFun e he b) = 1 - b.1.2 := by
          rw [branchT_of_lists _ _ hra (congrArg Prod.fst hsb)]
          have hl : lcp (e :: ra) [e] = 1 := by cases ra <;> simp [lcp]
          have hm : min (e :: ra).length [e].length = 1 := by simp
          have hb0 : 0 ≤ b.1.2 := by
            rcases b.2.2 with ⟨hc, -⟩ | ⟨-, h0, -⟩
            · simp [hrb] at hc
            · exact h0.le
          rw [hl, hm, if_pos rfl, hna, hsbn, min_eq_right (by linarith [normT_nonneg a])]
        rw [dist_treeAt, dist_treeAt, hna, hsbn, hsbr, hbr0, hnb]; ring
    | cons e₂ r₂ =>
      have hne2 : e₂ ≠ e := by
        have hw : IsRedWalk e.dst (e.rev :: e₂ :: r₂) := hrb ▸ b.2.1
        have := (isRedWalk_cons_iff.mp hw).2.2.2 e₂ r₂ rfl
        rwa [DEdge.rev_rev] at this
      have hsb := stepFun_fst_rev_cons e he hrb
      have hsbn : normT (stepFun e he b) = normT b - 1 := by
        rw [normT_of_val hsb]; simp [normT, hrb]; ring
      have hsbr : branchT (stepFun e he a) (stepFun e he b) = 0 := by
        refine le_antisymm (le_trans (branchT_le_lcp _ _) ?_) (branchT_nonneg _ _)
        rw [hra, congrArg Prod.fst hsb]; simp [lcp, hne2.symm]
      rw [dist_treeAt, dist_treeAt, hna, hsbn, hsbr, hbr0]; ring
  have hBB : ∀ a b : TreeAt e.dst, (∃ r, a.1.1 = e.rev :: r) → (∃ r, b.1.1 = e.rev :: r) →
      dist (stepFun e he a) (stepFun e he b) = dist a b := by
    intro a b ⟨ra, hra⟩ ⟨rb, hrb⟩
    have hsingle : ∀ u v : TreeAt e.dst, {e₂ : DEdge} → {r₂ : List DEdge} →
        u.1.1 = [e.rev] → v.1.1 = e.rev :: e₂ :: r₂ →
        dist (stepFun e he u) (stepFun e he v) = dist u v := by
      intro u w e₂ r₂ hu hw
      have hne2 : e₂ ≠ e := by
        have hww : IsRedWalk e.dst (e.rev :: e₂ :: r₂) := hw ▸ w.2.1
        have := (isRedWalk_cons_iff.mp hww).2.2.2 e₂ r₂ rfl
        rwa [DEdge.rev_rev] at this
      have hnu : normT u = u.1.2 := by simp [normT, hu]
      have hu1 : u.1.2 ≤ 1 := by
        rcases u.2.2 with ⟨hc, -⟩ | ⟨-, -, h⟩
        · simp [hu] at hc
        · exact h
      have hw1 : 1 ≤ normT w := by
        have := (normT_bounds (show w.1.1 ≠ [] by simp [hw])).1
        simp only [hw, List.length_cons] at this; push_cast at this; linarith
      have hbr : branchT u w = u.1.2 := by
        rw [branchT_of_lists _ _ hu hw]
        have hl : lcp [e.rev] (e.rev :: e₂ :: r₂) = 1 := by simp [lcp]
        have hm : min [e.rev].length (e.rev :: e₂ :: r₂).length = 1 := by simp
        rw [hl, hm, if_pos rfl, hnu, min_eq_left (le_trans hu1 hw1)]
      have hsw := stepFun_fst_rev_cons e he hw
      have hswn : normT (stepFun e he w) = normT w - 1 := by
        rw [normT_of_val hsw]; simp [normT, hw]; ring
      by_cases htu : u.1.2 = 1
      · rw [stepFun_eq_rev_one e he hu htu, dist_baseAt, hswn, dist_treeAt, hnu, hbr, htu]; ring
      · have hsu := stepFun_fst_rev_lt e he hu htu
        have hsun : normT (stepFun e he u) = 1 - u.1.2 := by rw [normT_of_val hsu]; simp
        have hsbr : branchT (stepFun e he u) (stepFun e he w) = 0 := by
          refine le_antisymm (le_trans (branchT_le_lcp _ _) ?_) (branchT_nonneg _ _)
          rw [congrArg Prod.fst hsu, congrArg Prod.fst hsw]; simp [lcp, hne2.symm]
        rw [dist_treeAt, hsun, hswn, hsbr, dist_treeAt, hnu, hbr]; ring
    cases ra with
    | nil =>
      cases rb with
      | nil =>
        have hna : normT a = a.1.2 := by simp [normT, hra]
        have hnb : normT b = b.1.2 := by simp [normT, hrb]
        have hdab : dist a b = |a.1.2 - b.1.2| := by
          rw [dist_treeAt, branchT_of_lists _ _ hra hrb, lcp_self, min_self, if_pos rfl, hna, hnb]
          rcases le_total a.1.2 b.1.2 with h | h
          · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
          · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
        rw [hdab]
        have ha1 : a.1.2 ≤ 1 := by
          rcases a.2.2 with ⟨hc, -⟩ | ⟨-, -, h⟩
          · simp [hra] at hc
          · exact h
        have hb1 : b.1.2 ≤ 1 := by
          rcases b.2.2 with ⟨hc, -⟩ | ⟨-, -, h⟩
          · simp [hrb] at hc
          · exact h
        by_cases hta : a.1.2 = 1 <;> by_cases htb : b.1.2 = 1
        · rw [stepFun_eq_rev_one e he hra hta, stepFun_eq_rev_one e he hrb htb, hta, htb]; simp
        · have hsb := stepFun_fst_rev_lt e he hrb htb
          rw [stepFun_eq_rev_one e he hra hta, dist_baseAt, normT_of_val hsb, hta]
          simp [abs_of_nonneg (by linarith : 0 ≤ 1 - b.1.2)]
        · have hsa := stepFun_fst_rev_lt e he hra hta
          rw [stepFun_eq_rev_one e he hrb htb, dist_comm, dist_baseAt, normT_of_val hsa, htb]
          simp [abs_of_nonpos (by linarith : a.1.2 - 1 ≤ 0)]
        · have hsa := stepFun_fst_rev_lt e he hra hta
          have hsb := stepFun_fst_rev_lt e he hrb htb
          have hsna : normT (stepFun e he a) = 1 - a.1.2 := by rw [normT_of_val hsa]; simp
          have hsnb : normT (stepFun e he b) = 1 - b.1.2 := by rw [normT_of_val hsb]; simp
          rw [dist_treeAt, branchT_of_lists _ _ (congrArg Prod.fst hsa) (congrArg Prod.fst hsb),
            lcp_self, min_self, if_pos rfl, hsna, hsnb]
          rcases le_total a.1.2 b.1.2 with h | h
          · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
          · rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
      | cons e₂ r₂ => exact hsingle a b hra hrb
    | cons e₁ r₁ =>
      cases rb with
      | nil => rw [dist_comm, dist_comm a b]; exact hsingle b a hrb hra
      | cons e₂ r₂ =>
        have hsa := stepFun_fst_rev_cons e he hra
        have hsb := stepFun_fst_rev_cons e he hrb
        have hsna : normT (stepFun e he a) = normT a - 1 := by
          rw [normT_of_val hsa]; simp [normT, hra]; ring
        have hsnb : normT (stepFun e he b) = normT b - 1 := by
          rw [normT_of_val hsb]; simp [normT, hrb]; ring
        have hsbr : branchT (stepFun e he a) (stepFun e he b) = branchT a b - 1 := by
          rw [branchT_of_lists _ _ (congrArg Prod.fst hsa) (congrArg Prod.fst hsb),
            branchT_of_lists _ _ hra hrb]
          have hl : lcp (e.rev :: e₁ :: r₁) (e.rev :: e₂ :: r₂) =
              lcp (e₁ :: r₁) (e₂ :: r₂) + 1 := by simp [lcp]
          have hm : min (e.rev :: e₁ :: r₁).length (e.rev :: e₂ :: r₂).length =
              min (e₁ :: r₁).length (e₂ :: r₂).length + 1 := by simp only [List.length_cons]; omega
          rw [hl, hm, hsna, hsnb]
          have hiff : (lcp (e₁ :: r₁) (e₂ :: r₂) + 1 =
              min (e₁ :: r₁).length (e₂ :: r₂).length + 1) ↔
              (lcp (e₁ :: r₁) (e₂ :: r₂) = min (e₁ :: r₁).length (e₂ :: r₂).length) := by omega
          simp only [hiff]
          split_ifs
          · rcases le_total (normT a) (normT b) with h | h
            · rw [min_eq_left h, min_eq_left (by linarith)]
            · rw [min_eq_right h, min_eq_right (by linarith)]
          · push_cast; ring
        rw [dist_treeAt, dist_treeAt, hsna, hsnb, hsbr]; ring
  by_cases hx : ∃ r, x.1.1 = e.rev :: r <;> by_cases hy : ∃ r, y.1.1 = e.rev :: r
  · exact hBB x y hx hy
  · push Not at hy; rw [dist_comm, dist_comm x y]; exact hAB y x hy hx
  · push Not at hx; exact hAB x y hx hy
  · push Not at hx hy; exact hAA x y hx hy

private noncomputable def stepIsoV (e : DEdge) {u w : V}
    (he : e.valid) (hs : e.src = u) (hd : e.dst = w) :
    TreeAt w ≃ᵢ TreeAt u where
  toFun := stepFunV e he hs hd
  invFun := stepFunV e.rev (e.valid_rev.mpr he) (e.src_rev.trans hd) (e.dst_rev.trans hs)
  left_inv := stepFunV_rev_cancel e he hs hd
  right_inv x := by
    have h := stepFunV_rev_cancel e.rev (e.valid_rev.mpr he)
      (e.src_rev.trans hd) (e.dst_rev.trans hs) x
    have hfun : ∀ (e₁ e₂ : DEdge) (heq : e₁ = e₂) (hv1 : e₁.valid) (hv2 : e₂.valid)
        (hs1 : e₁.src = u) (hs2 : e₂.src = u) (hd1 : e₁.dst = w) (hd2 : e₂.dst = w)
        (y : TreeAt w), stepFunV e₁ hv1 hs1 hd1 y = stepFunV e₂ hv2 hs2 hd2 y := by
      intro e₁ e₂ heq _ _ _ _ _ _ _; subst heq; rfl
    exact (hfun e e.rev.rev e.rev_rev.symm _ _ _ _ _ _ _).trans h
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    subst hs hd; exact dist_stepFun e he x y

private noncomputable def walkIso :
    {u v : V} → (l : List DEdge) → IsRedWalk u l → endVert u l = v → (TreeAt v ≃ᵢ TreeAt u)
  | _, _, [], _, he => he ▸ IsometryEquiv.refl _
  | _, _, e :: rest, hl, he =>
    let hc := isRedWalk_cons_iff.mp hl
    (walkIso rest hc.2.2.1 he).trans (stepIsoV e hc.1 hc.2.1 rfl)

private lemma walkIso_proof_irrel {u v : V} {l₁ l₂ : List DEdge} (hl : l₁ = l₂)
    (h₁ : IsRedWalk u l₁) (h₂ : IsRedWalk u l₂)
    (he₁ : endVert u l₁ = v) (he₂ : endVert u l₂ = v) (x : TreeAt v) :
    walkIso l₁ h₁ he₁ x = walkIso l₂ h₂ he₂ x := by
  subst hl; rfl

private lemma walkIso_apply_cons {e : DEdge} {u v : V} {rest : List DEdge}
    (hev : e.valid) (hs : e.src = u) (hrest : IsRedWalk e.dst rest)
    (hl : IsRedWalk u (e :: rest)) (he : endVert u (e :: rest) = v) (x : TreeAt v) :
    walkIso (e :: rest) hl he x =
      stepFunV e hev hs rfl (walkIso rest hrest he x) := rfl

private lemma walkIso_stepCons {e : DEdge} {v : V} {l : List DEdge}
    (hev : e.valid) (hl : IsRedWalk e.dst l) (he : endVert e.dst l = v) (x : TreeAt v) :
    walkIso (stepCons e l) (isRedWalk_stepCons hev hl).1
      ((isRedWalk_stepCons hev hl).2.trans he) x =
      stepFun e hev (walkIso l hl he x) := by
  cases l with
  | nil => subst he; rfl
  | cons e' rest =>
    by_cases h : e' = e.rev
    · subst h
      have hrest0 : IsRedWalk e.rev.dst rest := (isRedWalk_cons_iff.mp hl).2.2.1
      have hrest : IsRedWalk e.src rest := by rwa [e.dst_rev] at hrest0
      have he' : endVert e.src rest = v := by
        have h0 : endVert e.rev.dst rest = v := he
        rwa [e.dst_rev] at h0
      refine (walkIso_proof_irrel (by simp [stepCons]) _ hrest _ he' x).trans ?_
      set y := walkIso rest hrest he' x
      have h2 : walkIso (e.rev :: rest) hl he x =
          stepFunV e.rev (e.valid_rev.mpr hev) e.src_rev e.dst_rev y := by
        have hgen : ∀ {a b : V} (hab : a = b) (hd1 : e.rev.dst = a)
            (hr1 : IsRedWalk a rest) (hr2 : IsRedWalk b rest)
            (he1 : endVert a rest = v) (he2 : endVert b rest = v),
            stepFunV e.rev (e.valid_rev.mpr hev) e.src_rev hd1 (walkIso rest hr1 he1 x) =
            stepFunV e.rev (e.valid_rev.mpr hev) e.src_rev (hd1.trans hab)
              (walkIso rest hr2 he2 x) := by
          intro a b hab _ _ _ _ _; subst hab; rfl
        exact hgen e.dst_rev rfl hrest0 hrest he he'
      rw [h2]
      have hcan := stepFunV_rev_cancel e.rev (e.valid_rev.mpr hev) e.src_rev e.dst_rev y
      have hfun : ∀ (e₁ e₂ : DEdge) (heq : e₁ = e₂) (hv1 : e₁.valid) (hv2 : e₂.valid)
          (hs1 : e₁.src = e.src) (hs2 : e₂.src = e.src)
          (hd1 : e₁.dst = e.dst) (hd2 : e₂.dst = e.dst) (z : TreeAt e.dst),
          stepFunV e₁ hv1 hs1 hd1 z = stepFunV e₂ hv2 hs2 hd2 z := by
        intro e₁ e₂ heq _ _ _ _ _ _ _; subst heq; rfl
      exact ((hfun e e.rev.rev e.rev_rev.symm hev _ rfl _ rfl _ _).trans hcan).symm
    · have hsc : stepCons e (e' :: rest) = e :: e' :: rest := by simp [stepCons, h]
      exact walkIso_proof_irrel hsc _
        (isRedWalk_cons_iff.mpr ⟨hev, rfl, hl, fun _ _ hc => by cases hc; exact h⟩)
        _ he x

private lemma walkIso_redMul {u v w : V} {l₁ l₂ : List DEdge}
    (h₁ : IsRedWalk u l₁) (he₁ : endVert u l₁ = v)
    (h₂ : IsRedWalk v l₂) (he₂ : endVert v l₂ = w) (x : TreeAt w) :
    walkIso (redMul l₁ l₂) (isRedWalk_redMul h₁ he₁ h₂).1
      ((isRedWalk_redMul h₁ he₁ h₂).2.trans he₂) x =
      walkIso l₁ h₁ he₁ (walkIso l₂ h₂ he₂ x) := by
  induction l₁ generalizing u with
  | nil => subst he₁; rfl
  | cons e rest ih =>
    have hc := isRedWalk_cons_iff.mp h₁
    rcases hc with ⟨hev, rfl, hrest, -⟩
    have hm := isRedWalk_redMul hrest he₁ h₂
    have hstep := walkIso_stepCons hev hm.1 (hm.2.trans he₂) x
    exact hstep.trans (congrArg (stepFun e hev) (ih hrest he₁))

private lemma walkIso_baseAt {u v : V} (l : List DEdge) (hl : IsRedWalk u l)
    (he : endVert u l = v) :
    (walkIso l hl he (baseAt v)).1 = (l, if l = [] then 0 else 1) := by
  induction l generalizing u with
  | nil => subst he; rfl
  | cons e rest ih =>
    rcases isRedWalk_cons_iff.mp hl with ⟨hev, hsrc, hrest, hne⟩
    subst hsrc
    rw [walkIso_apply_cons hev rfl hrest]
    simp only [stepFunV]
    set y := walkIso rest hrest he (baseAt v)
    have hy : y.1 = (rest, if rest = [] then 0 else 1) := ih hrest he
    cases rest with
    | nil => exact stepFun_fst_nil e hev (congrArg Prod.fst hy)
    | cons e₂ r₂ =>
      rw [stepFun_fst_other e hev (congrArg Prod.fst hy) (hne e₂ r₂ rfl),
        congrArg Prod.snd hy]
      simp

private abbrev X : Type := TreeAt V.root
private def baseO : X := baseAt V.root

private def RedLoop : Type :=
  {l : List DEdge // IsRedWalk V.root l ∧ endVert V.root l = V.root}

private noncomputable def loopIso (g : RedLoop) : X ≃ᵢ X :=
  walkIso g.1 g.2.1 g.2.2

private lemma loopIso_baseO (g : RedLoop) :
    (loopIso g baseO).1 = (g.1, if g.1 = [] then 0 else 1) :=
  walkIso_baseAt g.1 g.2.1 g.2.2

private lemma loopIso_injective : Function.Injective loopIso := by
  intro g₁ g₂ h
  have h1 := loopIso_baseO g₁
  have h2 := loopIso_baseO g₂
  rw [h] at h1
  exact Subtype.ext (congrArg Prod.fst (h1.symm.trans h2))

private lemma dist_loopIso_baseO (g : RedLoop) :
    dist baseO (loopIso g baseO) = (g.1.length : ℝ) := by
  exact (dist_baseAt (loopIso g baseO)).trans (by
    rw [normT_of_val (loopIso_baseO g)]
    by_cases he : g.1 = [] <;> simp [he])

private noncomputable def deckGroup : Subgroup (X ≃ᵢ X) where
  carrier := Set.range loopIso
  one_mem' := ⟨⟨[], trivial, rfl⟩, by ext x; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
    refine ⟨⟨redMul g₁.1 g₂.1, (isRedWalk_redMul g₁.2.1 g₁.2.2 g₂.2.1).1,
      (isRedWalk_redMul g₁.2.1 g₁.2.2 g₂.2.1).2.trans g₂.2.2⟩, ?_⟩
    ext x
    exact walkIso_redMul g₁.2.1 g₁.2.2 g₂.2.1 g₂.2.2 x
  inv_mem' := by
    rintro _ ⟨g, rfl⟩
    let gr : RedLoop := ⟨revWalk g.1, isRedWalk_revWalk g.2.1 g.2.2⟩
    refine ⟨gr, ?_⟩
    apply IsometryEquiv.ext
    intro x
    apply (loopIso g).injective
    have hmul := walkIso_redMul g.2.1 g.2.2 gr.2.1 gr.2.2 x
    have hcancel : redMul g.1 gr.1 = [] := redMul_revWalk_right g.2.1 g.2.2
    have hlhs : walkIso (redMul g.1 gr.1) (isRedWalk_redMul g.2.1 g.2.2 gr.2.1).1
        ((isRedWalk_redMul g.2.1 g.2.2 gr.2.1).2.trans gr.2.2) x = x := by
      generalize_proofs h1 h2
      revert h1 h2
      rw [hcancel]
      intro _ _; rfl
    change loopIso g (loopIso gr x) = loopIso g ((loopIso g)⁻¹ x)
    have hinv : (loopIso g)⁻¹ x = (loopIso g).symm x := rfl
    rw [hinv, IsometryEquiv.apply_symm_apply]
    exact hmul.symm.trans hlhs

private noncomputable def loopEquiv : RedLoop ≃ deckGroup :=
  Equiv.ofBijective (fun g => ⟨loopIso g, g, rfl⟩)
    ⟨fun _ _ h => loopIso_injective (Subtype.ext_iff.mp h),
     fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩

private lemma dist_loopEquiv (g : RedLoop) :
    dist baseO ((loopEquiv g).1 baseO) = (g.1.length : ℝ) :=
  dist_loopIso_baseO g

private lemma isDiscrete_deckGroup : IsDiscreteIsomSubgroup baseO deckGroup := by
  intro R
  let S : Set RedLoop := {g : RedLoop | g.1.length ≤ ⌊max R 0⌋₊}
  have hS : S.Finite := by
    have hW : Set.Finite (⋃ n ∈ Finset.range (⌊max R 0⌋₊ + 1),
        {l : List DEdge | IsRedWalk V.root l ∧ l.length = n}) :=
      (Finset.range (⌊max R 0⌋₊ + 1)).finite_toSet.biUnion fun n _ =>
        finite_redWalks_len V.root n
    refine hW.preimage Subtype.val_injective.injOn |>.subset ?_
    intro g hg
    exact Set.mem_iUnion₂.mpr ⟨g.1.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hg),
      g.2.1, rfl⟩
  refine (hS.image loopEquiv).subset ?_
  intro γ hγ
  obtain ⟨g, rfl⟩ := loopEquiv.surjective γ
  refine ⟨g, ?_, rfl⟩
  have h1 : (g.1.length : ℝ) ≤ max R 0 := by
    have := dist_loopEquiv g; linarith [le_max_left R 0, hγ.out]
  exact Nat.le_floor h1

/-! ### Section 5: Free-product Poincare series and divergence type -/

private def SubLoop (i : Fin 9) : Type :=
  {u : List DEdge // u ≠ [] ∧ IsRedWalk (V.node [i] 0) u ∧
    endVert (V.node [i] 0) u = V.node [i] 0 ∧ DEdge.treeUp [] i ∉ u}

private inductive Act : Type
  | down : Fin 9 → Act
  | up : Act
  | pFwd : Act
  | pBwd : Act
  deriving DecidableEq

private instance : Fintype Act where
  elems := (Finset.univ.image Act.down) ∪ {Act.up, Act.pFwd, Act.pBwd}
  complete x := by cases x <;> simp

private def fwdPetal (w : List (Fin 9)) : List DEdge :=
  (List.finRange 10).map (DEdge.petalFwd w)

private def bwdPetal (w : List (Fin 9)) : List DEdge :=
  (List.finRange 10).reverse.map (DEdge.petalBwd w)

private def decodeAct : List (Fin 9) → List Act → List DEdge
  | _, [] => []
  | w, Act.down j :: as => DEdge.treeDown w j :: decodeAct (w ++ [j]) as
  | w, Act.up :: as =>
      match w.reverse with
      | [] => []
      | j :: r => DEdge.treeUp r.reverse j :: decodeAct r.reverse as
  | w, Act.pFwd :: as => fwdPetal w ++ decodeAct w as
  | w, Act.pBwd :: as => bwdPetal w ++ decodeAct w as

private def actEdgeLen : List Act → ℕ
  | [] => 0
  | Act.down _ :: as => 1 + actEdgeLen as
  | Act.up :: as => 1 + actEdgeLen as
  | Act.pFwd :: as => 10 + actEdgeLen as
  | Act.pBwd :: as => 10 + actEdgeLen as

private def actDepth : List Act → ℤ
  | [] => 0
  | Act.down _ :: as => 1 + actDepth as
  | Act.up :: as => -1 + actDepth as
  | Act.pFwd :: as => actDepth as
  | Act.pBwd :: as => actDepth as

private lemma forced_petalFwd (w : List (Fin 9)) (_ : w ≠ []) (v' : V)
    (hEnd : ∀ j : Fin 10, j.1 ≠ 0 → v' ≠ V.node w j.1) :
    ∀ (m : ℕ) (hm : m ≤ 10) (u : List DEdge),
      IsRedWalk (V.node w (if m = 10 then 0 else m)) u →
      endVert (V.node w (if m = 10 then 0 else m)) u = v' →
      (∀ (hm' : 0 < m) (hm10 : m < 10),
        ∀ e r, u = e :: r → e ≠ DEdge.petalBwd w ⟨m - 1, by omega⟩) →
      0 < m → m < 10 →
      ∃ rest, u = ((List.finRange 10).drop m).map (DEdge.petalFwd w) ++ rest ∧
        IsRedWalk (V.node w 0) rest ∧ endVert (V.node w 0) rest = v' := by
  intro m hm
  obtain ⟨d, rfl⟩ : ∃ d, m = 10 - d := ⟨10 - m, by omega⟩
  induction d with
  | zero => intro _ _ _ _ _ hlt; omega
  | succ d ih =>
    intro u hu he hnb hpos hlt
    set k := 10 - (d + 1)
    have hk0 : k ≠ 0 := by omega
    have hk10 : k ≠ 10 := by omega
    simp only [hk10, ↓reduceIte] at hu he
    cases u with
    | nil => exact absurd he.symm (hEnd ⟨k, by omega⟩ hk0)
    | cons e tail =>
      rcases isRedWalk_cons_iff.mp hu with ⟨hev, hsrc, htail, hnet⟩
      have heq : e = DEdge.petalFwd w ⟨k, by omega⟩ := by
        cases e with
        | rootLoop _ _ => simp [DEdge.src] at hsrc
        | treeDown w' j =>
          simp only [DEdge.src, treeV_eq_node_iff] at hsrc; omega
        | treeUp w' j =>
          simp only [DEdge.src, V.node.injEq] at hsrc; omega
        | petalFwd w' j =>
          simp only [DEdge.src, V.node.injEq] at hsrc
          rcases hsrc with ⟨hw', hj⟩
          rw [hw']; exact congrArg (DEdge.petalFwd w) (Fin.ext hj)
        | petalBwd w' j =>
          simp only [DEdge.src, V.node.injEq, petalNext] at hsrc
          rcases hsrc with ⟨hw', hj⟩
          split_ifs at hj with hj10
          · exact absurd hj.symm hk0
          · have hjm : j = ⟨k - 1, by dsimp [k]; omega⟩ := Fin.ext (by dsimp [k] at hj ⊢; omega)
            have heq' : DEdge.petalBwd w' j = DEdge.petalBwd w ⟨k - 1, by dsimp [k]; omega⟩ := by
              rw [hw', hjm]
            exact False.elim (hnb hpos hlt _ tail rfl heq')
      subst heq
      have hdrop : (List.finRange 10).drop k =
          ⟨k, by omega⟩ :: (List.finRange 10).drop (k + 1) := by
        rw [← List.getElem_cons_drop (h := by simp; omega)]
        simp
      by_cases hd0 : d = 0
      · subst hd0
        have hk9 : k = 9 := by omega
        have hdst : (DEdge.petalFwd w ⟨k, by omega⟩).dst = V.node w 0 := by
          simp [DEdge.dst, petalNext, hk9]
        have hnil : (List.finRange 10).drop (k + 1) = [] := by simp [hk9]
        refine ⟨tail, ?_, hdst ▸ htail, hdst ▸ he⟩
        rw [hdrop, hnil]; simp
      · have hk1 : k + 1 = 10 - d := by omega
        have hk1_lt : 10 - d < 10 := by omega
        have hdst : (DEdge.petalFwd w ⟨k, by dsimp [k]; omega⟩).dst =
            V.node w (if 10 - d = 10 then 0 else 10 - d) := by
          simp only [DEdge.dst, petalNext, hk1, show 10 - d ≠ 10 by omega, ↓reduceIte]
        rcases ih (by omega) tail (hdst ▸ htail) (hdst ▸ he)
          (fun _ _ e' r' hr' => by
            have := hnet e' r' hr'
            intro hc; apply this; rw [hc]; exact congrArg (DEdge.petalBwd w)
              (Fin.ext (by dsimp [k]; omega)))
          (by omega) hk1_lt with ⟨rest, hrest, hr1, hr2⟩
        refine ⟨rest, ?_, hr1, hr2⟩
        rw [hdrop, List.map_cons, List.cons_append, hk1, hrest]

private lemma forced_petalBwd (w : List (Fin 9)) (_ : w ≠ []) (v' : V)
    (hEnd : ∀ j : Fin 10, j.1 ≠ 0 → v' ≠ V.node w j.1) :
    ∀ (d : ℕ) (hd : d + 1 < 10) (u : List DEdge),
      IsRedWalk (V.node w (d + 1)) u →
      endVert (V.node w (d + 1)) u = v' →
      (∀ e r, u = e :: r → e ≠ DEdge.petalFwd w ⟨d + 1, by omega⟩) →
      ∃ rest, u = ((List.finRange (d + 1)).reverse.map
          (fun j => DEdge.petalBwd w ⟨j.1, by omega⟩)) ++ rest ∧
        IsRedWalk (V.node w 0) rest ∧ endVert (V.node w 0) rest = v' := by
  intro d
  induction d with
  | zero =>
    intro hd u hu he hnb
    cases u with
    | nil => exact absurd he.symm (hEnd (1 : Fin 10) (by decide))
    | cons e tail =>
      rcases isRedWalk_cons_iff.mp hu with ⟨_, hsrc, htail, _⟩
      have heq : e = DEdge.petalBwd w ⟨0, by omega⟩ := by
        cases e with
        | rootLoop _ _ => simp [DEdge.src] at hsrc
        | treeDown _ _ => simp [DEdge.src, treeV_eq_node_iff] at hsrc
        | treeUp _ _ => simp [DEdge.src] at hsrc
        | petalFwd w' j =>
          simp only [DEdge.src, V.node.injEq] at hsrc
          rcases hsrc with ⟨hw', hj⟩
          have hje : j = ⟨1, by omega⟩ := Fin.ext hj
          have heq' : DEdge.petalFwd w' j = DEdge.petalFwd w ⟨1, by omega⟩ := by rw [hw', hje]
          exact False.elim (hnb _ tail rfl heq')
        | petalBwd w' j =>
          simp only [DEdge.src, V.node.injEq, petalNext] at hsrc
          rcases hsrc with ⟨hw', hj⟩
          have hjn : j.1 + 1 ≠ 10 := by intro hc; simp [hc] at hj
          simp only [hjn, ↓reduceIte] at hj
          rw [hw']; exact congrArg (DEdge.petalBwd w) (Fin.ext (show j.1 = 0 by omega))
      subst heq
      exact ⟨tail, by simp [List.finRange_succ], htail, he⟩
  | succ d ih =>
    intro hd u hu he hnb
    cases u with
    | nil =>
      have hd2 : d + 2 < 10 := by omega
      exact absurd he.symm (hEnd ⟨d + 2, hd2⟩ (by simp))
    | cons e tail =>
      rcases isRedWalk_cons_iff.mp hu with ⟨_, hsrc, htail, hnet⟩
      have heq : e = DEdge.petalBwd w ⟨d + 1, by omega⟩ := by
        cases e with
        | rootLoop _ _ => simp [DEdge.src] at hsrc
        | treeDown _ _ => simp [DEdge.src, treeV_eq_node_iff] at hsrc
        | treeUp _ _ => simp [DEdge.src] at hsrc
        | petalFwd w' j =>
          simp only [DEdge.src, V.node.injEq] at hsrc
          rcases hsrc with ⟨hw', hj⟩
          have hje : j = ⟨d + 2, by omega⟩ := Fin.ext hj
          have heq' : DEdge.petalFwd w' j = DEdge.petalFwd w ⟨d + 2, by omega⟩ := by rw [hw', hje]
          exact False.elim (hnb _ tail rfl heq')
        | petalBwd w' j =>
          simp only [DEdge.src, V.node.injEq, petalNext] at hsrc
          rcases hsrc with ⟨hw', hj⟩
          have hjn : j.1 + 1 ≠ 10 := by intro hc; simp [hc] at hj
          simp only [hjn, ↓reduceIte] at hj
          rw [hw']; exact congrArg (DEdge.petalBwd w) (Fin.ext (show j.1 = d + 1 by omega))
      subst heq
      rcases ih (by omega) tail htail he (fun e' r' hr' => by
        simpa [DEdge.rev] using hnet e' r' hr') with
        ⟨rest, hrest, hr1, hr2⟩
      refine ⟨rest, ?_, hr1, hr2⟩
      rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, List.cons_append, List.map_reverse,
        List.map_map]
      congr 1
      rw [hrest, List.map_reverse]; rfl

private lemma exists_decode_subwalk (i : Fin 9) :
    ∀ (n : ℕ) (w w' : List (Fin 9)) (u : List DEdge),
      u.length = n → [i] <+: w → [i] <+: w' →
      IsRedWalk (V.node w 0) u → endVert (V.node w 0) u = V.node w' 0 →
      DEdge.treeUp [] i ∉ u →
      ∃ as : List Act, decodeAct w as = u ∧ u.length = actEdgeLen as ∧
        (w'.length : ℤ) - (w.length : ℤ) = actDepth as := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w w' u hlen hpw hpw' hu he hno
    have hw : w ≠ [] := by rintro rfl; simp at hpw
    cases u with
    | nil =>
      simp only [endVert, V.node.injEq] at he
      rcases he with ⟨rfl, -⟩
      exact ⟨[], rfl, rfl, by simp [actDepth]⟩
    | cons e tail =>
      rcases isRedWalk_cons_iff.mp hu with ⟨_, hsrc, htail, hnet⟩
      have hnot : DEdge.treeUp [] i ∉ tail := fun hm => hno (List.mem_cons_of_mem _ hm)
      have hEnd : ∀ j : Fin 10, j.1 ≠ 0 → V.node w' 0 ≠ V.node w j.1 := by
        intro j hj hc; simp at hc; exact hj hc.2.symm
      cases e with
      | rootLoop _ _ => simp [DEdge.src] at hsrc
      | treeDown u₀ j =>
        simp only [DEdge.src, treeV_eq_node_iff] at hsrc
        rcases hsrc with ⟨-, huw, -⟩
        have htail' : IsRedWalk (V.node (w ++ [j]) 0) tail := huw ▸ htail
        have he' : endVert (V.node (w ++ [j]) 0) tail = V.node w' 0 := huw ▸ he
        rcases ih tail.length (by simp [← hlen]) (w ++ [j]) w' tail rfl
          (hpw.trans (List.prefix_append w [j])) hpw' htail' he' hnot with
          ⟨as, has, hal, had⟩
        refine ⟨Act.down j :: as, by simp [decodeAct, has, huw],
          by simp [actEdgeLen, ← hal, add_comm], ?_⟩
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at had
        simp only [actDepth]; linarith
      | treeUp u₀ j =>
        simp only [DEdge.src, V.node.injEq] at hsrc
        rcases hsrc with ⟨hw_eq, -⟩
        subst hw_eq
        have hu₀ : u₀ ≠ [] := by
          rintro rfl
          rcases hpw with ⟨t, ht⟩
          have : i = j := by simpa using congrArg List.head? ht
          subst this
          exact hno List.mem_cons_self
        have hpu₀ : [i] <+: u₀ := by
          cases u₀ with
          | nil => exact absurd rfl hu₀
          | cons a r =>
            rcases hpw with ⟨t, ht⟩
            simp only [List.cons_append, List.cons.injEq] at ht
            exact ⟨r, by simp [ht.1]⟩
        have hdst : (DEdge.treeUp u₀ j).dst = V.node u₀ 0 := by
          cases u₀ with
          | nil => exact absurd rfl hu₀
          | cons a r => rfl
        rcases ih tail.length (by simp [← hlen]) u₀ w' tail rfl hpu₀ hpw'
          (hdst ▸ htail) (hdst ▸ he) hnot with ⟨as, has, hal, had⟩
        refine ⟨Act.up :: as, by simp [decodeAct, has],
          by simp [actEdgeLen, ← hal, add_comm], ?_⟩
        simp only [actDepth, List.length_append, List.length_singleton, Nat.cast_add,
          Nat.cast_one]
        linarith
      | petalFwd u₀ j =>
        simp only [DEdge.src, V.node.injEq] at hsrc
        rcases hsrc with ⟨hw', hj0⟩
        have hdst : (DEdge.petalFwd u₀ j).dst = V.node w 1 := by
          simp [DEdge.dst, hw', hj0, petalNext]
        have hrev : (DEdge.petalFwd u₀ j).rev = DEdge.petalBwd w ⟨0, by omega⟩ := by
          simp only [DEdge.rev, hw']; exact congrArg (DEdge.petalBwd w) (Fin.ext hj0)
        rcases forced_petalFwd w hw (V.node w' 0) hEnd 1 (by omega) tail (hdst ▸ htail)
          (hdst ▸ he) (fun _ _ e' r' hr' => hrev ▸ hnet e' r' hr') (by omega) (by omega) with
          ⟨rest, hrest, hr1, hr2⟩
        have hlen_rest : rest.length + 10 = n := by
          have := congrArg List.length hrest
          simp at this; simp at hlen; omega
        have hno_rest : DEdge.treeUp [] i ∉ rest := fun hm =>
          hnot (hrest ▸ List.mem_append_right _ hm)
        rcases ih rest.length (by omega) w w' rest rfl hpw hpw' hr1 hr2 hno_rest with
          ⟨as, has, hal, had⟩
        refine ⟨Act.pFwd :: as, ?_, ?_, by simpa [actDepth] using had⟩
        · simp only [decodeAct, fwdPetal, has]
          have hfr : List.finRange 10 = (0 : Fin 10) :: (List.finRange 10).drop 1 := by decide
          rw [hfr, List.map_cons, List.cons_append, hrest, hw']
          have hj : (0 : Fin 10) = j := Fin.ext hj0.symm
          rw [hj]
        · have hl0 : tail.length + 1 = n := hlen
          rw [List.length_cons, actEdgeLen, ← hal]; omega
      | petalBwd u₀ j =>
        simp only [DEdge.src, V.node.injEq, petalNext] at hsrc
        rcases hsrc with ⟨hw', hj9⟩
        have hj : j = (9 : Fin 10) := by
          have hjlt : j.1 < 10 := j.2
          by_cases h10 : j.1 + 1 = 10
          · exact Fin.ext (show j.1 = 9 by omega)
          · simp [h10] at hj9
        have hdst : (DEdge.petalBwd u₀ j).dst = V.node w 9 := by simp [DEdge.dst, hw', hj]
        have hrev : (DEdge.petalBwd u₀ j).rev = DEdge.petalFwd w ⟨9, by omega⟩ := by
          simp [DEdge.rev, hw', hj]
        rcases forced_petalBwd w hw (V.node w' 0) hEnd 8 (by omega) tail (hdst ▸ htail)
          (hdst ▸ he) (fun e' r' hr' => hrev ▸ hnet e' r' hr') with ⟨rest, hrest, hr1, hr2⟩
        have hlen_rest : rest.length + 10 = n := by
          have := congrArg List.length hrest
          simp at this; simp at hlen; omega
        have hno_rest : DEdge.treeUp [] i ∉ rest := fun hm =>
          hnot (hrest ▸ List.mem_append_right _ hm)
        rcases ih rest.length (by omega) w w' rest rfl hpw hpw' hr1 hr2 hno_rest with
          ⟨as, has, hal, had⟩
        refine ⟨Act.pBwd :: as, ?_, ?_, by simpa [actDepth] using had⟩
        · simp only [decodeAct, bwdPetal, has, hrest]
          have hfr : List.finRange 10 =
              (List.finRange 9).map (Fin.castLE (by decide)) ++ [(9 : Fin 10)] := by decide
          rw [hfr, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.map_cons, List.cons_append, List.map_reverse, List.map_map, List.map_reverse,
            hw', hj]
          rfl
        · have hl0 : tail.length + 1 = n := hlen
          rw [List.length_cons, actEdgeLen, ← hal]; omega

private lemma has_petal_of_subloop_aux (i : Fin 9) (as : List Act)
    (hne : as ≠ [])
    (hred : IsRedWalk (V.node [i] 0) (decodeAct [i] as))
    (hend : endVert (V.node [i] 0) (decodeAct [i] as) = V.node [i] 0)
    (hnoUp : DEdge.treeUp [] i ∉ decodeAct [i] as) :
    Act.pFwd ∈ as ∨ Act.pBwd ∈ as := by
  by_contra hno
  push Not at hno
  have htree : ∀ (as' : List Act) (u : List (Fin 9)),
      u ≠ [] → Act.pFwd ∉ as' → Act.pBwd ∉ as' →
      IsRedWalk (V.node u 0) (decodeAct u as') →
      ∀ j, as'.head? = some (Act.down j) →
        ∀ r, endVert (V.node u 0) (decodeAct u as') = V.node r 0 → u.length < r.length := by
    intro as'
    induction as' with
    | nil => simp
    | cons a tail ih =>
      intro u _ hnf hnb hr j ha r hend'
      simp only [List.head?_cons, Option.some.injEq] at ha
      subst ha
      have htail : IsRedWalk (V.node (u ++ [j]) 0) (decodeAct (u ++ [j]) tail) :=
        (isRedWalk_cons_iff.mp hr).2.2.1
      cases tail with
      | nil =>
        simp only [decodeAct, endVert] at hend'
        rcases hend' with ⟨rfl, -⟩; simp
      | cons a₂ t₂ =>
        cases a₂ with
        | pFwd => exact False.elim (hnf (List.mem_cons_of_mem _ List.mem_cons_self))
        | pBwd => exact False.elim (hnb (List.mem_cons_of_mem _ List.mem_cons_self))
        | up =>
          have hne' := (isRedWalk_cons_iff.mp hr).2.2.2
          have hdec2 : decodeAct (u ++ [j]) (Act.up :: t₂) =
              DEdge.treeUp u j :: decodeAct u t₂ := by simp [decodeAct]
          exact False.elim (hne' _ _ hdec2 rfl)
        | down j₂ =>
          have := ih (u ++ [j]) (by simp)
            (fun h => hnf (List.mem_cons_of_mem _ h))
            (fun h => hnb (List.mem_cons_of_mem _ h))
            htail j₂ rfl r hend'
          simp at this; omega
  cases as with
  | nil => exact hne rfl
  | cons a tail =>
    cases a with
    | pFwd => exact hno.1 List.mem_cons_self
    | pBwd => exact hno.2 List.mem_cons_self
    | up => exact hnoUp (by simp [decodeAct])
    | down j =>
      have := htree (Act.down j :: tail) [i] (by simp) hno.1 hno.2 hred j rfl [i] hend
      omega

private noncomputable def letterWt (s : ℝ) : Act → ℝ
  | Act.down _ => (1 / 3) * Real.exp (-s)
  | Act.up => 3 * Real.exp (-s)
  | Act.pFwd => Real.exp (-10 * s)
  | Act.pBwd => Real.exp (-10 * s)

private noncomputable def actWt (s : ℝ) (as : List Act) : ℝ :=
  (as.map (letterWt s)).prod

private lemma letterWt_nonneg (s : ℝ) (a : Act) : 0 ≤ letterWt s a := by
  cases a <;> simp only [letterWt] <;> positivity

private lemma actWt_nonneg (s : ℝ) (as : List Act) : 0 ≤ actWt s as :=
  List.prod_nonneg fun _ hm => by
    rcases List.mem_map.mp hm with ⟨a, _, rfl⟩; exact letterWt_nonneg s a

private lemma actWt_eq (s : ℝ) (as : List Act) :
    actWt s as = ((3 : ℝ) ^ (-actDepth as)) * Real.exp (-s * actEdgeLen as) := by
  induction as with
  | nil => simp [actWt, actDepth, actEdgeLen]
  | cons a tail ih =>
    cases a <;>
      simp only [actWt, List.map_cons, List.prod_cons, actDepth, actEdgeLen, letterWt,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at ih ⊢ <;>
      rw [ih]
    · have hz : (3 : ℝ) ^ (-(1 + actDepth tail)) = (1 / 3) * (3 : ℝ) ^ (-actDepth tail) := by
        rw [show -(1 + actDepth tail) = -1 + -actDepth tail by ring, zpow_add₀ (by norm_num)]
        norm_num
      rw [hz, show -s * (1 + (actEdgeLen tail : ℝ)) = -s + -s * actEdgeLen tail by ring,
        Real.exp_add]; ring
    · have hz : (3 : ℝ) ^ (-(-1 + actDepth tail)) = 3 * (3 : ℝ) ^ (-actDepth tail) := by
        rw [show -(-1 + actDepth tail) = 1 + -actDepth tail by ring, zpow_add₀ (by norm_num)]
        norm_num
      rw [hz, show -s * (1 + (actEdgeLen tail : ℝ)) = -s + -s * actEdgeLen tail by ring,
        Real.exp_add]; ring
    · rw [show -s * (10 + (actEdgeLen tail : ℝ)) = -10 * s + -s * actEdgeLen tail by ring,
        Real.exp_add]; ring
    · rw [show -s * (10 + (actEdgeLen tail : ℝ)) = -10 * s + -s * actEdgeLen tail by ring,
        Real.exp_add]; ring

private noncomputable def rhoAct (s : ℝ) : ℝ :=
  6 * Real.exp (-s) + 2 * Real.exp (-10 * s)

private lemma sum_letterWt (s : ℝ) : ∑ a : Act, letterWt s a = rhoAct s := by
  have huniv : (Finset.univ : Finset Act) =
      (Finset.univ.image Act.down) ∪ {Act.up, Act.pFwd, Act.pBwd} := by
    ext x; cases x <;> simp
  have hdisj : Disjoint (Finset.univ.image Act.down)
      ({Act.up, Act.pFwd, Act.pBwd} : Finset Act) := by simp [Finset.disjoint_left]
  rw [huniv, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
  simp [letterWt, rhoAct]
  ring

private lemma myHasSumSigma {ι : Type*} {α : ι → Type*} {f : (Σ i, α i) → ℝ}
    {g : ι → ℝ} {a : ℝ} (hnn : ∀ p, 0 ≤ f p)
    (hf : ∀ i, HasSum (fun x => f ⟨i, x⟩) (g i)) (hg : HasSum g a) :
    HasSum f a :=
  hg.sigma_of_hasSum hf ((summable_sigma_of_nonneg hnn).mpr
    ⟨fun i => (hf i).summable, hg.summable.congr fun i => (hf i).tsum_eq.symm⟩)

private lemma myHasSumProd {α β : Type*} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : α × β => f p.1 * g p.2) (a * b) := by
  have hsum : Summable (fun p : α × β => f p.1 * g p.2) :=
    (summable_prod_of_nonneg fun p => mul_nonneg (hf0 p.1) (hg0 p.2)).mpr
      ⟨fun x => hg.summable.mul_left (f x),
       by simp_rw [tsum_mul_left, hg.tsum_eq]; exact hf.summable.mul_right b⟩
  have ht : (∑' p : α × β, f p.1 * g p.2) = a * b := by
    rw [hsum.tsum_prod' fun x => hg.summable.mul_left (f x)]
    simp_rw [tsum_mul_left, hg.tsum_eq, tsum_mul_right, hf.tsum_eq]
  exact ht ▸ hsum.hasSum

private lemma summable_actWt {s : ℝ} (hr : rhoAct s < 1) :
    Summable (actWt s) ∧ ∑' as : List Act, actWt s as = (1 - rhoAct s)⁻¹ := by
  have hr0 : 0 ≤ rhoAct s := by unfold rhoAct; positivity
  let e : (Σ m : ℕ, Fin m → Act) ≃ List Act :=
    { toFun := fun ⟨_, f⟩ => List.ofFn f
      invFun := fun l => ⟨l.length, l.get⟩
      left_inv := fun ⟨m, f⟩ => by
        ext
        · simp
        · simp [Fin.heq_fun_iff]
      right_inv := fun l => List.ofFn_get l }
  have hrow : ∀ m : ℕ, HasSum (fun f : Fin m → Act => actWt s (List.ofFn f)) (rhoAct s ^ m) := by
    intro m
    have hval : (∑ f : Fin m → Act, actWt s (List.ofFn f)) = rhoAct s ^ m := by
      have hprod : ∀ f : Fin m → Act, actWt s (List.ofFn f) = ∏ k : Fin m, letterWt s (f k) := by
        intro f; simp [actWt, List.map_ofFn, List.prod_ofFn]
      simp_rw [hprod, ← Fintype.prod_sum, sum_letterWt]; simp
    exact hval ▸ hasSum_fintype _
  have hgeom : HasSum (fun m : ℕ => rhoAct s ^ m) (1 - rhoAct s)⁻¹ :=
    hasSum_geometric_of_lt_one hr0 hr
  have hsig : HasSum (fun p : Σ m : ℕ, Fin m → Act => actWt s (e p)) (1 - rhoAct s)⁻¹ :=
    myHasSumSigma (fun p => actWt_nonneg s (e p)) hrow hgeom
  have hsig' : HasSum (actWt s) (1 - rhoAct s)⁻¹ := (Equiv.hasSum_iff e).mp hsig
  clear hsig; rename' hsig' => hsig
  exact ⟨hsig.summable, hsig.tsum_eq⟩

private lemma rhoAct_s0_lt_one : rhoAct (Real.log (13 / 2)) < 1 := by
  have h1 : Real.exp (-Real.log (13 / 2)) = 2 / 13 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have h2 : Real.exp (-10 * Real.log (13 / 2)) = (2 / 13 : ℝ) ^ 10 := by
    rw [show -10 * Real.log (13 / 2) = (10 : ℕ) * (-Real.log (13 / 2)) by push_cast; ring,
      Real.exp_nat_mul, h1]
  rw [rhoAct, h1, h2]
  norm_num

private lemma summable_subLoop (i : Fin 9) {s : ℝ} (hs : Real.log (13 / 2) ≤ s) :
    Summable (fun u : SubLoop i => Real.exp (-s * ((u.1.length : ℝ) + 2))) := by
  have hex : ∀ u : SubLoop i, ∃ as : List Act,
      decodeAct [i] as = u.1 ∧ u.1.length = actEdgeLen as ∧ actDepth as = 0 := by
    intro u
    rcases exists_decode_subwalk i u.1.length [i] [i] u.1 rfl
      (List.prefix_refl _) (List.prefix_refl _) u.2.2.1 u.2.2.2.1 u.2.2.2.2 with
      ⟨as, h1, h2, h3⟩
    exact ⟨as, h1, h2, by simpa using h3.symm⟩
  let enc : SubLoop i → List Act := fun u => Classical.choose (hex u)
  have henc_inj : Function.Injective enc := by
    intro u₁ u₂ h
    have h1 := (Classical.choose_spec (hex u₁)).1
    have h2 := (Classical.choose_spec (hex u₂)).1
    exact Subtype.ext (h1.symm.trans ((congrArg (decodeAct [i]) h).trans h2))
  have hcomp : Summable (fun u : SubLoop i => actWt (Real.log (13 / 2)) (enc u)) :=
    (summable_actWt rhoAct_s0_lt_one).1.comp_injective henc_inj
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun u => ?_) hcomp
  rcases Classical.choose_spec (hex u) with ⟨_, hlen, hdep⟩
  rw [actWt_eq, hdep, ← hlen]
  simp only [neg_zero, zpow_zero, one_mul]
  apply Real.exp_le_exp.mpr
  have hs0 : 0 < Real.log (13 / 2) := Real.log_pos (by norm_num)
  nlinarith [show (0 : ℝ) ≤ u.1.length from Nat.cast_nonneg _]

private noncomputable def subWeight (i : Fin 9) (s : ℝ) : ℝ :=
  ∑' u : SubLoop i, Real.exp (-s * ((u.1.length : ℝ) + 2))

private lemma subWeight_nonneg (i : Fin 9) (s : ℝ) : 0 ≤ subWeight i s :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

private lemma fwdPetal_redWalk (w : List (Fin 9)) (hw : w ≠ []) :
    IsRedWalk (V.node w 0) (fwdPetal w) ∧
      endVert (V.node w 0) (fwdPetal w) = V.node w 0 := by
  have haux : ∀ d : ℕ, d ≤ 9 →
      IsRedWalk (V.node w (9 - d)) (((List.finRange 10).drop (9 - d)).map (DEdge.petalFwd w)) ∧
      endVert (V.node w (9 - d)) (((List.finRange 10).drop (9 - d)).map (DEdge.petalFwd w)) =
        V.node w 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      have hd9 : (List.finRange 10).drop 9 = [(9 : Fin 10)] := by decide
      simp [hd9, IsRedWalk, endVert, DEdge.valid, hw, DEdge.src, DEdge.dst, petalNext]
    | succ d ih =>
      intro hds
      set m := 9 - (d + 1)
      have hm1 : m + 1 = 9 - d := by dsimp [m]; omega
      have hmlt : m < 10 := by dsimp [m]; omega
      have hdlt : 9 - d < 10 := by omega
      have hdm : (List.finRange 10).drop m =
          ⟨m, hmlt⟩ :: (List.finRange 10).drop (9 - d) := by
        have hlen : m < (List.finRange 10).length := by simpa using hmlt
        rw [← hm1, ← List.getElem_cons_drop hlen]; simp
      have hdm1 : (List.finRange 10).drop (9 - d) =
          ⟨9 - d, hdlt⟩ :: (List.finRange 10).drop (9 - d + 1) := by
        have hlen : 9 - d < (List.finRange 10).length := by simpa using hdlt
        rw [← List.getElem_cons_drop hlen]; simp
      rcases ih (by omega) with ⟨hr, he⟩
      have hdst : (DEdge.petalFwd w ⟨m, hmlt⟩).dst = V.node w (9 - d) := by
        simp only [DEdge.dst, petalNext, hm1, show 9 - d ≠ 10 by omega, ↓reduceIte]
      rw [hdm, List.map_cons]
      refine ⟨isRedWalk_cons_iff.mpr ⟨hw, rfl, hdst.symm ▸ hr, ?_⟩,
        by change endVert (DEdge.petalFwd w ⟨m, hmlt⟩).dst _ = _; rw [hdst]; exact he⟩
      intro e' _ hc; rw [hdm1] at hc; simp only [List.map_cons, List.cons.injEq] at hc
      rw [← hc.1]; simp [DEdge.rev]
  simpa [fwdPetal] using haux 9 le_rfl

private lemma subWeight_pos (i : Fin 9) {s : ℝ} (hs : Real.log (13 / 2) ≤ s) :
    0 < subWeight i s := by
  let u₀ : SubLoop i := ⟨fwdPetal [i], by simp [fwdPetal],
    (fwdPetal_redWalk [i] (by simp)).1, (fwdPetal_redWalk [i] (by simp)).2,
    by simp [fwdPetal]⟩
  exact (summable_subLoop i hs).tsum_pos (fun _ => (Real.exp_pos _).le) u₀ (Real.exp_pos _)

private def isPetal : Act → Bool
  | Act.pFwd => true
  | Act.pBwd => true
  | _ => false

private lemma split_first_petal {as : List Act} (hp : Act.pFwd ∈ as ∨ Act.pBwd ∈ as) :
    ∃ (a₁ : List Act) (b : Bool) (a₂ : List Act),
      (∀ x ∈ a₁, isPetal x = false) ∧
      as = a₁ ++ (if b then Act.pFwd else Act.pBwd) :: a₂ := by
  induction as with
  | nil => simp at hp
  | cons a tail ih =>
    cases a with
    | pFwd => exact ⟨[], true, tail, by simp, rfl⟩
    | pBwd => exact ⟨[], false, tail, by simp, rfl⟩
    | down j =>
      have hp' : Act.pFwd ∈ tail ∨ Act.pBwd ∈ tail := by simpa using hp
      rcases ih hp' with ⟨a₁, b, a₂, h1, h2⟩
      refine ⟨Act.down j :: a₁, b, a₂, ?_, by simp [h2]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · rfl
      · exact h1 x hx'
    | up =>
      have hp' : Act.pFwd ∈ tail ∨ Act.pBwd ∈ tail := by simpa using hp
      rcases ih hp' with ⟨a₁, b, a₂, h1, h2⟩
      refine ⟨Act.up :: a₁, b, a₂, ?_, by simp [h2]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · rfl
      · exact h1 x hx'

private lemma subWeight_log8_small (i : Fin 9) : subWeight i (Real.log 8) < 1 / 100 := by
  set s := Real.log 8
  have he1 : Real.exp (-s) = 1 / 8 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have he10 : Real.exp (-10 * s) = (1 / 8 : ℝ) ^ 10 := by
    rw [show -10 * s = (10 : ℕ) * (-s) by push_cast; ring, Real.exp_nat_mul, he1]
  have hrho : rhoAct s < 4 / 5 := by rw [rhoAct, he1, he10]; norm_num
  have hsum := summable_actWt (lt_trans hrho (by norm_num))
  have hex : ∀ u : SubLoop i, ∃ p : List Act × Bool × List Act,
      (∀ x ∈ p.1, isPetal x = false) ∧
      decodeAct [i] (p.1 ++ (if p.2.1 then Act.pFwd else Act.pBwd) :: p.2.2) = u.1 ∧
      Real.exp (-s * u.1.length) =
        actWt s p.1 * Real.exp (-10 * s) * actWt s p.2.2 := by
    intro u
    rcases exists_decode_subwalk i u.1.length [i] [i] u.1 rfl
      (List.prefix_refl _) (List.prefix_refl _) u.2.2.1 u.2.2.2.1 u.2.2.2.2 with
      ⟨as, hdec, hlen, hdep⟩
    have has_ne : as ≠ [] := by rintro rfl; exact u.2.1 hdec.symm
    have hdep0 : actDepth as = 0 := by simpa using hdep.symm
    have hp : Act.pFwd ∈ as ∨ Act.pBwd ∈ as := by
      -- Prove directly via `hdep0`: no petals gives non-backtracking tree walk contradiction.
      exact has_petal_of_subloop_aux i as has_ne (hdec.symm ▸ u.2.2.1)
        (hdec.symm ▸ u.2.2.2.1) (hdec.symm ▸ u.2.2.2.2)
    rcases split_first_petal hp with ⟨a₁, b, a₂, hnp, rfl⟩
    refine ⟨(a₁, b, a₂), hnp, hdec, ?_⟩
    have hw : Real.exp (-s * u.1.length) =
        actWt s (a₁ ++ (if b then Act.pFwd else Act.pBwd) :: a₂) := by
      rw [actWt_eq, hdep0, ← hlen]; simp
    rw [hw]
    simp only [actWt, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
    cases b <;> simp [letterWt] <;> ring
  let splitU : SubLoop i → List Act × Bool × List Act := fun u => Classical.choose (hex u)
  have hinj : Function.Injective splitU := by
    intro u₁ u₂ h
    have h1 := (Classical.choose_spec (hex u₁)).2.1
    have h2 := (Classical.choose_spec (hex u₂)).2.1
    change decodeAct [i] ((splitU u₁).1 ++ (if (splitU u₁).2.1 then Act.pFwd else Act.pBwd) ::
      (splitU u₁).2.2) = u₁.1 at h1
    change decodeAct [i] ((splitU u₂).1 ++ (if (splitU u₂).2.1 then Act.pFwd else Act.pBwd) ::
      (splitU u₂).2.2) = u₂.1 at h2
    rw [h] at h1
    exact Subtype.ext (h1.symm.trans h2)
  let F : List Act × Bool × List Act → ℝ :=
    fun p => actWt s p.1 * Real.exp (-10 * s) * actWt s p.2.2
  have hFsum : HasSum F (2 * Real.exp (-10 * s) * ((1 - rhoAct s)⁻¹ * (1 - rhoAct s)⁻¹)) := by
    have h1 : HasSum (actWt s) (1 - rhoAct s)⁻¹ := hsum.2 ▸ hsum.1.hasSum
    have h2 : HasSum (fun _ : Bool => Real.exp (-10 * s)) (2 * Real.exp (-10 * s)) := by
      simpa [two_mul] using hasSum_fintype (fun _ : Bool => Real.exp (-10 * s))
    have h23 := myHasSumProd (fun _ => (Real.exp_pos _).le) (actWt_nonneg s) h2 h1
    have h123 := myHasSumProd (actWt_nonneg s)
      (fun _ => mul_nonneg (Real.exp_pos _).le (actWt_nonneg s _)) h1 h23
    have heqF : (fun p : List Act × Bool × List Act =>
        actWt s p.1 * (Real.exp (-10 * s) * actWt s p.2.2)) = F := by
      ext p; dsimp [F]; ring
    rw [heqF] at h123
    exact (by ring : (1 - rhoAct s)⁻¹ * (2 * Real.exp (-10 * s) * (1 - rhoAct s)⁻¹) =
      2 * Real.exp (-10 * s) * ((1 - rhoAct s)⁻¹ * (1 - rhoAct s)⁻¹)) ▸ h123
  have hle_tsum : (∑' u : SubLoop i, Real.exp (-s * u.1.length)) ≤
      2 * Real.exp (-10 * s) * ((1 - rhoAct s)⁻¹ * (1 - rhoAct s)⁻¹) := by
    have heq : ∀ u : SubLoop i, Real.exp (-s * u.1.length) = F (splitU u) :=
      fun u => (Classical.choose_spec (hex u)).2.2
    simp_rw [heq]
    rw [← hFsum.tsum_eq]
    have hFnn : ∀ q, 0 ≤ F q := fun _ =>
      mul_nonneg (mul_nonneg (actWt_nonneg _ _) (Real.exp_pos _).le) (actWt_nonneg _ _)
    exact (hFsum.summable.comp_injective hinj).tsum_le_of_sum_le fun S =>
      (Finset.sum_image (f := F) fun _ _ _ _ h => hinj h).symm.le.trans
        (hFsum.summable.sum_le_tsum (S.image splitU) fun q _ => hFnn q)
  have hfactor : subWeight i s = Real.exp (-2 * s) * ∑' u : SubLoop i, Real.exp (-s * u.1.length) := by
    unfold subWeight
    rw [← tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-2 * s) = 1 / 64 := by
    rw [show -2 * s = (2 : ℕ) * (-s) by push_cast; ring, Real.exp_nat_mul, he1]; norm_num
  have hinv : (1 - rhoAct s)⁻¹ ≤ 5 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hinv0 : 0 ≤ (1 - rhoAct s)⁻¹ := inv_nonneg.mpr (by linarith)
  have hprod : (1 - rhoAct s)⁻¹ * (1 - rhoAct s)⁻¹ ≤ 25 := by nlinarith
  rw [hfactor, he2]
  have : 2 * Real.exp (-10 * s) * ((1 - rhoAct s)⁻¹ * (1 - rhoAct s)⁻¹) ≤
      2 * (1 / 8 : ℝ) ^ 10 * 25 := by
    rw [he10]; nlinarith
  linarith

private lemma continuousOn_subWeight (i : Fin 9) :
    ContinuousOn (subWeight i) (Set.Ici (Real.log 7)) := by
  have hs0 : Real.log (13 / 2) ≤ Real.log 7 :=
    Real.log_le_log (by norm_num) (by norm_num)
  refine continuousOn_tsum
    (fun u => (continuous_id.neg.mul continuous_const).rexp.continuousOn)
    (summable_subLoop i le_rfl) ?_
  intro u s hs
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have h7 : Real.log (13 / 2) ≤ s := le_trans hs0 hs
  nlinarith [show (0 : ℝ) ≤ (u.1.length : ℝ) + 2 by positivity]

-- Free-product decomposition of `RedLoop` into 4 root-loop factors and 9 subtree factors.
private abbrev FactorIdx : Type := Fin 4 ⊕ Fin 9

private def FactorElem : FactorIdx → Type
  | Sum.inl _ => {z : ℤ // z ≠ 0}
  | Sum.inr i => SubLoop i

private def factorWalk : (t : FactorIdx) → FactorElem t → List DEdge
  | Sum.inl c, z => List.replicate z.1.natAbs (DEdge.rootLoop c (decide (0 < z.1)))
  | Sum.inr i, u => [DEdge.treeDown [] i] ++ u.1 ++ [DEdge.treeUp [] i]

private abbrev FreeWord : Type :=
  {L : List (Σ t : FactorIdx, FactorElem t) // L.IsChain (fun a b => a.1 ≠ b.1)}

private def evalBlocks : List (Σ t : FactorIdx, FactorElem t) → List DEdge
  | [] => []
  | x :: xs => factorWalk x.1 x.2 ++ evalBlocks xs

private lemma factorWalk_props (t : FactorIdx) (x : FactorElem t) :
    factorWalk t x ≠ [] ∧ IsRedWalk V.root (factorWalk t x) ∧
      endVert V.root (factorWalk t x) = V.root := by
  cases t with
  | inl c =>
    rcases x with ⟨z, hz⟩
    have hn : 0 < z.natAbs := Int.natAbs_pos.mpr hz
    set b := decide (0 < z)
    have hrep : ∀ k, 0 < k → IsRedWalk V.root (List.replicate k (DEdge.rootLoop c b)) ∧
        endVert V.root (List.replicate k (DEdge.rootLoop c b)) = V.root := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => exact ⟨⟨trivial, rfl⟩, rfl⟩
        | succ k' =>
          rcases ih (by omega) with ⟨hr, he⟩
          exact ⟨isRedWalk_cons_iff.mpr ⟨trivial, rfl, hr, fun _ _ h => by
            simp only [List.replicate_succ, List.cons.injEq] at h
            rw [← h.1]; simp [DEdge.rev]⟩, he⟩
    exact ⟨by simp [factorWalk]; exact hz, (hrep z.natAbs hn).1, (hrep z.natAbs hn).2⟩
  | inr i =>
    rcases x with ⟨u, hne, hu, he, hno⟩
    refine ⟨by simp [factorWalk], ?_, ?_⟩
    · simp only [factorWalk, List.singleton_append]
      refine isRedWalk_cons_iff.mpr ⟨trivial, rfl, ?_, ?_⟩
      · refine isRedWalk_append_iff.mpr ⟨hu, by
          change IsRedWalk (endVert (V.node [i] 0) u) [DEdge.treeUp [] i]
          rw [he]; exact ⟨trivial, rfl⟩, ?_⟩
        intro e₁ e₂ hlast hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        intro hc
        simp only [DEdge.rev] at hc
        have he1 : e₁ = DEdge.treeDown [] i := by
          have h0 : DEdge.treeDown [] i = e₁.rev.rev := congrArg DEdge.rev hc
          exact (h0.trans e₁.rev_rev).symm
        subst he1
        -- Check the last edge of `u`:
        have hgl : u.getLast hne = DEdge.treeDown [] i := by
          rw [List.getLast?_eq_some_getLast hne] at hlast; exact Option.some.inj hlast
        have hru := isRedWalk_append_iff.mp (show IsRedWalk (V.node [i] 0)
          (u.dropLast ++ [u.getLast hne]) by rw [List.dropLast_append_getLast hne]; exact hu)
        rw [hgl] at hru
        have hsrc : endVert (V.node [i] 0) u.dropLast = V.root := hru.2.1.2.symm
        -- Any walk from `V.node [i] 0` avoiding `treeUp [] i` never visits `V.root`!
        have hnever : ∀ (l : List DEdge) (v : V),
            (∃ w k, [i] <+: w ∧ v = V.node w k) →
            IsRedWalk v l → DEdge.treeUp [] i ∉ l → endVert v l ≠ V.root := by
          intro l
          induction l with
          | nil => rintro v ⟨w, k, -, rfl⟩; simp [endVert]
          | cons e r ih =>
            rintro v ⟨w, k, hpw, rfl⟩ hrl hnol
            rcases isRedWalk_cons_iff.mp hrl with ⟨_, hs, hrr, -⟩
            refine ih e.dst ?_ hrr (fun h => hnol (List.mem_cons_of_mem _ h))
            cases e with
            | rootLoop _ _ => simp [DEdge.src] at hs
            | treeDown w₀ j =>
              simp only [DEdge.src, treeV_eq_node_iff] at hs
              exact ⟨w ++ [j], 0, hpw.trans (List.prefix_append _ _),
                by simp [DEdge.dst, hs.2.1]⟩
            | treeUp w₀ j =>
              simp only [DEdge.src, V.node.injEq] at hs
              rcases hs with ⟨rfl, -⟩
              cases w₀ with
              | nil =>
                rcases hpw with ⟨_, ht⟩
                have : i = j := by simpa using congrArg List.head? ht
                subst this; exact absurd List.mem_cons_self hnol
              | cons a rw =>
                rcases hpw with ⟨_, ht⟩
                simp only [List.cons_append, List.cons.injEq] at ht
                exact ⟨a :: rw, 0, ⟨rw, by simp [ht.1]⟩, rfl⟩
            | petalFwd w₀ j =>
              simp only [DEdge.src, V.node.injEq] at hs
              exact ⟨w, petalNext j.1, hs.1 ▸ hpw, by simp [DEdge.dst, hs.1]⟩
            | petalBwd w₀ j =>
              simp only [DEdge.src, V.node.injEq] at hs
              exact ⟨w, j.1, hs.1 ▸ hpw, by simp [DEdge.dst, hs.1]⟩
        exact hnever u.dropLast (V.node [i] 0) ⟨[i], 0, List.prefix_refl _, rfl⟩ hru.1
          (fun hm => hno (List.mem_of_mem_dropLast hm)) hsrc
      · intro e' r' h
        cases u with
        | nil => exact absurd rfl hne
        | cons e₁ r₁ =>
          have he1 : e₁ = e' := (List.cons.inj h).1
          intro hc
          have : e₁ = DEdge.treeUp [] i := he1.trans hc
          exact hno (this ▸ List.mem_cons_self)
    · simp only [factorWalk, List.append_assoc, endVert, endVert_append]
      rfl

private lemma subwalk_stays_in_subtree (i : Fin 9) :
    ∀ (l : List DEdge) (v : V),
      (∃ w k, [i] <+: w ∧ v = V.node w k) →
      IsRedWalk v l → DEdge.treeUp [] i ∉ l →
      ∃ w' k', [i] <+: w' ∧ endVert v l = V.node w' k' := by
  intro l
  induction l with
  | nil => intro v hv _ _; exact hv
  | cons e r ih =>
    rintro v ⟨w, k, hpw, rfl⟩ hrl hnol
    rcases isRedWalk_cons_iff.mp hrl with ⟨_, hs, hrr, -⟩
    refine ih e.dst ?_ hrr (fun h => hnol (List.mem_cons_of_mem _ h))
    cases e with
    | rootLoop _ _ => simp [DEdge.src] at hs
    | treeDown w₀ j =>
      simp only [DEdge.src, treeV_eq_node_iff] at hs
      exact ⟨w ++ [j], 0, hpw.trans (List.prefix_append _ _), by simp [DEdge.dst, hs.2.1]⟩
    | treeUp w₀ j =>
      simp only [DEdge.src, V.node.injEq] at hs
      rcases hs with ⟨rfl, -⟩
      cases w₀ with
      | nil =>
        rcases hpw with ⟨_, ht⟩
        have : i = j := by simpa using congrArg List.head? ht
        subst this; exact absurd List.mem_cons_self hnol
      | cons a rw =>
        rcases hpw with ⟨_, ht⟩
        simp only [List.cons_append, List.cons.injEq] at ht
        exact ⟨a :: rw, 0, ⟨rw, by simp [ht.1]⟩, rfl⟩
    | petalFwd w₀ j =>
      simp only [DEdge.src, V.node.injEq] at hs
      exact ⟨w, petalNext j.1, hs.1 ▸ hpw, by simp [DEdge.dst, hs.1]⟩
    | petalBwd w₀ j =>
      simp only [DEdge.src, V.node.injEq] at hs
      exact ⟨w, j.1, hs.1 ▸ hpw, by simp [DEdge.dst, hs.1]⟩

private lemma factor_boundary_ne {t₁ t₂ : FactorIdx} (hne : t₁ ≠ t₂)
    (x₁ : FactorElem t₁) (x₂ : FactorElem t₂) (e₁ e₂ : DEdge)
    (h1 : (factorWalk t₁ x₁).getLast? = some e₁)
    (h2 : (factorWalk t₂ x₂).head? = some e₂) : e₂ ≠ e₁.rev := by
  have hl1 : (∃ c b, t₁ = Sum.inl c ∧ e₁ = DEdge.rootLoop c b) ∨
      ∃ i, t₁ = Sum.inr i ∧ e₁ = DEdge.treeUp [] i := by
    cases t₁ with
    | inl c =>
      have hn : x₁.1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr x₁.2
      simp only [factorWalk, List.getLast?_replicate, hn, ↓reduceIte, Option.some.injEq] at h1
      exact Or.inl ⟨c, decide (0 < x₁.1), rfl, h1.symm⟩
    | inr i =>
      have h1' : (factorWalk (Sum.inr i) x₁).getLast? = some (DEdge.treeUp [] i) :=
        List.getLast?_append_of_ne_nil ([DEdge.treeDown [] i] ++ x₁.1) (List.cons_ne_nil _ _)
      exact Or.inr ⟨i, rfl, Option.some.inj (h1.symm.trans h1')⟩
  have hh2 : (∃ c b, t₂ = Sum.inl c ∧ e₂ = DEdge.rootLoop c b) ∨
      (∃ i, t₂ = Sum.inr i ∧ e₂ = DEdge.treeDown [] i) := by
    cases t₂ with
    | inl c =>
      have hn : x₂.1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr x₂.2
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp only [factorWalk, hk, List.replicate_succ, List.head?_cons, Option.some.injEq] at h2
      exact Or.inl ⟨c, _, rfl, h2.symm⟩
    | inr i =>
      have h2' : e₂ = DEdge.treeDown [] i :=
        (Option.some.inj (h2 : some (DEdge.treeDown [] i) = some e₂)).symm
      exact Or.inr ⟨i, rfl, h2'⟩
  rcases hl1 with ⟨c₁, b₁, rfl, rfl⟩ | ⟨i₁, rfl, rfl⟩ <;>
    rcases hh2 with ⟨c₂, b₂, rfl, rfl⟩ | ⟨i₂, rfl, rfl⟩
  · intro hc; simp [DEdge.rev] at hc; exact hne (by simp [hc.1])
  · simp [DEdge.rev]
  · simp [DEdge.rev]
  · intro hc; simp [DEdge.rev] at hc; exact hne (by simp [hc])

private def evalFreeWord (w : FreeWord) : RedLoop :=
  ⟨evalBlocks w.1, by
    rcases w with ⟨L, hL⟩
    induction L with
    | nil => exact ⟨trivial, rfl⟩
    | cons x xs ih =>
      cases xs with
      | nil =>
        simpa [evalBlocks] using ⟨(factorWalk_props x.1 x.2).2.1, (factorWalk_props x.1 x.2).2.2⟩
      | cons y ys =>
        rcases hL with _ | _ | ⟨hxy, htail⟩
        rcases ih htail with ⟨hr, he⟩
        rcases factorWalk_props x.1 x.2 with ⟨_, hfx, hex⟩
        refine ⟨isRedWalk_append_iff.mpr ⟨hfx, hex.symm ▸ hr, ?_⟩, ?_⟩
        · intro e₁ e₂ h1 h2
          have hyh : (factorWalk y.1 y.2).head? = some e₂ := by
            rcases List.exists_cons_of_ne_nil (factorWalk_props y.1 y.2).1 with ⟨ey, ry, hey⟩
            simp [evalBlocks, hey] at h2 ⊢; exact h2
          exact factor_boundary_ne hxy x.2 y.2 e₁ e₂ h1 hyh
        · rw [evalBlocks, endVert_append, hex, he]⟩

private lemma mem_takeWhile_prop {α : Type} (p : α → Bool) :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: as, x, h => by
    simp only [List.takeWhile_cons] at h
    split_ifs at h with hp
    · rcases List.mem_cons.mp h with rfl | hm
      · exact hp
      · exact mem_takeWhile_prop p hm
    · simp at h

private lemma dropWhile_head_false {α : Type} (p : α → Bool) :
    ∀ {l : List α} {d : α} {r : List α}, l.dropWhile p = d :: r → p d = false
  | [], _, _, h => by simp at h
  | a :: as, d, r, h => by
    simp only [List.dropWhile_cons] at h
    split_ifs at h with hp
    · exact dropWhile_head_false p h
    · cases h; exact Bool.eq_false_iff.mpr hp

private lemma evalFreeWord_bijective : Function.Bijective evalFreeWord := by
  have headTag : ∀ (x : Σ t : FactorIdx, FactorElem t) (xs : List _),
      ∃ e r, evalBlocks (x :: xs) = e :: r ∧
        ((∃ c b, x.1 = Sum.inl c ∧ e = DEdge.rootLoop c b) ∨
         (∃ i, x.1 = Sum.inr i ∧ e = DEdge.treeDown [] i)) := by
    rintro ⟨t, v⟩ xs
    cases t with
    | inl c =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr v.2)
      refine ⟨DEdge.rootLoop c (decide (0 < v.1)),
        List.replicate k (DEdge.rootLoop c (decide (0 < v.1))) ++ evalBlocks xs, ?_,
        Or.inl ⟨c, decide (0 < v.1), rfl, rfl⟩⟩
      simp [evalBlocks, factorWalk, hk, List.replicate_succ]
    | inr i =>
      exact ⟨DEdge.treeDown [] i, v.1 ++ [DEdge.treeUp [] i] ++ evalBlocks xs,
        by simp [evalBlocks, factorWalk, List.append_assoc], Or.inr ⟨i, rfl, rfl⟩⟩
  have splitRootLoop : ∀ (c : Fin 4) (b : Bool) (n : ℕ) (r₁ r₂ : List DEdge),
      (∀ e r, r₁ = e :: r → ∀ b', e ≠ DEdge.rootLoop c b') →
      (∀ e r, r₂ = e :: r → ∀ b', e ≠ DEdge.rootLoop c b') →
      ∀ m, List.replicate n (DEdge.rootLoop c b) ++ r₁ =
        List.replicate m (DEdge.rootLoop c b) ++ r₂ → n = m ∧ r₁ = r₂ := by
    intro c b n r₁ r₂ h1 h2
    induction n with
    | zero =>
      intro m hm
      cases m with
      | zero => exact ⟨rfl, hm⟩
      | succ m =>
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
          List.cons_append] at hm
        exact absurd rfl (h1 _ _ hm b)
    | succ n ih =>
      intro m hm
      cases m with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
          List.cons_append] at hm
        exact absurd rfl (h2 _ _ hm.symm b)
      | succ m =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hm
        rcases ih m hm.2 with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  have splitSub : ∀ (i : Fin 9) (u₁ u₂ r₁ r₂ : List DEdge),
      DEdge.treeUp [] i ∉ u₁ → DEdge.treeUp [] i ∉ u₂ →
      u₁ ++ DEdge.treeUp [] i :: r₁ = u₂ ++ DEdge.treeUp [] i :: r₂ →
      u₁ = u₂ ∧ r₁ = r₂ := by
    intro i u₁
    induction u₁ with
    | nil =>
      intro u₂ r₁ r₂ _ h2 h
      cases u₂ with
      | nil => simpa using h
      | cons e u₂' =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ List.mem_cons_self) h2
    | cons e₁ u₁' ih =>
      intro u₂ r₁ r₂ h1 h2 h
      cases u₂ with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1.symm ▸ List.mem_cons_self) h1
      | cons e₂ u₂' =>
        simp only [List.cons_append, List.cons.injEq] at h
        rcases ih u₂' r₁ r₂ (fun hm => h1 (List.mem_cons_of_mem _ hm))
          (fun hm => h2 (List.mem_cons_of_mem _ hm)) h.2 with ⟨rfl, rfl⟩
        exact ⟨h.1 ▸ rfl, rfl⟩
  constructor
  · -- Injective
    rintro ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩ h
    have h' : evalBlocks L₁ = evalBlocks L₂ := congrArg Subtype.val h
    clear h; rename' h' => h
    apply Subtype.ext; change L₁ = L₂
    induction L₁ generalizing L₂ with
    | nil =>
      cases L₂ with
      | nil => rfl
      | cons y ys =>
        rcases headTag y ys with ⟨e, r, her, -⟩
        exact False.elim (List.cons_ne_nil e r (h.trans her).symm)
    | cons x xs ih =>
      cases L₂ with
      | nil =>
        rcases headTag x xs with ⟨e, r, her, -⟩
        exact False.elim (List.cons_ne_nil e r (her.symm.trans h))
      | cons y ys =>
        have htail_no_inl : ∀ (c : Fin 4) (zs : List (Σ t, FactorElem t)),
            (∀ z ∈ zs.head?, (Sum.inl c : FactorIdx) ≠ z.1) →
            ∀ e r, evalBlocks zs = e :: r → ∀ b', e ≠ DEdge.rootLoop c b' := by
          intro c zs hz e r her b' hc
          cases zs with
          | nil => simp [evalBlocks] at her
          | cons z zs' =>
            rcases headTag z zs' with ⟨ez, rz, hez, htag⟩
            rw [hez] at her; cases her
            rcases htag with ⟨c', b'', hzc, heq⟩ | ⟨i, _, heq⟩
            · rw [hc] at heq; simp only [DEdge.rootLoop.injEq] at heq
              exact hz z rfl (hzc.trans (congrArg Sum.inl heq.1.symm)).symm
            · rw [hc] at heq; simp at heq
        rcases x with ⟨tx, vx⟩
        rcases y with ⟨ty, vy⟩
        cases tx with
        | inl cx =>
          cases ty with
          | inr iy =>
            change {z : ℤ // z ≠ 0} at vx; change SubLoop iy at vy
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr vx.2)
            have h0 : List.replicate vx.1.natAbs (DEdge.rootLoop cx (decide (0 < vx.1))) ++
                evalBlocks xs =
                ([DEdge.treeDown [] iy] ++ vy.1 ++ [DEdge.treeUp [] iy]) ++ evalBlocks ys := h
            have hh := congrArg List.head? h0
            rw [hk, List.replicate_succ] at hh; simp at hh
          | inl cy =>
            change {z : ℤ // z ≠ 0} at vx vy
            obtain ⟨kx, hkx⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr vx.2)
            obtain ⟨ky, hky⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr vy.2)
            have h0 : List.replicate vx.1.natAbs (DEdge.rootLoop cx (decide (0 < vx.1))) ++
                evalBlocks xs =
                List.replicate vy.1.natAbs (DEdge.rootLoop cy (decide (0 < vy.1))) ++
                evalBlocks ys := h
            have hhead : DEdge.rootLoop cx (decide (0 < vx.1)) =
                DEdge.rootLoop cy (decide (0 < vy.1)) := by
              have hh := congrArg List.head? h0
              rw [hkx, hky] at hh; simpa [List.replicate_succ] using hh
            rcases DEdge.rootLoop.inj hhead with ⟨hcxy, hb⟩
            cases hcxy
            have hxs : ∀ z ∈ xs.head?, (Sum.inl cx : FactorIdx) ≠ z.1 := by
              cases xs with
              | nil => simp
              | cons z _ =>
                cases hL₁ with
                | cons_cons hr _ => intro z' hz'; simp at hz'; subst hz'; exact hr
            have hys : ∀ z ∈ ys.head?, (Sum.inl cx : FactorIdx) ≠ z.1 := by
              cases ys with
              | nil => simp
              | cons z _ =>
                cases hL₂ with
                | cons_cons hr _ => intro z' hz'; simp at hz'; subst hz'; exact hr
            rw [← hb] at h0
            rcases splitRootLoop cx (decide (0 < vx.1)) vx.1.natAbs _ _
              (htail_no_inl cx xs hxs) (htail_no_inl cx ys hys) vy.1.natAbs h0 with ⟨hn, hrem⟩
            have hv : vx = vy := by
              apply Subtype.ext
              have hx0 := vx.2; have hy0 := vy.2
              by_cases hp : 0 < vx.1
              · have hpy : 0 < vy.1 := of_decide_eq_true (hb.symm.trans (decide_eq_true hp))
                omega
              · have hpy : ¬ 0 < vy.1 := of_decide_eq_false (hb.symm.trans (decide_eq_false hp))
                omega
            cases hv
            exact congrArg (List.cons _)
              (ih (List.IsChain.tail hL₁) (L₂ := ys) (List.IsChain.tail hL₂) hrem)
        | inr ix =>
          cases ty with
          | inl cy =>
            change SubLoop ix at vx; change {z : ℤ // z ≠ 0} at vy
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr vy.2)
            have h0 : ([DEdge.treeDown [] ix] ++ vx.1 ++ [DEdge.treeUp [] ix]) ++ evalBlocks xs =
                List.replicate vy.1.natAbs (DEdge.rootLoop cy (decide (0 < vy.1))) ++
                evalBlocks ys := h
            have hh := congrArg List.head? h0
            rw [hk, List.replicate_succ] at hh; simp at hh
          | inr iy =>
            change SubLoop ix at vx; change SubLoop iy at vy
            have h0 : ([DEdge.treeDown [] ix] ++ vx.1 ++ [DEdge.treeUp [] ix]) ++ evalBlocks xs =
                ([DEdge.treeDown [] iy] ++ vy.1 ++ [DEdge.treeUp [] iy]) ++ evalBlocks ys := h
            simp only [List.append_assoc, List.singleton_append] at h0
            rcases List.cons.inj h0 with ⟨hii, hrest⟩
            rcases DEdge.treeDown.inj hii with ⟨-, hixy⟩
            cases hixy
            rcases splitSub ix vx.1 vy.1 _ _ vx.2.2.2.2 vy.2.2.2.2 hrest with ⟨hu, hrem⟩
            have hveq : vx = vy := Subtype.ext hu
            cases hveq
            exact congrArg (List.cons _)
              (ih (List.IsChain.tail hL₁) (L₂ := ys) (List.IsChain.tail hL₂) hrem)
  · -- Surjective
    intro g
    suffices h : ∀ (n : ℕ) (l : List DEdge), l.length = n →
        IsRedWalk V.root l → endVert V.root l = V.root →
        ∃ w : FreeWord, evalBlocks w.1 = l ∧
          ∀ x ∈ w.1.head?, ∀ e r, l = e :: r →
            ((∃ c b, e = DEdge.rootLoop c b ∧ x.1 = Sum.inl c) ∨
             (∃ i, e = DEdge.treeDown [] i ∧ x.1 = Sum.inr i)) by
      rcases h g.1.length g.1 rfl g.2.1 g.2.2 with ⟨w, hw, -⟩
      exact ⟨w, Subtype.ext hw⟩
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hlen hrl hel
      cases l with
      | nil => exact ⟨⟨[], List.IsChain.nil⟩, rfl, by simp⟩
      | cons e tail =>
        rcases isRedWalk_cons_iff.mp hrl with ⟨_, hsrc, htail, hnet⟩
        cases e with
        | treeUp _ _ => simp [DEdge.src] at hsrc
        | petalFwd _ _ => simp [DEdge.src] at hsrc
        | petalBwd _ _ => simp [DEdge.src] at hsrc
        | rootLoop c b =>
          let p : DEdge → Bool := fun d => decide (d = DEdge.rootLoop c b)
          let run := tail.takeWhile p
          let rem := tail.dropWhile p
          have hsplit : tail = run ++ rem := (List.takeWhile_append_dropWhile).symm
          have hrun : run = List.replicate run.length (DEdge.rootLoop c b) := by
            refine List.eq_replicate_iff.mpr ⟨rfl, fun d hd => ?_⟩
            simpa [p] using mem_takeWhile_prop _ hd
          have hrem_rw : IsRedWalk V.root rem ∧ endVert V.root rem = V.root := by
            have h1 : IsRedWalk V.root (run ++ rem) := hsplit ▸ htail
            have h2 : endVert V.root (run ++ rem) = V.root := hsplit ▸ hel
            have hev : endVert V.root run = V.root := by
              rw [hrun]; clear * -
              induction run.length with | zero => rfl | succ k ih => exact ih
            exact ⟨hev ▸ (isRedWalk_append_iff.mp h1).2.1,
              by rwa [endVert_append, hev] at h2⟩
          have hrem_head : ∀ d r, rem = d :: r → ∀ b', d ≠ DEdge.rootLoop c b' := by
            intro d r hdr b' hdc
            have hnp : p d = false := dropWhile_head_false p hdr
            have hneb : b' ≠ b := by
              intro hb'; rw [hdc, hb'] at hnp; simp [p] at hnp
            have hb' : b' = !b := by
              clear * - hneb; cases b <;> cases b' <;> first | rfl | exact False.elim (hneb rfl)
            have heq_l : DEdge.rootLoop c b :: tail =
                (DEdge.rootLoop c b :: run) ++ (DEdge.rootLoop c (!b) :: r) := by
              rw [List.cons_append, ← hb', ← hdc, ← hdr, ← hsplit]
            have hfull : IsRedWalk V.root
                ((DEdge.rootLoop c b :: run) ++ (DEdge.rootLoop c (!b) :: r)) := by
              rwa [← heq_l]
            have hnb := (isRedWalk_append_iff.mp hfull).2.2
            have hgl : (DEdge.rootLoop c b :: run).getLast? = some (DEdge.rootLoop c b) := by
              rw [hrun, ← List.replicate_succ, List.getLast?_replicate,
                if_neg (Nat.succ_ne_zero _)]
            exact hnb _ _ hgl rfl (by simp [DEdge.rev])
          have hrem_lt : rem.length < n := by
            have hs1 : tail.length = run.length + rem.length := by
              rw [← List.length_append, ← hsplit]
            have hs2 : tail.length + 1 = n := hlen
            omega
          rcases ih rem.length hrem_lt
            rem rfl hrem_rw.1 hrem_rw.2 with ⟨⟨L', hL'⟩, hL'e, hL'h⟩
          let k : ℕ := run.length + 1
          let z : {z : ℤ // z ≠ 0} :=
            ⟨if b then (k : ℤ) else -(k : ℤ), by dsimp [k]; split_ifs <;> omega⟩
          have hz_abs : z.1.natAbs = k := by
            change (if b = true then (k : ℤ) else -(k : ℤ)).natAbs = k
            cases b <;> simp
          have hz_sgn : decide (0 < z.1) = b := by
            have hkpos : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr (Nat.succ_pos _)
            change decide (0 < if b = true then (k : ℤ) else -(k : ℤ)) = b
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact decide_eq_false (by linarith)
            · simp only [↓reduceIte]; exact decide_eq_true hkpos
          let blk : Σ t : FactorIdx, FactorElem t := ⟨Sum.inl c, z⟩
          have hchain : (blk :: L').IsChain (fun a b => a.1 ≠ b.1) := by
            cases L' with
            | nil => exact List.IsChain.singleton _
            | cons y ys =>
              refine List.IsChain.cons_cons ?_ hL'
              cases hrem : rem with
              | nil =>
                rcases headTag y ys with ⟨ey, ry, hey, -⟩
                exact False.elim (List.cons_ne_nil _ _ (hey.symm.trans (hL'e.trans hrem)))
              | cons d r =>
                rcases hL'h y rfl d r hrem with ⟨c', b', rfl, hy⟩ | ⟨i, -, hy⟩
                · rw [hy]; intro hc; cases hc
                  exact hrem_head _ r hrem b' rfl
                · simp [hy]
          refine ⟨⟨blk :: L', hchain⟩, ?_, ?_⟩
          · dsimp only [evalBlocks, blk, factorWalk]
            rw [hz_abs, hz_sgn, hL'e]
            rw [List.replicate_succ, List.cons_append, ← hrun, ← hsplit]
          · intro x hx e₀ _ he₀
            simp at hx; subst hx; cases he₀
            exact Or.inl ⟨c, b, rfl, rfl⟩
        | treeDown w₀ i =>
          simp only [DEdge.src, treeV_eq_root_iff] at hsrc
          subst hsrc
          have hmem : DEdge.treeUp [] i ∈ tail := by
            by_contra hno
            rcases subwalk_stays_in_subtree i tail (V.node [i] 0)
              ⟨[i], 0, List.prefix_refl _, rfl⟩ htail hno with ⟨w', k', -, he'⟩
            have : V.root = V.node w' k' := hel.symm.trans he'
            simp at this
          let q : DEdge → Bool := fun d => decide (d ≠ DEdge.treeUp [] i)
          let u := tail.takeWhile q
          let rest := tail.dropWhile q
          have hsplit : tail = u ++ rest := (List.takeWhile_append_dropWhile).symm
          have hno : DEdge.treeUp [] i ∉ u := by
            intro hm; simpa [q] using mem_takeWhile_prop _ hm
          obtain ⟨rem, hrest⟩ : ∃ rem, rest = DEdge.treeUp [] i :: rem := by
            cases hr : rest with
            | nil =>
              rw [hr, List.append_nil] at hsplit; exact absurd (hsplit ▸ hmem) hno
            | cons d rem =>
              have hnq : q d = false := dropWhile_head_false q hr
              have hd : d = DEdge.treeUp [] i := by simpa [q] using hnq
              exact ⟨rem, hd ▸ rfl⟩
          have hne_u : u ≠ [] := by
            intro hu0
            rw [hu0, List.nil_append, hrest] at hsplit
            exact hnet _ rem hsplit rfl
          have h1 : IsRedWalk (V.node [i] 0) (u ++ DEdge.treeUp [] i :: rem) :=
            hrest ▸ hsplit ▸ htail
          have h2 : endVert (V.node [i] 0) (u ++ DEdge.treeUp [] i :: rem) = V.root :=
            hrest ▸ hsplit ▸ hel
          rcases isRedWalk_append_iff.mp h1 with ⟨hu_rw, hrem1, hnb_ur⟩
          have hu_end : endVert (V.node [i] 0) u = V.node [i] 0 :=
            (isRedWalk_cons_iff.mp hrem1).2.1.symm
          have hrem_rw : IsRedWalk V.root rem := (isRedWalk_cons_iff.mp hrem1).2.2.1
          have hrem_end : endVert V.root rem = V.root := by
            rwa [endVert_append, hu_end] at h2
          have hrem_head : ∀ d r, rem = d :: r → d ≠ DEdge.treeDown [] i :=
            (isRedWalk_cons_iff.mp hrem1).2.2.2
          have hrem_lt : rem.length < n := by
            have hs1 : tail.length = u.length + (rem.length + 1) := by
              have := congrArg List.length hsplit
              rw [List.length_append, hrest, List.length_cons] at this; exact this
            have hs2 : tail.length + 1 = n := hlen
            omega
          rcases ih rem.length hrem_lt
            rem rfl hrem_rw hrem_end with ⟨⟨L', hL'⟩, hL'e, hL'h⟩
          let uSub : SubLoop i := ⟨u, hne_u, hu_rw, hu_end, hno⟩
          let blk : Σ t : FactorIdx, FactorElem t := ⟨Sum.inr i, uSub⟩
          have hchain : (blk :: L').IsChain (fun a b => a.1 ≠ b.1) := by
            cases L' with
            | nil => exact List.IsChain.singleton _
            | cons y ys =>
              refine List.IsChain.cons_cons ?_ hL'
              cases hrem : rem with
              | nil =>
                rcases headTag y ys with ⟨ey, ry, hey, -⟩
                exact False.elim (List.cons_ne_nil _ _ (hey.symm.trans (hL'e.trans hrem)))
              | cons d r =>
                rcases hL'h y rfl d r hrem with ⟨c', b', -, hy⟩ | ⟨i', rfl, hy⟩
                · simp [hy]
                · rw [hy]; intro hc; cases hc
                  exact hrem_head _ r hrem rfl
          refine ⟨⟨blk :: L', hchain⟩, ?_, ?_⟩
          · change ([DEdge.treeDown [] i] ++ u ++ [DEdge.treeUp [] i]) ++ evalBlocks L' =
              DEdge.treeDown [] i :: tail
            rw [hL'e, hsplit, hrest]; simp [List.append_assoc]
          · intro x hx e₀ _ he₀
            simp at hx; subst hx; cases he₀
            exact Or.inr ⟨i, rfl, rfl⟩

-- Fill in the helper lemma used above for petals in subloops (placed cleanly):
-- (We move `has_petal_of_subloop_aux` before `subWeight_log8_small` below.)

private noncomputable def factorWt (s : ℝ) : FactorIdx → ℝ
  | Sum.inl _ => 2 * Real.exp (-s) / (1 - Real.exp (-s))
  | Sum.inr i => subWeight i s

private noncomputable def elemWt (s : ℝ) : {t : FactorIdx} → FactorElem t → ℝ
  | t, x => Real.exp (-s * (factorWalk t x).length)

private lemma hasSum_elemWt {s : ℝ} (hs : Real.log (13 / 2) ≤ s) (t : FactorIdx) :
    HasSum (fun x : FactorElem t => elemWt s x) (factorWt s t) := by
  cases t with
  | inl c =>
    have hspos : 0 < s := lt_of_lt_of_le (Real.log_pos (by norm_num)) hs
    have hr : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hr0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
    let e : (Bool × ℕ) ≃ FactorElem (Sum.inl c) :=
      { toFun := fun ⟨b, n⟩ => ⟨if b then (n + 1 : ℤ) else -((n + 1 : ℤ)),
          by cases b <;> simp <;> omega⟩
        invFun := fun ⟨z, _⟩ => (decide (0 < z), z.natAbs - 1)
        left_inv := fun ⟨b, n⟩ => by cases b <;> simp <;> omega
        right_inv := fun ⟨z, hz⟩ => by
          apply Subtype.ext; simp only
          by_cases h : 0 < z <;> simp [h] <;> omega }
    refine (Equiv.hasSum_iff e).mp ?_
    have hval : (fun x : FactorElem (Sum.inl c) => elemWt s x) ∘ e =
        fun p : Bool × ℕ => Real.exp (-s) * Real.exp (-s) ^ p.2 := by
      funext ⟨b, n⟩
      have h1 : elemWt s (e (b, n)) = Real.exp (-s * (((n + 1 : ℕ) : ℝ))) := by
        have hl : (factorWalk (Sum.inl c) (e (b, n))).length = n + 1 := by
          cases b
          · show List.length (List.replicate (-((n : ℤ) + 1)).natAbs _) = n + 1
            rw [List.length_replicate]; omega
          · show List.length (List.replicate (((n : ℤ) + 1)).natAbs _) = n + 1
            rw [List.length_replicate]; omega
        exact congrArg (fun k : ℕ => Real.exp (-s * (k : ℝ))) hl
      change elemWt s (e (b, n)) = Real.exp (-s) * Real.exp (-s) ^ n
      rw [h1, Nat.cast_add, Nat.cast_one,
        show -s * ((n : ℝ) + 1) = -s + (n : ℝ) * (-s) by ring, Real.exp_add,
        Real.exp_nat_mul]
    rw [hval]
    have hgeom : HasSum (fun n : ℕ => Real.exp (-s) * Real.exp (-s) ^ n)
        (Real.exp (-s) * (1 - Real.exp (-s))⁻¹) :=
      (hasSum_geometric_of_lt_one hr0 hr).mul_left _
    have hb : HasSum (fun _ : Bool => (1 : ℝ)) 2 := by
      convert hasSum_fintype (fun _ : Bool => (1 : ℝ)) using 1; norm_num
    have hp := myHasSumProd (fun _ => zero_le_one) (fun _ => by positivity) hb hgeom
    simp only [one_mul] at hp
    have hfeq : 2 * (Real.exp (-s) * (1 - Real.exp (-s))⁻¹) = factorWt s (Sum.inl c) := by
      dsimp only [factorWt]; ring
    rwa [hfeq] at hp
  | inr i =>
    have h := summable_subLoop i hs
    have hval : ∀ u : SubLoop i, elemWt s (t := Sum.inr i) u =
        Real.exp (-s * ((u.1.length : ℝ) + 2)) := by
      intro u; simp only [elemWt, factorWalk, List.length_append, List.length_singleton]
      congr 1; push_cast; ring
    have hfn : (fun x : FactorElem (Sum.inr i) => elemWt s x) =
        fun u : SubLoop i => Real.exp (-s * ((u.1.length : ℝ) + 2)) := funext hval
    rw [hfn]; exact h.hasSum

private noncomputable def phiFn (s : ℝ) : ℝ :=
  ∑ t : FactorIdx, factorWt s t / (1 + factorWt s t)

private lemma factorWt_nonneg {s : ℝ} (hs : Real.log (13 / 2) ≤ s) (t : FactorIdx) :
    0 ≤ factorWt s t :=
  (hasSum_elemWt hs t).nonneg fun _ => (Real.exp_pos _).le

private noncomputable def endSum (s : ℝ) : ℕ → FactorIdx → ℝ
  | 0, t => factorWt s t
  | m + 1, t => factorWt s t * ∑ t' : FactorIdx, if t' = t then 0 else endSum s m t'

private lemma endSum_nonneg {s : ℝ} (hs : Real.log (13 / 2) ≤ s) :
    ∀ m t, 0 ≤ endSum s m t
  | 0, t => factorWt_nonneg hs t
  | m + 1, t => mul_nonneg (factorWt_nonneg hs t)
      (Finset.sum_nonneg fun t' _ => by
        split_ifs
        · exact le_rfl
        · exact endSum_nonneg hs m t')

private def FreeWordHead (k : ℕ) (t : FactorIdx) : Type :=
  {w : FreeWord // w.1.length = k + 1 ∧ w.1.head?.map Sigma.fst = some t}

private noncomputable def wordWt (s : ℝ) (w : FreeWord) : ℝ :=
  (w.1.map (fun x => elemWt s x.2)).prod

private lemma wordWt_nonneg (s : ℝ) (w : FreeWord) : 0 ≤ wordWt s w :=
  List.prod_nonneg fun _ hm => by
    rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact (Real.exp_pos _).le

private def freeWordConsEquiv (k : ℕ) (t : FactorIdx) :
    (FactorElem t × (Σ t' : {t' : FactorIdx // t' ≠ t}, FreeWordHead k t'.1)) ≃
      FreeWordHead (k + 1) t where
  toFun := fun ⟨x, ⟨t', hne⟩, ⟨⟨L, hC⟩, hL, ht'⟩⟩ =>
    ⟨⟨⟨t, x⟩ :: L, by
      cases L with
      | nil => simp at hL
      | cons y ys => simp at ht'; exact List.IsChain.cons_cons (ht' ▸ hne.symm) hC⟩,
      by simp [hL], rfl⟩
  invFun := fun w => match w with
    | ⟨⟨⟨t₀, x⟩ :: y :: ys, hC⟩, hL, ht⟩ =>
      let ht0 : t₀ = t := Option.some.inj ht
      let hne' : y.1 ≠ t := by cases hC with | cons_cons hr _ => exact ht0 ▸ hr.symm
      (ht0 ▸ x, ⟨⟨y.1, hne'⟩, ⟨⟨y :: ys, List.IsChain.tail hC⟩, Nat.succ.inj hL, rfl⟩⟩)
  left_inv := fun ⟨x, ⟨t', hne⟩, ⟨⟨L, hC⟩, hL, ht'⟩⟩ => by
    cases L with
    | nil => simp at hL
    | cons y ys => rcases y with ⟨ty, vy⟩; simp at ht'; subst ht'; rfl
  right_inv := fun ⟨⟨L, hC⟩, hL, ht⟩ => by
    cases L with
    | nil => simp at hL
    | cons a as =>
      cases as with
      | nil => simp at hL
      | cons y ys => rcases a with ⟨t₀, x⟩; simp at ht; subst ht; rfl

private lemma hasSum_freeWordHead {s : ℝ} (hs : Real.log (13 / 2) ≤ s) (k : ℕ) :
    ∀ t : FactorIdx, HasSum (fun w : FreeWordHead k t => wordWt s w.1) (endSum s k t) := by
  induction k with
  | zero =>
    intro t
    let et : FactorElem t ≃ FreeWordHead 0 t :=
      { toFun := fun x => ⟨⟨[⟨t, x⟩], List.IsChain.singleton _⟩, rfl, rfl⟩
        invFun := fun w => match w with
          | ⟨⟨[⟨t', x⟩], _⟩, _, ht⟩ => (Option.some.inj ht : t' = t) ▸ x
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨L, _⟩, hL, ht⟩ => by
          cases L with
          | nil => simp at hL
          | cons a as =>
            cases as with
            | nil => rcases a with ⟨t', x⟩; simp at ht; subst ht; rfl
            | cons _ _ => simp at hL }
    refine (Equiv.hasSum_iff et).mp ?_
    have het : ((fun w : FreeWordHead 0 t => wordWt s w.1) ∘ et) = fun x => elemWt s x :=
      funext fun x => mul_one (elemWt s x)
    rw [het]; exact hasSum_elemWt hs t
  | succ k ihk =>
    intro t
    have hfin : HasSum (fun t' : {t' : FactorIdx // t' ≠ t} => endSum s k t'.1)
        (∑ t' : FactorIdx, if t' = t then 0 else endSum s k t') := by
      have heq : (∑ t' : {t' : FactorIdx // t' ≠ t}, endSum s k t'.1) =
          ∑ t' : FactorIdx, if t' = t then 0 else endSum s k t' := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun t' : FactorIdx => t' ≠ t)
            (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
            (fun t' => endSum s k t'), Finset.sum_filter]
        refine Finset.sum_congr rfl fun t' _ => ?_
        by_cases h : t' = t <;> simp [h]
      exact heq ▸ hasSum_fintype _
    have htail := myHasSumSigma
      (α := fun t' : {t' : FactorIdx // t' ≠ t} => FreeWordHead k t'.1)
      (fun q => wordWt_nonneg s q.2.1) (fun t' => ihk t'.1) hfin
    have hprod := myHasSumProd (fun _ => (Real.exp_pos _).le)
      (fun q : Σ t' : {t' : FactorIdx // t' ≠ t}, FreeWordHead k t'.1 => wordWt_nonneg s q.2.1)
      (hasSum_elemWt hs t) htail
    refine (Equiv.hasSum_iff (freeWordConsEquiv k t)).mp ?_
    exact hprod.congr_fun fun ⟨_, ⟨_, _⟩, ⟨⟨_, _⟩, _, _⟩⟩ => rfl

private lemma wordLen_summable_iff {s : ℝ} (hs : Real.log (13 / 2) ≤ s) :
    Summable (fun g : deckGroup => Real.exp (-s * dist baseO (g.1 baseO))) ↔
      phiFn s < 1 := by
  let fwEquiv : FreeWord ≃ deckGroup :=
    (Equiv.ofBijective evalFreeWord evalFreeWord_bijective).trans loopEquiv
  rw [← Equiv.summable_iff fwEquiv]
  have hfw : ∀ w : FreeWord, Real.exp (-s * dist baseO ((fwEquiv w).1 baseO)) =
      (w.1.map (fun x => elemWt s x.2)).prod := by
    intro w
    have hdt : dist baseO ((fwEquiv w).1 baseO) = ((evalBlocks w.1).length : ℝ) :=
      dist_loopEquiv (evalFreeWord w)
    rw [hdt]
    generalize w.1 = L
    induction L with
    | nil => simp [evalBlocks]
    | cons x xs ih =>
      have hew : elemWt s x.2 = Real.exp (-s * ((factorWalk x.1 x.2).length : ℝ)) := rfl
      simp only [evalBlocks, List.length_append, Nat.cast_add, List.map_cons, List.prod_cons]
      rw [hew, ← ih, ← Real.exp_add]; congr 1; ring
  have hcomp : ((fun g : deckGroup => Real.exp (-s * dist baseO (g.1 baseO))) ∘ fwEquiv) =
      fun w : FreeWord => (w.1.map (fun x => elemWt s x.2)).prod := funext hfw
  rw [hcomp]
  -- Group `FreeWord` by word length `n` and ending factor `t`:
  let FreeWordLen : ℕ → Type := fun n => {w : FreeWord // w.1.length = n}
  let lenEquiv : (Σ n : ℕ, FreeWordLen n) ≃ FreeWord :=
    { toFun := fun ⟨_, w⟩ => w.1
      invFun := fun w => ⟨w.1.length, w, rfl⟩
      left_inv := fun ⟨_, _, rfl⟩ => rfl
      right_inv := fun _ => rfl }
  have hlayer : ∀ m : ℕ, HasSum
      (fun w : FreeWordLen (m + 1) => (w.1.1.map (fun x => elemWt s x.2)).prod)
      (∑ t : FactorIdx, endSum s m t) := by
    intro m
    let eAll : (Σ t : FactorIdx, FreeWordHead m t) ≃ FreeWordLen (m + 1) :=
      { toFun := fun ⟨_, w, hl, _⟩ => ⟨w, hl⟩
        invFun := fun w => match w with
          | ⟨⟨x :: xs, hC⟩, hl⟩ => ⟨x.1, ⟨x :: xs, hC⟩, hl, rfl⟩
        left_inv := fun ⟨t, ⟨L, hC⟩, hl, ht⟩ => by
          cases L with
          | nil => simp at hl
          | cons x xs => simp at ht; subst ht; rfl
        right_inv := fun ⟨⟨L, hC⟩, hl⟩ => by
          cases L with
          | nil => simp at hl
          | cons x xs => rfl }
    refine (Equiv.hasSum_iff eAll).mp ?_
    have heA : ((fun w : FreeWordLen (m + 1) =>
        (w.1.1.map (fun x => elemWt s x.2)).prod) ∘ eAll) =
        fun p : Σ t : FactorIdx, FreeWordHead m t => wordWt s p.2.1 := by
      funext ⟨_, _, _, _⟩; rfl
    rw [heA]
    exact myHasSumSigma (fun p => wordWt_nonneg s p.2.1)
      (fun t => hasSum_freeWordHead hs m t) (hasSum_fintype _)
  have hlayer0 : HasSum (fun w : FreeWordLen 0 => (w.1.1.map (fun x => elemWt s x.2)).prod) 1 := by
    let e0 : Unit ≃ FreeWordLen 0 :=
      { toFun := fun _ => ⟨⟨[], List.IsChain.nil⟩, rfl⟩
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨L, _⟩, hl⟩ => by cases L with | nil => rfl | cons _ _ => simp at hl }
    refine (Equiv.hasSum_iff e0).mp ?_
    have he0 : ((fun w : FreeWordLen 0 => (w.1.1.map (fun x => elemWt s x.2)).prod) ∘ e0) =
        fun _ : Unit => (1 : ℝ) := by funext _; simp [e0]
    rw [he0]; simp
  have hiff_m : Summable (fun p : Σ n : ℕ, FreeWordLen n =>
      ((lenEquiv p).1.map (fun x => elemWt s x.2)).prod) ↔
      Summable (fun m : ℕ => ∑ t : FactorIdx, endSum s m t) := by
    let Sseq : ℕ → ℝ := fun n =>
      match n with | 0 => 1 | m + 1 => ∑ t : FactorIdx, endSum s m t
    have hSn : ∀ n, HasSum (fun w : FreeWordLen n => (w.1.1.map (fun x => elemWt s x.2)).prod)
        (Sseq n) := fun n => by cases n with | zero => exact hlayer0 | succ m => exact hlayer m
    have hnn_p : ∀ p : Σ n : ℕ, FreeWordLen n,
        0 ≤ ((lenEquiv p).1.map (fun x => elemWt s x.2)).prod := fun _ =>
      List.prod_nonneg fun _ hm => by
        rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact (Real.exp_pos _).le
    have hshift : (fun n : ℕ => Sseq (n + 1)) = fun m : ℕ => ∑ t : FactorIdx, endSum s m t := rfl
    constructor
    · intro hsum
      have hS0 := ((summable_sigma_of_nonneg hnn_p).mp hsum).2
      have hS : Summable Sseq := hS0.congr fun n => (hSn n).tsum_eq
      exact hshift ▸ (summable_nat_add_iff (f := Sseq) 1).mpr hS
    · intro hsum
      have hS : Summable Sseq := (summable_nat_add_iff (f := Sseq) 1).mp (hshift.symm ▸ hsum)
      exact (myHasSumSigma hnn_p hSn hS.hasSum).summable
  refine (Equiv.summable_iff lenEquiv).symm.trans (hiff_m.trans ?_)
  -- 7-line Bass-Serre free-product criterion:
  let S : ℕ → ℝ := fun m => ∑ t : FactorIdx, endSum s m t
  have hrec : ∀ m t, endSum s (m + 1) t = factorWt s t * (S m - endSum s m t) := by
    intro m t
    simp only [endSum, S]
    congr 1
    have : ∑ t' : FactorIdx, endSum s m t' =
        endSum s m t + ∑ t' : FactorIdx, if t' = t then 0 else endSum s m t' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
      congr 1
      rw [← Finset.sum_erase_add _ (f := fun t' => if t' = t then 0 else endSum s m t')
        (Finset.mem_univ t)]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun t' ht' => ?_
      rw [if_neg (Finset.ne_of_mem_erase ht')]
    linarith
  constructor
  · intro hS
    have hEnd : ∀ t, Summable (fun m => endSum s m t) := fun t =>
      Summable.of_nonneg_of_le (fun m => endSum_nonneg hs m t)
        (fun m => Finset.single_le_sum (fun t' _ => endSum_nonneg hs m t') (Finset.mem_univ t)) hS
    let Q : FactorIdx → ℝ := fun t => ∑' m, endSum s m t
    let P : ℝ := 1 + ∑' m, S m
    have hPpos : 0 < P := by
      have : 0 ≤ ∑' m, S m := tsum_nonneg fun m =>
        Finset.sum_nonneg fun t _ => endSum_nonneg hs m t
      linarith
    have hsumQ : ∑ t : FactorIdx, Q t = P - 1 := by
      dsimp [Q, P]
      rw [← Summable.tsum_finsetSum (fun t _ => hEnd t)]; ring
    have hQt : ∀ t, Q t = (factorWt s t / (1 + factorWt s t)) * P := by
      intro t
      have hshift : Q t = endSum s 0 t + ∑' m, endSum s (m + 1) t :=
        (hEnd t).tsum_eq_zero_add
      have hsub : (∑' m, endSum s (m + 1) t) = factorWt s t * ((P - 1) - Q t) := by
        simp_rw [hrec]
        rw [tsum_mul_left, hS.tsum_sub (hEnd t)]
        dsimp [P, Q]; ring
      have heq : Q t * (1 + factorWt s t) = factorWt s t * P := by
        have h0 : Q t = factorWt s t + factorWt s t * (P - 1 - Q t) :=
          hshift.trans (congrArg (factorWt s t + ·) hsub)
        linear_combination (1 : ℝ) * h0
      have hden : 0 < 1 + factorWt s t := by linarith [factorWt_nonneg hs t]
      rw [div_mul_eq_mul_div, eq_div_iff hden.ne']
      exact heq
    have hrel : P - 1 = phiFn s * P := by
      rw [← hsumQ]; simp_rw [hQt, ← Finset.sum_mul, phiFn]
    have : (1 - phiFn s) * P = 1 := by linarith
    nlinarith
  · intro hphi
    have hpartial : ∀ N : ℕ, 1 + (∑ m ∈ Finset.range N, S m) ≤ (1 - phiFn s)⁻¹ := by
      intro N
      set PN : ℝ := 1 + ∑ m ∈ Finset.range N, S m
      have hPN : 0 ≤ PN := add_nonneg zero_le_one
        (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun t _ => endSum_nonneg hs m t)
      let QN : FactorIdx → ℝ := fun t => ∑ m ∈ Finset.range N, endSum s m t
      have hQt : ∀ t, QN t ≤ (factorWt s t / (1 + factorWt s t)) * PN := by
        intro t
        cases N with
        | zero =>
          simp only [QN, Finset.range_zero, Finset.sum_empty]
          exact mul_nonneg (div_nonneg (factorWt_nonneg hs t)
            (by linarith [factorWt_nonneg hs t])) hPN
        | succ K =>
          have h1 : QN t = factorWt s t +
              factorWt s t * ∑ m ∈ Finset.range K, (S m - endSum s m t) := by
            have h1' : QN t = endSum s 0 t + ∑ m ∈ Finset.range K, endSum s (m + 1) t := by
              simpa [QN, add_comm] using Finset.sum_range_succ' (fun m => endSum s m t) K
            rw [h1', endSum, Finset.sum_congr rfl fun m _ => hrec m t, ← Finset.mul_sum]
          have h2 : (∑ m ∈ Finset.range K, (S m - endSum s m t)) ≤ (PN - 1) - QN t +
              endSum s K t := by
            rw [Finset.sum_sub_distrib]
            simp only [PN, QN, Finset.sum_range_succ]
            linarith [Finset.sum_nonneg fun t' (_ : t' ∈ Finset.univ) => endSum_nonneg hs K t']
          -- Cleaner: `S m - endSum s m t ≥ 0`, so `∑_{m < K} ≤ ∑_{m < K+1} = (PN - 1) - QN t`!
          have h2' : (∑ m ∈ Finset.range K, (S m - endSum s m t)) ≤ (PN - 1) - QN t := by
            have hnn : 0 ≤ S K - endSum s K t := by
              have := Finset.single_le_sum (fun t' _ => endSum_nonneg hs K t') (Finset.mem_univ t)
              linarith
            have hsplit : (∑ m ∈ Finset.range (K + 1), (S m - endSum s m t)) =
                (PN - 1) - QN t := by
              rw [Finset.sum_sub_distrib]; simp [PN, QN]
            rw [Finset.sum_range_succ] at hsplit
            linarith
          have h3 : (1 + factorWt s t) * QN t ≤ factorWt s t * PN := by
            have hw0 := factorWt_nonneg hs t
            nlinarith
          have hden : 0 < 1 + factorWt s t := by linarith [factorWt_nonneg hs t]
          rw [div_mul_eq_mul_div, le_div_iff₀ hden]; linarith
      have hsumQ : PN - 1 = ∑ t : FactorIdx, QN t := by
        simp only [PN, QN, S]; rw [Finset.sum_comm]; ring
      have hle : PN - 1 ≤ phiFn s * PN := by
        rw [hsumQ]
        refine le_trans (Finset.sum_le_sum fun t _ => hQt t) ?_
        rw [← Finset.sum_mul, phiFn]
      have h1p : 0 < 1 - phiFn s := by linarith
      rw [← one_div, le_div_iff₀ h1p]
      linarith
    exact summable_of_sum_range_le (c := (1 - phiFn s)⁻¹)
      (fun m => Finset.sum_nonneg fun t _ => endSum_nonneg hs m t)
      (fun N => le_trans (by linarith : (∑ m ∈ Finset.range N, S m) ≤
        1 + ∑ m ∈ Finset.range N, S m) (hpartial N))

private lemma phiFn_log7_gt_one : 1 < phiFn (Real.log 7) := by
  have hs : Real.log (13 / 2) ≤ Real.log 7 := Real.log_le_log (by norm_num) (by norm_num)
  have he : Real.exp (-Real.log 7) = 1 / 7 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  simp only [phiFn, Fintype.sum_sum_type]
  have hinl : (∑ _ : Fin 4, factorWt (Real.log 7) (Sum.inl 0) /
      (1 + factorWt (Real.log 7) (Sum.inl 0))) = 1 := by
    simp [factorWt, he]; norm_num
  have hinl' : (∑ c : Fin 4, factorWt (Real.log 7) (Sum.inl c) /
      (1 + factorWt (Real.log 7) (Sum.inl c))) = 1 := by
    simpa [factorWt] using hinl
  have hinr : 0 < ∑ i : Fin 9, factorWt (Real.log 7) (Sum.inr i) /
      (1 + factorWt (Real.log 7) (Sum.inr i)) := by
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    have hp := subWeight_pos i hs
    simp only [factorWt]; positivity
  linarith

private lemma phiFn_log8_lt_one : phiFn (Real.log 8) < 1 := by
  have he : Real.exp (-Real.log 8) = 1 / 8 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  simp only [phiFn, Fintype.sum_sum_type]
  have hinl : (∑ c : Fin 4, factorWt (Real.log 8) (Sum.inl c) /
      (1 + factorWt (Real.log 8) (Sum.inl c))) = 8 / 9 := by
    simp [factorWt, he]; norm_num
  have hinr : (∑ i : Fin 9, factorWt (Real.log 8) (Sum.inr i) /
      (1 + factorWt (Real.log 8) (Sum.inr i))) ≤ 9 / 100 := by
    calc (∑ i : Fin 9, factorWt (Real.log 8) (Sum.inr i) /
          (1 + factorWt (Real.log 8) (Sum.inr i)))
        ≤ ∑ i : Fin 9, subWeight i (Real.log 8) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [factorWt]
          exact div_le_self (subWeight_nonneg i _) (by linarith [subWeight_nonneg i (Real.log 8)])
      _ ≤ ∑ _ : Fin 9, (1 / 100 : ℝ) :=
          Finset.sum_le_sum fun i _ => (subWeight_log8_small i).le
      _ = 9 / 100 := by norm_num
  linarith

private lemma continuousOn_phiFn : ContinuousOn phiFn (Set.Ici (Real.log 7)) := by
  refine continuousOn_finsetSum _ fun t _ => ?_
  have hfw : ContinuousOn (fun s => factorWt s t) (Set.Ici (Real.log 7)) := by
    cases t with
    | inl c =>
      simp only [factorWt]
      refine ContinuousOn.div
        (continuous_const.mul continuous_id.neg.rexp).continuousOn
        (continuous_const.sub continuous_id.neg.rexp).continuousOn ?_
      intro s hs
      have hspos : 0 < s := lt_of_lt_of_le (Real.log_pos (by norm_num)) hs
      linarith [Real.exp_lt_one_iff.mpr (show -s < 0 by linarith)]
    | inr i => exact continuousOn_subWeight i
  refine hfw.div (continuousOn_const.add hfw) fun s hs => ?_
  have hs0 : Real.log (13 / 2) ≤ s :=
    le_trans (Real.log_le_log (by norm_num) (by norm_num)) hs
  linarith [factorWt_nonneg hs0 t]

private lemma summable_poincare_log8 :
    Summable (fun g : deckGroup => Real.exp (-Real.log 8 * dist baseO (g.1 baseO))) :=
  (wordLen_summable_iff (Real.log_le_log (by norm_num) (by norm_num))).mpr phiFn_log8_lt_one

private lemma isDivergenceType_deckGroup : IsDivergenceType baseO deckGroup := by
  have h8mem : Real.log 8 ∈ {s : ℝ | 0 ≤ s ∧
      Summable (fun g : deckGroup => Real.exp (-s * dist baseO (g.1 baseO)))} :=
    ⟨(Real.log_pos (by norm_num)).le, summable_poincare_log8⟩
  refine ⟨⟨Real.log 8, h8mem⟩, ?_⟩
  have h7le : ∀ s ∈ {s : ℝ | 0 ≤ s ∧
      Summable (fun g : deckGroup => Real.exp (-s * dist baseO (g.1 baseO)))},
      Real.log 7 ≤ s := by
    rintro s ⟨-, hsum⟩
    by_contra hlt
    push Not at hlt
    have h7sum : Summable (fun g : deckGroup =>
        Real.exp (-Real.log 7 * dist baseO (g.1 baseO))) :=
      Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
        (fun g => Real.exp_le_exp.mpr (by nlinarith [dist_nonneg (x := baseO) (y := g.1 baseO)]))
        hsum
    have := (wordLen_summable_iff (Real.log_le_log (by norm_num) (by norm_num))).mp h7sum
    linarith [phiFn_log7_gt_one]
  set δ := criticalExponent baseO deckGroup
  have hδ7 : Real.log 7 ≤ δ := le_csInf ⟨Real.log 8, h8mem⟩ h7le
  intro hsumδ
  have hphiδ : phiFn δ < 1 :=
    (wordLen_summable_iff (le_trans (Real.log_le_log (by norm_num) (by norm_num)) hδ7)).mp hsumδ
  have hδgt7 : Real.log 7 < δ := by
    refine lt_of_le_of_ne hδ7 ?_
    intro heq; rw [← heq] at hphiδ; linarith [phiFn_log7_gt_one]
  rcases Metric.continuousOn_iff.mp continuousOn_phiFn δ hδ7 (1 - phiFn δ) (by linarith) with
    ⟨ε, hε, hball⟩
  set s' := max (Real.log 7) (δ - ε / 2)
  have hs'7 : Real.log 7 ≤ s' := le_max_left _ _
  have hs'lt : s' < δ := max_lt hδgt7 (by linarith)
  have hs'dist : dist s' δ < ε := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : δ - ε / 2 ≤ s' := le_max_right _ _
    linarith
  have hs'phi : phiFn s' < 1 := by
    have := hball s' hs'7 hs'dist
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
  have hs'sum : Summable (fun g : deckGroup => Real.exp (-s' * dist baseO (g.1 baseO))) :=
    (wordLen_summable_iff (le_trans (Real.log_le_log (by norm_num) (by norm_num)) hs'7)).mpr
      hs'phi
  have hδle : δ ≤ s' := csInf_le ⟨0, fun _ h => h.1⟩
    ⟨le_trans (Real.log_pos (by norm_num)).le hs'7, hs'sum⟩
  linarith

/-! ### Section 6: Boundary metric and Hausdorff dimension separation -/

private lemma gromovProd_baseO (x y : X) : gromovProd baseO x y = branchT x y := by
  rw [gromovProd, show dist baseO x = normT x from dist_baseAt x,
    show dist baseO y = normT y from dist_baseAt y, dist_treeAt]; ring

private lemma ray_normT {r : GeodesicRay X} (hr : r.1 0 = baseO) {t : ℝ} (ht : 0 ≤ t) :
    normT (r.1 t) = t := by
  rw [← dist_baseAt, ← baseO, ← hr, r.2 0 le_rfl t ht, abs_of_nonpos (by linarith), zero_sub,
    neg_neg]

private lemma ray_prefix_eq {r : GeodesicRay X} (hr : r.1 0 = baseO) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    r.1 s = walkPt (r.1 t).1.1 (r.1 t).2.1 s := by
  have ht : 0 ≤ t := le_trans hs hst
  set q := walkPt (r.1 t).1.1 (r.1 t).2.1 s
  have hnt : normT (r.1 t) = t := ray_normT hr ht
  have hfp := treeAt_four_point baseO (r.1 s) (r.1 t) q
  have hd1 : dist baseO (r.1 t) = t := by rw [baseO, dist_baseAt, hnt]
  have hd2 : dist baseO (r.1 s) = s := by rw [baseO, dist_baseAt, ray_normT hr hs]
  have hd3 : dist (r.1 s) (r.1 t) = t - s := by
    rw [r.2 s hs t ht, abs_of_nonpos (by linarith)]; ring
  have hd4 : dist baseO q = s := by
    rw [baseO, dist_baseAt]
    have hs' : s ≤ normT (r.1 t) := hnt.symm ▸ hst
    exact normT_walkPt _ _ hs (le_trans hs' (normT_le_length _))
  have hd5 : dist (r.1 t) q = t - s := by
    have hs' : s ≤ normT (r.1 t) := hnt.symm ▸ hst
    rw [dist_treeAt, hnt, normT_walkPt _ _ hs (le_trans hs' (normT_le_length _)),
      branchT_comm, branchT_walkPt (r.1 t) (r.1 t) hs hs', branchT_self, hnt,
      min_eq_left hst]
    ring
  have hfp' : dist baseO (r.1 t) + dist (r.1 s) q ≤
      max (dist baseO (r.1 s) + dist (r.1 t) q) (dist baseO q + dist (r.1 s) (r.1 t)) := hfp
  rw [hd1, hd2, hd3, hd4, hd5] at hfp'
  have hle0 : dist (r.1 s) q ≤ 0 := by
    have hm : max (s + (t - s)) (s + (t - s)) = t := by rw [max_self]; ring
    linarith
  exact eq_of_dist_eq_zero (le_antisymm hle0 dist_nonneg)

private lemma ray_branchT_prefix {r : GeodesicRay X} (hr : r.1 0 = baseO) (x : X)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    branchT x (r.1 s) = min s (branchT x (r.1 t)) := by
  rw [ray_prefix_eq hr hs hst, branchT_comm,
    branchT_walkPt (r.1 t) x hs (by rw [ray_normT hr (le_trans hs hst)]; exact hst),
    branchT_comm]

private lemma ray_unique_baseO {r₁ r₂ : GeodesicRay X}
    (h1 : r₁.1 0 = baseO) (h2 : r₂.1 0 = baseO)
    (heq : Quot.mk RayAsymptotic r₁ = Quot.mk RayAsymptotic r₂) :
    ∀ t : ℝ, 0 ≤ t → r₁.1 t = r₂.1 t := by
  have hasymp : RayAsymptotic r₁ r₂ := by
    have hrel : Relation.EqvGen RayAsymptotic r₁ r₂ := Quot.eq.mp heq
    clear h1 h2 heq
    induction hrel with
    | rel a b h => exact h
    | refl a => exact ⟨0, fun t _ => by simp⟩
    | symm a b _ ih => rcases ih with ⟨C, hC⟩; exact ⟨C, fun t ht => by rw [dist_comm]; exact hC t ht⟩
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with ⟨C₁, hC₁⟩; rcases ih2 with ⟨C₂, hC₂⟩
      exact ⟨C₁ + C₂, fun t ht => le_trans (dist_triangle _ _ _) (add_le_add (hC₁ t ht) (hC₂ t ht))⟩
  rcases hasymp with ⟨C, hC⟩
  intro t ht
  set T := max t (t + max C 0 + 1)
  have hTt : t ≤ T := le_max_left _ _
  have hT0 : 0 ≤ T := le_trans ht hTt
  have hdT : dist (r₁.1 T) (r₂.1 T) ≤ C := hC T hT0
  rw [dist_treeAt, ray_normT h1 hT0, ray_normT h2 hT0] at hdT
  have hbT : t ≤ branchT (r₁.1 T) (r₂.1 T) := by
    have : t + max C 0 + 1 ≤ T := le_max_right _ _
    have : C ≤ max C 0 := le_max_left _ _
    linarith
  have hbt : branchT (r₁.1 t) (r₂.1 t) = t := by
    rw [ray_branchT_prefix h2 (r₁.1 t) ht hTt, branchT_comm,
      ray_branchT_prefix h1 (r₂.1 T) ht hTt, branchT_comm (r₂.1 T),
      min_eq_left hbT, min_eq_left le_rfl]
  refine eq_of_dist_eq_zero ?_
  rw [dist_treeAt, ray_normT h1 ht, ray_normT h2 ht, hbt]; ring

private lemma boundaryDist_rays_eq {r₁ r₂ : GeodesicRay X}
    (h1 : r₁.1 0 = baseO) (h2 : r₂.1 0 = baseO)
    {T₀ : ℝ} (hT0 : 0 ≤ T₀) (hneT : r₁.1 T₀ ≠ r₂.1 T₀) :
    boundaryDist baseO (Quot.mk RayAsymptotic r₁) (Quot.mk RayAsymptotic r₂) =
      Real.exp (-branchT (r₁.1 T₀) (r₂.1 T₀)) := by
  have hne : Quot.mk RayAsymptotic r₁ ≠ Quot.mk RayAsymptotic r₂ := fun hc =>
    hneT (ray_unique_baseO h1 h2 hc T₀ hT0)
  set B := branchT (r₁.1 T₀) (r₂.1 T₀)
  have hBlt : B < T₀ := by
    refine lt_of_le_of_ne (by simpa [ray_normT h1 hT0] using branchT_le_left (r₁.1 T₀) (r₂.1 T₀)) ?_
    intro hBT
    apply hneT
    exact eq_of_branchT_eq_normT (by rw [ray_normT h1 hT0]; exact hBT)
      (by rw [ray_normT h2 hT0]; exact hBT)
  have hstab : ∀ t ≥ T₀, branchT (r₁.1 t) (r₂.1 t) = B := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hT0 ht
    have h : B = min T₀ (branchT (r₁.1 t) (r₂.1 t)) := by
      dsimp [B]
      rw [ray_branchT_prefix h2 (r₁.1 T₀) hT0 ht, branchT_comm (r₁.1 T₀),
        ray_branchT_prefix h1 (r₂.1 t) hT0 ht, branchT_comm (r₂.1 t), ← min_assoc, min_self]
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · rw [min_eq_right (le_of_lt (lt_trans hlt hBlt))] at h; linarith
    · rcases le_total T₀ (branchT (r₁.1 t) (r₂.1 t)) with hle | hle
      · rw [min_eq_left hle] at h; linarith
      · rw [min_eq_right hle] at h; linarith
  show (if Quot.mk RayAsymptotic r₁ = Quot.mk RayAsymptotic r₂ then (0 : ENNReal) else _).toReal = _
  rw [if_neg hne]
  set S : Set ENNReal := {w | ∃ (R : ℝ) (q₁ q₂ : GeodesicRay X),
    w = ENNReal.ofReal (Real.exp (-R)) ∧ q₁.1 0 = baseO ∧ q₂.1 0 = baseO ∧
    Quot.mk RayAsymptotic q₁ = Quot.mk RayAsymptotic r₁ ∧
    Quot.mk RayAsymptotic q₂ = Quot.mk RayAsymptotic r₂ ∧
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → R ≤ gromovProd baseO (q₁.1 t) (q₂.1 t)}
  have hSeq : sInf S = ENNReal.ofReal (Real.exp (-B)) := by
    refine le_antisymm ?_ ?_
    · exact sInf_le ⟨B, r₁, r₂, rfl, h1, h2, rfl, rfl, T₀, hT0, fun t ht => by
        rw [gromovProd_baseO, hstab t ht]⟩
    · refine le_sInf ?_
      rintro _ ⟨R, q₁, q₂, rfl, hq1, hq2, he1, he2, T, hT, hR⟩
      set t := max T₀ T
      have ht0 : 0 ≤ t := le_trans hT0 (le_max_left _ _)
      have hRB : R ≤ B := by
        have := hR t (le_max_right _ _)
        rwa [ray_unique_baseO hq1 h1 he1 t ht0, ray_unique_baseO hq2 h2 he2 t ht0,
          gromovProd_baseO, hstab t (le_max_left _ _)] at this
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  rw [hSeq, ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma boundaryDist_rays_le {r₁ r₂ : GeodesicRay X}
    (h1 : r₁.1 0 = baseO) (h2 : r₂.1 0 = baseO) {a T : ℝ}
    (hT : 0 ≤ T) (ha : a ≤ branchT (r₁.1 T) (r₂.1 T)) :
    boundaryDist baseO (Quot.mk RayAsymptotic r₁) (Quot.mk RayAsymptotic r₂) ≤
      Real.exp (-a) := by
  by_cases heq : Quot.mk RayAsymptotic r₁ = Quot.mk RayAsymptotic r₂
  · show (if Quot.mk RayAsymptotic r₁ = Quot.mk RayAsymptotic r₂ then (0 : ENNReal) else _).toReal ≤ _
    rw [if_pos heq, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
  · have hex : ∃ T' ≥ T, r₁.1 T' ≠ r₂.1 T' := by
      by_contra hall
      push Not at hall
      apply heq
      refine Quot.sound ⟨0, fun t ht => ?_⟩
      by_cases htT : t ≤ T
      · rw [ray_prefix_eq h1 ht htT, ray_prefix_eq h2 ht htT, hall T le_rfl, dist_self]
      · rw [hall t (le_of_not_ge htT), dist_self]
    rcases hex with ⟨T', hTT', hneT'⟩
    rw [boundaryDist_rays_eq h1 h2 (le_trans hT hTT') hneT']
    apply Real.exp_le_exp.mpr
    have hle : branchT (r₁.1 T) (r₂.1 T) ≤ branchT (r₁.1 T') (r₂.1 T') := by
      rw [ray_branchT_prefix h2 (r₁.1 T) hT hTT', branchT_comm (r₁.1 T),
        ray_branchT_prefix h1 (r₂.1 T') hT hTT', branchT_comm (r₂.1 T')]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    linarith

private def shadow (x : X) (a : ℝ) : Set (VisualBoundary X) :=
  {ξ | ∃ r : GeodesicRay X, r.1 0 = baseO ∧ Quot.mk RayAsymptotic r = ξ ∧
    a ≤ branchT x (r.1 (normT x))}

private lemma shadow_diam (x : X) (a : ℝ) {ξ η : VisualBoundary X}
    (hξ : ξ ∈ shadow x a) (hη : η ∈ shadow x a) :
    boundaryDist baseO ξ η ≤ Real.exp (-a) := by
  rcases hξ with ⟨r₁, h1, rfl, ha1⟩
  rcases hη with ⟨r₂, h2, rfl, ha2⟩
  refine boundaryDist_rays_le h1 h2 (normT_nonneg x) ?_
  exact le_trans (le_min ha1 ha2)
    (by simpa [branchT_comm (r₁.1 (normT x)) x] using
      branchT_ultrametric (r₁.1 (normT x)) x (r₂.1 (normT x)))

private lemma hausdorffOuter_iUnion_eq_zero {α : Type} (d : α → α → ℝ) (s : ℝ)
    (A : ℕ → Set α) (hA : ∀ k, hausdorffOuter d s (A k) = 0) :
    hausdorffOuter d s (⋃ k, A k) = 0 := by
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun δ hδ => le_of_forall_pos_le_add fun ε hε => ?_)
  simp only [zero_add]
  have hcov : ∀ k : ℕ, ∃ U : ℕ → Set α, A k ⊆ ⋃ n, U n ∧
      (∀ n, ∀ x ∈ U n, ∀ y ∈ U n, d x y ≤ δ) ∧
      (∑' n, if (U n).Nonempty then
        ⨅ (r : ℝ) (_ : 0 ≤ r) (_ : ∀ x ∈ U n, ∀ y ∈ U n, d x y ≤ r), ENNReal.ofReal (r ^ s)
      else 0) ≤ ε / 2 ^ (k + 1) := by
    intro k
    have hc0 : hausdorffContent d s δ (A k) = 0 :=
      nonpos_iff_eq_zero.mp ((le_iSup₂ (f := fun δ (_ : 0 < δ) =>
        hausdorffContent d s δ (A k)) δ hδ).trans (le_of_eq (hA k)))
    have hlt : hausdorffContent d s δ (A k) < ε / 2 ^ (k + 1) := by
      rw [hc0]
      exact ENNReal.div_pos hε.ne' (ENNReal.pow_ne_top (by norm_num))
    simp only [hausdorffContent, iInf_lt_iff] at hlt
    rcases hlt with ⟨U, hU1, hU2, hU3⟩
    exact ⟨U, hU1, hU2, hU3.le⟩
  choose U hU1 hU2 hU3 using hcov
  let Vcov : ℕ → Set α := fun m => U m.unpair.1 m.unpair.2
  refine iInf₂_le_of_le Vcov (Set.iUnion_subset fun k x hx => ?_) (iInf_le_of_le ?_ ?_)
  · rcases Set.mem_iUnion.mp (hU1 k hx) with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨Nat.pair k n, by simpa [Vcov] using hn⟩
  · intro m; exact hU2 m.unpair.1 m.unpair.2
  · let term : ℕ → ℕ → ENNReal := fun k n =>
      if (U k n).Nonempty then
        ⨅ (r : ℝ) (_ : 0 ≤ r) (_ : ∀ x ∈ U k n, ∀ y ∈ U k n, d x y ≤ r), ENNReal.ofReal (r ^ s)
      else 0
    have hpair : (∑' m : ℕ, term m.unpair.1 m.unpair.2) = ∑' k, ∑' n, term k n := by
      rw [← ENNReal.tsum_prod, ← Equiv.tsum_eq Nat.pairEquiv.symm]
      rfl
    refine le_trans (le_of_eq hpair) (le_trans (ENNReal.tsum_le_tsum hU3) ?_)
    have hhalf : ∀ k : ℕ, ε / 2 ^ (k + 1) = (ε * (2 : ENNReal)⁻¹) * ((2 : ENNReal)⁻¹) ^ k :=
      fun k => by rw [div_eq_mul_inv, ENNReal.inv_pow, pow_succ', ← mul_assoc]
    simp_rw [hhalf]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
      mul_assoc, ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
        (ENNReal.inv_ne_top.mpr two_ne_zero), mul_one]

private lemma hausdorffDim_radial_le_log8 :
    hausdorffDim (boundaryDist baseO) (radialLimitSet baseO deckGroup) ≤
      ENNReal.ofReal (Real.log 8) := by
  set s := Real.log 8
  have hspos : 0 < s := Real.log_pos (by norm_num)
  refine iInf₂_le_of_le s hspos.le (iInf_le_of_le ?_ le_rfl)
  let slice : ℕ → Set (VisualBoundary X) := fun K =>
    {ξ | ∃ r : GeodesicRay X, r.1 0 = baseO ∧ Quot.mk RayAsymptotic r = ξ ∧
      ∀ T : ℝ, ∃ (g : deckGroup) (t : ℝ), T ≤ t ∧ dist (g.1 baseO) (r.1 t) ≤ (K : ℝ)}
  have hsub : radialLimitSet baseO deckGroup ⊆ ⋃ K : ℕ, slice K := by
    rintro ξ ⟨r, hr0, rfl, M, _, hM⟩
    obtain ⟨K, hK⟩ := exists_nat_ge M
    exact Set.mem_iUnion.mpr ⟨K, r, hr0, rfl, fun T => by
      rcases hM T with ⟨g, t, ht, hd⟩
      exact ⟨g, t, ht, le_trans hd hK⟩⟩
  have hmono : hausdorffOuter (boundaryDist baseO) s (radialLimitSet baseO deckGroup) ≤
      hausdorffOuter (boundaryDist baseO) s (⋃ K, slice K) :=
    iSup₂_mono fun δ _ => iInf₂_mono' fun U hU => ⟨U, hsub.trans hU, le_rfl⟩
  suffices h0 : hausdorffOuter (boundaryDist baseO) s (⋃ K, slice K) = 0 from
    nonpos_iff_eq_zero.mp (hmono.trans (le_of_eq h0))
  refine hausdorffOuter_iUnion_eq_zero _ s slice fun K => ?_
  -- Enumerate `RedLoop` countably via `List DEdge`:
  have : Countable RedLoop := by
    have : Countable DEdge := by
      let f : DEdge → (Fin 4 × Bool) ⊕ (List (Fin 9) × Fin 9 × Bool) ⊕
          (List (Fin 9) × Fin 10 × Bool) := fun e =>
        match e with
        | DEdge.rootLoop c b => Sum.inl (c, b)
        | DEdge.treeDown w i => Sum.inr (Sum.inl (w, i, true))
        | DEdge.treeUp w i => Sum.inr (Sum.inl (w, i, false))
        | DEdge.petalFwd w j => Sum.inr (Sum.inr (w, j, true))
        | DEdge.petalBwd w j => Sum.inr (Sum.inr (w, j, false))
      refine Function.Injective.countable (f := f) ?_
      intro a b h; cases a <;> cases b <;> simp [f] at h <;> rcases h with ⟨rfl, rfl⟩ <;> rfl
    exact Subtype.countable
  have : Countable deckGroup := loopEquiv.symm.injective.countable
  obtain ⟨injG, hinjG⟩ := Countable.exists_injective_nat deckGroup
  let termN : ℕ → ℝ := fun n =>
    if h : ∃ g : deckGroup, injG g = n then
      Real.exp (-s * dist baseO ((Classical.choose h).1 baseO))
    else 0
  have htermN_apply : ∀ g : deckGroup,
      termN (injG g) = Real.exp (-s * dist baseO (g.1 baseO)) := by
    intro g
    have hex : ∃ g', injG g' = injG g := ⟨g, rfl⟩
    have heq : Classical.choose hex = g := hinjG (Classical.choose_spec hex)
    simp only [termN, hex, ↓reduceDIte, heq]
  have hsumN : Summable termN := by
    refine (hinjG.summable_iff ?_).mp
      (summable_poincare_log8.congr fun g => (htermN_apply g).symm)
    intro n hn
    have hnex : ¬ ∃ g, injG g = n := fun ⟨g, hg⟩ => hn ⟨g, hg⟩
    exact dif_neg hnex
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun δ hδ => le_of_forall_pos_le_add fun ε hε => ?_)
  simp only [zero_add]
  have hε' : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal (Real.exp (s * K) * η) ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      refine ⟨ε.toReal / Real.exp (s * K), by positivity, ?_⟩
      rw [mul_div_cancel₀ _ (Real.exp_pos _).ne', ENNReal.ofReal_toReal htop]
  rcases hε' with ⟨η, hη, hηε⟩
  -- Pick `N₀` so tail sum `∑_{n ≥ N₀} exp(-s * |enumG n|) ≤ η`, and pick `R ≥ K` so `exp(K - R) ≤ δ`.
  have htermN_nn : ∀ n, 0 ≤ termN n := fun n => by
    dsimp [termN]; split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have htail : Filter.Tendsto (fun N : ℕ => ∑' k : ℕ, termN (k + N)) Filter.atTop (nhds 0) :=
    tendsto_sum_nat_add termN
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail η hη
  have htail_le : (∑' n : ℕ, if N₀ ≤ n then termN n else 0) ≤ η := by
    have hN := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => htermN_nn _)] at hN
    have hsub : Summable (fun n : ℕ => if N₀ ≤ n then termN n else 0) :=
      Summable.of_nonneg_of_le
        (fun n => by split_ifs; exacts [htermN_nn n, le_rfl])
        (fun n => by split_ifs; exacts [le_rfl, htermN_nn n]) hsumN
    have heq : (∑' n : ℕ, if N₀ ≤ n then termN n else 0) = ∑' k : ℕ, termN (k + N₀) := by
      rw [← hsub.sum_add_tsum_nat_add N₀]
      have hz : (∑ i ∈ Finset.range N₀, if N₀ ≤ i then termN i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => if_neg (by simp at hi; omega)
      rw [hz, zero_add]
      exact tsum_congr fun k => if_pos (by omega)
    rw [heq]; exact hN.le
  let gDist : ℕ → ℝ := fun n =>
    if h : ∃ g : deckGroup, injG g = n then dist baseO ((Classical.choose h).1 baseO) else 0
  have hgDist_nn : ∀ i, 0 ≤ gDist i := fun i => by
    dsimp [gDist]; split_ifs; exacts [dist_nonneg, le_rfl]
  set R : ℝ := max ((K : ℝ) + 1) ((K : ℝ) - Real.log δ) + ∑ i ∈ Finset.range N₀, gDist i
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N₀, gDist i := Finset.sum_nonneg fun i _ => hgDist_nn i
  let U : ℕ → Set (VisualBoundary X) := fun n =>
    if h : (∃ g : deckGroup, injG g = n) ∧ N₀ ≤ n ∧ R ≤ gDist n then
      shadow ((Classical.choose h.1).1 baseO) (gDist n - K)
    else ∅
  refine iInf₂_le_of_le U ?_ (iInf_le_of_le ?_ ?_)
  · rintro ξ ⟨r, hr0, rfl, hrad⟩
    rcases hrad (R + K) with ⟨g, t, ht, hd⟩
    set n := injG g
    have hex : ∃ g', injG g' = n := ⟨g, rfl⟩
    have hch : Classical.choose hex = g := hinjG (Classical.choose_spec hex)
    have hgd : gDist n = dist baseO (g.1 baseO) := (dif_pos hex).trans (by rw [hch])
    have hR1 : (K : ℝ) + 1 ≤ R := by
      linarith [le_max_left ((K : ℝ) + 1) ((K : ℝ) - Real.log δ)]
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have ht0 : 0 ≤ t := by linarith
    have hdx : R ≤ gDist n := by
      rw [hgd]
      have h1 : dist baseO (r.1 t) ≤ dist baseO (g.1 baseO) + dist (g.1 baseO) (r.1 t) :=
        dist_triangle _ _ _
      have h2 : dist baseO (r.1 t) = t := (dist_baseAt (r.1 t)).trans (ray_normT hr0 ht0)
      linarith
    have hnN : N₀ ≤ n := by
      by_contra hlt
      have hle : gDist n ≤ ∑ i ∈ Finset.range N₀, gDist i :=
        Finset.single_le_sum (fun i _ => hgDist_nn i) (Finset.mem_range.mpr (lt_of_not_ge hlt))
      linarith [le_max_left ((K : ℝ) + 1) ((K : ℝ) - Real.log δ)]
    have hc : (∃ g', injG g' = n) ∧ N₀ ≤ n ∧ R ≤ gDist n := ⟨hex, hnN, hdx⟩
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    have hUn : U n = shadow (g.1 baseO) (dist baseO (g.1 baseO) - K) := by
      exact (dif_pos hc).trans (by rw [hch, hgd])
    rw [hUn]
    refine ⟨r, hr0, rfl, ?_⟩
    set x := g.1 baseO
    have hnx : dist baseO x = normT x := dist_baseAt x
    have hbrt : normT x - K ≤ branchT x (r.1 t) := by
      have hdt := dist_treeAt x (r.1 t)
      rw [ray_normT hr0 ht0] at hdt
      have htri : dist baseO x ≤ dist baseO (r.1 t) + dist (r.1 t) x := dist_triangle _ _ _
      rw [hnx, show dist baseO (r.1 t) = t from (dist_baseAt _).trans (ray_normT hr0 ht0),
        dist_comm (r.1 t) x] at htri
      linarith
    rw [hnx]
    rcases le_total (normT x) t with h | h
    · rw [ray_branchT_prefix hr0 x (normT_nonneg x) h]
      exact le_min (by linarith) hbrt
    · have hp := ray_branchT_prefix hr0 x ht0 h
      have hle : branchT x (r.1 t) ≤ branchT x (r.1 (normT x)) := by
        rw [hp]; exact min_le_right _ _
      linarith
  · intro n a ha b hb
    dsimp only [U] at ha hb
    split_ifs at ha hb with hc
    · refine le_trans (shadow_diam _ _ ha hb) ?_
      have hRlog : (K : ℝ) - Real.log δ ≤ gDist n := by
        linarith [hc.2.2, le_max_right ((K : ℝ) + 1) ((K : ℝ) - Real.log δ)]
      rw [← Real.exp_log hδ]
      exact Real.exp_le_exp.mpr (by linarith)
    · exact False.elim ha
  · have hterm : ∀ n : ℕ,
        (if (U n).Nonempty then
          ⨅ (r : ℝ) (_ : 0 ≤ r) (_ : ∀ a ∈ U n, ∀ b ∈ U n, boundaryDist baseO a b ≤ r),
            ENNReal.ofReal (r ^ s)
        else 0) ≤
        ENNReal.ofReal (Real.exp (s * K) * if N₀ ≤ n then termN n else 0) := by
      intro n
      by_cases hne : (U n).Nonempty
      · rw [if_pos hne]
        have hc : (∃ g : deckGroup, injG g = n) ∧ N₀ ≤ n ∧ R ≤ gDist n := by
          by_contra hnc
          have hem : U n = ∅ := dif_neg hnc
          rw [hem] at hne; exact Set.not_nonempty_empty hne
        rw [if_pos hc.2.1]
        have htn : termN n = Real.exp (-s * gDist n) := by
          rcases hc with ⟨hex, -, -⟩
          have h1 : termN n = Real.exp (-s * dist baseO ((Classical.choose hex).1 baseO)) :=
            dif_pos hex
          have h2 : gDist n = dist baseO ((Classical.choose hex).1 baseO) := dif_pos hex
          exact h1.trans (congrArg (fun d => Real.exp (-s * d)) h2.symm)
        set rn := Real.exp (-(gDist n - K))
        refine iInf₂_le_of_le rn (Real.exp_pos _).le (iInf_le_of_le ?_ ?_)
        · intro a ha b hb
          dsimp only [U] at ha hb; rw [dif_pos hc] at ha hb
          exact shadow_diam _ _ ha hb
        · apply ENNReal.ofReal_le_ofReal
          rw [htn, show rn ^ s = Real.exp (-(gDist n - K) * s) from
            (Real.exp_mul (-(gDist n - K)) s).symm, ← Real.exp_add]
          exact le_of_eq (congrArg Real.exp (by ring))
      · rw [if_neg hne]; exact bot_le
    refine le_trans (ENNReal.tsum_le_tsum hterm) ?_
    have hsub_nn : ∀ n, 0 ≤ (if N₀ ≤ n then termN n else 0) := fun n => by
      split_ifs; exacts [htermN_nn n, le_rfl]
    have hsum' : Summable (fun n : ℕ => Real.exp (s * K) * if N₀ ≤ n then termN n else 0) :=
      (Summable.of_nonneg_of_le hsub_nn
        (fun n => by split_ifs; exacts [le_rfl, htermN_nn n]) hsumN).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (Real.exp_pos _).le (hsub_nn n)) hsum', tsum_mul_left]
    exact le_trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left htail_le (Real.exp_pos _).le)) hηε

-- Lower bound on `limitSet` via the compact `9`-ary Cantor space:
private abbrev Cantor9 : Type := ℕ → Fin 9

private def prefixWord (f : Cantor9) (k : ℕ) : List (Fin 9) :=
  (List.range k).map f

private def rayWalk (f : Cantor9) : ℕ → List DEdge
  | 0 => []
  | k + 1 => rayWalk f k ++ [DEdge.treeDown (prefixWord f k) (f k)]

private lemma rayWalk_props (f : Cantor9) (k : ℕ) :
    (rayWalk f k).length = k ∧ IsRedWalk V.root (rayWalk f k) ∧
      endVert V.root (rayWalk f k) = treeV (prefixWord f k) := by
  induction k with
  | zero => simp [rayWalk, prefixWord, treeV, IsRedWalk, endVert]
  | succ k ih =>
    rcases ih with ⟨hl, hr, he⟩
    have hpw : prefixWord f (k + 1) = prefixWord f k ++ [f k] := by
      simp [prefixWord, List.range_succ]
    refine ⟨by simp [rayWalk, hl], isRedWalk_append_iff.mpr ⟨hr, ?_, ?_⟩, ?_⟩
    · simp [he, IsRedWalk, DEdge.valid, DEdge.src]
    · intro e₁ e₂ h1 h2
      simp only [List.head?_cons, Option.some.injEq] at h2; subst h2
      cases k with
      | zero => simp [rayWalk] at h1
      | succ k' =>
        simp [rayWalk] at h1; subst h1; simp [DEdge.rev]
    · rw [rayWalk, endVert_append, he, hpw]
      simp only [endVert, DEdge.dst]
      cases h : prefixWord f k <;> rfl

private lemma rayWalk_take (f : Cantor9) {k m : ℕ} (h : k ≤ m) :
    (rayWalk f m).take k = rayWalk f k := by
  induction h with
  | refl =>
    exact List.take_of_length_le (rayWalk_props f k).1.le
  | @step m h ih =>
    rw [rayWalk, List.take_append_of_le_length (by rw [(rayWalk_props f m).1]; exact h), ih]

private noncomputable def cantorRay (f : Cantor9) : GeodesicRay X :=
  ⟨fun t => if t ≤ 0 then baseO else walkPt (rayWalk f ⌈t⌉₊) (rayWalk_props f ⌈t⌉₊).2.1 t, by
    have heq : ∀ t : ℝ, 0 ≤ t → ∀ N : ℕ, t ≤ N →
        (if t ≤ 0 then baseO else walkPt (rayWalk f ⌈t⌉₊) (rayWalk_props f ⌈t⌉₊).2.1 t) =
        walkPt (rayWalk f N) (rayWalk_props f N).2.1 t := by
      intro t ht N htN
      by_cases h0 : t ≤ 0
      · simp [walkPt, h0, baseO]
      · have hle1 : t ≤ (rayWalk f ⌈t⌉₊).length := by
          rw [(rayWalk_props f ⌈t⌉₊).1]; exact Nat.le_ceil t
        have hle2 : t ≤ (rayWalk f N).length := by
          rw [(rayWalk_props f N).1]; exact htN
        apply Subtype.ext
        simp only [h0, ↓reduceIte, walkPt, hle1, hle2, ↓reduceDIte]
        exact Prod.ext (by rw [rayWalk_take f (Nat.ceil_le.mpr htN), rayWalk_take f le_rfl]) rfl
    intro s hs t ht
    obtain ⟨N, hN⟩ := exists_nat_ge (max s t)
    have hsN : s ≤ N := le_trans (le_max_left _ _) hN
    have htN : t ≤ N := le_trans (le_max_right _ _) hN
    dsimp only; rw [heq s hs N hsN, heq t ht N htN]
    exact dist_walkPt _ _ ⟨hs, by rw [(rayWalk_props f N).1]; exact hsN⟩
      ⟨ht, by rw [(rayWalk_props f N).1]; exact htN⟩⟩

private lemma cantorRay_zero (f : Cantor9) : (cantorRay f).1 0 = baseO := by
  simp [cantorRay]

private lemma cantorRay_nat (f : Cantor9) (k : ℕ) (hk : 1 ≤ k) :
    ((cantorRay f).1 (k : ℝ)).1 = (rayWalk f k, 1) := by
  have hnle : ¬ ((k : ℝ) ≤ 0) := not_le.mpr (by exact_mod_cast hk)
  have hceil : ⌈(k : ℝ)⌉₊ = k := Nat.ceil_natCast k
  have hlen : (k : ℝ) ≤ (rayWalk f k).length := by rw [(rayWalk_props f k).1]
  simp only [cantorRay, hnle, ↓reduceIte, hceil, walkPt, hlen, ↓reduceDIte]
  exact Prod.ext (rayWalk_take f le_rfl) (by ring)

private noncomputable def cantorPt (f : Cantor9) : VisualBoundary X :=
  Quot.mk RayAsymptotic (cantorRay f)

private lemma cantorPt_mem_limitSet (f : Cantor9) :
    cantorPt f ∈ limitSet baseO deckGroup := by
  refine ⟨cantorRay f, cantorRay_zero f, rfl, fun R => ?_⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge R
  set k := k₀ + 1
  have hk1 : 1 ≤ k := by omega
  set w := prefixWord f k
  have hw_ne : w ≠ [] := by
    intro h; have := congrArg List.length h; simp [w, prefixWord, k] at this
  have htreeV : treeV w = V.node w 0 := by
    cases h : w with | nil => exact absurd h hw_ne | cons _ _ => rfl
  rcases rayWalk_props f k with ⟨hrlen, hrrw, hrend⟩
  rw [htreeV] at hrend
  let loopL : List DEdge := rayWalk f k ++ fwdPetal w ++ revWalk (rayWalk f k)
  have hpf_rw := fwdPetal_redWalk w hw_ne
  rcases isRedWalk_revWalk hrrw hrend with ⟨hrev_rw, hrev_end⟩
  have hloop_rw : IsRedWalk V.root loopL ∧ endVert V.root loopL = V.root := by
    have h12 : IsRedWalk V.root (rayWalk f k ++ fwdPetal w) := by
      refine isRedWalk_append_iff.mpr ⟨hrrw, hrend.symm ▸ hpf_rw.1, ?_⟩
      intro e₁ e₂ h1 h2
      have he1 : e₁ = DEdge.treeDown (prefixWord f k₀) (f k₀) := by
        simp [k, rayWalk] at h1; exact h1.symm
      have he2 : e₂ = DEdge.petalFwd w 0 := by
        simp [fwdPetal, List.finRange] at h2; exact h2.symm
      subst he1 he2; simp [DEdge.rev]
    have he12 : endVert V.root (rayWalk f k ++ fwdPetal w) = V.node w 0 := by
      rw [endVert_append, hrend, hpf_rw.2]
    refine ⟨isRedWalk_append_iff.mpr ⟨h12, he12.symm ▸ hrev_rw, ?_⟩,
      by rw [endVert_append, he12, hrev_end]⟩
    intro e₁ e₂ h1 h2
    have he1 : e₁ = DEdge.petalFwd w 9 := by
      rw [List.getLast?_append_of_ne_nil _ (by simp [fwdPetal])] at h1
      simp [fwdPetal, List.finRange] at h1; exact h1.symm
    have he2 : e₂ = DEdge.treeUp (prefixWord f k₀) (f k₀) := by
      simp [k, rayWalk, revWalk] at h2; exact h2.symm
    subst he1 he2; simp [DEdge.rev]
  let g : RedLoop := ⟨loopL, hloop_rw⟩
  refine ⟨loopEquiv g, (k + 1 : ℕ), Nat.cast_nonneg _, fun t ht => ?_⟩
  have hbr_k1 : (k : ℝ) ≤ branchT ((loopEquiv g).1 baseO) ((cantorRay f).1 ((k + 1 : ℕ) : ℝ)) := by
    have hg1 : ((loopEquiv g).1 baseO).1.1 = loopL := by
      change (loopIso g baseO).1.1 = loopL; rw [loopIso_baseO]
    have hc1 : ((cantorRay f).1 ((k + 1 : ℕ) : ℝ)).1.1 = rayWalk f (k + 1) := by
      rw [cantorRay_nat f (k + 1) (by omega)]
    have hlcp : lcp loopL (rayWalk f (k + 1)) = k := by
      have hA : loopL = rayWalk f k ++ (fwdPetal w ++ revWalk (rayWalk f k)) := by
        simp [loopL, List.append_assoc]
      have hB : rayWalk f (k + 1) = rayWalk f k ++ [DEdge.treeDown w (f k)] := rfl
      rw [hA, hB]
      have hgen : ∀ p q₁ q₂ : List DEdge, (∀ a b, q₁.head? = some a → q₂.head? = some b → a ≠ b) →
          q₁ ≠ [] → q₂ ≠ [] → lcp (p ++ q₁) (p ++ q₂) = p.length := by
        intro p q₁ q₂ hne hq1 hq2
        induction p with
        | nil =>
          rcases List.exists_cons_of_ne_nil hq1 with ⟨a, _, rfl⟩
          rcases List.exists_cons_of_ne_nil hq2 with ⟨b, _, rfl⟩
          simp [lcp, hne a b rfl rfl]
        | cons x xs ih => simp [lcp, ih]
      rw [hgen _ _ _ (by
        intro a b ha hb
        have ha' : a = DEdge.petalFwd w 0 := by
          simp [fwdPetal, List.finRange] at ha; exact ha.symm
        simp at hb; subst ha' hb; simp) (by simp [fwdPetal]) (by simp), hrlen]
    refine (branchT_iff_ge _ _ (k : ℝ) (Nat.cast_nonneg k)).mpr ⟨?_, ?_, ?_⟩
    · rw [← dist_baseAt, ← baseO, dist_loopEquiv]
      exact_mod_cast (show k ≤ loopL.length by simp [loopL, hrlen])
    · rw [ray_normT (cantorRay_zero f) (Nat.cast_nonneg _)]
      exact_mod_cast (show k ≤ k + 1 by omega)
    · rw [hg1, hc1, hlcp, Nat.ceil_natCast]
  rw [gromovProd_baseO]
  have hle : branchT ((loopEquiv g).1 baseO) ((cantorRay f).1 ((k + 1 : ℕ) : ℝ)) ≤
      branchT ((loopEquiv g).1 baseO) ((cantorRay f).1 t) := by
    rw [ray_branchT_prefix (cantorRay_zero f) _ (Nat.cast_nonneg _) ht]
    exact min_le_right _ _
  have : R ≤ (k : ℝ) := by simp [k]; linarith
  linarith

private lemma lcp_rayWalk_eq {f₁ f₂ : Cantor9} {m : ℕ}
    (heq : ∀ i < m, f₁ i = f₂ i) (hne : f₁ m ≠ f₂ m) :
    lcp (rayWalk f₁ (m + 1)) (rayWalk f₂ (m + 1)) = m := by
  have hsame : rayWalk f₁ m = rayWalk f₂ m := by
    clear hne
    induction m with
    | zero => rfl
    | succ k ih =>
      have hpw : prefixWord f₁ k = prefixWord f₂ k :=
        List.map_congr_left fun i hi => heq i (by simp at hi; omega)
      simp [rayWalk, ih fun i hi => heq i (by omega), hpw, heq k (by omega)]
  have hpw : prefixWord f₁ m = prefixWord f₂ m :=
    List.map_congr_left fun i hi => heq i (by simp at hi; exact hi)
  simp only [rayWalk, hsame, hpw]
  have : ∀ p : List DEdge, ∀ a b : DEdge, a ≠ b → lcp (p ++ [a]) (p ++ [b]) = p.length := by
    intro p a b hab
    induction p with | nil => simp [lcp, hab] | cons x xs ih => simp [lcp, ih]
  rw [this _ _ _ (by simp [hne]), (rayWalk_props f₂ m).1]

private lemma boundaryDist_cantorPt_ne {f₁ f₂ : Cantor9} (hne : f₁ ≠ f₂) :
    ∃ m : ℕ, (∀ i < m, f₁ i = f₂ i) ∧ f₁ m ≠ f₂ m ∧
      boundaryDist baseO (cantorPt f₁) (cantorPt f₂) = Real.exp (-(m : ℝ)) := by
  have hex : ∃ m, f₁ m ≠ f₂ m := Function.ne_iff.mp hne
  let m := Nat.find hex
  have hm_ne : f₁ m ≠ f₂ m := Nat.find_spec hex
  have hm_eq : ∀ i < m, f₁ i = f₂ i := fun i hi => not_not.mp (Nat.find_min hex hi)
  refine ⟨m, hm_eq, hm_ne, ?_⟩
  have hc1 := cantorRay_nat f₁ (m + 1) (by omega)
  have hc2 := cantorRay_nat f₂ (m + 1) (by omega)
  have hlcp := lcp_rayWalk_eq hm_eq hm_ne
  have hneT : (cantorRay f₁).1 ((m + 1 : ℕ) : ℝ) ≠ (cantorRay f₂).1 ((m + 1 : ℕ) : ℝ) := by
    intro hc
    have : rayWalk f₁ (m + 1) = rayWalk f₂ (m + 1) :=
      congrArg Prod.fst (hc1.symm.trans ((congrArg Subtype.val hc).trans hc2))
    rw [this, lcp_self, (rayWalk_props f₂ (m + 1)).1] at hlcp; omega
  rw [cantorPt, cantorPt, boundaryDist_rays_eq (cantorRay_zero f₁) (cantorRay_zero f₂)
    (Nat.cast_nonneg _) hneT]
  have hbr : branchT ((cantorRay f₁).1 ((m + 1 : ℕ) : ℝ))
      ((cantorRay f₂).1 ((m + 1 : ℕ) : ℝ)) = (m : ℝ) := by
    simp only [branchT, show ((cantorRay f₁).1 ((m + 1 : ℕ) : ℝ)).1.1 = rayWalk f₁ (m + 1) by
        rw [hc1],
      show ((cantorRay f₂).1 ((m + 1 : ℕ) : ℝ)).1.1 = rayWalk f₂ (m + 1) by rw [hc2],
      hlcp, (rayWalk_props f₁ (m + 1)).1, (rayWalk_props f₂ (m + 1)).1, min_self]
    rw [if_neg (by omega)]
  rw [hbr]

private lemma log9_le_hausdorffDim_limitSet :
    ENNReal.ofReal (Real.log 9) ≤
      hausdorffDim (boundaryDist baseO) (limitSet baseO deckGroup) := by
  refine le_iInf₂ fun s hs0 => le_iInf fun h0 => ?_
  apply ENNReal.ofReal_le_ofReal
  by_contra hlt
  push Not at hlt
  have hcont0 : hausdorffContent (boundaryDist baseO) s (1 / 2) (limitSet baseO deckGroup) = 0 :=
    nonpos_iff_eq_zero.mp ((le_iSup₂ (f := fun δ (_ : 0 < δ) =>
      hausdorffContent (boundaryDist baseO) s δ (limitSet baseO deckGroup))
      (1 / 2 : ℝ) (by norm_num)).trans (le_of_eq h0))
  have hlt1 : hausdorffContent (boundaryDist baseO) s (1 / 2) (limitSet baseO deckGroup) < 1 := by
    rw [hcont0]; exact zero_lt_one
  simp only [hausdorffContent, iInf_lt_iff] at hlt1
  rcases hlt1 with ⟨U, hUcov, hUdiam, hUsum⟩
  by_cases hs_zero : s = 0
  · subst hs_zero
    have hmem := hUcov (cantorPt_mem_limitSet (fun _ => 0))
    rcases Set.mem_iUnion.mp hmem with ⟨n₀, hn₀⟩
    have hne : (U n₀).Nonempty := ⟨_, hn₀⟩
    have h1 : (1 : ENNReal) ≤ if (U n₀).Nonempty then
        ⨅ (r : ℝ) (_ : 0 ≤ r) (_ : ∀ x ∈ U n₀, ∀ y ∈ U n₀, boundaryDist baseO x y ≤ r),
          ENNReal.ofReal (r ^ (0 : ℝ))
      else 0 := by
      simp [hne]
    exact not_le_of_gt hUsum (le_trans h1 (ENNReal.le_tsum n₀))
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
    set c : ℕ → ENNReal := fun n =>
      if (U n).Nonempty then
        ⨅ (r : ℝ) (_ : 0 ≤ r) (_ : ∀ x ∈ U n, ∀ y ∈ U n, boundaryDist baseO x y ≤ r),
          ENNReal.ofReal (r ^ s)
      else 0
    have hsum_top : (∑' n, c n) ≠ ⊤ := ne_top_of_lt hUsum
    set η : ℝ := (1 - (∑' n, c n).toReal) / 2
    have hsum_lt : (∑' n, c n).toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hsum_top ENNReal.one_ne_top).mpr hUsum
    have hη : 0 < η := by dsimp [η]; linarith
    have hpick : ∀ n : ℕ, (cantorPt ⁻¹' U n).Nonempty →
        ∃ rn : ℝ, 0 < rn ∧ rn ≤ 1 / 2 ∧
          (∀ x ∈ U n, ∀ y ∈ U n, boundaryDist baseO x y ≤ rn) ∧
          rn ^ s ≤ (c n).toReal + η / 2 ^ (n + 1) := by
      intro n ⟨f₀, hf₀⟩
      have hne : (U n).Nonempty := ⟨cantorPt f₀, hf₀⟩
      have hcn_top : c n ≠ ⊤ := ne_top_of_le_ne_top hsum_top (ENNReal.le_tsum n)
      set δn : ℝ := η / 2 ^ (n + 1)
      have hδn : 0 < δn := by positivity
      set cn : ℝ := (c n).toReal
      have hpos_cd : 0 < cn + δn := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hδn
      have hlt_cn : (if (U n).Nonempty then
          ⨅ (r : ℝ) (_ : 0 ≤ r) (_ : ∀ x ∈ U n, ∀ y ∈ U n, boundaryDist baseO x y ≤ r),
            ENNReal.ofReal (r ^ s)
          else 0) < ENNReal.ofReal (cn + δn) := by
        change c n < ENNReal.ofReal (cn + δn)
        rw [← ENNReal.ofReal_toReal hcn_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos_cd).mpr (lt_add_of_pos_right cn hδn)
      simp only [hne, ↓reduceIte, iInf_lt_iff] at hlt_cn
      rcases hlt_cn with ⟨r₀, hr₀, hdiam₀, hr₀s⟩
      have hr₀s' : r₀ ^ s ≤ cn + δn := by
        by_contra hgt
        exact not_le_of_gt hr₀s (ENNReal.ofReal_le_ofReal (le_of_not_ge hgt))
      set r₁ := min r₀ (1 / 2)
      have hr₁0 : 0 ≤ r₁ := le_min hr₀ (by norm_num)
      by_cases hr₁pos : 0 < r₁
      · refine ⟨r₁, hr₁pos, min_le_right _ _, fun x hx y hy =>
          le_min (hdiam₀ x hx y hy) (hUdiam n x hx y hy), ?_⟩
        exact le_trans (Real.rpow_le_rpow hr₁0 (min_le_left _ _) hspos.le) hr₀s'
      · have hr₁z : r₁ = 0 := le_antisymm (not_lt.mp hr₁pos) hr₁0
        set r₂ := min (1 / 2 : ℝ) (δn ^ (1 / s))
        have hr₂pos : 0 < r₂ := lt_min (by norm_num) (Real.rpow_pos_of_pos hδn _)
        refine ⟨r₂, hr₂pos, min_le_left _ _, fun x hx y hy =>
          le_trans (le_min (hdiam₀ x hx y hy) (hUdiam n x hx y hy)) (by linarith), ?_⟩
        have h1 : r₂ ^ s ≤ (δn ^ (1 / s)) ^ s :=
          Real.rpow_le_rpow hr₂pos.le (min_le_right _ _) hspos.le
        rw [← Real.rpow_mul hδn.le, one_div_mul_cancel hspos.ne', Real.rpow_one] at h1
        have hnn : 0 ≤ (c n).toReal := ENNReal.toReal_nonneg
        linarith
    let active : Set ℕ := {n | (cantorPt ⁻¹' U n).Nonempty}
    let rn : ℕ → ℝ := fun n => if h : n ∈ active then Classical.choose (hpick n h) else 1 / 2
    let kn : ℕ → ℕ := fun n => ⌈-Real.log (rn n)⌉₊
    let cyl : ℕ → Set Cantor9 := fun n =>
      if h : n ∈ active then {f | ∀ i < kn n, f i = Classical.choose h i} else ∅
    have hcyl_open : ∀ n, IsOpen (cyl n) := by
      intro n; simp only [cyl]
      split_ifs with h
      · have : {f : Cantor9 | ∀ i < kn n, f i = Classical.choose h i} =
            ⋂ i ∈ Finset.range (kn n), (fun f : Cantor9 => f i) ⁻¹' {Classical.choose h i} := by
          ext f; simp
        rw [this]
        exact (Finset.range (kn n)).finite_toSet.isOpen_biInter fun i _ =>
          (isOpen_discrete ({Classical.choose h i} : Set (Fin 9))).preimage (continuous_apply i)
      · exact isOpen_empty
    have hsub_cyl : ∀ n, cantorPt ⁻¹' U n ⊆ cyl n := by
      intro n f hf
      have hn : n ∈ active := ⟨f, hf⟩
      rcases Classical.choose_spec (hpick n hn) with ⟨hrpos, hrle, hrdiam, -⟩
      have hrn : rn n = Classical.choose (hpick n hn) := dif_pos hn
      simp only [cyl, hn, ↓reduceDIte, Set.mem_ofPred_eq]
      intro i hi
      set f₀ := Classical.choose hn
      have hf₀ : cantorPt f₀ ∈ U n := Classical.choose_spec hn
      by_contra hne
      have hfne : f ≠ f₀ := fun hc => hne (congrFun hc i)
      rcases boundaryDist_cantorPt_ne hfne with ⟨m, hmeq, _, hdist⟩
      have hmi : m ≤ i := by by_contra hgt; push Not at hgt; exact hne (hmeq i hgt)
      have hlt_log : (m : ℝ) < -Real.log (rn n) := by
        have h1 : (kn n : ℝ) - 1 < -Real.log (rn n) := by
          have hlogpos : 0 < -Real.log (rn n) :=
            neg_pos.mpr (Real.log_neg (hrn ▸ hrpos) (by linarith))
          have := Nat.ceil_lt_add_one hlogpos.le; dsimp [kn]; linarith
        have h2 : (m : ℝ) ≤ (kn n : ℝ) - 1 := by
          exact_mod_cast (show (m : ℤ) ≤ (kn n : ℤ) - 1 by omega)
        linarith
      have hrn_pos : 0 < rn n := hrn.symm ▸ hrpos
      have hgt_r : rn n < Real.exp (-(m : ℝ)) := by
        rw [← Real.exp_log hrn_pos]
        exact Real.exp_lt_exp.mpr (by linarith)
      have hle_r : boundaryDist baseO (cantorPt f) (cantorPt f₀) ≤ rn n := by
        rw [hrn]; exact hrdiam _ hf _ hf₀
      linarith
    have huniv : (Set.univ : Set Cantor9) ⊆ ⋃ n, cyl n := by
      intro f _
      rcases Set.mem_iUnion.mp (hUcov (cantorPt_mem_limitSet f)) with ⟨n, hn⟩
      exact Set.mem_iUnion.mpr ⟨n, hsub_cyl n hn⟩
    rcases isCompact_univ.elim_finite_subcover cyl hcyl_open huniv with ⟨F, hF⟩
    let F' := F.filter fun n => n ∈ active
    let K := F'.sup kn
    -- Count elements of `Fin K → Fin 9`:
    let box : ℕ → Finset (Fin K → Fin 9) := fun n =>
      if h : n ∈ active then
        Finset.univ.filter fun g : Fin K → Fin 9 =>
          ∀ i : Fin K, i.1 < kn n → g i = Classical.choose h i.1
      else ∅
    have hbox_cov : (Finset.univ : Finset (Fin K → Fin 9)) ⊆ F'.biUnion box := by
      intro g _
      let f : Cantor9 := fun i => if hi : i < K then g ⟨i, hi⟩ else 0
      rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ f)) with ⟨n, hnF, hnf⟩
      have hna : n ∈ active := by by_contra hna; simp [cyl, hna] at hnf
      have hnF' : n ∈ F' := Finset.mem_filter.mpr ⟨hnF, hna⟩
      refine Finset.mem_biUnion.mpr ⟨n, hnF', ?_⟩
      simp only [box, hna, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hik
      simp only [cyl, hna, ↓reduceDIte, Set.mem_ofPred_eq] at hnf
      have := hnf i.1 hik
      simpa [f, i.2] using this
    have hbox_card : ∀ n ∈ F', (box n).card = 9 ^ (K - kn n) := by
      intro n hnF'
      have hna : n ∈ active := (Finset.mem_filter.mp hnF').2
      have hkK : kn n ≤ K := Finset.le_sup hnF'
      simp only [box, hna, ↓reduceDIte]
      let eBox : (Fin (K - kn n) → Fin 9) ≃
          {g : Fin K → Fin 9 // ∀ i : Fin K, i.1 < kn n → g i = Classical.choose hna i.1} :=
        { toFun := fun h => ⟨fun i =>
            if hi : i.1 < kn n then Classical.choose hna i.1
            else h ⟨i.1 - kn n, by omega⟩, fun i hi => dif_pos hi⟩
          invFun := fun g j => g.1 ⟨kn n + j.1, by omega⟩
          left_inv := fun h => by
            ext j; simp [show ¬ (kn n + j.1 < kn n) by omega]
          right_inv := fun ⟨g, hg⟩ => by
            apply Subtype.ext; funext i; dsimp only
            split_ifs with hi
            · exact (hg i hi).symm
            · exact congrArg g (Fin.ext (by dsimp; omega)) }
      have hcard1 : Fintype.card {g : Fin K → Fin 9 //
          ∀ i : Fin K, i.1 < kn n → g i = Classical.choose hna i.1} = 9 ^ (K - kn n) := by
        rw [← Fintype.card_congr eBox, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [← hcard1, Fintype.card_subtype]
    have hcard : 9 ^ K ≤ ∑ n ∈ F', 9 ^ (K - kn n) := by
      calc 9 ^ K = (Finset.univ : Finset (Fin K → Fin 9)).card := by simp
        _ ≤ (F'.biUnion box).card := Finset.card_le_card hbox_cov
        _ ≤ ∑ n ∈ F', (box n).card := Finset.card_biUnion_le
        _ = ∑ n ∈ F', 9 ^ (K - kn n) := Finset.sum_congr rfl hbox_card
    have hcardR : (1 : ℝ) ≤ ∑ n ∈ F', rn n ^ s := by
      have h1 : ((9 : ℝ) ^ K) ≤ ∑ n ∈ F', (9 : ℝ) ^ (K - kn n) := by exact_mod_cast hcard
      have h2 : (1 : ℝ) ≤ ∑ n ∈ F', ((9 : ℝ) ^ (kn n))⁻¹ := by
        have h9K : (0 : ℝ) < (9 : ℝ) ^ K := by positivity
        rw [← div_self h9K.ne', div_le_iff₀ h9K, Finset.sum_mul]
        refine le_trans h1 (Finset.sum_le_sum fun n hn => ?_)
        have hkK : kn n ≤ K := Finset.le_sup hn
        have : (9 : ℝ) ^ K = (9 : ℝ) ^ (K - kn n) * (9 : ℝ) ^ kn n := by
          rw [← pow_add, Nat.sub_add_cancel hkK]
        have h9pos : ((9 : ℝ) ^ kn n) ≠ 0 := by positivity
        rw [this, mul_comm ((9 : ℝ) ^ (K - kn n)), inv_mul_cancel_left₀ h9pos]
      refine le_trans h2 (Finset.sum_le_sum fun n hn => ?_)
      have hna : n ∈ active := (Finset.mem_filter.mp hn).2
      rcases Classical.choose_spec (hpick n hna) with ⟨hrpos, hrle, -, -⟩
      have hrpos' : 0 < rn n := by simpa [rn, hna] using hrpos
      have hrle' : rn n ≤ 1 / 2 := by simpa [rn, hna] using hrle
      have hexp : Real.exp (-(kn n : ℝ)) ≤ rn n := by
        rw [← Real.exp_log hrpos']
        apply Real.exp_le_exp.mpr
        have := Nat.le_ceil (-Real.log (rn n))
        dsimp [kn]; linarith
      calc ((9 : ℝ) ^ kn n)⁻¹ = Real.exp (-(kn n : ℝ) * Real.log 9) := by
            rw [← Real.exp_log (show (0 : ℝ) < ((9 : ℝ) ^ kn n)⁻¹ by positivity),
              Real.log_inv, Real.log_pow]; ring_nf
        _ = (Real.exp (-(kn n : ℝ))) ^ Real.log 9 := by
            rw [← Real.exp_mul]
        _ ≤ rn n ^ Real.log 9 :=
            Real.rpow_le_rpow (Real.exp_pos _).le hexp (Real.log_pos (by norm_num)).le
        _ ≤ rn n ^ s :=
            Real.rpow_le_rpow_of_exponent_ge hrpos' (by linarith) hlt.le
    have hupper : (∑ n ∈ F', rn n ^ s) < 1 := by
      have hle1 : (∑ n ∈ F', rn n ^ s) ≤
          (∑ n ∈ F', (c n).toReal) + ∑ n ∈ F', η / 2 ^ (n + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n hn => ?_
        have hna : n ∈ active := (Finset.mem_filter.mp hn).2
        simpa [rn, hna] using (Classical.choose_spec (hpick n hna)).2.2.2
      have hle2 : (∑ n ∈ F', (c n).toReal) ≤ (∑' n, c n).toReal := by
        have hfin : ∀ n ∈ F', c n ≠ ⊤ := fun n _ =>
          ne_top_of_le_ne_top hsum_top (ENNReal.le_tsum n)
        rw [← ENNReal.toReal_sum hfin]
        exact ENNReal.toReal_mono hsum_top (ENNReal.sum_le_tsum F')
      have hle3 : (∑ n ∈ F', η / 2 ^ (n + 1)) ≤ η := by
        have hgs : HasSum (fun n : ℕ => η * (1 / 2 : ℝ) ^ (n + 1)) η := by
          have : (fun n : ℕ => η * (1 / 2 : ℝ) ^ (n + 1)) =
              fun n : ℕ => (η * (1 / 2)) * (1 / 2 : ℝ) ^ n := by
            ext n; rw [pow_succ']; ring
          rw [this]
          have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (η * (1 / 2))
          have heq_η : η * (1 / 2) * (1 - 1 / 2)⁻¹ = η := by ring
          rwa [heq_η] at hg
        have heq : ∀ n : ℕ, η / 2 ^ (n + 1) = η * (1 / 2 : ℝ) ^ (n + 1) := fun n => by
          rw [one_div, inv_pow, div_eq_mul_inv]
        simp_rw [heq]
        exact hgs.summable.sum_le_tsum F' (fun _ _ => by positivity) |>.trans hgs.tsum_eq.le
      dsimp [η] at hle3
      linarith
    linarith

end MO287147

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287147.main) := by
  intro h
  have heq := h MO287147.X MO287147.baseO MO287147.deckGroup
    (MO287147.isCATMinusOne_treeAt _)
    MO287147.isDiscrete_deckGroup
    MO287147.isDivergenceType_deckGroup
  have hle : ENNReal.ofReal (Real.log 9) ≤ ENNReal.ofReal (Real.log 8) :=
    MO287147.log9_le_hausdorffDim_limitSet.trans
      (heq.symm.le.trans MO287147.hausdorffDim_radial_le_log8)
  have hlt : ENNReal.ofReal (Real.log 8) < ENNReal.ofReal (Real.log 9) :=
    (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num))).mpr
      (Real.log_lt_log (by norm_num) (by norm_num))
  exact not_le_of_gt hlt hle
