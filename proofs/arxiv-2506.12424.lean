import OMAStatements.S_arxiv_2506_12424
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-
Fractionally tree-independence-number-fragile classes have bounded independence degeneracy
(Conjecture 1.4 of arXiv:2506.12424).

The argument.
Let `k = f(6)` be the bound on the tree-independence number for the parameter `r = 6` of the
fragility, and `K = 2k(2k+3)`. Claim: for every graph `G` of the class and every nonempty set `S₀`
of vertices some `v` in `S₀` has no independent set of more than `K` neighbours in `S₀`.

1. Suppose that every `v` in `S₀` has an independent set `A v` of more than `K` neighbours inside
   `S₀`. Let `X` be a MAXIMUM independent subset of `S₀`.
2. Averaging over the cover: every vertex is missed by at most a sixth of its members, so for every
   `v` in `X` at most `1/6 + 1/3 = 1/2` of the members miss `v` or miss more than half of `A v`
   (Markov). Hence one member `S` of the cover contains a set `X₂` of at least `|X|/2` vertices
   of `X` and at least half of `A v` for every `v` in `X₂` (`choose_cover`).
3. `G[S]` has a tree decomposition with bags of independence number at most `k`. Root the tree.
   Every vertex `v` of `S` occupies a subtree `B v`, with a top node `top v`. Two subtrees that meet
   contain the top of one another (`Sub.meet`). Choosing greedily a vertex with the deepest
   top, one finds in every set `Y` of vertices a subset `Z` with pairwise disjoint subtrees such that
   every subtree of `Y` contains the top of some `z` in `Z` (`Sub.greedy`). If `Y` is
   independent, every bag contains at most `k` vertices of `Y`, so `|Y| <= k |Z|`. In this way `X₂` is
   thinned to `X'` with `|X₂| <= k |X'|`, and `A v ∩ S` to `J v` with `|J v| >= 2k+3`, all with pairwise
   disjoint subtrees.
4. Let `Z` be the greedy set of the union `Y` of the sets `J v`, `v` in `X'`. Then
   `(2k+3) |X'| <= |Z| + 2 |X'|` (`Sub.count`): for `v` in `X'` all `u` in `J v`, with at most one
   exception, satisfy `top u ∈ B v` (otherwise `top v ∈ B u`). For such a pair `(v, u)` choose `z` in `Z`
   with `top z ∈ B u`; then `top v <= top u <= top z` in the order of the rooted tree. If no other
   `x` in `X'` satisfies `top v <= top x <= top z`, charge the pair to `z`; otherwise charge it to the
   highest such `x`. Since the subtrees of `X'` are disjoint, `v` is determined by `z`, respectively by `x`
   (it is the nearest element of `X'` above). In the first case `u` is determined because the
   subtrees of `J v` are disjoint and contain `top z`. In the second case `top x` is not between
   `top v` and `top u` (else `top x ∈ B v`), so it is between `top u` and `top z` and `top x ∈ B u`; again
   `u` is determined. So at most `|Z| + |X'|` pairs are charged.
5. `Z` is an independent subset of `S₀` (adjacent vertices share a bag), so `|Z| <= |X|` by the choice of
   `X`. Hence `(2k+3) |X'| <= |X| + 2 |X'| <= 2 |X₂| + 2 |X'| <= (2k+2) |X'|`, so `X'` is empty, hence
   `X₂` and `X` are empty, a contradiction.

References.
* C. Dallard, M. Milanič, A. Munaro, S. Yang, Layered tree-independence number and clique-based
  separators, arXiv:2506.12424 (the source of the conjecture; the paper proves the relaxation that such
  classes are polynomially (degeneracy, clique number)-bounded, and the conjecture for bounded layered
  tree-independence number).
* The notions: tree-independence number (Dallard, Milanič, Štorgel), fractional
  tree-independence-number-fragility (Galby, Munaro, Yang), independence degeneracy.

Credit: the Lean proof is by yohann-bearzi (Claude Opus 5.5 in Claude Code).
-/

namespace R4.frag


/-! Rooted trees: the path to the root, ancestors and depth. -/
section tree
variable {V : Type} {T : SimpleGraph V} (hT : T.IsTree) (r : V)

/-- The path from a node to the root. -/
noncomputable def pth (t : V) : T.Walk t r := (hT.existsUnique_path t r).choose

theorem pth_isPath (t : V) : (pth hT r t).IsPath := (hT.existsUnique_path t r).choose_spec.1

theorem pth_unique (t : V) (p : T.Walk t r) (hp : p.IsPath) : p = pth hT r t :=
  (hT.existsUnique_path t r).choose_spec.2 p hp

/-- `a` lies on the path from `t` to the root. -/
def anc (a t : V) : Prop := a ∈ (pth hT r t).support

/-- The length of the path to the root. -/
noncomputable def dep (t : V) : ℕ := (pth hT r t).length

theorem anc_refl (t : V) : anc hT r t t := by
  unfold anc; exact SimpleGraph.Walk.start_mem_support _

theorem dep_lt {a t : V} (h : anc hT r a t) (hne : a ≠ t) : dep hT r a < dep hT r t := by
  classical
  have h1 : (pth hT r t).dropUntil a h = pth hT r a :=
    pth_unique hT r a _ ((pth_isPath hT r t).dropUntil h)
  have h2 := congrArg SimpleGraph.Walk.length ((pth hT r t).take_spec h)
  rw [SimpleGraph.Walk.length_append, h1] at h2
  have h3 : 0 < ((pth hT r t).takeUntil a h).length := by
    rcases Nat.eq_zero_or_pos ((pth hT r t).takeUntil a h).length with h0 | h0
    · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm hne
    · exact h0
  unfold dep; omega

theorem anc_trans {a b c : V} (h1 : anc hT r a b) (h2 : anc hT r b c) : anc hT r a c := by
  classical
  have h3 : (pth hT r c).dropUntil b h2 = pth hT r b :=
    pth_unique hT r b _ ((pth_isPath hT r c).dropUntil h2)
  unfold anc at h1 ⊢
  rw [← h3] at h1
  exact (pth hT r c).support_dropUntil_subset_support h2 h1

theorem pth_step {x y : V} (h : T.Adj x y) :
    (pth hT r x = SimpleGraph.Walk.cons h (pth hT r y)) ∨
      (pth hT r y = SimpleGraph.Walk.cons h.symm (pth hT r x)) := by
  by_cases hx : x ∈ (pth hT r y).support
  · right
    have hy : y ∉ (pth hT r x).support := by
      intro hy
      have h1 := dep_lt hT r (a := x) (t := y) hx h.ne
      have h2 := dep_lt hT r (a := y) (t := x) hy h.ne.symm
      omega
    refine (pth_unique hT r y _ ?_).symm
    rw [SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨pth_isPath hT r x, hy⟩
  · left
    refine (pth_unique hT r x _ ?_).symm
    rw [SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨pth_isPath hT r y, hx⟩

theorem anc_step {x y : V} (h : T.Adj x y) :
    (∀ a, anc hT r a x ↔ a = x ∨ anc hT r a y) ∨ (∀ a, anc hT r a y ↔ a = y ∨ anc hT r a x) := by
  rcases pth_step hT r h with h1 | h1
  · left; intro a; unfold anc; rw [h1, SimpleGraph.Walk.support_cons, List.mem_cons]
  · right; intro a; unfold anc; rw [h1, SimpleGraph.Walk.support_cons, List.mem_cons]

theorem anc_total {c : V} : ∀ {a b : V}, anc hT r a c → anc hT r b c →
    anc hT r a b ∨ anc hT r b a := by
  have key : ∀ (c : V) (p : T.Walk c r), p.IsPath → ∀ a b : V, a ∈ p.support → b ∈ p.support →
      anc hT r a b ∨ anc hT r b a := by
    intro c p
    induction p with
    | nil =>
      intro _ a b ha hb
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha hb
      subst ha; subst hb; exact Or.inl (anc_refl hT _ _)
    | cons h q ih =>
      intro hp a b ha hb
      have hp0 := hp
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha hb
      have hq := pth_unique hT _ _ _ hp0
      rcases ha with ha | ha
      · rcases hb with hb | hb
        · subst ha; subst hb; exact Or.inl (anc_refl hT _ _)
        · right; subst ha; unfold anc; rw [← hq, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ hb
      · rcases hb with hb | hb
        · left; subst hb; unfold anc; rw [← hq, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ ha
        · exact ih hp.1 a b ha hb
  intro a b ha hb
  exact key c (pth hT r c) (pth_isPath hT r c) a b ha hb

/-- A connected set that contains a descendant of `x` and a non-descendant of `x` contains `x`
and the parent of `x`. -/
theorem exit_lemma {A : Set V} (hA : (T.induce A).Preconnected) {s t x : V} (hs : s ∈ A)
    (ht : t ∈ A) (h1 : anc hT r x t) (h2 : ¬ anc hT r x s) :
    x ∈ A ∧ ∃ y ∈ A, anc hT r y x ∧ y ≠ x := by
  obtain ⟨w⟩ := hA ⟨t, ht⟩ ⟨s, hs⟩
  have key : ∀ (a b : A) (w : (T.induce A).Walk a b), anc hT r x a.1 → ¬ anc hT r x b.1 →
      x ∈ A ∧ ∃ y ∈ A, anc hT r y x ∧ y ≠ x := by
    intro a b w
    induction w with
    | nil => intro h1 h2; exact absurd h1 h2
    | @cons a c b h q ih =>
      intro h1 h2
      have hadj : T.Adj a.1 c.1 := h
      by_cases hc : anc hT r x c.1
      · exact ih hc h2
      · rcases anc_step hT r hadj with hs | hs
        · have hxa : x = a.1 := by
            rcases (hs x).1 h1 with h | h
            · exact h
            · exact absurd h hc
          subst hxa
          refine ⟨a.2, c.1, c.2, (hs c.1).2 (Or.inr (anc_refl hT r _)), hadj.ne.symm⟩
        · exact absurd ((hs x).2 (Or.inr h1)) hc
  exact key _ _ w h1 h2

/-- Every nonempty connected set has a top node. -/
theorem exists_top [Finite V] {A : Set V} (hA : (T.induce A).Preconnected) (hne : A.Nonempty) :
    ∃ τ ∈ A, (∀ t ∈ A, anc hT r τ t) ∧
      ∀ t ∈ A, ∀ x, anc hT r τ x → anc hT r x t → x ∈ A := by
  obtain ⟨τ, hτ, hmin⟩ := (Set.toFinite A).exists_minimalFor (dep hT r) A hne
  have h1 : ∀ t ∈ A, anc hT r τ t := by
    intro t ht
    by_contra hcon
    obtain ⟨_, y, hy, hyx, hne'⟩ := exit_lemma hT r hA ht hτ (anc_refl hT r τ) hcon
    have h3 := dep_lt hT r hyx hne'
    have h4 := hmin hy h3.le
    omega
  refine ⟨τ, hτ, h1, ?_⟩
  intro t ht x hx hxt
  by_cases hxe : x = τ
  · rw [hxe]; exact hτ
  · refine (exit_lemma hT r hA hτ ht hxt ?_).1
    intro hcon
    have h3 := dep_lt hT r hx (Ne.symm hxe)
    have h4 := dep_lt hT r hcon hxe
    omega

end tree



/-- Subtrees of a rooted forest, described by the ancestor relation and the top nodes. -/
structure Sub {N V : Type} (le : N → N → Prop) (dep : N → ℕ) (S : Set V) (B : V → Set N)
    (top : V → N) : Prop where
  trans : ∀ a b c, le a b → le b c → le a c
  dep_lt : ∀ a b, le a b → a = b ∨ dep a < dep b
  total : ∀ a b c, le a c → le b c → le a b ∨ le b a
  top_mem : ∀ v ∈ S, top v ∈ B v
  top_le : ∀ v ∈ S, ∀ t ∈ B v, le (top v) t
  conv : ∀ v ∈ S, ∀ t ∈ B v, ∀ x, le (top v) x → le x t → x ∈ B v

section
variable {N V : Type} {le : N → N → Prop} {dep : N → ℕ} {S : Set V} {B : V → Set N} {top : V → N}

theorem Sub.meet (h : Sub le dep S B top) {u w : V} (hu : u ∈ S) (hw : w ∈ S) {t : N}
    (h1 : t ∈ B u) (h2 : t ∈ B w) : top u ∈ B w ∨ top w ∈ B u := by
  rcases h.total _ _ _ (h.top_le u hu t h1) (h.top_le w hw t h2) with h3 | h3
  · right; exact h.conv u hu t h1 _ h3 (h.top_le w hw t h2)
  · left; exact h.conv w hw t h2 _ h3 (h.top_le u hu t h1)

/-- Greedy choice of pairwise disjoint subtrees whose tops hit all subtrees of the family. -/
theorem Sub.greedy [DecidableEq V] (h : Sub le dep S B top) : ∀ (c : ℕ) (Y : Finset V),
    Y.card ≤ c → (∀ y ∈ Y, y ∈ S) →
    ∃ Z ⊆ Y, (∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint (B z) (B z')) ∧
      ∀ u ∈ Y, ∃ z ∈ Z, top z ∈ B u := by
  classical
  intro c
  induction c with
  | zero =>
    intro Y hY _
    have : Y = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hY)
    subst this
    exact ⟨∅, subset_rfl, by simp, by simp⟩
  | succ c ih =>
    intro Y hY hS
    rcases Y.eq_empty_or_nonempty with hemp | hne
    · subst hemp; exact ⟨∅, subset_rfl, by simp, by simp⟩
    · obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image Y (fun v => dep (top v)) hne
      let Y' := Y.filter (fun u => top z ∉ B u)
      have hzY' : z ∉ Y' := by
        intro hc
        exact (Finset.mem_filter.1 hc).2 (h.top_mem z (hS z hz))
      have hsub : Y' ⊆ Y := Finset.filter_subset _ _
      have hcard : Y'.card ≤ c := by
        have : Y'.card < Y.card := Finset.card_lt_card ⟨hsub, fun hc => hzY' (hc hz)⟩
        omega
      obtain ⟨Z, hZ, hdis, hcov⟩ := ih Y' hcard (fun y hy => hS y (hsub hy))
      have hzz : ∀ z' ∈ Z, Disjoint (B z) (B z') := by
        intro z' hz'
        rw [Set.disjoint_left]
        intro t ht ht'
        have hz'Y' := Finset.mem_filter.1 (hZ hz')
        rcases h.meet (hS z hz) (hS z' hz'Y'.1) ht ht' with h1 | h1
        · exact hz'Y'.2 h1
        · have h2 := h.top_le z (hS z hz) _ h1
          rcases h.dep_lt _ _ h2 with h3 | h3
          · apply hz'Y'.2; rw [h3]; exact h.top_mem z' (hS z' hz'Y'.1)
          · have h4 := hmax z' hz'Y'.1
            omega
      refine ⟨insert z Z, ?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact hz
        · exact hsub (hZ hy)
      · intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with ha1 | ha1
        · rcases Finset.mem_insert.1 hb with hb1 | hb1
          · exact absurd (ha1.trans hb1.symm) hab
          · rw [ha1]; exact hzz b hb1
        · rcases Finset.mem_insert.1 hb with hb1 | hb1
          · rw [hb1]; exact (hzz a ha1).symm
          · exact hdis a ha1 b hb1 hab
      · intro u hu
        by_cases hzu : top z ∈ B u
        · exact ⟨z, Finset.mem_insert_self _ _, hzu⟩
        · obtain ⟨z', hz', h1⟩ := hcov u (Finset.mem_filter.2 ⟨hu, hzu⟩)
          exact ⟨z', Finset.mem_insert_of_mem hz', h1⟩

/-- The counting lemma: pairwise disjoint subtrees, each of which meets `l` pairwise disjoint
subtrees of a family that is pierced by the tops of `Z`. -/
theorem Sub.count [DecidableEq V] (h : Sub le dep S B top) (X Z : Finset V) (J : V → Finset V)
    (l : ℕ) (hXS : ∀ v ∈ X, v ∈ S) (hJS : ∀ v ∈ X, ∀ u ∈ J v, u ∈ S)
    (hX : ∀ v ∈ X, ∀ w ∈ X, v ≠ w → Disjoint (B v) (B w))
    (hJ : ∀ v ∈ X, ∀ u ∈ J v, ∀ w ∈ J v, u ≠ w → Disjoint (B u) (B w))
    (hm : ∀ v ∈ X, ∀ u ∈ J v, (B u ∩ B v).Nonempty)
    (hl : ∀ v ∈ X, l ≤ (J v).card)
    (hZ : ∀ v ∈ X, ∀ u ∈ J v, ∃ z ∈ Z, top z ∈ B u) :
    X.card * l ≤ Z.card + 2 * X.card := by
  classical
  -- the good pairs
  let Cl : Finset (Σ _ : V, V) := X.sigma (fun v => (J v).filter (fun u => top u ∈ B v))
  have hClcard : X.card * l ≤ Cl.card + X.card := by
    have h1 : ∀ v ∈ X, l ≤ ((J v).filter (fun u => top u ∈ B v)).card + 1 := by
      intro v hv
      have h2 : ((J v).filter (fun u => ¬ top u ∈ B v)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro u hu w hw
        rw [Finset.mem_filter] at hu hw
        by_contra hne
        have hdis := hJ v hv u hu.1 w hw.1 hne
        have key : ∀ a ∈ J v, top a ∉ B v → top v ∈ B a := by
          intro a ha hna
          obtain ⟨t, ht1, ht2⟩ := hm v hv a ha
          rcases h.meet (hJS v hv a ha) (hXS v hv) ht1 ht2 with h3 | h3
          · exact absurd h3 hna
          · exact h3
        exact Set.disjoint_left.1 hdis (key u hu.1 hu.2) (key w hw.1 hw.2)
      have h3 := Finset.card_filter_add_card_filter_not (s := J v) (fun u => top u ∈ B v)
      have h4 := hl v hv
      omega
    have h5 : Cl.card = ∑ v ∈ X, ((J v).filter (fun u => top u ∈ B v)).card := Finset.card_sigma _ _
    rw [h5]
    calc X.card * l = ∑ _v ∈ X, l := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ X, (((J v).filter (fun u => top u ∈ B v)).card + 1) := Finset.sum_le_sum h1
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  -- the piercing function
  have hzex : ∀ p : Σ _ : V, V, ∃ z, p ∈ Cl → z ∈ Z ∧ top z ∈ B p.2 := by
    intro p
    by_cases hp : p ∈ Cl
    · have hp' := Finset.mem_sigma.1 hp
      obtain ⟨z, hz, hzt⟩ := hZ p.1 hp'.1 p.2 (Finset.mem_filter.1 hp'.2).1
      exact ⟨z, fun _ => ⟨hz, hzt⟩⟩
    · exact ⟨p.1, fun hc => absurd hc hp⟩
  choose z hz using hzex
  let Bel : (Σ _ : V, V) → Finset V := fun p =>
    X.filter (fun x => x ≠ p.1 ∧ le (top x) (top (z p)) ∧ le (top p.1) (top x))
  have hxex : ∀ p : Σ _ : V, V, ∃ x, (Bel p).Nonempty →
      x ∈ Bel p ∧ ∀ y ∈ Bel p, dep (top x) ≤ dep (top y) := by
    intro p
    by_cases hp : (Bel p).Nonempty
    · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (Bel p) (fun x => dep (top x)) hp
      exact ⟨x, fun _ => ⟨hx, hmin⟩⟩
    · exact ⟨p.1, fun hc => absurd hc hp⟩
  choose x hx using hxex
  let Φ : (Σ _ : V, V) → V ⊕ V := fun p => if (Bel p).Nonempty then Sum.inr (x p) else Sum.inl (z p)
  -- elementary facts about a good pair
  have fact : ∀ p ∈ Cl, p.1 ∈ X ∧ p.2 ∈ J p.1 ∧ top p.2 ∈ B p.1 ∧ le (top p.1) (top p.2) ∧
      z p ∈ Z ∧ top (z p) ∈ B p.2 ∧ le (top p.2) (top (z p)) ∧ le (top p.1) (top (z p)) := by
    intro p hp
    have hp' := Finset.mem_sigma.1 hp
    have hp2 := Finset.mem_filter.1 hp'.2
    have hzp := hz p hp
    have h1 := h.top_le p.1 (hXS _ hp'.1) _ hp2.2
    have h2 := h.top_le p.2 (hJS _ hp'.1 _ hp2.1) _ hzp.2
    exact ⟨hp'.1, hp2.1, hp2.2, h1, hzp.1, hzp.2, h2, h.trans _ _ _ h1 h2⟩
  have hmaps : ∀ p ∈ Cl, Φ p ∈ Z.disjSum X := by
    intro p hp
    by_cases hb : (Bel p).Nonempty
    · have : Φ p = Sum.inr (x p) := if_pos hb
      rw [this, Finset.inr_mem_disjSum]
      exact (Finset.mem_filter.1 (hx p hb).1).1
    · have : Φ p = Sum.inl (z p) := if_neg hb
      rw [this, Finset.inl_mem_disjSum]
      exact (fact p hp).2.2.2.2.1
  -- in the first case the pair is determined by `z p`
  have inj1 : ∀ p ∈ Cl, ∀ q ∈ Cl, ¬ (Bel p).Nonempty → z p = z q →
      le (top p.1) (top q.1) → p.1 = q.1 := by
    intro p hp q hq hb hzz hle
    by_contra hne
    apply hb
    refine ⟨q.1, Finset.mem_filter.2 ⟨(fact q hq).1, Ne.symm hne, ?_, hle⟩⟩
    rw [hzz]; exact (fact q hq).2.2.2.2.2.2.2
  have inj2 : ∀ p ∈ Cl, ∀ q ∈ Cl, (Bel p).Nonempty → (Bel q).Nonempty → x p = x q →
      le (top p.1) (top q.1) → p.1 = q.1 := by
    intro p hp q hq hbp hbq hxx hle
    by_contra hne
    have h1 := hx p hbp
    have h2 := Finset.mem_filter.1 (hx q hbq).1
    rw [← hxx] at h2
    have h1' := Finset.mem_filter.1 h1.1
    have hmem : q.1 ∈ Bel p := Finset.mem_filter.2
      ⟨(fact q hq).1, Ne.symm hne, h.trans _ _ _ h2.2.2.2 h1'.2.2.1, hle⟩
    have h3 := h1.2 q.1 hmem
    rcases h.dep_lt _ _ h2.2.2.2 with h4 | h4
    · have h5 := hX q.1 (fact q hq).1 (x p) h2.1 (Ne.symm h2.2.1)
      exact Set.disjoint_left.1 h5 (h.top_mem _ (hXS _ (fact q hq).1))
        (by rw [h4]; exact h.top_mem _ (hXS _ h2.1))
    · omega
  -- the second component
  have topx : ∀ p ∈ Cl, (Bel p).Nonempty → top (x p) ∈ B p.2 := by
    intro p hp hb
    have hxp := Finset.mem_filter.1 (hx p hb).1
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fact p hp
    rcases h.total _ _ _ hxp.2.2.1 f7 with h1 | h1
    · exfalso
      have h2 := h.conv p.1 (hXS _ f1) _ f3 _ hxp.2.2.2 h1
      exact Set.disjoint_left.1 (hX p.1 f1 (x p) hxp.1 (Ne.symm hxp.2.1)) h2
        (h.top_mem _ (hXS _ hxp.1))
    · exact h.conv p.2 (hJS _ f1 _ f2) _ f6 _ h1 hxp.2.2.1
  have hinj : Set.InjOn Φ (Cl : Set (Σ _ : V, V)) := by
    intro p hp q hq hpq
    have hp : p ∈ Cl := hp
    have hq : q ∈ Cl := hq
    have key : p.1 = q.1 → p.2 = q.2 → p = q := by
      intro h1 h2
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      simp only at h1 h2
      subst h1; subst h2; rfl
    by_cases hbp : (Bel p).Nonempty
    · by_cases hbq : (Bel q).Nonempty
      · have e1 : Φ p = Sum.inr (x p) := if_pos hbp
        have e2 : Φ q = Sum.inr (x q) := if_pos hbq
        rw [e1, e2] at hpq
        have hxx : x p = x q := Sum.inr.inj hpq
        have hp1 := Finset.mem_filter.1 (hx p hbp).1
        have hq1 := Finset.mem_filter.1 (hx q hbq).1
        rw [← hxx] at hq1
        have h1 : p.1 = q.1 := by
          rcases h.total _ _ _ hp1.2.2.2 hq1.2.2.2 with h3 | h3
          · exact inj2 p hp q hq hbp hbq hxx h3
          · exact (inj2 q hq p hp hbq hbp hxx.symm h3).symm
        refine key h1 ?_
        by_contra hne
        have hq2 : q.2 ∈ J p.1 := by rw [h1]; exact (fact q hq).2.1
        have hdis := hJ p.1 (fact p hp).1 p.2 (fact p hp).2.1 q.2 hq2 hne
        have t1 := topx p hp hbp
        have t2 := topx q hq hbq
        rw [← hxx] at t2
        exact Set.disjoint_left.1 hdis t1 t2
      · have e1 : Φ p = Sum.inr (x p) := if_pos hbp
        have e2 : Φ q = Sum.inl (z q) := if_neg hbq
        rw [e1, e2] at hpq; exact absurd hpq (by simp)
    · by_cases hbq : (Bel q).Nonempty
      · have e1 : Φ p = Sum.inl (z p) := if_neg hbp
        have e2 : Φ q = Sum.inr (x q) := if_pos hbq
        rw [e1, e2] at hpq; exact absurd hpq (by simp)
      · have e1 : Φ p = Sum.inl (z p) := if_neg hbp
        have e2 : Φ q = Sum.inl (z q) := if_neg hbq
        rw [e1, e2] at hpq
        have hzz : z p = z q := Sum.inl.inj hpq
        have f1 := (fact p hp).2.2.2.2.2.2.2
        have f2 := (fact q hq).2.2.2.2.2.2.2
        rw [← hzz] at f2
        have h1 : p.1 = q.1 := by
          rcases h.total _ _ _ f1 f2 with h3 | h3
          · exact inj1 p hp q hq hbp hzz h3
          · exact (inj1 q hq p hp hbq hzz.symm h3).symm
        refine key h1 ?_
        by_contra hne
        have hq2 : q.2 ∈ J p.1 := by rw [h1]; exact (fact q hq).2.1
        have hdis := hJ p.1 (fact p hp).1 p.2 (fact p hp).2.1 q.2 hq2 hne
        have t1 := (fact p hp).2.2.2.2.2.1
        have t2 := (fact q hq).2.2.2.2.2.1
        rw [← hzz] at t2
        exact Set.disjoint_left.1 hdis t1 t2
  have hcard := Finset.card_le_card_of_injOn Φ hmaps hinj
  rw [Finset.card_disjSum] at hcard
  omega

end

open OMA.S_arxiv_2506_12424 in
/-- The ancestor structure of a tree decomposition. -/
theorem exists_sub {n m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree) (S : Set (Fin n))
    (bag : Fin m → Set (Fin n)) (hcov : ∀ v ∈ S, ∃ t, v ∈ bag t)
    (hconn : ∀ v ∈ S, (T.induce {t | v ∈ bag t}).Preconnected) :
    ∃ (le : Fin m → Fin m → Prop) (dp : Fin m → ℕ) (top : Fin n → Fin m),
      Sub le dp S (fun v => {t | v ∈ bag t}) top := by
  classical
  obtain ⟨r⟩ := hT.1.nonempty
  have h : ∀ v : Fin n, ∃ τ : Fin m, v ∈ S → τ ∈ {t | v ∈ bag t} ∧
      (∀ t ∈ {t | v ∈ bag t}, anc hT r τ t) ∧
      ∀ t ∈ {t | v ∈ bag t}, ∀ x, anc hT r τ x → anc hT r x t → x ∈ {t | v ∈ bag t} := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨τ, h1, h2, h3⟩ := exists_top hT r (hconn v hv) (hcov v hv)
      exact ⟨τ, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨r, fun hc => absurd hc hv⟩
  choose top htop using h
  refine ⟨anc hT r, dep hT r, top, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c hab hbc; exact anc_trans hT r hab hbc
  · intro a b hab
    by_cases hne : a = b
    · exact Or.inl hne
    · exact Or.inr (dep_lt hT r hab hne)
  · intro a b c hac hbc; exact anc_total hT r hac hbc
  · intro v hv; exact (htop v hv).1
  · intro v hv; exact (htop v hv).2.1
  · intro v hv; exact (htop v hv).2.2

/-- Weighted choice of one member of the cover. -/
theorem choose_cover {n M : ℕ} (hM : 0 < M) (cover : Fin M → Set (Fin n)) [∀ i, DecidablePred (· ∈ cover i)]
    (hcov : ∀ v : Fin n, 5 * M ≤ 6 * {i : Fin M | v ∈ cover i}.ncard)
    (X : Finset (Fin n)) (A : Fin n → Finset (Fin n)) (hA : ∀ v ∈ X, 0 < (A v).card) :
    ∃ i : Fin M, X.card ≤ 2 * (X.filter (fun v => v ∈ cover i ∧
      2 * ((A v).filter (fun u => u ∉ cover i)).card ≤ (A v).card)).card := by
  classical
  -- every vertex is missed by at most a sixth of the cover
  have hmiss : ∀ v : Fin n, 6 * ((Finset.univ : Finset (Fin M)).filter (fun i => v ∉ cover i)).card ≤ M := by
    intro v
    have h1 := hcov v
    have h2 : {i : Fin M | v ∈ cover i}.ncard =
        ((Finset.univ : Finset (Fin M)).filter (fun i => v ∈ cover i)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext i; simp
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (fun i => v ∈ cover i)
    rw [Finset.card_univ, Fintype.card_fin] at h3
    rw [h2] at h1
    omega
  have hgood : ∀ v ∈ X, M ≤ 2 * ((Finset.univ : Finset (Fin M)).filter (fun i => v ∈ cover i ∧
      2 * ((A v).filter (fun u => u ∉ cover i)).card ≤ (A v).card)).card := by
    intro v hv
    set bad := (Finset.univ : Finset (Fin M)).filter
      (fun i => (A v).card < 2 * ((A v).filter (fun u => u ∉ cover i)).card) with hbad
    have h1 : 3 * bad.card ≤ M := by
      have h2 : bad.card * (A v).card ≤
          ∑ i : Fin M, 2 * ((A v).filter (fun u => u ∉ cover i)).card := by
        calc bad.card * (A v).card = ∑ _i ∈ bad, (A v).card := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i ∈ bad, 2 * ((A v).filter (fun u => u ∉ cover i)).card :=
              Finset.sum_le_sum (fun i hi => (Finset.mem_filter.1 hi).2.le)
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h3 : ∑ i : Fin M, ((A v).filter (fun u => u ∉ cover i)).card =
          ∑ u ∈ A v, ((Finset.univ : Finset (Fin M)).filter (fun i => u ∉ cover i)).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
      rw [← Finset.mul_sum, h3] at h2
      have h4 : 6 * ∑ u ∈ A v, ((Finset.univ : Finset (Fin M)).filter (fun i => u ∉ cover i)).card
          ≤ (A v).card * M := by
        rw [Finset.mul_sum]
        calc _ ≤ ∑ _u ∈ A v, M := Finset.sum_le_sum (fun u _ => hmiss u)
          _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      have h5 := hA v hv
      have h6 : 3 * bad.card * (A v).card ≤ M * (A v).card := by nlinarith
      exact Nat.le_of_mul_le_mul_right h6 h5
    have h7 := hmiss v
    set good := (Finset.univ : Finset (Fin M)).filter (fun i => v ∈ cover i ∧
      2 * ((A v).filter (fun u => u ∉ cover i)).card ≤ (A v).card) with hgooddef
    have h8 : (Finset.univ : Finset (Fin M)) ⊆
        good ∪ (bad ∪ (Finset.univ : Finset (Fin M)).filter (fun i => v ∉ cover i)) := by
      intro i _
      rw [Finset.mem_union, Finset.mem_union]
      by_cases h9 : v ∈ cover i
      · by_cases h10 : 2 * ((A v).filter (fun u => u ∉ cover i)).card ≤ (A v).card
        · left; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h9, h10⟩
        · right; left; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 h10⟩
      · right; right; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h9⟩
    have h11 := Finset.card_le_card h8
    have h12 := Finset.card_union_le good (bad ∪ (Finset.univ : Finset (Fin M)).filter (fun i => v ∉ cover i))
    have h13 := Finset.card_union_le bad ((Finset.univ : Finset (Fin M)).filter (fun i => v ∉ cover i))
    rw [Finset.card_univ, Fintype.card_fin] at h11
    omega
  by_contra hcon
  push Not at hcon
  have hsum : 2 * ∑ i : Fin M, (X.filter (fun v => v ∈ cover i ∧
      2 * ((A v).filter (fun u => u ∉ cover i)).card ≤ (A v).card)).card < M * X.card := by
    rw [Finset.mul_sum]
    calc _ < ∑ _i : Fin M, X.card := by
          apply Finset.sum_lt_sum_of_nonempty
          · exact ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          · intro i _; exact hcon i
      _ = M * X.card := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have hswap : ∑ i : Fin M, (X.filter (fun v => v ∈ cover i ∧
      2 * ((A v).filter (fun u => u ∉ cover i)).card ≤ (A v).card)).card =
      ∑ v ∈ X, ((Finset.univ : Finset (Fin M)).filter (fun i => v ∈ cover i ∧
        2 * ((A v).filter (fun u => u ∉ cover i)).card ≤ (A v).card)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, Finset.mul_sum] at hsum
  have : M * X.card ≤ ∑ v ∈ X, 2 * ((Finset.univ : Finset (Fin M)).filter (fun i => v ∈ cover i ∧
        2 * ((A v).filter (fun u => u ∉ cover i)).card ≤ (A v).card)).card := by
    calc M * X.card = ∑ _v ∈ X, M := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hgood
  omega

open OMA.S_arxiv_2506_12424 in
/-- The quantitative form: the case r = 6 of the fragility already bounds the degeneracy. -/
theorem core {n : ℕ} (G : SimpleGraph (Fin n)) (k M : ℕ) (hM : 0 < M)
    (cover : Fin M → Set (Fin n))
    (hcov : ∀ v : Fin n, 5 * M ≤ 6 * {i : Fin M | v ∈ cover i}.ncard)
    (htree : ∀ i, TreeIndependenceAtMost G (cover i) k) :
    IndependenceDegeneracyAtMost G (2 * k * (2 * k + 3)) := by
  classical
  intro S₀ hS₀
  by_contra hcon
  push Not at hcon
  -- a large independent set of neighbours for every vertex
  have hAex : ∀ v : Fin n, ∃ A : Finset (Fin n), v ∈ S₀ → (∀ u ∈ A, u ∈ S₀ ∧ G.Adj v u) ∧
      G.IsIndepSet (A : Set (Fin n)) ∧ 2 * k * (2 * k + 3) < A.card := by
    intro v
    by_cases hv : v ∈ S₀
    · have h1 := hcon v hv
      unfold IndependenceAtMost at h1
      push Not at h1
      obtain ⟨A, hA1, hA2, hA3⟩ := h1
      refine ⟨(Set.toFinite A).toFinset, fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro u hu
        have := hA1 ((Set.Finite.mem_toFinset _).1 hu)
        exact ⟨this.1, this.2⟩
      · rw [Set.Finite.coe_toFinset]; exact hA2
      · rw [Set.ncard_eq_toFinset_card A (Set.toFinite A)] at hA3; exact hA3
    · exact ⟨∅, fun hc => absurd hc hv⟩
  choose A hA using hAex
  -- a maximum independent set
  obtain ⟨X, hXmem, hXmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun X : Finset (Fin n) => (∀ x ∈ X, x ∈ S₀) ∧ G.IsIndepSet (X : Set (Fin n))))
      (fun X : Finset (Fin n) => X.card)
    ⟨∅, by simp⟩
  rw [Finset.mem_filter] at hXmem
  obtain ⟨_, hXS, hXind⟩ := hXmem
  have hXmax' : ∀ Y : Finset (Fin n), (∀ y ∈ Y, y ∈ S₀) → G.IsIndepSet (Y : Set (Fin n)) →
      Y.card ≤ X.card := by
    intro Y h1 h2
    exact hXmax Y (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)
  have hXpos : 1 ≤ X.card := by
    obtain ⟨v, hv⟩ := hS₀
    have := hXmax' {v} (by simpa using hv) (by simp)
    simpa using this
  obtain ⟨i, hi⟩ := choose_cover hM cover hcov X A (fun v hv => by
    have := (hA v (hXS v hv)).2.2; omega)
  set X₂ := X.filter (fun v => v ∈ cover i ∧
      2 * ((A v).filter (fun u => u ∉ cover i)).card ≤ (A v).card) with hX₂
  obtain ⟨m, T, bag, hT, hbag, hbcov, hbedge, hbconn⟩ := htree i
  obtain ⟨le, dp, top, hsub⟩ := exists_sub hT (cover i) bag hbcov hbconn
  -- an independent set is covered by the bags at the tops of the greedy subfamily
  have hthin : ∀ Y : Finset (Fin n), (∀ y ∈ Y, y ∈ cover i) → G.IsIndepSet (Y : Set (Fin n)) →
      ∃ Z ⊆ Y, (∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → Disjoint {t | z ∈ bag t} {t | z' ∈ bag t}) ∧
        Y.card ≤ k * Z.card := by
    intro Y hY hind
    obtain ⟨Z, hZ, hdis, hcv⟩ := hsub.greedy Y.card Y le_rfl hY
    refine ⟨Z, hZ, hdis, ?_⟩
    have h1 : Y ⊆ Z.biUnion (fun z => Y.filter (fun u => u ∈ bag (top z))) := by
      intro u hu
      obtain ⟨z, hz, hzu⟩ := hcv u hu
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨hu, hzu⟩⟩
    calc Y.card ≤ _ := Finset.card_le_card h1
      _ ≤ ∑ z ∈ Z, (Y.filter (fun u => u ∈ bag (top z))).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Z, k := by
          apply Finset.sum_le_sum
          intro z _
          have h2 := (hbag (top z)).2 (↑(Y.filter (fun u => u ∈ bag (top z))) : Set (Fin n))
            (by intro u hu; exact (Finset.mem_filter.1 hu).2)
            (hind.mono (by intro u hu; exact (Finset.mem_filter.1 hu).1))
          rwa [Set.ncard_coe_finset] at h2
      _ = k * Z.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hX₂S : ∀ v ∈ X₂, v ∈ cover i := fun v hv => (Finset.mem_filter.1 hv).2.1
  have hX₂X : X₂ ⊆ X := Finset.filter_subset _ _
  obtain ⟨X', hX'X₂, hX'dis, hX'card⟩ := hthin X₂ hX₂S (hXind.mono (by exact_mod_cast hX₂X))
  have hJex : ∀ v : Fin n, ∃ J : Finset (Fin n), v ∈ X₂ → J ⊆ (A v).filter (fun u => u ∈ cover i) ∧
      (∀ z ∈ J, ∀ z' ∈ J, z ≠ z' → Disjoint {t | z ∈ bag t} {t | z' ∈ bag t}) ∧
      2 * k + 3 ≤ J.card := by
    intro v
    by_cases hv : v ∈ X₂
    · have hv' := Finset.mem_filter.1 hv
      have hAv := hA v (hXS v hv'.1)
      obtain ⟨J, hJ1, hJ2, hJ3⟩ := hthin ((A v).filter (fun u => u ∈ cover i))
        (fun y hy => (Finset.mem_filter.1 hy).2)
        (hAv.2.1.mono (by intro u hu; exact (Finset.mem_filter.1 hu).1))
      refine ⟨J, fun _ => ⟨hJ1, hJ2, ?_⟩⟩
      have h1 := Finset.card_filter_add_card_filter_not (s := A v) (fun u => u ∈ cover i)
      have h2 := hv'.2.2
      have h3 := hAv.2.2
      have h4 : k * (2 * k + 3) < k * J.card := by
        have : 2 * k * (2 * k + 3) = 2 * (k * (2 * k + 3)) := by ring
        omega
      exact (Nat.lt_of_mul_lt_mul_left h4).le
    · exact ⟨∅, fun hc => absurd hc hv⟩
  choose J hJ using hJex
  have hJmem : ∀ v ∈ X', ∀ u ∈ J v, u ∈ cover i ∧ u ∈ S₀ ∧ G.Adj v u := by
    intro v hv u hu
    have hv₂ := hX'X₂ hv
    have h1 := Finset.mem_filter.1 ((hJ v hv₂).1 hu)
    have h2 := (hA v (hXS v (hX₂X hv₂))).1 u h1.1
    exact ⟨h1.2, h2.1, h2.2⟩
  obtain ⟨Z, hZsub, hZdis, hZcov⟩ := hsub.greedy _ (X'.biUnion J) le_rfl (by
    intro y hy
    obtain ⟨v, hv, hy⟩ := Finset.mem_biUnion.1 hy
    exact (hJmem v hv y hy).1)
  have hcount := hsub.count X' Z J (2 * k + 3) (fun v hv => hX₂S v (hX'X₂ hv))
    (fun v hv u hu => (hJmem v hv u hu).1) hX'dis
    (fun v hv => (hJ v (hX'X₂ hv)).2.1)
    (fun v hv u hu => by
      obtain ⟨t, h1, h2⟩ := hbedge v (hX₂S v (hX'X₂ hv)) u (hJmem v hv u hu).1 (hJmem v hv u hu).2.2
      exact ⟨t, h2, h1⟩)
    (fun v hv => (hJ v (hX'X₂ hv)).2.2)
    (fun v hv u hu => hZcov u (Finset.mem_biUnion.2 ⟨v, hv, hu⟩))
  have hZX : Z.card ≤ X.card := by
    apply hXmax' Z
    · intro z hz
      obtain ⟨v, hv, hzJ⟩ := Finset.mem_biUnion.1 (hZsub hz)
      exact (hJmem v hv z hzJ).2.1
    · intro a ha b hb hab hadj
      have hcm : ∀ z ∈ Z, z ∈ cover i := by
        intro z hz
        obtain ⟨v, hv, hzJ⟩ := Finset.mem_biUnion.1 (hZsub hz)
        exact (hJmem v hv z hzJ).1
      obtain ⟨t, h1, h2⟩ := hbedge a (hcm a ha) b (hcm b hb) hadj
      exact Set.disjoint_left.1 (hZdis a ha b hb hab) h1 h2
  -- comparison of the cardinalities
  have e1 : X'.card * (2 * k + 3) = 2 * (k * X'.card) + 3 * X'.card := by ring
  have : X'.card = 0 := by omega
  rw [this] at hX'card
  omega


end R4.frag

/-- Conjecture 1.4 of arXiv:2506.12424 is true. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_12424.main := by
  intro C hC
  obtain ⟨f, hf⟩ := hC
  refine ⟨2 * f 6 * (2 * f 6 + 3), ?_⟩
  intro n G hG
  obtain ⟨M, cover, hM, hcov, htree⟩ := hf 6 (by norm_num) n G hG
  exact R4.frag.core G (f 6) M hM cover hcov htree
