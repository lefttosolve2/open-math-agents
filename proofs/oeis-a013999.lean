import OMAStatements.S_oeis_a013999
import Mathlib

/-!
# Proof of OEIS A013999 (Rubey's Conjecture)

We prove that the number of acyclic orientations of the complement of the path graph on `n + 1`
vertices equals Munarini's formula `a n`.

The proof has two main parts:
1. **Stanley's theorem**: For any finite simple graph `G` on vertex type `V`, there exists a
   polynomial `P : Polynomial ℤ` whose evaluation at every `q : ℕ` equals the number of proper
   `q`-colorings of `G`, and such that `(-1) ^ |V| * P.eval (-1)` equals the number of acyclic
   orientations of `G`. This is proved by strong induction on `|E(G)|` via deletion-contraction.
2. **Chromatic polynomial of `(pathGraph m)ᶜ`**: We show that the number of proper `q`-colorings
   of `(SimpleGraph.pathGraph m)ᶜ` satisfies the recurrence
   `C (m + 2) (q + 1) = (q + 1) * C (m + 1) q + (q + 1) * C m q`,
   matching the polynomial `∑ k ∈ range (m / 2 + 1), choose (m - k) k * fallingPoly (m - k)`.
   Evaluating at `-1` and multiplying by `(-1) ^ (n + 1)` yields `a n`.
-/

namespace OMA.A013999Proof

open OMA.S_oeis_a013999

section Stanley

/-- Reachability by a nonempty directed path in a boolean relation `r`. -/
private abbrev Reach {V : Type} (r : V → V → Bool) (x y : V) : Prop :=
  Relation.TransGen (fun a b => r a b = true) x y

/-- The type of acyclic orientations of `G`. -/
private abbrev AO {V : Type} (G : SimpleGraph V) : Type :=
  {r : V → V → Bool // IsAcyclicOrientation G r}

private lemma reach_mono {V : Type} {r1 r2 : V → V → Bool}
    (h : ∀ x y, r1 x y = true → r2 x y = true) {x y : V} (hr : Reach r1 x y) :
    Reach r2 x y := by
  induction hr with
  | single hab => exact Relation.TransGen.single (h _ _ hab)
  | tail _ hbc ih => exact Relation.TransGen.tail ih (h _ _ hbc)

private lemma deleteEdges_singleton_adj {V : Type} {G : SimpleGraph V} {u v x y : V} :
    (G.deleteEdges {s(u, v)}).Adj x y ↔ G.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk,
    Prod.mk.injEq, Prod.mk.injEq]

/-- Add a single directed arc `a -> b` to a boolean relation `r`. -/
private def addArc {V : Type} [DecidableEq V] (r : V → V → Bool) (a b : V) (x y : V) : Bool :=
  if x = a ∧ y = b then true else r x y

/-- Remove both directed arcs between `u` and `v` from `r`. -/
private def delArc {V : Type} [DecidableEq V] (r : V → V → Bool) (u v : V) (x y : V) : Bool :=
  if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then false else r x y

private lemma reach_addArc {V : Type} [DecidableEq V] {r : V → V → Bool} {a b x y : V}
    (h : Reach (addArc r a b) x y) :
    Reach r x y ∨ ((x = a ∨ Reach r x a) ∧ (b = y ∨ Reach r b y)) := by
  induction h with
  | single hxy =>
    simp only [addArc] at hxy
    split_ifs at hxy with hab
    · exact Or.inr ⟨Or.inl hab.1, Or.inl hab.2.symm⟩
    · exact Or.inl (Relation.TransGen.single hxy)
  | tail _ hyz ih =>
    simp only [addArc] at hyz
    split_ifs at hyz with hab
    · rcases ih with hxy | ⟨hx, _⟩
      · exact Or.inr ⟨Or.inr (hab.1 ▸ hxy), Or.inl hab.2.symm⟩
      · exact Or.inr ⟨hx, Or.inl hab.2.symm⟩
    · rcases ih with hxy | ⟨hx, hy⟩
      · exact Or.inl (Relation.TransGen.tail hxy hyz)
      · rcases hy with rfl | hby
        · exact Or.inr ⟨hx, Or.inr (Relation.TransGen.single hyz)⟩
        · exact Or.inr ⟨hx, Or.inr (Relation.TransGen.tail hby hyz)⟩

private lemma acyclic_addArc {V : Type} [DecidableEq V] {r : V → V → Bool} {a b : V}
    (hacyc : ∀ x, ¬ Reach r x x) (hne : a ≠ b) (hba : ¬ Reach r b a) :
    ∀ x, ¬ Reach (addArc r a b) x x := by
  intro x hxx
  rcases reach_addArc hxx with h | ⟨hx, hy⟩
  · exact hacyc x h
  · rcases hx with rfl | hxa <;> rcases hy with rfl | hbx
    · exact hne rfl
    · exact hba hbx
    · exact hba hxa
    · exact hba (Relation.TransGen.trans hbx hxa)

/-- Contraction of edge `s(u, v)` in `G`, identifying `v` into `u` on vertex set `{w // w ≠ v}`. -/
private def contractGraph {V : Type} (G : SimpleGraph V) (u v : V) :
    SimpleGraph {w : V // w ≠ v} where
  Adj x y := x ≠ y ∧ (G.Adj x.val y.val ∨ (x.val = u ∧ G.Adj v y.val) ∨ (y.val = u ∧ G.Adj x.val v))
  symm := ⟨by
    intro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h | ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨hx, hy.symm⟩)
    · exact Or.inr (Or.inl ⟨hy, hx.symm⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Projection from `V` to `{w : V // w ≠ v}` sending `v` to `u`. -/
private def proj {V : Type} [DecidableEq V] {u v : V} (huv : u ≠ v) (w : V) : {w : V // w ≠ v} :=
  if hw : w = v then ⟨u, huv⟩ else ⟨w, hw⟩

private lemma proj_val_ne {V : Type} [DecidableEq V] {u v : V} (huv : u ≠ v) (x : {w : V // w ≠ v}) :
    proj huv x.val = x := by
  simp [proj, x.property]

private lemma proj_v {V : Type} [DecidableEq V] {u v : V} (huv : u ≠ v) :
    proj huv v = ⟨u, huv⟩ := by
  simp [proj]

private lemma proj_u {V : Type} [DecidableEq V] {u v : V} (huv : u ≠ v) :
    proj huv u = ⟨u, huv⟩ := by
  simp [proj, huv]

private lemma proj_eq_iff {V : Type} [DecidableEq V] {u v : V} (huv : u ≠ v) (a b : V) :
    proj huv a = proj huv b ↔ a = b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  unfold proj
  split_ifs with ha hb hb <;> simp only [Subtype.mk.injEq]
  · subst ha; subst hb; simp
  · subst ha; exact ⟨fun h => Or.inr (Or.inr ⟨rfl, h.symm⟩), by rintro (rfl | ⟨rfl, h⟩ | ⟨_, rfl⟩) <;> simp_all⟩
  · subst hb; exact ⟨fun h => Or.inr (Or.inl ⟨h, rfl⟩), by rintro (rfl | ⟨rfl, _⟩ | ⟨h, _⟩) <;> simp_all⟩
  · exact ⟨fun h => Or.inl h, by rintro (rfl | ⟨_, rfl⟩ | ⟨rfl, _⟩) <;> simp_all⟩

private lemma proj_adj_of_deleteEdges {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) {x y : V} (hadj : (G.deleteEdges {s(u, v)}).Adj x y) :
    (contractGraph G u v).Adj (proj huv x) (proj huv y) := by
  rw [deleteEdges_singleton_adj] at hadj
  rcases hadj with ⟨hxy, hne_e⟩
  have hproj_ne : proj huv x ≠ proj huv y := by
    intro heq
    rw [proj_eq_iff] at heq
    rcases heq with rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact G.loopless.irrefl x hxy
    · exact hne_e (Or.inl ⟨hx, hy⟩)
    · exact hne_e (Or.inr ⟨hx, hy⟩)
  refine ⟨hproj_ne, ?_⟩
  by_cases hx : x = v
  · have hy : y ≠ v := fun h => G.ne_of_adj hxy (hx.trans h.symm)
    have hpx : proj huv x = ⟨u, huv⟩ := by rw [hx, proj_v]
    have hpy : proj huv y = ⟨y, hy⟩ := by simp [proj, hy]
    rw [hpx, hpy]
    exact Or.inr (Or.inl ⟨rfl, hx ▸ hxy⟩)
  · by_cases hy : y = v
    · have hpx : proj huv x = ⟨x, hx⟩ := by simp [proj, hx]
      have hpy : proj huv y = ⟨u, huv⟩ := by rw [hy, proj_v]
      rw [hpx, hpy]
      exact Or.inr (Or.inr ⟨rfl, hy ▸ hxy⟩)
    · have hpx : proj huv x = ⟨x, hx⟩ := by simp [proj, hx]
      have hpy : proj huv y = ⟨y, hy⟩ := by simp [proj, hy]
      rw [hpx, hpy]
      exact Or.inl hxy

/-- Contraction of an acyclic orientation `r` of `G_del` to `contractGraph G u v`. -/
private def contractRel {V : Type} [DecidableEq V] (r : V → V → Bool) (u v : V)
    (x y : {w : V // w ≠ v}) : Bool :=
  r x.val y.val || (decide (x.val = u) && r v y.val) || (decide (y.val = u) && r x.val v)

/-- Lifting an orientation `r'` of `contractGraph G u v` back to `G_del`. -/
private noncomputable def liftRel {V : Type} [DecidableEq V] (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) (r' : {w : V // w ≠ v} → {w : V // w ≠ v} → Bool) (x y : V) : Bool :=
  open Classical in
  if (G.deleteEdges {s(u, v)}).Adj x y then r' (proj huv x) (proj huv y) else false

private lemma contractRel_eq_true_iff {V : Type} [DecidableEq V] (r : V → V → Bool) (u v : V)
    (x y : {w : V // w ≠ v}) :
    contractRel r u v x y = true ↔
      r x.val y.val = true ∨ (x.val = u ∧ r v y.val = true) ∨ (y.val = u ∧ r x.val v = true) := by
  simp [contractRel, or_assoc]

private lemma contractRel_exists_preimage {V : Type} [DecidableEq V] {r : V → V → Bool} {u v : V}
    (huv : u ≠ v) {x y : {w : V // w ≠ v}} (h : contractRel r u v x y = true) :
    ∃ a b : V, proj huv a = x ∧ proj huv b = y ∧ r a b = true := by
  rw [contractRel_eq_true_iff] at h
  rcases h with h | ⟨hx, h⟩ | ⟨hy, h⟩
  · exact ⟨x.val, y.val, proj_val_ne huv x, proj_val_ne huv y, h⟩
  · refine ⟨v, y.val, ?_, proj_val_ne huv y, h⟩
    rw [proj_v]
    exact Subtype.ext hx.symm
  · refine ⟨x.val, v, proj_val_ne huv x, ?_, h⟩
    rw [proj_v]
    exact Subtype.ext hy.symm

private lemma contractRel_acyclic {V : Type} [DecidableEq V] {r : V → V → Bool} {u v : V}
    (huv : u ≠ v) (hacyc : ∀ x, ¬ Reach r x x) (huv_r : ¬ Reach r u v) (hvu_r : ¬ Reach r v u) :
    ∀ x : {w : V // w ≠ v}, ¬ Reach (contractRel r u v) x x := by
  let Lift (x y : {w : V // w ≠ v}) : Prop :=
    (∃ a b : V, proj huv a = x ∧ proj huv b = y ∧ Reach r a b) ∨
    ((∃ a : V, proj huv a = x ∧ (Reach r a u ∨ Reach r a v)) ∧
     (∃ b : V, proj huv b = y ∧ (Reach r u b ∨ Reach r v b)))
  have hlift : ∀ x y, Reach (contractRel r u v) x y → Lift x y := by
    intro x y h
    induction h with
    | single hxy =>
      rcases contractRel_exists_preimage huv hxy with ⟨a, b, ha, hb, hab⟩
      exact Or.inl ⟨a, b, ha, hb, Relation.TransGen.single hab⟩
    | tail _ hyz ih =>
      rcases contractRel_exists_preimage huv hyz with ⟨c, d, hc, hd, hcd⟩
      rcases ih with ⟨a, b, ha, hb, hab⟩ | ⟨⟨a, ha, hauv⟩, ⟨b, hb, hbuv⟩⟩
      · by_cases hbc : b = c
        · subst hbc
          exact Or.inl ⟨a, d, ha, hd, Relation.TransGen.tail hab hcd⟩
        · have hproj : proj huv b = proj huv c := hb.trans hc.symm
          rw [proj_eq_iff] at hproj
          rcases hproj with h | ⟨hb', hc'⟩ | ⟨hb', hc'⟩
          · exact absurd h hbc
          · exact Or.inr ⟨⟨a, ha, Or.inl (hb' ▸ hab)⟩,
              ⟨d, hd, Or.inr (Relation.TransGen.single (hc' ▸ hcd))⟩⟩
          · exact Or.inr ⟨⟨a, ha, Or.inr (hb' ▸ hab)⟩,
              ⟨d, hd, Or.inl (Relation.TransGen.single (hc' ▸ hcd))⟩⟩
      · by_cases hbc : b = c
        · subst hbc
          rcases hbuv with hub | hvb
          · exact Or.inr ⟨⟨a, ha, hauv⟩, ⟨d, hd, Or.inl (Relation.TransGen.tail hub hcd)⟩⟩
          · exact Or.inr ⟨⟨a, ha, hauv⟩, ⟨d, hd, Or.inr (Relation.TransGen.tail hvb hcd)⟩⟩
        · have hproj : proj huv b = proj huv c := hb.trans hc.symm
          rw [proj_eq_iff] at hproj
          rcases hproj with h | ⟨_, hc'⟩ | ⟨_, hc'⟩
          · exact absurd h hbc
          · exact Or.inr ⟨⟨a, ha, hauv⟩, ⟨d, hd, Or.inr (Relation.TransGen.single (hc' ▸ hcd))⟩⟩
          · exact Or.inr ⟨⟨a, ha, hauv⟩, ⟨d, hd, Or.inl (Relation.TransGen.single (hc' ▸ hcd))⟩⟩
  intro x hxx
  rcases hlift x x hxx with ⟨a, b, ha, hb, hab⟩ | ⟨⟨a, ha, hauv⟩, ⟨b, hb, hbuv⟩⟩
  · have hproj : proj huv a = proj huv b := ha.trans hb.symm
    rw [proj_eq_iff] at hproj
    rcases hproj with rfl | ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · exact hacyc a hab
    · exact huv_r (ha' ▸ hb' ▸ hab)
    · exact hvu_r (ha' ▸ hb' ▸ hab)
  · have hproj : proj huv a = proj huv b := ha.trans hb.symm
    rw [proj_eq_iff] at hproj
    rcases hproj with rfl | ⟨ha', _⟩ | ⟨ha', _⟩
    · rcases hauv with hau | hav <;> rcases hbuv with hua | hva
      · exact hacyc u (Relation.TransGen.trans hua hau)
      · exact hvu_r (Relation.TransGen.trans hva hau)
      · exact huv_r (Relation.TransGen.trans hua hav)
      · exact hacyc v (Relation.TransGen.trans hva hav)
    · rcases hauv with huu | huv'
      · exact hacyc u (ha' ▸ huu)
      · exact huv_r (ha' ▸ huv')
    · rcases hauv with hvu' | hvv
      · exact hvu_r (ha' ▸ hvu')
      · exact hacyc v (ha' ▸ hvv)

private lemma isAcyclicOrientation_contract {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (huv : u ≠ v) {r : V → V → Bool}
    (hr : IsAcyclicOrientation (G.deleteEdges {s(u, v)}) r)
    (huv_r : ¬ Reach r u v) (hvu_r : ¬ Reach r v u) :
    IsAcyclicOrientation (contractGraph G u v) (contractRel r u v) := by
  have hacyc := contractRel_acyclic huv hr.2.2.2 huv_r hvu_r
  refine ⟨?_, ?_, ?_, hacyc⟩
  · intro x y hxy
    have hne : x ≠ y := by
      intro h; subst h; exact hacyc x (Relation.TransGen.single hxy)
    rw [contractRel_eq_true_iff] at hxy
    refine ⟨hne, ?_⟩
    rcases hxy with h | ⟨hx, h⟩ | ⟨hy, h⟩
    · exact Or.inl (hr.1 _ _ h).1
    · exact Or.inr (Or.inl ⟨hx, (hr.1 _ _ h).1⟩)
    · exact Or.inr (Or.inr ⟨hy, (hr.1 _ _ h).1⟩)
  · intro x y ⟨hne, hadj⟩
    rcases hadj with h | ⟨hx, h⟩ | ⟨hy, h⟩
    · have hdel : (G.deleteEdges {s(u, v)}).Adj x.val y.val := by
        rw [deleteEdges_singleton_adj]
        exact ⟨h, fun hc => hc.elim (fun h' => y.property h'.2) (fun h' => x.property h'.1)⟩
      rcases hr.2.1 _ _ hdel with h1 | h2
      · exact Or.inl (by rw [contractRel_eq_true_iff]; exact Or.inl h1)
      · exact Or.inr (by rw [contractRel_eq_true_iff]; exact Or.inl h2)
    · have hyu : y.val ≠ u := fun h' => hne (Subtype.ext (hx.trans h'.symm))
      have hdel : (G.deleteEdges {s(u, v)}).Adj v y.val := by
        rw [deleteEdges_singleton_adj]
        exact ⟨h, fun hc => hc.elim (fun h' => huv.symm h'.1) (fun h' => hyu h'.2)⟩
      rcases hr.2.1 _ _ hdel with h1 | h2
      · exact Or.inl (by rw [contractRel_eq_true_iff]; exact Or.inr (Or.inl ⟨hx, h1⟩))
      · exact Or.inr (by rw [contractRel_eq_true_iff]; exact Or.inr (Or.inr ⟨hx, h2⟩))
    · have hxu : x.val ≠ u := fun h' => hne (Subtype.ext (h'.trans hy.symm))
      have hdel : (G.deleteEdges {s(u, v)}).Adj x.val v := by
        rw [deleteEdges_singleton_adj]
        exact ⟨h, fun hc => hc.elim (fun h' => hxu h'.1) (fun h' => x.property h'.1)⟩
      rcases hr.2.1 _ _ hdel with h1 | h2
      · exact Or.inl (by rw [contractRel_eq_true_iff]; exact Or.inr (Or.inr ⟨hy, h1⟩))
      · exact Or.inr (by rw [contractRel_eq_true_iff]; exact Or.inr (Or.inl ⟨hy, h2⟩))
  · intro x y hxy
    by_contra hyx
    have hyx' : contractRel r u v y x = true := by cases h : contractRel r u v y x <;> simp_all
    exact hacyc x (Relation.TransGen.trans (Relation.TransGen.single hxy) (Relation.TransGen.single hyx'))

private lemma reach_liftRel {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {r' : {w : V // w ≠ v} → {w : V // w ≠ v} → Bool} {x y : V}
    (h : Reach (liftRel G huv r') x y) :
    Reach r' (proj huv x) (proj huv y) := by
  induction h with
  | single hxy =>
    simp only [liftRel] at hxy
    split_ifs at hxy
    exact Relation.TransGen.single hxy
  | tail _ hyz ih =>
    simp only [liftRel] at hyz
    split_ifs at hyz
    exact Relation.TransGen.tail ih hyz

private lemma isAcyclicOrientation_lift {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) {r' : {w : V // w ≠ v} → {w : V // w ≠ v} → Bool}
    (hr' : IsAcyclicOrientation (contractGraph G u v) r') :
    IsAcyclicOrientation (G.deleteEdges {s(u, v)}) (liftRel G huv r') ∧
    ¬ Reach (liftRel G huv r') u v ∧ ¬ Reach (liftRel G huv r') v u := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x y hxy
    simp only [liftRel] at hxy
    split_ifs at hxy with hadj
    exact hadj
  · intro x y hadj
    have hadj' := proj_adj_of_deleteEdges huv hadj
    rcases hr'.2.1 _ _ hadj' with h | h
    · left; simp only [liftRel, hadj, ↓reduceIte]; exact h
    · right; simp only [liftRel, hadj.symm, ↓reduceIte]; exact h
  · intro x y hxy
    simp only [liftRel] at hxy ⊢
    split_ifs at hxy with hadj
    simp only [hadj.symm, ↓reduceIte]
    exact hr'.2.2.1 _ _ hxy
  · intro x hxx
    exact hr'.2.2.2 _ (reach_liftRel huv hxx)
  · intro huv'
    have h := reach_liftRel huv huv'
    rw [proj_u, proj_v] at h
    exact hr'.2.2.2 _ h
  · intro hvu'
    have h := reach_liftRel huv hvu'
    rw [proj_u, proj_v] at h
    exact hr'.2.2.2 _ h

private lemma contract_lift {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {r' : {w : V // w ≠ v} → {w : V // w ≠ v} → Bool}
    (hr' : IsAcyclicOrientation (contractGraph G u v) r') :
    contractRel (liftRel G huv r') u v = r' := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [contractRel_eq_true_iff]
  constructor
  · rintro (h | ⟨hx, h⟩ | ⟨hy, h⟩) <;>
    · simp only [liftRel] at h
      split_ifs at h
      try rw [proj_val_ne] at h
      try rw [proj_val_ne] at h
      try rw [proj_v] at h
      try (have : (⟨u, huv⟩ : {w : V // w ≠ v}) = x := Subtype.ext hx.symm; rw [this] at h)
      try (have : (⟨u, huv⟩ : {w : V // w ≠ v}) = y := Subtype.ext hy.symm; rw [this] at h)
      exact h
  · intro hxy
    have ⟨hne, hadj⟩ := hr'.1 x y hxy
    rcases hadj with h | ⟨hx, h⟩ | ⟨hy, h⟩
    · have hdel : (G.deleteEdges {s(u, v)}).Adj x.val y.val := by
        rw [deleteEdges_singleton_adj]
        exact ⟨h, fun hc => hc.elim (fun h' => y.property h'.2) (fun h' => x.property h'.1)⟩
      left
      simp only [liftRel, hdel, ↓reduceIte, proj_val_ne]
      exact hxy
    · have hyu : y.val ≠ u := fun h' => hne (Subtype.ext (hx.trans h'.symm))
      have hdel : (G.deleteEdges {s(u, v)}).Adj v y.val := by
        rw [deleteEdges_singleton_adj]
        exact ⟨h, fun hc => hc.elim (fun h' => huv.symm h'.1) (fun h' => hyu h'.2)⟩
      right; left
      refine ⟨hx, ?_⟩
      simp only [liftRel, hdel, ↓reduceIte, proj_v, proj_val_ne]
      have : (⟨u, huv⟩ : {w : V // w ≠ v}) = x := Subtype.ext hx.symm
      rw [this]; exact hxy
    · have hxu : x.val ≠ u := fun h' => hne (Subtype.ext (h'.trans hy.symm))
      have hdel : (G.deleteEdges {s(u, v)}).Adj x.val v := by
        rw [deleteEdges_singleton_adj]
        exact ⟨h, fun hc => hc.elim (fun h' => hxu h'.1) (fun h' => x.property h'.1)⟩
      right; right
      refine ⟨hy, ?_⟩
      simp only [liftRel, hdel, ↓reduceIte, proj_v, proj_val_ne]
      have : (⟨u, huv⟩ : {w : V // w ≠ v}) = y := Subtype.ext hy.symm
      rw [this]; exact hxy

private lemma lift_contract {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {r : V → V → Bool} (hr : IsAcyclicOrientation (G.deleteEdges {s(u, v)}) r)
    (huv_r : ¬ Reach r u v) (hvu_r : ¬ Reach r v u) :
    liftRel G huv (contractRel r u v) = r := by
  have hcon := isAcyclicOrientation_contract huv hr huv_r hvu_r
  funext x y
  simp only [liftRel]
  split_ifs with hadj
  · have htrue : ∀ a b, (G.deleteEdges {s(u, v)}).Adj a b → r a b = true →
        contractRel r u v (proj huv a) (proj huv b) = true := by
      intro a b _ hab
      rw [contractRel_eq_true_iff]
      by_cases ha : a = v
      · have hb : b ≠ v := fun h => G.ne_of_adj (hr.1 _ _ hab).1 (ha.trans h.symm)
        have hpa : proj huv a = ⟨u, huv⟩ := by rw [ha, proj_v]
        have hpb : proj huv b = ⟨b, hb⟩ := by simp [proj, hb]
        rw [hpa, hpb]
        exact Or.inr (Or.inl ⟨rfl, ha ▸ hab⟩)
      · by_cases hb : b = v
        · have hpa : proj huv a = ⟨a, ha⟩ := by simp [proj, ha]
          have hpb : proj huv b = ⟨u, huv⟩ := by rw [hb, proj_v]
          rw [hpa, hpb]
          exact Or.inr (Or.inr ⟨rfl, hb ▸ hab⟩)
        · have hpa : proj huv a = ⟨a, ha⟩ := by simp [proj, ha]
          have hpb : proj huv b = ⟨b, hb⟩ := by simp [proj, hb]
          rw [hpa, hpb]
          exact Or.inl hab
    cases h : r x y
    · rcases hr.2.1 x y hadj with h1 | h2
      · rw [h] at h1; exact absurd h1 Bool.false_ne_true
      · exact hcon.2.2.1 _ _ (htrue y x hadj.symm h2)
    · exact htrue x y hadj h
  · cases h : r x y
    · rfl
    · exact absurd (hr.1 x y h) hadj

private lemma isAcyclicOrientation_del {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {r : V → V → Bool} (hr : IsAcyclicOrientation G r) :
    IsAcyclicOrientation (G.deleteEdges {s(u, v)}) (delArc r u v) := by
  have hsub : ∀ x y, delArc r u v x y = true → r x y = true := by
    intro x y h
    simp only [delArc] at h
    split_ifs at h
    exact h
  refine ⟨?_, ?_, ?_, fun x hxx => hr.2.2.2 x (reach_mono hsub hxx)⟩
  · intro x y hxy
    simp only [delArc] at hxy
    split_ifs at hxy with h
    rw [deleteEdges_singleton_adj]
    exact ⟨hr.1 x y hxy, h⟩
  · intro x y hadj
    rw [deleteEdges_singleton_adj] at hadj
    rcases hadj with ⟨hxy, hne⟩
    rcases hr.2.1 x y hxy with h | h
    · exact Or.inl (by simp [delArc, hne, h])
    · refine Or.inr ?_
      have hne' : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by tauto
      simp [delArc, hne', h]
  · intro x y hxy
    simp only [delArc] at hxy ⊢
    split_ifs at hxy
    split_ifs
    · rfl
    · exact hr.2.2.1 x y hxy

private lemma isAcyclicOrientation_addArc {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {r : V → V → Bool}
    (hr : IsAcyclicOrientation (G.deleteEdges {s(u, v)}) r) (hvu : ¬ Reach r v u) :
    IsAcyclicOrientation G (addArc r u v) := by
  have huv : u ≠ v := G.ne_of_adj hadj
  have hacyc := acyclic_addArc hr.2.2.2 huv hvu
  refine ⟨?_, ?_, ?_, hacyc⟩
  · intro x y hxy
    simp only [addArc] at hxy
    split_ifs at hxy with h
    · rw [h.1, h.2]; exact hadj
    · exact (hr.1 x y hxy).1
  · intro x y hxy
    by_cases h1 : x = u ∧ y = v
    · exact Or.inl (by simp [addArc, h1])
    · by_cases h2 : x = v ∧ y = u
      · exact Or.inr (by simp [addArc, h2.1, h2.2])
      · have hdel : (G.deleteEdges {s(u, v)}).Adj x y := by
          rw [deleteEdges_singleton_adj]
          exact ⟨hxy, fun h => h.elim h1 h2⟩
        rcases hr.2.1 x y hdel with h | h
        · exact Or.inl (by simp [addArc, h1, h])
        · exact Or.inr (by simp [addArc, h])
  · intro x y hxy
    by_contra hyx
    have hyx' : addArc r u v y x = true := by cases h : addArc r u v y x <;> simp_all
    exact hacyc x (Relation.TransGen.trans (Relation.TransGen.single hxy) (Relation.TransGen.single hyx'))

private lemma delArc_addArc {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {r : V → V → Bool} (hr : IsAcyclicOrientation (G.deleteEdges {s(u, v)}) r) :
    delArc (addArc r u v) u v = r := by
  funext x y
  unfold delArc addArc
  by_cases h1 : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  · simp only [h1, ↓reduceIte]
    cases h : r x y
    · rfl
    · exfalso
      have hadj := hr.1 x y h
      rw [deleteEdges_singleton_adj] at hadj
      exact hadj.2 h1
  · have h2 : ¬ (x = u ∧ y = v) := fun h => h1 (Or.inl h)
    rw [if_neg h1, if_neg h2]

private lemma delArc_addArc_symm {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {r : V → V → Bool} (hr : IsAcyclicOrientation (G.deleteEdges {s(u, v)}) r) :
    delArc (addArc r v u) u v = r := by
  funext x y
  unfold delArc addArc
  by_cases h1 : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  · simp only [h1, ↓reduceIte]
    cases h : r x y
    · rfl
    · exfalso
      have hadj := hr.1 x y h
      rw [deleteEdges_singleton_adj] at hadj
      exact hadj.2 h1
  · have h2 : ¬ (x = v ∧ y = u) := fun h => h1 (Or.inr h)
    rw [if_neg h1, if_neg h2]

private lemma addArc_delArc_of_true {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {r : V → V → Bool} (hr : IsAcyclicOrientation G r) (huv : r u v = true) :
    addArc (delArc r u v) u v = r := by
  funext x y
  unfold addArc delArc
  by_cases h1 : x = u ∧ y = v
  · rw [if_pos h1, h1.1, h1.2, huv]
  · rw [if_neg h1]
    by_cases h2 : x = v ∧ y = u
    · rw [if_pos (Or.inr h2), h2.1, h2.2]
      exact (hr.2.2.1 u v huv).symm
    · rw [if_neg (fun h => h.elim h1 h2)]

private lemma addArc_delArc_of_false {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) {r : V → V → Bool} (hr : IsAcyclicOrientation G r) (huv : r u v = false) :
    addArc (delArc r u v) v u = r := by
  have hvu : r v u = true := by
    rcases hr.2.1 u v hadj with h | h
    · rw [huv] at h; exact absurd h Bool.false_ne_true
    · exact h
  funext x y
  unfold addArc delArc
  by_cases h1 : x = v ∧ y = u
  · rw [if_pos h1, h1.1, h1.2, hvu]
  · rw [if_neg h1]
    by_cases h2 : x = u ∧ y = v
    · rw [if_pos (Or.inl h2), h2.1, h2.2]
      exact huv.symm
    · rw [if_neg (fun h => h.elim h2 h1)]

/-- Acyclic orientation deletion-contraction bijection: `AO G ≃ AO G_del ⊕ AO G_con`. -/
private noncomputable def aoEquiv {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) :
    AO G ≃ AO (G.deleteEdges {s(u, v)}) ⊕ AO (contractGraph G u v) := by
  classical
  have huv : u ≠ v := G.ne_of_adj hadj
  refine
    { toFun := fun ⟨r, hr⟩ =>
        let r_del := delArc r u v
        if h : r u v = true ∧ ¬ Reach r_del u v ∧ ¬ Reach r_del v u then
          Sum.inr ⟨contractRel r_del u v,
            isAcyclicOrientation_contract huv (isAcyclicOrientation_del hr) h.2.1 h.2.2⟩
        else
          Sum.inl ⟨r_del, isAcyclicOrientation_del hr⟩
      invFun := fun s =>
        match s with
        | Sum.inl ⟨r_del, hr_del⟩ =>
          if h : Reach r_del u v then
            ⟨addArc r_del u v, isAcyclicOrientation_addArc hadj hr_del (fun hvu =>
              hr_del.2.2.2 u (Relation.TransGen.trans h hvu))⟩
          else
            ⟨addArc r_del v u, isAcyclicOrientation_addArc hadj.symm
              (by simpa [Sym2.eq_swap] using hr_del) h⟩
        | Sum.inr ⟨r_con, hr_con⟩ =>
          have hl := isAcyclicOrientation_lift huv hr_con
          ⟨addArc (liftRel G huv r_con) u v, isAcyclicOrientation_addArc hadj hl.1 hl.2.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨r, hr⟩
    have hsub : ∀ x y, delArc r u v x y = true → r x y = true := by
      intro x y hxy; simp only [delArc] at hxy; split_ifs at hxy; exact hxy
    dsimp only
    by_cases h : r u v = true ∧ ¬ Reach (delArc r u v) u v ∧ ¬ Reach (delArc r u v) v u
    · rw [dif_pos h]
      apply Subtype.ext
      dsimp only
      rw [lift_contract huv (isAcyclicOrientation_del hr) h.2.1 h.2.2]
      exact addArc_delArc_of_true hr h.1
    · rw [dif_neg h]
      dsimp only
      by_cases hreach : Reach (delArc r u v) u v
      · rw [dif_pos hreach]
        apply Subtype.ext
        dsimp only
        have huv_t : r u v = true := by
          by_contra hf
          have hf' : r u v = false := by cases h' : r u v <;> simp_all
          have hvu : r v u = true := by
            rcases hr.2.1 u v hadj with h1 | h2
            · rw [hf'] at h1; exact absurd h1 Bool.false_ne_true
            · exact h2
          exact hr.2.2.2 u (Relation.TransGen.tail (reach_mono hsub hreach) hvu)
        exact addArc_delArc_of_true hr huv_t
      · rw [dif_neg hreach]
        apply Subtype.ext
        dsimp only
        have huv_f : r u v = false := by
          by_contra ht
          have ht' : r u v = true := by cases h' : r u v <;> simp_all
          have hvu_r : Reach (delArc r u v) v u := by
            by_contra hnv
            exact h ⟨ht', hreach, hnv⟩
          exact hr.2.2.2 v (Relation.TransGen.tail (reach_mono hsub hvu_r) ht')
        exact addArc_delArc_of_false hadj hr huv_f
  · rintro (⟨r_del, hr_del⟩ | ⟨r_con, hr_con⟩)
    · dsimp only
      by_cases h : Reach r_del u v
      · rw [dif_pos h]
        have hdel : delArc (addArc r_del u v) u v = r_del := delArc_addArc hr_del
        have hnot : ¬ (addArc r_del u v u v = true ∧
            ¬ Reach (delArc (addArc r_del u v) u v) u v ∧
            ¬ Reach (delArc (addArc r_del u v) u v) v u) := by
          rw [hdel]; exact fun hc => hc.2.1 h
        rw [dif_neg hnot]
        exact congrArg Sum.inl (Subtype.ext hdel)
      · rw [dif_neg h]
        have hdel : delArc (addArc r_del v u) u v = r_del := delArc_addArc_symm hr_del
        have hf : addArc r_del v u u v = false := by
          simp only [addArc, huv, false_and, ↓reduceIte]
          cases h' : r_del u v
          · rfl
          · exfalso
            have hne := hr_del.1 u v h'
            rw [deleteEdges_singleton_adj] at hne
            exact hne.2 (Or.inl ⟨rfl, rfl⟩)
        have hnot : ¬ (addArc r_del v u u v = true ∧
            ¬ Reach (delArc (addArc r_del v u) u v) u v ∧
            ¬ Reach (delArc (addArc r_del v u) u v) v u) := by
          rw [hf]; simp
        rw [dif_neg hnot]
        exact congrArg Sum.inl (Subtype.ext hdel)
    · dsimp only
      have hl := isAcyclicOrientation_lift huv hr_con
      have hdel : delArc (addArc (liftRel G huv r_con) u v) u v = liftRel G huv r_con :=
        delArc_addArc hl.1
      have hcond : addArc (liftRel G huv r_con) u v u v = true ∧
          ¬ Reach (delArc (addArc (liftRel G huv r_con) u v) u v) u v ∧
          ¬ Reach (delArc (addArc (liftRel G huv r_con) u v) u v) v u := by
        rw [hdel]
        exact ⟨by simp [addArc], hl.2.1, hl.2.2⟩
      rw [dif_pos hcond]
      apply congrArg Sum.inr
      apply Subtype.ext
      dsimp only
      rw [hdel]
      exact contract_lift huv hr_con

/-- Chromatic deletion-contraction bijection:
`G_del.Coloring (Fin q) ≃ G.Coloring (Fin q) ⊕ G_con.Coloring (Fin q)`. -/
private noncomputable def coloringEquiv {V : Type} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) (q : ℕ) :
    (G.deleteEdges {s(u, v)}).Coloring (Fin q) ≃
      G.Coloring (Fin q) ⊕ (contractGraph G u v).Coloring (Fin q) := by
  have huv : u ≠ v := G.ne_of_adj hadj
  refine
    { toFun := fun c =>
        if h : c u ≠ c v then
          Sum.inl (SimpleGraph.Coloring.mk c (by
            intro x y hxy
            by_cases he : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
            · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h
              · exact h.symm
            · exact c.valid (deleteEdges_singleton_adj.mpr ⟨hxy, he⟩)))
        else
          Sum.inr (SimpleGraph.Coloring.mk (fun x => c x.val) (by
            intro x y ⟨hne, hxy⟩
            have heq : c u = c v := not_ne_iff.mp h
            rcases hxy with h1 | ⟨hx, h1⟩ | ⟨hy, h1⟩
            · refine c.valid (deleteEdges_singleton_adj.mpr ⟨h1, ?_⟩)
              exact fun hc => hc.elim (fun h' => y.property h'.2) (fun h' => x.property h'.1)
            · have hyu : y.val ≠ u := fun h' => hne (Subtype.ext (hx.trans h'.symm))
              rw [hx, heq]
              refine c.valid (deleteEdges_singleton_adj.mpr ⟨h1, ?_⟩)
              exact fun hc => hc.elim (fun h' => huv.symm h'.1) (fun h' => hyu h'.2)
            · have hxu : x.val ≠ u := fun h' => hne (Subtype.ext (h'.trans hy.symm))
              rw [hy, heq]
              refine c.valid (deleteEdges_singleton_adj.mpr ⟨h1, ?_⟩)
              exact fun hc => hc.elim (fun h' => hxu h'.1) (fun h' => x.property h'.1)))
      invFun := fun s =>
        match s with
        | Sum.inl c =>
          SimpleGraph.Coloring.mk c (fun hxy => c.valid hxy.1)
        | Sum.inr c =>
          SimpleGraph.Coloring.mk (fun w => c (proj huv w)) (fun hxy =>
            c.valid (proj_adj_of_deleteEdges huv hxy))
      left_inv := ?_
      right_inv := ?_ }
  · intro c
    dsimp only
    by_cases h : c u ≠ c v
    · rw [dif_pos h]
      apply DFunLike.ext; intro x; rfl
    · rw [dif_neg h]
      apply DFunLike.ext; intro x
      have heq : c u = c v := not_ne_iff.mp h
      change c (proj huv x).val = c x
      by_cases hx : x = v
      · subst hx; rw [proj_v]; exact heq
      · simp [proj, hx]
  · rintro (c | c)
    · dsimp only
      have hne : (SimpleGraph.Coloring.mk (G := G.deleteEdges {s(u, v)}) c
          (fun hxy => c.valid hxy.1)) u ≠
          (SimpleGraph.Coloring.mk (G := G.deleteEdges {s(u, v)}) c
          (fun hxy => c.valid hxy.1)) v := c.valid hadj
      rw [dif_pos hne]
      apply congrArg Sum.inl
      apply DFunLike.ext; intro x; rfl
    · dsimp only
      have hnot : ¬ (SimpleGraph.Coloring.mk (fun w => c (proj huv w))
          (fun hxy => c.valid (proj_adj_of_deleteEdges huv hxy))) u ≠
          (SimpleGraph.Coloring.mk (fun w => c (proj huv w))
          (fun hxy => c.valid (proj_adj_of_deleteEdges huv hxy))) v := by
        simp only [not_not]
        change c (proj huv u) = c (proj huv v)
        rw [proj_u, proj_v]
      rw [dif_neg hnot]
      apply congrArg Sum.inr
      apply DFunLike.ext; intro x
      change c (proj huv x.val) = c x
      rw [proj_val_ne]

private lemma card_edgeFinset_deleteEdges_lt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    (G.deleteEdges {s(u, v)}).edgeFinset.card < G.edgeFinset.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨s(u, v), G.mem_edgeFinset.mpr hadj, ?_⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, deleteEdges_singleton_adj]
    exact fun h => h.2 (Or.inl ⟨rfl, rfl⟩)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
      exact he.1

private lemma card_edgeFinset_contract_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v)
    [DecidableRel (contractGraph G u v).Adj]
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    (contractGraph G u v).edgeFinset.card ≤ (G.deleteEdges {s(u, v)}).edgeFinset.card := by
  have huv : u ≠ v := G.ne_of_adj hadj
  let f : Sym2 {w : V // w ≠ v} → Sym2 V := fun e =>
    Sym2.lift ⟨fun x y =>
      if G.Adj x.val y.val then s(x.val, y.val)
      else if x.val = u then s(v, y.val)
      else if y.val = u then s(x.val, v)
      else s(v, v), by
        intro x y
        by_cases h : G.Adj x.val y.val
        · simp [h, h.symm, Sym2.eq_swap]
        · have h' : ¬ G.Adj y.val x.val := fun hyx => h hyx.symm
          simp only [h, h', ↓reduceIte]
          by_cases hx : x.val = u
          · by_cases hy : y.val = u
            · simp [hx, hy, Sym2.eq_swap]
            · simp [hx, hy, Sym2.eq_swap]
          · by_cases hy : y.val = u
            · simp [hx, hy, Sym2.eq_swap]
            · simp [hx, hy]⟩ e
  apply Finset.card_le_card_of_injOn f
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he ⊢
      rw [SimpleGraph.mem_edgeSet] at he
      rcases he with ⟨hne, hxy⟩
      simp only [f, Sym2.lift_mk]
      split_ifs with h1 h2 h3
      · rw [SimpleGraph.mem_edgeSet, deleteEdges_singleton_adj]
        exact ⟨h1, fun hc => hc.elim (fun h => y.property h.2) (fun h => x.property h.1)⟩
      · rcases hxy with h | ⟨_, h⟩ | ⟨hy, _⟩
        · exact absurd h h1
        · have hyu : y.val ≠ u := fun h' => hne (Subtype.ext (h2.trans h'.symm))
          rw [SimpleGraph.mem_edgeSet, deleteEdges_singleton_adj]
          exact ⟨h, fun hc => hc.elim (fun h' => huv.symm h'.1) (fun h' => hyu h'.2)⟩
        · exact absurd (Subtype.ext (h2.trans hy.symm)) hne
      · rcases hxy with h | ⟨hx, _⟩ | ⟨_, h⟩
        · exact absurd h h1
        · exact absurd hx h2
        · rw [SimpleGraph.mem_edgeSet, deleteEdges_singleton_adj]
          exact ⟨h, fun hc => hc.elim (fun h' => h2 h'.1) (fun h' => x.property h'.1)⟩
      · rcases hxy with h | ⟨hx, _⟩ | ⟨hy, _⟩
        · exact absurd h h1
        · exact absurd hx h2
        · exact absurd hy h3
  · have h_inv : ∀ e ∈ (contractGraph G u v).edgeFinset, Sym2.map (proj huv) (f e) = e := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        simp only [f, Sym2.lift_mk]
        split_ifs with h1 h2 h3
        · simp only [Sym2.map_mk, proj_val_ne]
        · simp only [Sym2.map_mk, proj_v, proj_val_ne]
          have : (⟨u, huv⟩ : {w : V // w ≠ v}) = x := Subtype.ext h2.symm
          rw [this]
        · simp only [Sym2.map_mk, proj_v, proj_val_ne]
          have : (⟨u, huv⟩ : {w : V // w ≠ v}) = y := Subtype.ext h3.symm
          rw [this]
        · exfalso
          rcases he.2 with h | ⟨hx, _⟩ | ⟨hy, _⟩
          · exact h1 h
          · exact h2 hx
          · exact h3 hy
    intro e1 he1 e2 he2 hfeq
    rw [Finset.mem_coe] at he1 he2
    rw [← h_inv e1 he1, ← h_inv e2 he2, hfeq]

/-- Stanley's theorem: for any finite simple graph `G`, there exists a polynomial `P : Polynomial ℤ`
counting proper `q`-colorings at every `q : ℕ`, whose evaluation at `-1` times `(-1) ^ |V|`
equals the number of acyclic orientations of `G`. -/
private theorem stanley_theorem :
    ∀ (k : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = k →
      ∃ P : Polynomial ℤ,
        (∀ q : ℕ, P.eval (q : ℤ) = (Nat.card (G.Coloring (Fin q)) : ℤ)) ∧
        ((-1 : ℤ) ^ Fintype.card V * P.eval (-1) = (Nat.card (AO G) : ℤ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ _ G _ hcard
    classical
    by_cases hempty : G.edgeFinset = ∅
    · have hno : ∀ x y, ¬ G.Adj x y := by
        intro x y hxy
        have hmem : s(x, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hxy
        rw [hempty] at hmem
        exact Finset.notMem_empty _ hmem
      refine ⟨Polynomial.X ^ Fintype.card V, ?_, ?_⟩
      · intro q
        simp only [Polynomial.eval_pow, Polynomial.eval_X]
        have heq : G.Coloring (Fin q) ≃ (V → Fin q) :=
          { toFun := fun c => c
            invFun := fun f => SimpleGraph.Coloring.mk f (fun h => absurd h (hno _ _))
            left_inv := fun c => by ext x; rfl
            right_inv := fun f => rfl }
        rw [Nat.card_congr heq, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_fin]
        push_cast; rfl
      · simp only [Polynomial.eval_pow, Polynomial.eval_X, ← mul_pow, neg_mul_neg, one_mul, one_pow]
        have huniq : Unique (AO G) :=
          { default := ⟨fun _ _ => false, by
              refine ⟨by simp, fun u v h => absurd h (hno u v), by simp, ?_⟩
              intro u hu
              cases hu with
              | single h => exact Bool.false_ne_true h
              | tail _ h => exact Bool.false_ne_true h⟩
            uniq := fun ⟨r, hr⟩ => by
              apply Subtype.ext
              funext x y
              dsimp only
              cases h : r x y
              · rfl
              · exact absurd (hr.1 x y h) (hno x y) }
        rw [Nat.card_unique]
        simp
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeFinset.mp he
        have hdel_lt : (G.deleteEdges {s(u, v)}).edgeFinset.card < k := by
          rw [← hcard]; exact card_edgeFinset_deleteEdges_lt G hadj
        have hcon_lt : (contractGraph G u v).edgeFinset.card < k :=
          lt_of_le_of_lt (card_edgeFinset_contract_le G hadj) hdel_lt
        obtain ⟨P_del, hP_del_col, hP_del_ao⟩ :=
          ih _ hdel_lt (G.deleteEdges {s(u, v)}) rfl
        obtain ⟨P_con, hP_con_col, hP_con_ao⟩ :=
          ih _ hcon_lt (contractGraph G u v) rfl
        refine ⟨P_del - P_con, ?_, ?_⟩
        · intro q
          have : Finite (G.Coloring (Fin q)) :=
            Finite.of_injective (fun c => (c : V → Fin q)) (fun _ _ h => DFunLike.coe_injective h)
          have : Finite ((contractGraph G u v).Coloring (Fin q)) :=
            Finite.of_injective (fun c => (c : {w : V // w ≠ v} → Fin q))
              (fun _ _ h => DFunLike.coe_injective h)
          have hcol := Nat.card_congr (coloringEquiv hadj q)
          rw [Nat.card_sum] at hcol
          rw [Polynomial.eval_sub, hP_del_col q, hP_con_col q, hcol]
          push_cast; ring
        · have hV : Fintype.card V = Fintype.card {w : V // w ≠ v} + 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
            have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
            omega
          have hao := Nat.card_congr (aoEquiv hadj)
          rw [Nat.card_sum] at hao
          rw [Polynomial.eval_sub, mul_sub, hP_del_ao, hV, pow_succ, mul_assoc,
            show (-1 : ℤ) * P_con.eval (-1) = -(P_con.eval (-1)) by ring, mul_neg, sub_neg_eq_add,
            hP_con_ao, hao]
          push_cast; ring

end Stanley

section PathComplColorings

/-- Falling factorial polynomial `X (X - 1) ... (X - r + 1)`. -/
private noncomputable def fallingPoly : ℕ → Polynomial ℤ
  | 0 => 1
  | r + 1 => fallingPoly r * (Polynomial.X - Polynomial.C (r : ℤ))

private lemma fallingPoly_eval_nat (r q : ℕ) :
    (fallingPoly r).eval (q : ℤ) = (q.descFactorial r : ℤ) := by
  induction r with
  | zero => simp [fallingPoly]
  | succ r ih =>
    simp only [fallingPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih, Nat.descFactorial_succ]
    by_cases hr : r ≤ q
    · rw [Nat.cast_mul, Nat.cast_sub hr, mul_comm]
    · have hlt : q < r := Nat.lt_of_not_ge hr
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      simp

private lemma fallingPoly_eval_neg_one (r : ℕ) :
    (fallingPoly r).eval (-1 : ℤ) = (-1 : ℤ) ^ r * (r.factorial : ℤ) := by
  induction r with
  | zero => simp [fallingPoly]
  | succ r ih =>
    simp only [fallingPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ]
    ring

/-- The explicit chromatic polynomial of `(SimpleGraph.pathGraph m)ᶜ`. -/
private noncomputable def pathComplPoly (m : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (m / 2 + 1),
    Polynomial.C (((m - k).choose k : ℕ) : ℤ) * fallingPoly (m - k)

private def pathComplCount (m q : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m / 2 + 1), (m - k).choose k * q.descFactorial (m - k)

private lemma pathComplPoly_eval_nat (m q : ℕ) :
    (pathComplPoly m).eval (q : ℤ) = (pathComplCount m q : ℤ) := by
  simp only [pathComplPoly, pathComplCount, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, fallingPoly_eval_nat, Nat.cast_sum, Nat.cast_mul]

private lemma pathComplCount_eq_sum_of_le {m q N : ℕ} (hN : m / 2 + 1 ≤ N) :
    pathComplCount m q = ∑ k ∈ Finset.range N, (m - k).choose k * q.descFactorial (m - k) := by
  unfold pathComplCount
  apply Finset.sum_subset (Finset.range_mono hN)
  intro k _ hk
  rw [Finset.mem_range] at hk
  have hlt : m - k < k := by omega
  rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]

private lemma succ_mul_descFactorial (q r : ℕ) :
    (q + 1) * q.descFactorial r = (q + 1).descFactorial (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.add_sub_add_right]
    calc (q + 1) * ((q - r) * q.descFactorial r)
        = (q - r) * ((q + 1) * q.descFactorial r) := by ring
      _ = (q - r) * (q + 1).descFactorial (r + 1) := by rw [ih]

private lemma pathComplCount_recurrence (m q : ℕ) :
    pathComplCount (m + 2) (q + 1) =
      (q + 1) * pathComplCount (m + 1) q + (q + 1) * pathComplCount m q := by
  rw [pathComplCount_eq_sum_of_le (N := m + 3) (by omega),
    pathComplCount_eq_sum_of_le (N := m + 3) (by omega),
    pathComplCount_eq_sum_of_le (N := m + 2) (by omega)]
  rw [Finset.sum_range_succ' _ (m + 2), Finset.sum_range_succ' _ (m + 2)]
  simp only [Nat.sub_zero, Nat.choose_zero_right, one_mul, mul_add, Finset.mul_sum]
  rw [succ_mul_descFactorial q (m + 1)]
  have hsum :
      ∑ k ∈ Finset.range (m + 2),
        (m + 2 - (k + 1)).choose (k + 1) * (q + 1).descFactorial (m + 2 - (k + 1)) =
      ∑ k ∈ Finset.range (m + 2),
        (q + 1) * ((m + 1 - (k + 1)).choose (k + 1) * q.descFactorial (m + 1 - (k + 1))) +
      ∑ k ∈ Finset.range (m + 2),
        (q + 1) * ((m - k).choose k * q.descFactorial (m - k)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hkm : k ≤ m
    · have h1 : m + 2 - (k + 1) = (m - k) + 1 := by omega
      have h2 : m + 1 - (k + 1) = m - k := by omega
      rw [h1, h2, Nat.choose_succ_succ, ← succ_mul_descFactorial]
      ring
    · have hk1 : k = m + 1 := by omega
      subst hk1
      simp
  rw [hsum]
  ring

private lemma pathComplCount_zero_colors (m : ℕ) :
    pathComplCount (m + 1) 0 = 0 := by
  unfold pathComplCount
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_range] at hk
  have hpos : 0 < m + 1 - k := by omega
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hpos, mul_zero]

private lemma pathGraph_compl_adj (m : ℕ) (i j : Fin m) :
    (SimpleGraph.pathGraph m)ᶜ.Adj i j ↔
      i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val := by
  rw [SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj]
  tauto

private def extInl {m q : ℕ} (col : Fin q)
    (c : (SimpleGraph.pathGraph (m + 1))ᶜ.Coloring {x : Fin q // x ≠ col}) :
    (SimpleGraph.pathGraph (m + 2))ᶜ.Coloring (Fin q) :=
  SimpleGraph.Coloring.mk
    (fun i => if hi : i.val < m + 1 then (c ⟨i.val, hi⟩).val else col)
    (by
      intro i j hij
      rw [pathGraph_compl_adj] at hij
      split_ifs with hi hj hj
      · have hadj : (SimpleGraph.pathGraph (m + 1))ᶜ.Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
          rw [pathGraph_compl_adj]
          exact ⟨by simpa [Fin.ext_iff] using hij.1, hij.2.1, hij.2.2⟩
        intro heq
        exact c.valid hadj (Subtype.ext heq)
      · exact (c ⟨i.val, hi⟩).property
      · exact (c ⟨j.val, hj⟩).property.symm
      · exfalso; apply hij.1; apply Fin.ext; omega)

private def extInr {m q : ℕ} (col : Fin q)
    (c : (SimpleGraph.pathGraph m)ᶜ.Coloring {x : Fin q // x ≠ col}) :
    (SimpleGraph.pathGraph (m + 2))ᶜ.Coloring (Fin q) :=
  SimpleGraph.Coloring.mk
    (fun i => if hi : i.val < m then (c ⟨i.val, hi⟩).val else col)
    (by
      intro i j hij
      rw [pathGraph_compl_adj] at hij
      split_ifs with hi hj hj
      · have hadj : (SimpleGraph.pathGraph m)ᶜ.Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
          rw [pathGraph_compl_adj]
          exact ⟨by simpa [Fin.ext_iff] using hij.1, hij.2.1, hij.2.2⟩
        intro heq
        exact c.valid hadj (Subtype.ext heq)
      · exact (c ⟨i.val, hi⟩).property
      · exact (c ⟨j.val, hj⟩).property.symm
      · exfalso
        have hi' : i.val = m ∨ i.val = m + 1 := by omega
        have hj' : j.val = m ∨ j.val = m + 1 := by omega
        rcases hi' with h1 | h1 <;> rcases hj' with h2 | h2
        · exact hij.1 (Fin.ext (h1.trans h2.symm))
        · exact hij.2.1 (by omega)
        · exact hij.2.2 (by omega)
        · exact hij.1 (Fin.ext (h1.trans h2.symm)))

/-- Recurrence bijection for proper `q`-colorings of `(SimpleGraph.pathGraph (m + 2))ᶜ`. -/
private noncomputable def pathComplColoringEquiv (m q : ℕ) :
    (SimpleGraph.pathGraph (m + 2))ᶜ.Coloring (Fin q) ≃
      (col : Fin q) ×
        ((SimpleGraph.pathGraph (m + 1))ᶜ.Coloring {x : Fin q // x ≠ col} ⊕
         (SimpleGraph.pathGraph m)ᶜ.Coloring {x : Fin q // x ≠ col}) := by
  let last : Fin (m + 2) := ⟨m + 1, by omega⟩
  let prev : Fin (m + 2) := ⟨m, by omega⟩
  let cast1 : Fin (m + 1) → Fin (m + 2) := Fin.castSucc
  let cast2 : Fin m → Fin (m + 2) := fun i => ⟨i.val, by omega⟩
  refine
    { toFun := fun c =>
        if h : c last = c prev then
          ⟨c last, Sum.inr (SimpleGraph.Coloring.mk
            (fun i => ⟨c (cast2 i), by
              intro heq
              have hadj : (SimpleGraph.pathGraph (m + 2))ᶜ.Adj (cast2 i) last := by
                rw [pathGraph_compl_adj]
                refine ⟨by simp [Fin.ext_iff, cast2, last]; omega, by simp [cast2, last]; omega,
                  by simp [cast2, last]; omega⟩
              exact c.valid hadj heq⟩)
            (by
              intro i j hij
              rw [pathGraph_compl_adj] at hij
              have hadj : (SimpleGraph.pathGraph (m + 2))ᶜ.Adj (cast2 i) (cast2 j) := by
                rw [pathGraph_compl_adj]
                exact ⟨by simpa [Fin.ext_iff, cast2] using hij.1, hij.2.1, hij.2.2⟩
              intro heq
              exact c.valid hadj (congrArg Subtype.val heq)))⟩
        else
          ⟨c last, Sum.inl (SimpleGraph.Coloring.mk
            (fun i => ⟨c (cast1 i), by
              intro heq
              by_cases hi : i.val = m
              · have h1 : cast1 i = prev := Fin.ext hi
                rw [h1] at heq
                exact h heq.symm
              · have hadj : (SimpleGraph.pathGraph (m + 2))ᶜ.Adj (cast1 i) last := by
                  rw [pathGraph_compl_adj]
                  refine ⟨by simp [Fin.ext_iff, cast1, last]; omega,
                    by simp [cast1, last]; omega, by simp [cast1, last]; omega⟩
                exact c.valid hadj heq⟩)
            (by
              intro i j hij
              rw [pathGraph_compl_adj] at hij
              have hadj : (SimpleGraph.pathGraph (m + 2))ᶜ.Adj (cast1 i) (cast1 j) := by
                rw [pathGraph_compl_adj]
                exact ⟨by simpa [Fin.ext_iff, cast1] using hij.1, hij.2.1, hij.2.2⟩
              intro heq
              exact c.valid hadj (congrArg Subtype.val heq)))⟩
      invFun := fun ⟨col, s⟩ =>
        match s with
        | Sum.inl c => extInl col c
        | Sum.inr c => extInr col c
      left_inv := ?_
      right_inv := ?_ }
  · intro c
    dsimp only
    by_cases h : c last = c prev
    · rw [dif_pos h]
      apply DFunLike.ext; intro i
      change (if hi : i.val < m then c ⟨i.val, by omega⟩ else c last) = c i
      split_ifs with hi
      · rfl
      · by_cases hi' : i.val = m
        · have : i = prev := Fin.ext hi'
          rw [this, h]
        · have : i = last := Fin.ext (by dsimp [last]; omega)
          rw [this]
    · rw [dif_neg h]
      apply DFunLike.ext; intro i
      change (if hi : i.val < m + 1 then c ⟨i.val, by omega⟩ else c last) = c i
      split_ifs with hi
      · rfl
      · have : i = last := Fin.ext (by dsimp [last]; omega)
        rw [this]
  · rintro ⟨col, c | c⟩
    · dsimp only
      have hlast : extInl col c last = col := by
        change (if hi : last.val < m + 1 then (c ⟨last.val, hi⟩).val else col) = col
        simp [last]
      have hprev : extInl col c prev = (c ⟨m, by omega⟩).val := by
        change (if hi : prev.val < m + 1 then (c ⟨prev.val, hi⟩).val else col) = _
        simp [prev]
      have hne : extInl col c last ≠ extInl col c prev := by
        rw [hlast, hprev]
        exact (c ⟨m, by omega⟩).property.symm
      rw [dif_neg hne]
      have hsigma : ∀ (col' : Fin q) (_ : col' = col)
          (c' : (SimpleGraph.pathGraph (m + 1))ᶜ.Coloring {x : Fin q // x ≠ col'}),
          (∀ i, (c' i).val = (c i).val) →
          (⟨col', Sum.inl c'⟩ : (col : Fin q) ×
            ((SimpleGraph.pathGraph (m + 1))ᶜ.Coloring {x : Fin q // x ≠ col} ⊕
             (SimpleGraph.pathGraph m)ᶜ.Coloring {x : Fin q // x ≠ col})) = ⟨col, Sum.inl c⟩ := by
        rintro _ rfl c' hc'
        congr 1; congr 1; apply DFunLike.ext; intro i; exact Subtype.ext (hc' i)
      refine hsigma _ hlast _ (fun i => ?_)
      change (if hi : i.val < m + 1 then (c ⟨i.val, hi⟩).val else col) = (c i).val
      simp [i.isLt]
    · dsimp only
      have hlast : extInr col c last = col := by
        change (if hi : last.val < m then (c ⟨last.val, hi⟩).val else col) = col
        simp [last]
      have hprev : extInr col c prev = col := by
        change (if hi : prev.val < m then (c ⟨prev.val, hi⟩).val else col) = col
        simp [prev]
      have heq : extInr col c last = extInr col c prev := hlast.trans hprev.symm
      rw [dif_pos heq]
      have hsigma : ∀ (col' : Fin q) (_ : col' = col)
          (c' : (SimpleGraph.pathGraph m)ᶜ.Coloring {x : Fin q // x ≠ col'}),
          (∀ i, (c' i).val = (c i).val) →
          (⟨col', Sum.inr c'⟩ : (col : Fin q) ×
            ((SimpleGraph.pathGraph (m + 1))ᶜ.Coloring {x : Fin q // x ≠ col} ⊕
             (SimpleGraph.pathGraph m)ᶜ.Coloring {x : Fin q // x ≠ col})) = ⟨col, Sum.inr c⟩ := by
        rintro _ rfl c' hc'
        congr 1; congr 1; apply DFunLike.ext; intro i; exact Subtype.ext (hc' i)
      refine hsigma _ hlast _ (fun i => ?_)
      change (if hi : i.val < m then (c ⟨i.val, hi⟩).val else col) = (c i).val
      simp [i.isLt]

private lemma card_coloring_congr_colors {V α β : Type} (G : SimpleGraph V) (e : α ≃ β) :
    Nat.card (G.Coloring α) = Nat.card (G.Coloring β) := by
  apply Nat.card_congr
  exact
    { toFun := fun c => SimpleGraph.Coloring.mk (e ∘ c) (fun h => by
        intro heq; exact c.valid h (e.injective heq))
      invFun := fun c => SimpleGraph.Coloring.mk (e.symm ∘ c) (fun h => by
        intro heq; exact c.valid h (e.symm.injective heq))
      left_inv := fun c => by ext x; change e.symm (e (c x)) = c x; simp
      right_inv := fun c => by ext x; change e (e.symm (c x)) = c x; simp }

private lemma card_pathCompl_coloring (m : ℕ) :
    ∀ q : ℕ, Nat.card ((SimpleGraph.pathGraph m)ᶜ.Coloring (Fin q)) = pathComplCount m q := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro q
    match m with
    | 0 =>
      have huniq : Unique ((SimpleGraph.pathGraph 0)ᶜ.Coloring (Fin q)) :=
        { default := SimpleGraph.Coloring.mk (fun i => i.elim0) (fun {v} => v.elim0)
          uniq := fun c => by ext i; exact i.elim0 }
      rw [Nat.card_unique]
      simp [pathComplCount]
    | 1 =>
      have heq : (SimpleGraph.pathGraph 1)ᶜ.Coloring (Fin q) ≃ Fin q :=
        { toFun := fun c => c ⟨0, by omega⟩
          invFun := fun col => SimpleGraph.Coloring.mk (fun _ => col) (by
            intro i j hij
            exact absurd (Fin.ext (by omega)) (SimpleGraph.ne_of_adj _ hij))
          left_inv := fun c => by
            ext i
            have : i = ⟨0, by omega⟩ := Fin.ext (by omega)
            rw [this]; rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]
      simp [pathComplCount]
    | m + 2 =>
      cases q with
      | zero =>
        rw [pathComplCount_zero_colors (m + 1)]
        have : IsEmpty ((SimpleGraph.pathGraph (m + 2))ᶜ.Coloring (Fin 0)) :=
          ⟨fun c => (c ⟨0, by omega⟩).elim0⟩
        simp
      | succ q =>
        rw [Nat.card_congr (pathComplColoringEquiv m (q + 1))]
        rw [Nat.card_sigma]
        have hterm : ∀ col : Fin (q + 1),
            Nat.card ((SimpleGraph.pathGraph (m + 1))ᶜ.Coloring {x : Fin (q + 1) // x ≠ col} ⊕
              (SimpleGraph.pathGraph m)ᶜ.Coloring {x : Fin (q + 1) // x ≠ col}) =
            pathComplCount (m + 1) q + pathComplCount m q := by
          intro col
          have hsub : Fintype.card {x : Fin (q + 1) // x ≠ col} = q := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
            omega
          have e : {x : Fin (q + 1) // x ≠ col} ≃ Fin q := Fintype.equivFinOfCardEq hsub
          have : Finite ((SimpleGraph.pathGraph (m + 1))ᶜ.Coloring {x : Fin (q + 1) // x ≠ col}) :=
            Finite.of_injective (fun c => (c : Fin (m + 1) → {x : Fin (q + 1) // x ≠ col}))
              (fun _ _ h => DFunLike.coe_injective h)
          have : Finite ((SimpleGraph.pathGraph m)ᶜ.Coloring {x : Fin (q + 1) // x ≠ col}) :=
            Finite.of_injective (fun c => (c : Fin m → {x : Fin (q + 1) // x ≠ col}))
              (fun _ _ h => DFunLike.coe_injective h)
          rw [Nat.card_sum, card_coloring_congr_colors _ e, card_coloring_congr_colors _ e,
            ih (m + 1) (by omega) q, ih m (by omega) q]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          pathComplCount_recurrence]
        ring

private lemma poly_eq_of_eval_nat_eq {P Q : Polynomial ℤ}
    (h : ∀ q : ℕ, P.eval (q : ℤ) = Q.eval (q : ℤ)) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let s : Finset ℤ := (Finset.range ((P - Q).natDegree + 1)).image (Nat.cast : ℕ → ℤ)
  have hs_card : s.card = (P - Q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hs_sub : s ⊆ (P - Q).roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨q, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h q, sub_self]
  have hle := Finset.card_le_card hs_sub
  have hle2 : (P - Q).roots.toFinset.card ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
  have hle3 : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
  omega

end PathComplColorings

theorem main_proof : ∀ n : ℕ, (acyclicOrientations (n + 1) : ℤ) = a n := by
  intro n
  classical
  obtain ⟨P, hP_col, hP_ao⟩ := stanley_theorem _ (SimpleGraph.pathGraph (n + 1))ᶜ rfl
  have hP_eq : P = pathComplPoly (n + 1) := by
    apply poly_eq_of_eval_nat_eq
    intro q
    rw [hP_col q, card_pathCompl_coloring (n + 1) q, pathComplPoly_eval_nat]
  rw [acyclicOrientations, ← hP_ao, hP_eq, Fintype.card_fin]
  simp only [pathComplPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    fallingPoly_eval_neg_one, Finset.mul_sum, a]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hsub : n + 1 - k = n - k + 1 := by omega
  rw [hsub]
  have hpow : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n - k + 1) = (-1 : ℤ) ^ k := by
    rw [← pow_add, show n + 1 + (n - k + 1) = 2 * (n - k + 1) + k by omega, pow_add, pow_mul]
    simp
  calc (-1 : ℤ) ^ (n + 1) *
        ((((n - k + 1).choose k : ℕ) : ℤ) * ((-1 : ℤ) ^ (n - k + 1) * ((n - k + 1).factorial : ℤ)))
      = (((n - k + 1).choose k : ℕ) : ℤ) *
        ((-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n - k + 1)) * ((n - k + 1).factorial : ℤ) := by ring
    _ = ((n - k + 1).choose k : ℤ) * (-1) ^ k * ((n - k + 1).factorial : ℤ) := by rw [hpow]

end OMA.A013999Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a013999.main :=
  OMA.A013999Proof.main_proof
