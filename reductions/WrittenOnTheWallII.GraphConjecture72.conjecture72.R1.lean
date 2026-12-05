import FormalConjectures.WrittenOnTheWallII.GraphConjecture72

-- Reduction WrittenOnTheWallII.GraphConjecture72.conjecture72.R1
-- Credit: @DiscoCharlie

/-!
# Universe Lowering, Ceiling Elimination, and $K_2$ Tree Bound for WOWII Conjecture 72

1. Lowers an arbitrary finite nontrivial vertex type `α : Type u` to canonical `Fin n` ($n \ge 2$)
   by transporting `averageEccentricity`, `indepNeighborsCard`, and `largestInducedTreeSize`
   across `α ≃ Fin n`.
2. Eliminates the ceiling `⌈...⌉` via the exact equivalence
   `(⌈x⌉ : ℝ) ≤ (k : ℝ) ↔ x ≤ (k : ℝ)` for integer `k = largestInducedTreeSize G`.
3. Proves the unconditional lower bound `2 ≤ largestInducedTreeSize G` for every connected graph
   on $n \ge 2$ vertices (any edge induces a $2$-vertex tree).
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture72_conjecture72_R1

open SimpleGraph WrittenOnTheWallII.GraphConjecture72

private lemma iso_edist_eq {α : Type*} {β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) (u v : α) : G.edist u v = H.edist (e u) (e v) := by
  unfold SimpleGraph.edist
  apply le_antisymm
  · refine le_iInf fun p => ?_
    let hp' : G.Walk u v := (p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)
    have hlen : hp'.length = p.length := by
      simp [hp']
    calc ⨅ q : G.Walk u v, (q.length : ℕ∞)
        ≤ (hp'.length : ℕ∞) := iInf_le (fun q : G.Walk u v => (q.length : ℕ∞)) hp'
      _ = (p.length : ℕ∞) := by rw [hlen]
  · refine le_iInf fun p => ?_
    calc ⨅ q : H.Walk (e u) (e v), (q.length : ℕ∞)
        ≤ ((p.map e.toHom).length : ℕ∞) := iInf_le (fun q : H.Walk (e u) (e v) => (q.length : ℕ∞)) (p.map e.toHom)
      _ = (p.length : ℕ∞) := by simp

private lemma iso_eccent_eq {α : Type*} {β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) (v : α) : G.eccent v = H.eccent (e v) := by
  unfold SimpleGraph.eccent
  apply le_antisymm
  · refine iSup_le fun w => ?_
    rw [iso_edist_eq e v w]
    exact le_iSup (fun y => H.edist (e v) y) (e w)
  · refine iSup_le fun y => ?_
    have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
    rw [hy, ← iso_edist_eq e v (e.symm y)]
    exact le_iSup (fun w => G.edist v w) (e.symm y)

private lemma iso_averageEccentricity_eq {α : Type*} {β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) :
    averageEccentricity G = averageEccentricity H := by
  unfold averageEccentricity
  rw [Fintype.card_congr e.toEquiv]
  congr 1
  exact_mod_cast Fintype.sum_equiv e.toEquiv (fun v => (G.eccent v).toNat)
    (fun w => (H.eccent w).toNat) fun v => by rw [iso_eccent_eq e v]; rfl

private lemma iso_isNIndepSet_mp {α : Type*} {β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) {n : ℕ} {s : Finset α} (hs : G.IsNIndepSet n s) :
    H.IsNIndepSet n (s.map e.toEquiv.toEmbedding) := by
  refine ⟨?_, by rw [Finset.card_map, hs.2]⟩
  intro x hx y hy hxy hadj
  rw [Finset.coe_map, Set.mem_image] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have hab : a ≠ b := fun h => hxy (congrArg e h)
  exact hs.1 ha hb hab ((e.map_rel_iff).mp (by simpa using hadj))

private lemma iso_indepNum_eq {α : Type*} {β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) : G.indepNum = H.indepNum := by
  unfold SimpleGraph.indepNum
  congr 1
  ext n
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s.map e.toEquiv.toEmbedding, iso_isNIndepSet_mp e hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s.map e.symm.toEquiv.toEmbedding, iso_isNIndepSet_mp e.symm hs⟩

private lemma iso_indepNeighborsCard_eq {α : Type*} {β : Type*} {G : SimpleGraph α}
    {H : SimpleGraph β} (e : G ≃g H) (v : α) :
    indepNeighborsCard G v = indepNeighborsCard H (e v) := by
  unfold indepNeighborsCard
  let eN : G.induce (G.neighborSet v) ≃g H.induce (H.neighborSet (e v)) :=
    { toFun := fun x => ⟨e x.1, (e.map_rel_iff).mpr x.2⟩
      invFun := fun y => ⟨e.symm y.1, by
        have h1 : H.Adj (e v) (e (e.symm y.1)) := by
          rw [e.apply_symm_apply]
          exact y.2
        exact (e.map_rel_iff).mp h1⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := by intro a b; exact e.map_rel_iff }
  exact iso_indepNum_eq eN

private lemma iso_isTree_mp {α : Type*} {β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) (ht : G.IsTree) : H.IsTree := by
  haveI : Nonempty β := ht.isConnected.nonempty.map e
  refine ⟨?_, ?_⟩
  · refine SimpleGraph.Connected.mk fun x y => ?_
    obtain ⟨p⟩ := ht.isConnected (e.symm x) (e.symm y)
    have h1 := (p.map e.toHom).reachable
    simpa using h1
  · intro x c hc
    have hmap : (c.map e.symm.toHom).IsCycle := hc.map e.symm.injective
    exact ht.isAcyclic _ hmap

private lemma iso_map_tree {α : Type*} {β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : G ≃g H) (s : Finset α) (hs : (G.induce (s : Set α)).IsTree) :
    (H.induce ((s.map f.toEquiv.toEmbedding : Finset β) : Set β)).IsTree := by
  let es : G.induce (s : Set α) ≃g H.induce ((s.map f.toEquiv.toEmbedding : Finset β) : Set β) :=
    { toFun := fun x => ⟨f x.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩)⟩
      invFun := fun y => ⟨f.symm y.1, by
        have hy := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
        obtain ⟨a, ha, hay⟩ := hy
        have : f.symm y.1 = a := by simpa [← hay] using f.symm_apply_apply a
        exact Finset.mem_coe.mpr (this ▸ ha)⟩
      left_inv := fun x => Subtype.ext (f.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (f.apply_symm_apply y.1)
      map_rel_iff' := by intro a b; exact f.map_rel_iff }
  exact iso_isTree_mp es hs

private lemma iso_largestInducedTreeSize_eq {α : Type*} {β : Type*} {G : SimpleGraph α}
    {H : SimpleGraph β} (e : G ≃g H) :
    largestInducedTreeSize G = largestInducedTreeSize H := by
  unfold largestInducedTreeSize
  congr 1
  ext n
  constructor
  · rintro ⟨s, rfl, hs⟩
    exact ⟨s.map e.toEquiv.toEmbedding, Finset.card_map _, iso_map_tree e s hs⟩
  · rintro ⟨s, rfl, hs⟩
    exact ⟨s.map e.symm.toEquiv.toEmbedding, Finset.card_map _, iso_map_tree e.symm s hs⟩

/--
Ceiling-free equivalence and `2 ≤ largestInducedTreeSize G` bound on canonical connected graphs
on `Fin n` with $n \ge 2$.
-/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (h : G.Connected),
    letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    2 ≤ largestInducedTreeSize G ∧
    ((⌈averageEccentricity G +
        (((Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp) : ℕ) : ℝ) / 3⌉ : ℝ) ≤
      (largestInducedTreeSize G : ℝ) ↔
     averageEccentricity G +
        (((Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp) : ℕ) : ℝ) / 3 ≤
      (largestInducedTreeSize G : ℝ))

/--
Remaining open WOWII Conjecture 72 on `Fin n` ($n \ge 2$) without universe polymorphism or
ceiling: $\operatorname{ecc}_{\mathrm{avg}}(G) + \frac{1}{3}\max_v \lambda(v) \le \operatorname{tree}(G)$.
-/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (h : G.Connected),
    letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    2 ≤ largestInducedTreeSize G →
    averageEccentricity G +
      (((Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp) : ℕ) : ℝ) / 3 ≤
    (largestInducedTreeSize G : ℝ)

theorem main : H1 → H2 → type_of% @WrittenOnTheWallII.GraphConjecture72.conjecture72 := by
  intro h1 h2 α _ _ hnt G hconn
  set n := Fintype.card α
  have hn : 2 ≤ n := by
    have : 1 < Fintype.card α := Fintype.one_lt_card
    omega
  let e : α ≃ Fin n := Fintype.equivFin α
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := by intro a b; simp [G'] }
  have hconn' : G'.Connected := by
    refine SimpleGraph.Connected.mk fun x y => ?_
    obtain ⟨p⟩ := hconn (e.symm x) (e.symm y)
    have h1 := (p.map iso.toHom).reachable
    simpa [iso] using h1
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hmax_eq :
      (Finset.univ.image (fun v : α => indepNeighborsCard G v)).max' (by simp) =
      (Finset.univ.image (fun w : Fin n => indepNeighborsCard G' w)).max' (by simp) := by
    congr 1
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨e v, (iso_indepNeighborsCard_eq iso v).symm⟩
    · rintro ⟨w, rfl⟩
      refine ⟨e.symm w, ?_⟩
      have := iso_indepNeighborsCard_eq iso (e.symm w)
      simpa [iso] using this
  have hstep := (h1 n hn G' hconn').2.mpr (h2 n hn G' hconn' (h1 n hn G' hconn').1)
  dsimp only
  rw [iso_averageEccentricity_eq iso, hmax_eq, iso_largestInducedTreeSize_eq iso]
  exact hstep

end OMA.R_WrittenOnTheWallII_GraphConjecture72_conjecture72_R1
