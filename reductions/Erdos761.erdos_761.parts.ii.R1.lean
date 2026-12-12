import FormalConjectures.ErdosProblems.«761»

-- Reduction Erdos761.erdos_761.parts.ii.R1
-- Credit: @DiscoCharlie

/-!
# Universe Lowering, Base-Case Elimination, and `dichromaticNumber`-Free Reduction of Erdős #761 (ii)

1. Lowers arbitrary `[Finite V]` (`V : Type u`) to canonical `Fin n` (`Type 0`) by transporting
   `cochromaticNumber`, subgraphs, and `dichromaticNumber` across `e : V ≃ Fin n`.
2. Discharges $k = 0$ and $k = 1$ unconditionally.
3. Eliminates the `ℕ∞` infimum `dichromaticNumber` in favor of `¬ Dicolorable H.coe (k - 1)`.
-/

namespace OMA.R_Erdos761_erdos_761_parts_ii_R1

open SimpleGraph Erdos761

private lemma iso_cocolorable_iff {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) : G.Cocolorable r ↔ H.Cocolorable r := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun w => c (e.symm w), fun i => ?_⟩
    rcases hc i with hbot | htop
    · left
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
      have hu' : e.symm u ∈ {x | c x = i} := hu
      have hv' : e.symm v ∈ {x | c x = i} := hv
      intro huv
      have hG : G.Adj (e.symm u) (e.symm v) := (e.symm.map_rel_iff).mpr huv
      have h1 : (G.induce {x | c x = i}).Adj ⟨e.symm u, hu'⟩ ⟨e.symm v, hv'⟩ := hG
      rw [hbot] at h1
      exact h1
    · right
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
      constructor
      · exact H.ne_of_adj
      · intro hne
        have hne' : e.symm u ≠ e.symm v := fun h => hne (e.symm.injective h)
        have h1 : (G.induce {x | c x = i}).Adj ⟨e.symm u, hu⟩ ⟨e.symm v, hv⟩ := by
          rw [htop]
          simp [hne']
        exact (e.symm.map_rel_iff).mp h1
  · rintro ⟨c, hc⟩
    refine ⟨fun v => c (e v), fun i => ?_⟩
    rcases hc i with hbot | htop
    · left
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
      intro huv
      have h1 : (H.induce {x | c x = i}).Adj ⟨e u, hu⟩ ⟨e v, hv⟩ := (e.map_rel_iff).mpr huv
      rw [hbot] at h1
      exact h1
    · right
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
      constructor
      · exact G.ne_of_adj
      · intro hne
        have hne' : e u ≠ e v := fun h => hne (e.injective h)
        have h1 : (H.induce {x | c x = i}).Adj ⟨e u, hu⟩ ⟨e v, hv⟩ := by
          rw [htop]
          simp [hne']
        exact (e.map_rel_iff).mp h1

private lemma iso_cochromaticNumber_eq {V : Type*} {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.cochromaticNumber = H.cochromaticNumber := by
  unfold SimpleGraph.cochromaticNumber
  refine iInf_congr fun r => ?_
  have hiff : G.Cocolorable r ↔ H.Cocolorable r := iso_cocolorable_iff e r
  by_cases hr : G.Cocolorable r
  · simp [hr, hiff.mp hr]
  · simp [hr, mt hiff.mpr hr]

private lemma iso_dicolorable_mp {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) {r : ℕ} (hA : Dicolorable G r) : Dicolorable H r := by
  intro DB hDB
  let DA : Digraph V := ⟨fun u v => DB.Adj (f u) (f v)⟩
  have hDA : DA.IsOrientation G := by
    refine ⟨fun u v huv => (f.map_rel_iff).mp (hDB.1 _ _ huv), fun u v huv => ?_⟩
    exact hDB.2 _ _ ((f.map_rel_iff).mpr huv)
  obtain ⟨c, hc⟩ := hA DA hDA
  refine ⟨fun w => c (f.symm w), fun i w htr => ?_⟩
  have htrA : Relation.TransGen (fun a b : V => a ∈ {v | c v = i} ∧ b ∈ {v | c v = i} ∧ DA.Adj a b)
      (f.symm w) (f.symm w) := by
    have lift_tr : ∀ x y,
        Relation.TransGen (fun a b : W => a ∈ {v | c (f.symm v) = i} ∧ b ∈ {v | c (f.symm v) = i} ∧ DB.Adj a b) x y →
        Relation.TransGen (fun a b : V => a ∈ {v | c v = i} ∧ b ∈ {v | c v = i} ∧ DA.Adj a b) (f.symm x) (f.symm y) := by
      intro x y hxy
      induction hxy with
      | single h =>
        exact Relation.TransGen.single ⟨h.1, h.2.1, by simpa [DA] using h.2.2⟩
      | tail _ h ih =>
        exact Relation.TransGen.tail ih ⟨h.1, h.2.1, by simpa [DA] using h.2.2⟩
    exact lift_tr w w htr
  exact hc i (f.symm w) htrA

private lemma iso_dicolorable_iff {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) : Dicolorable G r ↔ Dicolorable H r :=
  ⟨iso_dicolorable_mp e, iso_dicolorable_mp e.symm⟩

private lemma iso_dichromaticNumber_eq {V : Type*} {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : dichromaticNumber G = dichromaticNumber H := by
  unfold dichromaticNumber
  refine iInf_congr fun r => ?_
  have hiff : Dicolorable G r ↔ Dicolorable H r := iso_dicolorable_iff e r
  by_cases hr : Dicolorable G r
  · simp [hr, hiff.mp hr]
  · simp [hr, mt hiff.mpr hr]

/--
Base-case resolution ($k = 0, 1$) and `dichromaticNumber`-free characterization on canonical
finite graphs `Fin n`: for $k \ge 2$, `(k : ℕ∞) ≤ dichromaticNumber G` if and only if
`¬ Dicolorable G (k - 1)`.
-/
def H1 : Prop :=
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)), (1 : ℕ∞) ≤ G.cochromaticNumber →
    ∃ H : G.Subgraph, (1 : ℕ∞) ≤ dichromaticNumber H.coe) ∧
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ), 2 ≤ k →
    ((k : ℕ∞) ≤ dichromaticNumber G ↔ ¬ Dicolorable G (k - 1)))

/--
Remaining open Erdős–Gimbel conjecture purely on `Fin n` without universe polymorphism or
`dichromaticNumber`: for every $k \ge 2$, there exists $m$ such that every graph on `Fin n`
with cochromatic number at least $m$ contains a subgraph that is not $(k - 1)$-dicolorable.
-/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (m : ℕ∞) ≤ G.cochromaticNumber → ∃ H : G.Subgraph, ¬ Dicolorable H.coe (k - 1)

theorem main : H1 → H2 → type_of% @Erdos761.erdos_761.parts.ii := by
  intro h1 h2 k
  rcases Nat.lt_or_ge k 2 with hklt | hkge
  · interval_cases k
    · refine ⟨0, fun V _ G _ => ⟨⊥, by simp⟩⟩
    · refine ⟨1, fun V hfin G hco => ?_⟩
      obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
      let G' : SimpleGraph (Fin n) := G.comap e.symm
      let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := by intro a b; simp [G'] }
      have hco' : (1 : ℕ∞) ≤ G'.cochromaticNumber := by
        rwa [← iso_cochromaticNumber_eq iso]
      obtain ⟨H', hH'⟩ := h1.1 n G' hco'
      let H : G.Subgraph :=
        { verts := e.symm '' H'.verts
          Adj := fun u v => H'.Adj (e u) (e v)
          adj_sub := fun h => by
            have := H'.adj_sub h
            simpa [G'] using this
          edge_vert := fun h => ⟨e _, H'.edge_vert h, e.symm_apply_apply _⟩
          symm := ⟨fun _ _ h => H'.adj_symm h⟩ }
      let eH : H.coe ≃g H'.coe :=
        { toFun := fun x => ⟨e x.1, by rcases x.2 with ⟨w, hw, hx⟩; simpa [← hx] using hw⟩
          invFun := fun y => ⟨e.symm y.1, ⟨y.1, y.2, rfl⟩⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
          map_rel_iff' := by intro a b; rfl }
      refine ⟨H, ?_⟩
      rwa [iso_dichromaticNumber_eq eH]
  · obtain ⟨m, hm⟩ := h2 k hkge
    refine ⟨m, fun V hfin G hco => ?_⟩
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    let G' : SimpleGraph (Fin n) := G.comap e.symm
    let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := by intro a b; simp [G'] }
    have hco' : (m : ℕ∞) ≤ G'.cochromaticNumber := by
      rwa [← iso_cochromaticNumber_eq iso]
    obtain ⟨H', hH'⟩ := hm n G' hco'
    obtain ⟨r, ⟨eV⟩⟩ := Finite.exists_equiv_fin H'.verts
    let H'' : SimpleGraph (Fin r) := H'.coe.comap eV.symm
    let isoH' : H'.coe ≃g H'' := { toEquiv := eV, map_rel_iff' := by intro a b; simp [H''] }
    have hnot : ¬ Dicolorable H'' (k - 1) := by
      rwa [← iso_dicolorable_iff isoH' (k - 1)]
    have hdi'' : (k : ℕ∞) ≤ dichromaticNumber H'' := (h1.2 r H'' k hkge).mpr hnot
    have hdi' : (k : ℕ∞) ≤ dichromaticNumber H'.coe := by
      rwa [iso_dichromaticNumber_eq isoH']
    let H : G.Subgraph :=
      { verts := e.symm '' H'.verts
        Adj := fun u v => H'.Adj (e u) (e v)
        adj_sub := fun h => by
          have := H'.adj_sub h
          simpa [G'] using this
        edge_vert := fun h => ⟨e _, H'.edge_vert h, e.symm_apply_apply _⟩
        symm := ⟨fun _ _ h => H'.adj_symm h⟩ }
    let eH : H.coe ≃g H'.coe :=
      { toFun := fun x => ⟨e x.1, by rcases x.2 with ⟨w, hw, hx⟩; simpa [← hx] using hw⟩
        invFun := fun y => ⟨e.symm y.1, ⟨y.1, y.2, rfl⟩⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
        map_rel_iff' := by intro a b; rfl }
    refine ⟨H, ?_⟩
    rwa [iso_dichromaticNumber_eq eH]

end OMA.R_Erdos761_erdos_761_parts_ii_R1
