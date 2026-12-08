import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
/-!
# The cubic cage of girth five

Hartsfield and Ringel, *Pearls in Graph Theory*, section 4.2, classify the Petersen
graph as the unique (3, 5)-cage. A shortest pentagon has five distinct exterior
neighbors, and no cycles of length three or four allow any extra spokes. At order
ten, cubic regularity then forces the remaining edges of the pentagram.

The cage and Kneser graph definitions are those in Left to Solve, `mo-257045`.
Source: https://proofits.wordpress.com/wp-content/uploads/2012/09/nora_hartsfield_gerhard_ringel_pearls_in_graph.pdf#page=87
-/
namespace PetersenCage
open SimpleGraph
def petersen : SimpleGraph {s : Finset (Fin 5) // s.card = 2} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1

/-- `G` is a `ν`-regular graph on `Fin n` of girth `g`. -/
def IsRegGirth (ν g n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ _ : DecidableRel G.Adj, G.IsRegularOfDegree ν ∧ G.girth = g

/-- `G` is a `(ν, g)`-cage. -/
def IsCage (ν g n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  IsRegGirth ν g n G ∧ ∀ m < n, ∀ H : SimpleGraph (Fin m), ¬ IsRegGirth ν g m H

private abbrev PV := Fin 5 ⊕ Fin 5

private def pAdj : PV → PV → Prop
  | .inl i, .inl j => j = i+1 ∨ i = j+1
  | .inr i, .inr j => j = i+2 ∨ i = j+2
  | .inl i, .inr j | .inr i, .inl j => i = j

private instance pAdj_dec : DecidableRel pAdj := by
  intro x y
  cases x <;> cases y <;> dsimp [pAdj] <;> infer_instance

private def pentagram : SimpleGraph PV where
  Adj := pAdj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel pentagram.Adj := pAdj_dec

private def petLabel : PV → {s : Finset (Fin 5) // s.card = 2}
  | .inl i => ⟨{i,i+2},by fin_cases i <;> decide⟩
  | .inr i => ⟨{i+3,i+4},by fin_cases i <;> decide⟩

private theorem pentagram_iso_petersen : Nonempty (pentagram ≃g petersen) := by
  have hinj : ∀ x y : PV, petLabel x = petLabel y → x = y := by decide
  have onto : ∀ y, ∃ x : PV, petLabel x = y := by decide
  let e := Equiv.ofBijective petLabel ⟨fun {_ _} => hinj _ _,onto⟩
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  have hc : ∀ x y : PV, (petersen.Adj (petLabel x) (petLabel y)) ↔ pAdj x y := by
    unfold petersen
    decide
  exact fun {x y} => hc x y

set_option maxRecDepth 32768 in
private theorem pentagram_girth : pentagram.girth = 5 := by
  have five : cycleGraph 5 ⊑ pentagram := by
    have edges : ∀ x y : Fin 5, (cycleGraph 5).Adj x y → pAdj (.inl x) (.inl y) := by decide
    exact ⟨⟨⟨Sum.inl, fun {x y} => edges x y⟩,Sum.inl_injective⟩⟩
  obtain ⟨a,w,cyc,len⟩ := (cycleGraph_isContained_iff (by decide : 2 < 5)).mp five
  have upper := girth_le_length cyc
  have hasCycle : ¬pentagram.IsAcyclic := fun h => h w cyc
  obtain ⟨v,u,hu,hl⟩ := exists_girth_eq_length.mpr hasCycle
  have lower := hu.three_le_length
  have three : ¬cycleGraph 3 ⊑ pentagram := by
    rintro ⟨f⟩
    have h : ∀ x y z : PV, pAdj x y → pAdj y z → ¬pAdj z x := by decide
    exact h (f 0) (f 1) (f 2) (f.toHom.map_rel' (show (cycleGraph 3).Adj 0 1 by decide))
      (f.toHom.map_rel' (show (cycleGraph 3).Adj 1 2 by decide))
      (f.toHom.map_rel' (show (cycleGraph 3).Adj 2 0 by decide))
  have four : ¬cycleGraph 4 ⊑ pentagram := by
    rintro ⟨f⟩
    have check : ∀ q : (PV × PV) × (PV × PV),
        ((decide (pAdj q.1.1 q.1.2) && decide (pAdj q.1.2 q.2.1) &&
          decide (pAdj q.2.1 q.2.2) && decide (pAdj q.2.2 q.1.1) &&
          decide (q.1.1 ≠ q.2.1) && decide (q.1.2 ≠ q.2.2)) = false) := by decide +kernel
    have h01 : pAdj (f 0) (f 1) := f.toHom.map_rel' (show (cycleGraph 4).Adj 0 1 by decide)
    have h12 : pAdj (f 1) (f 2) := f.toHom.map_rel' (show (cycleGraph 4).Adj 1 2 by decide)
    have h23 : pAdj (f 2) (f 3) := f.toHom.map_rel' (show (cycleGraph 4).Adj 2 3 by decide)
    have h30 : pAdj (f 3) (f 0) := f.toHom.map_rel' (show (cycleGraph 4).Adj 3 0 by decide)
    have ne02 : f 0 ≠ f 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (f.injective h)
    have ne13 : f 1 ≠ f 3 := fun h => (by decide : (1 : Fin 4) ≠ 3) (f.injective h)
    simpa [h01,h12,h23,h30,ne02,ne13] using check ((f 0,f 1),(f 2,f 3))
  have n3 : u.length ≠ 3 := fun h => three ((cycleGraph_isContained_iff (by decide)).2 ⟨v,u,hu,h⟩)
  have n4 : u.length ≠ 4 := fun h => four ((cycleGraph_isContained_iff (by decide)).2 ⟨v,u,hu,h⟩)
  omega

private theorem petersen_competitor : ∃ H : SimpleGraph (Fin 10), IsRegGirth 3 5 10 H := by
  let e : Fin 10 ≃ PV := (finSumFinEquiv (m := 5) (n := 5)).symm
  let H := pentagram.comap e
  let inst : DecidableRel H.Adj := fun x y => pAdj_dec (e x) (e y)
  refine ⟨H,inst,?_,(Iso.comap e pentagram).girth_eq.trans pentagram_girth⟩
  change ∀ v : Fin 10, H.degree v = 3
  decide
private theorem no_triangle {V : Type*} {G : SimpleGraph V} (h : G.girth = 5)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  have hx : G.IsNClique 3 {a,b,c} := is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩
  obtain ⟨v,w,hw,hlen⟩ := is3Clique_iff_exists_cycle_length_three.mp ⟨_,hx⟩
  have := girth_le_length hw
  omega

private theorem no_square {V : Type*} {G : SimpleGraph V} (h : G.girth = 5)
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) : False := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hw : w.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_,show 3 ≤ 4 by decide⟩
    rw [Walk.isPath_def]
    change [b,c,d,a].Nodup
    simp [hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]
  have hlen : w.length = 4 := rfl
  have := girth_le_length hw
  omega

private theorem outer_copy {V : Type*} {G : SimpleGraph V} (h : G.girth = 5) :
    cycleGraph 5 ⊑ G := by
  have hna : ¬G.IsAcyclic := fun ac => by have := ac.girth_eq_zero; omega
  obtain ⟨a,w,hw,hlen⟩ := G.exists_girth_eq_length.mpr hna
  exact (cycleGraph_isContained_iff (by decide : 2 < 5)).mpr ⟨a,w,hw,by omega⟩

private theorem near_or_common : ∀ i j : Fin 5, i ≠ j →
    (cycleGraph 5).Adj i j ∨ ∃ k, (cycleGraph 5).Adj i k ∧ (cycleGraph 5).Adj j k := by decide

private theorem near_five : ∀ i j : Fin 5, (cycleGraph 5).Adj i j ↔
    j = i+1 ∨ j = i-1 := by decide

private theorem outer_iff {V : Type*} {G : SimpleGraph V} (hg : G.girth = 5)
    (O : (cycleGraph 5).Copy G) (i j : Fin 5) :
    G.Adj (O i) (O j) ↔ (cycleGraph 5).Adj i j := by
  refine ⟨fun h => ?_, O.toHom.map_adj⟩
  by_cases e : i = j
  · subst j
    exact (h.ne rfl).elim
  rcases near_or_common i j e with h' | ⟨k,hik,hjk⟩
  · exact h'
  · exact (no_triangle hg h (O.toHom.map_adj hik) (O.toHom.map_adj hjk)).elim

private theorem third_neighbors {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree 3) (hg : G.girth = 5) (O : (cycleGraph 5).Copy G) :
    ∃ Y : Fin 5 → Fin n, (∀ i, G.Adj (O i) (Y i)) ∧
      (∀ i j, Y i ≠ O j) ∧ Function.Injective Y := by
  have ht (i : Fin 5) : ∃ v, G.Adj (O i) v ∧ ∀ j, v ≠ O j := by
    by_contra! hn
    let S : Finset (Fin n) := {O (i+1), O (i-1)}
    have hs : G.neighborFinset (O i) ⊆ S := by
      intro v hv
      have ha := (G.mem_neighborFinset _ _).mp hv
      obtain ⟨j,rfl⟩ := hn v ha
      rcases (near_five i j).mp ((outer_iff hg O i j).mp ha) with hj|hj
      all_goals simp [S,hj]
    have hcard : (G.neighborFinset (O i)).card = 3 := hr _
    have hsmall : S.card ≤ 2 := Finset.card_le_two
    have hle := Finset.card_le_card hs
    omega
  choose Y hY hout using ht
  refine ⟨Y,hY,hout,?_⟩
  intro i j hij
  by_contra hne
  have hinput := hY i
  have hj : G.Adj (O j) (Y i) := hij ▸ hY j
  rcases near_or_common i j hne with ha|⟨k,hik,hjk⟩
  · exact no_triangle hg (O.toHom.map_adj ha) hinput hj
  · exact no_square hg (fun h => hne (O.injective h)) (hout i k) hinput hj.symm
      (O.toHom.map_adj hjk) (O.toHom.map_adj hik).symm

private theorem cubic_five_chart {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree 3) (hg : G.girth = 5) (hn : n ≤ 10) :
    n = 10 ∧ Nonempty (G ≃g pentagram) := by
  obtain ⟨O⟩ := outer_copy hg
  obtain ⟨Y,hY,hout,hinj⟩ := third_neighbors hr hg O
  let f : PV → Fin n := Sum.elim O Y
  have fi : Function.Injective f := by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (O.injective h)
      | inr j => exact (hout j i h.symm).elim
    | inr i =>
      cases y with
      | inl j => exact (hout i j h).elim
      | inr j => exact congrArg Sum.inr (hinj h)
  have hge := Fintype.card_le_of_injective f fi
  have n10 : n = 10 := le_antisymm hn (by simpa [PV] using hge)
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,by simp [PV,n10]⟩
  let e := Equiv.ofBijective f hbij
  have cross (i j : Fin 5) (h : G.Adj (O i) (Y j)) : i = j := by
    by_contra hne
    rcases near_or_common i j hne with ha | ⟨k,hik,hjk⟩
    · exact no_triangle hg (O.toHom.map_adj ha) h (hY j)
    · exact no_square hg (fun h => hne (O.injective h)) (Ne.symm (hout j k))
        (O.toHom.map_adj hik) (O.toHom.map_adj hjk).symm (hY j) h.symm
  let H := G.comap e
  classical
  have hsub : H ≤ pentagram := by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        have ha := (outer_iff hg O i j).mp h
        exact (by decide : ∀ i j : Fin 5, (cycleGraph 5).Adj i j → pAdj (.inl i) (.inl j)) i j ha
      | inr j => exact cross i j h
    | inr i =>
      cases y with
      | inl j => exact (cross j i h.symm).symm
      | inr j =>
        have hne : i ≠ j := fun h' => h.ne (congrArg Sum.inr h')
        have hfar : ¬(cycleGraph 5).Adj i j := fun ha =>
          no_square hg (Ne.symm (hout j i)) (hout i j) (hY i) h (hY j).symm (O.toHom.map_adj ha).symm
        exact (by decide : ∀ i j : Fin 5, i ≠ j → ¬(cycleGraph 5).Adj i j → pAdj (.inr i) (.inr j)) i j hne hfar
  let iso : H ≃g G := Iso.comap e G
  have hregP : ∀ x : PV, pentagram.degree x = 3 := by decide
  have heq : H = pentagram := by
    ext x y
    have h1 : H.neighborFinset x ⊆ pentagram.neighborFinset x := fun z hz =>
      (pentagram.mem_neighborFinset x z).mpr (hsub ((H.mem_neighborFinset x z).mp hz))
    have h2 : (H.neighborFinset x).card = 3 :=
      (iso.degree_eq x).symm.trans (hr (iso x))
    have h3 : (pentagram.neighborFinset x).card = 3 := hregP x
    have he := Finset.eq_of_subset_of_card_le h1 (by omega)
    rw [← H.mem_neighborFinset, ← pentagram.mem_neighborFinset, he]
  rw [← heq]
  exact ⟨n10,⟨iso.symm⟩⟩

/-- A cubic graph of girth five has at least ten vertices. -/
theorem ten_le_of_cubic_girth_five {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree 3) (hg : G.girth = 5) : 10 ≤ n := by
  by_contra! h
  have h10 := (cubic_five_chart G hr hg h.le).1
  omega

/-- A cubic graph of girth five on at most ten vertices has exactly ten vertices
and is isomorphic to the Kneser graph on the two-element subsets of a five-element set. -/
theorem classify_cubic_girth_five {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree 3) (hg : G.girth = 5) (hn : n ≤ 10) :
    n = 10 ∧ Nonempty (G ≃g petersen) := by
  obtain ⟨hc,⟨i⟩⟩ := cubic_five_chart G hr hg hn
  obtain ⟨j⟩ := pentagram_iso_petersen
  exact ⟨hc,⟨i.trans j⟩⟩

/-- Hartsfield and Ringel's uniqueness theorem for the cubic cage of girth five. -/
theorem classify_cubic_cage {n : ℕ} (G : SimpleGraph (Fin n)) (hc : IsCage 3 5 n G) :
    n = 10 ∧ Nonempty (G ≃g petersen) := by
  obtain ⟨⟨inst,hr,hg⟩,hmin⟩ := hc
  let _ := inst
  apply classify_cubic_girth_five G hr hg
  by_contra! h
  obtain ⟨H,hH⟩ := petersen_competitor
  exact hmin 10 h H hH

/-- There exists a cubic cage of girth five and order ten. -/
theorem cubic_cage_exists : ∃ G : SimpleGraph (Fin 10), IsCage 3 5 10 G := by
  obtain ⟨G,hG⟩ := petersen_competitor
  refine ⟨G,hG,?_⟩
  intro m hm H hH
  obtain ⟨inst,hr,hg⟩ := hH
  let _ := inst
  exact (Nat.not_le_of_gt hm) (ten_le_of_cubic_girth_five H hr hg)

end PetersenCage
