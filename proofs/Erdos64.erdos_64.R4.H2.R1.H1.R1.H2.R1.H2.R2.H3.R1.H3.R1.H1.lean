import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1
import Mathlib

/- Exact three-seed normalization from checked Janus round6/round9 source. -/
namespace R9InitialSeedCertificate
/-! Inline dependency bundle: checked Janus R6/R9 sources; original triple retained. -/

/- Source: ThetaTripleMissingPublic.lean -/


/-! Standalone proof: in the clean theta3/triple case, an uncovered
shortest-cycle turn forces clean theta5 or C32. Full turn coverage remains open. -/


-- Source: .oma/erdos64-round5/overlap/ThetaPublic.lean


/-! Standalone, kernel-checked C12 intersection and clean-theta extraction.
No vertex-transitive Erdos64 case closure is asserted. -/


/-! Source module: CubicDodecagonIntersection.lean -/

/-! Intersections of shortest dodecagons in graphs of maximum degree three.
Only the finite cyclic-membership combinatorics are specialized to length 12.
No two-path uniqueness or transitivity hypothesis is used. -/

namespace CubicDodecagonIntersection
open SimpleGraph
open Fin.NatCast

/-- Distinct paths cannot have total length smaller than the girth. -/
theorem paths_eq_of_add_lt_girth {V : Type*} {G : SimpleGraph V} {g : ℕ}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → g ≤ r.length)
    {x y : V} {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
    (hsmall : p.length + q.length < g) : p = q := by
  by_contra hne
  obtain ⟨v, _, _, r, hr, hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have := hmin v r hr
  omega

private lemma step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide
private lemma prev_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 11) := by decide
private lemma next_prev_ne : ∀ i : Fin 12, i + 1 ≠ i + 11 := by decide

private def forward (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s + (d : Fin 12))
  | 0 => Walk.nil.copy rfl (by simp)
  | d + 1 =>
    (forward s d).concat (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using step_adj (s + (d : Fin 12)))

@[simp] private lemma forward_length (s : Fin 12) (d : ℕ) : (forward s d).length = d := by
  induction d with
  | zero => simp [forward]
  | succ d ih => simp [forward, ih]

private lemma arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
private lemma short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

private theorem exists_short_base_walk (i j : Fin 12) :
    ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
  rcases short_direction i j with hf | hr
  · exact ⟨(forward i (j - i).val).copy rfl (arc_ends i j), by simpa using hf⟩
  · exact ⟨((forward j (i - j).val).copy rfl (arc_ends j i)).reverse, by simpa using hr⟩

private theorem exists_short_walk {V : Type*} {G : SimpleGraph V}
    (C : (cycleGraph 12).Copy G) {x y : V} (hx : x ∈ Set.range C) (hy : y ∈ Set.range C) :
    ∃ p : G.Walk x y, p.length ≤ 6 ∧ ∀ v ∈ p.support, v ∈ Set.range C := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨p, hp⟩ := exists_short_base_walk i j
  refine ⟨p.map C.toHom, by simpa using hp, ?_⟩
  intro v hv
  simp only [Walk.support_map, List.mem_map] at hv
  obtain ⟨k, _, rfl⟩ := hv
  exact ⟨k, rfl⟩

/-- Cubic degree prevents an isolated common vertex of two displayed cycles. -/
theorem common_vertex_has_common_neighbor {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3) (C D : (cycleGraph 12).Copy G)
    (i : Fin 12) (hi : C i ∈ Set.range D) :
    C (i+1) ∈ Set.range D ∨ C (i+11) ∈ Set.range D := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨j, hj⟩ := hi
  have hc : C (i+1) ≠ C (i+11) := fun h => next_prev_ne i (C.injective h)
  have hd : D (j+1) ≠ D (j+11) := fun h => next_prev_ne j (D.injective h)
  have hcn : ∀ k, C (i+1) ≠ D k := by intro k h; exact hn.1 ⟨k, h.symm⟩
  have hcp : ∀ k, C (i+11) ≠ D k := by intro k h; exact hn.2 ⟨k, h.symm⟩
  let N : Finset V := {C (i+1), C (i+11), D (j+1), D (j+11)}
  have hN : N.card = 4 := by simp [N, hc, hd, hcn, hcp]
  have hsub : N ⊆ G.neighborFinset (C i) := by
    intro x hx
    simp only [N, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr (C.toHom.map_rel' (step_adj i))
    · exact (G.mem_neighborFinset _ _).mpr (C.toHom.map_rel' (prev_adj i))
    · rw [← hj]
      exact (G.mem_neighborFinset _ _).mpr (D.toHom.map_rel' (step_adj j))
    · rw [← hj]
      exact (G.mem_neighborFinset _ _).mpr (D.toHom.map_rel' (prev_adj j))
  have hc := Finset.card_le_card hsub
  have hb := hdeg (C i)
  change (G.neighborFinset (C i)).card ≤ 3 at hb
  omega

/-- The support intersection is exactly one consecutive interval with 1--6 edges. -/
def IntervalPattern (p : Fin 12 → Bool) : Prop :=
  ∃ s : Fin 12, ∃ l : Fin 7, 1 ≤ l.val ∧ ∀ i : Fin 12,
    p i = true ↔ (i-s).val ≤ l.val

instance (p : Fin 12 → Bool) : Decidable (IntervalPattern p) := by
  unfold IntervalPattern
  infer_instance

private theorem exists_boundary (p : Fin 12 → Bool)
    (hsome : ∃ i, p i = true) (hmissing : ∃ i, p i = false) :
    ∃ s, p s = true ∧ p (s+11) = false := by
  by_contra hn
  push Not at hn
  have hclosed : ∀ i, p i = true → p (i+11) = true := by
    intro i hi
    exact Bool.eq_true_of_not_eq_false (hn i hi)
  obtain ⟨i, hi⟩ := hsome
  have hstep : ∀ i j : Fin 12, (i-j)+11 = i-(j+1) := by decide
  have hiter : ∀ n : ℕ, p (i-(n : Fin 12)) = true := by
    intro n
    induction n with
    | zero => simpa using hi
    | succ n ih =>
      have h := hclosed (i-(n : Fin 12)) ih
      rw [hstep] at h
      simpa only [Nat.cast_add, Nat.cast_one] using h
  have hend : ∀ i j : Fin 12, i-(((i-j).val : Fin 12)) = j := by decide
  obtain ⟨j, hj⟩ := hmissing
  have h := hiter (i-j).val
  rw [hend] at h
  simp_all

private theorem normalized_interval (p : Fin 12 → Bool)
    (h0 : p 0 = true) (h11 : p 11 = false)
    (hlocal : ∀ i, p i = true → p (i+1) = true ∨ p (i+11) = true)
    (hgap : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
      p i = true → p (i+1) = false → p (i+(k.val : Fin 12)) = true → False) :
    ∃ l : Fin 7, 1 ≤ l.val ∧ ∀ i : Fin 12, p i = true ↔ i.val ≤ l.val := by
  have h10 : p 10 = false := by
    by_contra hn
    exact hgap 10 2 (by decide) (Bool.eq_true_of_not_eq_false hn) h11 h0
  have h9 : p 9 = false := by
    by_contra hn
    exact hgap 9 3 (by decide) (Bool.eq_true_of_not_eq_false hn) h10 h0
  have h8 : p 8 = false := by
    by_contra hn
    exact hgap 8 4 (by decide) (Bool.eq_true_of_not_eq_false hn) h9 h0
  have h7 : p 7 = false := by
    by_contra hn
    exact hgap 7 5 (by decide) (Bool.eq_true_of_not_eq_false hn) h8 h0
  have h1 : p 1 = true := by
    rcases hlocal 0 h0 with h | h
    · exact h
    · simp_all
  by_cases h2 : p 2 = true
  ·
    by_cases h3 : p 3 = true
    ·
      by_cases h4 : p 4 = true
      ·
        by_cases h5 : p 5 = true
        ·
          by_cases h6 : p 6 = true
          · refine ⟨6, by decide, ?_⟩
            intro i
            fin_cases i <;> simp_all
          · have h6f : p 6 = false := Bool.eq_false_of_not_eq_true h6
            refine ⟨5, by decide, ?_⟩
            intro i
            fin_cases i <;> simp_all
        · have h5f : p 5 = false := Bool.eq_false_of_not_eq_true h5
          have h6f : p 6 = false := by
            by_contra hn
            exact hgap 4 2 (by decide) h4 h5f (Bool.eq_true_of_not_eq_false hn)
          refine ⟨4, by decide, ?_⟩
          intro i
          fin_cases i <;> simp_all
      · have h4f : p 4 = false := Bool.eq_false_of_not_eq_true h4
        have h5f : p 5 = false := by
          by_contra hn
          exact hgap 3 2 (by decide) h3 h4f (Bool.eq_true_of_not_eq_false hn)
        have h6f : p 6 = false := by
          by_contra hn
          exact hgap 3 3 (by decide) h3 h4f (Bool.eq_true_of_not_eq_false hn)
        refine ⟨3, by decide, ?_⟩
        intro i
        fin_cases i <;> simp_all
    · have h3f : p 3 = false := Bool.eq_false_of_not_eq_true h3
      have h4f : p 4 = false := by
        by_contra hn
        exact hgap 2 2 (by decide) h2 h3f (Bool.eq_true_of_not_eq_false hn)
      have h5f : p 5 = false := by
        by_contra hn
        exact hgap 2 3 (by decide) h2 h3f (Bool.eq_true_of_not_eq_false hn)
      have h6f : p 6 = false := by
        by_contra hn
        exact hgap 2 4 (by decide) h2 h3f (Bool.eq_true_of_not_eq_false hn)
      refine ⟨2, by decide, ?_⟩
      intro i
      fin_cases i <;> simp_all
  · have h2f : p 2 = false := Bool.eq_false_of_not_eq_true h2
    have h3f : p 3 = false := by
      by_contra hn
      exact hgap 1 2 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
    have h4f : p 4 = false := by
      by_contra hn
      exact hgap 1 3 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
    have h5f : p 5 = false := by
      by_contra hn
      exact hgap 1 4 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
    have h6f : p 6 = false := by
      by_contra hn
      exact hgap 1 5 (by decide) h1 h2f (Bool.eq_true_of_not_eq_false hn)
    refine ⟨1, by decide, ?_⟩
    intro i
    fin_cases i <;> simp_all

private theorem interval_of_no_short_gap (p : Fin 12 → Bool)
    (hlocal : ∀ i, p i = true → p (i+1) = true ∨ p (i+11) = true)
    (hsome : ∃ i, p i = true) (hmissing : ∃ i, p i = false)
    (hgap : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
      p i = true → p (i+1) = false → p (i+(k.val : Fin 12)) = true → False) :
    IntervalPattern p := by
  obtain ⟨s, hs, hprev⟩ := exists_boundary p hsome hmissing
  let q : Fin 12 → Bool := fun i => p (i+s)
  have hq0 : q 0 = true := by simpa [q] using hs
  have hq11 : q 11 = false := by simpa [q,add_comm] using hprev
  have hqlocal : ∀ i, q i = true → q (i+1) = true ∨ q (i+11) = true := by
    intro i hi
    simpa only [q,add_assoc,add_comm,add_left_comm] using hlocal (i+s) hi
  have hqgap : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
      q i = true → q (i+1) = false → q (i+(k.val : Fin 12)) = true → False := by
    intro i k hk hi hn he
    apply hgap (i+s) k hk hi
    · simpa only [q,add_assoc,add_comm,add_left_comm] using hn
    · simpa only [q,add_assoc,add_comm,add_left_comm] using he
  obtain ⟨l, hl, hpat⟩ := normalized_interval q hq0 hq11 hqlocal hqgap
  refine ⟨s,l,hl,?_⟩
  intro i
  simpa only [q,sub_add_cancel] using hpat (i-s)


private theorem forward_path : ∀ i : Fin 12, ∀ k : Fin 6,
    (forward i k.val).IsPath := by
  have h : ∀ i : Fin 12, ∀ k : Fin 6, (forward i k.val).support.Nodup := by decide
  exact fun i k => (Walk.isPath_def _).mpr (h i k)

private theorem forward_first : ∀ i : Fin 12, ∀ k : Fin 6, 2 ≤ k.val →
    (forward i k.val).getVert 1 = i+1 := by decide

/-- A dodecagon cannot make an excursion of at most five edges between
vertices of another shortest dodecagon. -/
theorem no_short_gap {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (C D : (cycleGraph 12).Copy G) (i : Fin 12) (k : Fin 6)
    (hk : 2 ≤ k.val) (hi : C i ∈ Set.range D)
    (hnext : C (i+1) ∉ Set.range D)
    (hend : C (i+(k.val : Fin 12)) ∈ Set.range D) : False := by
  classical
  let p := (forward i k.val).map C.toHom
  have hp : p.IsPath := (forward_path i k).map C.injective
  obtain ⟨q, hqLen, hqSupport⟩ := exists_short_walk D hi hend
  have hlen : p.length = k.val := by simp [p]
  have he : p = q.bypass := paths_eq_of_add_lt_girth hmin hp q.bypass_isPath (by
    have hb := q.length_bypass_le_length
    have hklt := k.isLt
    omega)
  have hv : p.getVert 1 ∈ Set.range D := by
    rw [he]
    exact hqSupport _ (q.support_bypass_subset_support (q.bypass.getVert_mem_support 1))
  have hf : p.getVert 1 = C (i+1) := by
    simp only [p, Walk.getVert_map, forward_first i k hk]
    rfl
  exact hnext (hf ▸ hv)

/-- Any two distinct meeting shortest C12 supports in a graph of maximum
degree three intersect in one cyclic interval of 1--6 edges. -/
theorem intersection_interval {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (C D : (cycleGraph 12).Copy G) (hne : Set.range C ≠ Set.range D)
    (hmeet : ∃ i, C i ∈ Set.range D) :
    ∃ s : Fin 12, ∃ l : Fin 7, 1 ≤ l.val ∧ ∀ i : Fin 12,
      C i ∈ Set.range D ↔ (i-s).val ≤ l.val := by
  classical
  let p : Fin 12 → Bool := fun i => decide (C i ∈ Set.range D)
  have hlocal : ∀ i, p i = true → p (i+1) = true ∨ p (i+11) = true := by
    intro i hi
    simpa only [p, decide_eq_true_eq] using
      common_vertex_has_common_neighbor hdeg C D i (of_decide_eq_true hi)
  have hsome : ∃ i, p i = true := by
    obtain ⟨i, hi⟩ := hmeet
    exact ⟨i, by simpa only [p, decide_eq_true_eq] using hi⟩
  have hmissing : ∃ i, p i = false := by
    by_contra hn
    push Not at hn
    have hsub : Set.range C ⊆ Set.range D := by
      rintro _ ⟨i, rfl⟩
      have ht : p i = true := Bool.eq_true_of_not_eq_false (hn i)
      exact of_decide_eq_true ht
    apply hne
    apply Set.eq_of_subset_of_ncard_le hsub
    have hc : (Set.range C).ncard = 12 := by
      simpa using Set.ncard_range_of_injective C.injective
    have hd : (Set.range D).ncard = 12 := by
      simpa using Set.ncard_range_of_injective D.injective
    omega
  have hinterval : IntervalPattern p := interval_of_no_short_gap p hlocal hsome hmissing (by
    intro i k hk hi hn he
    exact no_short_gap hmin C D i k hk
      (of_decide_eq_true hi) (of_decide_eq_false hn) (of_decide_eq_true he))
  obtain ⟨s, l, hl, hpat⟩ := hinterval
  exact ⟨s, l, hl, fun i => by simpa only [p, decide_eq_true_eq] using hpat i⟩

end CubicDodecagonIntersection


/-! Source module: FourOverlapCycle16.lean -/

/-! A clean four-edge overlap of two dodecagons gives a C16.
The circular-list constructor is reused from the checked ring-lift proof.
This file assumes the displayed clean overlap explicitly; it does not assert
that arbitrary shortest cycles have that intersection. -/

namespace FourOverlapCycle16
open SimpleGraph Function
open Fin.NatCast

/-- An injective circular adjacency list gives a cycle copy with exactly that vertex range. -/
theorem cycle_of_circular_list {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
    ∃ C : (cycleGraph l.length).Copy G, ∀ v, v ∈ Set.range C ↔ v ∈ l := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i + 1)) := by
    have val : (i + 1 : Fin l.length).val = (i.val + 1) % l.length := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
    by_cases inside : i.val + 1 < l.length
    · have eq : (i + 1 : Fin l.length).val = i.val + 1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
    · have last : i.val = l.length - 1 := by omega
      have start : (i + 1 : Fin l.length).val = 0 := by
        rw [val, show i.val + 1 = l.length by omega, Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem,
        List.getLast_eq_getElem] using h
  have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
    intro i j adj
    have diff : i - j = 1 ∨ j - i = 1 := by
      simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
    rcases diff with h | h
    · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using (next j).symm
    · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using next i
  refine ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, ?_⟩
  intro v
  change (∃ i : Fin l.length, l.get i = v) ↔ v ∈ l
  exact List.mem_iff_get.symm


/-- Two C12 copies agreeing on positions 0--4, with precisely these common
vertices, have an actual C16 formed by their two complementary arcs. -/
theorem cycle16_of_clean_four_overlap {V : Type*} {G : SimpleGraph V}
    (C D : (cycleGraph 12).Copy G)
    (heq : ∀ i : Fin 12, i.val ≤ 4 → C i = D i)
    (hcommon : ∀ i : Fin 12, C i ∈ Set.range D → i.val ≤ 4) :
    cycleGraph 16 ⊑ G := by
  have hDoutside : ∀ j : Fin 12, 4 < j.val → D j ∉ Set.range C := by
    intro j hj hmem
    obtain ⟨i, hi⟩ := hmem
    have hi4 := hcommon i ⟨j, hi.symm⟩
    have hij : i = j := D.injective ((heq i hi4).symm.trans hi)
    subst j
    omega
  let A : List (Fin 12) := [4,5,6,7,8,9,10,11,0]
  let B : List (Fin 12) := [11,10,9,8,7,6,5]
  let l : List V := A.map C ++ B.map D
  have hA : A.Nodup := by decide
  have hB : B.Nodup := by decide
  have hdis : List.Disjoint (A.map C) (B.map D) := by
    apply List.disjoint_left.mpr
    intro v hvA hvB
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hvA
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hvB
    exact hDoutside j (by
      have hb : ∀ j ∈ B, 4 < j.val := by decide
      exact hb j hj) ⟨i, he.symm⟩
  have hnodup : l.Nodup := List.nodup_append.mpr
    ⟨hA.map C.injective, hB.map D.injective, by
      intro a ha b hb he
      subst b
      exact List.disjoint_left.mp hdis ha hb⟩
  have hlen : l.length = 16 := by simp [l,A,B]
  have hpath : l.IsChain G.Adj := by
    dsimp only [l,A,B]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.isChain_cons_cons, List.IsChain.singleton, and_true]
    exact ⟨C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 4 5),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 5 6),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 6 7),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 7 8),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 8 9),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 9 10),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 10 11),
      C.toHom.map_rel' (by decide : (cycleGraph 12).Adj 11 0),
      by rw [heq 0 (by decide)]; exact D.toHom.map_rel' (by decide),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 11 10),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 10 9),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 9 8),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 8 7),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 7 6),
      D.toHom.map_rel' (by decide : (cycleGraph 12).Adj 6 5)⟩
  have hclose (h : l ≠ []) : G.Adj (l.getLast h) (l.head h) := by
    change G.Adj (D 5) (C 4)
    rw [heq 4 (by decide)]
    exact D.toHom.map_rel' (by decide)
  obtain ⟨E, _⟩ := cycle_of_circular_list G l (by omega) hnodup hpath hclose
  rw [hlen] at E
  exact ⟨E⟩

/-- The no-C16 hypothesis rules out a maximal clean overlap of four edges. -/
theorem not_clean_four_overlap {V : Type*} {G : SimpleGraph V}
    (h16 : ¬ cycleGraph 16 ⊑ G) (C D : (cycleGraph 12).Copy G)
    (heq : ∀ i : Fin 12, i.val ≤ 4 → C i = D i)
    (hcommon : ∀ i : Fin 12, C i ∈ Set.range D → i.val ≤ 4) : False :=
  h16 (cycle16_of_clean_four_overlap C D heq hcommon)

end FourOverlapCycle16


/-! Source module: DodecagonTheta.lean -/

/-! Repeated two-edge overlap of shortest dodecagons, displayed as a clean
aligned theta patch. No vertex-transitivity or UniqueTwo premise is used.
The arc and reparametrization helpers reuse the checked round-four arguments.
-/

namespace DodecagonTheta
open SimpleGraph Function
open Fin.NatCast

lemma step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide

private def forward (s : Fin 12) : (d : Nat) → (cycleGraph 12).Walk s (s + (d : Fin 12))
  | 0 => Walk.nil.copy rfl (by simp)
  | d + 1 =>
    (forward s d).concat (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using step_adj (s + (d : Fin 12)))

@[simp] private lemma forward_length (s : Fin 12) (d : Nat) : (forward s d).length = d := by
  induction d with
  | zero => simp [forward]
  | succ d ih => simp [forward, ih]

private lemma arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
private lemma short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

private lemma exists_short_base_walk (i j : Fin 12) :
    ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
  rcases short_direction i j with hf | hr
  · exact ⟨(forward i (j - i).val).copy rfl (arc_ends i j), by simpa using hf⟩
  · exact ⟨((forward j (i - j).val).copy rfl (arc_ends j i)).reverse, by simpa using hr⟩

/-- Every two vertices on a dodecagon admit a walk of at most six edges
which remains inside that dodecagon. -/
private theorem exists_short_walk {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
    {x y : V} (hx : x ∈ Set.range c) (hy : y ∈ Set.range c) :
    ∃ p : G.Walk x y, p.length ≤ 6 ∧ ∀ v ∈ p.support, v ∈ Set.range c := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨p, hp⟩ := exists_short_base_walk i j
  refine ⟨p.map c.toHom, by simpa using hp, ?_⟩
  intro v hv
  simp only [Walk.support_map, List.mem_map] at hv
  obtain ⟨k, _, rfl⟩ := hv
  exact ⟨k, rfl⟩

/-- A detour avoiding an edge gives a cycle through that edge, without adding
vertices or increasing the detour length. -/
private theorem cycle_through_edge_of_detour {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (p : G.Walk y x)
    (havoid : s(x,y) ∉ p.edges) :
    ∃ q : G.Walk x x, q.IsCycle ∧ q.length ≤ p.length + 1 ∧
      s(x,y) ∈ q.edges ∧ (∀ v ∈ q.support, v ∈ x :: p.support) := by
  classical
  let q : G.Walk x x := p.bypass.cons hxy
  have hq : q.IsCycle := (Walk.cons_isCycle_iff _ _).mpr
    ⟨p.bypass_isPath, fun he => havoid (p.edges_bypass_subset_edges he)⟩
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · change p.bypass.length + 1 ≤ p.length + 1
    exact Nat.add_le_add_right p.length_bypass_le_length 1
  · simp [q]
  · intro v hv
    simp only [q, Walk.support_cons, List.mem_cons] at hv ⊢
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr (p.support_bypass_subset_support hv)


/-- A shortest dodecagon has no chord. -/
private theorem copy_adj_iff {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
    G.Adj (c i) (c j) ↔ (cycleGraph 12).Adj i j := by
  constructor
  · intro hij
    by_contra hn
    obtain ⟨p, hpLen⟩ := exists_short_base_walk j i
    have havoid : s(c i,c j) ∉ (p.map c.toHom).edges := by
      intro he
      rw [Walk.edges_map] at he
      obtain ⟨e, he, hmap⟩ := List.mem_map.mp he
      have heq : e = s(i,j) := Sym2.map.injective c.injective hmap
      subst e
      exact hn (p.adj_of_mem_edges he)
    obtain ⟨q, hq, hqLen, _, _⟩ :=
      cycle_through_edge_of_detour hij (p.map c.toHom) havoid
    have hlo := hmin _ q hq
    simp only [Walk.length_map] at hqLen
    omega
  · exact c.toHom.map_rel'

def reindex (i : Fin 12) (flip : Bool) (j : Fin 12) : Fin 12 :=
  if flip then i - j else i + j

private lemma reindex_inj : ∀ i flip, Function.Injective (reindex i flip) := by decide
private lemma reindex_surj : ∀ i flip, Function.Surjective (reindex i flip) := by decide
private lemma reindex_adj : ∀ i flip j k,
    (cycleGraph 12).Adj j k → (cycleGraph 12).Adj (reindex i flip j) (reindex i flip k) := by decide

def reparam {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
    (i : Fin 12) (flip : Bool) : (cycleGraph 12).Copy G := {
  toHom := {
    toFun := fun j => c (reindex i flip j)
    map_rel' := fun {_ _} h => c.toHom.map_rel' (reindex_adj i flip _ _ h)
  }
  injective' := c.injective.comp (reindex_inj i flip)
}

lemma range_reparam {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
    (i : Fin 12) (flip : Bool) : Set.range (reparam c i flip) = Set.range c := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨reindex i flip j, rfl⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := reindex_surj i flip j
    exact ⟨k, congrArg c hk⟩


private theorem align_edge {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (D : (cycleGraph 12).Copy G) {x y : V}
    (hx : x ∈ Set.range D) (hy : y ∈ Set.range D) (hxy : G.Adj x y) :
    ∃ B : (cycleGraph 12).Copy G, B 0 = x ∧ B 1 = y ∧ Set.range B = Set.range D := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have hij : (cycleGraph 12).Adj i j := (copy_adj_iff hmin D i j).mp (by simpa [hi,hj] using hxy)
  have ha : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j = i+1 ∨ j = i+11 := by decide
  rcases ha i j hij with rfl | rfl
  · refine ⟨reparam D i false, ?_, ?_, range_reparam _ _ _⟩
    · simpa [reparam,reindex] using hi
    · simpa [reparam,reindex] using hj
  · refine ⟨reparam D i true, ?_, ?_, range_reparam _ _ _⟩
    · simpa [reparam,reindex] using hi
    · have he : ∀ i : Fin 12, i-1 = i+11 := by decide
      simpa [reparam,reindex,he] using hj

private theorem alignment_step {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (A B : (cycleGraph 12).Copy G) (i : Fin 12)
    (h0 : A i = B i) (h1 : A (i+1) = B (i+1))
    (h2 : A (i+2) ∈ Set.range B) : A (i+2) = B (i+2) := by
  obtain ⟨j, hj⟩ := h2
  have hadj : (cycleGraph 12).Adj (i+1) j := (copy_adj_iff hmin B _ _).mp (by
    rw [← h1,hj]
    exact A.toHom.map_rel' (by
      have he : ∀ i : Fin 12, (cycleGraph 12).Adj (i+1) (i+2) := by decide
      exact he i))
  have ha : ∀ i j : Fin 12, (cycleGraph 12).Adj (i+1) j → j=i ∨ j=i+2 := by decide
  rcases ha i j hadj with hji | hji
  · subst j
    have he := A.injective (h0.trans hj)
    have hn : ∀ i : Fin 12, i ≠ i+2 := by decide
    exact False.elim (hn i he)
  · simpa only [hji] using hj.symm

/-- Reparametrize an interval overlap so both displayed cycles agree exactly
on indices 0 through l, and have no other common vertices. -/
theorem align_interval {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (C D : (cycleGraph 12).Copy G) (s : Fin 12) (l : Fin 7) (hl : 1 ≤ l.val)
    (hpat : ∀ i : Fin 12, C i ∈ Set.range D ↔ (i-s).val ≤ l.val) :
    ∃ A B : (cycleGraph 12).Copy G,
      Set.range A = Set.range C ∧ Set.range B = Set.range D ∧
      (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l.val) ∧
      (∀ i : Fin 12, i.val ≤ l.val → A i = B i) := by
  let A := reparam C s false
  have hAR : Set.range A = Set.range C := range_reparam C s false
  have hmem : ∀ i : Fin 12, A i ∈ Set.range D ↔ i.val ≤ l.val := by
    intro i
    change C (s+i) ∈ Set.range D ↔ i.val ≤ l.val
    rw [hpat]
    have he : s+i-s = i := by abel
    rw [he]
  obtain ⟨B,hB0,hB1,hBR⟩ := align_edge hmin D ((hmem 0).mpr (by omega))
    ((hmem 1).mpr (by simpa using hl)) (A.toHom.map_rel' (by decide))
  have hm : ∀ i : Fin 12, i.val ≤ l.val → A i ∈ Set.range B := by
    intro i hi
    rw [hBR]
    exact (hmem i).mpr hi
  have h0 : A 0 = B 0 := hB0.symm
  have h1 : A 1 = B 1 := hB1.symm
  have h2 (h : 2 ≤ l.val) : A 2 = B 2 :=
    alignment_step hmin A B 0 h0 h1 (hm 2 (by simpa using h))
  have h3 (h : 3 ≤ l.val) : A 3 = B 3 :=
    alignment_step hmin A B 1 h1 (h2 (by omega)) (hm 3 (by simpa using h))
  have h4 (h : 4 ≤ l.val) : A 4 = B 4 :=
    alignment_step hmin A B 2 (h2 (by omega)) (h3 (by omega)) (hm 4 (by simpa using h))
  have h5 (h : 5 ≤ l.val) : A 5 = B 5 :=
    alignment_step hmin A B 3 (h3 (by omega)) (h4 (by omega)) (hm 5 (by simpa using h))
  have h6 (h : 6 ≤ l.val) : A 6 = B 6 :=
    alignment_step hmin A B 4 (h4 (by omega)) (h5 (by omega)) (hm 6 (by simpa using h))
  refine ⟨A,B,hAR,hBR,?_,?_⟩
  · intro i
    rw [hBR]
    exact hmem i
  · intro i hi
    fin_cases i
    · exact h0
    · exact h1
    · exact h2 hi
    · exact h3 hi
    · exact h4 hi
    · exact h5 hi
    · exact h6 hi
    · change 7 ≤ l.val at hi
      have hlt := l.isLt
      omega
    · change 8 ≤ l.val at hi
      have hlt := l.isLt
      omega
    · change 9 ≤ l.val at hi
      have hlt := l.isLt
      omega
    · change 10 ≤ l.val at hi
      have hlt := l.isLt
      omega
    · change 11 ≤ l.val at hi
      have hlt := l.isLt
      omega

/-- The explicit data of a clean theta formed by two shortest dodecagons.
The shared arm has l edges; the other two arms have 12-l edges each. -/
def CleanTheta {V : Type*} (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∃ A B : (cycleGraph 12).Copy G,
    (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
    (∀ i : Fin 12, i.val ≤ l → A i = B i)

/-- A repeated ordered two-edge path in distinct shortest C12 supports
forces one of the four clean theta overlap lengths 2, 3, 5, 6. -/
theorem clean_theta_of_shared_two_path {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (C D : (cycleGraph 12).Copy G) (hne : Set.range C ≠ Set.range D)
    (h0 : C 0 = D 0) (h1 : C 1 = D 1) (h2 : C 2 = D 2) :
    ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧ CleanTheta G l := by
  obtain ⟨s,l,hl,hpat⟩ := CubicDodecagonIntersection.intersection_interval hdeg hmin C D hne ⟨0,0,h0.symm⟩
  have hsmall : ∀ s : Fin 12, ∀ l : Fin 7,
      (0-s).val ≤ l.val → (1-s).val ≤ l.val → (2-s).val ≤ l.val → 2 ≤ l.val := by decide
  have hl2 : 2 ≤ l.val := hsmall s l
    ((hpat 0).mp ⟨0,h0.symm⟩) ((hpat 1).mp ⟨1,h1.symm⟩) ((hpat 2).mp ⟨2,h2.symm⟩)
  obtain ⟨A,B,_,_,hmem,heq⟩ := align_interval hmin C D s l hl hpat
  have hn4 : l.val ≠ 4 := by
    intro he
    apply h16
    exact FourOverlapCycle16.cycle16_of_clean_four_overlap A B
      (fun i hi => heq i (by omega)) (fun i hi => by have h := (hmem i).mp hi; omega)
  refine ⟨l.val,?_,A,B,hmem,heq⟩
  have hlt := l.isLt
  omega

/-- Failure of ordered two-path uniqueness supplies the same clean theta data. -/
theorem clean_theta_of_not_unique_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
      C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
    ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧ CleanTheta G l := by
  classical
  push Not at hfail
  obtain ⟨C,D,h0,h1,h2,hne⟩ := hfail
  exact clean_theta_of_shared_two_path hdeg hmin h16 C D hne h0 h1 h2


private lemma cycle_length_ge_twelve {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G) :
    ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length := by
  intro v q hq
  have h3 := hq.three_le_length
  obtain ⟨n, hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
  by_contra hlt
  have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
  rcases hcases with hL | hL | hL | hL
  · exact h4 ((cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨v,q,hq,hL⟩)
  · exact h6 ((cycleGraph_isContained_iff (by decide : 2 < 6)).mpr ⟨v,q,hq,hL⟩)
  · exact h8 ((cycleGraph_isContained_iff (by decide : 2 < 8)).mpr ⟨v,q,hq,hL⟩)
  · exact h10 ((cycleGraph_isContained_iff (by decide : 2 < 10)).mpr ⟨v,q,hq,hL⟩)

/-- The clean theta alternatives from the actual girth-twelve parent premises.
Connectedness, vertex transitivity, order bounds, and a triple are unnecessary
for this structural extraction. -/
theorem clean_theta_of_forbidden_not_unique_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
      C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
    ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧ CleanTheta G l :=
  clean_theta_of_not_unique_two (fun v => Nat.le_of_eq (hdeg v))
    (cycle_length_ge_twelve hbip h4 h6 h8 h10) h16 hfail

/-- The same extraction with the clean theta displayed directly in the type. -/
theorem theta_data_of_forbidden_not_unique_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (hbip : G.IsBipartite)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G)
    (h8 : ¬ cycleGraph 8 ⊑ G) (h10 : ¬ cycleGraph 10 ⊑ G)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hfail : ¬ ∀ C D : (cycleGraph 12).Copy G,
      C 0 = D 0 → C 1 = D 1 → C 2 = D 2 → Set.range C = Set.range D) :
    ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5 ∨ l=6) ∧
      ∃ A B : (cycleGraph 12).Copy G,
        (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
        (∀ i : Fin 12, i.val ≤ l → A i = B i) := by
  simpa only [CleanTheta] using clean_theta_of_forbidden_not_unique_two G
    hdeg hbip h4 h6 h8 h10 h16 hfail

end DodecagonTheta


-- Source: .oma/erdos64-round5/overlap/ThetaSixNoFourth.lean


/-! A fourth shortest dodecagon through a six-arm theta endpoint forces
an overlap of length two, three or five. The short-walk/chordlessness
primitive follows the verified DodecagonTheta argument; finite interval
compatibility is independently checked here. -/
namespace ThetaSixNoFourth
open SimpleGraph Function
open Fin.NatCast

private lemma step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide

private def forward (s : Fin 12) : (d : Nat) → (cycleGraph 12).Walk s (s + (d : Fin 12))
  | 0 => Walk.nil.copy rfl (by simp)
  | d + 1 =>
    (forward s d).concat (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using step_adj (s + (d : Fin 12)))

@[simp] private lemma forward_length (s : Fin 12) (d : Nat) : (forward s d).length = d := by
  induction d with
  | zero => simp [forward]
  | succ d ih => simp [forward, ih]

private lemma arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
private lemma short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

private lemma exists_short_base_walk (i j : Fin 12) :
    ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
  rcases short_direction i j with hf | hr
  · exact ⟨(forward i (j - i).val).copy rfl (arc_ends i j), by simpa using hf⟩
  · exact ⟨((forward j (i - j).val).copy rfl (arc_ends j i)).reverse, by simpa using hr⟩

private theorem cycle_through_edge_of_detour {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (p : G.Walk y x)
    (havoid : s(x,y) ∉ p.edges) :
    ∃ q : G.Walk x x, q.IsCycle ∧ q.length ≤ p.length + 1 ∧
      s(x,y) ∈ q.edges ∧ (∀ v ∈ q.support, v ∈ x :: p.support) := by
  classical
  let q : G.Walk x x := p.bypass.cons hxy
  have hq : q.IsCycle := (Walk.cons_isCycle_iff _ _).mpr
    ⟨p.bypass_isPath, fun he => havoid (p.edges_bypass_subset_edges he)⟩
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · change p.bypass.length + 1 ≤ p.length + 1
    exact Nat.add_le_add_right p.length_bypass_le_length 1
  · simp [q]
  · intro v hv
    simp only [q, Walk.support_cons, List.mem_cons] at hv ⊢
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr (p.support_bypass_subset_support hv)


theorem copy_adj_iff {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (c : (cycleGraph 12).Copy G) (i j : Fin 12) :
    G.Adj (c i) (c j) ↔ (cycleGraph 12).Adj i j := by
  constructor
  · intro hij
    by_contra hn
    obtain ⟨p, hpLen⟩ := exists_short_base_walk j i
    have havoid : s(c i,c j) ∉ (p.map c.toHom).edges := by
      intro he
      rw [Walk.edges_map] at he
      obtain ⟨e, he, hmap⟩ := List.mem_map.mp he
      have heq : e = s(i,j) := Sym2.map.injective c.injective hmap
      subst e
      exact hn (p.adj_of_mem_edges he)
    obtain ⟨q, hq, hqLen, _, _⟩ :=
      cycle_through_edge_of_detour hij (p.map c.toHom) havoid
    have hlo := hmin _ q hq
    simp only [Walk.length_map] at hqLen
    omega
  · exact c.toHom.map_rel'

def interval (s : Fin 12) (long : Bool) (i : Fin 12) : Prop :=
  (i-s).val ≤ if long then 6 else 1

instance (s : Fin 12) (long : Bool) (i : Fin 12) : Decidable (interval s long i) := by
  unfold interval
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- No three intervals of one or six edges have the required theta compatibility
and use exactly two of the three branch neighbors. -/
theorem interval_obstruction : ∀ sA sB sT : Fin 12, ∀ a b t : Bool,
    interval sA a 0 → interval sB b 0 → interval sT t 0 →
    (∀ i : Fin 12, i.val≤6 → (interval sA a i ↔ interval sB b i)) →
    (∀ i : Fin 12, interval sT t i ↔
      if i.val≤6 then interval sA a (0-i) else interval sB b i) →
    ((interval sA a 1 ∧ interval sA a 11) ∨
      (interval sA a 1 ∧ interval sB b 11) ∨
      (interval sA a 11 ∧ interval sB b 11)) →
    ¬ (interval sA a 1 ∧ interval sA a 11 ∧ interval sB b 11) → False := by
  decide

private theorem small_or_interval {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (hn : ¬ ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧ DodecagonTheta.CleanTheta G l)
    (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D)
    (hmeet : ∃ v, v∈Set.range C ∧ v∈Set.range D) :
    ∃ s : Fin 12, ∃ long : Bool, ∀ i : Fin 12,
      C i∈Set.range D ↔ interval s long i := by
  have hmeet' : ∃ i, C i∈Set.range D := by
    obtain ⟨v,⟨i,hi⟩,hd⟩ := hmeet
    exact ⟨i,hi.symm ▸ hd⟩
  obtain ⟨s,l,hl,hpat⟩ :=
    CubicDodecagonIntersection.intersection_interval hdeg hmin C D hne hmeet'
  have hsmall : l.val≠2 ∧ l.val≠3 ∧ l.val≠5 := by
    have hnot (h : l.val=2 ∨ l.val=3 ∨ l.val=5) : False := by
      obtain ⟨A,B,_,_,hmem,heq⟩ := DodecagonTheta.align_interval hmin C D s l hl hpat
      exact hn ⟨l.val,h,A,B,hmem,heq⟩
    exact ⟨fun h => hnot (Or.inl h),fun h => hnot (Or.inr (Or.inl h)),
      fun h => hnot (Or.inr (Or.inr h))⟩
  have hfour : l.val≠4 := by
    intro h4
    obtain ⟨A,B,_,_,hmem,heq⟩ := DodecagonTheta.align_interval hmin C D s l hl hpat
    apply h16
    exact FourOverlapCycle16.cycle16_of_clean_four_overlap A B
      (fun i hi => heq i (by omega)) (fun i hi => by have h := (hmem i).mp hi; omega)
  have hlen : l.val=1 ∨ l.val=6 := by have hlt := l.isLt; omega
  rcases hlen with hlen | hlen
  · exact ⟨s,false,by simpa [interval,hlen] using hpat⟩
  · exact ⟨s,true,by simpa [interval,hlen] using hpat⟩

/-- The exact local fourth-cycle obstruction. No transitivity is assumed here. -/
theorem fourth_cycle_forces_smaller {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (h16 : ¬ cycleGraph 16 ⊑ G)
    (A B T : (cycleGraph 12).Copy G)
    (hmem : ∀ i : Fin 12, A i∈Set.range B ↔ i.val≤6)
    (heq : ∀ i : Fin 12, i.val≤6 → A i=B i)
    (hT : ∀ i : Fin 12, T i=if i.val≤6 then A (0-i) else B i)
    (E : (cycleGraph 12).Copy G) (hE0 : A 0∈Set.range E)
    (hEA : Set.range E≠Set.range A) (hEB : Set.range E≠Set.range B)
    (hET : Set.range E≠Set.range T) :
    ∃ l : ℕ, (l=2 ∨ l=3 ∨ l=5) ∧ DodecagonTheta.CleanTheta G l := by
  classical
  by_contra hn
  have hT0 : T 0=A 0 := by simpa using hT 0
  obtain ⟨sA,a,hA⟩ := small_or_interval hdeg hmin h16 hn A E hEA.symm
    ⟨A 0,⟨0,rfl⟩,hE0⟩
  obtain ⟨sB,b,hB⟩ := small_or_interval hdeg hmin h16 hn B E hEB.symm
    ⟨A 0,⟨0,(heq 0 (by decide)).symm⟩,hE0⟩
  obtain ⟨sT,t,hTs⟩ := small_or_interval hdeg hmin h16 hn T E hET.symm
    ⟨A 0,⟨0,hT0⟩,hE0⟩
  have hcompatAB : ∀ i : Fin 12, i.val≤6 →
      (interval sA a i ↔ interval sB b i) := by
    intro i hi
    rw [←hA i,←hB i,heq i hi]
  have hcompatT : ∀ i : Fin 12, interval sT t i ↔
      if i.val≤6 then interval sA a (0-i) else interval sB b i := by
    intro i
    rw [←hTs i,hT i]
    split_ifs with hi
    · exact hA (0-i)
    · exact hB i
  have hnA : A 1≠A 11 := fun h => (by decide : (1 : Fin 12)≠11) (A.injective h)
  have hnB : A 1≠B 11 := by
    rw [heq 1 (by decide)]
    exact fun h => (by decide : (1 : Fin 12)≠11) (B.injective h)
  have hnAB : A 11≠B 11 := by
    intro h
    have hh := (hmem 11).mp ⟨11,h.symm⟩
    omega
  have hNsub : ({A 1,A 11,B 11} : Finset V) ⊆ G.neighborFinset (A 0) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
    · exact (G.mem_neighborFinset _ _).mpr (A.toHom.map_rel' (by decide))
    · rw [heq 0 (by decide)]
      exact (G.mem_neighborFinset _ _).mpr (B.toHom.map_rel' (by decide))
  have hN : G.neighborFinset (A 0)={A 1,A 11,B 11} := by
    symm
    apply Finset.eq_of_subset_of_card_le hNsub
    have hc : ({A 1,A 11,B 11} : Finset V).card=3 := by simp [hnA,hnB,hnAB]
    rw [hc]
    exact hdeg (A 0)
  obtain ⟨k,hk⟩ := hE0
  have htwoNe : E (k+1)≠E (k+11) := by
    intro h
    have hf : ∀ k : Fin 12, k+1≠k+11 := by decide
    exact hf k (E.injective h)
  have hused (j : Fin 12) (hj : (cycleGraph 12).Adj k j) :
      E j=A 1 ∨ E j=A 11 ∨ E j=B 11 := by
    have hm : E j∈G.neighborFinset (A 0) :=
      (G.mem_neighborFinset _ _).mpr (by rw [←hk]; exact E.toHom.map_rel' hj)
    rw [hN] at hm
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
  have hnext : ∀ k : Fin 12, (cycleGraph 12).Adj k (k+1) := by decide
  have hprev : ∀ k : Fin 12, (cycleGraph 12).Adj k (k+11) := by decide
  have hx := hused (k+1) (hnext k)
  have hy := hused (k+11) (hprev k)
  have hsome : (A 1∈Set.range E ∧ A 11∈Set.range E) ∨
      (A 1∈Set.range E ∧ B 11∈Set.range E) ∨
      (A 11∈Set.range E ∧ B 11∈Set.range E) := by
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
    all_goals first
      | exact False.elim (htwoNe (hx.trans hy.symm))
      | exact Or.inl ⟨⟨k+1,hx⟩,⟨k+11,hy⟩⟩
      | exact Or.inl ⟨⟨k+11,hy⟩,⟨k+1,hx⟩⟩
      | exact Or.inr (Or.inl ⟨⟨k+1,hx⟩,⟨k+11,hy⟩⟩)
      | exact Or.inr (Or.inl ⟨⟨k+11,hy⟩,⟨k+1,hx⟩⟩)
      | exact Or.inr (Or.inr ⟨⟨k+1,hx⟩,⟨k+11,hy⟩⟩)
      | exact Or.inr (Or.inr ⟨⟨k+11,hy⟩,⟨k+1,hx⟩⟩)
  have hnotall : ¬ (A 1∈Set.range E ∧ A 11∈Set.range E ∧ B 11∈Set.range E) := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩,⟨l,hl⟩⟩
    have hia : (cycleGraph 12).Adj k i := (copy_adj_iff hmin E k i).mp
      (by rw [hk,hi]; exact (G.mem_neighborFinset _ _).mp (hNsub (by simp)))
    have hja : (cycleGraph 12).Adj k j := (copy_adj_iff hmin E k j).mp
      (by rw [hk,hj]; exact (G.mem_neighborFinset _ _).mp (hNsub (by simp)))
    have hla : (cycleGraph 12).Adj k l := (copy_adj_iff hmin E k l).mp
      (by rw [hk,hl]; exact (G.mem_neighborFinset _ _).mp (hNsub (by simp)))
    have hfinite : ∀ k i j l : Fin 12, (cycleGraph 12).Adj k i →
        (cycleGraph 12).Adj k j → (cycleGraph 12).Adj k l → i=j ∨ i=l ∨ j=l := by decide
    rcases hfinite k i j l hia hja hla with hij | hil | hjl
    · exact hnA (hi.symm.trans (hij ▸ hj))
    · exact hnB (hi.symm.trans (hil ▸ hl))
    · exact hnAB (hj.symm.trans (hjl ▸ hl))
  apply interval_obstruction sA sB sT a b t
    ((hA 0).mp ⟨k,hk⟩) ((hB 0).mp (by rw [←heq 0 (by decide)]; exact ⟨k,hk⟩))
    ((hTs 0).mp (by rw [hT0]; exact ⟨k,hk⟩)) hcompatAB hcompatT
  · simpa only [←hA 1,←hA 11,←hB 11] using hsome
  · simpa only [←hA 1,←hA 11,←hB 11] using hnotall

end ThetaSixNoFourth



-- Source: .oma/erdos64-round6/theta2/ThetaTwoCoverage.lean


/-! Finite incidence gives C12 two-path coverage from a clean theta2. -/
namespace ThetaTwoCoverage
open SimpleGraph Function
open Fin.NatCast

def TurnSupport {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ x y, G.Adj v x → G.Adj v y → x ≠ y →
    ∃ C : (cycleGraph 12).Copy G,
      v ∈ Set.range C ∧ x ∈ Set.range C ∧ y ∈ Set.range C

private theorem range_comp_iso {V : Type*} {G : SimpleGraph V}
    (g : G ≃g G) (C : (cycleGraph 12).Copy G) (x : V) :
    g x ∈ Set.range (g.toCopy.comp C) ↔ x ∈ Set.range C := by
  constructor
  · rintro ⟨i,hi⟩; exact ⟨i,g.injective hi⟩
  · rintro ⟨i,hi⟩; exact ⟨i,congrArg g hi⟩

theorem turnSupport_map {V : Type*} {G : SimpleGraph V}
    (g : G ≃g G) {v : V} (h : TurnSupport G v) : TurnSupport G (g v) := by
  intro x y hx hy hxy
  have hx' : G.Adj v (g.symm x) := by simpa using g.symm.map_rel_iff.mpr hx
  have hy' : G.Adj v (g.symm y) := by simpa using g.symm.map_rel_iff.mpr hy
  obtain ⟨C,hv,hu,hw⟩ := h (g.symm x) (g.symm y) hx' hy'
    (fun he => hxy (g.symm.injective he))
  refine ⟨g.toCopy.comp C,(range_comp_iso g C v).mpr hv,?_,?_⟩
  · simpa using (range_comp_iso g C (g.symm x)).mpr hu
  · simpa using (range_comp_iso g C (g.symm y)).mpr hw

/-- Align a shortest-cycle support along an actual ordered two-edge path. -/
theorem align_two_path {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (C : (cycleGraph 12).Copy G) {x v y : V}
    (hxv : G.Adj x v) (hvy : G.Adj v y) (hne : x ≠ y)
    (hx : x ∈ Set.range C) (hv : v ∈ Set.range C) (hy : y ∈ Set.range C) :
    ∃ D : (cycleGraph 12).Copy G, D 0=x ∧ D 1=v ∧ D 2=y ∧
      Set.range D = Set.range C := by
  obtain ⟨i,hi⟩ := hv
  obtain ⟨j,hj⟩ := hx
  obtain ⟨k,hk⟩ := hy
  have hij : (cycleGraph 12).Adj i j := (ThetaSixNoFourth.copy_adj_iff hmin C i j).mp
    (by simpa [hi,hj] using hxv.symm)
  have hik : (cycleGraph 12).Adj i k := (ThetaSixNoFourth.copy_adj_iff hmin C i k).mp
    (by simpa [hi,hk] using hvy)
  have hjk : j≠k := by intro he; apply hne; exact hj.symm.trans ((congrArg C he).trans hk)
  have hfinite : ∀ i j k : Fin 12, (cycleGraph 12).Adj i j →
      (cycleGraph 12).Adj i k → j≠k → ∃ flip : Bool,
      DodecagonTheta.reindex j flip 0=j ∧ DodecagonTheta.reindex j flip 1=i ∧
      DodecagonTheta.reindex j flip 2=k := by decide
  obtain ⟨flip,h0,h1,h2⟩ := hfinite i j k hij hik hjk
  refine ⟨DodecagonTheta.reparam C j flip,?_,?_,?_,DodecagonTheta.range_reparam C j flip⟩
  · change C (DodecagonTheta.reindex j flip 0)=x; rw [h0,hj]
  · change C (DodecagonTheta.reindex j flip 1)=v; rw [h1,hi]
  · change C (DodecagonTheta.reindex j flip 2)=y; rw [h2,hk]

noncomputable def copiesAt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) : Finset ((cycleGraph 12).Copy G) := by
  classical
  exact Finset.univ.filter (fun C => v ∈ Set.range C)

theorem mem_copiesAt {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (C : (cycleGraph 12).Copy G) : C∈copiesAt G v ↔ v∈Set.range C := by
  classical
  simp [copiesAt]

private def copyEquiv {V : Type*} {G : SimpleGraph V} (g : G ≃g G) :
    (cycleGraph 12).Copy G ≃ (cycleGraph 12).Copy G where
  toFun C := g.toCopy.comp C
  invFun C := g.symm.toCopy.comp C
  left_inv C := by ext i; exact g.symm_apply_apply (C i)
  right_inv C := by ext i; exact g.apply_symm_apply (C i)

/-- Vertex transitivity makes labelled C12 incidence cardinalities uniform. -/
theorem copiesAt_card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) (v w : V) :
    (copiesAt G v).card = (copiesAt G w).card := by
  classical
  obtain ⟨g,hg⟩ := hvt v w
  have heq : (copiesAt G v).map (copyEquiv g).toEmbedding = copiesAt G w := by
    ext C
    simp only [Finset.mem_map_equiv, mem_copiesAt]
    change v ∈ Set.range (g.symm.toCopy.comp C) ↔ w ∈ Set.range C
    rw [← hg]
    simpa using (range_comp_iso g.symm C (g v))
  rw [← heq,Finset.card_map]

/-- In a finite vertex-transitive graph, universal C12 incidence is symmetric. -/
theorem incidence_reverse {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) {v w : V}
    (h : ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → w∈Set.range C) :
    ∀ C : (cycleGraph 12).Copy G, w∈Set.range C → v∈Set.range C := by
  classical
  have hsub : copiesAt G v ⊆ copiesAt G w := by
    intro C hC
    exact (mem_copiesAt G w C).mpr (h C ((mem_copiesAt G v C).mp hC))
  have heq := Finset.eq_of_subset_of_card_le hsub (copiesAt_card_eq hvt v w).ge
  intro C hC
  exact (mem_copiesAt G v C).mp (heq ▸ (mem_copiesAt G w C).mpr hC)

theorem neighborFinset_of_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (v p q r : V)
    (hp : G.Adj v p) (hq : G.Adj v q) (hr : G.Adj v r)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) :
    G.neighborFinset v = {p,q,r} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr hp
    · exact (G.mem_neighborFinset _ _).mpr hq
    · exact (G.mem_neighborFinset _ _).mpr hr
  · have hc : ({p,q,r} : Finset V).card=3 := by simp [hpq,hpr,hqr]
    rw [hc]
    exact (hdeg v).le

private theorem turnSupport_of_three_pairs {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v p q r : V}
    (hN : G.neighborFinset v={p,q,r})
    (hpq : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ q∈Set.range C)
    (hpr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ r∈Set.range C)
    (hqr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ q∈Set.range C ∧ r∈Set.range C) :
    TurnSupport G v := by
  classical
  intro x y hx hy hxy
  have hx' : x=p ∨ x=q ∨ x=r := by
    have hh := (G.mem_neighborFinset v x).mpr hx
    rw [hN] at hh
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
  have hy' : y=p ∨ y=q ∨ y=r := by
    have hh := (G.mem_neighborFinset v y).mpr hy
    rw [hN] at hh
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
  · exact False.elim (hxy rfl)
  · exact hpq
  · exact hpr
  · obtain ⟨C,hv,hp,hq⟩ := hpq; exact ⟨C,hv,hq,hp⟩
  · exact False.elim (hxy rfl)
  · exact hqr
  · obtain ⟨C,hv,hp,hr⟩ := hpr; exact ⟨C,hv,hr,hp⟩
  · obtain ⟨C,hv,hq,hr⟩ := hqr; exact ⟨C,hv,hr,hq⟩
  · exact False.elim (hxy rfl)

theorem common_neighbor_of_missing_turn {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v p q r : V}
    (hN : G.neighborFinset v={p,q,r})
    (hpq : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ q∈Set.range C)
    (hpr : ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ p∈Set.range C ∧ r∈Set.range C)
    (hn : ¬ TurnSupport G v) :
    ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → p∈Set.range C := by
  classical
  intro C hCv
  by_contra hp
  obtain ⟨i,hi⟩ := hCv
  have hneighbor (j : Fin 12) (hj : (cycleGraph 12).Adj i j) : C j=p ∨ C j=q ∨ C j=r := by
    have hh := (G.mem_neighborFinset v (C j)).mpr (by rw [← hi]; exact C.toHom.map_rel' hj)
    rw [hN] at hh
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
  have hstep : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide
  have hback : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+11) := by decide
  have hnext := hneighbor (i+1) (hstep i)
  have hprev := hneighbor (i+11) (hback i)
  have hne : C (i+1)≠C (i+11) := by
    intro he
    have h : ∀ i : Fin 12, i+1≠i+11 := by decide
    exact h i (C.injective he)
  have hqr : q∈Set.range C ∧ r∈Set.range C := by
    rcases hnext with hnp | hnq | hnr <;> rcases hprev with hpp | hpq | hpr
    all_goals first
      | exact False.elim (hp ⟨i+1,hnp⟩)
      | exact False.elim (hp ⟨i+11,hpp⟩)
      | exact False.elim (hne (hnq.trans hpq.symm))
      | exact False.elim (hne (hnr.trans hpr.symm))
      | exact ⟨⟨i+1,hnq⟩,⟨i+11,hpr⟩⟩
      | exact ⟨⟨i+11,hpq⟩,⟨i+1,hnr⟩⟩
  exact hn (turnSupport_of_three_pairs hN hpq hpr ⟨C,⟨i,hi⟩,hqr⟩)

/-- A clean theta2 gives all neighbor-pair types everywhere. -/
theorem turnSupport_of_clean_theta_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (htheta : DodecagonTheta.CleanTheta G 2) :
    ∀ v, TurnSupport G v := by
  classical
  obtain ⟨A,B,hmem,heq⟩ := htheta
  intro z
  by_contra hz
  have hbad (v : V) : ¬ TurnSupport G v := by
    intro hv
    obtain ⟨g,hg⟩ := hvt v z
    exact hz (by simpa only [hg] using turnSupport_map g hv)
  have hN0 : G.neighborFinset (A 0)={A 1,A 11,B 11} := by
    apply neighborFinset_of_three hdeg
    · exact A.toHom.map_rel' (by decide)
    · exact A.toHom.map_rel' (by decide)
    · rw [heq 0 (by decide)]; exact B.toHom.map_rel' (by decide)
    · exact fun h => (by decide : (1 : Fin 12)≠11) (A.injective h)
    · rw [heq 1 (by decide)]
      exact fun h => (by decide : (1 : Fin 12)≠11) (B.injective h)
    · intro h
      have hi := (hmem 11).mp ⟨11,h.symm⟩
      omega
  have hN2 : G.neighborFinset (A 2)={A 1,A 3,B 3} := by
    apply neighborFinset_of_three hdeg
    · exact A.toHom.map_rel' (by decide)
    · exact A.toHom.map_rel' (by decide)
    · rw [heq 2 (by decide)]; exact B.toHom.map_rel' (by decide)
    · exact fun h => (by decide : (1 : Fin 12)≠3) (A.injective h)
    · rw [heq 1 (by decide)]
      exact fun h => (by decide : (1 : Fin 12)≠3) (B.injective h)
    · intro h
      have hi := (hmem 3).mp ⟨3,h.symm⟩
      omega
  have hf0 : ∀ C : (cycleGraph 12).Copy G,
      A 0∈Set.range C → A 1∈Set.range C :=
    common_neighbor_of_missing_turn hN0
      ⟨A,⟨0,rfl⟩,⟨1,rfl⟩,⟨11,rfl⟩⟩
      ⟨B,⟨0,(heq 0 (by decide)).symm⟩,⟨1,(heq 1 (by decide)).symm⟩,⟨11,rfl⟩⟩
      (hbad (A 0))
  have hf2 : ∀ C : (cycleGraph 12).Copy G,
      A 2∈Set.range C → A 1∈Set.range C :=
    common_neighbor_of_missing_turn hN2
      ⟨A,⟨2,rfl⟩,⟨1,rfl⟩,⟨3,rfl⟩⟩
      ⟨B,⟨2,(heq 2 (by decide)).symm⟩,⟨1,(heq 1 (by decide)).symm⟩,⟨3,rfl⟩⟩
      (hbad (A 2))
  have hr0 := incidence_reverse hvt hf0
  have hr2 := incidence_reverse hvt hf2
  have hcommon (y : V) (hy : G.Adj (A 0) y)
      (hAy : y∈Set.range A) (hBy : y∈Set.range B) : y=A 1 := by
    obtain ⟨i,hi⟩ := hAy
    have hi2 : i.val≤2 := (hmem i).mp (by rw [hi]; exact hBy)
    have hadj : (cycleGraph 12).Adj 0 i := (ThetaSixNoFourth.copy_adj_iff hmin A 0 i).mp
      (by simpa [hi] using hy)
    have hfinite : ∀ i : Fin 12, (cycleGraph 12).Adj 0 i → i.val≤2 → i=1 := by decide
    exact hi.symm.trans (congrArg A (hfinite i hadj hi2))
  obtain ⟨g,hg⟩ := hvt (A 1) (A 0)
  have hpre (C : (cycleGraph 12).Copy G) (hC : A 0∈Set.range C) :
      A 1∈Set.range (g.symm.toCopy.comp C) := by
    have hh := (range_comp_iso g.symm C (A 0)).mpr hC
    simpa only [← hg,g.symm_apply_apply] using hh
  have htransport (x : V)
      (hx : ∀ C : (cycleGraph 12).Copy G, A 1∈Set.range C → x∈Set.range C)
      (C : (cycleGraph 12).Copy G) (hC : A 0∈Set.range C) : g x∈Set.range C := by
    obtain ⟨i,hi⟩ := hx (g.symm.toCopy.comp C) (hpre C hC)
    exact ⟨i,by simpa using congrArg g hi⟩
  have hG0 : G.Adj (A 0) (g (A 0)) := by
    have hh : G.Adj (g (A 1)) (g (A 0)) := g.toHom.map_rel' (A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 1 0))
    simpa only [hg] using hh
  have hG2 : G.Adj (A 0) (g (A 2)) := by
    have hh : G.Adj (g (A 1)) (g (A 2)) := g.toHom.map_rel' (A.toHom.map_rel' (by decide : (cycleGraph 12).Adj 1 2))
    simpa only [hg] using hh
  have hzero : g (A 0)=A 1 := hcommon _ hG0
    (htransport _ hr0 A ⟨0,rfl⟩)
    (htransport _ hr0 B ⟨0,(heq 0 (by decide)).symm⟩)
  have htwo : g (A 2)=A 1 := hcommon _ hG2
    (htransport _ hr2 A ⟨0,rfl⟩)
    (htransport _ hr2 B ⟨0,(heq 0 (by decide)).symm⟩)
  exact (by decide : (0 : Fin 12)≠2) (A.injective (g.injective (hzero.trans htwo.symm)))

/-- Every ordered nonbacktracking two-edge path lies on a C12. -/
theorem all_two_paths_of_clean_theta_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (htheta : DodecagonTheta.CleanTheta G 2) :
    ∀ x v y, G.Adj x v → G.Adj v y → x≠y →
      ∃ C : (cycleGraph 12).Copy G, C 0=x ∧ C 1=v ∧ C 2=y := by
  intro x v y hxv hvy hxy
  obtain ⟨C,hv,hx,hy⟩ := turnSupport_of_clean_theta_two G hdeg hvt hmin htheta v
    x y hxv.symm hvy hxy
  obtain ⟨D,h0,h1,h2,_⟩ := align_two_path hmin C hxv hvy hxy hx hv hy
  exact ⟨D,h0,h1,h2⟩

end ThetaTwoCoverage


-- Source: .oma/erdos64-round4/girth12-q2/DodecagonArcs.lean


namespace DodecagonArcs
open SimpleGraph
open Fin.NatCast

lemma step_adj : ∀ i : Fin 12, (cycleGraph 12).Adj i (i + 1) := by decide

private def forward (s : Fin 12) : (d : Nat) → (cycleGraph 12).Walk s (s + (d : Fin 12))
  | 0 => Walk.nil.copy rfl (by simp)
  | d + 1 =>
    (forward s d).concat (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using step_adj (s + (d : Fin 12)))

@[simp] private lemma forward_length (s : Fin 12) (d : Nat) : (forward s d).length = d := by
  induction d with
  | zero => simp [forward]
  | succ d ih => simp [forward, ih]

private lemma arc_ends : ∀ i j : Fin 12, i + ((j - i).val : Fin 12) = j := by decide
private lemma short_direction : ∀ i j : Fin 12, (j - i).val ≤ 6 ∨ (i - j).val ≤ 6 := by decide

lemma exists_short_base_walk (i j : Fin 12) :
    ∃ p : (cycleGraph 12).Walk i j, p.length ≤ 6 := by
  rcases short_direction i j with hf | hr
  · exact ⟨(forward i (j - i).val).copy rfl (arc_ends i j), by simpa using hf⟩
  · exact ⟨((forward j (i - j).val).copy rfl (arc_ends j i)).reverse, by simpa using hr⟩

/-- Every two vertices on a dodecagon admit a walk of at most six edges
which remains inside that dodecagon. -/
theorem exists_short_walk {V : Type*} {G : SimpleGraph V} (c : (cycleGraph 12).Copy G)
    {x y : V} (hx : x ∈ Set.range c) (hy : y ∈ Set.range c) :
    ∃ p : G.Walk x y, p.length ≤ 6 ∧ ∀ v ∈ p.support, v ∈ Set.range c := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨p, hp⟩ := exists_short_base_walk i j
  refine ⟨p.map c.toHom, by simpa using hp, ?_⟩
  intro v hv
  simp only [Walk.support_map, List.mem_map] at hv
  obtain ⟨k, _, rfl⟩ := hv
  exact ⟨k, rfl⟩

end DodecagonArcs


-- Source: .oma/erdos64-round4/girth12-q2/ShortDetourCycle.lean


namespace ShortDetourCycle
open SimpleGraph

/-- A detour avoiding an edge gives a cycle through that edge, without adding
vertices or increasing the detour length. -/
theorem cycle_through_edge_of_detour {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (p : G.Walk y x)
    (havoid : s(x,y) ∉ p.edges) :
    ∃ q : G.Walk x x, q.IsCycle ∧ q.length ≤ p.length + 1 ∧
      s(x,y) ∈ q.edges ∧ (∀ v ∈ q.support, v ∈ x :: p.support) := by
  classical
  let q : G.Walk x x := p.bypass.cons hxy
  have hq : q.IsCycle := (Walk.cons_isCycle_iff _ _).mpr
    ⟨p.bypass_isPath, fun he => havoid (p.edges_bypass_subset_edges he)⟩
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · change p.bypass.length + 1 ≤ p.length + 1
    exact Nat.add_le_add_right p.length_bypass_le_length 1
  · simp [q]
  · intro v hv
    simp only [q, Walk.support_cons, List.mem_cons] at hv ⊢
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr (p.support_bypass_subset_support hv)

/-- In a bipartite graph of girth at least twelve, a detour of at most twelve
edges forces a dodecagon through the avoided edge. -/
theorem cycle12_through_edge_of_short_detour {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    {x y : V} (hxy : G.Adj x y) (p : G.Walk y x)
    (hlen : p.length ≤ 12) (havoid : s(x,y) ∉ p.edges) :
    ∃ q : G.Walk x x, q.IsCycle ∧ q.length = 12 ∧
      s(x,y) ∈ q.edges ∧ (∀ v ∈ q.support, v ∈ x :: p.support) := by
  obtain ⟨q, hq, hlenq, he, hs⟩ := cycle_through_edge_of_detour hxy p havoid
  have hlo := hmin x q hq
  have hp := two_colorable_iff_forall_loop_even.mp hbip x q
  obtain ⟨n, hn⟩ := hp
  exact ⟨q, hq, by omega, he, hs⟩

end ShortDetourCycle


-- Source: .oma/erdos64-round4/girth12-q2/DodecagonSupport.lean


namespace DodecagonSupport
open SimpleGraph

/-- A closed dodecagon walk gives a graph copy with exactly the same support. -/
theorem exists_copy_of_cycle12 {V : Type*} {G : SimpleGraph V} {x : V}
    (p : G.Walk x x) (hp : p.IsCycle) (hlen : p.length = 12) :
    ∃ c : (cycleGraph 12).Copy G, Set.range c = {v | v ∈ p.support} := by
  let f : Fin 12 → V := fun i => p.getVert i.val
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij
  have hadj : ∀ i : Fin 12, G.Adj (f i) (f (i + 1)) := by
    intro i
    dsimp [f]
    by_cases hsmall : i.val + 1 < 12
    · rw [Fin.val_add_one_of_lt' hsmall]
      exact p.adj_getVert_succ (by omega)
    · have hlast : i.val = 11 := by omega
      have hzero : (i + 1).val = 0 := by
        rw [Fin.val_add, Fin.val_one, hlast]
      rw [hzero]
      have he := p.adj_getVert_succ (by omega : i.val < p.length)
      have hend : p.getVert (i.val + 1) = p.getVert 0 := by
        rw [show i.val + 1 = p.length by omega, Walk.getVert_length, Walk.getVert_zero]
      rwa [hend] at he
  let c : (cycleGraph 12).Copy G := {
    toHom := {
      toFun := f
      map_rel' := by
        intro i j hij
        rw [cycleGraph_adj] at hij
        rcases hij with hij | hij
        · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
          rw [heq]
          exact (hadj j).symm
        · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
          rw [heq]
          exact hadj i
    }
    injective' := hinj
  }
  refine ⟨c, ?_⟩
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact p.getVert_mem_support i.val
  · intro hv
    obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    by_cases hilast : i = 12
    · refine ⟨0, ?_⟩
      change p.getVert 0 = v
      rw [hilast, ← hlen, Walk.getVert_length] at hi
      simpa only [Walk.getVert_zero] using hi
    · exact ⟨⟨i, by omega⟩, hi⟩

end DodecagonSupport


-- Source: .oma/erdos64-round4/girth12-q2/CleanDodecagonChain.lean


namespace CleanDodecagonChain
open SimpleGraph Function

abbrev Region := Fin 12 ⊕ (Fin 10 ⊕ Fin 10)

def inner (i : Fin 10) : Fin 12 := ⟨i.val + 2, by omega⟩
lemma inner_injective : Injective inner := by decide
lemma inner_ne_attachment : ∀ i, inner i ≠ 0 ∧ inner i ≠ 1 := by decide

def vertex {V : Type*} {G : SimpleGraph V}
    (c a b : (cycleGraph 12).Copy G) : Region → V
  | .inl i => c i
  | .inr (.inl i) => a (inner i)
  | .inr (.inr i) => b (inner i)

lemma vertex_injective {V : Type*} {G : SimpleGraph V}
    (c a b : (cycleGraph 12).Copy G)
    (hac : ∀ i j, a i = c j → i = 0 ∨ i = 1)
    (hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1)
    (hab : ∀ i j, a i ≠ b j) : Injective (vertex c a b) := by
  intro r s h
  cases r with
  | inl i =>
    cases s with
    | inl j => exact congrArg Sum.inl (c.injective h)
    | inr s =>
      cases s with
      | inl j =>
        exfalso
        rcases hac _ _ h.symm with hj | hj
        · exact (inner_ne_attachment j).1 hj
        · exact (inner_ne_attachment j).2 hj
      | inr j =>
        exfalso
        rcases hbc _ _ h.symm with hj | hj
        · exact (inner_ne_attachment j).1 hj
        · exact (inner_ne_attachment j).2 hj
  | inr r =>
    cases r with
    | inl i =>
      cases s with
      | inl j =>
        exfalso
        rcases hac _ _ h with hi | hi
        · exact (inner_ne_attachment i).1 hi
        · exact (inner_ne_attachment i).2 hi
      | inr s =>
        cases s with
        | inl j =>
          exact congrArg (fun k => Sum.inr (Sum.inl k))
            (inner_injective (a.injective h))
        | inr j => exact False.elim (hab _ _ h)
    | inr i =>
      cases s with
      | inl j =>
        exfalso
        rcases hbc _ _ h with hi | hi
        · exact (inner_ne_attachment i).1 hi
        · exact (inner_ne_attachment i).2 hi
      | inr s =>
        cases s with
        | inl j => exact False.elim (hab _ _ h.symm)
        | inr j =>
          exact congrArg (fun k => Sum.inr (Sum.inr k))
            (inner_injective (b.injective h))

-- Central cycle vertices 0,1 are the first shared edge, and 2,3 the second.
-- The outside faces are traversed in reverse along their other eleven edges.
def order : Fin 32 → Region :=
  ![.inl 0, .inr (.inl 9), .inr (.inl 8), .inr (.inl 7), .inr (.inl 6),
    .inr (.inl 5), .inr (.inl 4), .inr (.inl 3), .inr (.inl 2), .inr (.inl 1),
    .inr (.inl 0), .inl 1, .inl 2, .inr (.inr 9), .inr (.inr 8), .inr (.inr 7),
    .inr (.inr 6), .inr (.inr 5), .inr (.inr 4), .inr (.inr 3), .inr (.inr 2),
    .inr (.inr 1), .inr (.inr 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7,
    .inl 8, .inl 9, .inl 10, .inl 11]

set_option maxRecDepth 100000 in
lemma order_injective : Injective order := by decide

/-- Three dodecagons forming a clean chain give a C32. No girth, transitivity,
or coloring hypothesis is needed once these exact intersection data are known. -/
theorem cycle32_of_clean_chain {V : Type*} {G : SimpleGraph V}
    (c a b : (cycleGraph 12).Copy G)
    (ha0 : a 0 = c 0) (ha1 : a 1 = c 1)
    (hb0 : b 0 = c 2) (hb1 : b 1 = c 3)
    (hac : ∀ i j, a i = c j → i = 0 ∨ i = 1)
    (hbc : ∀ i j, b i = c j → i = 0 ∨ i = 1)
    (hab : ∀ i j, a i ≠ b j) : cycleGraph 32 ⊑ G := by
  let f : Fin 32 → V := fun i => vertex c a b (order i)
  have hinj : Injective f := (vertex_injective c a b hac hbc hab).comp order_injective
  have hadj : ∀ i : Fin 32, G.Adj (f i) (f (i + 1)) := by
    intro i
    fin_cases i
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (0 : Fin 12) 11)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (11 : Fin 12) 10)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (10 : Fin 12) 9)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (9 : Fin 12) 8)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (8 : Fin 12) 7)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (7 : Fin 12) 6)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (6 : Fin 12) 5)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (5 : Fin 12) 4)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (4 : Fin 12) 3)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (3 : Fin 12) 2)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        a.toHom.map_rel' (by decide : (cycleGraph 12).Adj (2 : Fin 12) 1)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (1 : Fin 12) 2)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (0 : Fin 12) 11)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (11 : Fin 12) 10)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (10 : Fin 12) 9)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (9 : Fin 12) 8)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (8 : Fin 12) 7)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (7 : Fin 12) 6)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (6 : Fin 12) 5)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (5 : Fin 12) 4)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (4 : Fin 12) 3)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (3 : Fin 12) 2)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        b.toHom.map_rel' (by decide : (cycleGraph 12).Adj (2 : Fin 12) 1)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (3 : Fin 12) 4)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (4 : Fin 12) 5)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (5 : Fin 12) 6)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (6 : Fin 12) 7)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (7 : Fin 12) 8)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (8 : Fin 12) 9)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (9 : Fin 12) 10)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (10 : Fin 12) 11)
    · simpa [f, order, vertex, inner, ha0, ha1, hb0, hb1] using
        c.toHom.map_rel' (by decide : (cycleGraph 12).Adj (11 : Fin 12) 0)
  refine ⟨{
    toHom := { toFun := f, map_rel' := ?_ }
    injective' := hinj
  }⟩
  intro i j hij
  rw [cycleGraph_adj] at hij
  rcases hij with hij | hij
  · have heq : i = j + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact (hadj j).symm
  · have heq : j = i + 1 := (sub_eq_iff_eq_add').mp hij
    rw [heq]
    exact hadj i

end CleanDodecagonChain


-- Source: .oma/erdos64-round6/theta3/ThetaThreeMatching.lean


/-! A missing shortest-cycle turn yields a canonical matching when a clean
theta3 supplies two distinct turn types at every vertex. -/
namespace ThetaThreeMatching
open SimpleGraph Function
open Fin.NatCast

def Universal {V : Type*} (G : SimpleGraph V) (v w : V) : Prop :=
  G.Adj v w ∧ ∀ C : (cycleGraph 12).Copy G, v ∈ Set.range C → w ∈ Set.range C

def HasMate {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v, ∃! w, Universal G v w

theorem range_comp_iso {V : Type*} {G : SimpleGraph V}
    (g : G ≃g G) (C : (cycleGraph 12).Copy G) (x : V) :
    g x ∈ Set.range (g.toCopy.comp C) ↔ x ∈ Set.range C := by
  constructor
  · rintro ⟨i,hi⟩; exact ⟨i,g.injective hi⟩
  · rintro ⟨i,hi⟩; exact ⟨i,congrArg g hi⟩

theorem universal_map {V : Type*} {G : SimpleGraph V}
    (g : G ≃g G) {v w : V} (h : Universal G v w) :
    Universal G (g v) (g w) := by
  refine ⟨g.toHom.map_rel' h.1, ?_⟩
  intro C hC
  have hv : v ∈ Set.range (g.symm.toCopy.comp C) := by
    simpa using (range_comp_iso g.symm C (g v)).mpr hC
  obtain ⟨i,hi⟩ := h.2 _ hv
  exact ⟨i,by simpa using congrArg g hi⟩

theorem hasMate_of_clean_theta_three_missing {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (htheta : DodecagonTheta.CleanTheta G 3)
    (hbad : ∃ v, ¬ ThetaTwoCoverage.TurnSupport G v) : HasMate G := by
  classical
  obtain ⟨A,B,hmem,heq⟩ := htheta
  obtain ⟨z,hz⟩ := hbad
  have hbad0 : ¬ ThetaTwoCoverage.TurnSupport G (A 0) := by
    intro h
    obtain ⟨g,hg⟩ := hvt (A 0) z
    exact hz (by simpa only [hg] using ThetaTwoCoverage.turnSupport_map g h)
  have hA11B : A 11 ∉ Set.range B := by
    intro h
    have := (hmem 11).mp h
    omega
  have hB11A : B 11 ∉ Set.range A := by
    rintro ⟨i,hi⟩
    have hi3 := (hmem i).mp ⟨11,hi.symm⟩
    have hi11 : i=11 := B.injective ((heq i hi3).symm.trans hi)
    subst i
    omega
  have hN : G.neighborFinset (A 0)={A 1,A 11,B 11} := by
    apply ThetaTwoCoverage.neighborFinset_of_three hdeg
    · exact A.toHom.map_rel' (by decide)
    · exact A.toHom.map_rel' (by decide)
    · rw [heq 0 (by decide)]; exact B.toHom.map_rel' (by decide)
    · exact fun h => (by decide : (1 : Fin 12)≠11) (A.injective h)
    · rw [heq 1 (by decide)]
      exact fun h => (by decide : (1 : Fin 12)≠11) (B.injective h)
    · exact fun h => hA11B ⟨11,h.symm⟩
  have hp : Universal G (A 0) (A 1) := by
    refine ⟨A.toHom.map_rel' (by decide), ?_⟩
    exact ThetaTwoCoverage.common_neighbor_of_missing_turn hN
      ⟨A,⟨0,rfl⟩,⟨1,rfl⟩,⟨11,rfl⟩⟩
      ⟨B,⟨0,(heq 0 (by decide)).symm⟩,⟨1,(heq 1 (by decide)).symm⟩,⟨11,rfl⟩⟩ hbad0
  have huniq : ∀ w, Universal G (A 0) w → w=A 1 := by
    intro w hw
    have hwA := hw.2 A ⟨0,rfl⟩
    have hwB := hw.2 B ⟨0,(heq 0 (by decide)).symm⟩
    have hwN := (G.mem_neighborFinset _ _).mpr hw.1
    rw [hN] at hwN
    simp only [Finset.mem_insert,Finset.mem_singleton] at hwN
    rcases hwN with h | h | h
    · exact h
    · exact False.elim (hA11B (h ▸ hwB))
    · exact False.elim (hB11A (h ▸ hwA))
  intro v
  obtain ⟨g,hg⟩ := hvt (A 0) v
  refine ⟨g (A 1), by simpa only [hg] using universal_map g hp, ?_⟩
  intro w hw
  have hw' : Universal G (A 0) (g.symm w) := by
    have hh := universal_map g.symm hw
    simpa only [←hg,g.symm_apply_apply] using hh
  have he := congrArg g (huniq _ hw')
  simpa using he

noncomputable def mate {V : Type*} {G : SimpleGraph V} (hm : HasMate G) (v : V) : V :=
  Classical.choose (hm v)

theorem mate_spec {V : Type*} {G : SimpleGraph V} (hm : HasMate G) (v : V) :
    Universal G v (mate hm v) := (Classical.choose_spec (hm v)).1

theorem mate_eq_of_universal {V : Type*} {G : SimpleGraph V} (hm : HasMate G)
    {v w : V} (h : Universal G v w) : mate hm v=w :=
  ((Classical.choose_spec (hm v)).2 w h).symm

theorem universal_reverse {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) {v w : V}
    (h : Universal G v w) : Universal G w v :=
  ⟨h.1.symm,ThetaTwoCoverage.incidence_reverse hvt h.2⟩

theorem mate_involution {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) (v : V) :
    mate hm (mate hm v)=v := mate_eq_of_universal hm (universal_reverse hvt (mate_spec hm v))

theorem mate_adj {V : Type*} {G : SimpleGraph V} (hm : HasMate G) (v : V) :
    G.Adj v (mate hm v) := (mate_spec hm v).1

theorem mate_mem {V : Type*} {G : SimpleGraph V} (hm : HasMate G)
    (C : (cycleGraph 12).Copy G) {v : V} (hv : v ∈ Set.range C) :
    mate hm v ∈ Set.range C := (mate_spec hm v).2 C hv

theorem mate_ne {V : Type*} {G : SimpleGraph V} (hm : HasMate G) (v : V) :
    v ≠ mate hm v := (mate_adj hm v).ne

theorem mate_on_cycle {V : Type*} {G : SimpleGraph V} (hm : HasMate G)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (C : (cycleGraph 12).Copy G) (i : Fin 12) :
    mate hm (C i)=C (i+1) ∨ mate hm (C i)=C (i+11) := by
  obtain ⟨j,hj⟩ := mate_mem hm C (show C i ∈ Set.range C from ⟨i,rfl⟩)
  have hadj : (cycleGraph 12).Adj i j := (ThetaSixNoFourth.copy_adj_iff hmin C i j).mp
    (by rw [hj]; exact mate_adj hm (C i))
  have hf : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j=i+1 ∨ j=i+11 := by decide
  rcases hf i j hadj with h | h
  · exact Or.inl (hj.symm.trans (congrArg C h))
  · exact Or.inr (hj.symm.trans (congrArg C h))

theorem mate_forward_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (C : (cycleGraph 12).Copy G) (i : Fin 12) :
    (mate hm (C (i+1))=C ((i+1)+1)) ↔ ¬ mate hm (C i)=C (i+1) := by
  have hback : ∀ i : Fin 12, (i+1)+11=i := by decide
  have hne : ∀ i : Fin 12, i≠(i+1)+1 := by decide
  constructor
  · intro h hp
    have hr : mate hm (C (i+1))=C i := by rw [← hp,mate_involution hm hvt]
    exact hne i (C.injective (hr.symm.trans h))
  · intro hn
    rcases mate_on_cycle hm hmin C (i+1) with h | h
    · exact h
    · rw [hback] at h
      have hr : mate hm (C i)=C (i+1) := by rw [←h,mate_involution hm hvt]
      exact False.elim (hn hr)

end ThetaThreeMatching


-- Source: .oma/erdos64-round6/theta3/ThetaThreeGeometry.lean


/-! Geometric consequences of the canonical matching and absence of theta5. -/
namespace ThetaThreeGeometry
open SimpleGraph Function ThetaThreeMatching
open Fin.NatCast

theorem aligned_overlap_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (A B : (cycleGraph 12).Copy G) (l : Fin 7) (hl : 1≤l.val)
    (hmem : ∀ i : Fin 12, A i∈Set.range B ↔ i.val≤l.val) :
    l.val=1 ∨ l.val=3 ∨ l.val=5 := by
  have hM0 : mate hm (A 0)=A 1 := by
    rcases mate_on_cycle hm hmin A 0 with h | h
    · exact h
    · have hx := mate_mem hm B ((hmem 0).mpr (by omega))
      rw [h] at hx
      have := (hmem 11).mp hx
      have := l.isLt
      omega
  let k : Fin 12 := ⟨l.val,by have := l.isLt; omega⟩
  have hEnd : mate hm (A k)=A (k+11) := by
    rcases mate_on_cycle hm hmin A k with h | h
    · have hx := mate_mem hm B ((hmem k).mpr (by simp [k]))
      rw [h] at hx
      have hh := (hmem (k+1)).mp hx
      have hk1 : (k+1).val=l.val+1 := by
        rw [Fin.val_add_one_of_lt' (by dsimp [k]; have := l.isLt; omega)]
      rw [hk1] at hh
      omega
    · exact h
  have hM1 : ¬mate hm (A 1)=A 2 := by
    intro h
    exact (mate_forward_iff hm hvt hmin A 0).mp h hM0
  have hM2 : mate hm (A 2)=A 3 := (mate_forward_iff hm hvt hmin A 1).mpr hM1
  have hM3 : ¬mate hm (A 3)=A 4 := by
    intro h
    exact (mate_forward_iff hm hvt hmin A 2).mp h hM2
  have hM4 : mate hm (A 4)=A 5 := (mate_forward_iff hm hvt hmin A 3).mpr hM3
  have hM5 : ¬mate hm (A 5)=A 6 := by
    intro h
    exact (mate_forward_iff hm hvt hmin A 4).mp h hM4
  have hM6 : mate hm (A 6)=A 7 := (mate_forward_iff hm hvt hmin A 5).mpr hM5
  fin_cases l
  · change 1≤0 at hl
    omega
  · exact Or.inl rfl
  · have hh : mate hm (A 2)=A 1 := by simpa [k] using hEnd
    exact False.elim ((by decide : (3 : Fin 12)≠1) (A.injective (hM2.symm.trans hh)))
  · exact Or.inr (Or.inl rfl)
  · have hh : mate hm (A 4)=A 3 := by simpa [k] using hEnd
    exact False.elim ((by decide : (5 : Fin 12)≠3) (A.injective (hM4.symm.trans hh)))
  · exact Or.inr (Or.inr rfl)
  · have hh : mate hm (A 6)=A 5 := by simpa [k] using hEnd
    exact False.elim ((by decide : (7 : Fin 12)≠5) (A.injective (hM6.symm.trans hh)))

theorem small_intersection_pattern {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : HasMate G)
    (hdeg : ∀ v, G.degree v≤3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D)
    (hmeet : ∃ i, C i∈Set.range D) :
    ∃ s : Fin 12, ∀ i : Fin 12, C i∈Set.range D → (i-s).val≤3 := by
  obtain ⟨s,l,hl,hpat⟩ := CubicDodecagonIntersection.intersection_interval hdeg hmin C D hne hmeet
  obtain ⟨A,B,_,_,hmem,heq⟩ := DodecagonTheta.align_interval hmin C D s l hl hpat
  have hodd := aligned_overlap_odd hm hvt hmin A B l hl hmem
  have hle : l.val≤3 := by
    rcases hodd with h | h | h
    · omega
    · omega
    · apply False.elim
      apply hno5
      exact ⟨A,B,by simpa only [h] using hmem,by simpa only [h] using heq⟩
  exact ⟨s,fun i hi => (hpat i).mp hi |>.trans hle⟩

theorem intersection_cover_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : HasMate G)
    (hdeg : ∀ v, G.degree v≤3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D)
    (hmeet : ∃ i, C i∈Set.range D) :
    ∃ S : Finset V, S.card≤4 ∧
      ∀ v, v∈Set.range C → v∈Set.range D → v∈S := by
  classical
  obtain ⟨s,hs⟩ := small_intersection_pattern hm hdeg hvt hmin hno5 C D hne hmeet
  let I : Finset (Fin 12) := Finset.univ.filter (fun i => (i-s).val≤3)
  have hI : I.card=4 := by
    have hf : ∀ s : Fin 12, (Finset.univ.filter (fun i : Fin 12 => (i-s).val≤3)).card=4 := by decide
    exact hf s
  refine ⟨I.image C,?_,?_⟩
  · calc
      _ ≤ I.card := Finset.card_image_le
      _ = 4 := hI
  · rintro v ⟨i,rfl⟩ hvD
    exact Finset.mem_image.mpr ⟨i,by simp only [I,Finset.mem_filter,Finset.mem_univ,true_and]; exact hs i hvD,rfl⟩

theorem five_common_force_equal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : HasMate G)
    (hdeg : ∀ v, G.degree v≤3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    (C D : (cycleGraph 12).Copy G)
    (h : ∀ i : Fin 5, C (10+(i : Fin 12))∈Set.range D) : Set.range C=Set.range D := by
  by_contra hne
  obtain ⟨s,hs⟩ := small_intersection_pattern hm hdeg hvt hmin hno5 C D hne ⟨10,h 0⟩
  have hf : ∀ s : Fin 12, ¬∀ i : Fin 5, (10+(i : Fin 12)-s).val≤3 := by decide
  exact hf s (fun i => hs _ (h i))

/-- A matching-edge cell contains at most one distinct C12 support. -/
theorem cell_unique {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : HasMate G)
    (hdeg : ∀ v, G.degree v≤3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    (C D : (cycleGraph 12).Copy G) (hM : mate hm (C 0)=C 1)
    (h0 : C 0∈Set.range D) (h1 : C 1∈Set.range D)
    (h11 : C 11∈Set.range D) (h2 : C 2∈Set.range D) :
    Set.range C=Set.range D := by
  have hM11 : mate hm (C 11)=C 10 := by
    rcases mate_on_cycle hm hmin C 11 with h | h
    · have hh : mate hm (C 11)=C 0 := h
      have hr : mate hm (C 0)=C 11 := by rw [← hh,mate_involution hm hvt]
      exact False.elim ((by decide : (1 : Fin 12)≠11) (C.injective (hM.symm.trans hr)))
    · exact h
  have h10 : C 10∈Set.range D := by simpa only [hM11] using mate_mem hm D h11
  apply five_common_force_equal hm hdeg hvt hmin hno5 C D
  intro i
  fin_cases i
  · exact h10
  · exact h11
  · exact h0
  · exact h1
  · exact h2

theorem edge_intersection_of_divergence {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (C D : (cycleGraph 12).Copy G) (h0 : C 0∈Set.range D) (h1 : C 1∈Set.range D)
    (hn11 : C 11∉Set.range D) (hn2 : C 2∉Set.range D) :
    ∀ i : Fin 12, C i∈Set.range D ↔ i=0 ∨ i=1 := by
  have hne : Set.range C≠Set.range D := by
    intro h
    exact hn11 (h ▸ (show C 11∈Set.range C from ⟨11,rfl⟩))
  obtain ⟨s,l,hl,hpat⟩ := CubicDodecagonIntersection.intersection_interval hdeg hmin C D hne ⟨0,h0⟩
  have hf : ∀ s : Fin 12, ∀ l : Fin 7, 1≤l.val →
      (0-s).val≤l.val → (1-s).val≤l.val →
      ¬(11-s).val≤l.val → ¬(2-s).val≤l.val →
      ∀ i : Fin 12, (i-s).val≤l.val ↔ i=0 ∨ i=1 := by decide
  intro i
  rw [hpat i]
  exact hf s l hl ((hpat 0).mp h0) ((hpat 1).mp h1)
    (fun h => hn11 ((hpat 11).mpr h)) (fun h => hn2 ((hpat 2).mpr h)) i

theorem outer_disjoint {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : HasMate G) (hdeg : ∀ v, G.degree v≤3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    (a b : (cycleGraph 12).Copy G) {x y : V}
    (hx : x∈Set.range a) (hy : y∈Set.range b) (hxy : G.Adj x y)
    (hyNotA : y∉Set.range a) (hxNotB : x∉Set.range b) :
    Disjoint (Set.range a) (Set.range b) := by
  classical
  apply Set.disjoint_left.mpr
  intro w hwa hwb
  obtain ⟨pa,hpaLen,hpaS⟩ := DodecagonArcs.exists_short_walk a hx hwa
  obtain ⟨pb,hpbLen,hpbS⟩ := DodecagonArcs.exists_short_walk b hy hwb
  have hpaAvoid : s(x,y)∉pa.edges := by
    intro he
    exact hyNotA (hpaS y (pa.snd_mem_support_of_mem_edges he))
  have hpbAvoid : s(x,y)∉pb.edges := by
    intro he
    exact hxNotB (hpbS x (pb.fst_mem_support_of_mem_edges he))
  let p : G.Walk y x := pb.append pa.reverse
  have hpLen : p.length≤12 := by
    simp only [p,Walk.length_append,Walk.length_reverse]
    omega
  have hpAvoid : s(x,y)∉p.edges := by
    simp only [p,Walk.edges_append,Walk.edges_reverse,List.mem_append,List.mem_reverse]
    exact not_or.mpr ⟨hpbAvoid,hpaAvoid⟩
  have hpS : ∀ v∈p.support, v∈Set.range a ∨ v∈Set.range b := by
    intro v hv
    simp only [p,Walk.support_append,Walk.support_reverse,List.mem_append] at hv
    rcases hv with hv | hv
    · exact Or.inr (hpbS v hv)
    · exact Or.inl (hpaS v (List.mem_reverse.mp (List.mem_of_mem_tail hv)))
  obtain ⟨q,hq,hqLen,hqEdge,hqS⟩ :=
    ShortDetourCycle.cycle12_through_edge_of_short_detour hbip hmin hxy p hpLen hpAvoid
  obtain ⟨Q,hQRange⟩ := DodecagonSupport.exists_copy_of_cycle12 q hq hqLen
  have hxQ : x∈Set.range Q := by rw [hQRange]; exact q.start_mem_support
  have hyQ : y∈Set.range Q := by rw [hQRange]; exact q.snd_mem_support_of_mem_edges hqEdge
  have hQA : Set.range Q≠Set.range a := by intro he; exact hyNotA (he ▸ hyQ)
  have hQB : Set.range Q≠Set.range b := by intro he; exact hxNotB (he ▸ hxQ)
  obtain ⟨S,hS,hScover⟩ := intersection_cover_four hm hdeg hvt hmin hno5 Q a hQA
    (by obtain ⟨i,hi⟩ := hxQ; exact ⟨i,by rw [hi]; exact hx⟩)
  obtain ⟨T,hT,hTcover⟩ := intersection_cover_four hm hdeg hvt hmin hno5 Q b hQB
    (by obtain ⟨i,hi⟩ := hyQ; exact ⟨i,by rw [hi]; exact hy⟩)
  have hCover : ∀ z, z∈Set.range Q → z∈Set.range a ∨ z∈Set.range b := by
    intro z hz
    have hzS : z∈q.support := by rwa [hQRange] at hz
    have hh := hqS z hzS
    simp only [List.mem_cons] at hh
    rcases hh with hzEq | hzP
    · exact Or.inl (by simpa only [hzEq] using hx)
    · exact hpS z hzP
  have hSub : Finset.univ.image Q ⊆ S∪T := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    have hiQ : Q i∈Set.range Q := ⟨i,rfl⟩
    apply Finset.mem_union.mpr
    rcases hCover (Q i) hiQ with hiA | hiB
    · exact Or.inl (hScover _ hiQ hiA)
    · exact Or.inr (hTcover _ hiQ hiB)
  have hCard : (Finset.univ.image Q).card=12 := by
    change (Finset.univ.image Q.toHom).card=12
    rw [Finset.card_image_of_injective _ Q.injective,Finset.card_univ,Fintype.card_fin]
  have hLe := Finset.card_le_card hSub
  have hUnion := Finset.card_union_le S T
  omega

end ThetaThreeGeometry


-- Source: .oma/erdos64-round6/theta3/ThetaThreeSelection.lean


/-! Existential opposite-corner selection at matching edges.  No quotient
of cycle parametrizations or global cycle-count signature is needed. -/
namespace ThetaThreeSelection
open SimpleGraph Function ThetaThreeMatching ThetaThreeGeometry
open Fin.NatCast

def TripleAt {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ A B C : (cycleGraph 12).Copy G,
    v∈Set.range A ∧ v∈Set.range B ∧ v∈Set.range C ∧
    Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range B≠Set.range C

theorem support_ne_map {V : Type*} {G : SimpleGraph V} (g : G ≃g G)
    (C D : (cycleGraph 12).Copy G) (hne : Set.range C≠Set.range D) :
    Set.range (g.toCopy.comp C)≠Set.range (g.toCopy.comp D) := by
  intro he
  apply hne
  ext v
  have hC := range_comp_iso g C v
  have hD := range_comp_iso g D v
  rw [he] at hC
  exact hC.symm.trans hD

theorem triple_everywhere {V : Type*} {G : SimpleGraph V}
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y) (htriple : ∃ v, TripleAt G v) :
    ∀ v, TripleAt G v := by
  obtain ⟨v,A,B,C,hA,hB,hC,hAB,hAC,hBC⟩ := htriple
  intro w
  obtain ⟨g,hg⟩ := hvt v w
  refine ⟨g.toCopy.comp A,g.toCopy.comp B,g.toCopy.comp C,?_,?_,?_,
    support_ne_map g A B hAB,support_ne_map g A C hAC,support_ne_map g B C hBC⟩
  · rw [←hg]; exact (range_comp_iso g A v).mpr hA
  · rw [←hg]; exact (range_comp_iso g B v).mpr hB
  · rw [←hg]; exact (range_comp_iso g C v).mpr hC

theorem two_distinct_other {V : Type*} {G : SimpleGraph V} {v : V}
    (htriple : TripleAt G v) (C : (cycleGraph 12).Copy G) :
    ∃ A B : (cycleGraph 12).Copy G, v∈Set.range A ∧ v∈Set.range B ∧
      Set.range A≠Set.range B ∧ Set.range A≠Set.range C ∧ Set.range B≠Set.range C := by
  obtain ⟨A,B,D,hA,hB,hD,hAB,hAD,hBD⟩ := htriple
  by_cases hAC : Set.range A=Set.range C
  · exact ⟨B,D,hB,hD,hBD,fun hBC => hAB (hAC.trans hBC.symm),
      fun hDC => hAD (hAC.trans hDC.symm)⟩
  · by_cases hBC : Set.range B=Set.range C
    · exact ⟨A,D,hA,hD,hAD,hAC,fun hDC => hBD (hBC.trans hDC.symm)⟩
    · exact ⟨A,B,hA,hB,hAB,hAC,hBC⟩

theorem align_edge {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (C : (cycleGraph 12).Copy G) {v w : V}
    (hv : v∈Set.range C) (hw : w∈Set.range C) (hadj : G.Adj v w) :
    ∃ D : (cycleGraph 12).Copy G, D 0=v ∧ D 1=w ∧ Set.range D=Set.range C := by
  obtain ⟨i,hi⟩ := hv
  obtain ⟨j,hj⟩ := hw
  have hij : (cycleGraph 12).Adj i j := (ThetaSixNoFourth.copy_adj_iff hmin C i j).mp
    (by simpa only [hi,hj] using hadj)
  have hf : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → ∃ flip : Bool,
      DodecagonTheta.reindex i flip 0=i ∧ DodecagonTheta.reindex i flip 1=j := by decide
  obtain ⟨flip,h0,h1⟩ := hf i j hij
  refine ⟨DodecagonTheta.reparam C i flip,?_,?_,DodecagonTheta.range_reparam C i flip⟩
  · change C (DodecagonTheta.reindex i flip 0)=v
    rw [h0,hi]
  · change C (DodecagonTheta.reindex i flip 1)=w
    rw [h1,hj]

theorem neighbor_mem_iff {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (C : (cycleGraph 12).Copy G) (i : Fin 12) {x : V} (hx : G.Adj (C i) x) :
    x∈Set.range C ↔ x=C (i+1) ∨ x=C (i+11) := by
  constructor
  · rintro ⟨j,hj⟩
    have hij : (cycleGraph 12).Adj i j := (ThetaSixNoFourth.copy_adj_iff hmin C i j).mp
      (by simpa only [hj] using hx)
    have hf : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j=i+1 ∨ j=i+11 := by decide
    rcases hf i j hij with h | h
    · exact Or.inl (hj.symm.trans (congrArg C h))
    · exact Or.inr (hj.symm.trans (congrArg C h))
  · rintro (rfl | rfl)
    · exact ⟨i+1,rfl⟩
    · exact ⟨i+11,rfl⟩

theorem third_neighbor {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (v x y : V) (hxy : x≠y) :
    ∃ z, G.Adj v z ∧ z≠x ∧ z≠y := by
  classical
  by_contra hn
  have hsub : G.neighborFinset v ⊆ ({x,y} : Finset V) := by
    intro z hz
    have hz' : z=x ∨ z=y := by
      by_contra h
      exact hn ⟨z,(G.mem_neighborFinset _ _).mp hz,(not_or.mp h).1,(not_or.mp h).2⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hz'
  have hle := Finset.card_le_card hsub
  have hc : (G.neighborFinset v).card=3 := hdeg v
  have hd : ({x,y} : Finset V).card=2 := by simp [hxy]
  omega

theorem cycle_one_of_two {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : HasMate G)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    {v w x y : V} (hM : mate hm v=w)
    (hN : G.neighborFinset v={w,x,y}) (hwx : w≠x) (hwy : w≠y) (hxy : x≠y)
    (C : (cycleGraph 12).Copy G) (hv : v∈Set.range C) :
    (x∈Set.range C ∧ y∉Set.range C) ∨ (y∈Set.range C ∧ x∉Set.range C) := by
  classical
  have hw : w∈Set.range C := by rw [←hM]; exact mate_mem hm C hv
  obtain ⟨D,h0,h1,hR⟩ := align_edge hmin C hv hw (by rw [←hM]; exact mate_adj hm v)
  have hDx : G.Adj (D 0) x := by
    rw [h0]
    apply (G.mem_neighborFinset _ _).mp
    rw [hN]
    simp
  have hDy : G.Adj (D 0) y := by
    rw [h0]
    apply (G.mem_neighborFinset _ _).mp
    rw [hN]
    simp
  have hxiff : x∈Set.range D ↔ x=D 11 := by
    rw [neighbor_mem_iff hmin D 0 hDx]
    change (x=D 1 ∨ x=D 11) ↔ x=D 11
    exact or_iff_right (by simpa only [h1] using hwx.symm)
  have hyiff : y∈Set.range D ↔ y=D 11 := by
    rw [neighbor_mem_iff hmin D 0 hDy]
    change (y=D 1 ∨ y=D 11) ↔ y=D 11
    exact or_iff_right (by simpa only [h1] using hwy.symm)
  have h11 : D 11=x ∨ D 11=y := by
    have hh : D 11∈G.neighborFinset v := (G.mem_neighborFinset _ _).mpr
      (by rw [←h0]; exact D.toHom.map_rel' (by decide))
    rw [hN] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with hh | hh | hh
    · exact False.elim ((by decide : (11 : Fin 12)≠1) (D.injective (hh.trans h1.symm)))
    · exact Or.inl hh
    · exact Or.inr hh
  rw [←hR]
  rcases h11 with h | h
  · exact Or.inl ⟨hxiff.mpr h.symm,fun hy => hxy (h.symm.trans (hyiff.mp hy).symm)⟩
  · exact Or.inr ⟨hyiff.mpr h.symm,fun hx => hxy ((hxiff.mp hx).trans h)⟩

def UniqueEdge {V : Type*} (G : SimpleGraph V) (v x : V) : Prop :=
  ∀ C D : (cycleGraph 12).Copy G,
    v∈Set.range C → x∈Set.range C → v∈Set.range D → x∈Set.range D →
    Set.range C=Set.range D

theorem uniqueEdge_symm {V : Type*} {G : SimpleGraph V} {v x : V}
    (h : UniqueEdge G v x) : UniqueEdge G x v := by
  intro C D hC1 hC0 hD1 hD0
  exact h C D hC0 hC1 hD0 hD1

theorem edge_covered {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : HasMate G) (hdeg : ∀ v, G.degree v=3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (htriple : ∀ v, TripleAt G v) {v x : V}
    (hx : G.Adj v x) (hxM : x≠mate hm v) :
    ∃ C : (cycleGraph 12).Copy G, v∈Set.range C ∧ x∈Set.range C := by
  classical
  by_contra hn
  have hnot : ∀ C : (cycleGraph 12).Copy G, v∈Set.range C → x∉Set.range C := by
    intro C hv hxC
    exact hn ⟨C,hv,hxC⟩
  obtain ⟨C,_,_,hv,_,_,_,_,_⟩ := htriple v
  have hw := mate_mem hm C hv
  obtain ⟨D,h0,h1,hR⟩ := align_edge hmin C hv hw (mate_adj hm v)
  have hyx : D 11≠x := by
    intro h
    exact hnot C hv (hR ▸ (show x∈Set.range D from ⟨11,h⟩))
  have hwy : mate hm v≠D 11 := by
    intro h
    exact (by decide : (1 : Fin 12)≠11) (D.injective (h1.trans h))
  have hN : G.neighborFinset v={mate hm v,D 11,x} := by
    apply ThetaTwoCoverage.neighborFinset_of_three hdeg
    · exact mate_adj hm v
    · rw [←h0]; exact D.toHom.map_rel' (by decide)
    · exact hx
    · exact hwy
    · exact hxM.symm
    · exact hyx
  have hy : Universal G v (D 11) := by
    refine ⟨by rw [←h0]; exact D.toHom.map_rel' (by decide),?_⟩
    intro E hvE
    rcases cycle_one_of_two hm hmin rfl hN hwy hxM.symm hyx E hvE with h | h
    · exact h.1
    · exact False.elim (hnot E hvE h.1)
  exact hwy (mate_eq_of_universal hm hy)

theorem cell_unique_general {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : HasMate G)
    (hdeg : ∀ v, G.degree v≤3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    {v w x y : V} (hM : mate hm v=w)
    (hx : G.Adj v x) (hy : G.Adj w y) (hxw : x≠w) (hyv : y≠v)
    (C D : (cycleGraph 12).Copy G)
    (hCv : v∈Set.range C) (hCx : x∈Set.range C) (hCy : y∈Set.range C)
    (hDv : v∈Set.range D) (hDx : x∈Set.range D) (hDy : y∈Set.range D) :
    Set.range C=Set.range D := by
  have hCw : w∈Set.range C := by rw [←hM]; exact mate_mem hm C hCv
  have hDw : w∈Set.range D := by rw [←hM]; exact mate_mem hm D hDv
  obtain ⟨E,h0,h1,hR⟩ := align_edge hmin C hCv hCw (by rw [←hM]; exact mate_adj hm v)
  have hxE : x∈Set.range E := hR.symm ▸ hCx
  have hyE : y∈Set.range E := hR.symm ▸ hCy
  have hx11 : x=E 11 := by
    have hh := (neighbor_mem_iff hmin E 0 (by simpa only [h0] using hx)).mp hxE
    exact hh.resolve_left (by change x≠E 1; simpa only [h1] using hxw)
  have hy2 : y=E 2 := by
    have hh := (neighbor_mem_iff hmin E 1 (by simpa only [h1] using hy)).mp hyE
    exact hh.resolve_right (by change y≠E 0; simpa only [h0] using hyv)
  apply hR.symm.trans
  apply cell_unique hm hdeg hvt hmin hno5 E D
  · simpa only [h0,h1] using hM
  · simpa only [h0] using hDv
  · simpa only [h1] using hDw
  · simpa only [←hx11] using hDx
  · simpa only [←hy2] using hDy

/-- Either a unique-support connector or the global absence of such F edges
supplies the opposite corner at this matching edge. -/
theorem opposite_aligned {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : HasMate G)
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    (C : (cycleGraph 12).Copy G) (hM : mate hm (C 0)=C 1)
    (htriple : TripleAt G (C 0))
    (hselect : (UniqueEdge G (C 0) (C 11) ∨ UniqueEdge G (C 1) (C 2)) ∨
      (∀ v x, G.Adj v x → x≠mate hm v → ¬UniqueEdge G v x)) :
    ∃ E : (cycleGraph 12).Copy G,
      C 0∈Set.range E ∧ C 1∈Set.range E ∧ C 11∉Set.range E ∧ C 2∉Set.range E := by
  classical
  obtain ⟨p,hp,hp1,hp11⟩ := third_neighbor hdeg (C 0) (C 1) (C 11)
    (fun h => (by decide : (1 : Fin 12)≠11) (C.injective h))
  obtain ⟨q,hq,hq0,hq2⟩ := third_neighbor hdeg (C 1) (C 0) (C 2)
    (fun h => (by decide : (0 : Fin 12)≠2) (C.injective h))
  have hM1 : mate hm (C 1)=C 0 := by rw [←hM,mate_involution hm hvt]
  have hN0 : G.neighborFinset (C 0)={C 1,C 11,p} := by
    apply ThetaTwoCoverage.neighborFinset_of_three hdeg
    · exact C.toHom.map_rel' (by decide)
    · exact C.toHom.map_rel' (by decide)
    · exact hp
    · exact fun h => (by decide : (1 : Fin 12)≠11) (C.injective h)
    · exact hp1.symm
    · exact hp11.symm
  have hN1 : G.neighborFinset (C 1)={C 0,C 2,q} := by
    apply ThetaTwoCoverage.neighborFinset_of_three hdeg
    · exact C.toHom.map_rel' (by decide)
    · exact C.toHom.map_rel' (by decide)
    · exact hq
    · exact fun h => (by decide : (0 : Fin 12)≠2) (C.injective h)
    · exact hq0.symm
    · exact hq2.symm
  have choices0 (E : (cycleGraph 12).Copy G) (hv : C 0∈Set.range E) :=
    cycle_one_of_two hm hmin hM hN0
      (fun h => (by decide : (1 : Fin 12)≠11) (C.injective h)) hp1.symm hp11.symm E hv
  have choices1 (E : (cycleGraph 12).Copy G) (hv : C 0∈Set.range E) :=
    cycle_one_of_two hm hmin hM1 hN1
      (fun h => (by decide : (0 : Fin 12)≠2) (C.injective h)) hq0.symm hq2.symm E
      (by rw [←hM]; exact mate_mem hm E hv)
  have finish (E : (cycleGraph 12).Copy G) (hv : C 0∈Set.range E)
      (hpE : p∈Set.range E) (hqE : q∈Set.range E) :
      ∃ E : (cycleGraph 12).Copy G,
        C 0∈Set.range E ∧ C 1∈Set.range E ∧ C 11∉Set.range E ∧ C 2∉Set.range E := by
    refine ⟨E,hv,by rw [←hM]; exact mate_mem hm E hv,?_,?_⟩
    · rcases choices0 E hv with h | h
      · exact False.elim (h.2 hpE)
      · exact h.2
    · rcases choices1 E hv with h | h
      · exact False.elim (h.2 hqE)
      · exact h.2
  by_contra hn
  have hnotpq (E : (cycleGraph 12).Copy G) (hv : C 0∈Set.range E)
      (hpE : p∈Set.range E) : q∉Set.range E := by
    intro hqE
    exact hn (finish E hv hpE hqE)
  rcases hselect with huni | hnone
  · obtain ⟨A,B,hAv,hBv,hAB,hAC,hBC⟩ := two_distinct_other htriple C
    have hAw : C 1∈Set.range A := by rw [←hM]; exact mate_mem hm A hAv
    have hBw : C 1∈Set.range B := by rw [←hM]; exact mate_mem hm B hBv
    rcases huni with huni | huni
    · have hA11 : C 11∉Set.range A := fun h => hAC (huni A C hAv h ⟨0,rfl⟩ ⟨11,rfl⟩)
      have hB11 : C 11∉Set.range B := fun h => hBC (huni B C hBv h ⟨0,rfl⟩ ⟨11,rfl⟩)
      have hAp : p∈Set.range A := by
        rcases choices0 A hAv with h | h
        · exact False.elim (hA11 h.1)
        · exact h.1
      have hBp : p∈Set.range B := by
        rcases choices0 B hBv with h | h
        · exact False.elim (hB11 h.1)
        · exact h.1
      have hA2 : C 2∈Set.range A := by
        rcases choices1 A hAv with h | h
        · exact h.1
        · exact False.elim (hnotpq A hAv hAp h.1)
      have hB2 : C 2∈Set.range B := by
        rcases choices1 B hBv with h | h
        · exact h.1
        · exact False.elim (hnotpq B hBv hBp h.1)
      exact hAB (cell_unique_general hm (fun v => (hdeg v).le) hvt hmin hno5 hM hp
        (C.toHom.map_rel' (by decide)) hp1
        (fun h => (by decide : (2 : Fin 12)≠0) (C.injective h)) A B hAv hAp hA2 hBv hBp hB2)
    · have hA2 : C 2∉Set.range A := fun h => hAC (huni A C hAw h ⟨1,rfl⟩ ⟨2,rfl⟩)
      have hB2 : C 2∉Set.range B := fun h => hBC (huni B C hBw h ⟨1,rfl⟩ ⟨2,rfl⟩)
      have hAq : q∈Set.range A := by
        rcases choices1 A hAv with h | h
        · exact False.elim (hA2 h.1)
        · exact h.1
      have hBq : q∈Set.range B := by
        rcases choices1 B hBv with h | h
        · exact False.elim (hB2 h.1)
        · exact h.1
      have hA11 : C 11∈Set.range A := by
        rcases choices0 A hAv with h | h
        · exact h.1
        · exact False.elim (hnotpq A hAv h.1 hAq)
      have hB11 : C 11∈Set.range B := by
        rcases choices0 B hBv with h | h
        · exact h.1
        · exact False.elim (hnotpq B hBv h.1 hBq)
      exact hAB (cell_unique_general hm (fun v => (hdeg v).le) hvt hmin hno5 hM
        (C.toHom.map_rel' (by decide)) hq
        (fun h => (by decide : (11 : Fin 12)≠1) (C.injective h)) hq0
        A B hAv hA11 hAq hBv hB11 hBq)
  · have hnp : ¬UniqueEdge G (C 0) p := hnone _ _ hp (by simpa only [hM] using hp1)
    simp only [UniqueEdge,not_forall] at hnp
    obtain ⟨A,B,hAv,hAp,hBv,hBp,hAB⟩ := hnp
    have hA2 : C 2∈Set.range A := by
      rcases choices1 A hAv with h | h
      · exact h.1
      · exact False.elim (hnotpq A hAv hAp h.1)
    have hB2 : C 2∈Set.range B := by
      rcases choices1 B hBv with h | h
      · exact h.1
      · exact False.elim (hnotpq B hBv hBp h.1)
    exact hAB (cell_unique_general hm (fun v => (hdeg v).le) hvt hmin hno5 hM hp
      (C.toHom.map_rel' (by decide)) hp1
      (fun h => (by decide : (2 : Fin 12)≠0) (C.injective h)) A B hAv hAp hA2 hBv hBp hB2)

theorem align_side {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (C E : (cycleGraph 12).Copy G)
    (h0 : C 0∈Set.range E) (h1 : C 1∈Set.range E)
    (hn11 : C 11∉Set.range E) (hn2 : C 2∉Set.range E) :
    ∃ a : (cycleGraph 12).Copy G, a 0=C 0 ∧ a 1=C 1 ∧ Set.range a=Set.range E ∧
      (∀ i : Fin 12, a i∈Set.range C → i=0 ∨ i=1) := by
  obtain ⟨a,ha0,ha1,haR⟩ := align_edge hmin E h0 h1 (C.toHom.map_rel' (by decide))
  have hpat := edge_intersection_of_divergence hdeg hmin C E h0 h1 hn11 hn2
  refine ⟨a,ha0,ha1,haR,?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := hi
  have hjE : C j∈Set.range E := by rw [hj,←haR]; exact ⟨i,rfl⟩
  rcases (hpat j).mp hjE with hj0 | hj1
  · exact Or.inl (a.injective (hj.symm.trans (by subst j; exact ha0.symm)))
  · exact Or.inr (a.injective (hj.symm.trans (by subst j; exact ha1.symm)))

end ThetaThreeSelection


-- Source: .oma/erdos64-round6/theta3/ThetaThreeUncovered.lean


/-! A clean theta3 with an uncovered turn gives theta5 or C32.  The theorem
does not close the fully covered-turn theta3 case. -/
namespace ThetaThreeUncovered
open SimpleGraph Function ThetaThreeMatching ThetaThreeGeometry ThetaThreeSelection
open Fin.NatCast

theorem cycle32_of_opposite_sides {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hm : HasMate G) (hdeg : ∀ v, G.degree v≤3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (hno5 : ¬DodecagonTheta.CleanTheta G 5)
    (C A B : (cycleGraph 12).Copy G)
    (hA0 : C 0∈Set.range A) (hA1 : C 1∈Set.range A)
    (hnA11 : C 11∉Set.range A) (hnA2 : C 2∉Set.range A)
    (hB2 : C 2∈Set.range B) (hB3 : C 3∈Set.range B)
    (hnB1 : C 1∉Set.range B) (hnB4 : C 4∉Set.range B) : cycleGraph 32 ⊑ G := by
  obtain ⟨a,ha0,ha1,haR,haOnly⟩ := align_side hdeg hmin C A hA0 hA1 hnA11 hnA2
  let r := DodecagonTheta.reparam C 2 false
  have hrR : Set.range r=Set.range C := DodecagonTheta.range_reparam C 2 false
  obtain ⟨b,hb0,hb1,hbR,hbOnly⟩ := align_side hdeg hmin r B hB2 hB3 hnB1 hnB4
  have hb0' : b 0=C 2 := hb0
  have hb1' : b 1=C 3 := hb1
  have hd : Disjoint (Set.range a) (Set.range b) := by
    apply outer_disjoint hm hdeg hvt hmin hbip hno5 a b
      (show C 1∈Set.range a from ⟨1,ha1⟩) (show C 2∈Set.range b from ⟨0,hb0'⟩)
      (C.toHom.map_rel' (by decide))
    · simpa only [haR] using hnA2
    · simpa only [hbR] using hnB1
  apply CleanDodecagonChain.cycle32_of_clean_chain C a b ha0 ha1 hb0' hb1'
  · intro i j hij
    exact haOnly i ⟨j,hij.symm⟩
  · intro i j hij
    apply hbOnly i
    rw [hrR]
    exact ⟨j,hij.symm⟩
  · intro i j hij
    apply Set.disjoint_left.mp hd (show a i∈Set.range a from ⟨i,rfl⟩)
    exact ⟨j,hij.symm⟩

theorem matching_two_steps {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (C : (cycleGraph 12).Copy G) (hM : mate hm (C 0)=C 1) :
    mate hm (C 2)=C 3 := by
  have hn : ¬mate hm (C 1)=C 2 := by
    intro h
    exact (mate_forward_iff hm hvt hmin C 0).mp h hM
  exact (mate_forward_iff hm hvt hmin C 1).mpr hn

/-- The C32 endgame needs only a canonical matching and a transported triple. -/
theorem cycle32_of_hasMate_triple_no_five {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hm : HasMate G)
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (htriple : ∃ v, TripleAt G v)
    (hno5 : ¬DodecagonTheta.CleanTheta G 5) : cycleGraph 32 ⊑ G := by
  classical
  have hEvery := triple_everywhere hvt htriple
  by_cases huni : ∃ v x, G.Adj v x ∧ x≠mate hm v ∧ UniqueEdge G v x
  · obtain ⟨v,x,hvx,hxM,huni⟩ := huni
    obtain ⟨D,hDv,hDx⟩ := edge_covered hm hdeg hmin hEvery hvx hxM
    obtain ⟨C,h0,h1,h2,hR⟩ := ThetaTwoCoverage.align_two_path hmin D
      (mate_adj hm v).symm hvx hxM.symm (mate_mem hm D hDv) hDv hDx
    have hM0 : mate hm (C 0)=C 1 := by rw [h0,h1,mate_involution hm hvt]
    have hM2 := matching_two_steps hm hvt hmin C hM0
    have huniC : UniqueEdge G (C 1) (C 2) := by simpa only [h1,h2] using huni
    obtain ⟨A,hA0,hA1,hnA11,hnA2⟩ := opposite_aligned hm hdeg hvt hmin hno5 C hM0
      (hEvery (C 0)) (Or.inl (Or.inr huniC))
    let r := DodecagonTheta.reparam C 2 false
    have hMr : mate hm (r 0)=r 1 := hM2
    have huniR : UniqueEdge G (r 0) (r 11) := uniqueEdge_symm huniC
    obtain ⟨B,hB2,hB3,hnB1,hnB4⟩ := opposite_aligned hm hdeg hvt hmin hno5 r hMr
      (hEvery (r 0)) (Or.inl (Or.inl huniR))
    exact cycle32_of_opposite_sides hm (fun v => (hdeg v).le) hvt hmin hbip hno5
      C A B hA0 hA1 hnA11 hnA2 hB2 hB3 hnB1 hnB4
  · have hnone : ∀ v x, G.Adj v x → x≠mate hm v → ¬UniqueEdge G v x := by
      intro v x hx hxM hU
      exact huni ⟨v,x,hx,hxM,hU⟩
    obtain ⟨v,D,_,_,_,_,_,_,_,_⟩ := htriple
    obtain ⟨C,hM0⟩ : ∃ C : (cycleGraph 12).Copy G, mate hm (C 0)=C 1 := by
      rcases mate_on_cycle hm hmin D 0 with h | h
      · exact ⟨D,h⟩
      · refine ⟨DodecagonTheta.reparam D 11 false,?_⟩
        change mate hm (D 11)=D 0
        change mate hm (D 0)=D 11 at h
        rw [←h,mate_involution hm hvt]
    have hM2 := matching_two_steps hm hvt hmin C hM0
    obtain ⟨A,hA0,hA1,hnA11,hnA2⟩ := opposite_aligned hm hdeg hvt hmin hno5 C hM0
      (hEvery (C 0)) (Or.inr hnone)
    let r := DodecagonTheta.reparam C 2 false
    have hMr : mate hm (r 0)=r 1 := hM2
    obtain ⟨B,hB2,hB3,hnB1,hnB4⟩ := opposite_aligned hm hdeg hvt hmin hno5 r hMr
      (hEvery (r 0)) (Or.inr hnone)
    exact cycle32_of_opposite_sides hm (fun v => (hdeg v).le) hvt hmin hbip hno5
      C A B hA0 hA1 hnA11 hnA2 hB2 hB3 hnB1 hnB4

/-- The uncovered-turn part of the clean theta3 case reduces to theta5 or C32. -/
theorem theta_three_missing_forces_five_or_cycle32 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (htriple : ∃ v, TripleAt G v)
    (htheta : DodecagonTheta.CleanTheta G 3)
    (hbad : ∃ v, ¬ThetaTwoCoverage.TurnSupport G v) :
    DodecagonTheta.CleanTheta G 5 ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases h5 : DodecagonTheta.CleanTheta G 5
  · exact Or.inl h5
  · exact Or.inr (cycle32_of_hasMate_triple_no_five G
      (hasMate_of_clean_theta_three_missing G hdeg hvt htheta hbad)
      hdeg hvt hmin hbip htriple h5)

private theorem cycle_length_ge_twelve {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G) :
    ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length := by
  intro v q hq
  have h3 := hq.three_le_length
  obtain ⟨n,hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
  by_contra hlt
  have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
  rcases hcases with hL | hL | hL | hL
  · exact h4 ((cycleGraph_isContained_iff (by decide : 2<4)).mpr ⟨v,q,hq,hL⟩)
  · exact h6 ((cycleGraph_isContained_iff (by decide : 2<6)).mpr ⟨v,q,hq,hL⟩)
  · exact h8 ((cycleGraph_isContained_iff (by decide : 2<8)).mpr ⟨v,q,hq,hL⟩)
  · exact h10 ((cycleGraph_isContained_iff (by decide : 2<10)).mpr ⟨v,q,hq,hL⟩)

theorem theta_three_missing_forces_five_or_cycle32_forbidden {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (htriple : ∃ v, TripleAt G v) (htheta : DodecagonTheta.CleanTheta G 3)
    (hbad : ∃ v, ¬ThetaTwoCoverage.TurnSupport G v) :
    DodecagonTheta.CleanTheta G 5 ∨ cycleGraph 32 ⊑ G :=
  theta_three_missing_forces_five_or_cycle32 G hdeg hvt
    (cycle_length_ge_twelve hbip h4 h6 h8 h10) hbip htriple htheta hbad

/-- A natural covering reduction for theta3: only full turn coverage and the
theta5 alternative remain when no C32 is available. -/
theorem theta_three_triple_forces_full_turns_or_five_or_cycle32 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (htriple : ∃ v, TripleAt G v) (htheta : DodecagonTheta.CleanTheta G 3) :
    (∀ v, ThetaTwoCoverage.TurnSupport G v) ∨
      DodecagonTheta.CleanTheta G 5 ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases hfull : ∀ v, ThetaTwoCoverage.TurnSupport G v
  · exact Or.inl hfull
  · exact Or.inr (theta_three_missing_forces_five_or_cycle32_forbidden G hdeg hvt
      hbip h4 h6 h8 h10 htriple htheta (not_forall.mp hfull))

end ThetaThreeUncovered


-- Source: ThetaTripleMissing.lean


/-! A triple of shortest-cycle supports supplies the branch needed by the
canonical-matching proof; no specified clean theta length is required. -/
namespace ThetaTripleMissing
open SimpleGraph Function ThetaThreeMatching ThetaThreeSelection
open Fin.NatCast

theorem hasMate_of_branch_missing {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (A B : (cycleGraph 12).Copy G) (h0 : A 0=B 0) (h1 : A 1=B 1)
    (hA11B : A 11∉Set.range B) (hB11A : B 11∉Set.range A)
    (hbad : ∃ v, ¬ThetaTwoCoverage.TurnSupport G v) : HasMate G := by
  classical
  obtain ⟨z,hz⟩ := hbad
  have hbad0 : ¬ThetaTwoCoverage.TurnSupport G (A 0) := by
    intro h
    obtain ⟨g,hg⟩ := hvt (A 0) z
    exact hz (by simpa only [hg] using ThetaTwoCoverage.turnSupport_map g h)
  have hN : G.neighborFinset (A 0)={A 1,A 11,B 11} := by
    apply ThetaTwoCoverage.neighborFinset_of_three hdeg
    · exact A.toHom.map_rel' (by decide)
    · exact A.toHom.map_rel' (by decide)
    · rw [h0]; exact B.toHom.map_rel' (by decide)
    · exact fun h => (by decide : (1 : Fin 12)≠11) (A.injective h)
    · rw [h1]
      exact fun h => (by decide : (1 : Fin 12)≠11) (B.injective h)
    · exact fun h => hA11B ⟨11,h.symm⟩
  have hp : Universal G (A 0) (A 1) := by
    refine ⟨A.toHom.map_rel' (by decide),?_⟩
    exact ThetaTwoCoverage.common_neighbor_of_missing_turn hN
      ⟨A,⟨0,rfl⟩,⟨1,rfl⟩,⟨11,rfl⟩⟩
      ⟨B,⟨0,h0.symm⟩,⟨1,h1.symm⟩,⟨11,rfl⟩⟩ hbad0
  have huniq : ∀ w, Universal G (A 0) w → w=A 1 := by
    intro w hw
    have hwA := hw.2 A ⟨0,rfl⟩
    have hwB := hw.2 B ⟨0,h0.symm⟩
    have hwN := (G.mem_neighborFinset _ _).mpr hw.1
    rw [hN] at hwN
    simp only [Finset.mem_insert,Finset.mem_singleton] at hwN
    rcases hwN with h | h | h
    · exact h
    · exact False.elim (hA11B (h ▸ hwB))
    · exact False.elim (hB11A (h ▸ hwA))
  intro v
  obtain ⟨g,hg⟩ := hvt (A 0) v
  refine ⟨g (A 1),by simpa only [hg] using universal_map g hp,?_⟩
  intro w hw
  have hw' : Universal G (A 0) (g.symm w) := by
    have hh := universal_map g.symm hw
    simpa only [←hg,g.symm_apply_apply] using hh
  have he := congrArg g (huniq _ hw')
  simpa using he

theorem hasMate_of_triple_missing {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (htriple : ∃ v, TripleAt G v)
    (hbad : ∃ v, ¬ThetaTwoCoverage.TurnSupport G v) : HasMate G := by
  obtain ⟨v,C,D,_,hCv,hDv,_,hCD,_,_⟩ := htriple
  have hmeet : ∃ i, C i∈Set.range D := by
    obtain ⟨i,hi⟩ := hCv
    exact ⟨i,by rw [hi]; exact hDv⟩
  obtain ⟨s,l,hl,hpat⟩ := CubicDodecagonIntersection.intersection_interval
    (fun v => (hdeg v).le) hmin C D hCD hmeet
  obtain ⟨A,B,_,_,hmem,heq⟩ := DodecagonTheta.align_interval hmin C D s l hl hpat
  have hA11B : A 11∉Set.range B := by
    intro h
    have := (hmem 11).mp h
    have := l.isLt
    omega
  have hB11A : B 11∉Set.range A := by
    rintro ⟨i,hi⟩
    have hil := (hmem i).mp ⟨11,hi.symm⟩
    have hi11 : i=11 := B.injective ((heq i hil).symm.trans hi)
    subst i
    have := l.isLt
    omega
  exact hasMate_of_branch_missing G hdeg hvt A B
    (heq 0 (by omega)) (heq 1 (by simpa using hl)) hA11B hB11A hbad

theorem triple_missing_turn_forces_five_or_cycle32 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (hbip : G.IsBipartite) (htriple : ∃ v, TripleAt G v)
    (hbad : ∃ v, ¬ThetaTwoCoverage.TurnSupport G v) :
    DodecagonTheta.CleanTheta G 5 ∨ cycleGraph 32 ⊑ G := by
  classical
  by_cases h5 : DodecagonTheta.CleanTheta G 5
  · exact Or.inl h5
  · exact Or.inr (ThetaThreeUncovered.cycle32_of_hasMate_triple_no_five G
      (hasMate_of_triple_missing G hdeg hvt hmin htriple hbad)
      hdeg hvt hmin hbip htriple h5)

theorem cycle_length_ge_twelve {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G) :
    ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length := by
  intro v q hq
  have h3 := hq.three_le_length
  obtain ⟨n,hn⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
  by_contra hlt
  have hcases : q.length=4 ∨ q.length=6 ∨ q.length=8 ∨ q.length=10 := by omega
  rcases hcases with hL | hL | hL | hL
  · exact h4 ((cycleGraph_isContained_iff (by decide : 2<4)).mpr ⟨v,q,hq,hL⟩)
  · exact h6 ((cycleGraph_isContained_iff (by decide : 2<6)).mpr ⟨v,q,hq,hL⟩)
  · exact h8 ((cycleGraph_isContained_iff (by decide : 2<8)).mpr ⟨v,q,hq,hL⟩)
  · exact h10 ((cycleGraph_isContained_iff (by decide : 2<10)).mpr ⟨v,q,hq,hL⟩)

/-- Missing ordered C12 two-path coverage forces theta5 or C32 in the triple
case, with no clean-theta premise. -/
theorem triple_missing_data {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (htriple : ∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v∈Set.range c ∧ v∈Set.range d ∧ v∈Set.range e ∧
      Set.range c≠Set.range d ∧ Set.range c≠Set.range e ∧ Set.range d≠Set.range e)
    (hmissing : ¬∀ u v w, G.Adj u v → G.Adj v w → u≠w →
      ∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w) :
    (∃ a b : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, a i∈Set.range b ↔ i.val≤5) ∧
      (∀ i : Fin 12, i.val≤5 → a i=b i)) ∨ cycleGraph 32 ⊑ G := by
  classical
  have girth := cycle_length_ge_twelve hbip h4 h6 h8 h10
  have bad : ∃ v, ¬ThetaTwoCoverage.TurnSupport G v := by
    by_contra hn
    have full : ∀ v, ThetaTwoCoverage.TurnSupport G v := by
      intro v
      by_contra hv
      exact hn ⟨v,hv⟩
    apply hmissing
    intro u v w huv hvw huw
    obtain ⟨C,hv,hu,hw⟩ := full v u w huv.symm hvw huw
    obtain ⟨D,h0,h1,h2,_⟩ := ThetaTwoCoverage.align_two_path girth C huv hvw huw hu hv hw
    exact ⟨D,h0,h1,h2⟩
  exact triple_missing_turn_forces_five_or_cycle32 G hdeg hvt girth hbip htriple bad

end ThetaTripleMissing

/- Source: ThetaFiveMissingMatching.lean -/


/-! A clean theta5 plus failure of ordered C12 coverage supplies the existing
round6 canonical matching. No theta3 exclusion or full-coverage premise is used.
Reuses the checked Janus round6 branch-missing and matching theory. -/
namespace ThetaFiveMissingMatching
open SimpleGraph Function ThetaThreeMatching
open Fin.NatCast

theorem exists_bad_of_missing {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hmissing : ¬ ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w) :
    ∃ v, ¬ThetaTwoCoverage.TurnSupport G v := by
  classical
  by_contra hn
  have full : ∀ v, ThetaTwoCoverage.TurnSupport G v := by
    intro v
    by_contra hv
    exact hn ⟨v,hv⟩
  apply hmissing
  intro u v w huv hvw huw
  obtain ⟨C,hv,hu,hw⟩ := full v u w huv.symm hvw huw
  obtain ⟨D,h0,h1,h2,_⟩ := ThetaTwoCoverage.align_two_path hmin C huv hvw huw hu hv hw
  exact ⟨D,h0,h1,h2⟩

theorem hasMate_of_theta_five_missing {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hmissing : ¬ ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w)
    (htheta : DodecagonTheta.CleanTheta G 5) : HasMate G := by
  obtain ⟨A,B,hmem,heq⟩ := htheta
  have hA11B : A 11 ∉ Set.range B := by
    intro h
    have := (hmem 11).mp h
    omega
  have hB11A : B 11 ∉ Set.range A := by
    rintro ⟨i,hi⟩
    have hi5 := (hmem i).mp ⟨11,hi.symm⟩
    have hi11 : i = 11 := B.injective ((heq i hi5).symm.trans hi)
    subst i
    omega
  exact ThetaTripleMissing.hasMate_of_branch_missing G hdeg hvt A B
    (heq 0 (by decide)) (heq 1 (by decide)) hA11B hB11A
    (exists_bad_of_missing hmin hmissing)

theorem canonical_matching {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hmissing : ¬ ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w)
    (htheta : DodecagonTheta.CleanTheta G 5) :
    ∃ m : V → V,
      (∀ v, G.Adj v (m v)) ∧ Function.Involutive m ∧
      (∀ C : (cycleGraph 12).Copy G, ∀ i : Fin 12,
        m (C i) = C (i+1) ∨ m (C i) = C (i+11)) ∧
      (∀ C : (cycleGraph 12).Copy G, ∀ i : Fin 12,
        (m (C (i+1)) = C ((i+1)+1)) ↔ ¬m (C i) = C (i+1)) := by
  let hm := hasMate_of_theta_five_missing G hdeg hvt hmin hmissing htheta
  refine ⟨mate hm,mate_adj hm,mate_involution hm hvt,?_,?_⟩
  · exact fun C i => mate_on_cycle hm hmin C i
  · exact fun C i => mate_forward_iff hm hvt hmin C i

theorem hasMate_of_forbidden_theta_five_missing {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (hmissing : ¬ ∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w)
    (htheta : DodecagonTheta.CleanTheta G 5) : HasMate G :=
  hasMate_of_theta_five_missing G hdeg hvt
    (ThetaTripleMissing.cycle_length_ge_twelve hbip h4 h6 h8 h10) hmissing htheta

end ThetaFiveMissingMatching

/- Source: DistinctSupportIncidence.lean -/


/-!
Finite families of genuinely distinct C12 vertex supports.  The range
reflection below reuses the checked Janus round6/round8 copy-composition
argument.  Counts are supports, never cycle orientations or parametrizations.
-/
namespace DistinctSupportIncidence
open SimpleGraph Function
open Fin.NatCast

/-- Reused copy-composition range reflection (round8 CoverageBridge). -/
theorem mem_comp_range_iff {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) (A : (cycleGraph 12).Copy H) (u : U) :
    f u ∈ Set.range (f.comp A) ↔ u ∈ Set.range A := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,f.injective hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,congrArg f hj⟩

theorem ranges_comp_eq_iff {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) (A B : (cycleGraph 12).Copy H) :
    Set.range (f.comp A) = Set.range (f.comp B) ↔ Set.range A = Set.range B := by
  constructor
  · intro he
    ext u
    rw [←mem_comp_range_iff f A u,←mem_comp_range_iff f B u,he]
  · intro he
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      have hi : A i ∈ Set.range B := he ▸ (show A i ∈ Set.range A from ⟨i,rfl⟩)
      exact (mem_comp_range_iff f B (A i)).mpr hi
    · rintro ⟨i,rfl⟩
      have hi : B i ∈ Set.range A := he ▸ (show B i ∈ Set.range B from ⟨i,rfl⟩)
      exact (mem_comp_range_iff f A (B i)).mpr hi

/-- `k` distinct vertex supports through `v`, with actual cycle copies. -/
structure SupportFamily {V : Type*} (G : SimpleGraph V) (v : V) (k : ℕ) where
  cycles : Fin k → (cycleGraph 12).Copy G
  through : ∀ i, v ∈ Set.range (cycles i)
  support_injective : Injective (fun i => Set.range (cycles i))

/-- Faithful embeddings preserve distinct vertex supports. -/
def SupportFamily.map {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    {x : U} {k : ℕ} (S : SupportFamily H x k) (f : H.Copy G) :
    SupportFamily G (f x) k where
  cycles i := f.comp (S.cycles i)
  through i := (mem_comp_range_iff f (S.cycles i) x).mpr (S.through i)
  support_injective := by
    intro i j he
    exact S.support_injective ((ranges_comp_eq_iff f (S.cycles i) (S.cycles j)).mp he)

theorem SupportFamily.everywhere {V : Type*} {G : SimpleGraph V} {x : V} {k : ℕ}
    (S : SupportFamily G x k)
    (hvt : ∀ a b, ∃ g : G ≃g G, g a = b) (y : V) :
    Nonempty (SupportFamily G y k) := by
  obtain ⟨g,hg⟩ := hvt x y
  rw [←hg]
  exact ⟨S.map g.toCopy⟩

/-- A list shorter than the number of distinct supports cannot exhaust them.
The known list may contain duplicates and need not consist of cycles through v. -/
theorem SupportFamily.exists_new {V : Type*} {G : SimpleGraph V} {v : V} {k m : ℕ}
    (S : SupportFamily G v k) (known : Fin m → (cycleGraph 12).Copy G)
    (hsmall : m < k) :
    ∃ C : (cycleGraph 12).Copy G,
      v ∈ Set.range C ∧ ∀ j, Set.range C ≠ Set.range (known j) := by
  classical
  by_contra hn
  have covered (i : Fin k) : ∃ j : Fin m, Set.range (S.cycles i) = Set.range (known j) := by
    by_contra hni
    apply hn
    refine ⟨S.cycles i,S.through i,?_⟩
    intro j he
    exact hni ⟨j,he⟩
  choose pick hpick using covered
  have hinj : Injective pick := by
    intro i j he
    apply S.support_injective
    calc
      Set.range (S.cycles i) = Set.range (known (pick i)) := hpick i
      _ = Set.range (known (pick j)) := congrArg (fun t => Set.range (known t)) he
      _ = Set.range (S.cycles j) := (hpick j).symm
  have hcard : k ≤ m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective pick hinj
  omega

theorem SupportFamily.exists_new_anywhere {V : Type*} {G : SimpleGraph V}
    {x : V} {k m : ℕ} (S : SupportFamily G x k)
    (hvt : ∀ a b, ∃ g : G ≃g G, g a = b) (v : V)
    (known : Fin m → (cycleGraph 12).Copy G) (hsmall : m < k) :
    ∃ C : (cycleGraph 12).Copy G,
      v ∈ Set.range C ∧ ∀ j, Set.range C ≠ Set.range (known j) := by
  obtain ⟨T⟩ := S.everywhere hvt v
  exact T.exists_new known hsmall

/-- A literal finite patch with k incident distinct supports forces a fresh
C12 through any selected ambient vertex with fewer than k recorded supports. -/
theorem SupportFamily.patch_forces_new {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V} {x : U} {k m : ℕ}
    (S : SupportFamily H x k) (f : H.Copy G)
    (hvt : ∀ a b, ∃ g : G ≃g G, g a = b) (v : V)
    (known : Fin m → (cycleGraph 12).Copy G) (hsmall : m < k) :
    ∃ C : (cycleGraph 12).Copy G,
      v ∈ Set.range C ∧ ∀ j, Set.range C ≠ Set.range (known j) :=
  (S.map f).exists_new_anywhere hvt v known hsmall

/-- Package the original three-support premise without changing its meaning. -/
def familyOfTriple {V : Type*} {G : SimpleGraph V} {v : V}
    (A B C : (cycleGraph 12).Copy G)
    (hA : v ∈ Set.range A) (hB : v ∈ Set.range B) (hC : v ∈ Set.range C)
    (hAB : Set.range A ≠ Set.range B) (hAC : Set.range A ≠ Set.range C)
    (hBC : Set.range B ≠ Set.range C) : SupportFamily G v 3 where
  cycles := ![A,B,C]
  through := by intro i; fin_cases i <;> simp_all
  support_injective := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all

theorem triple_everywhere {V : Type*} {G : SimpleGraph V}
    (hvt : ∀ a b, ∃ g : G ≃g G, g a = b)
    (htriple : ∃ v, ∃ A B C : (cycleGraph 12).Copy G,
      v ∈ Set.range A ∧ v ∈ Set.range B ∧ v ∈ Set.range C ∧
      Set.range A ≠ Set.range B ∧ Set.range A ≠ Set.range C ∧ Set.range B ≠ Set.range C)
    (v : V) : Nonempty (SupportFamily G v 3) := by
  obtain ⟨x,A,B,C,hA,hB,hC,hAB,hAC,hBC⟩ := htriple
  exact (familyOfTriple A B C hA hB hC hAB hAC hBC).everywhere hvt v

end DistinctSupportIncidence

/- Source: InitialThetaFiveGeometry.lean -/


/-! Initial theta5 geometry under the ORIGINAL three-support premise.
Reuses the checked Janus R6 intersection, reparametrization and matching theory.
No theta3 exclusion or H3 five-prefix hypothesis is assumed. -/
namespace InitialThetaFiveGeometry
open SimpleGraph Function ThetaThreeMatching DistinctSupportIncidence
open Fin.NatCast

def OriginalTriple {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ v, ∃ A B C : (cycleGraph 12).Copy G,
    v ∈ Set.range A ∧ v ∈ Set.range B ∧ v ∈ Set.range C ∧
    Set.range A ≠ Set.range B ∧ Set.range A ≠ Set.range C ∧ Set.range B ≠ Set.range C

def MissingCoverage {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
    ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w

theorem clean_mem_swap {V : Type*} {G : SimpleGraph V}
    (A B : (cycleGraph 12).Copy G)
    (hm : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 5)
    (he : ∀ i : Fin 12, i.val ≤ 5 → A i = B i) :
    ∀ i : Fin 12, B i ∈ Set.range A ↔ i.val ≤ 5 := by
  intro i
  constructor
  · rintro ⟨j,hj⟩
    have hj5 := (hm j).mp ⟨i,hj.symm⟩
    have hji : j = i := B.injective ((he j hj5).symm.trans hj)
    simpa only [hji] using hj5
  · intro hi
    exact ⟨i,he i hi⟩

/-- Reused R6 third-neighbor/no-chord argument. -/
theorem third_neighbor_not_mem {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (C : (cycleGraph 12).Copy G) {w : V}
    (hw : G.Adj (C 1) w) (h0 : w ≠ C 0) (h2 : w ≠ C 2) : w ∉ Set.range C := by
  rintro ⟨i,hi⟩
  have hadj : (cycleGraph 12).Adj 1 i := (ThetaSixNoFourth.copy_adj_iff hmin C 1 i).mp
    (by simpa [hi] using hw)
  have hf : ∀ i : Fin 12, (cycleGraph 12).Adj 1 i → i = 0 ∨ i = 2 := by decide
  rcases hf i hadj with rfl | rfl
  · exact h0 hi.symm
  · exact h2 hi.symm

/-- Reparametrize an incident cycle with its canonical matching edge first. -/
theorem normalize_at_mate {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (C : (cycleGraph 12).Copy G) {x p : V} (hx : x ∈ Set.range C)
    (hp : mate hm x = p) :
    ∃ D : (cycleGraph 12).Copy G, D 0 = p ∧ D 1 = x ∧ Set.range D = Set.range C := by
  obtain ⟨i,hi⟩ := hx
  rcases mate_on_cycle hm hmin C i with h | h
  · rw [hi,hp] at h
    refine ⟨DodecagonTheta.reparam C (i+1) true,?_,?_,DodecagonTheta.range_reparam _ _ _⟩
    · change C (DodecagonTheta.reindex (i+1) true 0) = p
      simpa [DodecagonTheta.reindex] using h.symm
    · change C (DodecagonTheta.reindex (i+1) true 1) = x
      have hf : ∀ i : Fin 12, DodecagonTheta.reindex (i+1) true 1 = i := by decide
      rw [hf,hi]
  · rw [hi,hp] at h
    refine ⟨DodecagonTheta.reparam C (i+11) false,?_,?_,DodecagonTheta.range_reparam _ _ _⟩
    · change C (DodecagonTheta.reindex (i+11) false 0) = p
      simpa [DodecagonTheta.reindex] using h.symm
    · change C (DodecagonTheta.reindex (i+11) false 1) = x
      have hf : ∀ i : Fin 12, DodecagonTheta.reindex (i+11) false 1 = i := by decide
      rw [hf,hi]

structure OrientedThird {V : Type*} (G : SimpleGraph V) where
  A : (cycleGraph 12).Copy G
  B : (cycleGraph 12).Copy G
  D : (cycleGraph 12).Copy G
  clean_mem : ∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 5
  clean_eq : ∀ i : Fin 12, i.val ≤ 5 → A i = B i
  d0 : D 0 = A 1
  d1 : D 1 = A 0
  d2 : D 2 = A 11
  newA : Set.range D ≠ Set.range A
  newB : Set.range D ≠ Set.range B

theorem select_oriented_third {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hmissing : MissingCoverage G) (htheta : DodecagonTheta.CleanTheta G 5)
    (htriple : OriginalTriple G) : Nonempty (OrientedThird G) := by
  classical
  have hm := ThetaFiveMissingMatching.hasMate_of_theta_five_missing G hdeg hvt hmin hmissing htheta
  obtain ⟨A,B,hmem,heq⟩ := htheta
  have hA11B : A 11 ∉ Set.range B := by
    intro h
    have hh := (hmem 11).mp h
    omega
  have hB11A : B 11 ∉ Set.range A := by
    intro h
    have hh := (clean_mem_swap A B hmem heq 11).mp h
    omega
  have hM : mate hm (A 0) = A 1 := by
    rcases mate_on_cycle hm hmin A 0 with h | h
    · exact h
    · have hx := mate_mem hm B (show A 0 ∈ Set.range B from ⟨0,(heq 0 (by decide)).symm⟩)
      rw [h] at hx
      exact False.elim (hA11B hx)
  obtain ⟨S⟩ := DistinctSupportIncidence.triple_everywhere hvt htriple (A 0)
  obtain ⟨C,hC,hnew⟩ := S.exists_new ![A,B] (by decide : 2 < 3)
  obtain ⟨D,hD0,hD1,hDR⟩ := normalize_at_mate hm hmin C hC hM
  have hDA : Set.range D ≠ Set.range A := by
    rw [hDR]
    exact hnew 0
  have hDB : Set.range D ≠ Set.range B := by
    rw [hDR]
    exact hnew 1
  have hN : G.neighborFinset (A 0) = {A 1,A 11,B 11} := by
    apply ThetaTwoCoverage.neighborFinset_of_three hdeg
    · exact A.toHom.map_rel' (by decide)
    · exact A.toHom.map_rel' (by decide)
    · rw [heq 0 (by decide)]; exact B.toHom.map_rel' (by decide)
    · exact fun h => (by decide : (1 : Fin 12) ≠ 11) (A.injective h)
    · rw [heq 1 (by decide)]
      exact fun h => (by decide : (1 : Fin 12) ≠ 11) (B.injective h)
    · exact fun h => hA11B ⟨11,h.symm⟩
  have hD2 : G.Adj (A 0) (D 2) := by
    rw [←hD1]; exact D.toHom.map_rel' (by decide)
  have hport := (G.mem_neighborFinset _ _).mpr hD2
  rw [hN] at hport
  simp only [Finset.mem_insert,Finset.mem_singleton] at hport
  rcases hport with h | h | h
  · have hh : D 2 = D 0 := h.trans hD0.symm
    exact False.elim ((by decide : (2 : Fin 12) ≠ 0) (D.injective hh))
  · exact ⟨⟨A,B,D,hmem,heq,hD0,hD1,h,hDA,hDB⟩⟩
  · refine ⟨⟨B,A,D,clean_mem_swap A B hmem heq,?_,?_,?_,h,hDB,hDA⟩⟩
    · exact fun i hi => (heq i hi).symm
    · exact hD0.trans (heq 1 (by decide))
    · exact hD1.trans (heq 0 (by decide))

private theorem prefix_cases : ∀ s : Fin 12, ∀ a b : Fin 7,
    (a.val = 1 ∨ a.val = 3 ∨ a.val = 5) →
    (b.val = 1 ∨ b.val = 3 ∨ b.val = 5) →
    (11-s).val ≤ a.val →
    (∀ k : Fin 6, ((⟨k.val,by omega⟩ : Fin 12)-s).val ≤ a.val ↔ k.val ≤ b.val) →
    (b.val = 1 ∧ a.val = 3 ∧ s = 10) ∨
    (b.val = 1 ∧ a.val = 5 ∧ s = 8) ∨
    (b.val = 3 ∧ a.val = 5 ∧ s = 10) := by decide

def PrefixPattern {V : Type*} {G : SimpleGraph V} (T : OrientedThird G) (i j : ℕ) : Prop :=
  (∀ k : Fin 12, T.B k ∈ Set.range T.D ↔ k.val ≤ i) ∧
  (∀ k : Fin 12, T.A k ∈ Set.range T.D ↔ k.val ≤ i ∨ 12-j ≤ k.val)

theorem three_prefix_patterns {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : HasMate G) (hdeg : ∀ v, G.degree v ≤ 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (T : OrientedThird G) :
    PrefixPattern T 1 2 ∨ PrefixPattern T 1 4 ∨ PrefixPattern T 3 2 := by
  have hB11D : T.B 11 ∉ Set.range T.D := by
    apply third_neighbor_not_mem hmin T.D
    · rw [T.d1,T.clean_eq 0 (by decide)]
      exact T.B.toHom.map_rel' (by decide)
    · intro h
      have hh : T.B 11 = T.B 1 := h.trans (T.d0.trans (T.clean_eq 1 (by decide)))
      exact (by decide : (11 : Fin 12) ≠ 1) (T.B.injective hh)
    · intro h
      have hh : T.A 11 ∈ Set.range T.B := ⟨11,h.trans T.d2⟩
      have := (T.clean_mem 11).mp hh
      omega
  obtain ⟨sB,b,hb,hpatB⟩ := CubicDodecagonIntersection.intersection_interval hdeg hmin
    T.B T.D T.newB.symm ⟨0,⟨1,T.d1.trans (T.clean_eq 0 (by decide))⟩⟩
  have hB0 := (hpatB 0).mp ⟨1,T.d1.trans (T.clean_eq 0 (by decide))⟩
  have hzero : sB = 0 := by
    have hf : ∀ s : Fin 12, ∀ l : Fin 7,
        (0-s).val ≤ l.val → ¬(11-s).val ≤ l.val → s = 0 := by decide
    exact hf sB b hB0 (fun h => hB11D ((hpatB 11).mpr h))
  have hmemB : ∀ k : Fin 12, T.B k ∈ Set.range T.D ↔ k.val ≤ b.val := by
    intro k
    simpa only [hzero,sub_zero] using hpatB k
  have hoddB := ThetaThreeGeometry.aligned_overlap_odd hm hvt hmin T.B T.D b hb hmemB
  obtain ⟨s,a,ha,hpatA⟩ := CubicDodecagonIntersection.intersection_interval hdeg hmin
    T.A T.D T.newA.symm ⟨0,⟨1,T.d1⟩⟩
  obtain ⟨X,Y,_,_,hmemXY,_⟩ := DodecagonTheta.align_interval hmin T.A T.D s a ha hpatA
  have hoddA := ThetaThreeGeometry.aligned_overlap_odd hm hvt hmin X Y a ha hmemXY
  have h11 := (hpatA 11).mp ⟨2,T.d2⟩
  have hprefix : ∀ k : Fin 6,
      ((⟨k.val,by omega⟩ : Fin 12)-s).val ≤ a.val ↔ k.val ≤ b.val := by
    intro k
    let t : Fin 12 := ⟨k.val,by omega⟩
    have ht : t.val ≤ 5 := by dsimp [t]; omega
    calc
      _ ↔ T.A t ∈ Set.range T.D := (hpatA t).symm
      _ ↔ T.B t ∈ Set.range T.D := by rw [T.clean_eq t ht]
      _ ↔ _ := hmemB t
  rcases prefix_cases s a b hoddA hoddB h11 hprefix with h | h | h
  · refine Or.inl ⟨?_,?_⟩
    · simpa only [h.1] using hmemB
    · intro k
      rw [hpatA,h.2.1,h.2.2]
      exact (by decide : ∀ k : Fin 12, (k-10).val ≤ 3 ↔ k.val ≤ 1 ∨ 12-2 ≤ k.val) k
  · refine Or.inr (Or.inl ⟨?_,?_⟩)
    · simpa only [h.1] using hmemB
    · intro k
      rw [hpatA,h.2.1,h.2.2]
      exact (by decide : ∀ k : Fin 12, (k-8).val ≤ 5 ↔ k.val ≤ 1 ∨ 12-4 ≤ k.val) k
  · refine Or.inr (Or.inr ⟨?_,?_⟩)
    · simpa only [h.1] using hmemB
    · intro k
      rw [hpatA,h.2.1,h.2.2]
      exact (by decide : ∀ k : Fin 12, (k-10).val ≤ 5 ↔ k.val ≤ 3 ∨ 12-2 ≤ k.val) k

theorem initial_three_patterns {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hmissing : MissingCoverage G) (htheta : DodecagonTheta.CleanTheta G 5)
    (htriple : OriginalTriple G) :
    ∃ T : OrientedThird G, PrefixPattern T 1 2 ∨ PrefixPattern T 1 4 ∨ PrefixPattern T 3 2 := by
  obtain ⟨T⟩ := select_oriented_third G hdeg hvt hmin hmissing htheta htriple
  refine ⟨T,?_⟩
  exact three_prefix_patterns
    (ThetaFiveMissingMatching.hasMate_of_theta_five_missing G hdeg hvt hmin hmissing htheta)
    (fun v => (hdeg v).le) hvt hmin T

end InitialThetaFiveGeometry

/- Source: InitialThetaFiveCoordinates.lean -/


namespace InitialThetaFiveGeometry
open SimpleGraph Function
open Fin.NatCast

/-- Same checked R6 alignment-step proof, made available to the path union. -/
private theorem alignment_step {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (A B : (cycleGraph 12).Copy G) (i : Fin 12)
    (h0 : A i = B i) (h1 : A (i+1) = B (i+1))
    (h2 : A (i+2) ∈ Set.range B) : A (i+2) = B (i+2) := by
  obtain ⟨j,hj⟩ := h2
  have hadj : (cycleGraph 12).Adj (i+1) j := (ThetaSixNoFourth.copy_adj_iff hmin B _ _).mp (by
    rw [←h1,hj]
    exact A.toHom.map_rel' (by
      have he : ∀ i : Fin 12, (cycleGraph 12).Adj (i+1) (i+2) := by decide
      exact he i))
  have ha : ∀ i j : Fin 12, (cycleGraph 12).Adj (i+1) j → j = i ∨ j = i+2 := by decide
  rcases ha i j hadj with hji | hji
  · subst j
    have he := A.injective (h0.trans hj)
    have hn : ∀ i : Fin 12, i ≠ i+2 := by decide
    exact False.elim (hn i he)
  · simpa only [hji] using hj.symm

/-- Reuses R6's bounded interval-agreement induction. -/
theorem prefix_agreement {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (A B : (cycleGraph 12).Copy G) (l : Fin 7)
    (h0 : A 0 = B 0) (h1 : A 1 = B 1)
    (hm : ∀ i : Fin 12, i.val ≤ l.val → A i ∈ Set.range B) :
    ∀ i : Fin 12, i.val ≤ l.val → A i = B i := by
  have h2 (h : 2 ≤ l.val) : A 2 = B 2 := alignment_step hmin A B 0 h0 h1 (hm 2 h)
  have h3 (h : 3 ≤ l.val) : A 3 = B 3 := alignment_step hmin A B 1 h1 (h2 (by omega)) (hm 3 h)
  have h4 (h : 4 ≤ l.val) : A 4 = B 4 := alignment_step hmin A B 2 (h2 (by omega)) (h3 (by omega)) (hm 4 h)
  have h5 (h : 5 ≤ l.val) : A 5 = B 5 := alignment_step hmin A B 3 (h3 (by omega)) (h4 (by omega)) (hm 5 h)
  have h6 (h : 6 ≤ l.val) : A 6 = B 6 := alignment_step hmin A B 4 (h4 (by omega)) (h5 (by omega)) (hm 6 h)
  intro i hi
  fin_cases i
  · exact h0
  · exact h1
  · exact h2 hi
  · exact h3 hi
  · exact h4 hi
  · exact h5 hi
  · exact h6 hi
  · change 7 ≤ l.val at hi
    have := l.isLt
    omega
  · change 8 ≤ l.val at hi
    have := l.isLt
    omega
  · change 9 ≤ l.val at hi
    have := l.isLt
    omega
  · change 10 ≤ l.val at hi
    have := l.isLt
    omega
  · change 11 ≤ l.val at hi
    have := l.isLt
    omega

def commonLength : Fin 3 → ℕ := ![1,1,3]
def outerLength : Fin 3 → ℕ := ![2,4,2]

theorem overlap_coordinates {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (c : Fin 3)
    (hpat : PrefixPattern T (commonLength c) (outerLength c)) :
    ∀ k : Fin 12, k.val ≤ commonLength c ∨ 12-outerLength c ≤ k.val →
      T.A k = T.D (1-k) := by
  let Y := DodecagonTheta.reparam T.D 1 true
  have hY0 : T.A 0 = Y 0 := by
    change T.A 0 = T.D (DodecagonTheta.reindex 1 true 0)
    simpa [DodecagonTheta.reindex] using T.d1.symm
  have hY1 : T.A 1 = Y 1 := by
    change T.A 1 = T.D (DodecagonTheta.reindex 1 true 1)
    simpa [DodecagonTheta.reindex] using T.d0.symm
  let lp : Fin 7 := ⟨commonLength c,by fin_cases c <;> decide⟩
  have hPm (k : Fin 12) (hk : k.val ≤ lp.val) : T.A k ∈ Set.range Y := by
    rw [show Set.range Y = Set.range T.D from DodecagonTheta.range_reparam _ _ _]
    exact (hpat.2 k).mpr (Or.inl hk)
  have hp := prefix_agreement hmin T.A Y lp hY0 hY1 hPm
  let Q := DodecagonTheta.reparam T.A 1 true
  have hQ0 : Q 0 = T.D 0 := by
    change T.A (DodecagonTheta.reindex 1 true 0) = T.D 0
    simpa [DodecagonTheta.reindex] using T.d0.symm
  have hQ1 : Q 1 = T.D 1 := by
    change T.A (DodecagonTheta.reindex 1 true 1) = T.D 1
    simpa [DodecagonTheta.reindex] using T.d1.symm
  let lq : Fin 7 := ⟨outerLength c+1,by fin_cases c <;> decide⟩
  have hQm (k : Fin 12) (hk : k.val ≤ lq.val) : Q k ∈ Set.range T.D := by
    change T.A (1-k) ∈ Set.range T.D
    apply (hpat.2 (1-k)).mpr
    have hf : ∀ c : Fin 3, ∀ k : Fin 12, k.val ≤ outerLength c+1 →
        (1-k).val ≤ commonLength c ∨ 12-outerLength c ≤ (1-k).val := by decide
    exact hf c k hk
  have hq := prefix_agreement hmin Q T.D lq hQ0 hQ1 hQm
  intro k hk
  rcases hk with hk | hk
  · have hh := hp k hk
    exact hh
  · have hf : ∀ c : Fin 3, ∀ k : Fin 12, 12-outerLength c ≤ k.val →
        (1-k).val ≤ outerLength c+1 := by decide
    have hh := hq (1-k) (hf c k hk)
    have hinv : ∀ k : Fin 12, 1-(1-k) = k := by decide
    change T.A (1-(1-k)) = T.D (1-k) at hh
    rwa [hinv] at hh

theorem overlap_A_iff {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (c : Fin 3)
    (hpat : PrefixPattern T (commonLength c) (outerLength c)) (a d : Fin 12) :
    T.A a = T.D d ↔
      (a.val ≤ commonLength c ∨ 12-outerLength c ≤ a.val) ∧ d = 1-a := by
  constructor
  · intro he
    have hp := (hpat.2 a).mp ⟨d,he.symm⟩
    exact ⟨hp,(T.D.injective ((overlap_coordinates hmin T c hpat a hp).symm.trans he)).symm⟩
  · rintro ⟨hp,rfl⟩
    exact overlap_coordinates hmin T c hpat a hp

theorem overlap_B_iff {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (c : Fin 3)
    (hpat : PrefixPattern T (commonLength c) (outerLength c)) (b d : Fin 12) :
    T.B b = T.D d ↔ b.val ≤ commonLength c ∧ d = 1-b := by
  have hle : commonLength c ≤ 5 := by fin_cases c <;> decide
  constructor
  · intro he
    have hb := (hpat.1 b).mp ⟨d,he.symm⟩
    have hh : T.A b = T.D d := (T.clean_eq b (hb.trans hle)).trans he
    exact ⟨hb,((overlap_A_iff hmin T c hpat b d).mp hh).2⟩
  · rintro ⟨hb,rfl⟩
    exact (T.clean_eq b (hb.trans hle)).symm.trans (overlap_coordinates hmin T c hpat b (Or.inl hb))

theorem overlap_AB_iff {V : Type*} {G : SimpleGraph V}
    (T : OrientedThird G) (a b : Fin 12) :
    T.A a = T.B b ↔ a = b ∧ a.val ≤ 5 := by
  constructor
  · intro he
    have ha := (T.clean_mem a).mp ⟨b,he.symm⟩
    exact ⟨T.B.injective ((T.clean_eq a ha).symm.trans he),ha⟩
  · rintro ⟨rfl,ha⟩
    exact T.clean_eq _ ha

end InitialThetaFiveGeometry

/- Source: FiniteGraphHelpers.lean -/


/-! Minimal graph constructors copied from the checked Janus round8 generic
theory into a distinct namespace, to avoid importing its bundled geometry. -/
namespace ThetaFiveMissing
open SimpleGraph Function
open Fin.NatCast

def natEdgeGraph (n : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => (u.val,v.val) ∈ es)

instance (n : ℕ) (es : List (ℕ × ℕ)) : DecidableRel (natEdgeGraph n es).Adj := by
  unfold natEdgeGraph
  infer_instance

def copyOfNext {U : Type*} {n : ℕ} (H : SimpleGraph U) (v : Fin (n+2) → U)
    (hinj : Injective v) (hnext : ∀ i, H.Adj (v i) (v (i+1))) :
    (cycleGraph (n+2)).Copy H where
  toHom := {
    toFun := v
    map_rel' := by
      intro i j hij
      rw [cycleGraph_adj] at hij
      rcases hij with hij | hij
      · have heq : i = j+1 := (sub_eq_iff_eq_add').mp hij
        rw [heq]
        exact (hnext j).symm
      · have heq : j = i+1 := (sub_eq_iff_eq_add').mp hij
        rw [heq]
        exact hnext i
  }
  injective' := hinj

end ThetaFiveMissing

/- Source: InitialPatchModelsStandalone.lean -/


/-! Finite initial-patch copy certificates. Ambient exhaustion is separate. -/
namespace ThetaFiveMissing.InitialPatches
open SimpleGraph
open Fin.NatCast

namespace Prefix12
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,14),(2,12),(2,18),(3,13),(3,17),(3,25),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)]
def graph : SimpleGraph (Fin 26) := natEdgeGraph 26 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
end Prefix12

namespace Prefix14
private def edges : List (ℕ × ℕ) := [(0,2),(0,4),(0,13),(1,9),(1,10),(1,16),(2,12),(2,18),(3,15),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,12),(13,14),(14,15),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]
def graph : SimpleGraph (Fin 24) := natEdgeGraph 24 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
end Prefix14

namespace Prefix32
private def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]
def graph : SimpleGraph (Fin 24) := natEdgeGraph 24 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
end Prefix32

namespace Raw0
private def edges : List (ℕ × ℕ) := [(0,2),(0,6),(0,12),(1,5),(1,11),(1,17),(2,3),(2,23),(3,4),(4,5),(6,7),(7,8),(8,9),(9,10),(9,18),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]
def graph : SimpleGraph (Fin 24) := natEdgeGraph 24 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 24 → Fin 24 := ![0,1,2,9,12,13,14,15,16,17,5,4,3,6,7,8,11,10,23,22,21,20,19,18]
def canonicalCopy : Prefix14.graph.Copy graph where
  toHom := {toFun := labels, map_rel' := by decide}
  injective' := by decide

theorem canonical_copy_in_ambient {V : Type*} (G : SimpleGraph V)
    (f : graph.Copy G) : Nonempty (Prefix14.graph.Copy G) :=
  ⟨f.comp canonicalCopy⟩

end Raw0

namespace Raw1
private def edges : List (ℕ × ℕ) := [(0,2),(0,6),(0,12),(1,5),(1,11),(1,17),(2,3),(3,4),(4,5),(4,23),(6,7),(7,8),(7,18),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]
def graph : SimpleGraph (Fin 24) := natEdgeGraph 24 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 24 → Fin 24 := ![0,1,4,7,12,13,14,15,16,17,2,3,5,6,11,10,9,8,23,22,21,20,19,18]
def canonicalCopy : Prefix32.graph.Copy graph where
  toHom := {toFun := labels, map_rel' := by decide}
  injective' := by decide

theorem canonical_copy_in_ambient {V : Type*} (G : SimpleGraph V)
    (f : graph.Copy G) : Nonempty (Prefix32.graph.Copy G) :=
  ⟨f.comp canonicalCopy⟩

end Raw1

namespace Raw2
private def edges : List (ℕ × ℕ) := [(0,2),(0,6),(0,12),(1,5),(1,11),(1,17),(2,3),(2,25),(3,4),(4,5),(6,7),(7,8),(7,18),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)]
def graph : SimpleGraph (Fin 26) := natEdgeGraph 26 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 26 → Fin 26 := ![0,1,2,7,12,13,14,15,16,17,5,4,3,6,11,10,9,8,25,24,23,22,21,20,19,18]
def canonicalCopy : Prefix12.graph.Copy graph where
  toHom := {toFun := labels, map_rel' := by decide}
  injective' := by decide

theorem canonical_copy_in_ambient {V : Type*} (G : SimpleGraph V)
    (f : graph.Copy G) : Nonempty (Prefix12.graph.Copy G) :=
  ⟨f.comp canonicalCopy⟩

end Raw2

namespace Raw3
private def edges : List (ℕ × ℕ) := [(0,2),(0,6),(0,12),(1,5),(1,11),(1,17),(2,3),(2,23),(3,4),(4,5),(6,7),(7,8),(8,9),(9,10),(10,11),(12,13),(13,14),(14,15),(15,16),(15,18),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]
def graph : SimpleGraph (Fin 24) := natEdgeGraph 24 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 24 → Fin 24 := ![0,1,2,15,6,7,8,9,10,11,5,4,3,12,13,14,17,16,23,22,21,20,19,18]
def canonicalCopy : Prefix14.graph.Copy graph where
  toHom := {toFun := labels, map_rel' := by decide}
  injective' := by decide

theorem canonical_copy_in_ambient {V : Type*} (G : SimpleGraph V)
    (f : graph.Copy G) : Nonempty (Prefix14.graph.Copy G) :=
  ⟨f.comp canonicalCopy⟩

end Raw3

namespace Raw4
private def edges : List (ℕ × ℕ) := [(0,2),(0,6),(0,12),(1,5),(1,11),(1,17),(2,3),(3,4),(4,5),(4,23),(6,7),(7,8),(8,9),(9,10),(10,11),(12,13),(13,14),(13,18),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]
def graph : SimpleGraph (Fin 24) := natEdgeGraph 24 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 24 → Fin 24 := ![0,1,4,13,6,7,8,9,10,11,2,3,5,12,17,16,15,14,23,22,21,20,19,18]
def canonicalCopy : Prefix32.graph.Copy graph where
  toHom := {toFun := labels, map_rel' := by decide}
  injective' := by decide

theorem canonical_copy_in_ambient {V : Type*} (G : SimpleGraph V)
    (f : graph.Copy G) : Nonempty (Prefix32.graph.Copy G) :=
  ⟨f.comp canonicalCopy⟩

end Raw4

namespace Raw5
private def edges : List (ℕ × ℕ) := [(0,2),(0,6),(0,12),(1,5),(1,11),(1,17),(2,3),(2,25),(3,4),(4,5),(6,7),(7,8),(8,9),(9,10),(10,11),(12,13),(13,14),(13,18),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),(24,25)]
def graph : SimpleGraph (Fin 26) := natEdgeGraph 26 edges
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def labels : Fin 26 → Fin 26 := ![0,1,2,13,6,7,8,9,10,11,5,4,3,12,17,16,15,14,25,24,23,22,21,20,19,18]
def canonicalCopy : Prefix12.graph.Copy graph where
  toHom := {toFun := labels, map_rel' := by decide}
  injective' := by decide

theorem canonical_copy_in_ambient {V : Type*} (G : SimpleGraph V)
    (f : graph.Copy G) : Nonempty (Prefix12.graph.Copy G) :=
  ⟨f.comp canonicalCopy⟩

end Raw5

end ThetaFiveMissing.InitialPatches

/- Source: InitialRealizationCodes.lean -/

namespace ThetaFiveMissing.InitialCodes
open Fin.NatCast

def prefix12 : Fin 26 → Fin 3 × Fin 12 := ![(0,0),(0,5),(0,1),(0,10),(1,11),(1,10),(1,9),(1,8),(1,7),(1,6),(0,4),(0,3),(0,2),(0,11),(0,6),(0,7),(0,8),(0,9),(2,11),(2,10),(2,9),(2,8),(2,7),(2,6),(2,5),(2,4)]

def prefix14 : Fin 24 → Fin 3 × Fin 12 := ![(0,0),(0,5),(0,1),(0,8),(1,11),(1,10),(1,9),(1,8),(1,7),(1,6),(0,4),(0,3),(0,2),(0,11),(0,10),(0,9),(0,6),(0,7),(2,11),(2,10),(2,9),(2,8),(2,7),(2,6)]

def prefix32 : Fin 24 → Fin 3 × Fin 12 := ![(0,0),(0,5),(0,3),(0,10),(1,11),(1,10),(1,9),(1,8),(1,7),(1,6),(0,1),(0,2),(0,4),(0,11),(0,6),(0,7),(0,8),(0,9),(2,9),(2,8),(2,7),(2,6),(2,5),(2,4)]

end ThetaFiveMissing.InitialCodes

/- Source: InitialThetaFiveCopy.lean -/


namespace InitialThetaFiveGeometry
open SimpleGraph Function ThetaFiveMissing.InitialPatches ThetaFiveMissing.InitialCodes
open Fin.NatCast

abbrev Code := Fin 3 × Fin 12

def readCode {V : Type*} {G : SimpleGraph V} (T : OrientedThird G) (x : Code) : V :=
  if x.1 = 0 then T.A x.2 else if x.1 = 1 then T.B x.2 else T.D x.2

def CodeEq (c : Fin 3) (x y : Code) : Prop :=
  if x.1 = 0 then
    if y.1 = 0 then x.2 = y.2
    else if y.1 = 1 then x.2 = y.2 ∧ x.2.val ≤ 5
    else (x.2.val ≤ commonLength c ∨ 12-outerLength c ≤ x.2.val) ∧ y.2 = 1-x.2
  else if x.1 = 1 then
    if y.1 = 0 then y.2 = x.2 ∧ y.2.val ≤ 5
    else if y.1 = 1 then x.2 = y.2
    else x.2.val ≤ commonLength c ∧ y.2 = 1-x.2
  else
    if y.1 = 0 then (y.2.val ≤ commonLength c ∨ 12-outerLength c ≤ y.2.val) ∧ x.2 = 1-y.2
    else if y.1 = 1 then y.2.val ≤ commonLength c ∧ x.2 = 1-y.2
    else x.2 = y.2

instance (c : Fin 3) (x y : Code) : Decidable (CodeEq c x y) := by
  unfold CodeEq
  infer_instance

theorem readCode_eq_iff {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (c : Fin 3)
    (hpat : PrefixPattern T (commonLength c) (outerLength c)) (x y : Code) :
    readCode T x = readCode T y ↔ CodeEq c x y := by
  rcases x with ⟨x,a⟩
  rcases y with ⟨y,b⟩
  fin_cases x <;> fin_cases y
  · change T.A a = T.A b ↔ a = b
    exact T.A.injective.eq_iff
  · change T.A a = T.B b ↔ a = b ∧ a.val ≤ 5
    exact overlap_AB_iff T a b
  · change T.A a = T.D b ↔ (a.val ≤ commonLength c ∨ 12-outerLength c ≤ a.val) ∧ b = 1-a
    exact overlap_A_iff hmin T c hpat a b
  · change T.B a = T.A b ↔ b = a ∧ b.val ≤ 5
    exact eq_comm.trans (overlap_AB_iff T b a)
  · change T.B a = T.B b ↔ a = b
    exact T.B.injective.eq_iff
  · change T.B a = T.D b ↔ a.val ≤ commonLength c ∧ b = 1-a
    exact overlap_B_iff hmin T c hpat a b
  · change T.D a = T.A b ↔ (b.val ≤ commonLength c ∨ 12-outerLength c ≤ b.val) ∧ a = 1-b
    exact eq_comm.trans (overlap_A_iff hmin T c hpat b a)
  · change T.D a = T.B b ↔ b.val ≤ commonLength c ∧ a = 1-b
    exact eq_comm.trans (overlap_B_iff hmin T c hpat b a)
  · change T.D a = T.D b ↔ a = b
    exact T.D.injective.eq_iff

def CodeEdge (c : Fin 3) (x y : Code) : Prop :=
  ∃ t : Fin 3, ∃ a b : Fin 12,
    CodeEq c x (t,a) ∧ CodeEq c y (t,b) ∧ (cycleGraph 12).Adj a b

instance (c : Fin 3) (x y : Code) : Decidable (CodeEdge c x y) := by
  unfold CodeEdge
  infer_instance

/-- A finite code table is checked only for its own local edges and distinct
labels; the geometry supplies its actual vertex identifications in G. -/
def copyOfCodes {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (c : Fin 3)
    (hpat : PrefixPattern T (commonLength c) (outerLength c))
    {n : ℕ} (H : SimpleGraph (Fin n)) (codes : Fin n → Code)
    (hinj : ∀ a b, CodeEq c (codes a) (codes b) → a = b)
    (hedges : ∀ a b, H.Adj a b → CodeEdge c (codes a) (codes b)) : H.Copy G where
  toHom := {
    toFun := fun a => readCode T (codes a)
    map_rel' := by
      intro x y hxy
      obtain ⟨t,a,b,hx,hy,hab⟩ := hedges x y hxy
      have hx' := (readCode_eq_iff hmin T c hpat (codes x) (t,a)).mpr hx
      have hy' := (readCode_eq_iff hmin T c hpat (codes y) (t,b)).mpr hy
      rw [hx',hy']
      fin_cases t
      · exact T.A.toHom.map_rel' hab
      · exact T.B.toHom.map_rel' hab
      · exact T.D.toHom.map_rel' hab
  }
  injective' := by
    intro a b he
    exact hinj a b ((readCode_eq_iff hmin T c hpat (codes a) (codes b)).mp he)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def copyPrefix12 {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (hpat : PrefixPattern T 1 2) : Prefix12.graph.Copy G :=
  copyOfCodes hmin T 0 hpat Prefix12.graph prefix12 (by decide) (by decide)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def copyPrefix14 {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (hpat : PrefixPattern T 1 4) : Prefix14.graph.Copy G :=
  copyOfCodes hmin T 1 hpat Prefix14.graph prefix14 (by decide) (by decide)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def copyPrefix32 {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (T : OrientedThird G) (hpat : PrefixPattern T 3 2) : Prefix32.graph.Copy G :=
  copyOfCodes hmin T 2 hpat Prefix32.graph prefix32 (by decide) (by decide)

/-- Complete initial classification with every ambient assumption visible.
The original three-support premise is retained explicitly. -/
theorem initial_three_seed_copies {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hmissing : MissingCoverage G) (htheta : DodecagonTheta.CleanTheta G 5)
    (htriple : OriginalTriple G) :
    Nonempty (Prefix12.graph.Copy G) ∨ Nonempty (Prefix14.graph.Copy G) ∨ Nonempty (Prefix32.graph.Copy G) := by
  obtain ⟨T,h⟩ := initial_three_patterns G hdeg hvt hmin hmissing htheta htriple
  rcases h with h | h | h
  · exact Or.inl ⟨copyPrefix12 hmin T h⟩
  · exact Or.inr (Or.inl ⟨copyPrefix14 hmin T h⟩)
  · exact Or.inr (Or.inr ⟨copyPrefix32 hmin T h⟩)

end InitialThetaFiveGeometry

/- Source: InitialThetaFiveInterfaceAudit.lean -/


namespace InitialThetaFiveGeometry
open SimpleGraph ThetaFiveMissing.InitialPatches
open Fin.NatCast

/-- Unabridged interface against the original graph-level hypotheses. -/
theorem raw_initial_three_seed_copies {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (hmissing : ¬∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w)
    (htheta : ∃ A B : (cycleGraph 12).Copy G,
      (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ 5) ∧
      (∀ i : Fin 12, i.val ≤ 5 → A i = B i))
    (htriple : ∃ v, ∃ A B C : (cycleGraph 12).Copy G,
      v ∈ Set.range A ∧ v ∈ Set.range B ∧ v ∈ Set.range C ∧
      Set.range A ≠ Set.range B ∧ Set.range A ≠ Set.range C ∧ Set.range B ≠ Set.range C) :
    Nonempty (Prefix12.graph.Copy G) ∨ Nonempty (Prefix14.graph.Copy G) ∨ Nonempty (Prefix32.graph.Copy G) :=
  initial_three_seed_copies G hdeg hvt hmin hmissing htheta htriple

theorem forbidden_initial_three_seed_copies {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hbip : G.IsBipartite) (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (hmissing : MissingCoverage G) (htheta : DodecagonTheta.CleanTheta G 5)
    (htriple : OriginalTriple G) :
    Nonempty (Prefix12.graph.Copy G) ∨ Nonempty (Prefix14.graph.Copy G) ∨ Nonempty (Prefix32.graph.Copy G) :=
  initial_three_seed_copies G hdeg hvt
    (ThetaTripleMissing.cycle_length_ge_twelve hbip h4 h6 h8 h10) hmissing htheta htriple

end InitialThetaFiveGeometry
end R9InitialSeedCertificate

namespace R9InitialSeedCertificate

/- Source: janusnode round6 and round9 checked sources. This composition
uses the existing missing-turn normalization and the new three-seed theorem.
It does not assert that any of the three seed graphs has been closed. -/
namespace R9MissingSeed
open SimpleGraph InitialThetaFiveGeometry ThetaFiveMissing.InitialPatches

theorem missing_cycle32_or_three_seeds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hbip : G.IsBipartite)
    (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (htriple : OriginalTriple G) (hmissing : MissingCoverage G) :
    cycleGraph 32 ⊑ G ∨ Nonempty (Prefix12.graph.Copy G) ∨
      Nonempty (Prefix14.graph.Copy G) ∨ Nonempty (Prefix32.graph.Copy G) := by
  have hmin := ThetaTripleMissing.cycle_length_ge_twelve hbip h4 h6 h8 h10
  rcases ThetaTripleMissing.triple_missing_data G hdeg hvt hbip h4 h6 h8 h10
      htriple hmissing with htheta | hcycle
  · exact Or.inr (initial_three_seed_copies G hdeg hvt hmin hmissing htheta htriple)
  · exact Or.inl hcycle

theorem raw_missing_cycle32_or_three_seeds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hbip : G.IsBipartite)
    (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (htriple : ∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e)
    (hmissing : ¬∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ c : (cycleGraph 12).Copy G, c 0 = u ∧ c 1 = v ∧ c 2 = w) :
    cycleGraph 32 ⊑ G ∨ Nonempty (Prefix12.graph.Copy G) ∨
      Nonempty (Prefix14.graph.Copy G) ∨ Nonempty (Prefix32.graph.Copy G) :=
  missing_cycle32_or_three_seeds G hdeg hvt hbip h4 h6 h8 h10 htriple hmissing

end R9MissingSeed
end R9InitialSeedCertificate

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1.H1 := by
  intro V G _ _ hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing hno32
  rcases R9InitialSeedCertificate.R9MissingSeed.raw_missing_cycle32_or_three_seeds
    G hdeg hvt hbip h4 h6 h8 h10 htriple hmissing with h | h
  · exact False.elim (hno32 h)
  · exact h
