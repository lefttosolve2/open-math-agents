import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1
import Mathlib

/-! Seed2 missing-coverage closure by janusnode. Source: checked Janus round6 matching theory and round9 checkpoint
https://github.com/janusnode/open-math-agents/tree/c5ac0deb33ba1c5a95a9cbde34f3fbbbe270787d/research/erdos64-round9-checkpoint
with positive potential certificates and synchronous PLift proof definitions for closed checks. All finite leaf streams are checked in the Lean kernel. -/
namespace R10Seed2Certificate

section
namespace CubicDodecagonIntersection
open SimpleGraph
open Fin.NatCast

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

namespace FourOverlapCycle16
open SimpleGraph Function
open Fin.NatCast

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

theorem not_clean_four_overlap {V : Type*} {G : SimpleGraph V}
    (h16 : ¬ cycleGraph 16 ⊑ G) (C D : (cycleGraph 12).Copy G)
    (heq : ∀ i : Fin 12, i.val ≤ 4 → C i = D i)
    (hcommon : ∀ i : Fin 12, C i ∈ Set.range D → i.val ≤ 4) : False :=
  h16 (cycle16_of_clean_four_overlap C D heq hcommon)

end FourOverlapCycle16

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

def CleanTheta {V : Type*} (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∃ A B : (cycleGraph 12).Copy G,
    (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
    (∀ i : Fin 12, i.val ≤ l → A i = B i)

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

namespace ShortDetourCycle
open SimpleGraph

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

namespace DodecagonSupport
open SimpleGraph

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

def order : Fin 32 → Region :=
  ![.inl 0, .inr (.inl 9), .inr (.inl 8), .inr (.inl 7), .inr (.inl 6),
    .inr (.inl 5), .inr (.inl 4), .inr (.inl 3), .inr (.inl 2), .inr (.inl 1),
    .inr (.inl 0), .inl 1, .inl 2, .inr (.inr 9), .inr (.inr 8), .inr (.inr 7),
    .inr (.inr 6), .inr (.inr 5), .inr (.inr 4), .inr (.inr 3), .inr (.inr 2),
    .inr (.inr 1), .inr (.inr 0), .inl 3, .inl 4, .inl 5, .inl 6, .inl 7,
    .inl 8, .inl 9, .inl 10, .inl 11]

set_option maxRecDepth 100000 in
lemma order_injective : Injective order := by decide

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
end

section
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
end

section
namespace OddContact
open SimpleGraph Function
def ExactContacts {U V : Type*} (f : U → V) (E : Fin 12 → V)
    (contact : Fin 12 → Option U) : Prop :=
  ∀ i u, contact i = some u ↔ E i = f u
theorem exists_exactContacts {U V : Type*} {f : U → V}
    (hf : Injective f) (E : Fin 12 → V) :
    ∃ contact : Fin 12 → Option U, ExactContacts f E contact := by
  classical
  let contact : Fin 12 → Option U := fun i =>
    if h : E i ∈ Set.range f then some (Classical.choose h) else none
  refine ⟨contact, ?_⟩
  intro i u
  by_cases h : E i ∈ Set.range f
  · simp only [contact, dif_pos h, Option.some.injEq]
    constructor
    · rintro rfl
      exact (Classical.choose_spec h).symm
    · intro he
      exact hf ((Classical.choose_spec h).trans he)
  · constructor
    · intro he
      simp only [contact, dif_neg h] at he
      cases he
    · intro he
      exact False.elim (h ⟨u, he.symm⟩)
abbrev ExtensionVertex {U : Type*} (contact : Fin 12 → Option U) :=
  U ⊕ {i : Fin 12 // contact i = none}
def encode {U : Type*} (contact : Fin 12 → Option U) (i : Fin 12) :
    ExtensionVertex contact :=
  match h : contact i with
  | none => .inr ⟨i, h⟩
  | some u => .inl u
def realize {U V : Type*} {contact : Fin 12 → Option U}
    (f : U → V) (E : Fin 12 → V) : ExtensionVertex contact → V
  | .inl u => f u
  | .inr i => E i.val
theorem realize_encode {U V : Type*} {f : U → V} {E : Fin 12 → V}
    {contact : Fin 12 → Option U} (hc : ExactContacts f E contact) (i : Fin 12) :
    realize f E (encode contact i) = E i := by
  unfold encode
  split
  · rfl
  · rename_i u h
    exact ((hc i u).mp h).symm
theorem realize_injective {U V : Type*} {f : U → V} {E : Fin 12 → V}
    {contact : Fin 12 → Option U} (hf : Injective f) (hE : Injective E)
    (hc : ExactContacts f E contact) : Injective (@realize U V contact f E) := by
  intro a b hab
  cases a with
  | inl u =>
    cases b with
    | inl v => exact congrArg Sum.inl (hf hab)
    | inr i =>
      have hs := (hc i.val u).mpr hab.symm
      rw [i.property] at hs
      cases hs
  | inr i =>
    cases b with
    | inl u =>
      have hs := (hc i.val u).mpr hab
      rw [i.property] at hs
      cases hs
    | inr j =>
      exact congrArg Sum.inr (Subtype.ext (hE hab))
theorem encode_injective {U V : Type*} {f : U → V} {E : Fin 12 → V}
    {contact : Fin 12 → Option U} (hE : Injective E)
    (hc : ExactContacts f E contact) : Injective (encode contact) := by
  intro i j hij
  apply hE
  rw [← realize_encode hc i, ← realize_encode hc j, hij]
def extensionGraph {U : Type*} (H : SimpleGraph U) (contact : Fin 12 → Option U) :
    SimpleGraph (ExtensionVertex contact) where
  Adj a b := a ≠ b ∧
    ((∃ u v, a = .inl u ∧ b = .inl v ∧ H.Adj u v) ∨
      ∃ i j, a = encode contact i ∧ b = encode contact j ∧ (cycleGraph 12).Adj i j)
  symm := ⟨by
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨u,v,rfl,rfl,huv⟩ | ⟨i,j,rfl,rfl,hij⟩
    · exact Or.inl ⟨v,u,rfl,rfl,huv.symm⟩
    · exact Or.inr ⟨j,i,rfl,rfl,hij.symm⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩
instance {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (contact : Fin 12 → Option U) :
    DecidableRel (extensionGraph H contact).Adj := by
  unfold extensionGraph
  infer_instance
def realizationCopy {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) : (extensionGraph H contact).Copy G where
  toHom := {
    toFun := realize f E
    map_rel' := by
      intro a b h
      rcases h.2 with ⟨u,v,rfl,rfl,huv⟩ | ⟨i,j,rfl,rfl,hij⟩
      · exact f.toHom.map_rel' huv
      · rw [realize_encode hc, realize_encode hc]
        exact E.toHom.map_rel' hij
  }
  injective' := realize_injective f.injective E.injective hc
theorem extend_copy {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) :
    ∃ contact : Fin 12 → Option U, ExactContacts f E contact ∧
      ∃ F : (extensionGraph H contact).Copy G,
        (∀ u, F (.inl u) = f u) ∧ (∀ i, F (encode contact i) = E i) := by
  obtain ⟨contact,hc⟩ := exists_exactContacts f.injective E
  refine ⟨contact,hc,realizationCopy f E hc,?_,?_⟩
  · intro u; rfl
  · intro i; exact realize_encode hc i
theorem mem_old_cycle_iff {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (A : (cycleGraph 12).Copy H) (i : Fin 12) :
    E i ∈ Set.range (f.comp A) ↔ ∃ j, contact i = some (A j) := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j,(hc i (A j)).mpr hj.symm⟩
  · rintro ⟨j,hj⟩
    exact ⟨j,((hc i (A j)).mp hj).symm⟩
end OddContact
end

section
namespace OddContact
open SimpleGraph Function
def vertexLabel {n : ℕ} {contact : Fin 12 → Option (Fin n)} :
    ExtensionVertex contact → ℕ
  | .inl u => u.val
  | .inr i => n+i.val.val
theorem vertexLabel_injective {n : ℕ} {contact : Fin 12 → Option (Fin n)} :
    Injective (@vertexLabel n contact) := by
  intro a b hab
  cases a with
  | inl u =>
    cases b with
    | inl v => exact congrArg Sum.inl (Fin.ext hab)
    | inr i =>
      change u.val=n+i.val.val at hab
      have hu := u.isLt
      omega
  | inr i =>
    cases b with
    | inl u =>
      change n+i.val.val=u.val at hab
      have hu := u.isLt
      omega
    | inr j =>
      change n+i.val.val=n+j.val.val at hab
      exact congrArg Sum.inr (Subtype.ext (Fin.ext (by omega)))
noncomputable def natRealization {n : ℕ} {V : Type*}
    (contact : Fin 12 → Option (Fin n)) (f : Fin n → V) (E : Fin 12 → V) (z : ℕ) : V :=
  if h : z∈Set.range (@vertexLabel n contact) then
    realize f E (Classical.choose h) else E 0
theorem natRealization_label {n : ℕ} {V : Type*}
    {contact : Fin 12 → Option (Fin n)} (f : Fin n → V) (E : Fin 12 → V)
    (a : ExtensionVertex contact) :
    natRealization contact f E (vertexLabel a)=realize f E a := by
  classical
  have h : vertexLabel a∈Set.range (@vertexLabel n contact) := ⟨a,rfl⟩
  have ha : Classical.choose h=a := vertexLabel_injective (Classical.choose_spec h)
  simp only [natRealization,dif_pos h,ha]
theorem natRealization_injOn {n : ℕ} {V : Type*}
    {contact : Fin 12 → Option (Fin n)} {f : Fin n → V} {E : Fin 12 → V}
    (hf : Injective f) (hE : Injective E) (hc : ExactContacts f E contact) :
    Set.InjOn (natRealization contact f E) (Set.range (@vertexLabel n contact)) := by
  rintro x ⟨a,rfl⟩ y ⟨b,rfl⟩ hab
  rw [natRealization_label,natRealization_label] at hab
  exact congrArg vertexLabel (realize_injective hf hE hc hab)
def cycleLabel {n : ℕ} (contact : Fin 12 → Option (Fin n)) (i : Fin 12) : ℕ :=
  match contact i with
  | none => n+i.val
  | some u => u.val
theorem vertexLabel_encode {n : ℕ} (contact : Fin 12 → Option (Fin n)) (i : Fin 12) :
    vertexLabel (encode contact i)=cycleLabel contact i := by
  unfold encode cycleLabel
  split <;> simp_all [vertexLabel]
theorem natRealization_old {n : ℕ} {V : Type*}
    {contact : Fin 12 → Option (Fin n)} (f : Fin n → V) (E : Fin 12 → V) (u : Fin n) :
    @natRealization n V contact f E u.val=f u :=
  natRealization_label f E (.inl u)
theorem natRealization_new {n : ℕ} {V : Type*}
    {contact : Fin 12 → Option (Fin n)} {f : Fin n → V} {E : Fin 12 → V}
    (hc : ExactContacts f E contact) (i : Fin 12) :
    natRealization contact f E (cycleLabel contact i)=E i := by
  rw [←vertexLabel_encode contact i,natRealization_label]
  exact realize_encode hc i
theorem old_label_active {n : ℕ} {contact : Fin 12 → Option (Fin n)} (u : Fin n) :
    u.val∈Set.range (@vertexLabel n contact) := ⟨.inl u,rfl⟩
theorem cycle_label_active {n : ℕ} (contact : Fin 12 → Option (Fin n)) (i : Fin 12) :
    cycleLabel contact i∈Set.range (@vertexLabel n contact) :=
  ⟨encode contact i,vertexLabel_encode contact i⟩
theorem nat_extension_realization {n : ℕ} {V : Type*}
    {H : SimpleGraph (Fin n)} {G : SimpleGraph V}
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    {contact : Fin 12 → Option (Fin n)} (hc : ExactContacts f E contact) :
    ∃ F : ℕ → V,
      Set.InjOn F (Set.range (@vertexLabel n contact)) ∧
      (∀ u : Fin n, F u.val=f u) ∧
      (∀ i : Fin 12, F (cycleLabel contact i)=E i) ∧
      (∀ u v : Fin n, H.Adj u v → G.Adj (F u.val) (F v.val)) ∧
      (∀ i j : Fin 12, (cycleGraph 12).Adj i j →
        G.Adj (F (cycleLabel contact i)) (F (cycleLabel contact j))) := by
  refine ⟨natRealization contact f E,natRealization_injOn f.injective E.injective hc,
    natRealization_old f E,natRealization_new hc,?_,?_⟩
  · intro u v huv
    rw [natRealization_old,natRealization_old]
    exact f.toHom.map_rel' huv
  · intro i j hij
    rw [natRealization_new hc,natRealization_new hc]
    exact E.toHom.map_rel' hij
end OddContact
end

section
namespace OddContact
open SimpleGraph Function
open Fin.NatCast
def copyOfNext {U : Type*} {n : ℕ} (H : SimpleGraph U) (v : Fin (n+2) → U)
    (hinj : Injective v) (hnext : ∀ i, H.Adj (v i) (v (i+1))) :
    (cycleGraph (n+2)).Copy H where
  toHom := {
    toFun := v
    map_rel' := by
      intro i j hij
      rw [cycleGraph_adj] at hij
      rcases hij with hij | hij
      · have heq : i=j+1 := (sub_eq_iff_eq_add').mp hij
        rw [heq]
        exact (hnext j).symm
      · have heq : j=i+1 := (sub_eq_iff_eq_add').mp hij
        rw [heq]
        exact hnext i
  }
  injective' := hinj
end OddContact
end

section
namespace OddContact
open SimpleGraph Function
open Fin.NatCast
def Vertices (es : List (ℕ × ℕ)) : Set ℕ :=
  {z | ∃ e ∈ es, z = e.1 ∨ z = e.2}
theorem vertices_subset_of_endpoints {es : List (ℕ × ℕ)} {active : Set ℕ}
    (h : ∀ u v, (u,v) ∈ es → u ∈ active ∧ v ∈ active) :
    Vertices es ⊆ active := by
  rintro z ⟨⟨u,v⟩,he,hz⟩
  obtain ⟨hu,hv⟩ := h u v he
  rcases hz with rfl | rfl
  · exact hu
  · exact hv
def Edge (es : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  (u,v) ∈ es ∨ (v,u) ∈ es
instance (es : List (ℕ × ℕ)) (u v : ℕ) : Decidable (Edge es u v) := by
  unfold Edge
  infer_instance
theorem edge_left_mem {es : List (ℕ × ℕ)} {u v : ℕ} (h : Edge es u v) :
    u ∈ Vertices es := by
  rcases h with h | h
  · exact ⟨(u,v),h,Or.inl rfl⟩
  · exact ⟨(v,u),h,Or.inr rfl⟩
theorem edge_right_mem {es : List (ℕ × ℕ)} {u v : ℕ} (h : Edge es u v) :
    v ∈ Vertices es := by
  rcases h with h | h
  · exact ⟨(u,v),h,Or.inr rfl⟩
  · exact ⟨(v,u),h,Or.inl rfl⟩
structure EdgeRealization {V : Type*} (es : List (ℕ × ℕ)) (G : SimpleGraph V) where
  labels : ℕ → V
  injective : Set.InjOn labels (Vertices es)
  adjacent : ∀ u v, (u,v) ∈ es → G.Adj (labels u) (labels v)
variable {es : List (ℕ × ℕ)} {V : Type*} {G : SimpleGraph V}
  (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
  (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
include hadj in
theorem edge_map {u v : ℕ} (h : Edge es u v) : G.Adj (F u) (F v) := by
  rcases h with h | h
  · exact hadj u v h
  · exact (hadj v u h).symm
def codeAt (c : List ℕ) {n : ℕ} (i : Fin n) : ℕ := c.getD i.val 0
def CycleValid (es : List (ℕ × ℕ)) (n : ℕ) (c : List ℕ) : Prop :=
  c.length = n+3 ∧ c.Nodup ∧
    ∀ i : Fin (n+3), Edge es (codeAt c i) (codeAt c (i+1))
instance (es : List (ℕ × ℕ)) (n : ℕ) (c : List ℕ) :
    Decidable (CycleValid es n c) := by
  unfold CycleValid
  infer_instance
theorem cycle_code_mem {n : ℕ} {c : List ℕ} (h : CycleValid es n c)
    (i : Fin (n+3)) : codeAt c i ∈ Vertices es :=
  edge_left_mem (h.2.2 i)
theorem cycle_code_injective {n : ℕ} {c : List ℕ} (h : CycleValid es n c) :
    Injective (codeAt c : Fin (n+3) → ℕ) := by
  intro i j hij
  have hi : i.val < c.length := by simpa only [h.1] using i.isLt
  have hj : j.val < c.length := by simpa only [h.1] using j.isLt
  exact Fin.ext ((List.getD_inj hi hj h.2.1).mp hij)
def cycleCopy {n : ℕ} {c : List ℕ} (h : CycleValid es n c) :
    (cycleGraph (n+3)).Copy G :=
  copyOfNext G (fun i => F (codeAt c i))
    (by
      intro i j hij
      apply cycle_code_injective h
      exact hF (cycle_code_mem h i) (cycle_code_mem h j) hij)
    (fun i => edge_map F hadj (h.2.2 i))
include F hF hadj in
theorem cycle_contained {n : ℕ} {c : List ℕ} (h : CycleValid es n c) :
    cycleGraph (n+3) ⊑ G := ⟨cycleCopy F hF hadj h⟩
include F hF hadj in
theorem false_of_short_cycle {n : ℕ} {c : List ℕ} (h : CycleValid es n c)
    (hlen : n+3 < 12)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length) : False := by
  obtain ⟨v,q,hq,hL⟩ := (cycleGraph_isContained_iff (by omega : 2 < n+3)).mp
    (cycle_contained F hF hadj h)
  have := hmin v q hq
  omega
include F hF hadj in
theorem false_of_odd_cycle {n : ℕ} {c : List ℕ} (h : CycleValid es n c)
    (hodd : Odd (n+3)) (hbip : G.IsBipartite) : False := by
  obtain ⟨v,q,_,hL⟩ := (cycleGraph_isContained_iff (by omega : 2 < n+3)).mp
    (cycle_contained F hF hadj h)
  obtain ⟨k,hk⟩ := two_colorable_iff_forall_loop_even.mp hbip v q
  obtain ⟨m,hm⟩ := hodd
  omega
include F hF hadj in
theorem contains16_of_valid {c : List ℕ} (h : CycleValid es 13 c) :
    cycleGraph 16 ⊑ G := cycle_contained F hF hadj h
include F hF hadj in
theorem contains32_of_valid {c : List ℕ} (h : CycleValid es 29 c) :
    cycleGraph 32 ⊑ G := cycle_contained F hF hadj h
def DegreeFourValid (es : List (ℕ × ℕ)) (center : ℕ) (neighbors : List ℕ) : Prop :=
  neighbors.length = 4 ∧ neighbors.Nodup ∧
    ∀ v ∈ neighbors, Edge es center v
instance (es : List (ℕ × ℕ)) (center : ℕ) (neighbors : List ℕ) :
    Decidable (DegreeFourValid es center neighbors) := by
  unfold DegreeFourValid
  infer_instance
include F hF hadj in
theorem false_of_degree_four [Fintype V] [DecidableRel G.Adj]
    {center : ℕ} {neighbors : List ℕ} (h : DegreeFourValid es center neighbors)
    (hdeg : ∀ v, G.degree v ≤ 3) : False := by
  classical
  let N : Finset V := neighbors.toFinset.image F
  have hi : Set.InjOn F (↑neighbors.toFinset : Set ℕ) := by
    intro u hu v hv huv
    apply hF
    · exact edge_right_mem (h.2.2 u (List.mem_toFinset.mp hu))
    · exact edge_right_mem (h.2.2 v (List.mem_toFinset.mp hv))
    · exact huv
  have hcard : N.card = 4 := by
    rw [Finset.card_image_of_injOn hi, List.toFinset_card_of_nodup h.2.1, h.1]
  have hsub : N ⊆ G.neighborFinset (F center) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact (G.mem_neighborFinset _ _).mpr
      (edge_map F hadj (h.2.2 u (List.mem_toFinset.mp hu)))
  have hc := Finset.card_le_card hsub
  have hd := hdeg (F center)
  rw [hcard, G.card_neighborFinset_eq_degree] at hc
  omega
def CleanThetaData {V : Type*} (G : SimpleGraph V) (l : ℕ) : Prop :=
  ∃ A B : (cycleGraph 12).Copy G,
    (∀ i : Fin 12, A i ∈ Set.range B ↔ i.val ≤ l) ∧
    (∀ i : Fin 12, i.val ≤ l → A i = B i)
def ThetaValid (es : List (ℕ × ℕ)) (l : ℕ) (a b : List ℕ) : Prop :=
  CycleValid es 9 a ∧ CycleValid es 9 b ∧
    (∀ i : Fin 12, (∃ j : Fin 12, codeAt a i = codeAt b j) ↔ i.val ≤ l) ∧
    (∀ i : Fin 12, i.val ≤ l → codeAt a i = codeAt b i)
instance (es : List (ℕ × ℕ)) (l : ℕ) (a b : List ℕ) :
    Decidable (ThetaValid es l a b) := by
  unfold ThetaValid
  infer_instance
include F hF hadj in
theorem clean_theta_of_valid {l : ℕ} {a b : List ℕ} (h : ThetaValid es l a b) :
    CleanThetaData G l := by
  let A := cycleCopy F hF hadj h.1
  let B := cycleCopy F hF hadj h.2.1
  refine ⟨A,B,?_,?_⟩
  · intro i
    constructor
    · rintro ⟨j,hj⟩
      apply (h.2.2.1 i).mp
      refine ⟨j,?_⟩
      exact hF (cycle_code_mem h.1 i) (cycle_code_mem h.2.1 j) hj.symm
    · intro hi
      obtain ⟨j,hj⟩ := (h.2.2.1 i).mpr hi
      exact ⟨j,congrArg F hj.symm⟩
  · intro i hi
    exact congrArg F (h.2.2.2 i hi)
end OddContact
end

section
namespace OddContact
open SimpleGraph Function
instance (es : List (ℕ × ℕ)) (z : ℕ) : Decidable (z ∈ Vertices es) := by
  unfold Vertices
  infer_instance
theorem edge_symm {es : List (ℕ × ℕ)} {u v : ℕ} (h : Edge es u v) :
    Edge es v u := h.elim Or.inr Or.inl
def copyOfLabelMap {V : Type*} {G : SimpleGraph V} {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    {n : ℕ} (K : SimpleGraph (Fin n)) (codes : Fin n → ℕ)
    (hinj : Injective codes) (hactive : ∀ i, codes i ∈ Vertices es)
    (hedges : ∀ i j, K.Adj i j → Edge es (codes i) (codes j)) : K.Copy G where
  toHom := {
    toFun := fun i => F (codes i)
    map_rel' := by
      intro i j hij
      exact edge_map F hadj (hedges i j hij)
  }
  injective' := by
    intro i j hij
    exact hinj (hF (hactive i) (hactive j) hij)
def EdgeRealization.copyOfLabelMap {V : Type*} {G : SimpleGraph V}
    {es : List (ℕ × ℕ)} (R : EdgeRealization es G) {n : ℕ}
    (K : SimpleGraph (Fin n)) (codes : Fin n → ℕ)
    (hinj : Injective codes) (hactive : ∀ i, codes i ∈ Vertices es)
    (hedges : ∀ i j, K.Adj i j → Edge es (codes i) (codes j)) : K.Copy G :=
  OddContact.copyOfLabelMap R.labels R.injective R.adjacent K codes hinj hactive hedges
def natEdgeGraph (n : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => (u.val,v.val) ∈ es)
instance (n : ℕ) (es : List (ℕ × ℕ)) : DecidableRel (natEdgeGraph n es).Adj := by
  unfold natEdgeGraph
  infer_instance
def NextMapValid (es : List (ℕ × ℕ)) (n : ℕ)
    (targetEdges : List (ℕ × ℕ)) (codes : List ℕ) : Prop :=
  codes.length=n ∧ codes.Nodup ∧
    (∀ i : Fin n, codeAt codes i ∈ Vertices es) ∧
    (∀ e ∈ targetEdges, e.1<n ∧ e.2<n ∧
      Edge es (codes.getD e.1 0) (codes.getD e.2 0))
instance (es : List (ℕ × ℕ)) (n : ℕ) (targetEdges : List (ℕ × ℕ)) (codes : List ℕ) :
    Decidable (NextMapValid es n targetEdges codes) := by
  unfold NextMapValid
  infer_instance
def nextPatchCopy {V : Type*} {G : SimpleGraph V} {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    {n : ℕ} {targetEdges : List (ℕ × ℕ)} {codes : List ℕ}
    (h : NextMapValid es n targetEdges codes) : (natEdgeGraph n targetEdges).Copy G :=
  copyOfLabelMap F hF hadj (natEdgeGraph n targetEdges) (codeAt codes)
    (by
      intro i j hij
      have hi : i.val<codes.length := by simpa only [h.1] using i.isLt
      have hj : j.val<codes.length := by simpa only [h.1] using j.isLt
      exact Fin.ext ((List.getD_inj hi hj h.2.1).mp hij))
    h.2.2.1
    (by
      intro i j hij
      change i≠j ∧ ((i.val,j.val)∈targetEdges ∨ (j.val,i.val)∈targetEdges) at hij
      rcases hij.2 with he | he
      · exact (h.2.2.2 _ he).2.2
      · exact edge_symm (h.2.2.2 _ he).2.2)
end OddContact
end

section
namespace OldOrFresh
open SimpleGraph Function OddContact

theorem third_neighbor {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) {x p q : V}
    (_hp : G.Adj x p) (_hq : G.Adj x q) (hpq : p ≠ q) :
    ∃ w, G.Adj x w ∧ w ≠ p ∧ w ≠ q := by
  classical
  by_contra hn
  have hsub : G.neighborFinset x ⊆ ({p,q} : Finset V) := by
    intro w hw
    have hh : w = p ∨ w = q := by
      by_contra h
      exact hn ⟨w,(G.mem_neighborFinset _ _).mp hw,(not_or.mp h).1,(not_or.mp h).2⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
  have hle := Finset.card_le_card hsub
  have hc : (G.neighborFinset x).card = 3 := hdeg x
  have hd : ({p,q} : Finset V).card = 2 := by simp [hpq]
  omega

def addOldCopy {n : ℕ} {V : Type*} {G : SimpleGraph V} (es : List (ℕ × ℕ))
    (f : (natEdgeGraph n es).Copy G) (root c : Fin n) (hadj : G.Adj (f root) (f c)) :
    (natEdgeGraph n (es++[(root.val,c.val)])).Copy G where
  toHom := {
    toFun := f
    map_rel' := by
      intro u v h
      change u ≠ v ∧ ((u.val,v.val) ∈ es++[(root.val,c.val)] ∨
        (v.val,u.val) ∈ es++[(root.val,c.val)]) at h
      have one (a b : Fin n) (hneq : a ≠ b)
          (he : (a.val,b.val) ∈ es++[(root.val,c.val)]) : G.Adj (f a) (f b) := by
        rcases List.mem_append.mp he with hold | hnew
        · exact f.toHom.map_rel' ⟨hneq,Or.inl hold⟩
        · have hh := List.mem_singleton.mp hnew
          have ha : a = root := Fin.ext (congrArg Prod.fst hh)
          have hb : b = c := Fin.ext (congrArg Prod.snd hh)
          simpa only [ha,hb] using hadj
      rcases h.2 with he | he
      · exact one u v h.1 he
      · exact (one v u h.1.symm he).symm
  }
  injective' := f.injective

def oldVertex {n : ℕ} (u : Fin n) : Fin (n+1) := ⟨u.val,by omega⟩

def freshLabels {n : ℕ} {V : Type*} {H : SimpleGraph (Fin n)} {G : SimpleGraph V}
    (f : H.Copy G) (w : V) (u : Fin (n+1)) : V :=
  if h : u.val < n then f ⟨u.val,h⟩ else w

@[simp] theorem freshLabels_old {n : ℕ} {V : Type*}
    {H : SimpleGraph (Fin n)} {G : SimpleGraph V} (f : H.Copy G) (w : V) (u : Fin n) :
    freshLabels f w (oldVertex u) = f u := by
  simp [freshLabels,oldVertex,u.isLt]

@[simp] theorem freshLabels_last {n : ℕ} {V : Type*}
    {H : SimpleGraph (Fin n)} {G : SimpleGraph V} (f : H.Copy G) (w : V) :
    freshLabels f w (Fin.last n) = w := by simp [freshLabels]

theorem freshLabels_injective {n : ℕ} {V : Type*}
    {H : SimpleGraph (Fin n)} {G : SimpleGraph V} (f : H.Copy G) (w : V)
    (hfresh : w ∉ Set.range f) : Injective (freshLabels f w) := by
  intro a b he
  by_cases ha : a.val < n <;> by_cases hb : b.val < n
  · have hh : f ⟨a.val,ha⟩ = f ⟨b.val,hb⟩ := by simpa only [freshLabels,dif_pos ha,dif_pos hb] using he
    exact Fin.ext (congrArg (fun z : Fin n => z.val) (f.injective hh))
  · have hh : f ⟨a.val,ha⟩ = w := by simpa only [freshLabels,dif_pos ha,dif_neg hb] using he
    exact False.elim (hfresh ⟨⟨a.val,ha⟩,hh⟩)
  · have hh : w = f ⟨b.val,hb⟩ := by simpa only [freshLabels,dif_neg ha,dif_pos hb] using he
    exact False.elim (hfresh ⟨⟨b.val,hb⟩,hh.symm⟩)
  · apply Fin.ext
    have := a.isLt
    have := b.isLt
    omega

def freshStarCopy {n : ℕ} {V : Type*} {G : SimpleGraph V} (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (f : (natEdgeGraph n es).Copy G) (root : Fin n) (w : V)
    (hadj : G.Adj (f root) w) (hfresh : w ∉ Set.range f) :
    (natEdgeGraph (n+1) (es++[(root.val,n)])).Copy G where
  toHom := {
    toFun := freshLabels f w
    map_rel' := by
      intro u v h
      change u ≠ v ∧ ((u.val,v.val) ∈ es++[(root.val,n)] ∨
        (v.val,u.val) ∈ es++[(root.val,n)]) at h
      have one (a b : Fin (n+1)) (hneq : a ≠ b)
          (he : (a.val,b.val) ∈ es++[(root.val,n)]) :
          G.Adj (freshLabels f w a) (freshLabels f w b) := by
        rcases List.mem_append.mp he with hold | hnew
        · have hu := (hb (a.val,b.val) hold).1
          have hv := (hb (a.val,b.val) hold).2
          have hh : G.Adj (f ⟨a.val,hu⟩) (f ⟨b.val,hv⟩) := by
            apply f.toHom.map_rel'
            refine ⟨?_,Or.inl hold⟩
            intro heq
            exact hneq (Fin.ext (congrArg (fun z : Fin n => z.val) heq))
          simpa only [freshLabels,dif_pos hu,dif_pos hv] using hh
        · have hh := List.mem_singleton.mp hnew
          have ha : a = oldVertex root := Fin.ext (congrArg Prod.fst hh)
          have hb' : b = Fin.last n := Fin.ext (congrArg Prod.snd hh)
          simpa only [ha,hb',freshLabels_old,freshLabels_last] using hadj
      rcases h.2 with he | he
      · exact one u v h.1 he
      · exact (one v u h.1.symm he).symm
  }
  injective' := freshLabels_injective f w hfresh

@[simp] theorem freshStarCopy_old {n : ℕ} {V : Type*} {G : SimpleGraph V}
    (es : List (ℕ × ℕ)) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (f : (natEdgeGraph n es).Copy G) (root : Fin n) (w : V)
    (hadj : G.Adj (f root) w) (hfresh : w ∉ Set.range f) (u : Fin n) :
    freshStarCopy es hb f root w hadj hfresh (oldVertex u) = f u :=
  freshLabels_old f w u

theorem old_or_fresh_extension {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (f : (natEdgeGraph n es).Copy G) (root p q : Fin n)
    (hp : (natEdgeGraph n es).Adj root p) (hq : (natEdgeGraph n es).Adj root q)
    (hpq : p ≠ q) :
    (∃ c : Fin n, c ≠ root ∧ c ≠ p ∧ c ≠ q ∧
      Nonempty ((natEdgeGraph n (es++[(root.val,c.val)])).Copy G)) ∨
    Nonempty ((natEdgeGraph (n+1) (es++[(root.val,n)])).Copy G) := by
  classical
  obtain ⟨w,hw,hwp,hwq⟩ := third_neighbor (G := G) hdeg (x := f root) (p := f p) (q := f q)
    (f.toHom.map_rel' hp) (f.toHom.map_rel' hq)
    (fun h => hpq (f.injective h))
  by_cases hold : w ∈ Set.range f
  · obtain ⟨c,hc⟩ := hold
    have hadj : G.Adj (f root) (f c) := by simpa only [hc] using hw
    refine Or.inl ⟨c,?_,?_,?_,⟨addOldCopy es f root c hadj⟩⟩
    · intro he
      subst c
      exact hadj.ne rfl
    · intro he
      apply hwp
      exact hc.symm.trans (congrArg f he)
    · intro he
      apply hwq
      exact hc.symm.trans (congrArg f he)
  · exact Or.inr ⟨freshStarCopy es hb f root w hw hold⟩

theorem no_copy_of_degree_four {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3) (u : U) (hu : 4 ≤ H.degree u) :
    ¬Nonempty (H.Copy G) := by
  rintro ⟨f⟩
  have hle := f.degree_le u
  have hg := hdeg (f u)
  omega

end OldOrFresh
end

section
namespace OddContact
open SimpleGraph Function
open Fin.NatCast

def cycleEdges12 (labels : Fin 12 → ℕ) : List (ℕ × ℕ) :=
  List.ofFn (fun i => (labels i,labels (i+1)))

def extensionEdges (es : List (ℕ × ℕ)) (labels : Fin 12 → ℕ) : List (ℕ × ℕ) :=
  es ++ cycleEdges12 labels

theorem actual_extension_realization {n : ℕ} {V : Type*}
    {G : SimpleGraph V} (oldEdges : List (ℕ × ℕ))
    (hb : ∀ e ∈ oldEdges, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (f : (natEdgeGraph n oldEdges).Copy G) (E : (cycleGraph 12).Copy G)
    {contact : Fin 12 → Option (Fin n)} (hc : ExactContacts f E contact) :
    ∃ R : EdgeRealization (extensionEdges oldEdges (cycleLabel contact)) G,
      (∀ u : Fin n, R.labels u.val = f u) ∧
      (∀ i : Fin 12, R.labels (cycleLabel contact i) = E i) := by
  obtain ⟨F,hF,hOld,hNew,hOldAdj,hNewAdj⟩ := nat_extension_realization f E hc
  have hend : ∀ u v, (u,v) ∈ extensionEdges oldEdges (cycleLabel contact) →
      u ∈ Set.range (@vertexLabel n contact) ∧ v ∈ Set.range (@vertexLabel n contact) := by
    intro u v huv
    rcases List.mem_append.mp huv with hold | hnew
    · have hh := hb (u,v) hold
      exact ⟨old_label_active ⟨u,hh.1⟩,old_label_active ⟨v,hh.2.1⟩⟩
    · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hnew
      have hu := congrArg Prod.fst hi
      have hv := congrArg Prod.snd hi
      change cycleLabel contact i = u at hu
      change cycleLabel contact (i+1) = v at hv
      exact ⟨hu ▸ cycle_label_active contact i,hv ▸ cycle_label_active contact (i+1)⟩
  refine ⟨⟨F,hF.mono (vertices_subset_of_endpoints hend),?_⟩,hOld,hNew⟩
  intro u v huv
  rcases List.mem_append.mp huv with hold | hnew
  · have hh := hb (u,v) hold
    let a : Fin n := ⟨u,hh.1⟩
    let b : Fin n := ⟨v,hh.2.1⟩
    apply hOldAdj a b
    change a ≠ b ∧ ((a.val,b.val) ∈ oldEdges ∨ (b.val,a.val) ∈ oldEdges)
    refine ⟨?_,Or.inl hold⟩
    intro he
    exact hh.2.2 (congrArg Fin.val he)
  · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hnew
    have hu := congrArg Prod.fst hi
    have hv := congrArg Prod.snd hi
    change cycleLabel contact i = u at hu
    change cycleLabel contact (i+1) = v at hv
    rw [←hu,←hv]
    have hstep : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide
    exact hNewAdj i (i+1) (hstep i)

theorem extension_edge_realization {n : ℕ} {V : Type*}
    {G : SimpleGraph V} (oldEdges : List (ℕ × ℕ))
    (hb : ∀ e ∈ oldEdges, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (f : (natEdgeGraph n oldEdges).Copy G) (E : (cycleGraph 12).Copy G)
    {contact : Fin 12 → Option (Fin n)} (hc : ExactContacts f E contact) :
    Nonempty (EdgeRealization (extensionEdges oldEdges (cycleLabel contact)) G) := by
  obtain ⟨R,_,_⟩ := actual_extension_realization oldEdges hb f E hc
  exact ⟨R⟩

end OddContact
end

section
namespace OddContact
open SimpleGraph Function

def cycleCodeSupport (n : ℕ) (c : List ℕ) : Finset ℕ :=
  Finset.univ.image (codeAt c : Fin (n+3) → ℕ)

theorem range_eq_of_code_support_eq {V : Type*} {r s : ℕ}
    (F : ℕ → V) (a : Fin r → ℕ) (b : Fin s → ℕ)
    (A : Fin r → V) (B : Fin s → V)
    (hA : ∀ i, A i = F (a i)) (hB : ∀ j, B j = F (b j))
    (hs : Finset.univ.image a = Finset.univ.image b) :
    Set.range A = Set.range B := by
  ext v
  constructor
  · rintro ⟨i,hi⟩
    have hc : a i ∈ Finset.univ.image a := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [hs] at hc
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hc
    exact ⟨j,(hB j).trans ((congrArg F hj).trans ((hA i).symm.trans hi))⟩
  · rintro ⟨j,hj⟩
    have hc : b j ∈ Finset.univ.image b := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    rw [←hs] at hc
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hc
    exact ⟨i,(hA i).trans ((congrArg F hi).trans ((hB j).symm.trans hj))⟩

theorem code_support_ne_of_range_ne {V : Type*} {r s : ℕ}
    (F : ℕ → V) (a : Fin r → ℕ) (b : Fin s → ℕ)
    (A : Fin r → V) (B : Fin s → V)
    (hA : ∀ i, A i = F (a i)) (hB : ∀ j, B j = F (b j))
    (hne : Set.range A ≠ Set.range B) :
    Finset.univ.image a ≠ Finset.univ.image b := by
  intro he
  exact hne (range_eq_of_code_support_eq F a b A B hA hB he)

theorem mem_cycleCodeSupport_iff {n : ℕ} {c : List ℕ}
    (hlen : c.length = n+3) (z : ℕ) : z ∈ cycleCodeSupport n c ↔ z ∈ c := by
  constructor
  · intro hz
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hz
    have hb : i.val < c.length := by rw [hlen]; exact i.isLt
    apply List.mem_iff_get.mpr
    refine ⟨⟨i.val,hb⟩,?_⟩
    rw [←List.getD_eq_get c 0 ⟨i.val,hb⟩]
    exact hi
  · intro hz
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
    let j : Fin (n+3) := ⟨i.val,by rw [←hlen]; exact i.isLt⟩
    apply Finset.mem_image.mpr
    refine ⟨j,Finset.mem_univ _,?_⟩
    change c.getD i.val 0 = z
    rw [List.getD_eq_get c 0 i]
    exact hi

theorem cycleCodeSupport_eq_toFinset {n : ℕ} {c : List ℕ}
    (hlen : c.length = n+3) : cycleCodeSupport n c = c.toFinset := by
  ext z
  simpa only [List.mem_toFinset] using mem_cycleCodeSupport_iff hlen z

def EdgeRealization.cycleCopy {V : Type*} {G : SimpleGraph V}
    {es : List (ℕ × ℕ)} (R : EdgeRealization es G) {n : ℕ} {c : List ℕ}
    (h : CycleValid es n c) : (cycleGraph (n+3)).Copy G :=
  OddContact.cycleCopy R.labels R.injective R.adjacent h

theorem EdgeRealization.cycleCopy_range_eq_of_support_eq {V : Type*} {G : SimpleGraph V}
    {es : List (ℕ × ℕ)} (R : EdgeRealization es G) {n m : ℕ} {a b : List ℕ}
    (ha : CycleValid es n a) (hb : CycleValid es m b)
    (hs : a.toFinset = b.toFinset) :
    Set.range (R.cycleCopy ha) = Set.range (R.cycleCopy hb) := by
  apply range_eq_of_code_support_eq R.labels (codeAt a) (codeAt b)
    (R.cycleCopy ha) (R.cycleCopy hb) (fun _ => rfl) (fun _ => rfl)
  change cycleCodeSupport n a = cycleCodeSupport m b
  rw [cycleCodeSupport_eq_toFinset ha.1,cycleCodeSupport_eq_toFinset hb.1]
  exact hs

end OddContact
end

section
namespace OddContact
open SimpleGraph Function
inductive RejectionWitness where
  | degreeFour (center : ℕ) (neighbors : List ℕ)
  | shortCycle (cycle : List ℕ)
  | oddCycle (cycle : List ℕ)
  | cycle16 (cycle : List ℕ)
  | cycle32 (cycle : List ℕ)
  deriving DecidableEq, Repr
def WitnessValid (es : List (ℕ × ℕ)) : RejectionWitness → Prop
  | .degreeFour center neighbors => DegreeFourValid es center neighbors
  | .shortCycle c => CycleValid es (c.length-3) c ∧ c.length < 12
  | .oddCycle c => CycleValid es (c.length-3) c ∧ Odd c.length
  | .cycle16 c => CycleValid es 13 c
  | .cycle32 c => CycleValid es 29 c
instance (es : List (ℕ × ℕ)) (w : RejectionWitness) : Decidable (WitnessValid es w) := by
  cases w <;> unfold WitnessValid <;> infer_instance
structure AvoidsBadWitnesses {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop where
  degree : ∀ v, G.degree v ≤ 3
  girth : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length
  bipartite : G.IsBipartite
  no16 : ¬ cycleGraph 16 ⊑ G
  no32 : ¬ cycleGraph 32 ⊑ G
theorem false_of_valid_witness {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    (avoid : AvoidsBadWitnesses G) {w : RejectionWitness} (h : WitnessValid es w) : False := by
  cases w with
  | degreeFour center neighbors =>
    exact false_of_degree_four F hF hadj h avoid.degree
  | shortCycle c =>
    have hL := h.1.1
    have hshort : c.length < 12 := h.2
    exact false_of_short_cycle F hF hadj h.1 (by omega) avoid.girth
  | oddCycle c =>
    have hL := h.1.1
    exact false_of_odd_cycle F hF hadj h.1 (by simpa only [← hL] using h.2) avoid.bipartite
  | cycle16 c => exact avoid.no16 (contains16_of_valid F hF hadj h)
  | cycle32 c => exact avoid.no32 (contains32_of_valid F hF hadj h)
def decodeDigit (c : Char) : Option ℕ :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n-48)
  else if 65 ≤ n ∧ n ≤ 90 then some (n-65+10)
  else if 97 ≤ n ∧ n ≤ 122 then some (n-97+36)
  else if n=45 then some 62
  else if n=95 then some 63
  else none
def readDigit : List Char → Option (ℕ × List Char)
  | [] => none
  | c::cs => do
      let n ← decodeDigit c
      pure (n,cs)
def readDigits : ℕ → List Char → Option (List ℕ × List Char)
  | 0, cs => some ([],cs)
  | n+1, cs => do
      let (v,tail) ← readDigit cs
      let (vs,rest) ← readDigits n tail
      pure (v::vs,rest)
def parseWitness : List Char → Option (RejectionWitness × List Char)
  | [] => none
  | tag::input =>
    if tag='D' then do
      let (v,tail) ← readDigit input
      let (neighbors,rest) ← readDigits 4 tail
      pure (.degreeFour v neighbors,rest)
    else if tag='S' ∨ tag='O' ∨ tag='C' then do
      let (n,tail) ← readDigit input
      let (c,rest) ← readDigits n tail
      if tag='S' then pure (.shortCycle c,rest)
      else if tag='O' then pure (.oddCycle c,rest)
      else if n=16 then pure (.cycle16 c,rest)
      else if n=32 then pure (.cycle32 c,rest)
      else none
    else none
def checkWitness (es : List (ℕ × ℕ)) (input : List Char) : Option (List Char) := do
  let (w,rest) ← parseWitness input
  if WitnessValid es w then pure rest else none
theorem valid_of_checked_parsed {es : List (ℕ × ℕ)} {input rest : List Char}
    {w : RejectionWitness} (hp : parseWitness input = some (w,rest))
    (hc : checkWitness es input = some rest) : WitnessValid es w := by
  by_contra hn
  simp [checkWitness,hp,hn] at hc
theorem checked_witness_exists {es : List (ℕ × ℕ)} {input rest : List Char}
    (hc : checkWitness es input = some rest) :
    ∃ w, parseWitness input = some (w,rest) ∧ WitnessValid es w := by
  cases hp : parseWitness input with
  | none => simp [checkWitness,hp] at hc
  | some pair =>
    rcases pair with ⟨w,tail⟩
    by_cases hv : WitnessValid es w
    · have he : tail=rest := by simpa [checkWitness,hp,hv] using hc
      subst tail
      exact ⟨w,rfl,hv⟩
    · simp [checkWitness,hp,hv] at hc
theorem false_of_checked_witness {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    (avoid : AvoidsBadWitnesses G) {input rest : List Char}
    (hc : checkWitness es input = some rest) : False := by
  obtain ⟨w,_,hw⟩ := checked_witness_exists hc
  exact false_of_valid_witness F hF hadj avoid hw
end OddContact
end

section
namespace OddContact
open SimpleGraph
structure NextTarget where
  vertexCount : ℕ
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr
def parseNext (targets : List NextTarget) :
    List Char → Option (ℕ × List ℕ × List Char)
  | [] => none
  | tag::input =>
    if tag='N' then do
      let (index,tail) ← readDigit input
      let target ← targets[index]?
      let (codes,rest) ← readDigits target.vertexCount tail
      pure (index,codes,rest)
    else none
def checkNext (targets : List NextTarget) (es : List (ℕ × ℕ))
    (input : List Char) : Option (ℕ × List Char) := do
  let (index,codes,rest) ← parseNext targets input
  let target ← targets[index]?
  if NextMapValid es target.vertexCount target.edges codes then
    pure (index,rest) else none
theorem next_valid_of_checked_parsed {targets : List NextTarget}
    {es : List (ℕ × ℕ)} {input rest : List Char} {index : ℕ}
    {target : NextTarget} {codes : List ℕ}
    (hp : parseNext targets input = some (index,codes,rest))
    (ht : targets[index]? = some target)
    (hc : checkNext targets es input = some (index,rest)) :
    NextMapValid es target.vertexCount target.edges codes := by
  by_contra hn
  simp [checkNext,hp,ht,hn] at hc
theorem checked_next_exists {targets : List NextTarget} {es : List (ℕ × ℕ)}
    {input rest : List Char} {index : ℕ}
    (hc : checkNext targets es input = some (index,rest)) :
    ∃ target codes,
      targets[index]? = some target ∧
      parseNext targets input = some (index,codes,rest) ∧
      NextMapValid es target.vertexCount target.edges codes := by
  cases hp : parseNext targets input with
  | none => simp [checkNext,hp] at hc
  | some triple =>
    rcases triple with ⟨next,codes,tail⟩
    cases ht : targets[next]? with
    | none => simp [checkNext,hp,ht] at hc
    | some target =>
      by_cases hv : NextMapValid es target.vertexCount target.edges codes
      · have he : (next,tail)=(index,rest) := by simpa [checkNext,hp,ht,hv] using hc
        have hi : next=index := congrArg Prod.fst he
        have hr : tail=rest := congrArg Prod.snd he
        subst next
        subst tail
        exact ⟨target,codes,ht,rfl,hv⟩
      · simp [checkNext,hp,ht,hv] at hc
theorem target_copy_of_checked_next {V : Type*} {G : SimpleGraph V}
    {targets : List NextTarget} {es : List (ℕ × ℕ)}
    (F : ℕ → V) (hF : Set.InjOn F (Vertices es))
    (hadj : ∀ u v, (u,v) ∈ es → G.Adj (F u) (F v))
    {input rest : List Char} {index : ℕ} {target : NextTarget}
    (ht : targets[index]? = some target)
    (hc : checkNext targets es input = some (index,rest)) :
    Nonempty ((natEdgeGraph target.vertexCount target.edges).Copy G) := by
  obtain ⟨t,codes,hT,_,hv⟩ := checked_next_exists hc
  have he : t=target := Option.some.inj (hT.symm.trans ht)
  subst t
  exact ⟨nextPatchCopy F hF hadj hv⟩
end OddContact
end

section
namespace OddContact
open SimpleGraph Function

def KnownCodeSupport (known : List (List ℕ)) (labels : Fin 12 → ℕ) : Prop :=
  ∃ (index : ℕ) (c : List ℕ), known[index]? = some c ∧ Finset.univ.image labels = c.toFinset

theorem KnownCodeSupport.exists_mem {known : List (List ℕ)} {labels : Fin 12 → ℕ}
    (h : KnownCodeSupport known labels) :
    ∃ c ∈ known, Finset.univ.image labels = c.toFinset := by
  obtain ⟨index,c,hc,hs⟩ := h
  exact ⟨c,List.mem_of_getElem? hc,hs⟩

def parseSameSupport : List Char → Option (ℕ × List Char)
  | [] => none
  | tag::input => if tag = 'K' then readDigit input else none

def checkSameSupport (known : List (List ℕ)) (labels : Fin 12 → ℕ)
    (input : List Char) : Option (List Char) := do
  let (index,rest) ← parseSameSupport input
  let c ← known[index]?
  if Finset.univ.image labels = c.toFinset then pure rest else none

theorem knownCodeSupport_of_checked {known : List (List ℕ)} {labels : Fin 12 → ℕ}
    {input rest : List Char} (hc : checkSameSupport known labels input = some rest) :
    KnownCodeSupport known labels := by
  cases hp : parseSameSupport input with
  | none => simp [checkSameSupport,hp] at hc
  | some pair =>
    rcases pair with ⟨index,tail⟩
    cases ht : known[index]? with
    | none => simp [checkSameSupport,hp,ht] at hc
    | some c =>
      by_cases hv : Finset.univ.image labels = c.toFinset
      · exact ⟨index,c,ht,hv⟩
      · simp [checkSameSupport,hp,ht,hv] at hc

def LeafEvidence (es : List (ℕ × ℕ)) (targets : List NextTarget)
    (sameSupport : Prop := False) : Prop :=
  sameSupport ∨ (∃ w : RejectionWitness, WitnessValid es w) ∨
    ∃ (index : ℕ) (target : NextTarget) (codes : List ℕ),
      targets[index]? = some target ∧ NextMapValid es target.vertexCount target.edges codes

def checkLeaf (targets : List NextTarget) (es : List (ℕ × ℕ))
    (known : List (List ℕ)) (labels : Fin 12 → ℕ) (input : List Char) : Option (List Char) :=
  match checkSameSupport known labels input with
  | some rest => some rest
  | none => match checkWitness es input with
    | some rest => some rest
    | none => match checkNext targets es input with
      | none => none
      | some (_,rest) => some rest

theorem leafEvidence_of_checked {targets : List NextTarget} {es : List (ℕ × ℕ)}
    {known : List (List ℕ)} {labels : Fin 12 → ℕ} {input rest : List Char}
    (h : checkLeaf targets es known labels input = some rest) :
    LeafEvidence es targets (KnownCodeSupport known labels) := by
  cases hs : checkSameSupport known labels input with
  | some tail => exact Or.inl (knownCodeSupport_of_checked hs)
  | none =>
    cases hw : checkWitness es input with
    | some tail =>
      obtain ⟨w,_,hv⟩ := checked_witness_exists hw
      exact Or.inr (Or.inl ⟨w,hv⟩)
    | none =>
      cases hn : checkNext targets es input with
      | none => simp [checkLeaf,hs,hw,hn] at h
      | some pair =>
        rcases pair with ⟨index,tail⟩
        obtain ⟨target,codes,ht,_,hv⟩ := checked_next_exists hn
        exact Or.inr (Or.inr ⟨index,target,codes,ht,hv⟩)

theorem next_of_leafEvidence {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)} {targets : List NextTarget}
    {sameSupport : Prop} (R : EdgeRealization es G) (avoid : AvoidsBadWitnesses G)
    (hsame : sameSupport → False) (h : LeafEvidence es targets sameSupport) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]? = some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  rcases h with hs | ⟨w,hw⟩ | ⟨index,target,codes,ht,hv⟩
  · exact False.elim (hsame hs)
  · exact False.elim (false_of_valid_witness R.labels R.injective R.adjacent avoid hw)
  · exact ⟨index,target,ht,⟨nextPatchCopy R.labels R.injective R.adjacent hv⟩⟩

def ClosesTargets {V : Type*} (G : SimpleGraph V) (targets : List NextTarget) : Prop :=
  ∀ (index : ℕ) (target : NextTarget), targets[index]? = some target →
    ¬(natEdgeGraph target.vertexCount target.edges) ⊑ G

theorem false_of_leafEvidence {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {es : List (ℕ × ℕ)} {targets : List NextTarget}
    {sameSupport : Prop} (R : EdgeRealization es G) (avoid : AvoidsBadWitnesses G)
    (hsame : sameSupport → False) (hnext : ClosesTargets G targets)
    (h : LeafEvidence es targets sameSupport) : False := by
  obtain ⟨index,target,ht,hcopy⟩ := next_of_leafEvidence R avoid hsame h
  exact hnext index target ht hcopy

end OddContact
end

section
namespace OldOrFresh
open SimpleGraph OddContact

theorem no_copy_of_old_and_fresh_closed {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (root p q : Fin n)
    (hp : (natEdgeGraph n es).Adj root p) (hq : (natEdgeGraph n es).Adj root q) (hpq : p ≠ q)
    (hold : ∀ c : Fin n, c ≠ root → c ≠ p → c ≠ q →
      ¬Nonempty ((natEdgeGraph n (es++[(root.val,c.val)])).Copy G))
    (hfresh : ¬Nonempty ((natEdgeGraph (n+1) (es++[(root.val,n)])).Copy G)) :
    ¬Nonempty ((natEdgeGraph n es).Copy G) := by
  rintro ⟨f⟩
  rcases old_or_fresh_extension hdeg es hb f root p q hp hq hpq with ⟨c,hc,hcp,hcq,hcopy⟩ | hcopy
  · exact hold c hc hcp hcq hcopy
  · exact hfresh hcopy

def NoTargetCopy {V : Type*} (G : SimpleGraph V) (t : NextTarget) : Prop :=
  ¬Nonempty ((natEdgeGraph t.vertexCount t.edges).Copy G)

theorem no_copy_of_target_transition {V : Type*} {G : SimpleGraph V}
    (source : NextTarget) (targets : List NextTarget)
    (transition : ∀ _f : (natEdgeGraph source.vertexCount source.edges).Copy G,
      ∃ (index : ℕ) (target : NextTarget), targets[index]? = some target ∧
        Nonempty ((natEdgeGraph target.vertexCount target.edges).Copy G))
    (closed : ∀ (index : ℕ) (target : NextTarget), targets[index]? = some target → NoTargetCopy G target) :
    NoTargetCopy G source := by
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := transition f
  exact closed index target ht hcopy

theorem no_copies_of_ranked_transitions {ι V : Type*} {G : SimpleGraph V}
    (models : ι → NextTarget) (rank : ι → ℕ)
    (step : ∀ i, ∀ _f : (natEdgeGraph (models i).vertexCount (models i).edges).Copy G,
      ∃ j, rank j < rank i ∧ Nonempty ((natEdgeGraph (models j).vertexCount (models j).edges).Copy G)) :
    ∀ i, NoTargetCopy G (models i) := by
  have h : ∀ r, ∀ i, rank i = r → NoTargetCopy G (models i) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hi hf
      obtain ⟨f⟩ := hf
      obtain ⟨j,hj,hcopy⟩ := step i f
      exact ih (rank j) (by omega) j rfl hcopy
  exact fun i => h (rank i) i rfl

end OldOrFresh
end

section
namespace MissingSeedClosure
open SimpleGraph Function OddContact OldOrFresh

structure Context {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  avoid : AvoidsBadWitnesses G
  matching : ThetaThreeMatching.HasMate G
  degree : ∀ v, G.degree v = 3
  transitive : ∀ x y, ∃ g : G ≃g G, g x = y
  missing : ¬∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
    ∃ C : (cycleGraph 12).Copy G, C 0 = u ∧ C 1 = v ∧ C 2 = w

def ClosedList {V : Type*} (G : SimpleGraph V) (L : List NextTarget) : Prop :=
  ∀ target ∈ L, NoTargetCopy G target

theorem closedList_nil {V : Type*} {G : SimpleGraph V} : ClosedList G [] := by
  intro target ht
  cases ht

theorem closedList_cons {V : Type*} {G : SimpleGraph V} {t : NextTarget} {L : List NextTarget}
    (ht : NoTargetCopy G t) (hL : ClosedList G L) : ClosedList G (t::L) := by
  intro target hm
  rcases List.mem_cons.mp hm with he | he
  · subst target
    exact ht
  · exact hL target he

theorem close_from_next_suffix {V : Type*} {G : SimpleGraph V}
    (source : NextTarget) (L : List NextTarget)
    (next : ∀ _f : (OddContact.natEdgeGraph source.vertexCount source.edges).Copy G,
      ∃ (index : ℕ) (target : NextTarget), L[index]? = some target ∧
        (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G)
    (closed : ClosedList G L) : NoTargetCopy G source := by
  rintro ⟨f⟩
  obtain ⟨index,target,ht,hcopy⟩ := next f
  exact closed target (List.mem_of_getElem? ht) hcopy

def RawClosed {V : Type*} (G : SimpleGraph V) (models : List (ℕ × List (ℕ × ℕ))) : Prop :=
  ∀ m ∈ models, ¬Nonempty ((OddContact.natEdgeGraph m.1 m.2).Copy G)

theorem rawClosed_map_iff {V : Type*} (G : SimpleGraph V) (models : List NextTarget) :
    RawClosed G (models.map (fun t => (t.vertexCount,t.edges))) ↔ ClosedList G models := by
  constructor
  · intro h t ht
    exact h (t.vertexCount,t.edges) (List.mem_map.mpr ⟨t,ht,rfl⟩)
  · intro h m hm
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact h t ht

end MissingSeedClosure
end

section
namespace MissingSeedClosure
open SimpleGraph

theorem context_of_counterexample {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hbip : G.IsBipartite)
    (h4 : ¬cycleGraph 4 ⊑ G) (h6 : ¬cycleGraph 6 ⊑ G)
    (h8 : ¬cycleGraph 8 ⊑ G) (h10 : ¬cycleGraph 10 ⊑ G)
    (h16 : ¬cycleGraph 16 ⊑ G) (h32 : ¬cycleGraph 32 ⊑ G)
    (htriple : ∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e)
    (hmissing : ¬∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ c : (cycleGraph 12).Copy G, c 0 = u ∧ c 1 = v ∧ c 2 = w) : Context G := by
  have hmin := ThetaTripleMissing.cycle_length_ge_twelve hbip h4 h6 h8 h10
  have htheta : DodecagonTheta.CleanTheta G 5 := by
    rcases ThetaTripleMissing.triple_missing_data G hdeg hvt hbip h4 h6 h8 h10
        htriple hmissing with h | h
    · exact h
    · exact False.elim (h32 h)
  exact {
    avoid := {
      degree := fun v => (hdeg v).le
      girth := hmin
      bipartite := hbip
      no16 := h16
      no32 := h32 }
    matching := ThetaFiveMissingMatching.hasMate_of_theta_five_missing
      G hdeg hvt hmin hmissing htheta
    degree := hdeg
    transitive := hvt
    missing := hmissing }

end MissingSeedClosure
end

section
namespace OddContact

def leafDigitChar (digit : ℕ) : Char :=
  Char.ofNat (if digit<10 then 48+digit else
    if digit<36 then 55+digit else
    if digit<62 then 61+digit else
    if digit=62 then 45 else 95)

def leafChars : ℕ → ℕ → List Char
  | 0,_ => []
  | count+1,code => leafDigitChar (code%64) :: leafChars count (code/64)

end OddContact
end

section
namespace OddContact
open SimpleGraph Function
open Fin.NatCast
def overlapLength (k : Fin 3) : ℕ := ![1,3,5] k
abbrev OverlapPattern := Option (Fin 12 × Fin 12 × Bool × Fin 3)
def OverlapRel (p : OverlapPattern) (i j : Fin 12) : Prop :=
  match p with
  | none => False
  | some (t,s,flip,k) =>
      (i-t).val ≤ overlapLength k ∧ j = DodecagonTheta.reindex s flip (i-t)
instance (p : OverlapPattern) (i j : Fin 12) : Decidable (OverlapRel p i j) := by
  unfold OverlapRel
  split <;> infer_instance
theorem overlapPattern_card : Fintype.card OverlapPattern = 865 := by
  simp [OverlapPattern]
private theorem alignment_step {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (A B : (cycleGraph 12).Copy G) (i : Fin 12)
    (h0 : A i = B i) (h1 : A (i+1) = B (i+1))
    (h2 : A (i+2) ∈ Set.range B) : A (i+2) = B (i+2) := by
  obtain ⟨j,hj⟩ := h2
  have hadj : (cycleGraph 12).Adj (i+1) j :=
    (ThetaSixNoFourth.copy_adj_iff hmin B _ _).mp (by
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
private theorem alignment_prefix {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (A B : (cycleGraph 12).Copy G) (l : Fin 7)
    (h0 : A 0=B 0) (h1 : A 1=B 1)
    (hm : ∀ i : Fin 12, i.val≤l.val → A i∈Set.range B) :
    ∀ i : Fin 12, i.val≤l.val → A i=B i := by
  have h2 (h : 2≤l.val) : A 2=B 2 :=
    alignment_step hmin A B 0 h0 h1 (hm 2 (by simpa using h))
  have h3 (h : 3≤l.val) : A 3=B 3 :=
    alignment_step hmin A B 1 h1 (h2 (by omega)) (hm 3 (by simpa using h))
  have h4 (h : 4≤l.val) : A 4=B 4 :=
    alignment_step hmin A B 2 (h2 (by omega)) (h3 (by omega)) (hm 4 (by simpa using h))
  have h5 (h : 5≤l.val) : A 5=B 5 :=
    alignment_step hmin A B 3 (h3 (by omega)) (h4 (by omega)) (hm 5 (by simpa using h))
  have h6 (h : 6≤l.val) : A 6=B 6 :=
    alignment_step hmin A B 4 (h4 (by omega)) (h5 (by omega)) (hm 6 (by simpa using h))
  intro i hi
  fin_cases i
  · exact h0
  · exact h1
  · exact h2 hi
  · exact h3 hi
  · exact h4 hi
  · exact h5 hi
  · exact h6 hi
  · change (7 : ℕ)≤l.val at hi
    have hlt := l.isLt
    omega
  · change (8 : ℕ)≤l.val at hi
    have hlt := l.isLt
    omega
  · change (9 : ℕ)≤l.val at hi
    have hlt := l.isLt
    omega
  · change (10 : ℕ)≤l.val at hi
    have hlt := l.isLt
    omega
  · change (11 : ℕ)≤l.val at hi
    have hlt := l.isLt
    omega
private theorem align_membership_interval {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (E A : (cycleGraph 12).Copy G) (t : Fin 12) (l : Fin 7) (hl : 1≤l.val)
    (hpat : ∀ i : Fin 12, E i∈Set.range A ↔ (i-t).val≤l.val) :
    ∃ s : Fin 12, ∃ flip : Bool, ∀ i : Fin 12, i.val≤l.val →
      E (t+i) = A (DodecagonTheta.reindex s flip i) := by
  have hzero : E t∈Set.range A := (hpat t).mpr (by simp)
  have hone : E (t+1)∈Set.range A := (hpat (t+1)).mpr (by simpa using hl)
  obtain ⟨s,hs⟩ := hzero
  obtain ⟨j,hj⟩ := hone
  have hadj : (cycleGraph 12).Adj s j :=
    (ThetaSixNoFourth.copy_adj_iff hmin A s j).mp (by
      rw [hs,hj]
      exact E.toHom.map_rel' (DodecagonTheta.step_adj t))
  have hchoose : ∀ s j : Fin 12, (cycleGraph 12).Adj s j → ∃ flip : Bool,
      DodecagonTheta.reindex s flip 0=s ∧ DodecagonTheta.reindex s flip 1=j := by decide
  obtain ⟨flip,hb0,hb1⟩ := hchoose s j hadj
  let F := DodecagonTheta.reparam E t false
  let B := DodecagonTheta.reparam A s flip
  have h0 : F 0=B 0 := by
    change E (t+0)=A (DodecagonTheta.reindex s flip 0)
    rw [add_zero,hb0,hs]
  have h1 : F 1=B 1 := by
    change E (t+1)=A (DodecagonTheta.reindex s flip 1)
    rw [hb1,hj]
  have hm : ∀ i : Fin 12, i.val≤l.val → F i∈Set.range B := by
    intro i hi
    rw [show Set.range B=Set.range A from DodecagonTheta.range_reparam A s flip]
    change E (t+i)∈Set.range A
    apply (hpat (t+i)).mpr
    simpa using hi
  refine ⟨s,flip,?_⟩
  exact alignment_prefix hmin F B l h0 h1 hm
theorem oriented_overlap_exists {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (hm : ThetaThreeMatching.HasMate G)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (E A : (cycleGraph 12).Copy G) (hne : Set.range E≠Set.range A) :
    ∃ p : OverlapPattern, ∀ i j : Fin 12, E i=A j ↔ OverlapRel p i j := by
  classical
  by_cases hmeet : ∃ i, E i∈Set.range A
  · obtain ⟨t,l,hl,hpat⟩ :=
      CubicDodecagonIntersection.intersection_interval hdeg hmin E A hne hmeet
    obtain ⟨C,D,_,_,hmem,_⟩ := DodecagonTheta.align_interval hmin E A t l hl hpat
    have hodd := ThetaThreeGeometry.aligned_overlap_odd hm hvt hmin C D l hl hmem
    have htypes : ∀ l : Fin 7, (l.val=1 ∨ l.val=3 ∨ l.val=5) →
        ∃ k : Fin 3, overlapLength k=l.val := by decide
    obtain ⟨k,hk⟩ := htypes l hodd
    obtain ⟨s,flip,halign⟩ := align_membership_interval hmin E A t l hl hpat
    refine ⟨some (t,s,flip,k),?_⟩
    intro i j
    change E i=A j ↔ (i-t).val≤overlapLength k ∧
      j=DodecagonTheta.reindex s flip (i-t)
    have hcancel : t+(i-t)=i := by abel
    constructor
    · intro he
      have hi := (hpat i).mp ⟨j,he.symm⟩
      refine ⟨by simpa only [hk] using hi,?_⟩
      have ha := halign (i-t) hi
      rw [hcancel] at ha
      exact A.injective (he.symm.trans ha)
    · rintro ⟨hi,rfl⟩
      have ha := halign (i-t) (by simpa only [hk] using hi)
      simpa only [hcancel] using ha
  · refine ⟨none,?_⟩
    intro i j
    change E i=A j ↔ False
    constructor
    · intro he; exact hmeet ⟨i,j,he.symm⟩
    · exact False.elim
theorem exactContacts_overlapPattern {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (hm : ThetaThreeMatching.HasMate G)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (A : (cycleGraph 12).Copy H)
    (hne : Set.range E≠Set.range (f.comp A)) :
    ∃ p : OverlapPattern, ∀ i j, contact i=some (A j) ↔ OverlapRel p i j := by
  obtain ⟨p,hp⟩ := oriented_overlap_exists hdeg hmin hm hvt E (f.comp A) hne
  refine ⟨p,?_⟩
  intro i j
  exact (hc i (A j)).trans (hp i j)
end OddContact
end

section
namespace OddContact
open SimpleGraph Function ThetaThreeMatching
open Fin.NatCast

theorem mate_forward_phase {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (A : (cycleGraph 12).Copy G) (mu : Fin 2)
    (hzero : mate hm (A 0)=A 1 ↔ mu.val=0) :
    ∀ i : Fin 12, mate hm (A i)=A (i+1) ↔ i.val%2=mu.val := by
  have hnat : ∀ n (hn : n<12),
      mate hm (A ⟨n,hn⟩)=A (⟨n,hn⟩+1) ↔ n%2=mu.val := by
    intro n
    induction n with
    | zero =>
      intro hn
      constructor
      · intro h
        exact (hzero.mp h).symm
      · intro h
        exact hzero.mpr h.symm
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      have hadd : (⟨n,by omega⟩ : Fin 12)+1=⟨n+1,hn⟩ := by
        apply Fin.ext
        change (n+1)%12=n+1
        exact Nat.mod_eq_of_lt hn
      have hstep := mate_forward_iff hm hvt hmin A (⟨n,by omega⟩ : Fin 12)
      rw [hadd] at hprev hstep
      have htoggle : (n+1)%2=mu.val ↔ ¬n%2=mu.val := by
        have := mu.isLt
        have := Nat.mod_lt n (by decide : 0<2)
        omega
      exact hstep.trans ((not_congr hprev).trans htoggle.symm)
  intro i
  exact hnat i.val i.isLt

def patternMatePhase (mu : Fin 2) : OverlapPattern → Bool
  | none => true
  | some (t,s,flip,_) =>
      decide (t.val%2=0 ∧
        (if flip then (s-1).val%2=mu.val else s.val%2=mu.val))

theorem patternMatePhase_required {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (E A : (cycleGraph 12).Copy G) (mu : Fin 2)
    (hE : mate hm (E 0)=E 1)
    (hA : ∀ i : Fin 12, mate hm (A i)=A (i+1) ↔ i.val%2=mu.val)
    (p : OverlapPattern) (hp : ∀ i j, E i=A j ↔ OverlapRel p i j) :
    patternMatePhase mu p=true := by
  cases p with
  | none => rfl
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    have hstart : E t=A s := (hp t s).mpr (by
      change (t-t).val≤overlapLength k ∧ s=DodecagonTheta.reindex s flip (t-t)
      simp [DodecagonTheta.reindex])
    have hnext : E (t+1)=A (DodecagonTheta.reindex s flip 1) := (hp (t+1) _).mpr (by
      have hh : t+1-t=1 := by abel
      change (t+1-t).val≤overlapLength k ∧
        DodecagonTheta.reindex s flip 1=DodecagonTheta.reindex s flip (t+1-t)
      rw [hh]
      exact ⟨(by decide : ∀ k : Fin 3, 1≤overlapLength k) k,rfl⟩)
    have hpred : E (t+11) ∉ Set.range A := by
      rintro ⟨j,hj⟩
      have hi := (hp (t+11) j).mp hj.symm
      change (t+11-t).val≤overlapLength k ∧ _ at hi
      have hh : t+11-t=11 := by abel
      rw [hh] at hi
      have hk := (by decide : ∀ k : Fin 3, overlapLength k≤5) k
      have : 11≤overlapLength k := hi.1
      omega
    have hfirstMate : mate hm (E t)=E (t+1) := by
      rcases mate_on_cycle hm hmin E t with h | h
      · exact h
      · have hmem := mate_mem hm A (show E t∈Set.range A from ⟨s,hstart.symm⟩)
        rw [h] at hmem
        exact False.elim (hpred hmem)
    have hphaseE := mate_forward_phase hm hvt hmin E (0 : Fin 2)
      (show mate hm (E 0)=E 1 ↔ (0 : Fin 2).val=0 from ⟨fun _ => rfl,fun _ => hE⟩)
    have ht : t.val%2=0 := (hphaseE t).mp hfirstMate
    have hmateA : mate hm (A s)=A (DodecagonTheta.reindex s flip 1) := by
      rw [←hstart]
      exact hfirstMate.trans hnext
    cases flip
    · change decide (t.val%2=0 ∧ s.val%2=mu.val)=true
      apply decide_eq_true
      refine ⟨ht,(hA s).mp ?_⟩
      simpa only [DodecagonTheta.reindex,Bool.false_eq_true,↓reduceIte] using hmateA
    · have hnot : ¬mate hm (A s)=A (s+1) := by
        intro hforward
        have heq := A.injective (hforward.symm.trans hmateA)
        have hbad : ∀ s : Fin 12, s+1≠s-1 := by decide
        exact hbad s heq
      have hne : s.val%2≠mu.val := (not_congr (hA s)).mp hnot
      have hs := (by decide : ∀ s : Fin 12, ∀ mu : Fin 2,
        s.val%2≠mu.val → (s-1).val%2=mu.val) s mu hne
      change decide (t.val%2=0 ∧ (s-1).val%2=mu.val)=true
      exact decide_eq_true ⟨ht,hs⟩

end OddContact
end

section
namespace OddContact
open Function SimpleGraph
open Fin.NatCast
section Partial
variable {U : Type*} [DecidableEq U]
def Recorded (S : Finset U) (m : Fin 12 → Option U) : Prop :=
  ∀ i u, m i=some u → u∈S
def Fits (contact : Fin 12 → Option U) (S : Finset U) (m : Fin 12 → Option U) : Prop :=
  Recorded S m ∧ ∀ i u, u∈S → (contact i=some u ↔ m i=some u)
def CompatibleAt (S : Finset U) (m : Fin 12 → Option U)
    (T : Finset U) (n : Fin 12 → Option U) (i : Fin 12) : Prop :=
    (match m i,n i with | some u,some v => u=v | _,_ => True) ∧
    (match m i with | some u => u∈T → n i=some u | none => True) ∧
    (match n i with | some u => u∈S → m i=some u | none => True)
def Compatible (S : Finset U) (m : Fin 12 → Option U)
    (T : Finset U) (n : Fin 12 → Option U) : Prop :=
  ∀ i, CompatibleAt S m T n i
instance [Fintype U] (S : Finset U) (m : Fin 12 → Option U) : Decidable (Recorded S m) := by
  unfold Recorded
  infer_instance
instance [Fintype U] (contact : Fin 12 → Option U) (S : Finset U)
    (m : Fin 12 → Option U) : Decidable (Fits contact S m) := by
  unfold Fits
  infer_instance
instance (S : Finset U) (m : Fin 12 → Option U)
    (T : Finset U) (n : Fin 12 → Option U) (i : Fin 12) : Decidable (CompatibleAt S m T n i) := by
  unfold CompatibleAt
  cases m i <;> cases n i <;> infer_instance
instance (S : Finset U) (m : Fin 12 → Option U)
    (T : Finset U) (n : Fin 12 → Option U) : Decidable (Compatible S m T n) := by
  unfold Compatible
  infer_instance
omit [DecidableEq U] in
theorem Fits.forced {contact : Fin 12 → Option U} {S : Finset U}
    {m : Fin 12 → Option U} (h : Fits contact S m) {i : Fin 12} {u : U}
    (hm : m i=some u) : contact i=some u :=
  (h.2 i u (h.1 i u hm)).mpr hm
omit [DecidableEq U] in
theorem compatible_of_fits {contact : Fin 12 → Option U} {S T : Finset U}
    {m n : Fin 12 → Option U} (hm : Fits contact S m) (hn : Fits contact T n) :
    Compatible S m T n := by
  intro i
  refine ⟨?_,?_,?_⟩
  · cases hi : m i with
    | none => trivial
    | some u =>
      cases hj : n i with
      | none => trivial
      | some v => exact Option.some.inj ((hm.forced hi).symm.trans (hn.forced hj))
  · cases hi : m i with
    | none => trivial
    | some u =>
      intro hu
      exact (hn.2 i u hu).mp (hm.forced hi)
  · cases hi : n i with
    | none => trivial
    | some u =>
      intro hu
      exact (hm.2 i u hu).mp (hn.forced hi)
def mergeAssignment (m n : Fin 12 → Option U) (i : Fin 12) : Option U :=
  match m i with
  | none => n i
  | some u => some u
theorem merge_fits {contact : Fin 12 → Option U} {S T : Finset U}
    {m n : Fin 12 → Option U} (hm : Fits contact S m) (hn : Fits contact T n) :
    Fits contact (S∪T) (mergeAssignment m n) := by
  constructor
  · intro i u hu
    cases hi : m i with
    | none =>
      have hn' : n i=some u := by simpa [mergeAssignment,hi] using hu
      exact Finset.mem_union.mpr (Or.inr (hn.1 i u hn'))
    | some v =>
      have he : v=u := by simpa [mergeAssignment,hi] using hu
      subst u
      exact Finset.mem_union.mpr (Or.inl (hm.1 i v hi))
  · intro i u hu
    constructor
    · intro hc
      by_cases hs : u∈S
      · have hi := (hm.2 i u hs).mp hc
        simp [mergeAssignment,hi]
      · have ht : u∈T := (Finset.mem_union.mp hu).resolve_left hs
        have hni := (hn.2 i u ht).mp hc
        cases hi : m i with
        | none => simp [mergeAssignment,hi,hni]
        | some v =>
          have hv : v=u := Option.some.inj ((hm.forced hi).symm.trans hc)
          subst v
          simp [mergeAssignment,hi]
    · intro hmerge
      cases hi : m i with
      | none =>
        have hni : n i=some u := by simpa [mergeAssignment,hi] using hmerge
        exact hn.forced hni
      | some v =>
        have hv : v=u := by simpa [mergeAssignment,hi] using hmerge
        subst v
        exact hm.forced hi
omit [DecidableEq U] in
theorem fits_univ_eq [Fintype U] {contact m : Fin 12 → Option U}
    (hm : Fits contact Finset.univ m) : contact=m := by
  funext i
  cases hc : contact i with
  | none =>
    cases hi : m i with
    | none => rfl
    | some u =>
      have hs := hm.forced hi
      rw [hc] at hs
      cases hs
  | some u =>
    have hs := (hm.2 i u (Finset.mem_univ u)).mp hc
    exact hs.symm
def OldInjective (contact : Fin 12 → Option U) : Prop :=
  ∀ i j u, contact i=some u → contact j=some u → i=j
omit [DecidableEq U] in
theorem exactContacts_oldInjective {V : Type*} {f : U → V} {E : Fin 12 → V}
    {contact : Fin 12 → Option U} (hE : Injective E) (hc : ExactContacts f E contact) :
    OldInjective contact := by
  intro i j u hi hj
  apply hE
  exact ((hc i u).mp hi).trans ((hc j u).mp hj).symm
def assignmentSupport [Fintype U] (m : Fin 12 → Option U) : Finset U :=
  Finset.univ.filter (fun u => ∃ i, m i=some u)
theorem fits_of_extends [Fintype U] {contact m : Fin 12 → Option U}
    (hinj : OldInjective contact)
    (hext : ∀ i u, m i=some u → contact i=some u) :
    Fits contact (assignmentSupport m) m := by
  constructor
  · intro i u hi
    simp only [assignmentSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i,hi⟩
  · intro i u hu
    simp only [assignmentSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    constructor
    · intro hi
      obtain ⟨j,hj⟩ := hu
      have hij := hinj i j u hi (hext j u hj)
      simpa only [hij] using hj
    · exact hext i u
end Partial
section Intervals
variable {U : Type*} [DecidableEq U]
def patternAssignment (A : Fin 12 → U) (p : OverlapPattern) (i : Fin 12) : Option U :=
  match p with
  | none => none
  | some (t,s,flip,k) =>
      if (i-t).val≤overlapLength k then
        some (A (DodecagonTheta.reindex s flip (i-t))) else none
def cycleSupport (A : Fin 12 → U) : Finset U := Finset.univ.image A
omit [DecidableEq U] in
theorem patternAssignment_eq_some_iff {A : Fin 12 → U} (hA : Injective A)
    (p : OverlapPattern) (i j : Fin 12) :
    patternAssignment A p i=some (A j) ↔ OverlapRel p i j := by
  cases p with
  | none => simp [patternAssignment,OverlapRel]
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    by_cases hi : (i-t).val≤overlapLength k
    · simp [patternAssignment,OverlapRel,hi,hA.eq_iff,eq_comm]
    · simp [patternAssignment,OverlapRel,hi]
theorem patternAssignment_recorded (A : Fin 12 → U) (p : OverlapPattern) :
    Recorded (cycleSupport A) (patternAssignment A p) := by
  intro i u hu
  cases p with
  | none => simp [patternAssignment] at hu
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    by_cases hi : (i-t).val≤overlapLength k
    · have he : A (DodecagonTheta.reindex s flip (i-t))=u := by
        simpa [patternAssignment,hi] using hu
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,he⟩
    · simp [patternAssignment,hi] at hu
theorem fits_of_overlapPattern {contact : Fin 12 → Option U} {A : Fin 12 → U}
    (hA : Injective A) (p : OverlapPattern)
    (hp : ∀ i j, contact i=some (A j) ↔ OverlapRel p i j) :
    Fits contact (cycleSupport A) (patternAssignment A p) := by
  refine ⟨patternAssignment_recorded A p,?_⟩
  intro i u hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
  exact (hp i j).trans (patternAssignment_eq_some_iff hA p i j).symm
end Intervals
end OddContact
end

section
namespace OddContact
open Fin.NatCast
def rootedOverlapPatterns (i j : Fin 12) : List OverlapPattern :=
  (List.finRange 3).flatMap (fun k =>
    [false,true].flatMap (fun flip =>
      ((List.finRange 7).filter (fun d => decide (d.val≤overlapLength k))).map
        (fun d => some (i-(d.val : Fin 12),
          (if flip then j+(d.val : Fin 12) else j-(d.val : Fin 12)),flip,k))))
theorem mem_rootedOverlapPatterns {p : OverlapPattern} {i j : Fin 12}
    (h : OverlapRel p i j) : p∈rootedOverlapPatterns i j := by
  cases p with
  | none => exact False.elim h
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    change (i-t).val≤overlapLength k ∧ j=DodecagonTheta.reindex s flip (i-t) at h
    have hk : ∀ k : Fin 3, overlapLength k≤6 := by decide
    let d : Fin 7 := ⟨(i-t).val,by have := hk k; omega⟩
    have hd : d.val≤overlapLength k := h.1
    have hcast : (d.val : Fin 12)=i-t := by simp [d]
    have ht : i-(d.val : Fin 12)=t := by rw [hcast]; abel
    have hs : (if flip then j+(d.val : Fin 12) else j-(d.val : Fin 12))=s := by
      rw [hcast]
      have hj := h.2
      cases flip
      · change j=s+(i-t) at hj
        change j-(i-t)=s
        rw [hj]
        abel
      · change j=s-(i-t) at hj
        change j+(i-t)=s
        rw [hj]
        abel
    unfold rootedOverlapPatterns
    apply List.mem_flatMap.mpr
    refine ⟨k,by simp,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨flip,by cases flip <;> simp,?_⟩
    apply List.mem_map.mpr
    refine ⟨d,?_,?_⟩
    · simp [hd]
    · rw [ht,hs]
theorem rootedOverlapPatterns_length (i j : Fin 12) :
    (rootedOverlapPatterns i j).length=24 := by
  decide +revert
def anchoredOverlapPatterns {U : Type*} [DecidableEq U]
    (fallback : List OverlapPattern) (A : Fin 12 → U)
    (m : Fin 12 → Option U) (anchor : Option (Fin 12 × Fin 12)) : List OverlapPattern :=
  match anchor with
  | none => fallback
  | some (i,j) => if m i=some (A j) then rootedOverlapPatterns i j else fallback
theorem mem_anchoredOverlapPatterns {U : Type*} [DecidableEq U]
    {contact : Fin 12 → Option U} {S : Finset U} {m : Fin 12 → Option U}
    (hm : Fits contact S m) (A : Fin 12 → U) (p : OverlapPattern)
    (hp : ∀ i j, contact i=some (A j) ↔ OverlapRel p i j)
    (fallback : List OverlapPattern) (hfull : p∈fallback)
    (anchor : Option (Fin 12 × Fin 12)) :
    p∈anchoredOverlapPatterns fallback A m anchor := by
  cases anchor with
  | none => exact hfull
  | some ij =>
    rcases ij with ⟨i,j⟩
    by_cases ha : m i=some (A j)
    · simp only [anchoredOverlapPatterns,if_pos ha]
      apply mem_rootedOverlapPatterns
      apply (hp i j).mp
      exact (hm.2 i (A j) (hm.1 i (A j) ha)).mpr ha
    · simpa only [anchoredOverlapPatterns,if_neg ha] using hfull
end OddContact
end

section
namespace OddContact
open Function
section Enumeration
variable {U : Type*} [Fintype U] [DecidableEq U]
abbrev PartialState (U : Type*) := Finset U × (Fin 12 → Option U)
def allOverlapPatterns : List OverlapPattern := none ::
  (List.finRange 12).flatMap (fun t =>
    (List.finRange 12).flatMap (fun s =>
      [false,true].flatMap (fun flip =>
        (List.finRange 3).map (fun k => some (t,s,flip,k)))))
theorem mem_allOverlapPatterns (p : OverlapPattern) : p∈allOverlapPatterns := by
  cases p with
  | none => exact List.mem_cons_self
  | some p =>
    rcases p with ⟨t,s,flip,k⟩
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨t,by simp,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨s,by simp,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨flip,by cases flip <;> simp,?_⟩
    exact List.mem_map.mpr ⟨k,by simp,rfl⟩
def findPatternAnchor (A : Fin 12 → U) (m : Fin 12 → Option U) :
    Option (Fin 12 × Fin 12) :=
  ((List.finRange 12).flatMap (fun i => (List.finRange 12).map (fun j => (i,j)))).find?
    (fun ij => decide (m ij.1=some (A ij.2)))
def candidatePatterns (A : Fin 12 → U) (m : Fin 12 → Option U) : List OverlapPattern :=
  anchoredOverlapPatterns allOverlapPatterns A m (findPatternAnchor A m)
def supportAfter (S : Finset U) : List (Fin 12 → U) → Finset U
  | [] => S
  | A::rest => supportAfter (S∪cycleSupport A) rest
def enumerateStates (prune : PartialState U → Bool) (S : Finset U)
    (m : Fin 12 → Option U) : List (Fin 12 → U) → List (PartialState U)
  | [] => if prune (S,m) then [(S,m)] else []
  | A::rest => (candidatePatterns A m).flatMap (fun p =>
      let n := patternAssignment A p
      if Compatible S m (cycleSupport A) n then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m n
        if prune (nextS,nextM) then enumerateStates prune nextS nextM rest else []
      else [])
omit [Fintype U] in
theorem enumerateStates_complete (contact : Fin 12 → Option U)
    (prune : PartialState U → Bool)
    (hprune : ∀ S m, Fits contact S m → prune (S,m)=true)
    (faces : List (Fin 12 → U))
    (hinj : ∀ A∈faces, Injective A)
    (hpatterns : ∀ A∈faces, ∃ p : OverlapPattern, ∀ i j,
      contact i=some (A j) ↔ OverlapRel p i j)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m) :
    ∃ result : Fin 12 → Option U,
      (supportAfter S faces,result)∈enumerateStates prune S m faces ∧
      Fits contact (supportAfter S faces) result := by
  induction faces generalizing S m with
  | nil =>
    refine ⟨m,?_,hm⟩
    simp only [supportAfter,enumerateStates,hprune S m hm,↓reduceIte,
      List.mem_singleton]
  | cons A rest ih =>
    obtain ⟨p,hp⟩ := hpatterns A List.mem_cons_self
    have hA : Injective A := hinj A List.mem_cons_self
    have hn := fits_of_overlapPattern hA p hp
    have hcompat := compatible_of_fits hm hn
    have hnext := merge_fits hm hn
    obtain ⟨result,hmem,hfits⟩ := ih
      (fun B hB => hinj B (List.mem_cons_of_mem A hB))
      (fun B hB => hpatterns B (List.mem_cons_of_mem A hB))
      (S∪cycleSupport A) (mergeAssignment m (patternAssignment A p)) hnext
    refine ⟨result,?_,hfits⟩
    rw [enumerateStates]
    apply List.mem_flatMap.mpr
    refine ⟨p,mem_anchoredOverlapPatterns hm A p hp allOverlapPatterns
      (mem_allOverlapPatterns p) (findPatternAnchor A m),?_⟩
    change (supportAfter S (A::rest),result)∈
      (if Compatible S m (cycleSupport A) (patternAssignment A p) then
        if prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p)) then
          enumerateStates prune (S∪cycleSupport A) (mergeAssignment m (patternAssignment A p)) rest
        else []
      else [])
    rw [if_pos hcompat]
    simp only [hprune _ _ hnext,↓reduceIte]
    exact hmem
theorem enumerateContacts_complete (contact : Fin 12 → Option U)
    (prune : PartialState U → Bool)
    (hprune : ∀ S m, Fits contact S m → prune (S,m)=true)
    (faces : List (Fin 12 → U))
    (hinj : ∀ A∈faces, Injective A)
    (hpatterns : ∀ A∈faces, ∃ p : OverlapPattern, ∀ i j,
      contact i=some (A j) ↔ OverlapRel p i j)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m)
    (hcover : supportAfter S faces=Finset.univ) :
    (Finset.univ,contact)∈enumerateStates prune S m faces := by
  obtain ⟨result,hmem,hfits⟩ :=
    enumerateStates_complete contact prune hprune faces hinj hpatterns S m hm
  rw [hcover] at hmem hfits
  have heq : contact=result := fits_univ_eq hfits
  rwa [←heq] at hmem
theorem unpruned_enumeration_complete (contact : Fin 12 → Option U)
    (faces : List (Fin 12 → U))
    (hinj : ∀ A∈faces, Injective A)
    (hpatterns : ∀ A∈faces, ∃ p : OverlapPattern, ∀ i j,
      contact i=some (A j) ↔ OverlapRel p i j)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m)
    (hcover : supportAfter S faces=Finset.univ) :
    (Finset.univ,contact)∈enumerateStates (fun _ => true) S m faces :=
  enumerateContacts_complete contact (fun _ => true) (fun _ _ _ => rfl)
    faces hinj hpatterns S m hm hcover
end Enumeration
end OddContact
end

section
namespace OddContact
open SimpleGraph Function

section Roots
variable {U V : Type*} [DecidableEq U]

def RootExact (f : U → V) (E : Fin 12 → V) (S : Finset U)
    (m : Fin 12 → Option U) : Prop :=
  Recorded S m ∧ ∀ i u, u ∈ S → (E i = f u ↔ m i = some u)

omit [DecidableEq U] in
lemma RootExact.forced {f : U → V} {E : Fin 12 → V} {S : Finset U}
    {m : Fin 12 → Option U} (h : RootExact f E S m) {i : Fin 12} {u : U}
    (hi : m i = some u) : E i = f u :=
  (h.2 i u (h.1 i u hi)).mpr hi

omit [DecidableEq U] in
lemma rootExact_fits {f : U → V} {E : Fin 12 → V} {S : Finset U}
    {m contact : Fin 12 → Option U} (hc : ExactContacts f E contact)
    (hroot : RootExact f E S m) : Fits contact S m := by
  refine ⟨hroot.1,?_⟩
  intro i u hu
  exact (hc i u).trans (hroot.2 i u hu)

lemma rootExact_of_forced [Fintype U] {f : U → V} {E : Fin 12 → V}
    (hE : Injective E) (m : Fin 12 → Option U)
    (hext : ∀ i u, m i = some u → E i = f u) :
    RootExact f E (assignmentSupport m) m := by
  constructor
  · intro i u hi
    simp only [assignmentSupport,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨i,hi⟩
  · intro i u hu
    simp only [assignmentSupport,Finset.mem_filter,Finset.mem_univ,true_and] at hu
    constructor
    · intro hi
      obtain ⟨j,hj⟩ := hu
      have hij : i=j := hE (hi.trans (hext j u hj).symm)
      simpa only [hij] using hj
    · exact hext i u

lemma RootExact.insert_absent {f : U → V} {E : Fin 12 → V} {S : Finset U}
    {m : Fin 12 → Option U} (h : RootExact f E S m) (z : U)
    (hz : f z ∉ Set.range E) : RootExact f E (insert z S) m := by
  constructor
  · intro i u hi
    exact Finset.mem_insert_of_mem (h.1 i u hi)
  · intro i u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · constructor
      · intro hi
        exact False.elim (hz ⟨i,hi⟩)
      · intro hi
        exact False.elim (hz ⟨i,h.forced hi⟩)
    · exact h.2 i u hu
end Roots

lemma unused_neighbor_not_on_cycle {V : Type*} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (E : (cycleGraph 12).Copy G) (i : Fin 12) (w : V)
    (hadj : G.Adj (E i) w) (hnext : w ≠ E (i+1)) (hprev : w ≠ E (i+11)) :
    w ∉ Set.range E := by
  rintro ⟨j,hj⟩
  have ha : (cycleGraph 12).Adj i j := (ThetaSixNoFourth.copy_adj_iff hmin E i j).mp (by
    rw [hj]
    exact hadj)
  have hfinite : ∀ i j : Fin 12, (cycleGraph 12).Adj i j → j=i+1 ∨ j=i+11 := by decide
  rcases hfinite i j ha with h | h
  · exact hnext (hj.symm.trans (congrArg E h))
  · exact hprev (hj.symm.trans (congrArg E h))

def faceFunctions {U : Type*} {H : SimpleGraph U}
    (faces : List ((cycleGraph 12).Copy H)) : List (Fin 12 → U) :=
  faces.map (fun A => fun i => A i)

lemma faceFunctions_injective {U : Type*} {H : SimpleGraph U}
    (faces : List ((cycleGraph 12).Copy H)) :
    ∀ A ∈ faceFunctions faces, Injective A := by
  intro A hA
  obtain ⟨B,_,rfl⟩ := List.mem_map.mp hA
  exact B.injective

lemma actual_faces_overlapPatterns {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v ≤ 3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (faces : List ((cycleGraph 12).Copy H))
    (hnew : ∀ A ∈ faces, Set.range E ≠ Set.range (f.comp A))
    {contact : Fin 12 → Option U} (hc : ExactContacts f E contact) :
    ∀ A ∈ faceFunctions faces, ∃ p : OverlapPattern,
      ∀ i j, contact i=some (A j) ↔ OverlapRel p i j := by
  intro A hA
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hA
  exact exactContacts_overlapPattern hdeg hmin hm hvt f E hc B (hnew B hB)

theorem actual_contacts_enumerated {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v ≤ 3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (faces : List ((cycleGraph 12).Copy H))
    (hnew : ∀ A ∈ faces, Set.range E ≠ Set.range (f.comp A))
    (S : Finset U) (m : Fin 12 → Option U) (hroot : RootExact f E S m)
    (hcover : supportAfter S (faceFunctions faces)=Finset.univ)
    (prune : PartialState U → Bool)
    (hprune : ∀ contact, ExactContacts f E contact →
      ∀ T a, Fits contact T a → prune (T,a)=true) :
    ∃ contact : Fin 12 → Option U,
      ExactContacts f E contact ∧ Fits contact S m ∧
      (Finset.univ,contact) ∈ enumerateStates prune S m (faceFunctions faces) := by
  obtain ⟨contact,hc⟩ := exists_exactContacts f.injective E
  have hfit := rootExact_fits hc hroot
  refine ⟨contact,hc,hfit,?_⟩
  exact enumerateContacts_complete contact prune (hprune contact hc)
    (faceFunctions faces) (faceFunctions_injective faces)
    (actual_faces_overlapPatterns hm hdeg hvt hmin f E faces hnew hc) S m hfit hcover

theorem actual_contacts_unpruned {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v ≤ 3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (faces : List ((cycleGraph 12).Copy H))
    (hnew : ∀ A ∈ faces, Set.range E ≠ Set.range (f.comp A))
    (S : Finset U) (m : Fin 12 → Option U) (hroot : RootExact f E S m)
    (hcover : supportAfter S (faceFunctions faces)=Finset.univ) :
    ∃ contact : Fin 12 → Option U,
      ExactContacts f E contact ∧ Fits contact S m ∧
      (Finset.univ,contact) ∈ enumerateStates (fun _ => true) S m (faceFunctions faces) :=
  actual_contacts_enumerated hm hdeg hvt hmin f E faces hnew S m hroot hcover
    (fun _ => true) (fun _ _ _ _ _ => rfl)

theorem actual_contacts_forced_root {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v ≤ 3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (faces : List ((cycleGraph 12).Copy H))
    (hnew : ∀ A ∈ faces, Set.range E ≠ Set.range (f.comp A))
    (m : Fin 12 → Option U)
    (hext : ∀ i u, m i=some u → E i=f u)
    (hcover : supportAfter (assignmentSupport m) (faceFunctions faces)=Finset.univ) :
    ∃ contact : Fin 12 → Option U,
      ExactContacts f E contact ∧ Fits contact (assignmentSupport m) m ∧
      (Finset.univ,contact) ∈ enumerateStates (fun _ => true)
        (assignmentSupport m) m (faceFunctions faces) :=
  actual_contacts_unpruned hm hdeg hvt hmin f E faces hnew
    (assignmentSupport m) m (rootExact_of_forced E.injective m hext) hcover

end OddContact
end

section
namespace DistinctSupportIncidence
open SimpleGraph Function
open Fin.NatCast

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

structure SupportFamily {V : Type*} (G : SimpleGraph V) (v : V) (k : ℕ) where
  cycles : Fin k → (cycleGraph 12).Copy G
  through : ∀ i, v ∈ Set.range (cycles i)
  support_injective : Injective (fun i => Set.range (cycles i))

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

theorem SupportFamily.patch_forces_new {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V} {x : U} {k m : ℕ}
    (S : SupportFamily H x k) (f : H.Copy G)
    (hvt : ∀ a b, ∃ g : G ≃g G, g a = b) (v : V)
    (known : Fin m → (cycleGraph 12).Copy G) (hsmall : m < k) :
    ∃ C : (cycleGraph 12).Copy G,
      v ∈ Set.range C ∧ ∀ j, Set.range C ≠ Set.range (known j) :=
  (S.map f).exists_new_anywhere hvt v known hsmall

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
end

section
namespace OddContact
open SimpleGraph Function ThetaThreeMatching DistinctSupportIncidence
open Fin.NatCast

theorem new_cycle_outside_faces_of_family {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V} {x center : U} {k m : ℕ}
    (family : SupportFamily H x k) (f : H.Copy G)
    (hvt : ∀ a b, ∃ g : G ≃g G, g a=b)
    (faces : List ((cycleGraph 12).Copy H))
    (known : Fin m → (cycleGraph 12).Copy H) (hsmall : m<k)
    (hknown : ∀ A∈faces, center∈Set.range A →
      ∃ j : Fin m, Set.range A=Set.range (known j)) :
    ∃ C : (cycleGraph 12).Copy G, f center∈Set.range C ∧
      ∀ A∈faces, Set.range C≠Set.range (f.comp A) := by
  obtain ⟨C,hC,hnew⟩ := family.patch_forces_new f hvt (f center)
    (fun j => f.comp (known j)) hsmall
  refine ⟨C,hC,?_⟩
  intro A hA heq
  have hcenter : center∈Set.range A := by
    apply (mem_comp_range_iff f A center).mp
    rw [←heq]
    exact hC
  obtain ⟨j,hj⟩ := hknown A hA hcenter
  exact hnew j (heq.trans ((ranges_comp_eq_iff f A (known j)).mpr hj))

theorem orient_at_matching_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ a b, ∃ g : G ≃g G, g a=b)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (C : (cycleGraph 12).Copy G) (center : V) (hc : center∈Set.range C) :
    ∃ E : (cycleGraph 12).Copy G,
      Set.range E=Set.range C ∧ E 0=mate hm center ∧ E 1=center ∧
      mate hm (E 0)=E 1 := by
  obtain ⟨i,hi⟩ := hc
  rcases mate_on_cycle hm hmin C i with h | h
  · let E := DodecagonTheta.reparam C (i+1) true
    have h0 : E 0=mate hm center := by
      change C (DodecagonTheta.reindex (i+1) true 0)=mate hm center
      simp only [DodecagonTheta.reindex,ite_true,sub_zero]
      rw [←hi,h]
    have h1 : E 1=center := by
      change C (DodecagonTheta.reindex (i+1) true 1)=center
      simp only [DodecagonTheta.reindex,ite_true,add_sub_cancel_right]
      exact hi
    refine ⟨E,DodecagonTheta.range_reparam C (i+1) true,h0,h1,?_⟩
    rw [h0,h1]
    exact mate_involution hm hvt center
  · let E := DodecagonTheta.reparam C (i+11) false
    have h0 : E 0=mate hm center := by
      change C (DodecagonTheta.reindex (i+11) false 0)=mate hm center
      simp only [DodecagonTheta.reindex,Bool.false_eq_true,↓reduceIte,add_zero]
      rw [←hi,h]
    have h1 : E 1=center := by
      change C (DodecagonTheta.reindex (i+11) false 1)=center
      simp only [DodecagonTheta.reindex,Bool.false_eq_true,↓reduceIte]
      have he : ∀ j : Fin 12, j+11+1=j := by decide
      rw [he i]
      exact hi
    refine ⟨E,DodecagonTheta.range_reparam C (i+11) false,h0,h1,?_⟩
    rw [h0,h1]
    exact mate_involution hm hvt center

theorem fresh_matched_cycle {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} {x center anchor : U} {k m : ℕ}
    (hm : HasMate G) (hvt : ∀ a b, ∃ g : G ≃g G, g a=b)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (family : SupportFamily H x k) (f : H.Copy G)
    (hanchor : mate hm (f center)=f anchor)
    (faces : List ((cycleGraph 12).Copy H))
    (known : Fin m → (cycleGraph 12).Copy H) (hsmall : m<k)
    (hknown : ∀ A∈faces, center∈Set.range A →
      ∃ j : Fin m, Set.range A=Set.range (known j)) :
    ∃ E : (cycleGraph 12).Copy G,
      E 0=f anchor ∧ E 1=f center ∧ mate hm (E 0)=E 1 ∧
      ∀ A∈faces, Set.range E≠Set.range (f.comp A) := by
  obtain ⟨C,hC,hnew⟩ := new_cycle_outside_faces_of_family family f hvt faces known hsmall hknown
  obtain ⟨E,hEC,h0,h1,hmatch⟩ := orient_at_matching_edge hm hvt hmin C (f center) hC
  refine ⟨E,h0.trans hanchor,h1,hmatch,?_⟩
  intro A hA he
  exact hnew A hA (hEC.symm.trans he)

end OddContact
end

section
namespace OddContact
open SimpleGraph Function ThetaThreeMatching DistinctSupportIncidence

theorem mate_forward_of_faces {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (hm : HasMate G)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (f : H.Copy G) (A B : (cycleGraph 12).Copy H)
    (hstart : A 0∈Set.range B) (hback : A 11∉Set.range B) :
    mate hm (f (A 0))=f (A 1) := by
  rcases mate_on_cycle hm hmin (f.comp A) 0 with h | h
  · exact h
  · have hmem := mate_mem hm (f.comp B) ((mem_comp_range_iff f B (A 0)).mpr hstart)
    change mate hm (f (A 0))∈Set.range (f.comp B) at hmem
    have hb : mate hm (f (A 0))=f (A 11) := h
    rw [hb] at hmem
    exact False.elim (hback ((mem_comp_range_iff f B (A 11)).mp hmem))

theorem mate_phase_of_forward_at {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (A : (cycleGraph 12).Copy G) (i : Fin 12) (mu : Fin 2)
    (hi : i.val%2=mu.val) (hmatch : mate hm (A i)=A (i+1)) :
    ∀ j : Fin 12, mate hm (A j)=A (j+1) ↔ j.val%2=mu.val := by
  classical
  let nu : Fin 2 := if mate hm (A 0)=A 1 then 0 else 1
  have hzero : mate hm (A 0)=A 1 ↔ nu.val=0 := by
    by_cases h : mate hm (A 0)=A 1 <;> simp [nu,h]
  have hphase := mate_forward_phase hm hvt hmin A nu hzero
  have hiNu : i.val%2=nu.val := (hphase i).mp hmatch
  have heq : nu=mu := Fin.ext (hiNu.symm.trans hi)
  rw [heq] at hphase
  exact hphase

end OddContact
end

section
namespace OddContact
open SimpleGraph Function ThetaThreeMatching
open Fin.NatCast

abbrev PhaseConstraint (k : ℕ) := Fin k × Fin 12 × Fin k × Fin 12

def phaseNeighbor {U : Type*} (A : Fin 12 → U) (mu : Fin 2) (i : Fin 12) : U :=
  if i.val%2=mu.val then A (i+1) else A (i+11)

def SharedPhaseConstraint {U : Type*} {k : ℕ}
    (faces : Fin k → Fin 12 → U) (c : PhaseConstraint k) : Prop :=
  faces c.1 c.2.1=faces c.2.2.1 c.2.2.2

def phaseConstraintBool {U : Type*} [DecidableEq U] {k : ℕ}
    (faces : Fin k → Fin 12 → U) (c : PhaseConstraint k) (sigma : Fin k → Fin 2) : Bool :=
  decide (phaseNeighbor (faces c.1) (sigma c.1) c.2.1 =
    phaseNeighbor (faces c.2.2.1) (sigma c.2.2.1) c.2.2.2)

def phaseConstraintsBool {U : Type*} [DecidableEq U] {k : ℕ}
    (faces : Fin k → Fin 12 → U) (cs : List (PhaseConstraint k))
    (sigma : Fin k → Fin 2) : Bool := cs.all (fun c => phaseConstraintBool faces c sigma)

lemma exists_mate_phase {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (A : (cycleGraph 12).Copy G) :
    ∃ mu : Fin 2, ∀ i : Fin 12, mate hm (A i)=A (i+1) ↔ i.val%2=mu.val := by
  classical
  let mu : Fin 2 := if mate hm (A 0)=A 1 then 0 else 1
  have hzero : mate hm (A 0)=A 1 ↔ mu.val=0 := by
    by_cases h : mate hm (A 0)=A 1 <;> simp [mu,h]
  exact ⟨mu,mate_forward_phase hm hvt hmin A mu hzero⟩

lemma mate_eq_phase_neighbor {V : Type*} {G : SimpleGraph V}
    (hm : HasMate G) (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (A : (cycleGraph 12).Copy G) (mu : Fin 2)
    (hphase : ∀ i : Fin 12, mate hm (A i)=A (i+1) ↔ i.val%2=mu.val) (i : Fin 12) :
    mate hm (A i)=phaseNeighbor A mu i := by
  by_cases hi : i.val%2=mu.val
  · simp only [phaseNeighbor,hi,ite_true]
    exact (hphase i).mpr hi
  · simp only [phaseNeighbor,hi,ite_false]
    rcases mate_on_cycle hm hmin A i with h | h
    · exact False.elim (hi ((hphase i).mp h))
    · exact h

theorem stored_phases_of_constraints {U V : Type*} [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} {k : ℕ}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (f : H.Copy G) (A : Fin k → (cycleGraph 12).Copy H)
    (cs : List (PhaseConstraint k)) (stored : Fin k → Fin 2)
    (hshared : ∀ c∈cs, SharedPhaseConstraint (fun a i => A a i) c)
    (hunique : ∀ sigma : Fin k → Fin 2,
      phaseConstraintsBool (fun a i => A a i) cs sigma=true → sigma=stored) :
    (∀ a i, mate hm (f (A a i))=f (A a (i+1)) ↔ i.val%2=(stored a).val) ∧
    (∀ a i, mate hm (f (A a i))=f (phaseNeighbor (fun j => A a j) (stored a) i)) := by
  classical
  have hex : ∀ a : Fin k, ∃ mu : Fin 2,
      ∀ i : Fin 12, mate hm (f (A a i))=f (A a (i+1)) ↔ i.val%2=mu.val :=
    fun a => exists_mate_phase hm hvt hmin (f.comp (A a))
  choose sigma hsigma using hex
  have hpredict : ∀ a i, mate hm (f (A a i))=
      f (phaseNeighbor (fun j => A a j) (sigma a) i) := by
    intro a i
    have h := mate_eq_phase_neighbor hm hmin (f.comp (A a)) (sigma a) (hsigma a) i
    by_cases hi : i.val%2=(sigma a).val <;> simpa only [phaseNeighbor,hi,ite_true,ite_false,SimpleGraph.Copy.comp_apply] using h
  have hvalid : phaseConstraintsBool (fun a i => A a i) cs sigma=true := by
    apply List.all_eq_true.mpr
    intro c hc
    rcases c with ⟨a,i,b,j⟩
    change decide (phaseNeighbor (fun q => A a q) (sigma a) i =
      phaseNeighbor (fun q => A b q) (sigma b) j)=true
    apply decide_eq_true
    apply f.injective
    have hsame : A a i=A b j := hshared (a,i,b,j) hc
    calc
      f (phaseNeighbor (fun q => A a q) (sigma a) i) = mate hm (f (A a i)) := (hpredict a i).symm
      _ = mate hm (f (A b j)) := congrArg (mate hm) (congrArg f hsame)
      _ = f (phaseNeighbor (fun q => A b q) (sigma b) j) := hpredict b j
  have heq := hunique sigma hvalid
  rw [heq] at hsigma hpredict
  exact ⟨hsigma,hpredict⟩

end OddContact
end

section
namespace OddContact
open SimpleGraph Function ThetaThreeMatching

lemma phaseNeighbor_map {U W : Type*} (label : U → W)
    (A : Fin 12 → U) (mu : Fin 2) (i : Fin 12) :
    phaseNeighbor (fun j => label (A j)) mu i=label (phaseNeighbor A mu i) := by
  unfold phaseNeighbor
  split <;> rfl

lemma phaseConstraintBool_map {U W : Type*} [DecidableEq U] [DecidableEq W]
    (label : U → W) (hinj : Injective label) {k : ℕ}
    (faces : Fin k → Fin 12 → U) (c : PhaseConstraint k) (sigma : Fin k → Fin 2) :
    phaseConstraintBool (fun a i => label (faces a i)) c sigma=
      phaseConstraintBool faces c sigma := by
  simp only [phaseConstraintBool,phaseNeighbor_map,hinj.eq_iff]

lemma phaseConstraintsBool_map {U W : Type*} [DecidableEq U] [DecidableEq W]
    (label : U → W) (hinj : Injective label) {k : ℕ}
    (faces : Fin k → Fin 12 → U) (cs : List (PhaseConstraint k)) (sigma : Fin k → Fin 2) :
    phaseConstraintsBool (fun a i => label (faces a i)) cs sigma=
      phaseConstraintsBool faces cs sigma := by
  simp only [phaseConstraintsBool,phaseConstraintBool_map label hinj]

theorem stored_phases_of_label_constraints {U W V : Type*}
    [DecidableEq U] [DecidableEq W] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} {k : ℕ}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (f : H.Copy G) (A : Fin k → (cycleGraph 12).Copy H)
    (label : U → W) (hinj : Injective label)
    (cs : List (PhaseConstraint k)) (stored : Fin k → Fin 2)
    (hshared : ∀ c∈cs, SharedPhaseConstraint (fun a i => label (A a i)) c)
    (hunique : ∀ sigma : Fin k → Fin 2,
      phaseConstraintsBool (fun a i => label (A a i)) cs sigma=true → sigma=stored) :
    (∀ a i, mate hm (f (A a i))=f (A a (i+1)) ↔ i.val%2=(stored a).val) ∧
    (∀ a i, mate hm (f (A a i))=f (phaseNeighbor (fun j => A a j) (stored a) i)) := by
  apply stored_phases_of_constraints hm hvt hmin f A cs stored
  · intro c hc
    apply hinj
    exact hshared c hc
  · intro sigma hs
    apply hunique sigma
    rw [phaseConstraintsBool_map label hinj]
    exact hs

end OddContact
end

section
namespace OddContact.RowPhaseCertificatesFast
open Fin.NatCast

namespace R_stage2_3_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in

def faces : Fin 3 → Fin 12 → ℕ := ![![0,4,5,6,7,8,9,1,12,2,11,10],![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def constraints : List (PhaseConstraint 3) := [(0,0,1,0),(0,0,2,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stored : Fin 3 → Fin 2 := ![1,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 1) y 0 → x=1 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 2) y 0 → x=1 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem unique : ∀ sigma : Fin 3 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 0=
      phaseNeighbor (faces 1) (sigma 1) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,0,1,0) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 0) (sigma 0) 0=
      phaseNeighbor (faces 2) (sigma 2) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,0,2,0) (by decide))
  have forced1 := force1 (sigma 0) (sigma 2) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.2
end R_stage2_3_2

namespace R_incidence1_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in

def faces : Fin 4 → Fin 12 → ℕ := ![![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13],![0,4,5,6,7,8,9,1,12,2,11,10],![1,9,8,29,28,27,26,25,24,11,2,12]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def constraints : List (PhaseConstraint 4) := [(0,3,1,3),(2,5,3,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stored : Fin 4 → Fin 2 := ![0,0,1,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 3=phaseNeighbor (faces 1) y 3 → x=0 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 5=phaseNeighbor (faces 3) y 2 → x=1 ∧ y=1 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 3=
      phaseNeighbor (faces 1) (sigma 1) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,3,1,3) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 5=
      phaseNeighbor (faces 3) (sigma 3) 2 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,5,3,2) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
end R_incidence1_8

namespace R_incidence1_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in

def faces : Fin 4 → Fin 12 → ℕ := ![![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13],![0,4,5,6,7,8,9,1,12,2,11,10],![1,9,8,7,6,29,28,27,26,25,24,12]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def constraints : List (PhaseConstraint 4) := [(0,3,1,3),(2,3,3,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stored : Fin 4 → Fin 2 := ![0,0,1,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 3=phaseNeighbor (faces 1) y 3 → x=0 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 3=phaseNeighbor (faces 3) y 4 → x=1 ∧ y=1 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 3=
      phaseNeighbor (faces 1) (sigma 1) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,3,1,3) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 3=
      phaseNeighbor (faces 3) (sigma 3) 4 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,3,3,4) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
end R_incidence1_9

namespace R_incidence1_10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in

def faces : Fin 4 → Fin 12 → ℕ := ![![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13],![0,4,5,6,7,8,9,1,12,2,11,10],![1,9,8,31,30,29,28,27,26,25,24,12]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def constraints : List (PhaseConstraint 4) := [(0,3,1,3),(2,5,3,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stored : Fin 4 → Fin 2 := ![0,0,1,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 3=phaseNeighbor (faces 1) y 3 → x=0 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 5=phaseNeighbor (faces 3) y 2 → x=1 ∧ y=1 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 3=
      phaseNeighbor (faces 1) (sigma 1) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,3,1,3) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 5=
      phaseNeighbor (faces 3) (sigma 3) 2 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,5,3,2) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
end R_incidence1_10

namespace R_incidence1_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in

def faces : Fin 4 → Fin 12 → ℕ := ![![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13],![0,4,5,6,7,8,9,1,12,2,11,10],![1,12,2,11,29,28,27,26,25,24,15,14]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def constraints : List (PhaseConstraint 4) := [(0,3,1,3),(2,7,3,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stored : Fin 4 → Fin 2 := ![0,0,1,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 3=phaseNeighbor (faces 1) y 3 → x=0 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 7=phaseNeighbor (faces 3) y 0 → x=1 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 3=
      phaseNeighbor (faces 1) (sigma 1) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,3,1,3) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 7=
      phaseNeighbor (faces 3) (sigma 3) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,7,3,0) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
end R_incidence1_11

namespace R_incidence1_12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in

def faces : Fin 4 → Fin 12 → ℕ := ![![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13],![0,4,5,6,7,8,9,1,12,2,11,10],![1,12,31,30,29,28,27,26,25,24,15,14]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def constraints : List (PhaseConstraint 4) := [(0,3,1,3),(2,7,3,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stored : Fin 4 → Fin 2 := ![0,0,1,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 3=phaseNeighbor (faces 1) y 3 → x=0 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 7=phaseNeighbor (faces 3) y 0 → x=1 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 3=
      phaseNeighbor (faces 1) (sigma 1) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,3,1,3) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 7=
      phaseNeighbor (faces 3) (sigma 3) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,7,3,0) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
end R_incidence1_12

namespace R_incidence2_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in

def faces : Fin 5 → Fin 12 → ℕ := ![![0,4,5,6,7,8,9,1,12,2,11,10],![1,9,8,29,28,27,26,25,24,11,2,12],![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13],![0,10,35,34,33,32,31,30,16,17,3,13]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def constraints : List (PhaseConstraint 5) := [(0,5,1,2),(2,3,3,3),(0,0,4,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stored : Fin 5 → Fin 2 := ![1,1,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 5=phaseNeighbor (faces 1) y 2 → x=1 ∧ y=1 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 3=phaseNeighbor (faces 3) y 3 → x=0 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force2 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 4) y 0 → x=1 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 5=
      phaseNeighbor (faces 1) (sigma 1) 2 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,5,1,2) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 3=
      phaseNeighbor (faces 3) (sigma 3) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,3,3,3) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  have match2 : phaseNeighbor (faces 0) (sigma 0) 0=
      phaseNeighbor (faces 4) (sigma 4) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,0,4,0) (by decide))
  have forced2 := force2 (sigma 0) (sigma 4) match2
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
  · exact forced2.2
end R_incidence2_6

namespace R_incidence2_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in

def faces : Fin 5 → Fin 12 → ℕ := ![![0,4,5,6,7,8,9,1,12,2,11,10],![1,9,8,29,28,27,26,25,24,11,2,12],![0,10,11,2,12,1,14,15,16,17,3,13],![0,10,11,2,18,19,20,21,22,23,3,13],![0,10,35,34,33,32,31,30,22,23,3,13]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def constraints : List (PhaseConstraint 5) := [(0,5,1,2),(2,3,3,3),(0,0,4,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stored : Fin 5 → Fin 2 := ![1,1,0,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 5=phaseNeighbor (faces 1) y 2 → x=1 ∧ y=1 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 3=phaseNeighbor (faces 3) y 3 → x=0 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force2 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 4) y 0 → x=1 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 5=
      phaseNeighbor (faces 1) (sigma 1) 2 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,5,1,2) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 3=
      phaseNeighbor (faces 3) (sigma 3) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,3,3,3) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  have match2 : phaseNeighbor (faces 0) (sigma 0) 0=
      phaseNeighbor (faces 4) (sigma 4) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,0,4,0) (by decide))
  have forced2 := force2 (sigma 0) (sigma 4) match2
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
  · exact forced2.2
end R_incidence2_7

namespace R_incidence2_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in

def faces : Fin 5 → Fin 12 → ℕ := ![![0,10,11,2,12,1,14,15,16,17,3,13],![1,12,2,11,29,28,27,26,25,24,15,14],![0,4,5,6,7,8,9,1,12,2,11,10],![0,10,11,2,18,19,20,21,22,23,3,13],![0,10,35,34,33,32,31,30,22,23,3,13]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def constraints : List (PhaseConstraint 5) := [(0,2,1,3),(2,0,3,0),(0,0,4,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stored : Fin 5 → Fin 2 := ![0,0,1,0,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 2=phaseNeighbor (faces 1) y 3 → x=0 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 0=phaseNeighbor (faces 3) y 0 → x=1 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force2 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 4) y 0 → x=y := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 2=
      phaseNeighbor (faces 1) (sigma 1) 3 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,2,1,3) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 0=
      phaseNeighbor (faces 3) (sigma 3) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,0,3,0) (by decide))
  have forced1 := force1 (sigma 2) (sigma 3) match1
  have match2 : phaseNeighbor (faces 0) (sigma 0) 0=
      phaseNeighbor (faces 4) (sigma 4) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,0,4,0) (by decide))
  have forced2 := force2 (sigma 0) (sigma 4) match2
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced1.2
  · exact forced2.symm.trans (forced0.1)
end R_incidence2_8

namespace R_incidence2_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in

def faces : Fin 5 → Fin 12 → ℕ := ![![0,10,11,2,12,1,14,15,16,17,3,13],![1,12,31,30,29,28,27,26,25,24,15,14],![3,13,39,38,37,36,35,34,33,32,16,17],![0,4,5,6,7,8,9,1,12,2,11,10],![0,10,11,2,18,19,20,21,22,23,3,13]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def constraints : List (PhaseConstraint 5) := [(0,4,1,1),(2,0,4,10),(0,0,3,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stored : Fin 5 → Fin 2 := ![0,0,0,1,0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem shared : ∀ c∈constraints, SharedPhaseConstraint faces c := by
  intro c hc
  simp only [constraints,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> unfold SharedPhaseConstraint <;> decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force0 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 4=phaseNeighbor (faces 1) y 1 → x=0 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force1 : ∀ x y : Fin 2,
    phaseNeighbor (faces 2) x 0=phaseNeighbor (faces 4) y 10 → x=0 ∧ y=0 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem force2 : ∀ x y : Fin 2,
    phaseNeighbor (faces 0) x 0=phaseNeighbor (faces 3) y 0 → x=0 ∧ y=1 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool faces constraints sigma=true → sigma=stored := by
  intro sigma hs
  have match0 : phaseNeighbor (faces 0) (sigma 0) 4=
      phaseNeighbor (faces 1) (sigma 1) 1 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,4,1,1) (by decide))
  have forced0 := force0 (sigma 0) (sigma 1) match0
  have match1 : phaseNeighbor (faces 2) (sigma 2) 0=
      phaseNeighbor (faces 4) (sigma 4) 10 :=
    of_decide_eq_true (List.all_eq_true.mp hs (2,0,4,10) (by decide))
  have forced1 := force1 (sigma 2) (sigma 4) match1
  have match2 : phaseNeighbor (faces 0) (sigma 0) 0=
      phaseNeighbor (faces 3) (sigma 3) 0 :=
    of_decide_eq_true (List.all_eq_true.mp hs (0,0,3,0) (by decide))
  have forced2 := force2 (sigma 0) (sigma 3) match2
  funext a
  fin_cases a
  · exact forced0.1
  · exact forced0.2
  · exact forced1.1
  · exact forced2.2
  · exact forced1.2
end R_incidence2_9

end OddContact.RowPhaseCertificatesFast
end

section
namespace OddContact
open SimpleGraph Function
open Fin.NatCast
section Degree
variable {U : Type*} [DecidableEq U]
def optionSet : Option U → Finset U
  | none => ∅
  | some u => {u}
omit [DecidableEq U] in
theorem mem_optionSet (u : U) (o : Option U) : u∈optionSet o ↔ o=some u := by
  cases o <;> simp [optionSet,eq_comm]
def localNeighbors (neighbors : U → Finset U) (m : Fin 12 → Option U)
    (i : Fin 12) (u : U) : Finset U :=
  neighbors u ∪ optionSet (m (i+11)) ∪ optionSet (m (i+1))
def degreePruneBool (neighbors : U → Finset U) (m : Fin 12 → Option U) : Bool :=
  (List.finRange 12).all (fun i => match m i with
    | none => true
    | some u => decide ((localNeighbors neighbors m i u).card≤3))
theorem degreePruneBool_sound {V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3)
    (neighbors : U → Finset U) (hneighbors : ∀ u v, v∈neighbors u → H.Adj u v)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact m : Fin 12 → Option U}
    (hc : ExactContacts f E contact) {S : Finset U} (hm : Fits contact S m) :
    degreePruneBool neighbors m=true := by
  apply List.all_eq_true.mpr
  intro i _
  cases hi : m i with
  | none => rfl
  | some u =>
    simp only [decide_eq_true_eq]
    have hEi : E i=f u := (hc i u).mp (hm.forced hi)
    have hadj (v : U) (hv : v∈localNeighbors neighbors m i u) : G.Adj (f u) (f v) := by
      rcases Finset.mem_union.mp hv with hv | hv
      · rcases Finset.mem_union.mp hv with hv | hv
        · exact f.toHom.map_rel' (hneighbors u v hv)
        · have hprev := (mem_optionSet v _).mp hv
          have hEp := (hc (i+11) v).mp (hm.forced hprev)
          have ha : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+11) := by decide
          have hh := E.toHom.map_rel' (ha i)
          change G.Adj (E i) (E (i+11)) at hh
          rwa [hEi,hEp] at hh
      · have hnext := (mem_optionSet v _).mp hv
        have hEn := (hc (i+1) v).mp (hm.forced hnext)
        have ha : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide
        have hh := E.toHom.map_rel' (ha i)
        change G.Adj (E i) (E (i+1)) at hh
        rwa [hEi,hEn] at hh
    let e : U ↪ V := ⟨f,f.injective⟩
    have hsub : (localNeighbors neighbors m i u).map e ⊆ G.neighborFinset (f u) := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
      exact (G.mem_neighborFinset _ _).mpr (hadj v hv)
    have hcard : (localNeighbors neighbors m i u).card≤G.degree (f u) := by
      change _≤(G.neighborFinset (f u)).card
      simpa only [Finset.card_map] using Finset.card_le_card hsub
    exact hcard.trans (hdeg (f u))
end Degree
section Paths
variable {U : Type*}
def OldPathValid (H : SimpleGraph U) (u v : U) (p : List U) : Prop :=
  p.head?=some u ∧ p.getLast?=some v ∧ p.Nodup ∧ p.IsChain H.Adj
instance [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj] (u v : U) (p : List U) :
    Decidable (OldPathValid H u v p) := by
  unfold OldPathValid
  infer_instance
def oldPathFromValid (H : SimpleGraph U) (u v : U) (p : List U)
    (hp : OldPathValid H u v p) : H.Walk u v := by
  have hne : p≠[] := by intro he; simp [OldPathValid,he] at hp
  have hhead : p.head hne=u := (List.head_eq_iff_head?_eq_some hne).mpr hp.1
  have hlast : p.getLast hne=v := (List.getLast_eq_iff_getLast?_eq_some hne).mpr hp.2.1
  exact (Walk.ofSupport p hne hp.2.2.2).copy hhead hlast
theorem oldPathFromValid_support (H : SimpleGraph U) (u v : U) (p : List U)
    (hp : OldPathValid H u v p) : (oldPathFromValid H u v p hp).support=p := by
  simp [oldPathFromValid]
theorem oldPathFromValid_length (H : SimpleGraph U) (u v : U) (p : List U)
    (hp : OldPathValid H u v p) : (oldPathFromValid H u v p hp).length=p.length-1 := by
  simp [oldPathFromValid]
theorem oldPathFromValid_isPath (H : SimpleGraph U) (u v : U) (p : List U)
    (hp : OldPathValid H u v p) : (oldPathFromValid H u v p hp).IsPath := by
  apply Walk.IsPath.mk'
  rw [oldPathFromValid_support]
  exact hp.2.2.1
theorem oldPathFromValid_getVert (H : SimpleGraph U) (u v : U) (p : List U)
    (hp : OldPathValid H u v p) (k : ℕ) :
    (oldPathFromValid H u v p hp).getVert k=p.getD k v := by
  rw [Walk.getVert_eq_getD_support,oldPathFromValid_support]
def OracleEntryValid (H : SimpleGraph U) (u v : U) : Option (List U) → Prop
  | none => True
  | some p => OldPathValid H u v p
instance [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj] (u v : U) (p : Option (List U)) :
    Decidable (OracleEntryValid H u v p) := by
  cases p <;> unfold OracleEntryValid <;> infer_instance
def OracleValid (H : SimpleGraph U) (oracle : U → U → Option (List U)) : Prop :=
  ∀ u v, OracleEntryValid H u v (oracle u v)
instance [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (oracle : U → U → Option (List U)) : Decidable (OracleValid H oracle) := by
  unfold OracleValid
  infer_instance
theorem valid_of_oracle {H : SimpleGraph U} {oracle : U → U → Option (List U)}
    (h : OracleValid H oracle) {u v : U} {p : List U} (hp : oracle u v=some p) :
    OldPathValid H u v p := by
  have hh := h u v
  simpa only [hp,OracleEntryValid] using hh
def traceOldPath [DecidableEq U] (hop : U → U → Option U) (target : U) : ℕ → U → Option (List U)
  | fuel,u => if u=target then some [u] else
      match fuel with
      | 0 => none
      | fuel+1 => do
          let w ← hop u target
          let tail ← traceOldPath hop target fuel w
          pure (u::tail)
def hintOracle [DecidableEq U] (hop : U → U → Option U) (u v : U) : Option (List U) :=
  traceOldPath hop v 11 u
end Paths
def LengthSummaryValid {U : Type*}
    (oracle : U → U → Option (List U)) (lengths : U → U → Option ℕ) : Prop :=
  ∀u v d, lengths u v=some d → ∃p, oracle u v=some p ∧ p.length-1=d

private theorem cycle_step : ∀ i : Fin 12, (cycleGraph 12).Adj i (i+1) := by decide

def forwardArc (s : Fin 12) : (d : ℕ) → (cycleGraph 12).Walk s (s+(d : Fin 12))
  | 0 => Walk.nil.copy rfl (by simp)
  | d+1 => (forwardArc s d).concat (by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using cycle_step (s+(d : Fin 12)))
@[simp] theorem forwardArc_length (s : Fin 12) (d : ℕ) : (forwardArc s d).length=d := by
  induction d with
  | zero => simp [forwardArc]
  | succ d ih => simp [forwardArc,ih]

def parityPrune {U : Type*} (anchor : U) (lengths : U → U → Option ℕ)
    (state : PartialState U) : Bool :=
  (List.finRange 12).all (fun i => match state.2 i with
    | none => true
    | some u => match lengths anchor u with
      | none => true
      | some d => decide ((d+i.val)%2=1))

theorem parityPrune_sound {U V : Type*} [DecidableEq U]
    {H : SimpleGraph U} {G : SimpleGraph V} (hbip : G.IsBipartite)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (anchor : U) (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (h1 : E 1=f anchor) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) : parityPrune anchor lengths (S,m)=true := by
  have hcancel : ∀ i : Fin 12, 1+((i-1).val : Fin 12)=i := by decide
  have hparity : ∀ i : Fin 12, ((i-1).val+i.val)%2=1 := by decide
  unfold parityPrune
  dsimp only
  apply List.all_eq_true.mpr
  intro i _
  cases hi : m i with
  | none => rfl
  | some u =>
    dsimp only
    cases hr : lengths anchor u with
    | none => rfl
    | some d =>
      simp only [decide_eq_true_eq]
      obtain ⟨p,hp,hlen⟩ := hl anchor u d hr
      have hv : OldPathValid H anchor u p := valid_of_oracle ho hp
      have hEi : E i=f u := (hc i u).mp (hm.forced hi)
      have hEnd : E (1+((i-1).val : Fin 12))=f u := by rw [hcancel i]; exact hEi
      let P : G.Walk (f anchor) (f u) := (oldPathFromValid H anchor u p hv).map f.toHom
      let Q : G.Walk (f anchor) (f u) :=
        ((forwardArc 1 (i-1).val).map E.toHom).copy h1 hEnd
      have hP : P.length=d := by
        simp only [P,Walk.length_map,oldPathFromValid_length,hlen]
      have hQ : Q.length=(i-1).val := by simp [Q]
      have heven := two_colorable_iff_forall_loop_even.mp hbip (f anchor) (P.append Q.reverse)
      have hd : Even (d+(i-1).val) := by
        simpa only [Walk.length_append,Walk.length_reverse,hP,hQ] using heven
      obtain ⟨k,hk⟩ := hd
      have hiParity := hparity i
      omega

end OddContact
end

section
namespace OddContact

def packedCell {n : ℕ} (codes : Fin n → ℕ) (u v : Fin n) : ℕ :=
  (codes u / 64^v.val)%64

def packedHop {n : ℕ} (hn : 0<n) (codes : Fin n → ℕ) (u v : Fin n) : Option (Fin n) :=
  some ⟨packedCell codes u v % n,Nat.mod_lt _ hn⟩

def packedTraceOracle {n : ℕ} (hn : 0<n) (codes : Fin n → ℕ)
    (u v : Fin n) : Option (List (Fin n)) :=
  traceOldPath (packedHop hn codes) v n u

end OddContact
end

section
namespace OddContact
open SimpleGraph

theorem traceOldPath_of_decreasing {U : Type*} [DecidableEq U]
    (H : SimpleGraph U) (target : U) (next : U → U → U) (d : U → ℕ)
    (hzero : ∀ u, d u = 0 ↔ u = target)
    (hadj : ∀ u, u ≠ target → H.Adj u (next u target))
    (hdrop : ∀ u, u ≠ target → d (next u target)+1=d u) :
    ∀ fuel u, d u ≤ fuel → ∃ p,
      traceOldPath (fun x y => some (next x y)) target fuel u = some p ∧
      OldPathValid H u target p ∧ p.length-1=d u ∧
      ∀ z ∈ p, d z ≤ d u := by
  have hd : d target=0 := (hzero target).mpr rfl
  have terminal (fuel : ℕ) : ∃ p,
      traceOldPath (fun x y => some (next x y)) target fuel target=some p ∧
      OldPathValid H target target p ∧ p.length-1=d target ∧
      ∀ z ∈ p, d z ≤ d target := by
    refine ⟨[target], ?_, ?_, ?_, ?_⟩
    · cases fuel <;> simp [traceOldPath]
    · simp [OldPathValid]
    · simp [hd]
    · intro z hz
      have hz' : z=target := by simpa using hz
      subst z
      exact le_rfl
  intro fuel
  induction fuel with
  | zero =>
    intro u hu
    have hu0 : d u=0 := by omega
    have h := (hzero u).mp hu0
    subst u
    exact terminal 0
  | succ fuel ih =>
    intro u hu
    by_cases he : u=target
    · subst u
      exact terminal (fuel+1)
    have hdu := hdrop u he
    have hchild : d (next u target) ≤ fuel := by omega
    obtain ⟨p,htrace,hvalid,hlen,hpot⟩ := ih (next u target) hchild
    cases p with
    | nil => simp [OldPathValid] at hvalid
    | cons w tail =>
      have hw : w=next u target := by simpa using hvalid.1
      subst w
      have hnot : u ∉ next u target :: tail := by
        intro hm
        have hle := hpot u hm
        omega
      refine ⟨u :: next u target :: tail, ?_, ?_, ?_, ?_⟩
      · simp [traceOldPath,he,htrace]
      · refine ⟨rfl, ?_, List.nodup_cons.mpr ⟨hnot,hvalid.2.2.1⟩, ?_⟩
        · simpa only [List.getLast?_cons_cons] using hvalid.2.1
        · exact hvalid.2.2.2.cons_cons (hadj u he)
      · simp only [List.length_cons] at hlen ⊢
        omega
      · intro z hz
        rcases List.mem_cons.mp hz with hz | hz
        · subst z
          exact le_rfl
        · have hle := hpot z hz
          omega

end OddContact
end

section
namespace OddContact
open SimpleGraph Function

section Filtered
variable {U : Type*} [Fintype U] [DecidableEq U]

def enumerateFilteredStates
    (allow : (Fin 12 → U) → OverlapPattern → Bool)
    (prune : PartialState U → Bool) (S : Finset U)
    (m : Fin 12 → Option U) : List (Fin 12 → U) → List (PartialState U)
  | [] => if prune (S,m) then [(S,m)] else []
  | A::rest => ((candidatePatterns A m).filter (allow A)).flatMap (fun p =>
      let n := patternAssignment A p
      if Compatible S m (cycleSupport A) n then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m n
        if prune (nextS,nextM) then enumerateFilteredStates allow prune nextS nextM rest else []
      else [])

omit [Fintype U] in
theorem enumerateFilteredStates_complete (contact : Fin 12 → Option U)
    (allow : (Fin 12 → U) → OverlapPattern → Bool)
    (prune : PartialState U → Bool)
    (hprune : ∀ S m, Fits contact S m → prune (S,m)=true)
    (faces : List (Fin 12 → U)) (hinj : ∀ A∈faces, Injective A)
    (hpatterns : ∀ A∈faces, ∃ p : OverlapPattern,
      (∀ i j, contact i=some (A j) ↔ OverlapRel p i j) ∧ allow A p=true)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m) :
    ∃ result : Fin 12 → Option U,
      (supportAfter S faces,result)∈enumerateFilteredStates allow prune S m faces ∧
      Fits contact (supportAfter S faces) result := by
  induction faces generalizing S m with
  | nil =>
    refine ⟨m,?_,hm⟩
    simp only [supportAfter,enumerateFilteredStates,hprune S m hm,↓reduceIte,List.mem_singleton]
  | cons A rest ih =>
    obtain ⟨p,hp,hallow⟩ := hpatterns A List.mem_cons_self
    have hA : Injective A := hinj A List.mem_cons_self
    have hn := fits_of_overlapPattern hA p hp
    have hcompat := compatible_of_fits hm hn
    have hnext := merge_fits hm hn
    obtain ⟨result,hmem,hfits⟩ := ih
      (fun B hB => hinj B (List.mem_cons_of_mem A hB))
      (fun B hB => hpatterns B (List.mem_cons_of_mem A hB))
      (S∪cycleSupport A) (mergeAssignment m (patternAssignment A p)) hnext
    refine ⟨result,?_,hfits⟩
    rw [enumerateFilteredStates]
    apply List.mem_flatMap.mpr
    refine ⟨p,List.mem_filter.mpr ⟨mem_anchoredOverlapPatterns hm A p hp allOverlapPatterns
      (mem_allOverlapPatterns p) (findPatternAnchor A m),hallow⟩,?_⟩
    change (supportAfter S (A::rest),result)∈
      (if Compatible S m (cycleSupport A) (patternAssignment A p) then
        if prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p)) then
          enumerateFilteredStates allow prune (S∪cycleSupport A)
            (mergeAssignment m (patternAssignment A p)) rest
        else [] else [])
    rw [if_pos hcompat]
    simp only [hprune _ _ hnext,↓reduceIte]
    exact hmem

theorem enumerateFilteredContacts_complete (contact : Fin 12 → Option U)
    (allow : (Fin 12 → U) → OverlapPattern → Bool)
    (prune : PartialState U → Bool)
    (hprune : ∀ S m, Fits contact S m → prune (S,m)=true)
    (faces : List (Fin 12 → U)) (hinj : ∀ A∈faces, Injective A)
    (hpatterns : ∀ A∈faces, ∃ p : OverlapPattern,
      (∀ i j, contact i=some (A j) ↔ OverlapRel p i j) ∧ allow A p=true)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m)
    (hcover : supportAfter S faces=Finset.univ) :
    (Finset.univ,contact)∈enumerateFilteredStates allow prune S m faces := by
  obtain ⟨result,hmem,hfits⟩ :=
    enumerateFilteredStates_complete contact allow prune hprune faces hinj hpatterns S m hm
  rw [hcover] at hmem hfits
  have heq : contact=result := fits_univ_eq hfits
  rwa [←heq] at hmem
end Filtered

lemma actual_faces_phasedPatterns {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v ≤ 3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (hE : ThetaThreeMatching.mate hm (E 0)=E 1)
    (faces : List ((cycleGraph 12).Copy H))
    (hnew : ∀ A∈faces, Set.range E ≠ Set.range (f.comp A))
    (phase : (Fin 12 → U) → Fin 2)
    (hphase : ∀ A∈faces, ∀ i : Fin 12,
      ThetaThreeMatching.mate hm (f (A i))=f (A (i+1)) ↔
        i.val%2=(phase (fun j => A j)).val)
    {contact : Fin 12 → Option U} (hc : ExactContacts f E contact) :
    ∀ A∈faceFunctions faces, ∃ p : OverlapPattern,
      (∀ i j, contact i=some (A j) ↔ OverlapRel p i j) ∧
      patternMatePhase (phase A) p=true := by
  intro A hA
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hA
  obtain ⟨p,hp⟩ := oriented_overlap_exists hdeg hmin hm hvt E (f.comp B) (hnew B hB)
  refine ⟨p,?_,?_⟩
  · intro i j
    exact (hc i (B j)).trans (hp i j)
  · exact patternMatePhase_required hm hvt hmin E (f.comp B)
      (phase (fun j => B j)) hE (hphase B hB) p hp

theorem actual_contacts_phased {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v ≤ 3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (hE : ThetaThreeMatching.mate hm (E 0)=E 1)
    (faces : List ((cycleGraph 12).Copy H))
    (hnew : ∀ A∈faces, Set.range E ≠ Set.range (f.comp A))
    (phase : (Fin 12 → U) → Fin 2)
    (hphase : ∀ A∈faces, ∀ i : Fin 12,
      ThetaThreeMatching.mate hm (f (A i))=f (A (i+1)) ↔
        i.val%2=(phase (fun j => A j)).val)
    (S : Finset U) (m : Fin 12 → Option U) (hroot : RootExact f E S m)
    (hcover : supportAfter S (faceFunctions faces)=Finset.univ)
    (prune : PartialState U → Bool)
    (hprune : ∀ contact, ExactContacts f E contact →
      ∀ T a, Fits contact T a → prune (T,a)=true) :
    ∃ contact : Fin 12 → Option U,
      ExactContacts f E contact ∧ Fits contact S m ∧
      (Finset.univ,contact)∈enumerateFilteredStates
        (fun A => patternMatePhase (phase A)) prune S m (faceFunctions faces) := by
  obtain ⟨contact,hc⟩ := exists_exactContacts f.injective E
  have hfit := rootExact_fits hc hroot
  refine ⟨contact,hc,hfit,?_⟩
  exact enumerateFilteredContacts_complete contact (fun A => patternMatePhase (phase A))
    prune (hprune contact hc) (faceFunctions faces) (faceFunctions_injective faces)
    (actual_faces_phasedPatterns hm hdeg hvt hmin f E hE faces hnew phase hphase hc)
    S m hfit hcover

end OddContact
end

section
namespace OddContact

def foldStates {σ α : Type*} (leaf : σ → α → Option α) : List σ → α → Option α
  | [],input => some input
  | state::states,input => do
      let rest ← leaf state input
      foldStates leaf states rest

theorem foldStates_append {σ α : Type*} (leaf : σ → α → Option α)
    (xs ys : List σ) (input : α) :
    foldStates leaf (xs++ys) input =
      (foldStates leaf xs input).bind (foldStates leaf ys) := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,foldStates]
    cases h : leaf x input <;> simp [ih]

theorem foldStates_flatMap {σ α β : Type*} (leaf : σ → α → Option α)
    (xs : List β) (f : β → List σ) (input : α) :
    foldStates leaf (xs.flatMap f) input =
      xs.foldlM (fun tail x => foldStates leaf (f x) tail) input := by
  induction xs generalizing input with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,foldStates_append,List.foldlM_cons]
    cases h : foldStates leaf (f x) input <;> simp [ih]

theorem evidence_of_foldStates_mem {σ α : Type*} {leaf : σ → α → Option α}
    {Evidence : σ → Prop}
    (hleaf : ∀ state input rest, leaf state input = some rest → Evidence state)
    {states : List σ} {input rest : α} (h : foldStates leaf states input = some rest)
    {state : σ} (hm : state ∈ states) : Evidence state := by
  induction states generalizing input with
  | nil => simp at hm
  | cons first states ih =>
    cases hl : leaf first input with
    | none => simp [foldStates,hl] at h
    | some tail =>
      have hs : foldStates leaf states tail = some rest := by simpa [foldStates,hl] using h
      rcases List.mem_cons.mp hm with he | hm
      · subst state
        exact hleaf first input tail hl
      · exact ih hs hm

def foldFilteredEnumeration {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (allow : (Fin 12 → Fin n) → OverlapPattern → Bool)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) : List (Fin 12 → Fin n) → α → Option α
  | [],input => if prune (S,m) then leaf (S,m) input else some input
  | A::rest,input => ((candidatePatterns A m).filter (allow A)).foldlM (fun tail p =>
      let a := patternAssignment A p
      if Compatible S m (cycleSupport A) a then
        let nextS := S∪cycleSupport A
        let nextM := mergeAssignment m a
        if prune (nextS,nextM) then
          foldFilteredEnumeration leaf allow prune nextS nextM rest tail else some tail
      else some tail) input

theorem foldFilteredEnumeration_eq {n : ℕ} {α : Type*}
    (leaf : PartialState (Fin n) → α → Option α)
    (allow : (Fin 12 → Fin n) → OverlapPattern → Bool)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n)) (input : α) :
    foldStates leaf (enumerateFilteredStates allow prune S m faces) input =
      foldFilteredEnumeration leaf allow prune S m faces input := by
  induction faces generalizing S m input with
  | nil =>
    simp only [enumerateFilteredStates,foldFilteredEnumeration]
    cases prune (S,m) <;> simp [foldStates]
  | cons A rest ih =>
    simp only [enumerateFilteredStates,foldFilteredEnumeration,foldStates_flatMap]
    congr 1
    funext tail p
    by_cases hc : Compatible S m (cycleSupport A) (patternAssignment A p)
    · simp only [if_pos hc]
      cases hp : prune (S∪cycleSupport A,mergeAssignment m (patternAssignment A p))
      · rfl
      · exact ih _ _ _
    · simp only [if_neg hc,foldStates]

theorem evidence_of_foldFilteredEnumeration_mem {n : ℕ} {α : Type*}
    {leaf : PartialState (Fin n) → α → Option α} {Evidence : PartialState (Fin n) → Prop}
    (hleaf : ∀ state input rest, leaf state input = some rest → Evidence state)
    {allow : (Fin 12 → Fin n) → OverlapPattern → Bool}
    {prune : PartialState (Fin n) → Bool} {S : Finset (Fin n)}
    {m : Fin 12 → Option (Fin n)} {faces : List (Fin 12 → Fin n)} {input rest : α}
    (h : foldFilteredEnumeration leaf allow prune S m faces input = some rest)
    {state : PartialState (Fin n)}
    (hm : state ∈ enumerateFilteredStates allow prune S m faces) : Evidence state := by
  have hstates : foldStates leaf (enumerateFilteredStates allow prune S m faces) input = some rest := by
    rwa [foldFilteredEnumeration_eq]
  exact evidence_of_foldStates_mem hleaf hstates hm

def checkEnumeration {n : ℕ} (targets : List NextTarget) (edges : List (ℕ × ℕ))
    (known : List (List ℕ))
    (allow : (Fin 12 → Fin n) → OverlapPattern → Bool)
    (prune : PartialState (Fin n) → Bool) (S : Finset (Fin n))
    (m : Fin 12 → Option (Fin n)) (faces : List (Fin 12 → Fin n))
    (input : List Char) : Option (List Char) :=
  foldFilteredEnumeration
    (fun state => checkLeaf targets (extensionEdges edges (cycleLabel state.2)) known (cycleLabel state.2))
    allow prune S m faces input

theorem leafEvidence_of_exact_enumeration_mem {n : ℕ}
    {targets : List NextTarget} {edges : List (ℕ × ℕ)} {known : List (List ℕ)}
    {allow : (Fin 12 → Fin n) → OverlapPattern → Bool}
    {prune : PartialState (Fin n) → Bool} {S : Finset (Fin n)}
    {m : Fin 12 → Option (Fin n)} {faces : List (Fin 12 → Fin n)} {input : List Char}
    (h : checkEnumeration targets edges known allow prune S m faces input = some [])
    {state : PartialState (Fin n)}
    (hm : state ∈ enumerateFilteredStates allow prune S m faces) :
    LeafEvidence (extensionEdges edges (cycleLabel state.2)) targets
      (KnownCodeSupport known (cycleLabel state.2)) := by
  exact evidence_of_foldFilteredEnumeration_mem
    (fun _ _ _ hc => leafEvidence_of_checked hc) h hm

end OddContact
end

section
namespace StageH4
open OddContact

def target2 : NextTarget := ⟨24,[(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]⟩
def target11 : NextTarget := ⟨30,[(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29)]⟩
def target12 : NextTarget := ⟨30,[(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(12,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29)]⟩
def target13 : NextTarget := ⟨32,[(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31)]⟩
def target14 : NextTarget := ⟨30,[(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,29),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29)]⟩
def target15 : NextTarget := ⟨32,[(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31)]⟩
def target22 : NextTarget := ⟨36,[(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]⟩
def target23 : NextTarget := ⟨36,[(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]⟩
def target24 : NextTarget := ⟨36,[(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]⟩
def target25 : NextTarget := ⟨40,[(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,39),(14,15),(15,16),(15,24),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]⟩
def successors02 : List NextTarget := [target11,target12,target13,target14,target15]
def successors11 : List NextTarget := [target22,target23]
def successors12 : List NextTarget := []
def successors13 : List NextTarget := []
def successors14 : List NextTarget := [target24]
def successors15 : List NextTarget := [target25]
def successors22 : List NextTarget := []
def successors23 : List NextTarget := []
def successors24 : List NextTarget := []
def successors25 : List NextTarget := []
end StageH4
end

section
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
end

section
namespace OddContact
open SimpleGraph Function
open Fin.NatCast
theorem old_path_agrees_with_cycle_path {U V : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12≤r.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    {u v : U} {i j : Fin 12} (p : H.Walk u v) (q : (cycleGraph 12).Walk i j)
    (hp : p.IsPath) (hq : q.IsPath) (hi : E i=f u) (hj : E j=f v)
    (hsmall : p.length+q.length<12) :
    p.length=q.length ∧ ∀ k : ℕ, f (p.getVert k)=E (q.getVert k) := by
  let P := (p.map f.toHom).copy hi.symm hj.symm
  let Q := q.map E.toHom
  have hP : P.IsPath := by
    simpa only [P, Walk.isPath_copy] using
      (Walk.isPath_map_iff_of_injective f.injective).mpr hp
  have hQ : Q.IsPath :=
    (Walk.isPath_map_iff_of_injective E.injective).mpr hq
  have heq : P=Q := CubicDodecagonIntersection.paths_eq_of_add_lt_girth hmin hP hQ
    (by simpa [P,Q] using hsmall)
  constructor
  · have hh := congrArg Walk.length heq
    simpa [P,Q] using hh
  · intro k
    have hh := congrArg (fun r : G.Walk (E i) (E j) => r.getVert k) heq
    change f.toHom (p.getVert k)=E.toHom (q.getVert k)
    simpa only [P,Q,Walk.getVert_copy,Walk.getVert_map] using hh

set_option maxRecDepth 100000 in
theorem forwardArc_isPath : ∀ s : Fin 12, ∀ d : Fin 7, (forwardArc s d.val).IsPath := by
  intro s d
  rw [Walk.isPath_def]
  have hfinite : ∀ s : Fin 12, ∀ d : Fin 7, (forwardArc s d.val).support.Nodup := by decide
  exact hfinite s d

def lengthPairBool {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (m : Fin 12 → Option U) (i j : Fin 12) : Bool :=
  match m i,m j with
  | some u,some v =>
      let d := (j-i).val
      if d≤6 then
        match lengths u v with
        | none => true
        | some length => if length+d<12 then decide (length=d) else true
      else true
  | _,_ => true
def lengthPruneBool {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (m : Fin 12 → Option U) : Bool :=
  (List.finRange 12).all (fun i => (List.finRange 12).all (lengthPairBool lengths m i))

theorem lengthPairBool_sound {U V : Type*} [DecidableEq U]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) (i j : Fin 12) : lengthPairBool lengths m i j=true := by
  cases hi : m i with
  | none => simp [lengthPairBool,hi]
  | some u =>
    cases hj : m j with
    | none => simp [lengthPairBool,hi,hj]
    | some v =>
      by_cases hd : (j-i).val≤6
      · cases hs : lengths u v with
        | none => simp [lengthPairBool,hi,hj,hd,hs]
        | some d =>
          by_cases hshort : d+(j-i).val<12
          · obtain ⟨p,hp,hlen⟩ := hl u v d hs
            have hv := valid_of_oracle ho hp
            have hEi := (hc i u).mp (hm.forced hi)
            have hEj := (hc j v).mp (hm.forced hj)
            have hcancel : i+((j-i).val : Fin 12)=j := by simp
            have hEnd : E (i+((j-i).val : Fin 12))=f v := by rw [hcancel]; exact hEj
            have hh := old_path_agrees_with_cycle_path hmin f E
              (oldPathFromValid H u v p hv) (forwardArc i (j-i).val)
              (oldPathFromValid_isPath H u v p hv)
              (forwardArc_isPath i ⟨(j-i).val,by omega⟩) hEi hEnd (by
                simp only [oldPathFromValid_length,forwardArc_length,hlen]
                exact hshort)
            have heq : d=(j-i).val := by
              simpa only [oldPathFromValid_length,forwardArc_length,hlen] using hh.1
            simp only [lengthPairBool,hi,hj,hd,hs,hshort,↓reduceIte,decide_eq_true_eq]
            exact heq
          · simp [lengthPairBool,hi,hj,hd,hs,hshort]
      · simp [lengthPairBool,hi,hj,hd]

def shortLengthPrune {U : Type*} [DecidableEq U]
    (lengths : U → U → Option ℕ) (state : PartialState U) : Bool :=
  lengthPruneBool lengths state.2

theorem shortLengthPrune_sound {U V : Type*} [DecidableEq U]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12 ≤ q.length)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) {contact : Fin 12 → Option U}
    (hc : ExactContacts f E contact) (S : Finset U) (m : Fin 12 → Option U)
    (hm : Fits contact S m) : shortLengthPrune lengths (S,m)=true := by
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j _
  exact lengthPairBool_sound hmin oracle ho lengths hl f E hc S m hm i j

end OddContact
end

section
namespace OddContact
open SimpleGraph Function

def allNecessaryPrune {U : Type*} [DecidableEq U]
    (neighbors : U → Finset U) (anchor : U) (lengths : U → U → Option ℕ)
    (state : PartialState U) : Bool :=
  degreePruneBool neighbors state.2 && parityPrune anchor lengths state &&
    shortLengthPrune lengths state

theorem allNecessaryPrune_sound {U V : Type*} [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v≤3) (hbip : G.IsBipartite)
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (neighbors : U → Finset U) (hneighbors : ∀ u v, v∈neighbors u → H.Adj u v)
    (oracle : U → U → Option (List U)) (ho : OracleValid H oracle)
    (lengths : U → U → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (anchor : U) (f : H.Copy G) (E : (cycleGraph 12).Copy G) (h1 : E 1=f anchor)
    {contact : Fin 12 → Option U} (hc : ExactContacts f E contact)
    (S : Finset U) (m : Fin 12 → Option U) (hm : Fits contact S m) :
    allNecessaryPrune neighbors anchor lengths (S,m)=true := by
  simp only [allNecessaryPrune,Bool.and_eq_true]
  exact ⟨⟨degreePruneBool_sound hdeg neighbors hneighbors f E hc hm,
    parityPrune_sound hbip oracle ho lengths hl anchor f E h1 hc S m hm⟩,
    shortLengthPrune_sound hmin oracle ho lengths hl f E hc S m hm⟩

end OddContact
end

section
namespace OddContact
open SimpleGraph Function

def rowRootAssignment {U : Type*} (center anchor other : U) (i : Fin 12) : Option U :=
  if i=0 then some center else if i=1 then some anchor else if i=11 then some other else none

def rowRootSupport {U : Type*} [Fintype U] [DecidableEq U]
    (center anchor other unused : U) : Finset U :=
  insert unused (assignmentSupport (rowRootAssignment center anchor other))

theorem rowRoot_forced {U V : Type*} {f : U → V} {E : Fin 12 → V}
    (center anchor other : U) (h0 : E 0=f center) (h1 : E 1=f anchor) (h11 : E 11=f other) :
    ∀ i u, rowRootAssignment center anchor other i=some u → E i=f u := by
  intro i u hi
  by_cases hi0 : i=0
  · subst i
    simp only [rowRootAssignment,ite_true,Option.some.injEq] at hi
    subst u
    exact h0
  by_cases hi1 : i=1
  · subst i
    simp only [rowRootAssignment,show (1 : Fin 12)≠0 from by decide,ite_false,ite_true,
      Option.some.injEq] at hi
    subst u
    exact h1
  by_cases hi11 : i=11
  · subst i
    simp only [rowRootAssignment,show (11 : Fin 12)≠0 from by decide,
      show (11 : Fin 12)≠1 from by decide,ite_false,ite_true,Option.some.injEq] at hi
    subst u
    exact h11
  simp only [rowRootAssignment,hi0,hi1,hi11,ite_false] at hi
  cases hi

theorem rowRoot_exact {U V : Type*} [Fintype U] [DecidableEq U]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hmin : ∀ v (q : G.Walk v v), q.IsCycle → 12≤q.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (center anchor other unused : U)
    (h0 : E 0=f center) (h1 : E 1=f anchor) (h11 : E 11=f other)
    (hadj : H.Adj center unused) (hna : unused≠anchor) (hno : unused≠other) :
    RootExact f E (rowRootSupport center anchor other unused)
      (rowRootAssignment center anchor other) := by
  have habsent : f unused∉Set.range E := by
    apply unused_neighbor_not_on_cycle hmin E 0 (f unused)
    · rw [h0]
      exact f.toHom.map_rel' hadj
    · change f unused≠E 1
      rw [h1]
      exact fun h => hna (f.injective h)
    · change f unused≠E 11
      rw [h11]
      exact fun h => hno (f.injective h)
  exact (rootExact_of_forced E.injective (rowRootAssignment center anchor other)
    (rowRoot_forced center anchor other h0 h1 h11)).insert_absent unused habsent

end OddContact
end

section
namespace StageH4.Row02
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)]
abbrev H := OddContact.natEdgeGraph 24 edges
def center : Fin 24 := 1
def anchor : Fin 24 := 12
def neighbors : Fin 24 → Finset (Fin 24) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7},{6,8},{7,9},{1,8},{0,11},{2,10},{1,2},{0,3},{1,15},{14,16},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22}]

def face0Labels : Fin 12 → Fin 24 := ![0,4,5,6,7,8,9,1,12,2,11,10]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 24 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 24 := ![0,10,11,2,18,19,20,21,22,23,3,13]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def indexed : Fin 3 → (cycleGraph 12).Copy H := ![face0,face1,face2]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2]
def faces : List (Fin 12 → Fin 24) := faceFunctions copies
def links : List (PhaseConstraint 3) := [(0,0,1,0),(0,0,2,0)]
def stored : Fin 3 → Fin 2 := ![1,0,0]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  unfold SharedPhaseConstraint
  decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 3 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_stage2_3_2.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 24) : Fin 2 := if A=face0Labels then 1 else (if A=face1Labels then 0 else (if A=face2Labels then 0 else (0)))

set_option maxRecDepth 100000 in
theorem phase_binding : ∀ a, phase (fun i => indexed a i)=stored a := by decide
theorem copies_indexed : ∀ A∈copies, ∃ a : Fin 3, A=indexed a := by
  intro A hA
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

private theorem family_ne01 : Set.range face0≠Set.range face1 := by
  intro h
  have hy : (4 : Fin 24)∈Set.range face0 := by decide
  have hn : (4 : Fin 24)∉Set.range face1 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (4 : Fin 24)∈Set.range face0 := by decide
  have hn : (4 : Fin 24)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face1≠Set.range face2 := by
  intro h
  have hy : (12 : Fin 24)∈Set.range face1 := by decide
  have hn : (12 : Fin 24)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 24 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face1 face2 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 2 → (cycleGraph 12).Copy H := ![face0,face1]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face2) hm)

def codes : Fin 24 → ℕ := ![4601737021747562891117359371380063017935488,4944659277660693318681877593463340706349132,3932497479169199716995952272108422431515403,8141541894600167175415728160652654644352077,91501706696720384,1415920330065436428624402027611568280191364,1769900412581798001998619272173475853521349,2123883195741719101235562031104287688917510,2478033419451679872753961068122382129730119,353980082516359097484694086952476186251329,14853538719712673425259433191534539456,3495553314889610909287180951988823476674698,359511021300526120583836349031678981972034,1061940184267959332068792674785182459101184,5308491344957338340247769616070277473243201,5663678619618340737692622601536179888251792,6017661360590610938906511106111131644916689,1061940247621112036918020297289699020256259,6725621567398735799944516016470895031230594,7079601628908796436732923962752262269379730,7433580361428130772091925924141406625281235,7787474044124766325924959688278866098996502,8135924538178660212064002325263727040746839,8136010958989070456336903442286066977747139]
def oracle : Fin 24 → Fin 24 → Option (List (Fin 24)) := packedTraceOracle (by decide) codes
def distance : Fin 24 → Fin 24 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0]]
def lengths (u v : Fin 24) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down

def next (u v : Fin 24) : Fin 24 :=
  ⟨packedCell codes u v % 24, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 24) : Prop :=
  (∀ v : Fin 24, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 24, distance u v≤24) ∧
  (∀ v : Fin 24, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)

instance (u : Fin 24) : Decidable (RowGood u) := by
  unfold RowGood
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b00 : PLift (RowGood 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b01 : PLift (RowGood 1) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b02 : PLift (RowGood 2) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b03 : PLift (RowGood 3) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b04 : PLift (RowGood 4) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b05 : PLift (RowGood 5) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b06 : PLift (RowGood 6) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b07 : PLift (RowGood 7) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b08 : PLift (RowGood 8) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b09 : PLift (RowGood 9) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b10 : PLift (RowGood 10) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b11 : PLift (RowGood 11) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b12 : PLift (RowGood 12) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b13 : PLift (RowGood 13) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b14 : PLift (RowGood 14) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b15 : PLift (RowGood 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b16 : PLift (RowGood 16) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b17 : PLift (RowGood 17) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b18 : PLift (RowGood 18) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b19 : PLift (RowGood 19) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b20 : PLift (RowGood 20) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b21 : PLift (RowGood 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b22 : PLift (RowGood 22) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b23 : PLift (RowGood 23) := ⟨by decide +kernel⟩
theorem all_rows : ∀ u : Fin 24, RowGood u := by
  intro u
  fin_cases u
  · exact b00.down
  · exact b01.down
  · exact b02.down
  · exact b03.down
  · exact b04.down
  · exact b05.down
  · exact b06.down
  · exact b07.down
  · exact b08.down
  · exact b09.down
  · exact b10.down
  · exact b11.down
  · exact b12.down
  · exact b13.down
  · exact b14.down
  · exact b15.down
  · exact b16.down
  · exact b17.down
  · exact b18.down
  · exact b19.down
  · exact b20.down
  · exact b21.down
  · exact b22.down
  · exact b23.down
theorem distance_zero (u v : Fin 24) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 24) : distance u v≤24 := (all_rows u).2.1 v
theorem local_step (u v : Fin 24) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 24) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    24 u (distance_bound u v)
  refine ⟨p,?_,hvalid,hlen⟩
  dsimp only [oracle,packedTraceOracle,packedHop,next]
  dsimp only [next] at hp
  exact hp

theorem oracle_valid : OracleValid H oracle := by
  intro u v
  obtain ⟨p,hp,hvalid,_⟩ := oracle_facts u v
  simpa only [hp,OracleEntryValid] using hvalid

theorem lengths_valid : LengthSummaryValid oracle lengths := by
  intro u v d hd
  obtain ⟨p,hp,_,hlen⟩ := oracle_facts u v
  refine ⟨p,hp,?_⟩
  change some (distance u v)=some d at hd
  exact hlen.trans (Option.some.inj hd)

def S : Finset (Fin 24) := {1, 9, 12, 14}
def rootM (other : Fin 24) : Fin 12 → Option (Fin 24) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 24) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 24)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 24) : List (PartialState (Fin 24)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 24 := 9
def portQ : Fin 24 := 14
def centerFace : Fin 3 := 0
def centerPos : Fin 12 := 7
theorem centerFace_eq : indexed centerFace centerPos=center := by decide
theorem centerMate_eq : phaseNeighbor (fun i => indexed centerFace i) (stored centerFace) centerPos=anchor := by decide
set_option maxRecDepth 100000 in
theorem faces_cover : supportAfter S faces=Finset.univ := by decide
theorem root_supportP : rowRootSupport center anchor portP portQ=S := by decide
theorem root_supportQ : rowRootSupport center anchor portQ portP=S := by decide
theorem adj_anchor : H.Adj center anchor := by decide
theorem adj_portP : H.Adj center portP := by decide
theorem adj_portQ : H.Adj center portQ := by decide
theorem anchor_ne_portP : anchor≠portP := by decide
theorem anchor_ne_portQ : anchor≠portQ := by decide
theorem ports_ne : portP≠portQ := by decide

def expected9 : List (PartialState (Fin 24)) := [(Finset.univ,![some 1,some 12,none,none,none,none,none,none,none,none,some 8,some 9]),(Finset.univ,![some 1,some 12,none,none,none,none,some 23,some 22,none,none,some 8,some 9]),(Finset.univ,![some 1,some 12,some 2,some 11,none,none,none,none,none,none,some 8,some 9]),(Finset.univ,![some 1,some 12,none,none,none,none,none,none,some 6,some 7,some 8,some 9])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream9_exact_box : PLift (stream 9=expected9) := ⟨by decide +kernel⟩
theorem stream9_exact : stream 9=expected9 := stream9_exact_box.down
def input9 : List Char := OddContact.leafChars 116 0x7de75c6da5d65544d24503ce34c2ca2481c61440c20400578607de75c5d65544d24503ce34c2ca2481c61440c20400173435dd71b68c04920718510040c8607de75c6da5d65544d24503ce34c2ca2481c61440c2040097
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves9_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors02
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected9 input9=some []) := ⟨by decide +kernel⟩
theorem enumeration9_checked : checkEnumeration StageH4.successors02
    edges [] allow prune S (rootM 9) faces input9=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 9) faces=expected9 from stream9_exact]
  exact leaves9_checked.down

def expected14 : List (PartialState (Fin 24)) := [(Finset.univ,![some 1,some 12,none,none,none,none,none,none,none,none,some 15,some 14]),(Finset.univ,![some 1,some 12,none,none,none,none,none,none,some 17,some 16,some 15,some 14]),(Finset.univ,![some 1,some 12,some 2,some 11,none,none,none,none,none,none,some 15,some 14])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream14_exact_box : PLift (stream 14=expected14) := ⟨by decide +kernel⟩
theorem stream14_exact : stream 14=expected14 := stream14_exact_box.down
def input14 : List Char := OddContact.leafChars 84 0x71d79f8215d65544d24503ce34c2ca2481c61440c20400d74935155970d17de75c6da30240c69b71d79f8215d65544d24503ce34c2ca2481c61440c2040117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves14_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors02
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected14 input14=some []) := ⟨by decide +kernel⟩
theorem enumeration14_checked : checkEnumeration StageH4.successors02
    edges [] allow prune S (rootM 14) faces input14=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 14) faces=expected14 from stream14_exact]
  exact leaves14_checked.down

end StageH4.Row02
end

section
namespace OddContact
open SimpleGraph Function

def KnownFacesValid {n : ℕ} {H : SimpleGraph (Fin n)}
    (known : List (List ℕ)) (faces : List ((cycleGraph 12).Copy H)) : Prop :=
  ∀ c∈known, ∃ A∈faces, c.toFinset=Finset.univ.image (fun i => (A i).val)

def knownFaceCodes {n : ℕ} {H : SimpleGraph (Fin n)}
    (faces : List ((cycleGraph 12).Copy H)) : List (List ℕ) :=
  faces.map (fun A => List.ofFn (fun i => (A i).val))

lemma knownFaceCodes_valid {n : ℕ} {H : SimpleGraph (Fin n)}
    (faces : List ((cycleGraph 12).Copy H)) : KnownFacesValid (knownFaceCodes faces) faces := by
  intro c hc
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hc
  refine ⟨A,hA,?_⟩
  ext z
  simp only [List.mem_toFinset,List.mem_ofFn,Finset.mem_image,Finset.mem_univ,true_and]

lemma knownCodeSupport_false_of_actual_freshness {n : ℕ} {V : Type*}
    {H : SimpleGraph (Fin n)} {G : SimpleGraph V}
    (f : H.Copy G) (E : (cycleGraph 12).Copy G)
    (faces : List ((cycleGraph 12).Copy H))
    (hnew : ∀ A∈faces, Set.range E≠Set.range (f.comp A))
    (known : List (List ℕ)) (hknown : KnownFacesValid known faces)
    (contact : Fin 12 → Option (Fin n)) (F : ℕ → V)
    (hOld : ∀ u : Fin n, F u.val=f u)
    (hNew : ∀ i : Fin 12, F (cycleLabel contact i)=E i) :
    KnownCodeSupport known (cycleLabel contact) → False := by
  rintro ⟨index,c,hlookup,hs⟩
  have hc : c∈known := List.mem_of_getElem? hlookup
  obtain ⟨A,hA,hcodes⟩ := hknown c hc
  apply hnew A hA
  exact range_eq_of_code_support_eq F (cycleLabel contact) (fun i => (A i).val)
    E (fun i => f (A i)) (fun i => (hNew i).symm) (fun i => (hOld (A i)).symm)
    (hs.trans hcodes)

theorem row_transition_of_checked {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : ThetaThreeMatching.HasMate G)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (oldEdges : List (ℕ × ℕ))
    (hb : ∀ e∈oldEdges, e.1<n ∧ e.2<n ∧ e.1≠e.2)
    (f : (natEdgeGraph n oldEdges).Copy G) (E : (cycleGraph 12).Copy G)
    (hE : ThetaThreeMatching.mate hm (E 0)=E 1)
    (faces : List ((cycleGraph 12).Copy (natEdgeGraph n oldEdges)))
    (hnew : ∀ A∈faces, Set.range E≠Set.range (f.comp A))
    (phase : (Fin 12 → Fin n) → Fin 2)
    (hphase : ∀ A∈faces, ∀ i : Fin 12,
      ThetaThreeMatching.mate hm (f (A i))=f (A (i+1)) ↔
        i.val%2=(phase (fun j => A j)).val)
    (S : Finset (Fin n)) (m : Fin 12 → Option (Fin n))
    (hroot : RootExact f E S m)
    (hcover : supportAfter S (faceFunctions faces)=Finset.univ)
    (neighbors : Fin n → Finset (Fin n))
    (hneighbors : ∀ u v, v∈neighbors u → (natEdgeGraph n oldEdges).Adj u v)
    (oracle : Fin n → Fin n → Option (List (Fin n)))
    (ho : OracleValid (natEdgeGraph n oldEdges) oracle)
    (lengths : Fin n → Fin n → Option ℕ) (hl : LengthSummaryValid oracle lengths)
    (anchor : Fin n) (h1 : E 1=f anchor)
    (targets : List NextTarget) (known : List (List ℕ))
    (hknown : KnownFacesValid known faces) (input : List Char)
    (checked : checkEnumeration targets oldEdges known
      (fun A => patternMatePhase (phase A)) (allNecessaryPrune neighbors anchor lengths)
      S m (faceFunctions faces) input=some []) :
    ∃ (index : ℕ) (target : NextTarget), targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  obtain ⟨contact,hc,_,hmem⟩ := actual_contacts_phased hm avoid.degree hvt avoid.girth
    f E hE faces hnew phase hphase S m hroot hcover
    (allNecessaryPrune neighbors anchor lengths)
    (fun contact hc T a hfit => allNecessaryPrune_sound avoid.degree avoid.bipartite avoid.girth
      neighbors hneighbors oracle ho lengths hl anchor f E h1 hc T a hfit)
  have evidence := leafEvidence_of_exact_enumeration_mem checked hmem
  obtain ⟨R,hOld,hNew⟩ := actual_extension_realization oldEdges hb f E hc
  exact next_of_leafEvidence R avoid
    (knownCodeSupport_false_of_actual_freshness f E faces hnew known hknown contact R.labels hOld hNew)
    evidence

end OddContact
end

section
namespace OldOrFresh
open SimpleGraph Function OddContact
open Fin.NatCast

theorem other_port_cases {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (f : H.Copy G)
    (E : (cycleGraph 12).Copy G) (center anchor p q : U)
    (ha : H.Adj center anchor) (hp : H.Adj center p) (hq : H.Adj center q)
    (hap : anchor ≠ p) (haq : anchor ≠ q) (hpq : p ≠ q)
    (h0 : E 0 = f center) (h1 : E 1 = f anchor) :
    E 11 = f p ∨ E 11 = f q := by
  classical
  have hN := ThetaTwoCoverage.neighborFinset_of_three hdeg (f center) (f anchor) (f p) (f q)
    (f.toHom.map_rel' ha) (f.toHom.map_rel' hp) (f.toHom.map_rel' hq)
    (fun h => hap (f.injective h)) (fun h => haq (f.injective h)) (fun h => hpq (f.injective h))
  have hadj : G.Adj (f center) (E 11) := by
    rw [←h0]
    exact E.toHom.map_rel' (by decide)
  have hh := (G.mem_neighborFinset _ _).mpr hadj
  rw [hN] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with h | h | h
  · exact False.elim ((by decide : (11 : Fin 12) ≠ 1) (E.injective (h.trans h1.symm)))
  · exact Or.inl h
  · exact Or.inr h

theorem both_root_cases_cover {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hmin : ∀ v (r : G.Walk v v), r.IsCycle → 12 ≤ r.length)
    (f : H.Copy G) (E : (cycleGraph 12).Copy G) (center anchor p q : U)
    (ha : H.Adj center anchor) (hp : H.Adj center p) (hq : H.Adj center q)
    (hap : anchor ≠ p) (haq : anchor ≠ q) (hpq : p ≠ q)
    (h0 : E 0 = f center) (h1 : E 1 = f anchor) :
    (E 11 = f p ∧ RootExact f E (rowRootSupport center anchor p q)
      (rowRootAssignment center anchor p)) ∨
    (E 11 = f q ∧ RootExact f E (rowRootSupport center anchor q p)
      (rowRootAssignment center anchor q)) := by
  rcases other_port_cases hdeg f E center anchor p q ha hp hq hap haq hpq h0 h1 with h | h
  · exact Or.inl ⟨h,rowRoot_exact hmin f E center anchor p q h0 h1 h hq haq.symm hpq.symm⟩
  · exact Or.inr ⟨h,rowRoot_exact hmin f E center anchor q p h0 h1 h hp hap.symm hpq⟩

end OldOrFresh
end

section
namespace ThetaFiveMissing.Orientation
open SimpleGraph ThetaThreeMatching
open Fin.NatCast

def centerFirst {V : Type*} {G : SimpleGraph V} (E : (cycleGraph 12).Copy G) :
    (cycleGraph 12).Copy G := DodecagonTheta.reparam E 1 true

@[simp] theorem centerFirst_zero {V : Type*} {G : SimpleGraph V}
    (E : (cycleGraph 12).Copy G) : centerFirst E 0 = E 1 := rfl

@[simp] theorem centerFirst_one {V : Type*} {G : SimpleGraph V}
    (E : (cycleGraph 12).Copy G) : centerFirst E 1 = E 0 := by
  change E (DodecagonTheta.reindex 1 true 1) = E 0
  simp [DodecagonTheta.reindex]

@[simp] theorem centerFirst_eleven {V : Type*} {G : SimpleGraph V}
    (E : (cycleGraph 12).Copy G) : centerFirst E 11 = E 2 := rfl

theorem range_centerFirst {V : Type*} {G : SimpleGraph V}
    (E : (cycleGraph 12).Copy G) : Set.range (centerFirst E) = Set.range E :=
  DodecagonTheta.range_reparam E 1 true

theorem matching_centerFirst {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hm : HasMate G) (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (E : (cycleGraph 12).Copy G) (hE : mate hm (E 0) = E 1) :
    mate hm (centerFirst E 0) = centerFirst E 1 := by
  simp only [centerFirst_zero,centerFirst_one]
  have h := mate_involution hm hvt (E 0)
  rwa [hE] at h

end ThetaFiveMissing.Orientation
end

section
namespace OddContact
open SimpleGraph Function ThetaThreeMatching DistinctSupportIncidence
open ThetaFiveMissing.Orientation

structure CertifiedRow (n : ℕ) where
  edges : List (ℕ × ℕ)
  bounds : ∀ e∈edges, e.1<n ∧ e.2<n ∧ e.1≠e.2
  center : Fin n
  anchor : Fin n
  portP : Fin n
  portQ : Fin n
  adj_anchor : (natEdgeGraph n edges).Adj center anchor
  adj_portP : (natEdgeGraph n edges).Adj center portP
  adj_portQ : (natEdgeGraph n edges).Adj center portQ
  distinctAP : anchor≠portP
  distinctAQ : anchor≠portQ
  distinctPQ : portP≠portQ
  k : ℕ
  indexed : Fin k → (cycleGraph 12).Copy (natEdgeGraph n edges)
  copies : List ((cycleGraph 12).Copy (natEdgeGraph n edges))
  copies_indexed : ∀ A∈copies, ∃ a, A=indexed a
  links : List (PhaseConstraint k)
  stored : Fin k → Fin 2
  shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c
  unique : ∀ sigma : Fin k → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored
  phase : (Fin 12 → Fin n) → Fin 2
  phase_binding : ∀ a, phase (fun i => indexed a i)=stored a
  centerFace : Fin k
  centerPos : Fin 12
  centerFace_eq : indexed centerFace centerPos=center
  centerMate_eq : phaseNeighbor (fun i => indexed centerFace i) (stored centerFace) centerPos=anchor
  familyVertex : Fin n
  family : SupportFamily (natEdgeGraph n edges) familyVertex 3
  knownCount : ℕ
  known : Fin knownCount → (cycleGraph 12).Copy (natEdgeGraph n edges)
  known_small : knownCount<3
  known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin knownCount, Set.range A=Set.range (known j)
  S : Finset (Fin n)
  root_supportP : rowRootSupport center anchor portP portQ=S
  root_supportQ : rowRootSupport center anchor portQ portP=S
  faces_cover : supportAfter S (faceFunctions copies)=Finset.univ
  neighbors : Fin n → Finset (Fin n)
  neighbors_valid : ∀ u v, v∈neighbors u → (natEdgeGraph n edges).Adj u v
  oracle : Fin n → Fin n → Option (List (Fin n))
  oracle_valid : OracleValid (natEdgeGraph n edges) oracle
  lengths : Fin n → Fin n → Option ℕ
  lengths_valid : LengthSummaryValid oracle lengths
  targets : List NextTarget
  inputP : List Char
  inputQ : List Char
  checkedP : checkEnumeration targets edges []
    (fun A => patternMatePhase (phase A)) (allNecessaryPrune neighbors anchor lengths)
    S (rowRootAssignment center anchor portP) (faceFunctions copies) inputP=some []
  checkedQ : checkEnumeration targets edges []
    (fun A => patternMatePhase (phase A)) (allNecessaryPrune neighbors anchor lengths)
    S (rowRootAssignment center anchor portQ) (faceFunctions copies) inputQ=some []

theorem CertifiedRow.next_copy {n : ℕ} (row : CertifiedRow n)
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : HasMate G) (hdeg : ∀ v, G.degree v=3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (f : (natEdgeGraph n row.edges).Copy G) :
    ∃ (index : ℕ) (target : NextTarget), row.targets[index]?=some target ∧
      (natEdgeGraph target.vertexCount target.edges) ⊑ G := by
  have hp := stored_phases_of_constraints hm hvt avoid.girth f row.indexed row.links row.stored
    row.shared row.unique
  have hanchor : mate hm (f row.center)=f row.anchor := by
    have h := hp.2 row.centerFace row.centerPos
    rw [row.centerFace_eq,row.centerMate_eq] at h
    exact h
  have hphase : ∀ A∈row.copies, ∀ i : Fin 12,
      mate hm (f (A i))=f (A (i+1)) ↔ i.val%2=(row.phase (fun j => A j)).val := by
    intro A hA i
    obtain ⟨a,rfl⟩ := row.copies_indexed A hA
    rw [row.phase_binding a]
    exact hp.1 a i
  obtain ⟨E,h0,h1,hmatch,hnew⟩ := fresh_matched_cycle hm hvt avoid.girth row.family f hanchor
    row.copies row.known row.known_small row.known_at_center
  let K := centerFirst E
  have hK0 : K 0=f row.center := by simpa only [K,centerFirst_zero] using h1
  have hK1 : K 1=f row.anchor := by simpa only [K,centerFirst_one] using h0
  have hKM : mate hm (K 0)=K 1 := matching_centerFirst hm hvt E hmatch
  have hKN : ∀ A∈row.copies, Set.range K≠Set.range (f.comp A) := by
    intro A hA he
    exact hnew A hA ((range_centerFirst E).symm.trans he)
  have hknown : KnownFacesValid [] row.copies := by intro c hc; simp at hc
  rcases OldOrFresh.both_root_cases_cover hdeg avoid.girth f K row.center row.anchor row.portP row.portQ
    row.adj_anchor row.adj_portP row.adj_portQ row.distinctAP row.distinctAQ row.distinctPQ hK0 hK1 with
    ⟨_,hr⟩ | ⟨_,hr⟩
  · rw [row.root_supportP] at hr
    exact row_transition_of_checked avoid hm hvt row.edges row.bounds f K hKM row.copies hKN
      row.phase hphase row.S (rowRootAssignment row.center row.anchor row.portP) hr row.faces_cover
      row.neighbors row.neighbors_valid row.oracle row.oracle_valid row.lengths row.lengths_valid
      row.anchor hK1 row.targets [] hknown row.inputP row.checkedP
  · rw [row.root_supportQ] at hr
    exact row_transition_of_checked avoid hm hvt row.edges row.bounds f K hKM row.copies hKN
      row.phase hphase row.S (rowRootAssignment row.center row.anchor row.portQ) hr row.faces_cover
      row.neighbors row.neighbors_valid row.oracle row.oracle_valid row.lengths row.lengths_valid
      row.anchor hK1 row.targets [] hknown row.inputQ row.checkedQ

end OddContact
end

section
namespace StageH4.Instance02
open SimpleGraph Function OddContact
open StageH4.Row02

def row : CertifiedRow 24 where
  edges := edges
  bounds := by decide
  center := center
  anchor := anchor
  portP := portP
  portQ := portQ
  adj_anchor := adj_anchor
  adj_portP := adj_portP
  adj_portQ := adj_portQ
  distinctAP := anchor_ne_portP
  distinctAQ := anchor_ne_portQ
  distinctPQ := ports_ne
  k := 3
  indexed := indexed
  copies := copies
  copies_indexed := copies_indexed
  links := links
  stored := stored
  shared := links_shared
  unique := phases_unique
  phase := phase
  phase_binding := phase_binding
  centerFace := centerFace
  centerPos := centerPos
  centerFace_eq := centerFace_eq
  centerMate_eq := centerMate_eq
  familyVertex := supportVertex
  family := family
  knownCount := 2
  known := known
  known_small := by decide
  known_at_center := known_at_center
  S := S
  root_supportP := root_supportP
  root_supportQ := root_supportQ
  faces_cover := faces_cover
  neighbors := neighbors
  neighbors_valid := neighbors_valid
  oracle := oracle
  oracle_valid := oracle_valid
  lengths := lengths
  lengths_valid := lengths_valid
  targets := StageH4.successors02
  inputP := input9
  inputQ := input14
  checkedP := enumeration9_checked
  checkedQ := enumeration14_checked

theorem next_copy {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (f : H.Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (StageH4.successors02)[index]?=some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  row.next_copy avoid hm hdeg hvt f

end StageH4.Instance02
end

section
namespace StageH4.Row11
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29)]
abbrev H := OddContact.natEdgeGraph 30 edges
def center : Fin 30 := 3
def anchor : Fin 30 := 13
def neighbors : Fin 30 → Finset (Fin 30) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7},{6,8},{7,9,29},{1,8},{0,11},{2,10,24},{1,2},{0,3},{1,15},{14,16},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22},{11,25},{24,26},{25,27},{26,28},{27,29},{8,28}]

def face0Labels : Fin 12 → Fin 30 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 30 := ![0,10,11,2,18,19,20,21,22,23,3,13]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 30 := ![0,4,5,6,7,8,9,1,12,2,11,10]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 30 := ![1,9,8,29,28,27,26,25,24,11,2,12]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def indexed : Fin 4 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3]
def faces : List (Fin 12 → Fin 30) := faceFunctions copies
def links : List (PhaseConstraint 4) := [(0,3,1,3),(2,5,3,2)]
def stored : Fin 4 → Fin 2 := ![0,0,1,1]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  unfold SharedPhaseConstraint
  decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_incidence1_8.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 30) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 1 else (if A=face3Labels then 1 else (0))))

set_option maxRecDepth 100000 in
theorem phase_binding : ∀ a, phase (fun i => indexed a i)=stored a := by decide
theorem copies_indexed : ∀ A∈copies, ∃ a : Fin 4, A=indexed a := by
  intro A hA
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private theorem family_ne01 : Set.range face0≠Set.range face1 := by
  intro h
  have hy : (12 : Fin 30)∈Set.range face0 := by decide
  have hn : (12 : Fin 30)∉Set.range face1 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (14 : Fin 30)∈Set.range face0 := by decide
  have hn : (14 : Fin 30)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face1≠Set.range face2 := by
  intro h
  have hy : (18 : Fin 30)∈Set.range face1 := by decide
  have hn : (18 : Fin 30)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 30 := 11
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face1 face2 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 2 → (cycleGraph 12).Copy H := ![face0,face1]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face2) hm)
  · exact False.elim ((by decide : center∉Set.range face3) hm)

def codes : Fin 30 → ℕ := ![97336936984847582233341892051259133378787434225246848,218927938759816846299677406490828864380763943040761932,291523829326461522712573617160608551024992465143472907,316229238594913692229165456891511840057465033831797837,121596936225931122794546578081994747326875294272323584,145951770685432293697249786283498219461860521289990532,170277279418627259399135945603330073310785453484691909,194602608318612946850720651104992502037692105715384838,705434454865416387887484863331792460615736613274423879,194602598214605468803123007985561256583832532003590209,4180915410174879144753069565603052083803648837071552,57012482914117920410328355186853528738700873341345930,24325418838896601363728440336561115907849472996286530,1061940184267959332068792674785182459101184,24325326050444810601462360626101316685055845103046721,340554564637572148210688652739642281567334126705501072,364879890683062450208165945226709717140894646091969489,389128012323891817282957281907665004316217729606235139,48650652096998260080408780371651610154442030290837634,437855868819533348245999197582096771204492479605843090,462181194865023646235023554203309320234867191591548115,486506520910513859174225212042995901067990218695066902,510831846955998628924784128214988490773960647266620759,72975978143544968728504137313897544649242769867157699,608133151110001017121774884077134591801183400295707339,632458475710190639546502070430467472379461163695572504,656783708984580912998131183025217699208127489182635609,681103097679669555544047522909813763645285265488586522,705048433299453820124346087441457041638173691884713819,705054372092678293254120669083000450452324198641598984]
def oracle : Fin 30 → Fin 30 → Option (List (Fin 30)) := packedTraceOracle (by decide) codes
def distance : Fin 30 → Fin 30 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3,3,4,5,6,7,6],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6,4,5,6,5,4,3],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6,2,3,4,5,6,5],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1,5,6,7,8,9,8],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4,4,5,6,7,6,5],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5,5,6,7,6,5,4],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6,6,7,6,5,4,3],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7,7,6,5,4,3,2],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8,6,5,4,3,2,1],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7,5,6,5,4,3,2],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4,2,3,4,5,6,7],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5,1,2,3,4,5,6],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7,3,4,5,6,5,4],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2,4,5,6,7,8,7],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5,5,6,7,6,5,4],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4,6,7,8,7,6,5],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3,7,8,9,8,7,6],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2,6,7,8,9,8,7],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5,3,4,5,6,7,6],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4,4,5,6,7,8,7],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3,5,6,7,8,9,8],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2,6,7,8,9,10,9],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1,7,8,9,10,11,10],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0,6,7,8,9,10,9],![3,4,2,5,4,5,6,7,6,5,2,1,3,4,5,6,7,6,3,4,5,6,7,6,0,1,2,3,4,5],![4,5,3,6,5,6,7,6,5,6,3,2,4,5,6,7,8,7,4,5,6,7,8,7,1,0,1,2,3,4],![5,6,4,7,6,7,6,5,4,5,4,3,5,6,7,8,9,8,5,6,7,8,9,8,2,1,0,1,2,3],![6,5,5,8,7,6,5,4,3,4,5,4,6,7,6,7,8,9,6,7,8,9,10,9,3,2,1,0,1,2],![7,4,6,9,6,5,4,3,2,3,6,5,5,8,5,6,7,8,7,8,9,10,11,10,4,3,2,1,0,1],![6,3,5,8,5,4,3,2,1,2,7,6,4,7,4,5,6,7,6,7,8,9,10,9,5,4,3,2,1,0]]
def lengths (u v : Fin 30) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down

def next (u v : Fin 30) : Fin 30 :=
  ⟨packedCell codes u v % 30, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 30) : Prop :=
  (∀ v : Fin 30, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 30, distance u v≤30) ∧
  (∀ v : Fin 30, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)

instance (u : Fin 30) : Decidable (RowGood u) := by
  unfold RowGood
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b00 : PLift (RowGood 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b01 : PLift (RowGood 1) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b02 : PLift (RowGood 2) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b03 : PLift (RowGood 3) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b04 : PLift (RowGood 4) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b05 : PLift (RowGood 5) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b06 : PLift (RowGood 6) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b07 : PLift (RowGood 7) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b08 : PLift (RowGood 8) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b09 : PLift (RowGood 9) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b10 : PLift (RowGood 10) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b11 : PLift (RowGood 11) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b12 : PLift (RowGood 12) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b13 : PLift (RowGood 13) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b14 : PLift (RowGood 14) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b15 : PLift (RowGood 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b16 : PLift (RowGood 16) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b17 : PLift (RowGood 17) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b18 : PLift (RowGood 18) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b19 : PLift (RowGood 19) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b20 : PLift (RowGood 20) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b21 : PLift (RowGood 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b22 : PLift (RowGood 22) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b23 : PLift (RowGood 23) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b24 : PLift (RowGood 24) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b25 : PLift (RowGood 25) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b26 : PLift (RowGood 26) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b27 : PLift (RowGood 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b28 : PLift (RowGood 28) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b29 : PLift (RowGood 29) := ⟨by decide +kernel⟩
theorem all_rows : ∀ u : Fin 30, RowGood u := by
  intro u
  fin_cases u
  · exact b00.down
  · exact b01.down
  · exact b02.down
  · exact b03.down
  · exact b04.down
  · exact b05.down
  · exact b06.down
  · exact b07.down
  · exact b08.down
  · exact b09.down
  · exact b10.down
  · exact b11.down
  · exact b12.down
  · exact b13.down
  · exact b14.down
  · exact b15.down
  · exact b16.down
  · exact b17.down
  · exact b18.down
  · exact b19.down
  · exact b20.down
  · exact b21.down
  · exact b22.down
  · exact b23.down
  · exact b24.down
  · exact b25.down
  · exact b26.down
  · exact b27.down
  · exact b28.down
  · exact b29.down
theorem distance_zero (u v : Fin 30) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 30) : distance u v≤30 := (all_rows u).2.1 v
theorem local_step (u v : Fin 30) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 30) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    30 u (distance_bound u v)
  refine ⟨p,?_,hvalid,hlen⟩
  dsimp only [oracle,packedTraceOracle,packedHop,next]
  dsimp only [next] at hp
  exact hp

theorem oracle_valid : OracleValid H oracle := by
  intro u v
  obtain ⟨p,hp,hvalid,_⟩ := oracle_facts u v
  simpa only [hp,OracleEntryValid] using hvalid

theorem lengths_valid : LengthSummaryValid oracle lengths := by
  intro u v d hd
  obtain ⟨p,hp,_,hlen⟩ := oracle_facts u v
  refine ⟨p,hp,?_⟩
  change some (distance u v)=some d at hd
  exact hlen.trans (Option.some.inj hd)

def S : Finset (Fin 30) := {3, 13, 17, 23}
def rootM (other : Fin 30) : Fin 12 → Option (Fin 30) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 30) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 30)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 30) : List (PartialState (Fin 30)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 30 := 17
def portQ : Fin 30 := 23
def centerFace : Fin 4 := 0
def centerPos : Fin 12 := 10
theorem centerFace_eq : indexed centerFace centerPos=center := by decide
theorem centerMate_eq : phaseNeighbor (fun i => indexed centerFace i) (stored centerFace) centerPos=anchor := by decide
set_option maxRecDepth 100000 in
theorem faces_cover : supportAfter S faces=Finset.univ := by decide
theorem root_supportP : rowRootSupport center anchor portP portQ=S := by decide
theorem root_supportQ : rowRootSupport center anchor portQ portP=S := by decide
theorem adj_anchor : H.Adj center anchor := by decide
theorem adj_portP : H.Adj center portP := by decide
theorem adj_portQ : H.Adj center portQ := by decide
theorem anchor_ne_portP : anchor≠portP := by decide
theorem anchor_ne_portQ : anchor≠portQ := by decide
theorem ports_ne : portP≠portQ := by decide

def expected17 : List (PartialState (Fin 30)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,some 27,some 26,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 14,some 15,some 16,some 17])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream17_exact_box : PLift (stream 17=expected17) := ⟨by decide +kernel⟩
theorem stream17_exact : stream 17=expected17 := stream17_exact_box.down
def input17 : List Char := OddContact.leafChars 108 0x3608628e494e04920718510040c8a39259a775c6da6585d65544d24503ce34c2ca2481c61440c20400173434509e669b71d20718510040c3608628e49669d04435d65544d208b61969b71d20718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves17_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors11
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected17 input17=some []) := ⟨by decide +kernel⟩
theorem enumeration17_checked : checkEnumeration StageH4.successors11
    edges [] allow prune S (rootM 17) faces input17=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 17) faces=expected17 from stream17_exact]
  exact leaves17_checked.down

def expected23 : List (PartialState (Fin 30)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 29,some 28,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 27,some 26,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 29,some 28,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,some 29,some 28,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,some 29,some 28,some 22,some 23])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream23_exact_box : PLift (stream 23=expected23) := ⟨by decide +kernel⟩
theorem stream23_exact : stream 23=expected23 := stream23_exact_box.down
def input23 : List Char := OddContact.leafChars 266 0x2a28e495d71b69960b0924d45565c34503ce04920718510080c8a39259a775c6da6585d65544d24503ce34c2ca2481c61440c20400573608628e49545565c34503ce04c08b61969b71d20718510080c28b61969b7165544d208c04e3d04433608628c920718510080c99d24720d28b61969b71d9648e28603435d65544d208c04920718510080c3435d69e669b71d20718510040c3608628dd71b69960b0924d45565c34503ce04920718510080c3608628e49669d65c34503ce04c08b61969b71d20718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves23_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors11
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected23 input23=some []) := ⟨by decide +kernel⟩
theorem enumeration23_checked : checkEnumeration StageH4.successors11
    edges [] allow prune S (rootM 23) faces input23=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 23) faces=expected23 from stream23_exact]
  exact leaves23_checked.down

end StageH4.Row11
end

section
namespace StageH4.Instance11
open SimpleGraph Function OddContact
open StageH4.Row11

def row : CertifiedRow 30 where
  edges := edges
  bounds := by decide
  center := center
  anchor := anchor
  portP := portP
  portQ := portQ
  adj_anchor := adj_anchor
  adj_portP := adj_portP
  adj_portQ := adj_portQ
  distinctAP := anchor_ne_portP
  distinctAQ := anchor_ne_portQ
  distinctPQ := ports_ne
  k := 4
  indexed := indexed
  copies := copies
  copies_indexed := copies_indexed
  links := links
  stored := stored
  shared := links_shared
  unique := phases_unique
  phase := phase
  phase_binding := phase_binding
  centerFace := centerFace
  centerPos := centerPos
  centerFace_eq := centerFace_eq
  centerMate_eq := centerMate_eq
  familyVertex := supportVertex
  family := family
  knownCount := 2
  known := known
  known_small := by decide
  known_at_center := known_at_center
  S := S
  root_supportP := root_supportP
  root_supportQ := root_supportQ
  faces_cover := faces_cover
  neighbors := neighbors
  neighbors_valid := neighbors_valid
  oracle := oracle
  oracle_valid := oracle_valid
  lengths := lengths
  lengths_valid := lengths_valid
  targets := StageH4.successors11
  inputP := input17
  inputQ := input23
  checkedP := enumeration17_checked
  checkedQ := enumeration23_checked

theorem next_copy {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (f : H.Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (StageH4.successors11)[index]?=some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  row.next_copy avoid hm hdeg hvt f

end StageH4.Instance11
end

section
namespace StageH4.Row12
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(6,29),(7,8),(8,9),(10,11),(12,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29)]
abbrev H := OddContact.natEdgeGraph 30 edges
def center : Fin 30 := 3
def anchor : Fin 30 := 13
def neighbors : Fin 30 → Finset (Fin 30) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7,29},{6,8},{7,9},{1,8},{0,11},{2,10},{1,2,24},{0,3},{1,15},{14,16},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22},{12,25},{24,26},{25,27},{26,28},{27,29},{6,28}]

def face0Labels : Fin 12 → Fin 30 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 30 := ![0,10,11,2,18,19,20,21,22,23,3,13]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 30 := ![0,4,5,6,7,8,9,1,12,2,11,10]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 30 := ![1,9,8,7,6,29,28,27,26,25,24,12]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def indexed : Fin 4 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3]
def faces : List (Fin 12 → Fin 30) := faceFunctions copies
def links : List (PhaseConstraint 4) := [(0,3,1,3),(2,3,3,4)]
def stored : Fin 4 → Fin 2 := ![0,0,1,1]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  unfold SharedPhaseConstraint
  decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_incidence1_9.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 30) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 1 else (if A=face3Labels then 1 else (0))))

set_option maxRecDepth 100000 in
theorem phase_binding : ∀ a, phase (fun i => indexed a i)=stored a := by decide
theorem copies_indexed : ∀ A∈copies, ∃ a : Fin 4, A=indexed a := by
  intro A hA
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private theorem family_ne01 : Set.range face0≠Set.range face1 := by
  intro h
  have hy : (12 : Fin 30)∈Set.range face0 := by decide
  have hn : (12 : Fin 30)∉Set.range face1 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (14 : Fin 30)∈Set.range face0 := by decide
  have hn : (14 : Fin 30)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face1≠Set.range face2 := by
  intro h
  have hy : (18 : Fin 30)∈Set.range face1 := by decide
  have hn : (18 : Fin 30)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 30 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face1 face2 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 2 → (cycleGraph 12).Copy H := ![face0,face1]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face2) hm)
  · exact False.elim ((by decide : center∉Set.range face3) hm)

def codes : Fin 30 → ℕ := ![97301312882437641474710677233461673980183320869511808,218945750811021816678993013899727594080065999718629452,267958669719538815145380294848014936105892435205038859,316229238594913692229165456891511840057465033831797837,121626622977939406760072590430159296825712055402102784,145951956227632345472034323860674247896228251047051652,705434454820106764483553735177965682274490983986254277,145951956317543289131833099099428280990314416479699462,170277285217529144023967844273372165995308351315808839,194561036761793871251386590698130887285461066421899329,1020727408496798690530944034482647587681764160192,240212594702004299122693033874782923042302349009232010,33067240084952364704890098098926603141700930062524482,1061940184267959332068792674785182459101184,24325326050444810601462360626101316685055845103046721,340554564637572148210688652739642281567334126705501072,364879890683062450208165945226709717140894646091969489,72977184450680922134133773986087183872065344908309507,48650652096998260080408780371651610154442030290837634,437855868819533348245999197582096771204492479605843090,462181194865023646235023554203309320234867191591548115,534397006562572885997923556641443063056075816263304470,559470621446371078042602759447786389668110082296862039,72975978143544968728504137313897544649242769867157699,608133151110354997204291243174619285742019088573580044,632458475710190639546502070430467472378889557235566104,656783708984580912998131183025217699171535744391288409,681103097680366453831501443912700484387980173911369372,705048433300161607447541478475165147977212483798939357,705054372091970333089087950888031062570652822085853574]
def oracle : Fin 30 → Fin 30 → Option (List (Fin 30)) := packedTraceOracle (by decide) codes
def distance : Fin 30 → Fin 30 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3,5,6,7,6,5,4],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6,2,3,4,5,6,5],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6,2,3,4,5,6,7],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1,7,8,9,8,7,6],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4,6,7,6,5,4,3],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5,7,6,5,4,3,2],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6,6,5,4,3,2,1],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7,5,6,5,4,3,2],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8,4,5,6,5,4,3],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7,3,4,5,6,5,4],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4,4,5,6,7,6,5],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5,3,4,5,6,7,6],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7,1,2,3,4,5,6],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2,6,7,8,7,6,5],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5,3,4,5,6,7,6],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4,4,5,6,7,8,7],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3,5,6,7,8,9,8],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2,6,7,8,9,8,7],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5,3,4,5,6,7,8],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4,4,5,6,7,8,9],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3,5,6,7,8,9,10],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2,6,7,8,9,10,9],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1,7,8,9,10,9,8],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0,8,9,10,9,8,7],![5,2,2,7,6,7,6,5,4,3,4,3,1,6,3,4,5,6,3,4,5,6,7,8,0,1,2,3,4,5],![6,3,3,8,7,6,5,6,5,4,5,4,2,7,4,5,6,7,4,5,6,7,8,9,1,0,1,2,3,4],![7,4,4,9,6,5,4,5,6,5,6,5,3,8,5,6,7,8,5,6,7,8,9,10,2,1,0,1,2,3],![6,5,5,8,5,4,3,4,5,6,7,6,4,7,6,7,8,9,6,7,8,9,10,9,3,2,1,0,1,2],![5,6,6,7,4,3,2,3,4,5,6,7,5,6,7,8,9,8,7,8,9,10,9,8,4,3,2,1,0,1],![4,5,7,6,3,2,1,2,3,4,5,6,6,5,6,7,8,7,8,9,10,9,8,7,5,4,3,2,1,0]]
def lengths (u v : Fin 30) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down

def next (u v : Fin 30) : Fin 30 :=
  ⟨packedCell codes u v % 30, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 30) : Prop :=
  (∀ v : Fin 30, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 30, distance u v≤30) ∧
  (∀ v : Fin 30, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)

instance (u : Fin 30) : Decidable (RowGood u) := by
  unfold RowGood
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b00 : PLift (RowGood 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b01 : PLift (RowGood 1) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b02 : PLift (RowGood 2) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b03 : PLift (RowGood 3) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b04 : PLift (RowGood 4) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b05 : PLift (RowGood 5) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b06 : PLift (RowGood 6) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b07 : PLift (RowGood 7) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b08 : PLift (RowGood 8) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b09 : PLift (RowGood 9) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b10 : PLift (RowGood 10) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b11 : PLift (RowGood 11) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b12 : PLift (RowGood 12) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b13 : PLift (RowGood 13) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b14 : PLift (RowGood 14) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b15 : PLift (RowGood 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b16 : PLift (RowGood 16) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b17 : PLift (RowGood 17) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b18 : PLift (RowGood 18) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b19 : PLift (RowGood 19) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b20 : PLift (RowGood 20) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b21 : PLift (RowGood 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b22 : PLift (RowGood 22) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b23 : PLift (RowGood 23) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b24 : PLift (RowGood 24) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b25 : PLift (RowGood 25) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b26 : PLift (RowGood 26) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b27 : PLift (RowGood 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b28 : PLift (RowGood 28) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b29 : PLift (RowGood 29) := ⟨by decide +kernel⟩
theorem all_rows : ∀ u : Fin 30, RowGood u := by
  intro u
  fin_cases u
  · exact b00.down
  · exact b01.down
  · exact b02.down
  · exact b03.down
  · exact b04.down
  · exact b05.down
  · exact b06.down
  · exact b07.down
  · exact b08.down
  · exact b09.down
  · exact b10.down
  · exact b11.down
  · exact b12.down
  · exact b13.down
  · exact b14.down
  · exact b15.down
  · exact b16.down
  · exact b17.down
  · exact b18.down
  · exact b19.down
  · exact b20.down
  · exact b21.down
  · exact b22.down
  · exact b23.down
  · exact b24.down
  · exact b25.down
  · exact b26.down
  · exact b27.down
  · exact b28.down
  · exact b29.down
theorem distance_zero (u v : Fin 30) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 30) : distance u v≤30 := (all_rows u).2.1 v
theorem local_step (u v : Fin 30) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 30) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    30 u (distance_bound u v)
  refine ⟨p,?_,hvalid,hlen⟩
  dsimp only [oracle,packedTraceOracle,packedHop,next]
  dsimp only [next] at hp
  exact hp

theorem oracle_valid : OracleValid H oracle := by
  intro u v
  obtain ⟨p,hp,hvalid,_⟩ := oracle_facts u v
  simpa only [hp,OracleEntryValid] using hvalid

theorem lengths_valid : LengthSummaryValid oracle lengths := by
  intro u v d hd
  obtain ⟨p,hp,_,hlen⟩ := oracle_facts u v
  refine ⟨p,hp,?_⟩
  change some (distance u v)=some d at hd
  exact hlen.trans (Option.some.inj hd)

def S : Finset (Fin 30) := {3, 13, 17, 23}
def rootM (other : Fin 30) : Fin 12 → Option (Fin 30) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 30) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 30)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 30) : List (PartialState (Fin 30)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 30 := 17
def portQ : Fin 30 := 23
def centerFace : Fin 4 := 0
def centerPos : Fin 12 := 10
theorem centerFace_eq : indexed centerFace centerPos=center := by decide
theorem centerMate_eq : phaseNeighbor (fun i => indexed centerFace i) (stored centerFace) centerPos=anchor := by decide
set_option maxRecDepth 100000 in
theorem faces_cover : supportAfter S faces=Finset.univ := by decide
theorem root_supportP : rowRootSupport center anchor portP portQ=S := by decide
theorem root_supportQ : rowRootSupport center anchor portQ portP=S := by decide
theorem adj_anchor : H.Adj center anchor := by decide
theorem adj_portP : H.Adj center portP := by decide
theorem adj_portQ : H.Adj center portQ := by decide
theorem anchor_ne_portP : anchor≠portP := by decide
theorem anchor_ne_portQ : anchor≠portQ := by decide
theorem ports_ne : portP≠portQ := by decide

def expected17 : List (PartialState (Fin 30)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,some 29,some 28,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 14,some 15,some 16,some 17])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream17_exact_box : PLift (stream 17=expected17) := ⟨by decide +kernel⟩
theorem stream17_exact : stream 17=expected17 := stream17_exact_box.down
def input17 : List Char := OddContact.leafChars 120 0x3608628e494e04920718510040c3435d65544d208b2a28e49669d03ce04c61969b71d18510080c3608628dd71b69960c0924d45565c34503ce04920718510080c38f4279a59238a180d0d759551348231865a6dc7461c824180c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves17_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors12
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected17 input17=some []) := ⟨by decide +kernel⟩
theorem enumeration17_checked : checkEnumeration StageH4.successors12
    edges [] allow prune S (rootM 17) faces input17=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 17) faces=expected17 from stream17_exact]
  exact leaves17_checked.down

def expected23 : List (PartialState (Fin 30)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 29,some 28,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 27,some 26,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 22,some 23])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream23_exact_box : PLift (stream 23=expected23) := ⟨by decide +kernel⟩
theorem stream23_exact : stream 23=expected23 := stream23_exact_box.down
def input23 : List Char := OddContact.leafChars 188 0x3434503ce04920719d71b69960c0924d45569e69648e228080c3608628e49545565c34503ce04920719d71b69960c08b28080c28b0924d45569e620718510040c28b0924d45569e669960c04e3d04433608628db71d18510080c3608628dd71b69960c0924d45565c34503ce04920718510080c3608628e49669d65c34503ce04920719d71b69960c08b28080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves23_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors12
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected23 input23=some []) := ⟨by decide +kernel⟩
theorem enumeration23_checked : checkEnumeration StageH4.successors12
    edges [] allow prune S (rootM 23) faces input23=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 23) faces=expected23 from stream23_exact]
  exact leaves23_checked.down

end StageH4.Row12
end

section
namespace StageH4.Instance12
open SimpleGraph Function OddContact
open StageH4.Row12

def row : CertifiedRow 30 where
  edges := edges
  bounds := by decide
  center := center
  anchor := anchor
  portP := portP
  portQ := portQ
  adj_anchor := adj_anchor
  adj_portP := adj_portP
  adj_portQ := adj_portQ
  distinctAP := anchor_ne_portP
  distinctAQ := anchor_ne_portQ
  distinctPQ := ports_ne
  k := 4
  indexed := indexed
  copies := copies
  copies_indexed := copies_indexed
  links := links
  stored := stored
  shared := links_shared
  unique := phases_unique
  phase := phase
  phase_binding := phase_binding
  centerFace := centerFace
  centerPos := centerPos
  centerFace_eq := centerFace_eq
  centerMate_eq := centerMate_eq
  familyVertex := supportVertex
  family := family
  knownCount := 2
  known := known
  known_small := by decide
  known_at_center := known_at_center
  S := S
  root_supportP := root_supportP
  root_supportQ := root_supportQ
  faces_cover := faces_cover
  neighbors := neighbors
  neighbors_valid := neighbors_valid
  oracle := oracle
  oracle_valid := oracle_valid
  lengths := lengths
  lengths_valid := lengths_valid
  targets := StageH4.successors12
  inputP := input17
  inputQ := input23
  checkedP := enumeration17_checked
  checkedQ := enumeration23_checked

theorem next_copy {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (f : H.Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (StageH4.successors12)[index]?=some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  row.next_copy avoid hm hdeg hvt f

end StageH4.Instance12
end

section
namespace StageH4.Row13
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,31),(10,11),(12,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31)]
abbrev H := OddContact.natEdgeGraph 32 edges
def center : Fin 32 := 3
def anchor : Fin 32 := 13
def neighbors : Fin 32 → Finset (Fin 32) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7},{6,8},{7,9,31},{1,8},{0,11},{2,10},{1,2,24},{0,3},{1,15},{14,16},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22},{12,25},{24,26},{25,27},{26,28},{27,29},{28,30},{29,31},{8,30}]

def face0Labels : Fin 12 → Fin 32 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 32 := ![0,10,11,2,18,19,20,21,22,23,3,13]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 32 := ![0,4,5,6,7,8,9,1,12,2,11,10]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 32 := ![1,9,8,31,30,29,28,27,26,25,24,12]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def indexed : Fin 4 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3]
def faces : List (Fin 12 → Fin 32) := faceFunctions copies
def links : List (PhaseConstraint 4) := [(0,3,1,3),(2,5,3,2)]
def stored : Fin 4 → Fin 2 := ![0,0,1,1]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  unfold SharedPhaseConstraint
  decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_incidence1_10.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 32) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 1 else (if A=face3Labels then 1 else (0))))

set_option maxRecDepth 100000 in
theorem phase_binding : ∀ a, phase (fun i => indexed a i)=stored a := by decide
theorem copies_indexed : ∀ A∈copies, ∃ a : Fin 4, A=indexed a := by
  intro A hA
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private theorem family_ne01 : Set.range face0≠Set.range face1 := by
  intro h
  have hy : (12 : Fin 32)∈Set.range face0 := by decide
  have hn : (12 : Fin 32)∉Set.range face1 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (14 : Fin 32)∈Set.range face0 := by decide
  have hn : (14 : Fin 32)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face1≠Set.range face2 := by
  intro h
  have hy : (18 : Fin 32)∈Set.range face1 := by decide
  have hn : (18 : Fin 32)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 32 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face1 face2 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 2 → (cycleGraph 12).Copy H := ![face0,face1]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face2) hm)
  · exact False.elim ((by decide : center∉Set.range face3) hm)

def codes : Fin 32 → ℕ := ![398546177562115950755403568951131646874250959201961812608,896728837157356003956312003896830600011042452477125902412,1195638425787938877848067910644388401739716450537198854923,1295274961270270999005032403398902771997892023278975636557,498182647717639810089257330401932479423417090003943030784,597819212708382087053452590374904079830770118172894839172,697455748376297154688256014307393651995281373042801136069,797092283858625420783588236015548839420327332364200477190,3088732597910712936558550063456144496797189697198152782407,797092242287024000217591840708858906369029804601895030849,4180915410174879144753069565603052083803648837071552,199273070964659319778413013185021188145526045842604564618,99645277396367728157997446862869023538359743871996665922,1061940184267959332068792674785182459101184,99636535482333220603894019125396198251903098787037188161,1394911496752596433254306483359520999374619935313783481232,1494548032234924699349596517416778163745411538775104091089,1594184567717247655741032609704932125736889745852043375619,199273070964662549846665522309911845480590527914159120514,1793457638681909497627512020963443841605129265434420389010,1893094174164237763718793602084835151089377683088340235475,1992730709646566029725025360507444934605428849057377895702,2092367245128894290288068476188387024130352862427883590999,298909606446991872348606174431624188350303371595669582019,1195954655026503664516714972420415782508358534391783277324,2394390493308228587395284558479213412284849398268435727896,2690186457928619527331897163831817834950058686240900093529,2789822987473597391767735636775501637216387354972148835994,2889459142965499951825608481963598566159066137424581998299,2989071359060583728591968615178285072399115070324896024478,3087151453759220087374707565459034474185307079875653138399,3087175779053367016518167403129682102641849687659339874824]
def oracle : Fin 32 → Fin 32 → Option (List (Fin 32)) := packedTraceOracle (by decide) codes
def distance : Fin 32 → Fin 32 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3,5,6,7,8,9,8,7,6],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6,2,3,4,5,6,5,4,3],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6,2,3,4,5,6,7,6,5],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1,7,8,9,10,11,10,9,8],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4,6,7,8,9,8,7,6,5],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5,7,8,9,8,7,6,5,4],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6,6,7,8,7,6,5,4,3],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7,5,6,7,6,5,4,3,2],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8,4,5,6,5,4,3,2,1],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7,3,4,5,6,5,4,3,2],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4,4,5,6,7,8,9,8,7],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5,3,4,5,6,7,8,7,6],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7,1,2,3,4,5,6,5,4],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2,6,7,8,9,10,9,8,7],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5,3,4,5,6,7,6,5,4],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4,4,5,6,7,8,7,6,5],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3,5,6,7,8,9,8,7,6],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2,6,7,8,9,10,9,8,7],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5,3,4,5,6,7,8,7,6],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4,4,5,6,7,8,9,8,7],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3,5,6,7,8,9,10,9,8],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2,6,7,8,9,10,11,10,9],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1,7,8,9,10,11,12,11,10],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0,8,9,10,11,12,11,10,9],![5,2,2,7,6,7,6,5,4,3,4,3,1,6,3,4,5,6,3,4,5,6,7,8,0,1,2,3,4,5,6,5],![6,3,3,8,7,8,7,6,5,4,5,4,2,7,4,5,6,7,4,5,6,7,8,9,1,0,1,2,3,4,5,6],![7,4,4,9,8,9,8,7,6,5,6,5,3,8,5,6,7,8,5,6,7,8,9,10,2,1,0,1,2,3,4,5],![8,5,5,10,9,8,7,6,5,6,7,6,4,9,6,7,8,9,6,7,8,9,10,11,3,2,1,0,1,2,3,4],![9,6,6,11,8,7,6,5,4,5,8,7,5,10,7,8,9,10,7,8,9,10,11,12,4,3,2,1,0,1,2,3],![8,5,7,10,7,6,5,4,3,4,9,8,6,9,6,7,8,9,8,9,10,11,12,11,5,4,3,2,1,0,1,2],![7,4,6,9,6,5,4,3,2,3,8,7,5,8,5,6,7,8,7,8,9,10,11,10,6,5,4,3,2,1,0,1],![6,3,5,8,5,4,3,2,1,2,7,6,4,7,4,5,6,7,6,7,8,9,10,9,5,6,5,4,3,2,1,0]]
def lengths (u v : Fin 32) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down

def next (u v : Fin 32) : Fin 32 :=
  ⟨packedCell codes u v % 32, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 32) : Prop :=
  (∀ v : Fin 32, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 32, distance u v≤32) ∧
  (∀ v : Fin 32, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)

instance (u : Fin 32) : Decidable (RowGood u) := by
  unfold RowGood
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b00 : PLift (RowGood 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b01 : PLift (RowGood 1) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b02 : PLift (RowGood 2) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b03 : PLift (RowGood 3) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b04 : PLift (RowGood 4) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b05 : PLift (RowGood 5) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b06 : PLift (RowGood 6) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b07 : PLift (RowGood 7) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b08 : PLift (RowGood 8) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b09 : PLift (RowGood 9) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b10 : PLift (RowGood 10) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b11 : PLift (RowGood 11) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b12 : PLift (RowGood 12) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b13 : PLift (RowGood 13) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b14 : PLift (RowGood 14) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b15 : PLift (RowGood 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b16 : PLift (RowGood 16) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b17 : PLift (RowGood 17) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b18 : PLift (RowGood 18) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b19 : PLift (RowGood 19) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b20 : PLift (RowGood 20) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b21 : PLift (RowGood 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b22 : PLift (RowGood 22) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b23 : PLift (RowGood 23) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b24 : PLift (RowGood 24) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b25 : PLift (RowGood 25) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b26 : PLift (RowGood 26) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b27 : PLift (RowGood 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b28 : PLift (RowGood 28) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b29 : PLift (RowGood 29) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b30 : PLift (RowGood 30) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b31 : PLift (RowGood 31) := ⟨by decide +kernel⟩
theorem all_rows : ∀ u : Fin 32, RowGood u := by
  intro u
  fin_cases u
  · exact b00.down
  · exact b01.down
  · exact b02.down
  · exact b03.down
  · exact b04.down
  · exact b05.down
  · exact b06.down
  · exact b07.down
  · exact b08.down
  · exact b09.down
  · exact b10.down
  · exact b11.down
  · exact b12.down
  · exact b13.down
  · exact b14.down
  · exact b15.down
  · exact b16.down
  · exact b17.down
  · exact b18.down
  · exact b19.down
  · exact b20.down
  · exact b21.down
  · exact b22.down
  · exact b23.down
  · exact b24.down
  · exact b25.down
  · exact b26.down
  · exact b27.down
  · exact b28.down
  · exact b29.down
  · exact b30.down
  · exact b31.down
theorem distance_zero (u v : Fin 32) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 32) : distance u v≤32 := (all_rows u).2.1 v
theorem local_step (u v : Fin 32) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 32) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    32 u (distance_bound u v)
  refine ⟨p,?_,hvalid,hlen⟩
  dsimp only [oracle,packedTraceOracle,packedHop,next]
  dsimp only [next] at hp
  exact hp

theorem oracle_valid : OracleValid H oracle := by
  intro u v
  obtain ⟨p,hp,hvalid,_⟩ := oracle_facts u v
  simpa only [hp,OracleEntryValid] using hvalid

theorem lengths_valid : LengthSummaryValid oracle lengths := by
  intro u v d hd
  obtain ⟨p,hp,_,hlen⟩ := oracle_facts u v
  refine ⟨p,hp,?_⟩
  change some (distance u v)=some d at hd
  exact hlen.trans (Option.some.inj hd)

def S : Finset (Fin 32) := {3, 13, 17, 23}
def rootM (other : Fin 32) : Fin 12 → Option (Fin 32) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 32) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 32)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 32) : List (PartialState (Fin 32)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 32 := 17
def portQ : Fin 32 := 23
def centerFace : Fin 4 := 0
def centerPos : Fin 12 := 10
theorem centerFace_eq : indexed centerFace centerPos=center := by decide
theorem centerMate_eq : phaseNeighbor (fun i => indexed centerFace i) (stored centerFace) centerPos=anchor := by decide
set_option maxRecDepth 100000 in
theorem faces_cover : supportAfter S faces=Finset.univ := by decide
theorem root_supportP : rowRootSupport center anchor portP portQ=S := by decide
theorem root_supportQ : rowRootSupport center anchor portQ portP=S := by decide
theorem adj_anchor : H.Adj center anchor := by decide
theorem adj_portP : H.Adj center portP := by decide
theorem adj_portQ : H.Adj center portQ := by decide
theorem anchor_ne_portP : anchor≠portP := by decide
theorem anchor_ne_portQ : anchor≠portQ := by decide
theorem ports_ne : portP≠portQ := by decide

def expected17 : List (PartialState (Fin 32)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,some 27,some 26,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,some 29,some 28,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,some 29,some 28,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 14,some 15,some 16,some 17])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream17_exact_box : PLift (stream 17=expected17) := ⟨by decide +kernel⟩
theorem stream17_exact : stream 17=expected17 := stream17_exact_box.down
def input17 : List Char := OddContact.leafChars 190 0x3628e49669ce04920718510040c343450a6871d79f20718510040c2a49669e8a504435d65544d208c61969b71d79f20718510080c3628e495d71b69960c0924d45565c34503ce04920718510080c3628db69960c04920718510040c3628dd79f20904c61969b7269e8a504435d65544d208b28080c38f429a279a592388d0d759551348231865a6dc75e7c824180c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves17_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors13
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected17 input17=some []) := ⟨by decide +kernel⟩
theorem enumeration17_checked : checkEnumeration StageH4.successors13
    edges [] allow prune S (rootM 17) faces input17=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 17) faces=expected17 from stream17_exact]
  exact leaves17_checked.down

def expected23 : List (PartialState (Fin 32)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,some 27,some 26,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,some 27,some 26,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 31,some 30,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 31,some 30,some 29,some 28,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 29,some 28,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 27,some 26,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 31,some 30,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 29,some 28,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,some 31,some 30,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,some 29,some 28,none,none,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,some 29,some 28,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,some 31,some 30,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,some 29,some 28,some 22,some 23])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream23_exact_box : PLift (stream 23=expected23) := ⟨by decide +kernel⟩
theorem stream23_exact : stream 23=expected23 := stream23_exact_box.down
def input23 : List Char := OddContact.leafChars 504 0x2a49669dd71b69960c0924d45565c34503ce04920718510080c3435d65544d208b2a49669df79d71b69960c04920718510080c3435d6a6871d79f20718510040c3434503ce04921f79d71b69960c0924d4556a689e696428080c28b0924d49e671b69960c04e3d04433628dd79f20718510080c3628e49669d45565c34503ce04c61969b71d79f20718510080c28b0924d455679f20718510040ca1f24720d28b0924d45565c33628e49669dd71b69960c04920718510080c28b08c61969b71d79f9e69648e23434503ce04920718510080c3628e495b71d79f20718510040c3628e495d71b69960c0924d45565c34503ce04920718510080c28b0924d45565c33628e495f79d71b69960c04920718510080c28b0924d45565c33628e495f79d71b69960c04920718510080c3628db69960c04920718510040c28b0924d4556a6869960c04e3d04433628dd79f20718510080c38f4110cd8a375c6da65830140c3628e49669e8a565c34503ce04c61969b71d79f20718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves23_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors13
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected23 input23=some []) := ⟨by decide +kernel⟩
theorem enumeration23_checked : checkEnumeration StageH4.successors13
    edges [] allow prune S (rootM 23) faces input23=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 23) faces=expected23 from stream23_exact]
  exact leaves23_checked.down

end StageH4.Row13
end

section
namespace StageH4.Instance13
open SimpleGraph Function OddContact
open StageH4.Row13

def row : CertifiedRow 32 where
  edges := edges
  bounds := by decide
  center := center
  anchor := anchor
  portP := portP
  portQ := portQ
  adj_anchor := adj_anchor
  adj_portP := adj_portP
  adj_portQ := adj_portQ
  distinctAP := anchor_ne_portP
  distinctAQ := anchor_ne_portQ
  distinctPQ := ports_ne
  k := 4
  indexed := indexed
  copies := copies
  copies_indexed := copies_indexed
  links := links
  stored := stored
  shared := links_shared
  unique := phases_unique
  phase := phase
  phase_binding := phase_binding
  centerFace := centerFace
  centerPos := centerPos
  centerFace_eq := centerFace_eq
  centerMate_eq := centerMate_eq
  familyVertex := supportVertex
  family := family
  knownCount := 2
  known := known
  known_small := by decide
  known_at_center := known_at_center
  S := S
  root_supportP := root_supportP
  root_supportQ := root_supportQ
  faces_cover := faces_cover
  neighbors := neighbors
  neighbors_valid := neighbors_valid
  oracle := oracle
  oracle_valid := oracle_valid
  lengths := lengths
  lengths_valid := lengths_valid
  targets := StageH4.successors13
  inputP := input17
  inputQ := input23
  checkedP := enumeration17_checked
  checkedQ := enumeration23_checked

theorem next_copy {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (f : H.Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (StageH4.successors13)[index]?=some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  row.next_copy avoid hm hdeg hvt f

end StageH4.Instance13
end

section
namespace StageH4.Row14
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(11,29),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29)]
abbrev H := OddContact.natEdgeGraph 30 edges
def center : Fin 30 := 3
def anchor : Fin 30 := 13
def neighbors : Fin 30 → Finset (Fin 30) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7},{6,8},{7,9},{1,8},{0,11},{2,10,29},{1,2},{0,3},{1,15},{14,16,24},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22},{15,25},{24,26},{25,27},{26,28},{27,29},{11,28}]

def face0Labels : Fin 12 → Fin 30 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 30 := ![0,10,11,2,18,19,20,21,22,23,3,13]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 30 := ![0,4,5,6,7,8,9,1,12,2,11,10]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 30 := ![1,12,2,11,29,28,27,26,25,24,15,14]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def indexed : Fin 4 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3]
def faces : List (Fin 12 → Fin 30) := faceFunctions copies
def links : List (PhaseConstraint 4) := [(0,3,1,3),(2,7,3,0)]
def stored : Fin 4 → Fin 2 := ![0,0,1,0]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  unfold SharedPhaseConstraint
  decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_incidence1_11.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 30) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 1 else (if A=face3Labels then 0 else (0))))

set_option maxRecDepth 100000 in
theorem phase_binding : ∀ a, phase (fun i => indexed a i)=stored a := by decide
theorem copies_indexed : ∀ A∈copies, ∃ a : Fin 4, A=indexed a := by
  intro A hA
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private theorem family_ne01 : Set.range face0≠Set.range face1 := by
  intro h
  have hy : (12 : Fin 30)∈Set.range face0 := by decide
  have hn : (12 : Fin 30)∉Set.range face1 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (14 : Fin 30)∈Set.range face0 := by decide
  have hn : (14 : Fin 30)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face1≠Set.range face2 := by
  intro h
  have hy : (18 : Fin 30)∈Set.range face1 := by decide
  have hn : (18 : Fin 30)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 30 := 11
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face1 face2 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 2 → (cycleGraph 12).Copy H := ![face0,face1]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face2) hm)
  · exact False.elim ((by decide : center∉Set.range face3) hm)

def codes : Fin 30 → ℕ := ![243253260522867165182389655174259984879180823833911936,291904098133382032527566744609171907400954605033013324,267578586522732754499255068002920688303598027865334539,316229609768516776572857024612006770016793939369841741,91501706696720384,97301304181961197356085525572038590303553838799405444,121626633126548372504087917830909730061388309779993029,145952141859743340906617636676604309424682146236760582,218927934408704906727996880445435884688992490797961799,24325326045490299339021381383338241155938043816054849,267578586251191329491257110300169542019142458896593600,705434454710328691393208432377575652591064524079505546,48650559297231378448387678762167197997170587857068098,4349707253897739471931533855841215676125282304,24408469249746136367802253998465683391807746708607041,344355396828640206657247152605941942316761815162348432,364879890683062450208165945226709717140894646091969489,73053182535822129085880365597388430589087453400544259,48650652096998260080408780371651610154442030290837634,437855868819533348245999197582096771204492479605843090,462181194865023646235023554203309320234867191591548115,486506523809610734983206220442639276512277214472520982,510832032542800171096629912075235955753625100035642711,72975978143544968728504137313897544649242769867157699,608133151111416937451840320467073367564526153407198159,632458475710190639546502070430467622258685016539235864,656783708984580915698774586570645069340746812985030235,681103097679669728385874225954196039780877623867590300,705048433300161780289358201285031866425646958259853149,705054372093740233501669746375454532274831263475217099]
def oracle : Fin 30 → Fin 30 → Option (List (Fin 30)) := packedTraceOracle (by decide) codes
def distance : Fin 30 → Fin 30 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3,6,7,6,5,4,3],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6,3,4,5,6,5,4],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6,5,6,5,4,3,2],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1,4,5,6,7,6,5],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4,7,8,7,6,5,4],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5,8,9,8,7,6,5],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6,7,8,9,8,7,6],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7,6,7,8,9,8,7],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8,5,6,7,8,7,6],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7,4,5,6,7,6,5],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4,7,6,5,4,3,2],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5,6,5,4,3,2,1],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7,4,5,6,5,4,3],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2,5,6,7,6,5,4],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5,2,3,4,5,6,5],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4,1,2,3,4,5,6],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3,2,3,4,5,6,7],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2,3,4,5,6,7,6],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5,6,7,6,5,4,3],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4,7,8,7,6,5,4],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3,8,9,8,7,6,5],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2,7,8,9,8,7,6],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1,6,7,8,9,8,7],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0,5,6,7,8,7,6],![6,3,5,4,7,8,7,6,5,4,7,6,4,5,2,1,2,3,6,7,8,7,6,5,0,1,2,3,4,5],![7,4,6,5,8,9,8,7,6,5,6,5,5,6,3,2,3,4,7,8,9,8,7,6,1,0,1,2,3,4],![6,5,5,6,7,8,9,8,7,6,5,4,6,7,4,3,4,5,6,7,8,9,8,7,2,1,0,1,2,3],![5,6,4,7,6,7,8,9,8,7,4,3,5,6,5,4,5,6,5,6,7,8,9,8,3,2,1,0,1,2],![4,5,3,6,5,6,7,8,7,6,3,2,4,5,6,5,6,7,4,5,6,7,8,7,4,3,2,1,0,1],![3,4,2,5,4,5,6,7,6,5,2,1,3,4,5,6,7,6,3,4,5,6,7,6,5,4,3,2,1,0]]
def lengths (u v : Fin 30) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down

def next (u v : Fin 30) : Fin 30 :=
  ⟨packedCell codes u v % 30, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 30) : Prop :=
  (∀ v : Fin 30, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 30, distance u v≤30) ∧
  (∀ v : Fin 30, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)

instance (u : Fin 30) : Decidable (RowGood u) := by
  unfold RowGood
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b00 : PLift (RowGood 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b01 : PLift (RowGood 1) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b02 : PLift (RowGood 2) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b03 : PLift (RowGood 3) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b04 : PLift (RowGood 4) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b05 : PLift (RowGood 5) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b06 : PLift (RowGood 6) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b07 : PLift (RowGood 7) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b08 : PLift (RowGood 8) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b09 : PLift (RowGood 9) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b10 : PLift (RowGood 10) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b11 : PLift (RowGood 11) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b12 : PLift (RowGood 12) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b13 : PLift (RowGood 13) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b14 : PLift (RowGood 14) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b15 : PLift (RowGood 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b16 : PLift (RowGood 16) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b17 : PLift (RowGood 17) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b18 : PLift (RowGood 18) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b19 : PLift (RowGood 19) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b20 : PLift (RowGood 20) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b21 : PLift (RowGood 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b22 : PLift (RowGood 22) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b23 : PLift (RowGood 23) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b24 : PLift (RowGood 24) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b25 : PLift (RowGood 25) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b26 : PLift (RowGood 26) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b27 : PLift (RowGood 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b28 : PLift (RowGood 28) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b29 : PLift (RowGood 29) := ⟨by decide +kernel⟩
theorem all_rows : ∀ u : Fin 30, RowGood u := by
  intro u
  fin_cases u
  · exact b00.down
  · exact b01.down
  · exact b02.down
  · exact b03.down
  · exact b04.down
  · exact b05.down
  · exact b06.down
  · exact b07.down
  · exact b08.down
  · exact b09.down
  · exact b10.down
  · exact b11.down
  · exact b12.down
  · exact b13.down
  · exact b14.down
  · exact b15.down
  · exact b16.down
  · exact b17.down
  · exact b18.down
  · exact b19.down
  · exact b20.down
  · exact b21.down
  · exact b22.down
  · exact b23.down
  · exact b24.down
  · exact b25.down
  · exact b26.down
  · exact b27.down
  · exact b28.down
  · exact b29.down
theorem distance_zero (u v : Fin 30) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 30) : distance u v≤30 := (all_rows u).2.1 v
theorem local_step (u v : Fin 30) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 30) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    30 u (distance_bound u v)
  refine ⟨p,?_,hvalid,hlen⟩
  dsimp only [oracle,packedTraceOracle,packedHop,next]
  dsimp only [next] at hp
  exact hp

theorem oracle_valid : OracleValid H oracle := by
  intro u v
  obtain ⟨p,hp,hvalid,_⟩ := oracle_facts u v
  simpa only [hp,OracleEntryValid] using hvalid

theorem lengths_valid : LengthSummaryValid oracle lengths := by
  intro u v d hd
  obtain ⟨p,hp,_,hlen⟩ := oracle_facts u v
  refine ⟨p,hp,?_⟩
  change some (distance u v)=some d at hd
  exact hlen.trans (Option.some.inj hd)

def S : Finset (Fin 30) := {3, 13, 17, 23}
def rootM (other : Fin 30) : Fin 12 → Option (Fin 30) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 30) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 30)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 30) : List (PartialState (Fin 30)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 30 := 17
def portQ : Fin 30 := 23
def centerFace : Fin 4 := 0
def centerPos : Fin 12 := 10
theorem centerFace_eq : indexed centerFace centerPos=center := by decide
theorem centerMate_eq : phaseNeighbor (fun i => indexed centerFace i) (stored centerFace) centerPos=anchor := by decide
set_option maxRecDepth 100000 in
theorem faces_cover : supportAfter S faces=Finset.univ := by decide
theorem root_supportP : rowRootSupport center anchor portP portQ=S := by decide
theorem root_supportQ : rowRootSupport center anchor portQ portP=S := by decide
theorem adj_anchor : H.Adj center anchor := by decide
theorem adj_portP : H.Adj center portP := by decide
theorem adj_portQ : H.Adj center portQ := by decide
theorem anchor_ne_portP : anchor≠portP := by decide
theorem anchor_ne_portQ : anchor≠portQ := by decide
theorem ports_ne : portP≠portQ := by decide

def expected17 : List (PartialState (Fin 30)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 14,some 15,some 16,some 17])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream17_exact_box : PLift (stream 17=expected17) := ⟨by decide +kernel⟩
theorem stream17_exact : stream 17=expected17 := stream17_exact_box.down
def input17 : List Char := OddContact.leafChars 70 0x3608628e494e04920718510040c8a39259a740f61969b71d2ca40c3608628e49669d04435d65544d208c04e3d865a6dc74b28080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves17_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors14
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected17 input17=some []) := ⟨by decide +kernel⟩
theorem enumeration17_checked : checkEnumeration StageH4.successors14
    edges [] allow prune S (rootM 17) faces input17=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 17) faces=expected17 from stream17_exact]
  exact leaves17_checked.down

def expected23 : List (PartialState (Fin 30)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 26,some 27,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 22,some 23])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream23_exact_box : PLift (stream 23=expected23) := ⟨by decide +kernel⟩
theorem stream23_exact : stream 23=expected23 := stream23_exact_box.down
def input23 : List Char := OddContact.leafChars 158 0x8a39259a775c6da6585d65544d24503ce34c2ca2481c61440c20400173608628e49545565c34503d865a6dc74b08c04920718510080c28b75c6da6583ce04c0924d45565c33608628c920718510080c3608628da6583ce04c08b28040c3608628e49669d65c34503d865a6dc74b08c04920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves23_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors14
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected23 input23=some []) := ⟨by decide +kernel⟩
theorem enumeration23_checked : checkEnumeration StageH4.successors14
    edges [] allow prune S (rootM 23) faces input23=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 23) faces=expected23 from stream23_exact]
  exact leaves23_checked.down

end StageH4.Row14
end

section
namespace StageH4.Instance14
open SimpleGraph Function OddContact
open StageH4.Row14

def row : CertifiedRow 30 where
  edges := edges
  bounds := by decide
  center := center
  anchor := anchor
  portP := portP
  portQ := portQ
  adj_anchor := adj_anchor
  adj_portP := adj_portP
  adj_portQ := adj_portQ
  distinctAP := anchor_ne_portP
  distinctAQ := anchor_ne_portQ
  distinctPQ := ports_ne
  k := 4
  indexed := indexed
  copies := copies
  copies_indexed := copies_indexed
  links := links
  stored := stored
  shared := links_shared
  unique := phases_unique
  phase := phase
  phase_binding := phase_binding
  centerFace := centerFace
  centerPos := centerPos
  centerFace_eq := centerFace_eq
  centerMate_eq := centerMate_eq
  familyVertex := supportVertex
  family := family
  knownCount := 2
  known := known
  known_small := by decide
  known_at_center := known_at_center
  S := S
  root_supportP := root_supportP
  root_supportQ := root_supportQ
  faces_cover := faces_cover
  neighbors := neighbors
  neighbors_valid := neighbors_valid
  oracle := oracle
  oracle_valid := oracle_valid
  lengths := lengths
  lengths_valid := lengths_valid
  targets := StageH4.successors14
  inputP := input17
  inputQ := input23
  checkedP := enumeration17_checked
  checkedQ := enumeration23_checked

theorem next_copy {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (f : H.Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (StageH4.successors14)[index]?=some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  row.next_copy avoid hm hdeg hvt f

end StageH4.Instance14
end

section
namespace StageH4.Row15
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31)]
abbrev H := OddContact.natEdgeGraph 32 edges
def center : Fin 32 := 3
def anchor : Fin 32 := 13
def neighbors : Fin 32 → Finset (Fin 32) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7},{6,8},{7,9},{1,8},{0,11},{2,10},{1,2,31},{0,3},{1,15},{14,16,24},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22},{15,25},{24,26},{25,27},{26,28},{27,29},{28,30},{29,31},{12,30}]

def face0Labels : Fin 12 → Fin 32 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 32 := ![0,10,11,2,18,19,20,21,22,23,3,13]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 32 := ![0,4,5,6,7,8,9,1,12,2,11,10]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 32 := ![1,12,31,30,29,28,27,26,25,24,15,14]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def indexed : Fin 4 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3]
def faces : List (Fin 12 → Fin 32) := faceFunctions copies
def links : List (PhaseConstraint 4) := [(0,3,1,3),(2,7,3,0)]
def stored : Fin 4 → Fin 2 := ![0,0,1,0]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  unfold SharedPhaseConstraint
  decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 4 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_incidence1_12.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 32) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 1 else (if A=face3Labels then 0 else (0))))

set_option maxRecDepth 100000 in
theorem phase_binding : ∀ a, phase (fun i => indexed a i)=stored a := by decide
theorem copies_indexed : ∀ A∈copies, ∃ a : Fin 4, A=indexed a := by
  intro A hA
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

private theorem family_ne01 : Set.range face0≠Set.range face1 := by
  intro h
  have hy : (12 : Fin 32)∈Set.range face0 := by decide
  have hn : (12 : Fin 32)∉Set.range face1 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (14 : Fin 32)∈Set.range face0 := by decide
  have hn : (14 : Fin 32)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face1≠Set.range face2 := by
  intro h
  have hy : (18 : Fin 32)∈Set.range face1 := by decide
  have hn : (18 : Fin 32)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 32 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face1 face2 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 2 → (cycleGraph 12).Copy H := ![face0,face1]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face2) hm)
  · exact False.elim ((by decide : center∉Set.range face3) hm)

def codes : Fin 32 → ℕ := ![996365355101663925175770134109240993379711161837810918016,1195638425973526691552038247921850335130017469908242710604,1195638425787938877848067910644388401739716450537198854923,1295276481603147426228411026798849291862191794354358375501,91501706696720384,398546141929313064370526312584652426331175725606535971204,697455748376297154688256014307393651995281373042801136069,797092283858625420783588236015548839420327332364200477190,896728819340953687046361007763376308301651378968205234759,99636535482328266092631578146153435176373980985750196289,1096001889284879624770948066566096767673028592306508313280,199273070964659319778413013185021188145526045842604564618,3088732597168363611867464529166951336812551948683928936514,17816400912224277055079340432585540517732803149824,99636618625532521929660359018768562618609850688642748481,1394915297584787501312753041859387299035369363002240328592,1494548032234924699349596517416778163745411538775104091089,1594184567717247655741032609704932125736889745852043375619,199273070964662549846665522309911845480590527914159120514,1793457638681909497627512020963443841605129265434420389010,1893094174164237763718793602084835151089377683088340235475,1992730709832152831267197206291305182070408513510146917654,2092367257006494190477463667601725933325596684128112956759,298909606446991872348606174431624188350303371595669582019,1494791285495353053836840191792018527395835170282419319759,2394390493308228587395284558479213412284849398268435727896,2690186457928619527331897163831817834950058686240900093529,2789822987473597391770436280179047074031288968827932100250,2889459142965499951998450308827613234705655626881882249053,2989071359060583042755558719128220391849561329626969663390,3087151453759220087374707565459034474185307079875653138399,3087175779059166626190115430582871328168501604404006273804]
def oracle : Fin 32 → Fin 32 → Option (List (Fin 32)) := packedTraceOracle (by decide) codes
def distance : Fin 32 → Fin 32 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3,6,7,8,9,8,7,6,5],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6,3,4,5,6,5,4,3,2],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6,5,6,7,6,5,4,3,2],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1,4,5,6,7,8,9,8,7],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4,7,8,9,10,9,8,7,6],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5,8,9,10,11,10,9,8,7],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6,7,8,9,10,9,8,7,6],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7,6,7,8,9,8,7,6,5],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8,5,6,7,8,7,6,5,4],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7,4,5,6,7,6,5,4,3],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4,7,8,9,8,7,6,5,4],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5,6,7,8,7,6,5,4,3],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7,4,5,6,5,4,3,2,1],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2,5,6,7,8,9,8,7,6],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5,2,3,4,5,6,5,4,3],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4,1,2,3,4,5,6,5,4],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3,2,3,4,5,6,7,6,5],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2,3,4,5,6,7,8,7,6],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5,6,7,8,7,6,5,4,3],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4,7,8,9,8,7,6,5,4],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3,8,9,10,9,8,7,6,5],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2,7,8,9,10,9,8,7,6],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1,6,7,8,9,10,9,8,7],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0,5,6,7,8,9,10,9,8],![6,3,5,4,7,8,7,6,5,4,7,6,4,5,2,1,2,3,6,7,8,7,6,5,0,1,2,3,4,5,6,5],![7,4,6,5,8,9,8,7,6,5,8,7,5,6,3,2,3,4,7,8,9,8,7,6,1,0,1,2,3,4,5,6],![8,5,7,6,9,10,9,8,7,6,9,8,6,7,4,3,4,5,8,9,10,9,8,7,2,1,0,1,2,3,4,5],![9,6,6,7,10,11,10,9,8,7,8,7,5,8,5,4,5,6,7,8,9,10,9,8,3,2,1,0,1,2,3,4],![8,5,5,8,9,10,9,8,7,6,7,6,4,9,6,5,6,7,6,7,8,9,10,9,4,3,2,1,0,1,2,3],![7,4,4,9,8,9,8,7,6,5,6,5,3,8,5,6,7,8,5,6,7,8,9,10,5,4,3,2,1,0,1,2],![6,3,3,8,7,8,7,6,5,4,5,4,2,7,4,5,6,7,4,5,6,7,8,9,6,5,4,3,2,1,0,1],![5,2,2,7,6,7,6,5,4,3,4,3,1,6,3,4,5,6,3,4,5,6,7,8,5,6,5,4,3,2,1,0]]
def lengths (u v : Fin 32) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down

def next (u v : Fin 32) : Fin 32 :=
  ⟨packedCell codes u v % 32, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 32) : Prop :=
  (∀ v : Fin 32, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 32, distance u v≤32) ∧
  (∀ v : Fin 32, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)

instance (u : Fin 32) : Decidable (RowGood u) := by
  unfold RowGood
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b00 : PLift (RowGood 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b01 : PLift (RowGood 1) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b02 : PLift (RowGood 2) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b03 : PLift (RowGood 3) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b04 : PLift (RowGood 4) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b05 : PLift (RowGood 5) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b06 : PLift (RowGood 6) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b07 : PLift (RowGood 7) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b08 : PLift (RowGood 8) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b09 : PLift (RowGood 9) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b10 : PLift (RowGood 10) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b11 : PLift (RowGood 11) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b12 : PLift (RowGood 12) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b13 : PLift (RowGood 13) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b14 : PLift (RowGood 14) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b15 : PLift (RowGood 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b16 : PLift (RowGood 16) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b17 : PLift (RowGood 17) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b18 : PLift (RowGood 18) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b19 : PLift (RowGood 19) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b20 : PLift (RowGood 20) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b21 : PLift (RowGood 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b22 : PLift (RowGood 22) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b23 : PLift (RowGood 23) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b24 : PLift (RowGood 24) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b25 : PLift (RowGood 25) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b26 : PLift (RowGood 26) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b27 : PLift (RowGood 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b28 : PLift (RowGood 28) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b29 : PLift (RowGood 29) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b30 : PLift (RowGood 30) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b31 : PLift (RowGood 31) := ⟨by decide +kernel⟩
theorem all_rows : ∀ u : Fin 32, RowGood u := by
  intro u
  fin_cases u
  · exact b00.down
  · exact b01.down
  · exact b02.down
  · exact b03.down
  · exact b04.down
  · exact b05.down
  · exact b06.down
  · exact b07.down
  · exact b08.down
  · exact b09.down
  · exact b10.down
  · exact b11.down
  · exact b12.down
  · exact b13.down
  · exact b14.down
  · exact b15.down
  · exact b16.down
  · exact b17.down
  · exact b18.down
  · exact b19.down
  · exact b20.down
  · exact b21.down
  · exact b22.down
  · exact b23.down
  · exact b24.down
  · exact b25.down
  · exact b26.down
  · exact b27.down
  · exact b28.down
  · exact b29.down
  · exact b30.down
  · exact b31.down
theorem distance_zero (u v : Fin 32) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 32) : distance u v≤32 := (all_rows u).2.1 v
theorem local_step (u v : Fin 32) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 32) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    32 u (distance_bound u v)
  refine ⟨p,?_,hvalid,hlen⟩
  dsimp only [oracle,packedTraceOracle,packedHop,next]
  dsimp only [next] at hp
  exact hp

theorem oracle_valid : OracleValid H oracle := by
  intro u v
  obtain ⟨p,hp,hvalid,_⟩ := oracle_facts u v
  simpa only [hp,OracleEntryValid] using hvalid

theorem lengths_valid : LengthSummaryValid oracle lengths := by
  intro u v d hd
  obtain ⟨p,hp,_,hlen⟩ := oracle_facts u v
  refine ⟨p,hp,?_⟩
  change some (distance u v)=some d at hd
  exact hlen.trans (Option.some.inj hd)

def S : Finset (Fin 32) := {3, 13, 17, 23}
def rootM (other : Fin 32) : Fin 12 → Option (Fin 32) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 32) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 32)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 32) : List (PartialState (Fin 32)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 32 := 17
def portQ : Fin 32 := 23
def centerFace : Fin 4 := 0
def centerPos : Fin 12 := 10
theorem centerFace_eq : indexed centerFace centerPos=center := by decide
theorem centerMate_eq : phaseNeighbor (fun i => indexed centerFace i) (stored centerFace) centerPos=anchor := by decide
set_option maxRecDepth 100000 in
theorem faces_cover : supportAfter S faces=Finset.univ := by decide
theorem root_supportP : rowRootSupport center anchor portP portQ=S := by decide
theorem root_supportQ : rowRootSupport center anchor portQ portP=S := by decide
theorem adj_anchor : H.Adj center anchor := by decide
theorem adj_portP : H.Adj center portP := by decide
theorem adj_portQ : H.Adj center portQ := by decide
theorem anchor_ne_portP : anchor≠portP := by decide
theorem anchor_ne_portQ : anchor≠portQ := by decide
theorem ports_ne : portP≠portQ := by decide

def expected17 : List (PartialState (Fin 32)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,some 28,some 29,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 16,some 17]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 14,some 15,some 16,some 17])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream17_exact_box : PLift (stream 17=expected17) := ⟨by decide +kernel⟩
theorem stream17_exact : stream 17=expected17 := stream17_exact_box.down
def input17 : List Char := OddContact.leafChars 112 0x3628e49669ce04920718510040c343450a689e696428b08c7de75c6da6583ce04920718510080c3628dc75e7cc04920718510040c8a39259a7a297de75c6da6585d65544d24503ce34c2ca2481c61440c2040017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves17_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors15
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected17 input17=some []) := ⟨by decide +kernel⟩
theorem enumeration17_checked : checkEnumeration StageH4.successors15
    edges [] allow prune S (rootM 17) faces input17=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 17) faces=expected17 from stream17_exact]
  exact leaves17_checked.down

def expected23 : List (PartialState (Fin 32)) := [(Finset.univ,![some 3,some 13,none,none,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,some 28,some 29,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 28,some 29,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 26,some 27,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,some 9,some 8,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,none,none,none,none,none,none,some 20,some 21,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,none,none,none,none,some 22,some 23]),(Finset.univ,![some 3,some 13,some 0,some 10,none,none,some 26,some 27,none,none,some 22,some 23])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream23_exact_box : PLift (stream 23=expected23) := ⟨by decide +kernel⟩
theorem stream23_exact : stream 23=expected23 := stream23_exact_box.down
def input23 : List Char := OddContact.leafChars 224 0x2a495a6583ce04920718510040c3435d6a689e696428b08c7de75c6da6583ce04920718510080c3628e49669d45565c34503d865a6dc75e7cc04920718510080c28b0924d4556a6820718510040c3628e495a6dc75e7cc0924d45565c34503ce04920718510080c28b08c7de768a565c33628e495c6da6583ce04920718510080c3628dc75e7cc04920718510040c3628e49669e8a565c34503d865a6dc75e7cc04920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves23_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors15
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected23 input23=some []) := ⟨by decide +kernel⟩
theorem enumeration23_checked : checkEnumeration StageH4.successors15
    edges [] allow prune S (rootM 23) faces input23=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 23) faces=expected23 from stream23_exact]
  exact leaves23_checked.down

end StageH4.Row15
end

section
namespace StageH4.Instance15
open SimpleGraph Function OddContact
open StageH4.Row15

def row : CertifiedRow 32 where
  edges := edges
  bounds := by decide
  center := center
  anchor := anchor
  portP := portP
  portQ := portQ
  adj_anchor := adj_anchor
  adj_portP := adj_portP
  adj_portQ := adj_portQ
  distinctAP := anchor_ne_portP
  distinctAQ := anchor_ne_portQ
  distinctPQ := ports_ne
  k := 4
  indexed := indexed
  copies := copies
  copies_indexed := copies_indexed
  links := links
  stored := stored
  shared := links_shared
  unique := phases_unique
  phase := phase
  phase_binding := phase_binding
  centerFace := centerFace
  centerPos := centerPos
  centerFace_eq := centerFace_eq
  centerMate_eq := centerMate_eq
  familyVertex := supportVertex
  family := family
  knownCount := 2
  known := known
  known_small := by decide
  known_at_center := known_at_center
  S := S
  root_supportP := root_supportP
  root_supportQ := root_supportQ
  faces_cover := faces_cover
  neighbors := neighbors
  neighbors_valid := neighbors_valid
  oracle := oracle
  oracle_valid := oracle_valid
  lengths := lengths
  lengths_valid := lengths_valid
  targets := StageH4.successors15
  inputP := input17
  inputQ := input23
  checkedP := enumeration17_checked
  checkedQ := enumeration23_checked

theorem next_copy {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (f : H.Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (StageH4.successors15)[index]?=some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  row.next_copy avoid hm hdeg hvt f

end StageH4.Instance15
end

section
namespace StageH4.Row22
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(16,30),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
abbrev H := OddContact.natEdgeGraph 36 edges
def center : Fin 36 := 8
def anchor : Fin 36 := 9
def neighbors : Fin 36 → Finset (Fin 36) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7},{6,8},{7,9,29},{1,8},{0,11,35},{2,10,24},{1,2},{0,3},{1,15},{14,16},{15,17,30},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22},{11,25},{24,26},{25,27},{26,28},{27,29},{8,28},{16,31},{30,32},{31,33},{32,34},{33,35},{10,34}]

def face0Labels : Fin 12 → Fin 36 := ![0,4,5,6,7,8,9,1,12,2,11,10]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 36 := ![1,9,8,29,28,27,26,25,24,11,2,12]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 36 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 36 := ![0,10,11,2,18,19,20,21,22,23,3,13]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def face4Labels : Fin 12 → Fin 36 := ![0,10,35,34,33,32,31,30,16,17,3,13]
def face4 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face4Labels (by decide) (by decide)

def indexed : Fin 5 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3,face4]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3,face4]
def faces : List (Fin 12 → Fin 36) := faceFunctions copies
def links : List (PhaseConstraint 5) := [(0,5,1,2),(2,3,3,3),(0,0,4,0)]
def stored : Fin 5 → Fin 2 := ![1,1,0,0,0]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  intro c hc
  simp only [links,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  all_goals unfold SharedPhaseConstraint; decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_incidence2_6.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 36) : Fin 2 := if A=face0Labels then 1 else (if A=face1Labels then 1 else (if A=face2Labels then 0 else (if A=face3Labels then 0 else (if A=face4Labels then 0 else (0)))))

set_option maxRecDepth 100000 in
theorem phase_binding : ∀ a, phase (fun i => indexed a i)=stored a := by decide
theorem copies_indexed : ∀ A∈copies, ∃ a : Fin 5, A=indexed a := by
  intro A hA
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

private theorem family_ne01 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (4 : Fin 36)∈Set.range face0 := by decide
  have hn : (4 : Fin 36)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face3 := by
  intro h
  have hy : (4 : Fin 36)∈Set.range face0 := by decide
  have hn : (4 : Fin 36)∉Set.range face3 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face2≠Set.range face3 := by
  intro h
  have hy : (12 : Fin 36)∈Set.range face2 := by decide
  have hn : (12 : Fin 36)∉Set.range face3 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 36 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face2 face3 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 2 → (cycleGraph 12).Copy H := ![face0,face1]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face2) hm)
  · exact False.elim ((by decide : center∉Set.range face3) hm)
  · exact False.elim ((by decide : center∉Set.range face4) hm)

def codes : Fin 36 → ℕ := ![16716236777238425330543171113707126670604533702795381329685160576,20059496880699141149839684452142129787886671361800190589668999244,18387860451621981318249073033109538711123499455060145769127093003,21731133311478693712697926251875452152870615114479904145288254541,121596936225931122794546578081994747326875294272323584,6686494709163392479069695076256747265124437026886011132853633412,8358118386442078164898955737598507794154503582590973717939245509,10029742262945183983460558707275080398906594583610003906929132038,11701378494913846780464955515530565396176461448754974995448107591,1671623677448962775310671164442997377695795958439870184894500929,58506828650269443183466364183998210059162996190389252223592870592,16716236760340649926947664009942295835086727078349164424781635722,3343240977819100230067488363561497207320517482046437372809453634,298836630468849389320061938253642359598328914008261525504,1677337234428829570600462180712250413556346255048156956478672961,23454969721767905313864684913333977558137925779996776846262854544,28757151072820006655550433946158840471758184519585486009287373777,5020176478077342320533615459068428811171235758069461042586203139,3343247354557371006289129651360157519792121013866517336072659074,30089226191016339056548715869763737852366321404613170231642236050,31760850067519444872255823449977750108237962525935668480387134675,33432486299001601148758907030135672551120716013335718088450589974,38447344577361115920165509628641894631550386633462826663757567319,5014871031836056509431742055648127246444601650217355728539889859,18387860450406095099166723669160392950889716312217597582095725259,40118968254737102726015767334903486943476100316924364833077429784,41790591932015788136386223303994990425781085245609068811455403609,43462215612359458783909155358897475189676534379139742485019469594,45133839485797193527458779188986067599157987862187276203807586139,13372989418739935788861203858373115626764878065300625421768884744,51820333993741875165839992495902100536000378430075568211957449744,53491957571724579936876948131167563264167499185710520557280815006,55163574873821827129933952002688359111429125479367598852049606625,56834790539488460787664172096307322642410448159486027406598350882,58480301473595828184480938191573751858284718016598355070128371939,58480709584212705323876105827703292888964098138837072620716335754]
def oracle : Fin 36 → Fin 36 → Option (List (Fin 36)) := packedTraceOracle (by decide) codes
def distance : Fin 36 → Fin 36 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3,3,4,5,6,7,6,5,6,5,4,3,2],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6,4,5,6,5,4,3,4,5,6,7,6,5],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6,2,3,4,5,6,5,6,7,6,5,4,3],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1,5,6,7,8,9,8,3,4,5,6,5,4],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4,4,5,6,7,6,5,6,7,6,5,4,3],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5,5,6,7,6,5,4,7,8,7,6,5,4],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6,6,7,6,5,4,3,8,9,8,7,6,5],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7,7,6,5,4,3,2,7,8,9,8,7,6],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8,6,5,4,3,2,1,6,7,8,9,8,7],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7,5,6,5,4,3,2,5,6,7,8,7,6],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4,2,3,4,5,6,7,6,5,4,3,2,1],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5,1,2,3,4,5,6,7,6,5,4,3,2],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7,3,4,5,6,5,4,5,6,7,6,5,4],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2,4,5,6,7,8,7,4,5,6,5,4,3],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5,5,6,7,6,5,4,3,4,5,6,7,6],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4,6,7,8,7,6,5,2,3,4,5,6,7],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3,7,8,9,8,7,6,1,2,3,4,5,6],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2,6,7,8,9,8,7,2,3,4,5,6,5],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5,3,4,5,6,7,6,7,8,7,6,5,4],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4,4,5,6,7,8,7,8,9,8,7,6,5],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3,5,6,7,8,9,8,7,8,9,8,7,6],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2,6,7,8,9,10,9,6,7,8,9,8,7],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1,7,8,9,10,11,10,5,6,7,8,7,6],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0,6,7,8,9,10,9,4,5,6,7,6,5],![3,4,2,5,4,5,6,7,6,5,2,1,3,4,5,6,7,6,3,4,5,6,7,6,0,1,2,3,4,5,8,7,6,5,4,3],![4,5,3,6,5,6,7,6,5,6,3,2,4,5,6,7,8,7,4,5,6,7,8,7,1,0,1,2,3,4,9,8,7,6,5,4],![5,6,4,7,6,7,6,5,4,5,4,3,5,6,7,8,9,8,5,6,7,8,9,8,2,1,0,1,2,3,10,9,8,7,6,5],![6,5,5,8,7,6,5,4,3,4,5,4,6,7,6,7,8,9,6,7,8,9,10,9,3,2,1,0,1,2,9,10,9,8,7,6],![7,4,6,9,6,5,4,3,2,3,6,5,5,8,5,6,7,8,7,8,9,10,11,10,4,3,2,1,0,1,8,9,10,9,8,7],![6,3,5,8,5,4,3,2,1,2,7,6,4,7,4,5,6,7,6,7,8,9,10,9,5,4,3,2,1,0,7,8,9,10,9,8],![5,4,6,3,6,7,8,7,6,5,6,7,5,4,3,2,1,2,7,8,7,6,5,4,8,9,10,9,8,7,0,1,2,3,4,5],![6,5,7,4,7,8,9,8,7,6,5,6,6,5,4,3,2,3,8,9,8,7,6,5,7,8,9,10,9,8,1,0,1,2,3,4],![5,6,6,5,6,7,8,9,8,7,4,5,7,6,5,4,3,4,7,8,9,8,7,6,6,7,8,9,10,9,2,1,0,1,2,3],![4,7,5,6,5,6,7,8,9,8,3,4,6,5,6,5,4,5,6,7,8,9,8,7,5,6,7,8,9,10,3,2,1,0,1,2],![3,6,4,5,4,5,6,7,8,7,2,3,5,4,7,6,5,6,5,6,7,8,7,6,4,5,6,7,8,9,4,3,2,1,0,1],![2,5,3,4,3,4,5,6,7,6,1,2,4,3,6,7,6,5,4,5,6,7,6,5,3,4,5,6,7,8,5,4,3,2,1,0]]
def lengths (u v : Fin 36) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down

def next (u v : Fin 36) : Fin 36 :=
  ⟨packedCell codes u v % 36, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 36) : Prop :=
  (∀ v : Fin 36, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 36, distance u v≤36) ∧
  (∀ v : Fin 36, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)

instance (u : Fin 36) : Decidable (RowGood u) := by
  unfold RowGood
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b00 : PLift (RowGood 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b01 : PLift (RowGood 1) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b02 : PLift (RowGood 2) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b03 : PLift (RowGood 3) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b04 : PLift (RowGood 4) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b05 : PLift (RowGood 5) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b06 : PLift (RowGood 6) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b07 : PLift (RowGood 7) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b08 : PLift (RowGood 8) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b09 : PLift (RowGood 9) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b10 : PLift (RowGood 10) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b11 : PLift (RowGood 11) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b12 : PLift (RowGood 12) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b13 : PLift (RowGood 13) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b14 : PLift (RowGood 14) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b15 : PLift (RowGood 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b16 : PLift (RowGood 16) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b17 : PLift (RowGood 17) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b18 : PLift (RowGood 18) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b19 : PLift (RowGood 19) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b20 : PLift (RowGood 20) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b21 : PLift (RowGood 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b22 : PLift (RowGood 22) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b23 : PLift (RowGood 23) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b24 : PLift (RowGood 24) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b25 : PLift (RowGood 25) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b26 : PLift (RowGood 26) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b27 : PLift (RowGood 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b28 : PLift (RowGood 28) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b29 : PLift (RowGood 29) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b30 : PLift (RowGood 30) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b31 : PLift (RowGood 31) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b32 : PLift (RowGood 32) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b33 : PLift (RowGood 33) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b34 : PLift (RowGood 34) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b35 : PLift (RowGood 35) := ⟨by decide +kernel⟩
theorem all_rows : ∀ u : Fin 36, RowGood u := by
  intro u
  fin_cases u
  · exact b00.down
  · exact b01.down
  · exact b02.down
  · exact b03.down
  · exact b04.down
  · exact b05.down
  · exact b06.down
  · exact b07.down
  · exact b08.down
  · exact b09.down
  · exact b10.down
  · exact b11.down
  · exact b12.down
  · exact b13.down
  · exact b14.down
  · exact b15.down
  · exact b16.down
  · exact b17.down
  · exact b18.down
  · exact b19.down
  · exact b20.down
  · exact b21.down
  · exact b22.down
  · exact b23.down
  · exact b24.down
  · exact b25.down
  · exact b26.down
  · exact b27.down
  · exact b28.down
  · exact b29.down
  · exact b30.down
  · exact b31.down
  · exact b32.down
  · exact b33.down
  · exact b34.down
  · exact b35.down
theorem distance_zero (u v : Fin 36) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 36) : distance u v≤36 := (all_rows u).2.1 v
theorem local_step (u v : Fin 36) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 36) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    36 u (distance_bound u v)
  refine ⟨p,?_,hvalid,hlen⟩
  dsimp only [oracle,packedTraceOracle,packedHop,next]
  dsimp only [next] at hp
  exact hp

theorem oracle_valid : OracleValid H oracle := by
  intro u v
  obtain ⟨p,hp,hvalid,_⟩ := oracle_facts u v
  simpa only [hp,OracleEntryValid] using hvalid

theorem lengths_valid : LengthSummaryValid oracle lengths := by
  intro u v d hd
  obtain ⟨p,hp,_,hlen⟩ := oracle_facts u v
  refine ⟨p,hp,?_⟩
  change some (distance u v)=some d at hd
  exact hlen.trans (Option.some.inj hd)

def S : Finset (Fin 36) := {7, 8, 9, 29}
def rootM (other : Fin 36) : Fin 12 → Option (Fin 36) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 36) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 36)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 36) : List (PartialState (Fin 36)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 36 := 7
def portQ : Fin 36 := 29
def centerFace : Fin 5 := 0
def centerPos : Fin 12 := 5
theorem centerFace_eq : indexed centerFace centerPos=center := by decide
theorem centerMate_eq : phaseNeighbor (fun i => indexed centerFace i) (stored centerFace) centerPos=anchor := by decide
set_option maxRecDepth 100000 in
theorem faces_cover : supportAfter S faces=Finset.univ := by decide
theorem root_supportP : rowRootSupport center anchor portP portQ=S := by decide
theorem root_supportQ : rowRootSupport center anchor portQ portP=S := by decide
theorem adj_anchor : H.Adj center anchor := by decide
theorem adj_portP : H.Adj center portP := by decide
theorem adj_portQ : H.Adj center portQ := by decide
theorem anchor_ne_portP : anchor≠portP := by decide
theorem anchor_ne_portQ : anchor≠portQ := by decide
theorem ports_ne : portP≠portQ := by decide

def expected7 : List (PartialState (Fin 36)) := [(Finset.univ,![some 8,some 9,none,none,none,none,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,none,none,some 30,some 31,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,none,none,some 21,some 20,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,some 1,some 12,none,none,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 4,some 5,some 6,some 7])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream7_exact_box : PLift (stream 7=expected7) := ⟨by decide +kernel⟩
theorem stream7_exact : stream 7=expected7 := stream7_exact_box.down
def input7 : List Char := OddContact.leafChars 122 0x3434503ce0499a7a29aab10040c34345079f8218a328b61969b71d20904ca29aabb2d18510080c3435d6569a2798920718510040c3434507a9a2798920718510040c2a38a181f7904435d65544d208c0499a7a29aabb2d18510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves7_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors22
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected7 input7=some []) := ⟨by decide +kernel⟩
theorem enumeration7_checked : checkEnumeration StageH4.successors22
    edges [] allow prune S (rootM 7) faces input7=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 7) faces=expected7 from stream7_exact]
  exact leaves7_checked.down

def expected29 : List (PartialState (Fin 36)) := [(Finset.univ,![some 8,some 9,none,none,none,none,none,none,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 32,some 33,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 30,some 31,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 21,some 20,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 23,some 22,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 23,some 22,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 13,some 3,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 13,some 3,some 23,some 22,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 26,some 27,some 28,some 29]),(Finset.univ,![some 8,some 9,some 1,some 12,none,none,none,none,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,some 1,some 12,none,none,none,none,some 23,some 22,some 28,some 29])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream29_exact_box : PLift (stream 29=expected29) := ⟨by decide +kernel⟩
theorem stream29_exact : stream 29=expected29 := stream29_exact_box.down
def input29 : List Char := OddContact.leafChars 346 0x34345079f8218a328b61969b7165544d208c04920718510080c34345079f8218a328b61969b72db2baa9a0c04920718510080c34345079f8218a328b08c0499a7a29aab69b71d20718510080c34345079f8218a328b61969b7165544d208c04920718510080cb1744d0cd34345079f8218a328b61969b7165544d208c04920718510080c34345079f8218a328b61969b72db165e9a2798920718510080c2a38a181f7904435d6554b2d71b69960b08c04920718510080c2a38a181fb2d71b69960b08c04e3d07a9a2798920718510080c28b61969b72db2181f7904435d65544d208c04920718510080c34345079f8218a328b61969b72db2baa9a2798920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves29_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors22
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected29 input29=some []) := ⟨by decide +kernel⟩
theorem enumeration29_checked : checkEnumeration StageH4.successors22
    edges [] allow prune S (rootM 29) faces input29=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 29) faces=expected29 from stream29_exact]
  exact leaves29_checked.down

end StageH4.Row22
end

section
namespace StageH4.Instance22
open SimpleGraph Function OddContact
open StageH4.Row22

def row : CertifiedRow 36 where
  edges := edges
  bounds := by decide
  center := center
  anchor := anchor
  portP := portP
  portQ := portQ
  adj_anchor := adj_anchor
  adj_portP := adj_portP
  adj_portQ := adj_portQ
  distinctAP := anchor_ne_portP
  distinctAQ := anchor_ne_portQ
  distinctPQ := ports_ne
  k := 5
  indexed := indexed
  copies := copies
  copies_indexed := copies_indexed
  links := links
  stored := stored
  shared := links_shared
  unique := phases_unique
  phase := phase
  phase_binding := phase_binding
  centerFace := centerFace
  centerPos := centerPos
  centerFace_eq := centerFace_eq
  centerMate_eq := centerMate_eq
  familyVertex := supportVertex
  family := family
  knownCount := 2
  known := known
  known_small := by decide
  known_at_center := known_at_center
  S := S
  root_supportP := root_supportP
  root_supportQ := root_supportQ
  faces_cover := faces_cover
  neighbors := neighbors
  neighbors_valid := neighbors_valid
  oracle := oracle
  oracle_valid := oracle_valid
  lengths := lengths
  lengths_valid := lengths_valid
  targets := StageH4.successors22
  inputP := input7
  inputQ := input29
  checkedP := enumeration7_checked
  checkedQ := enumeration29_checked

theorem next_copy {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (f : H.Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (StageH4.successors22)[index]?=some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  row.next_copy avoid hm hdeg hvt f

end StageH4.Instance22
end

section
namespace StageH4.Row23
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(8,29),(10,11),(10,35),(11,24),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
abbrev H := OddContact.natEdgeGraph 36 edges
def center : Fin 36 := 8
def anchor : Fin 36 := 9
def neighbors : Fin 36 → Finset (Fin 36) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7},{6,8},{7,9,29},{1,8},{0,11,35},{2,10,24},{1,2},{0,3},{1,15},{14,16},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23,30},{3,22},{11,25},{24,26},{25,27},{26,28},{27,29},{8,28},{22,31},{30,32},{31,33},{32,34},{33,35},{10,34}]

def face0Labels : Fin 12 → Fin 36 := ![0,4,5,6,7,8,9,1,12,2,11,10]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 36 := ![1,9,8,29,28,27,26,25,24,11,2,12]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 36 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 36 := ![0,10,11,2,18,19,20,21,22,23,3,13]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def face4Labels : Fin 12 → Fin 36 := ![0,10,35,34,33,32,31,30,22,23,3,13]
def face4 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face4Labels (by decide) (by decide)

def indexed : Fin 5 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3,face4]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3,face4]
def faces : List (Fin 12 → Fin 36) := faceFunctions copies
def links : List (PhaseConstraint 5) := [(0,5,1,2),(2,3,3,3),(0,0,4,0)]
def stored : Fin 5 → Fin 2 := ![1,1,0,0,0]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  intro c hc
  simp only [links,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  all_goals unfold SharedPhaseConstraint; decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_incidence2_7.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 36) : Fin 2 := if A=face0Labels then 1 else (if A=face1Labels then 1 else (if A=face2Labels then 0 else (if A=face3Labels then 0 else (if A=face4Labels then 0 else (0)))))

set_option maxRecDepth 100000 in
theorem phase_binding : ∀ a, phase (fun i => indexed a i)=stored a := by decide
theorem copies_indexed : ∀ A∈copies, ∃ a : Fin 5, A=indexed a := by
  intro A hA
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

private theorem family_ne01 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (4 : Fin 36)∈Set.range face0 := by decide
  have hn : (4 : Fin 36)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face3 := by
  intro h
  have hy : (4 : Fin 36)∈Set.range face0 := by decide
  have hn : (4 : Fin 36)∉Set.range face3 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face2≠Set.range face3 := by
  intro h
  have hy : (12 : Fin 36)∈Set.range face2 := by decide
  have hn : (12 : Fin 36)∉Set.range face3 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 36 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face2 face3 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 2 → (cycleGraph 12).Copy H := ![face0,face1]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face2) hm)
  · exact False.elim ((by decide : center∉Set.range face3) hm)
  · exact False.elim ((by decide : center∉Set.range face4) hm)

def codes : Fin 36 → ℕ := ![16716236777238425330543171113707126670604533702795381329685160576,20059484127271250063912605193978169843013645286653215777731690572,18387860460816954563444406183259620874025354556772580502228706059,21731171571762366970479164026367331987489693339920828581100180557,121596936225931122794546578081994747326875294272323584,6686494709163392479069695076256747265124437026886011132853633412,8358118386442078164898955737598507794154503582590973717939245509,10029742063720763670895007120689966869366400713173918023060849158,11701365741485955694537876257366605451303435373608000183510798919,1671623677448962775310671164442997377695795958439870184894500929,58506828650269443183466364183998210059162996190389252223592870592,16716236760340649926947664009942295835086727078349164424781635722,3343247354533045773031027992643477179757030519619924778778107970,298836630468849389320061938253642359598328914008261525504,1671625071849627691105371612337131437117693111593694685071937601,23402744235329488129909571145332889773555954182698836079115559824,28417602513689002901316179276086030230300699648693534745237451729,5014871032152208543612088904202580391038369109884330688278967299,3343249047964943663096318137333622520883768912573247348953063554,30089238944444230142475795127927697797239347479760145043579544722,31761666090745045140755122102602767104872055832143448804873811155,33484711785440018332714020798136760335702687610633658855597884694,38630178416893194864753185220219561684642878487020031190553679191,5022625145111252029547819328144367245100329828334084707912003779,18387860450406095099166723669160392950889716312217597582095725259,40118968254737102726015767334903486943476100316924364833077429784,41790591932015788136386223303994990425781085245609068811455403609,43462215609294467702177377642180781135375916011902264240652265242,45133839286572773214893227602400954069617793991751190319939303259,13372989418739935788861203858373115626764878065300625421768884744,51820333993887827122112934291936228824300407876134495747403507094,53491957571725339917728360200685029180280511652880741642203162526,55163574873870465904424324451763990330686337348549504286760769633,56834790539536351273316231120431026620609470580902514793535121570,58480301473595828184480230231450927156417343279082294999906138339,58480709584212705323876105827703292888964098138837072620716335754]
def oracle : Fin 36 → Fin 36 → Option (List (Fin 36)) := packedTraceOracle (by decide) codes
def distance : Fin 36 → Fin 36 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3,3,4,5,6,7,6,5,6,5,4,3,2],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6,4,5,6,5,4,3,8,9,8,7,6,5],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6,2,3,4,5,6,5,6,7,6,5,4,3],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1,5,6,7,8,9,8,3,4,5,6,5,4],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4,4,5,6,7,6,5,6,7,6,5,4,3],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5,5,6,7,6,5,4,7,8,7,6,5,4],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6,6,7,6,5,4,3,8,9,8,7,6,5],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7,7,6,5,4,3,2,9,10,9,8,7,6],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8,6,5,4,3,2,1,10,11,10,9,8,7],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7,5,6,5,4,3,2,9,10,9,8,7,6],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4,2,3,4,5,6,7,6,5,4,3,2,1],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5,1,2,3,4,5,6,7,6,5,4,3,2],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7,3,4,5,6,5,4,7,8,7,6,5,4],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2,4,5,6,7,8,7,4,5,6,5,4,3],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5,5,6,7,6,5,4,7,8,9,8,7,6],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4,6,7,8,7,6,5,6,7,8,9,8,7],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3,7,8,9,8,7,6,5,6,7,8,7,6],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2,6,7,8,9,8,7,4,5,6,7,6,5],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5,3,4,5,6,7,6,5,6,7,6,5,4],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4,4,5,6,7,8,7,4,5,6,7,6,5],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3,5,6,7,8,9,8,3,4,5,6,7,6],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2,6,7,8,9,10,9,2,3,4,5,6,7],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1,7,8,9,10,11,10,1,2,3,4,5,6],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0,6,7,8,9,10,9,2,3,4,5,6,5],![3,4,2,5,4,5,6,7,6,5,2,1,3,4,5,6,7,6,3,4,5,6,7,6,0,1,2,3,4,5,8,7,6,5,4,3],![4,5,3,6,5,6,7,6,5,6,3,2,4,5,6,7,8,7,4,5,6,7,8,7,1,0,1,2,3,4,9,8,7,6,5,4],![5,6,4,7,6,7,6,5,4,5,4,3,5,6,7,8,9,8,5,6,7,8,9,8,2,1,0,1,2,3,10,9,8,7,6,5],![6,5,5,8,7,6,5,4,3,4,5,4,6,7,6,7,8,9,6,7,8,9,10,9,3,2,1,0,1,2,11,10,9,8,7,6],![7,4,6,9,6,5,4,3,2,3,6,5,5,8,5,6,7,8,7,8,9,10,11,10,4,3,2,1,0,1,12,11,10,9,8,7],![6,3,5,8,5,4,3,2,1,2,7,6,4,7,4,5,6,7,6,7,8,9,10,9,5,4,3,2,1,0,11,12,11,10,9,8],![5,8,6,3,6,7,8,9,10,9,6,7,7,4,7,6,5,4,5,4,3,2,1,2,8,9,10,11,12,11,0,1,2,3,4,5],![6,9,7,4,7,8,9,10,11,10,5,6,8,5,8,7,6,5,6,5,4,3,2,3,7,8,9,10,11,12,1,0,1,2,3,4],![5,8,6,5,6,7,8,9,10,9,4,5,7,6,9,8,7,6,7,6,5,4,3,4,6,7,8,9,10,11,2,1,0,1,2,3],![4,7,5,6,5,6,7,8,9,8,3,4,6,5,8,9,8,7,6,7,6,5,4,5,5,6,7,8,9,10,3,2,1,0,1,2],![3,6,4,5,4,5,6,7,8,7,2,3,5,4,7,8,7,6,5,6,7,6,5,6,4,5,6,7,8,9,4,3,2,1,0,1],![2,5,3,4,3,4,5,6,7,6,1,2,4,3,6,7,6,5,4,5,6,7,6,5,3,4,5,6,7,8,5,4,3,2,1,0]]
def lengths (u v : Fin 36) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down

def next (u v : Fin 36) : Fin 36 :=
  ⟨packedCell codes u v % 36, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 36) : Prop :=
  (∀ v : Fin 36, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 36, distance u v≤36) ∧
  (∀ v : Fin 36, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)

instance (u : Fin 36) : Decidable (RowGood u) := by
  unfold RowGood
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b00 : PLift (RowGood 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b01 : PLift (RowGood 1) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b02 : PLift (RowGood 2) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b03 : PLift (RowGood 3) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b04 : PLift (RowGood 4) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b05 : PLift (RowGood 5) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b06 : PLift (RowGood 6) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b07 : PLift (RowGood 7) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b08 : PLift (RowGood 8) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b09 : PLift (RowGood 9) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b10 : PLift (RowGood 10) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b11 : PLift (RowGood 11) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b12 : PLift (RowGood 12) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b13 : PLift (RowGood 13) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b14 : PLift (RowGood 14) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b15 : PLift (RowGood 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b16 : PLift (RowGood 16) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b17 : PLift (RowGood 17) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b18 : PLift (RowGood 18) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b19 : PLift (RowGood 19) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b20 : PLift (RowGood 20) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b21 : PLift (RowGood 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b22 : PLift (RowGood 22) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b23 : PLift (RowGood 23) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b24 : PLift (RowGood 24) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b25 : PLift (RowGood 25) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b26 : PLift (RowGood 26) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b27 : PLift (RowGood 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b28 : PLift (RowGood 28) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b29 : PLift (RowGood 29) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b30 : PLift (RowGood 30) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b31 : PLift (RowGood 31) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b32 : PLift (RowGood 32) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b33 : PLift (RowGood 33) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b34 : PLift (RowGood 34) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b35 : PLift (RowGood 35) := ⟨by decide +kernel⟩
theorem all_rows : ∀ u : Fin 36, RowGood u := by
  intro u
  fin_cases u
  · exact b00.down
  · exact b01.down
  · exact b02.down
  · exact b03.down
  · exact b04.down
  · exact b05.down
  · exact b06.down
  · exact b07.down
  · exact b08.down
  · exact b09.down
  · exact b10.down
  · exact b11.down
  · exact b12.down
  · exact b13.down
  · exact b14.down
  · exact b15.down
  · exact b16.down
  · exact b17.down
  · exact b18.down
  · exact b19.down
  · exact b20.down
  · exact b21.down
  · exact b22.down
  · exact b23.down
  · exact b24.down
  · exact b25.down
  · exact b26.down
  · exact b27.down
  · exact b28.down
  · exact b29.down
  · exact b30.down
  · exact b31.down
  · exact b32.down
  · exact b33.down
  · exact b34.down
  · exact b35.down
theorem distance_zero (u v : Fin 36) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 36) : distance u v≤36 := (all_rows u).2.1 v
theorem local_step (u v : Fin 36) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 36) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    36 u (distance_bound u v)
  refine ⟨p,?_,hvalid,hlen⟩
  dsimp only [oracle,packedTraceOracle,packedHop,next]
  dsimp only [next] at hp
  exact hp

theorem oracle_valid : OracleValid H oracle := by
  intro u v
  obtain ⟨p,hp,hvalid,_⟩ := oracle_facts u v
  simpa only [hp,OracleEntryValid] using hvalid

theorem lengths_valid : LengthSummaryValid oracle lengths := by
  intro u v d hd
  obtain ⟨p,hp,_,hlen⟩ := oracle_facts u v
  refine ⟨p,hp,?_⟩
  change some (distance u v)=some d at hd
  exact hlen.trans (Option.some.inj hd)

def S : Finset (Fin 36) := {7, 8, 9, 29}
def rootM (other : Fin 36) : Fin 12 → Option (Fin 36) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 36) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 36)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 36) : List (PartialState (Fin 36)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 36 := 7
def portQ : Fin 36 := 29
def centerFace : Fin 5 := 0
def centerPos : Fin 12 := 5
theorem centerFace_eq : indexed centerFace centerPos=center := by decide
theorem centerMate_eq : phaseNeighbor (fun i => indexed centerFace i) (stored centerFace) centerPos=anchor := by decide
set_option maxRecDepth 100000 in
theorem faces_cover : supportAfter S faces=Finset.univ := by decide
theorem root_supportP : rowRootSupport center anchor portP portQ=S := by decide
theorem root_supportQ : rowRootSupport center anchor portQ portP=S := by decide
theorem adj_anchor : H.Adj center anchor := by decide
theorem adj_portP : H.Adj center portP := by decide
theorem adj_portQ : H.Adj center portQ := by decide
theorem anchor_ne_portP : anchor≠portP := by decide
theorem anchor_ne_portQ : anchor≠portQ := by decide
theorem ports_ne : portP≠portQ := by decide

def expected7 : List (PartialState (Fin 36)) := [(Finset.univ,![some 8,some 9,none,none,none,none,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,some 32,some 33,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,some 30,some 31,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,none,none,some 30,some 31,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,none,none,some 21,some 20,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,some 1,some 12,none,none,none,none,none,none,some 6,some 7]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 4,some 5,some 6,some 7])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream7_exact_box : PLift (stream 7=expected7) := ⟨by decide +kernel⟩
theorem stream7_exact : stream 7=expected7 := stream7_exact_box.down
def input7 : List Char := OddContact.leafChars 174 0x3434503ce0499a7a29aab10040c3435d679f8218a328b61969b71d20904ca29aabb2d18510080c2a38a181f7965c34503ce04c0924d4569a2798920718510080c3435d67a9a2798920718510040c2a38a181f7a798920718510040c3435d679f82798920718510040c3435d679f8218a328b61969b71d2099a7a29aabb2d18510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves7_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors23
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected7 input7=some []) := ⟨by decide +kernel⟩
theorem enumeration7_checked : checkEnumeration StageH4.successors23
    edges [] allow prune S (rootM 7) faces input7=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 7) faces=expected7 from stream7_exact]
  exact leaves7_checked.down

def expected29 : List (PartialState (Fin 36)) := [(Finset.univ,![some 8,some 9,none,none,none,none,none,none,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,some 32,some 33,none,none,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,some 30,some 31,none,none,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,some 30,some 31,some 32,some 33,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 32,some 33,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 30,some 31,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 30,some 31,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 21,some 20,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 23,some 22,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 23,some 22,some 30,some 31,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,some 13,some 3,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,none,none,none,none,some 26,some 27,some 28,some 29]),(Finset.univ,![some 8,some 9,none,none,some 30,some 31,none,none,some 26,some 27,some 28,some 29]),(Finset.univ,![some 8,some 9,some 1,some 12,none,none,none,none,none,none,some 28,some 29]),(Finset.univ,![some 8,some 9,some 1,some 12,none,none,none,none,some 30,some 31,some 28,some 29])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream29_exact_box : PLift (stream 29=expected29) := ⟨by decide +kernel⟩
theorem stream29_exact : stream 29=expected29 := stream29_exact_box.down
def input29 : List Char := OddContact.leafChars 454 0x2a38a181f71b69960b0924d45567abaa9a0c04920718510080c3435d679f8218a328b61969b72db2baa9a0c04920718510080c2a38a181faab69960b0924d45565c34503ce04920718510080c3435d679f8218a328b08c0499a7a29aab69b71d20718510080cb1744d0cd2a38a181f71b69960b0924d45565c34503ce04920718510080cb1e5d558d3435d679f8218a328b61969b72db144d208c04920718510080c2a38a181f71b69960b0924d45565c34503ce04920718510080c2a38a181fb2d71b69960b0924d45567a9a2798920718510080c2a38a1b2d71b69960b0924d45565c34503ce04920718510080c2a38a1b2d71b69960b0924d45565c34503ce04920718510080c2a38a181faabb2d71b69960b0924d45567a798920718510080c2a38a1aabb2d71b69960b0924d455679f82798920718510080c3435d679f8218a328b61969b72db2baa9a2798920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves29_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors23
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected29 input29=some []) := ⟨by decide +kernel⟩
theorem enumeration29_checked : checkEnumeration StageH4.successors23
    edges [] allow prune S (rootM 29) faces input29=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 29) faces=expected29 from stream29_exact]
  exact leaves29_checked.down

end StageH4.Row23
end

section
namespace StageH4.Instance23
open SimpleGraph Function OddContact
open StageH4.Row23

def row : CertifiedRow 36 where
  edges := edges
  bounds := by decide
  center := center
  anchor := anchor
  portP := portP
  portQ := portQ
  adj_anchor := adj_anchor
  adj_portP := adj_portP
  adj_portQ := adj_portQ
  distinctAP := anchor_ne_portP
  distinctAQ := anchor_ne_portQ
  distinctPQ := ports_ne
  k := 5
  indexed := indexed
  copies := copies
  copies_indexed := copies_indexed
  links := links
  stored := stored
  shared := links_shared
  unique := phases_unique
  phase := phase
  phase_binding := phase_binding
  centerFace := centerFace
  centerPos := centerPos
  centerFace_eq := centerFace_eq
  centerMate_eq := centerMate_eq
  familyVertex := supportVertex
  family := family
  knownCount := 2
  known := known
  known_small := by decide
  known_at_center := known_at_center
  S := S
  root_supportP := root_supportP
  root_supportQ := root_supportQ
  faces_cover := faces_cover
  neighbors := neighbors
  neighbors_valid := neighbors_valid
  oracle := oracle
  oracle_valid := oracle_valid
  lengths := lengths
  lengths_valid := lengths_valid
  targets := StageH4.successors23
  inputP := input7
  inputQ := input29
  checkedP := enumeration7_checked
  checkedQ := enumeration29_checked

theorem next_copy {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (f : H.Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (StageH4.successors23)[index]?=some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  row.next_copy avoid hm hdeg hvt f

end StageH4.Instance23
end

section
namespace StageH4.Row24
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(10,35),(11,29),(14,15),(15,16),(15,24),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23),(22,30),(24,25),(25,26),(26,27),(27,28),(28,29),(30,31),(31,32),(32,33),(33,34),(34,35)]
abbrev H := OddContact.natEdgeGraph 36 edges
def center : Fin 36 := 15
def anchor : Fin 36 := 14
def neighbors : Fin 36 → Finset (Fin 36) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7},{6,8},{7,9},{1,8},{0,11,35},{2,10,29},{1,2},{0,3},{1,15},{14,16,24},{15,17},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23,30},{3,22},{15,25},{24,26},{25,27},{26,28},{27,29},{11,28},{22,31},{30,32},{31,33},{32,34},{33,35},{10,34}]

def face0Labels : Fin 12 → Fin 36 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 36 := ![1,12,2,11,29,28,27,26,25,24,15,14]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 36 := ![0,4,5,6,7,8,9,1,12,2,11,10]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 36 := ![0,10,11,2,18,19,20,21,22,23,3,13]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def face4Labels : Fin 12 → Fin 36 := ![0,10,35,34,33,32,31,30,22,23,3,13]
def face4 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face4Labels (by decide) (by decide)

def indexed : Fin 5 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3,face4]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3,face4]
def faces : List (Fin 12 → Fin 36) := faceFunctions copies
def links : List (PhaseConstraint 5) := [(0,2,1,3),(2,0,3,0),(0,0,4,0)]
def stored : Fin 5 → Fin 2 := ![0,0,1,0,0]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  intro c hc
  simp only [links,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  all_goals unfold SharedPhaseConstraint; decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_incidence2_8.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 36) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 1 else (if A=face3Labels then 0 else (if A=face4Labels then 0 else (0)))))

set_option maxRecDepth 100000 in
theorem phase_binding : ∀ a, phase (fun i => indexed a i)=stored a := by decide
theorem copies_indexed : ∀ A∈copies, ∃ a : Fin 5, A=indexed a := by
  intro A hA
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

private theorem family_ne01 : Set.range face0≠Set.range face2 := by
  intro h
  have hy : (14 : Fin 36)∈Set.range face0 := by decide
  have hn : (14 : Fin 36)∉Set.range face2 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face3 := by
  intro h
  have hy : (12 : Fin 36)∈Set.range face0 := by decide
  have hn : (12 : Fin 36)∉Set.range face3 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face2≠Set.range face3 := by
  intro h
  have hy : (4 : Fin 36)∈Set.range face2 := by decide
  have hn : (4 : Fin 36)∉Set.range face3 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 36 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face2 face3 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 2 → (cycleGraph 12).Copy H := ![face0,face1]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face2) hm)
  · exact False.elim ((by decide : center∉Set.range face3) hm)
  · exact False.elim ((by decide : center∉Set.range face4) hm)

def codes : Fin 36 → ℕ := ![16716236777384341654081190696656174433727534554295774719293825664,20059484127344226223286170380206059181131988329673406439723941964,18387860460793009320640677415046302324867666694051186064950567691,21731171571762367341652767110711023555210188269880157486638224461,91501706696720384,6686494709114742012566223979915583004412977397727704450363048324,8358118386393427518606876850703459766382083239341576574234546629,10029742063672113204436137514745863854938012520560908063582224902,11701365740999449174081164776207117468417078797681256061034336839,1671623677278685503141555994978895751093572943011975696706965569,58506828650532840854307380634344714099897562680324591033652392640,16716236760989071898743874780925175912277449202201528075519795338,3343247354557370913489362769728136418182636601709245893638889538,298836630473198034633775409766241824661495344501927706624,1671625071849710834304672938103471330490057478300446586677497921,23402744235333288962100639203779448273422253843448263767572407184,28417602513689002901316179276086030230300699648693534745237451729,5014871031836133713824019216005503474728092536157200412073276419,3343249047964943663096318137333622520883768912573247348953063554,30089238944444230142475795127927697797239347479760145043579544722,31761666090745045140755122102602767104872055832143448804873811155,33484711785440018335613117673945741344102330986077945851375338774,38630178416893195050339986762391407468503125951999695643322701143,5022625145111252029547819328144367245100329828334084707912003779,25074355159423535807552402372049955866120593895405090946770858959,43462202855817931994280819468019275738023543795368689179765605912,45133839087300088178012803111390269039206788149017677557171336795,46805462960738196974637731489585662523540149324512453660445886108,48477086641081493569086066953845714922881838220250738892096264029,18387860450503016320150462885540287813188036252691245445275235019,51820333993887827122112934291936228824300407876134495747403507094,53491957571773230217793617685336881741018711349889162787002378142,55163574873870465901525227575955009322286693973105217290983315553,56834790539536351273271629630033965374326399144357218070523160738,58480301473595828184480230231450927156417343279082294999906138339,58480709584212705323876105827703292888964098138837072620716335754]
def oracle : Fin 36 → Fin 36 → Option (List (Fin 36)) := packedTraceOracle (by decide) codes
def distance : Fin 36 → Fin 36 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3,6,7,6,5,4,3,5,6,5,4,3,2],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6,3,4,5,6,5,4,8,9,8,7,6,5],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6,5,6,5,4,3,2,6,7,6,5,4,3],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1,4,5,6,7,6,5,3,4,5,6,5,4],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4,7,8,7,6,5,4,6,7,6,5,4,3],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5,8,9,8,7,6,5,7,8,7,6,5,4],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6,7,8,9,8,7,6,8,9,8,7,6,5],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7,6,7,8,9,8,7,9,10,9,8,7,6],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8,5,6,7,8,7,6,10,11,10,9,8,7],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7,4,5,6,7,6,5,9,10,9,8,7,6],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4,7,6,5,4,3,2,6,5,4,3,2,1],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5,6,5,4,3,2,1,7,6,5,4,3,2],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7,4,5,6,5,4,3,7,8,7,6,5,4],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2,5,6,7,6,5,4,4,5,6,5,4,3],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5,2,3,4,5,6,5,7,8,9,8,7,6],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4,1,2,3,4,5,6,6,7,8,9,8,7],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3,2,3,4,5,6,7,5,6,7,8,7,6],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2,3,4,5,6,7,6,4,5,6,7,6,5],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5,6,7,6,5,4,3,5,6,7,6,5,4],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4,7,8,7,6,5,4,4,5,6,7,6,5],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3,8,9,8,7,6,5,3,4,5,6,7,6],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2,7,8,9,8,7,6,2,3,4,5,6,7],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1,6,7,8,9,8,7,1,2,3,4,5,6],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0,5,6,7,8,7,6,2,3,4,5,6,5],![6,3,5,4,7,8,7,6,5,4,7,6,4,5,2,1,2,3,6,7,8,7,6,5,0,1,2,3,4,5,7,8,9,10,9,8],![7,4,6,5,8,9,8,7,6,5,6,5,5,6,3,2,3,4,7,8,9,8,7,6,1,0,1,2,3,4,8,9,10,9,8,7],![6,5,5,6,7,8,9,8,7,6,5,4,6,7,4,3,4,5,6,7,8,9,8,7,2,1,0,1,2,3,9,10,9,8,7,6],![5,6,4,7,6,7,8,9,8,7,4,3,5,6,5,4,5,6,5,6,7,8,9,8,3,2,1,0,1,2,10,9,8,7,6,5],![4,5,3,6,5,6,7,8,7,6,3,2,4,5,6,5,6,7,4,5,6,7,8,7,4,3,2,1,0,1,9,8,7,6,5,4],![3,4,2,5,4,5,6,7,6,5,2,1,3,4,5,6,7,6,3,4,5,6,7,6,5,4,3,2,1,0,8,7,6,5,4,3],![5,8,6,3,6,7,8,9,10,9,6,7,7,4,7,6,5,4,5,4,3,2,1,2,7,8,9,10,9,8,0,1,2,3,4,5],![6,9,7,4,7,8,9,10,11,10,5,6,8,5,8,7,6,5,6,5,4,3,2,3,8,9,10,9,8,7,1,0,1,2,3,4],![5,8,6,5,6,7,8,9,10,9,4,5,7,6,9,8,7,6,7,6,5,4,3,4,9,10,9,8,7,6,2,1,0,1,2,3],![4,7,5,6,5,6,7,8,9,8,3,4,6,5,8,9,8,7,6,7,6,5,4,5,10,9,8,7,6,5,3,2,1,0,1,2],![3,6,4,5,4,5,6,7,8,7,2,3,5,4,7,8,7,6,5,6,7,6,5,6,9,8,7,6,5,4,4,3,2,1,0,1],![2,5,3,4,3,4,5,6,7,6,1,2,4,3,6,7,6,5,4,5,6,7,6,5,8,7,6,5,4,3,5,4,3,2,1,0]]
def lengths (u v : Fin 36) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down

def next (u v : Fin 36) : Fin 36 :=
  ⟨packedCell codes u v % 36, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 36) : Prop :=
  (∀ v : Fin 36, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 36, distance u v≤36) ∧
  (∀ v : Fin 36, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)

instance (u : Fin 36) : Decidable (RowGood u) := by
  unfold RowGood
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b00 : PLift (RowGood 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b01 : PLift (RowGood 1) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b02 : PLift (RowGood 2) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b03 : PLift (RowGood 3) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b04 : PLift (RowGood 4) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b05 : PLift (RowGood 5) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b06 : PLift (RowGood 6) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b07 : PLift (RowGood 7) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b08 : PLift (RowGood 8) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b09 : PLift (RowGood 9) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b10 : PLift (RowGood 10) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b11 : PLift (RowGood 11) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b12 : PLift (RowGood 12) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b13 : PLift (RowGood 13) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b14 : PLift (RowGood 14) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b15 : PLift (RowGood 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b16 : PLift (RowGood 16) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b17 : PLift (RowGood 17) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b18 : PLift (RowGood 18) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b19 : PLift (RowGood 19) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b20 : PLift (RowGood 20) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b21 : PLift (RowGood 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b22 : PLift (RowGood 22) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b23 : PLift (RowGood 23) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b24 : PLift (RowGood 24) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b25 : PLift (RowGood 25) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b26 : PLift (RowGood 26) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b27 : PLift (RowGood 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b28 : PLift (RowGood 28) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b29 : PLift (RowGood 29) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b30 : PLift (RowGood 30) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b31 : PLift (RowGood 31) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b32 : PLift (RowGood 32) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b33 : PLift (RowGood 33) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b34 : PLift (RowGood 34) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b35 : PLift (RowGood 35) := ⟨by decide +kernel⟩
theorem all_rows : ∀ u : Fin 36, RowGood u := by
  intro u
  fin_cases u
  · exact b00.down
  · exact b01.down
  · exact b02.down
  · exact b03.down
  · exact b04.down
  · exact b05.down
  · exact b06.down
  · exact b07.down
  · exact b08.down
  · exact b09.down
  · exact b10.down
  · exact b11.down
  · exact b12.down
  · exact b13.down
  · exact b14.down
  · exact b15.down
  · exact b16.down
  · exact b17.down
  · exact b18.down
  · exact b19.down
  · exact b20.down
  · exact b21.down
  · exact b22.down
  · exact b23.down
  · exact b24.down
  · exact b25.down
  · exact b26.down
  · exact b27.down
  · exact b28.down
  · exact b29.down
  · exact b30.down
  · exact b31.down
  · exact b32.down
  · exact b33.down
  · exact b34.down
  · exact b35.down
theorem distance_zero (u v : Fin 36) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 36) : distance u v≤36 := (all_rows u).2.1 v
theorem local_step (u v : Fin 36) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 36) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    36 u (distance_bound u v)
  refine ⟨p,?_,hvalid,hlen⟩
  dsimp only [oracle,packedTraceOracle,packedHop,next]
  dsimp only [next] at hp
  exact hp

theorem oracle_valid : OracleValid H oracle := by
  intro u v
  obtain ⟨p,hp,hvalid,_⟩ := oracle_facts u v
  simpa only [hp,OracleEntryValid] using hvalid

theorem lengths_valid : LengthSummaryValid oracle lengths := by
  intro u v d hd
  obtain ⟨p,hp,_,hlen⟩ := oracle_facts u v
  refine ⟨p,hp,?_⟩
  change some (distance u v)=some d at hd
  exact hlen.trans (Option.some.inj hd)

def S : Finset (Fin 36) := {14, 15, 16, 24}
def rootM (other : Fin 36) : Fin 12 → Option (Fin 36) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 36) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 36)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 36) : List (PartialState (Fin 36)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 36 := 16
def portQ : Fin 36 := 24
def centerFace : Fin 5 := 0
def centerPos : Fin 12 := 7
theorem centerFace_eq : indexed centerFace centerPos=center := by decide
theorem centerMate_eq : phaseNeighbor (fun i => indexed centerFace i) (stored centerFace) centerPos=anchor := by decide
set_option maxRecDepth 100000 in
theorem faces_cover : supportAfter S faces=Finset.univ := by decide
theorem root_supportP : rowRootSupport center anchor portP portQ=S := by decide
theorem root_supportQ : rowRootSupport center anchor portQ portP=S := by decide
theorem adj_anchor : H.Adj center anchor := by decide
theorem adj_portP : H.Adj center portP := by decide
theorem adj_portQ : H.Adj center portQ := by decide
theorem anchor_ne_portP : anchor≠portP := by decide
theorem anchor_ne_portQ : anchor≠portQ := by decide
theorem ports_ne : portP≠portQ := by decide

def expected16 : List (PartialState (Fin 36)) := [(Finset.univ,![some 15,some 14,none,none,none,none,none,none,none,none,some 17,some 16]),(Finset.univ,![some 15,some 14,none,none,some 32,some 33,none,none,none,none,some 17,some 16]),(Finset.univ,![some 15,some 14,some 1,some 12,none,none,none,none,none,none,some 17,some 16]),(Finset.univ,![some 15,some 14,none,none,none,none,none,none,some 13,some 3,some 17,some 16])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream16_exact_box : PLift (stream 16=expected16) := ⟨by decide +kernel⟩
theorem stream16_exact : stream 16=expected16 := stream16_exact_box.down
def input16 : List Char := OddContact.leafChars 136 0x36baa9a2798e3d04435d679f8218a328b08c04920718510080c3435d679f8218a328b08ca29aabb2d4503ce04920718510080c3435d679f82798e3d046db2baa18a328b08c04920718510080c3435d65544d208c04e9a7a29aabb2d4503d865a6dc74b28080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves16_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors24
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected16 input16=some []) := ⟨by decide +kernel⟩
theorem enumeration16_checked : checkEnumeration StageH4.successors24
    edges [] allow prune S (rootM 16) faces input16=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 16) faces=expected16 from stream16_exact]
  exact leaves16_checked.down

def expected24 : List (PartialState (Fin 36)) := [(Finset.univ,![some 15,some 14,none,none,none,none,none,none,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,some 32,some 33,none,none,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 32,some 33,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 30,some 31,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 21,some 20,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 4,some 5,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,none,none,some 27,some 26,some 25,some 24]),(Finset.univ,![some 15,some 14,some 1,some 12,none,none,none,none,none,none,some 25,some 24])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream24_exact_box : PLift (stream 24=expected24) := ⟨by decide +kernel⟩
theorem stream24_exact : stream 24=expected24 := stream24_exact_box.down
def input24 : List Char := OddContact.leafChars 272 0x3435d679f8218a328b75c6da66db2baa9a0c04920718510080c28b75c6ebaa9a2798e3d04435d65544d208c04920718510080c3434503ce04c0924d455679f8218a328b75c6da66db0510080c2a38a181f796569a2798e3d865a6dc74b08c04920718510080c3435d67a9a2798e3d866db1f8218a328b08c04920718510080c3435d679f829a2798e3d866db218a328b08c04920718510080c3435d679f82798e3d866db2baa18a328b08c04920718510080c28b0924d45565c34503d866db2baa9a2798e04920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves24_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors24
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected24 input24=some []) := ⟨by decide +kernel⟩
theorem enumeration24_checked : checkEnumeration StageH4.successors24
    edges [] allow prune S (rootM 24) faces input24=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 24) faces=expected24 from stream24_exact]
  exact leaves24_checked.down

end StageH4.Row24
end

section
namespace StageH4.Instance24
open SimpleGraph Function OddContact
open StageH4.Row24

def row : CertifiedRow 36 where
  edges := edges
  bounds := by decide
  center := center
  anchor := anchor
  portP := portP
  portQ := portQ
  adj_anchor := adj_anchor
  adj_portP := adj_portP
  adj_portQ := adj_portQ
  distinctAP := anchor_ne_portP
  distinctAQ := anchor_ne_portQ
  distinctPQ := ports_ne
  k := 5
  indexed := indexed
  copies := copies
  copies_indexed := copies_indexed
  links := links
  stored := stored
  shared := links_shared
  unique := phases_unique
  phase := phase
  phase_binding := phase_binding
  centerFace := centerFace
  centerPos := centerPos
  centerFace_eq := centerFace_eq
  centerMate_eq := centerMate_eq
  familyVertex := supportVertex
  family := family
  knownCount := 2
  known := known
  known_small := by decide
  known_at_center := known_at_center
  S := S
  root_supportP := root_supportP
  root_supportQ := root_supportQ
  faces_cover := faces_cover
  neighbors := neighbors
  neighbors_valid := neighbors_valid
  oracle := oracle
  oracle_valid := oracle_valid
  lengths := lengths
  lengths_valid := lengths_valid
  targets := StageH4.successors24
  inputP := input16
  inputQ := input24
  checkedP := enumeration16_checked
  checkedQ := enumeration24_checked

theorem next_copy {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (f : H.Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (StageH4.successors24)[index]?=some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  row.next_copy avoid hm hdeg hvt f

end StageH4.Instance24
end

section
namespace StageH4.Row25
open SimpleGraph Function OddContact DistinctSupportIncidence
open Fin.NatCast

def edges : List (ℕ × ℕ) := [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(12,31),(13,39),(14,15),(15,16),(15,24),(16,17),(16,32),(18,19),(19,20),(20,21),(21,22),(22,23),(24,25),(25,26),(26,27),(27,28),(28,29),(29,30),(30,31),(32,33),(33,34),(34,35),(35,36),(36,37),(37,38),(38,39)]
abbrev H := OddContact.natEdgeGraph 40 edges
def center : Fin 40 := 15
def anchor : Fin 40 := 14
def neighbors : Fin 40 → Finset (Fin 40) := ![{4,10,13},{9,12,14},{11,12,18},{13,17,23},{0,5},{4,6},{5,7},{6,8},{7,9},{1,8},{0,11},{2,10},{1,2,31},{0,3,39},{1,15},{14,16,24},{15,17,32},{3,16},{2,19},{18,20},{19,21},{20,22},{21,23},{3,22},{15,25},{24,26},{25,27},{26,28},{27,29},{28,30},{29,31},{12,30},{16,33},{32,34},{33,35},{34,36},{35,37},{36,38},{37,39},{13,38}]

def face0Labels : Fin 12 → Fin 40 := ![0,10,11,2,12,1,14,15,16,17,3,13]
def face0 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face0Labels (by decide) (by decide)

def face1Labels : Fin 12 → Fin 40 := ![1,12,31,30,29,28,27,26,25,24,15,14]
def face1 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face1Labels (by decide) (by decide)

def face2Labels : Fin 12 → Fin 40 := ![3,13,39,38,37,36,35,34,33,32,16,17]
def face2 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face2Labels (by decide) (by decide)

def face3Labels : Fin 12 → Fin 40 := ![0,4,5,6,7,8,9,1,12,2,11,10]
def face3 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face3Labels (by decide) (by decide)

def face4Labels : Fin 12 → Fin 40 := ![0,10,11,2,18,19,20,21,22,23,3,13]
def face4 : (cycleGraph 12).Copy H :=
  ThetaFiveMissing.copyOfNext (n := 10) H face4Labels (by decide) (by decide)

def indexed : Fin 5 → (cycleGraph 12).Copy H := ![face0,face1,face2,face3,face4]
def copies : List ((cycleGraph 12).Copy H) := [face0,face1,face2,face3,face4]
def faces : List (Fin 12 → Fin 40) := faceFunctions copies
def links : List (PhaseConstraint 5) := [(0,4,1,1),(2,0,4,10),(0,0,3,0)]
def stored : Fin 5 → Fin 2 := ![0,0,0,1,0]
set_option maxRecDepth 100000 in
theorem links_shared : ∀ c∈links, SharedPhaseConstraint (fun a i => indexed a i) c := by
  intro c hc
  simp only [links,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  all_goals unfold SharedPhaseConstraint; decide
set_option maxRecDepth 100000 in
theorem phases_unique : ∀ sigma : Fin 5 → Fin 2,
    phaseConstraintsBool (fun a i => indexed a i) links sigma=true → sigma=stored := by
  intro sigma hs
  apply OddContact.RowPhaseCertificatesFast.R_incidence2_9.unique sigma
  change phaseConstraintsBool (fun a i => (indexed a i).val) links sigma=true
  rw [phaseConstraintsBool_map Fin.val Fin.val_injective]
  exact hs

def phase (A : Fin 12 → Fin 40) : Fin 2 := if A=face0Labels then 0 else (if A=face1Labels then 0 else (if A=face2Labels then 0 else (if A=face3Labels then 1 else (if A=face4Labels then 0 else (0)))))

set_option maxRecDepth 100000 in
theorem phase_binding : ∀ a, phase (fun i => indexed a i)=stored a := by decide
theorem copies_indexed : ∀ A∈copies, ∃ a : Fin 5, A=indexed a := by
  intro A hA
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

private theorem family_ne01 : Set.range face0≠Set.range face3 := by
  intro h
  have hy : (14 : Fin 40)∈Set.range face0 := by decide
  have hn : (14 : Fin 40)∉Set.range face3 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne02 : Set.range face0≠Set.range face4 := by
  intro h
  have hy : (12 : Fin 40)∈Set.range face0 := by decide
  have hn : (12 : Fin 40)∉Set.range face4 := by decide
  rw [h] at hy
  exact hn hy

private theorem family_ne12 : Set.range face3≠Set.range face4 := by
  intro h
  have hy : (4 : Fin 40)∈Set.range face3 := by decide
  have hn : (4 : Fin 40)∉Set.range face4 := by decide
  rw [h] at hy
  exact hn hy

def supportVertex : Fin 40 := 0
def family : SupportFamily H supportVertex 3 :=
  familyOfTriple face0 face3 face4 (by decide) (by decide) (by decide) family_ne01 family_ne02 family_ne12
def known : Fin 2 → (cycleGraph 12).Copy H := ![face0,face1]
theorem known_at_center : ∀ A∈copies, center∈Set.range A →
    ∃ j : Fin 2, Set.range A=Set.range (known j) := by
  intro A hA hm
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact False.elim ((by decide : center∉Set.range face2) hm)
  · exact False.elim ((by decide : center∉Set.range face3) hm)
  · exact False.elim ((by decide : center∉Set.range face4) hm)

def codes : Fin 40 → ℕ := ![364587489557444086559963156946592014508146632411146349948623783594336896,336542512020856078985968385096403805985759329370173436918569788732129356,308497106574725907662499659528685892943888340874394615537179338931446539,364587489661920466754865573063375946308907721849052436446915690574435405,91501706696720384,112180766017675195529098254015423397830316437935550322018021589853946244,140225957522094193684443782175103472386019123997556983834243021948604869,168271149078751033208606302995600764124175995388329208599606034393760262,196316343874178946733292950809395148837649716502050818901386360925229639,28045191504418798882274563503855849457579109474216174084554981579690049,1096001889284879624770948066566096767673028592306508313280,280451914835235029162909947148651588353286018569782914596467020034220170,56090276024925241024738611983473795098781169757665640785990710320177218,1093762467732044539029858750549366828052277050384423060093969056259637248,420677872566280588322704843166368282050373468580277584268460626085154881,448723064070700582847122883596937421969057272519794998738546935512228752,476769860333848074715647395879489005904782650759938214297886183221687249,84135596244364201269735231347193742025741459116259696315399081969857539,56090383008837597764549127013729360317524236553407476011675905818108034,504813447079538379880942143070113250380038303217899563919597359351276690,588949021592794577254694868925148612139622314571552041299737000759604435,616994213097213376136969618015805917369227484362364020041141418395780374,645039404601632175019255873532754884461689758103896272939886032191313239,84135574513256396646823690518641619084177321586531343435093583158063299,420677872566281983477371712986900189230206241830242361493780219861726159,673084596106051176288231256442741559108581598912156229903174168343578136,701129787610470171329934958009271252547187914837359892823036136637437529,729174979114888970212203584162725447912305225387379971763892719498938010,757220170619307769094098157240875432752334837274321643841124769278580573,841355531164733474044858058388100288303248180173355446504337571318982558,869400936636982763769365275663369836313595321978685114334873746367444959,336542298053027478124648033273703272027442142720700141028492353960198924,448839462570589080622509182627448551263954206983802320273412734601724944,898322540375500163710250626645937330572992852055653713550535369072707616,981581702628130729672794645070452499649636941016247181281303372960766049,1009626892461333962525719322010667773072406943867976854475240071016097956,1037671977007956535529601145442234716467225645483024533391182140120914149,1065710323213417077467051142491901740755526042119491974630300947884697894,1093317415584494678453422533438807132903970408940992529778939413076539879,1093324262544873831442782022147744907595644484146850422587442454276133709]
def oracle : Fin 40 → Fin 40 → Option (List (Fin 40)) := packedTraceOracle (by decide) codes
def distance : Fin 40 → Fin 40 → ℕ := ![![0,5,3,2,1,2,3,4,5,6,1,2,4,1,6,5,4,3,4,5,6,5,4,3,6,7,8,9,8,7,6,5,5,6,7,6,5,4,3,2],![5,0,2,5,6,5,4,3,2,1,4,3,1,6,1,2,3,4,3,4,5,6,7,6,3,4,5,6,5,4,3,2,4,5,6,7,8,9,8,7],![3,2,0,5,4,5,6,5,4,3,2,1,1,4,3,4,5,6,1,2,3,4,5,6,5,6,7,6,5,4,3,2,6,7,8,9,8,7,6,5],![2,5,5,0,3,4,5,6,7,6,3,4,6,1,4,3,2,1,6,5,4,3,2,1,4,5,6,7,8,9,8,7,3,4,5,6,5,4,3,2],![1,6,4,3,0,1,2,3,4,5,2,3,5,2,7,6,5,4,5,6,7,6,5,4,7,8,9,10,9,8,7,6,6,7,8,7,6,5,4,3],![2,5,5,4,1,0,1,2,3,4,3,4,6,3,6,7,6,5,6,7,8,7,6,5,8,9,10,11,10,9,8,7,7,8,9,8,7,6,5,4],![3,4,6,5,2,1,0,1,2,3,4,5,5,4,5,6,7,6,7,8,9,8,7,6,7,8,9,10,9,8,7,6,8,9,10,9,8,7,6,5],![4,3,5,6,3,2,1,0,1,2,5,6,4,5,4,5,6,7,6,7,8,9,8,7,6,7,8,9,8,7,6,5,7,8,9,10,9,8,7,6],![5,2,4,7,4,3,2,1,0,1,6,5,3,6,3,4,5,6,5,6,7,8,9,8,5,6,7,8,7,6,5,4,6,7,8,9,10,9,8,7],![6,1,3,6,5,4,3,2,1,0,5,4,2,7,2,3,4,5,4,5,6,7,8,7,4,5,6,7,6,5,4,3,5,6,7,8,9,10,9,8],![1,4,2,3,2,3,4,5,6,5,0,1,3,2,5,6,5,4,3,4,5,6,5,4,7,8,9,8,7,6,5,4,6,7,8,7,6,5,4,3],![2,3,1,4,3,4,5,6,5,4,1,0,2,3,4,5,6,5,2,3,4,5,6,5,6,7,8,7,6,5,4,3,7,8,9,8,7,6,5,4],![4,1,1,6,5,6,5,4,3,2,3,2,0,5,2,3,4,5,2,3,4,5,6,7,4,5,6,5,4,3,2,1,5,6,7,8,9,8,7,6],![1,6,4,1,2,3,4,5,6,7,2,3,5,0,5,4,3,2,5,6,5,4,3,2,5,6,7,8,9,8,7,6,4,5,6,5,4,3,2,1],![6,1,3,4,7,6,5,4,3,2,5,4,2,5,0,1,2,3,4,5,6,7,6,5,2,3,4,5,6,5,4,3,3,4,5,6,7,8,7,6],![5,2,4,3,6,7,6,5,4,3,6,5,3,4,1,0,1,2,5,6,7,6,5,4,1,2,3,4,5,6,5,4,2,3,4,5,6,7,6,5],![4,3,5,2,5,6,7,6,5,4,5,6,4,3,2,1,0,1,6,7,6,5,4,3,2,3,4,5,6,7,6,5,1,2,3,4,5,6,5,4],![3,4,6,1,4,5,6,7,6,5,4,5,5,2,3,2,1,0,7,6,5,4,3,2,3,4,5,6,7,8,7,6,2,3,4,5,6,5,4,3],![4,3,1,6,5,6,7,6,5,4,3,2,2,5,4,5,6,7,0,1,2,3,4,5,6,7,8,7,6,5,4,3,7,8,9,10,9,8,7,6],![5,4,2,5,6,7,8,7,6,5,4,3,3,6,5,6,7,6,1,0,1,2,3,4,7,8,9,8,7,6,5,4,8,9,10,11,10,9,8,7],![6,5,3,4,7,8,9,8,7,6,5,4,4,5,6,7,6,5,2,1,0,1,2,3,8,9,10,9,8,7,6,5,7,8,9,10,9,8,7,6],![5,6,4,3,6,7,8,9,8,7,6,5,5,4,7,6,5,4,3,2,1,0,1,2,7,8,9,10,9,8,7,6,6,7,8,9,8,7,6,5],![4,7,5,2,5,6,7,8,9,8,5,6,6,3,6,5,4,3,4,3,2,1,0,1,6,7,8,9,10,9,8,7,5,6,7,8,7,6,5,4],![3,6,6,1,4,5,6,7,8,7,4,5,7,2,5,4,3,2,5,4,3,2,1,0,5,6,7,8,9,10,9,8,4,5,6,7,6,5,4,3],![6,3,5,4,7,8,7,6,5,4,7,6,4,5,2,1,2,3,6,7,8,7,6,5,0,1,2,3,4,5,6,5,3,4,5,6,7,8,7,6],![7,4,6,5,8,9,8,7,6,5,8,7,5,6,3,2,3,4,7,8,9,8,7,6,1,0,1,2,3,4,5,6,4,5,6,7,8,9,8,7],![8,5,7,6,9,10,9,8,7,6,9,8,6,7,4,3,4,5,8,9,10,9,8,7,2,1,0,1,2,3,4,5,5,6,7,8,9,10,9,8],![9,6,6,7,10,11,10,9,8,7,8,7,5,8,5,4,5,6,7,8,9,10,9,8,3,2,1,0,1,2,3,4,6,7,8,9,10,11,10,9],![8,5,5,8,9,10,9,8,7,6,7,6,4,9,6,5,6,7,6,7,8,9,10,9,4,3,2,1,0,1,2,3,7,8,9,10,11,12,11,10],![7,4,4,9,8,9,8,7,6,5,6,5,3,8,5,6,7,8,5,6,7,8,9,10,5,4,3,2,1,0,1,2,8,9,10,11,12,11,10,9],![6,3,3,8,7,8,7,6,5,4,5,4,2,7,4,5,6,7,4,5,6,7,8,9,6,5,4,3,2,1,0,1,7,8,9,10,11,10,9,8],![5,2,2,7,6,7,6,5,4,3,4,3,1,6,3,4,5,6,3,4,5,6,7,8,5,6,5,4,3,2,1,0,6,7,8,9,10,9,8,7],![5,4,6,3,6,7,8,7,6,5,6,7,5,4,3,2,1,2,7,8,7,6,5,4,3,4,5,6,7,8,7,6,0,1,2,3,4,5,6,5],![6,5,7,4,7,8,9,8,7,6,7,8,6,5,4,3,2,3,8,9,8,7,6,5,4,5,6,7,8,9,8,7,1,0,1,2,3,4,5,6],![7,6,8,5,8,9,10,9,8,7,8,9,7,6,5,4,3,4,9,10,9,8,7,6,5,6,7,8,9,10,9,8,2,1,0,1,2,3,4,5],![6,7,9,6,7,8,9,10,9,8,7,8,8,5,6,5,4,5,10,11,10,9,8,7,6,7,8,9,10,11,10,9,3,2,1,0,1,2,3,4],![5,8,8,5,6,7,8,9,10,9,6,7,9,4,7,6,5,6,9,10,9,8,7,6,7,8,9,10,11,12,11,10,4,3,2,1,0,1,2,3],![4,9,7,4,5,6,7,8,9,10,5,6,8,3,8,7,6,5,8,9,8,7,6,5,8,9,10,11,12,11,10,9,5,4,3,2,1,0,1,2],![3,8,6,3,4,5,6,7,8,9,4,5,7,2,7,6,5,4,7,8,7,6,5,4,7,8,9,10,11,10,9,8,6,5,4,3,2,1,0,1],![2,7,5,2,3,4,5,6,7,8,3,4,6,1,6,5,4,3,6,7,6,5,4,3,6,7,8,9,10,9,8,7,5,6,5,4,3,2,1,0]]
def lengths (u v : Fin 40) : Option ℕ := some (distance u v)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def neighbors_valid_box : PLift (∀ u v, v∈neighbors u → H.Adj u v) := ⟨by decide +kernel⟩
theorem neighbors_valid : ∀ u v, v∈neighbors u → H.Adj u v := neighbors_valid_box.down

def next (u v : Fin 40) : Fin 40 :=
  ⟨packedCell codes u v % 40, Nat.mod_lt _ (by decide)⟩

def RowGood (u : Fin 40) : Prop :=
  (∀ v : Fin 40, distance u v=0 ↔ u=v) ∧
  (∀ v : Fin 40, distance u v≤40) ∧
  (∀ v : Fin 40, u≠v → H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v)

instance (u : Fin 40) : Decidable (RowGood u) := by
  unfold RowGood
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b00 : PLift (RowGood 0) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b01 : PLift (RowGood 1) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b02 : PLift (RowGood 2) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b03 : PLift (RowGood 3) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b04 : PLift (RowGood 4) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b05 : PLift (RowGood 5) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b06 : PLift (RowGood 6) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b07 : PLift (RowGood 7) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b08 : PLift (RowGood 8) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b09 : PLift (RowGood 9) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b10 : PLift (RowGood 10) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b11 : PLift (RowGood 11) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b12 : PLift (RowGood 12) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b13 : PLift (RowGood 13) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b14 : PLift (RowGood 14) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b15 : PLift (RowGood 15) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b16 : PLift (RowGood 16) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b17 : PLift (RowGood 17) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b18 : PLift (RowGood 18) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b19 : PLift (RowGood 19) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b20 : PLift (RowGood 20) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b21 : PLift (RowGood 21) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b22 : PLift (RowGood 22) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b23 : PLift (RowGood 23) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b24 : PLift (RowGood 24) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b25 : PLift (RowGood 25) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b26 : PLift (RowGood 26) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b27 : PLift (RowGood 27) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b28 : PLift (RowGood 28) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b29 : PLift (RowGood 29) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b30 : PLift (RowGood 30) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b31 : PLift (RowGood 31) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b32 : PLift (RowGood 32) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b33 : PLift (RowGood 33) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b34 : PLift (RowGood 34) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b35 : PLift (RowGood 35) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b36 : PLift (RowGood 36) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b37 : PLift (RowGood 37) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b38 : PLift (RowGood 38) := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def b39 : PLift (RowGood 39) := ⟨by decide +kernel⟩
theorem all_rows : ∀ u : Fin 40, RowGood u := by
  intro u
  fin_cases u
  · exact b00.down
  · exact b01.down
  · exact b02.down
  · exact b03.down
  · exact b04.down
  · exact b05.down
  · exact b06.down
  · exact b07.down
  · exact b08.down
  · exact b09.down
  · exact b10.down
  · exact b11.down
  · exact b12.down
  · exact b13.down
  · exact b14.down
  · exact b15.down
  · exact b16.down
  · exact b17.down
  · exact b18.down
  · exact b19.down
  · exact b20.down
  · exact b21.down
  · exact b22.down
  · exact b23.down
  · exact b24.down
  · exact b25.down
  · exact b26.down
  · exact b27.down
  · exact b28.down
  · exact b29.down
  · exact b30.down
  · exact b31.down
  · exact b32.down
  · exact b33.down
  · exact b34.down
  · exact b35.down
  · exact b36.down
  · exact b37.down
  · exact b38.down
  · exact b39.down
theorem distance_zero (u v : Fin 40) : distance u v=0 ↔ u=v := (all_rows u).1 v
theorem distance_bound (u v : Fin 40) : distance u v≤40 := (all_rows u).2.1 v
theorem local_step (u v : Fin 40) (h : u≠v) : H.Adj u (next u v) ∧ distance (next u v) v+1=distance u v := (all_rows u).2.2 v h

theorem oracle_facts (u v : Fin 40) : ∃ p,
    oracle u v=some p ∧ OldPathValid H u v p ∧ p.length-1=distance u v := by
  obtain ⟨p,hp,hvalid,hlen,_⟩ := traceOldPath_of_decreasing H v next
    (fun x => distance x v) (fun x => distance_zero x v)
    (fun x hx => (local_step x v hx).1) (fun x hx => (local_step x v hx).2)
    40 u (distance_bound u v)
  refine ⟨p,?_,hvalid,hlen⟩
  dsimp only [oracle,packedTraceOracle,packedHop,next]
  dsimp only [next] at hp
  exact hp

theorem oracle_valid : OracleValid H oracle := by
  intro u v
  obtain ⟨p,hp,hvalid,_⟩ := oracle_facts u v
  simpa only [hp,OracleEntryValid] using hvalid

theorem lengths_valid : LengthSummaryValid oracle lengths := by
  intro u v d hd
  obtain ⟨p,hp,_,hlen⟩ := oracle_facts u v
  refine ⟨p,hp,?_⟩
  change some (distance u v)=some d at hd
  exact hlen.trans (Option.some.inj hd)

def S : Finset (Fin 40) := {14, 15, 16, 24}
def rootM (other : Fin 40) : Fin 12 → Option (Fin 40) :=
  rowRootAssignment center anchor other
def allow (A : Fin 12 → Fin 40) (p : OverlapPattern) : Bool := patternMatePhase (phase A) p
def prune (state : PartialState (Fin 40)) : Bool := allNecessaryPrune neighbors anchor lengths state
def stream (other : Fin 40) : List (PartialState (Fin 40)) :=
  enumerateFilteredStates allow prune S (rootM other) faces

def portP : Fin 40 := 16
def portQ : Fin 40 := 24
def centerFace : Fin 5 := 0
def centerPos : Fin 12 := 7
theorem centerFace_eq : indexed centerFace centerPos=center := by decide
theorem centerMate_eq : phaseNeighbor (fun i => indexed centerFace i) (stored centerFace) centerPos=anchor := by decide
set_option maxRecDepth 100000 in
theorem faces_cover : supportAfter S faces=Finset.univ := by decide
theorem root_supportP : rowRootSupport center anchor portP portQ=S := by decide
theorem root_supportQ : rowRootSupport center anchor portQ portP=S := by decide
theorem adj_anchor : H.Adj center anchor := by decide
theorem adj_portP : H.Adj center portP := by decide
theorem adj_portQ : H.Adj center portQ := by decide
theorem anchor_ne_portP : anchor≠portP := by decide
theorem anchor_ne_portQ : anchor≠portQ := by decide
theorem ports_ne : portP≠portQ := by decide

def expected16 : List (PartialState (Fin 40)) := [(Finset.univ,![some 15,some 14,none,none,none,none,none,none,none,none,some 17,some 16]),(Finset.univ,![some 15,some 14,some 1,some 12,none,none,none,none,none,none,some 17,some 16]),(Finset.univ,![some 15,some 14,some 1,some 12,some 31,some 30,none,none,none,none,some 17,some 16]),(Finset.univ,![some 15,some 14,none,none,none,none,none,none,some 13,some 3,some 17,some 16]),(Finset.univ,![some 15,some 14,none,none,none,none,some 38,some 39,some 13,some 3,some 17,some 16])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream16_exact_box : PLift (stream 16=expected16) := ⟨by decide +kernel⟩
theorem stream16_exact : stream 16=expected16 := stream16_exact_box.down
def input16 : List Char := OddContact.leafChars 114 0x28b0924d45565c34508218a39259adb2ba8e04920718510080cbe70c034d28b08c7debafc314433679a59238a18103ce04920718510080cb1f08130d28b08c7de75c6da6583d0471c2fbadb2ba8e04920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves16_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors25
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected16 input16=some []) := ⟨by decide +kernel⟩
theorem enumeration16_checked : checkEnumeration StageH4.successors25
    edges [] allow prune S (rootM 16) faces input16=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 16) faces=expected16 from stream16_exact]
  exact leaves16_checked.down

def expected24 : List (PartialState (Fin 40)) := [(Finset.univ,![some 15,some 14,none,none,none,none,none,none,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 21,some 20,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 4,some 5,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 36,some 37,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,none,none,some 27,some 26,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 4,some 5,some 27,some 26,some 25,some 24]),(Finset.univ,![some 15,some 14,none,none,none,none,some 36,some 37,some 27,some 26,some 25,some 24]),(Finset.univ,![some 15,some 14,some 1,some 12,none,none,none,none,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,some 1,some 12,none,none,some 36,some 37,none,none,some 25,some 24]),(Finset.univ,![some 15,some 14,some 1,some 12,some 2,some 11,none,none,none,none,some 25,some 24])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def stream24_exact_box : PLift (stream 24=expected24) := ⟨by decide +kernel⟩
theorem stream24_exact : stream 24=expected24 := stream24_exact_box.down
def input24 : List Char := OddContact.leafChars 252 0x3679a59238a18104435d65544d208c04e3d8671c2fb8b28080cb1f08130db1f08130d3434508218a392db2ba8e3d865a6dc75e7cc04920718510080c3434503ce04c7de75c6c510040c3679a59238a18103ceaabb2dbaf6dc75e7cc04920718510080c3434508218a392db2ba8e3d865a6dc75e7cc04920718510080c28b08c7de75c6da671c0510040c3434503d865a6dc75e7cc0924d456db2ba8e04920718510080c28b0924d45565c34503d8671c2fbadb2ba8e04920718510080c
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def leaves24_checked : PLift (foldStates (fun state => checkLeaf StageH4.successors25
    (extensionEdges edges (cycleLabel state.2)) [] (cycleLabel state.2)) expected24 input24=some []) := ⟨by decide +kernel⟩
theorem enumeration24_checked : checkEnumeration StageH4.successors25
    edges [] allow prune S (rootM 24) faces input24=some [] := by
  rw [checkEnumeration,←foldFilteredEnumeration_eq,show enumerateFilteredStates allow prune S (rootM 24) faces=expected24 from stream24_exact]
  exact leaves24_checked.down

end StageH4.Row25
end

section
namespace StageH4.Instance25
open SimpleGraph Function OddContact
open StageH4.Row25

def row : CertifiedRow 40 where
  edges := edges
  bounds := by decide
  center := center
  anchor := anchor
  portP := portP
  portQ := portQ
  adj_anchor := adj_anchor
  adj_portP := adj_portP
  adj_portQ := adj_portQ
  distinctAP := anchor_ne_portP
  distinctAQ := anchor_ne_portQ
  distinctPQ := ports_ne
  k := 5
  indexed := indexed
  copies := copies
  copies_indexed := copies_indexed
  links := links
  stored := stored
  shared := links_shared
  unique := phases_unique
  phase := phase
  phase_binding := phase_binding
  centerFace := centerFace
  centerPos := centerPos
  centerFace_eq := centerFace_eq
  centerMate_eq := centerMate_eq
  familyVertex := supportVertex
  family := family
  knownCount := 2
  known := known
  known_small := by decide
  known_at_center := known_at_center
  S := S
  root_supportP := root_supportP
  root_supportQ := root_supportQ
  faces_cover := faces_cover
  neighbors := neighbors
  neighbors_valid := neighbors_valid
  oracle := oracle
  oracle_valid := oracle_valid
  lengths := lengths
  lengths_valid := lengths_valid
  targets := StageH4.successors25
  inputP := input16
  inputQ := input24
  checkedP := enumeration16_checked
  checkedQ := enumeration24_checked

theorem next_copy {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (avoid : AvoidsBadWitnesses G) (hm : ThetaThreeMatching.HasMate G)
    (hdeg : ∀ v, G.degree v=3) (hvt : ∀ x y, ∃ g : G ≃g G, g x=y)
    (f : H.Copy G) :
    ∃ (index : ℕ) (target : NextTarget), (StageH4.successors25)[index]?=some target ∧
      (OddContact.natEdgeGraph target.vertexCount target.edges) ⊑ G :=
  row.next_copy avoid hm hdeg hvt f

end StageH4.Instance25
end

section
namespace StageH4
open SimpleGraph OddContact OldOrFresh MissingSeedClosure

theorem no_copy_25 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target25 :=
  close_from_next_suffix target25 successors25
    (fun f => Instance25.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    closedList_nil

theorem no_copy_24 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target24 :=
  close_from_next_suffix target24 successors24
    (fun f => Instance24.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    closedList_nil

theorem no_copy_23 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target23 :=
  close_from_next_suffix target23 successors23
    (fun f => Instance23.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    closedList_nil

theorem no_copy_22 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target22 :=
  close_from_next_suffix target22 successors22
    (fun f => Instance22.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    closedList_nil

theorem no_copy_15 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target15 :=
  close_from_next_suffix target15 successors15
    (fun f => Instance15.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    (closedList_cons (no_copy_25 ctx) closedList_nil)

theorem no_copy_14 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target14 :=
  close_from_next_suffix target14 successors14
    (fun f => Instance14.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    (closedList_cons (no_copy_24 ctx) closedList_nil)

theorem no_copy_13 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target13 :=
  close_from_next_suffix target13 successors13
    (fun f => Instance13.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    closedList_nil

theorem no_copy_12 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target12 :=
  close_from_next_suffix target12 successors12
    (fun f => Instance12.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    closedList_nil

theorem no_copy_11 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target11 :=
  close_from_next_suffix target11 successors11
    (fun f => Instance11.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    (closedList_cons (no_copy_22 ctx) (closedList_cons (no_copy_23 ctx) closedList_nil))

theorem no_copy_2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ctx : Context G) : NoTargetCopy G target2 :=
  close_from_next_suffix target2 successors02
    (fun f => Instance02.next_copy ctx.avoid ctx.matching ctx.degree ctx.transitive f)
    (closedList_cons (no_copy_11 ctx) (closedList_cons (no_copy_12 ctx) (closedList_cons (no_copy_13 ctx) (closedList_cons (no_copy_14 ctx) (closedList_cons (no_copy_15 ctx) closedList_nil)))))

end StageH4
end

section
namespace StageH4
open SimpleGraph
theorem raw_solution :
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v=3) →
    (∀ x y, ∃ g : G ≃g G, g x=y) →
    G.IsBipartite →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) → (¬ cycleGraph 10 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    (∃ v : V, ∃ c d e : (cycleGraph 12).Copy G,
      v ∈ Set.range c ∧ v ∈ Set.range d ∧ v ∈ Set.range e ∧
      Set.range c ≠ Set.range d ∧ Set.range c ≠ Set.range e ∧ Set.range d ≠ Set.range e) →
    (¬(∀ u v w, G.Adj u v → G.Adj v w → u ≠ w →
      ∃ c : (cycleGraph 12).Copy G, c 0=u ∧ c 1=v ∧ c 2=w)) →
    (¬ cycleGraph 32 ⊑ G) →
    ¬ Nonempty ((SimpleGraph.fromRel (fun (u v : Fin 24) => (u.val,v.val) ∈ [(0,4),(0,10),(0,13),(1,9),(1,12),(1,14),(2,11),(2,12),(2,18),(3,13),(3,17),(3,23),(4,5),(5,6),(6,7),(7,8),(8,9),(10,11),(14,15),(15,16),(16,17),(18,19),(19,20),(20,21),(21,22),(22,23)])).Copy G) := by
  intro V G _ _ hdeg hvt hbip h4 h6 h8 h10 h16 htriple hmissing h32
  exact no_copy_2 (MissingSeedClosure.context_of_counterexample
    G hdeg hvt hbip h4 h6 h8 h10 h16 h32 htriple hmissing)

end StageH4
end

end R10Seed2Certificate

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1.H4 :=
  R10Seed2Certificate.StageH4.raw_solution
