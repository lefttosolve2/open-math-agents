import OMAReductions.R_opg_m_n_cycle_covers_R1_H1_R1
import Mathlib

/-!
A binary cycle has even intersection with every cut. On a cut supported by
A, the four membership classes in B and C have a common parity. Thus a cut
violating the prescribed parity must contain an odd number of edges in each
class. It suffices to construct an initial covering triple and decrease the
number of violating cuts whenever one occurs. A covering pair already gives
an initial triple with no violating cuts, by taking the third cycle empty.
-/

namespace OMA.R_opg_m_n_cycle_covers_R1_H1_R1_H1_R1

open Finset SimpleGraph OMA.S_opg_m_n_cycle_covers
open scoped Classical

private noncomputable def across {V : Type} [Fintype V] [DecidableEq V]
    (U : Finset V) (p : Sym2 V → Prop) : ℕ :=
  ∑ u ∈ U, ((univ \ U).filter fun v => p s(u,v)).card

private lemma across_congr {V : Type} [Fintype V] [DecidableEq V] (U : Finset V)
    {p q : Sym2 V → Prop} (h : ∀ u ∈ U, ∀ v ∉ U, p s(u,v) ↔ q s(u,v)) : across U p = across U q := by
  apply sum_congr rfl
  intro u hu
  congr 1
  exact filter_congr fun v hv => h u hu v (mem_sdiff.mp hv).2

private lemma across_split {V : Type} [Fintype V] [DecidableEq V] (U : Finset V)
    (p q : Sym2 V → Prop) : across U (fun e => p e ∧ q e) +
      across U (fun e => p e ∧ ¬ q e) = across U p := by
  unfold across
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  have h := card_filter_add_card_filter_not
    (s := (univ \ U).filter fun v => p s(u,v)) (fun v => q s(u,v))
  simpa only [filter_filter, and_comm] using h

private lemma across_even {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) {C : Finset (Sym2 V)} (hC : IsBinaryCycle G C) :
    Even (across U (· ∈ C)) := by
  let J := (SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce (U : Set V)
  have hdegree (u : (U : Set V)) : J.degree u = (U.filter fun v => s(u.val,v) ∈ C).card := by
    rw [← J.card_neighborFinset_eq_degree]
    refine card_bij (fun v _ => v.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro v hv
      have ha := (J.mem_neighborFinset u v).mp hv
      change s(u.val,v.val) ∈ C ∧ u.val ≠ v.val at ha
      exact mem_filter.mpr ⟨v.property,ha.1⟩
    · intro v hv
      obtain ⟨hvU,hvC⟩ := mem_filter.mp hv
      refine ⟨⟨v,hvU⟩,(J.mem_neighborFinset u ⟨v,hvU⟩).mpr ?_,rfl⟩
      change s(u.val,v) ∈ C ∧ u.val ≠ v
      exact ⟨hvC,(G.mem_edgeSet.mp (hC.1 _ hvC)).ne⟩
  have hInside : Even (∑ u ∈ U, (U.filter fun v => s(u,v) ∈ C).card) := by
    have h := J.sum_degrees_eq_twice_card_edges
    simp_rw [hdegree] at h
    change (∑ u ∈ U.attach, (U.filter fun v => s(u.val,v) ∈ C).card) = 2 * J.edgeFinset.card at h
    have he := (sum_attach U (fun u => (U.filter fun v => s(u,v) ∈ C).card)).symm.trans h
    exact ⟨J.edgeFinset.card, by omega⟩
  have hTotal : Even (∑ u ∈ U, (univ.filter fun v => s(u,v) ∈ C).card) :=
    Finset.even_sum (fun u => (univ.filter fun v => s(u,v) ∈ C).card) (fun u _ => hC.2 u)
  have hsplit : (∑ u ∈ U, (U.filter fun v => s(u,v) ∈ C).card) + across U (· ∈ C) =
      ∑ u ∈ U, (univ.filter fun v => s(u,v) ∈ C).card := by
    unfold across
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    have h := card_filter_add_card_filter_not (s := univ.filter fun v => s(u,v) ∈ C) (· ∈ U)
    have heq : (univ.filter fun v => s(u,v) ∈ C).filter (· ∈ U) = U.filter (fun v => s(u,v) ∈ C) := by
      ext v
      simp [and_comm]
    have hneq : (univ.filter fun v => s(u,v) ∈ C).filter (· ∉ U) =
        (univ \ U).filter (fun v => s(u,v) ∈ C) := by
      ext v
      simp [and_comm]
    rw [heq,hneq] at h
    convert h using 2
    congr 1
    ext v
    simp
  rw [← hsplit, Nat.even_add, iff_true_intro hInside, true_iff] at hTotal
  exact hTotal

private structure Cover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) where
  A : Finset (Sym2 V)
  B : Finset (Sym2 V)
  C : Finset (Sym2 V)
  evenA : IsBinaryCycle G A
  evenB : IsBinaryCycle G B
  evenC : IsBinaryCycle G C
  covers : ∀ e ∈ G.edgeSet, e ∈ A ∨ e ∈ B ∨ e ∈ C

private def Supported {V : Type} (G : SimpleGraph V) (U : Finset V) (A : Finset (Sym2 V)) : Prop :=
  ∀ u ∈ U, ∀ v ∉ U, G.Adj u v → s(u,v) ∈ A

private noncomputable def count {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : Cover G) (U : Finset V) (b c : Bool) : ℕ :=
  across U fun e => e ∈ T.A ∧ (e ∈ T.B ↔ b = true) ∧ (e ∈ T.C ↔ c = true)

private def Bad {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : Cover G) (U : Finset V) : Prop := Supported G U T.A ∧ Odd (count T U true true)

private noncomputable def badCount {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : Cover G) : ℕ := (univ.filter (Bad T)).card

private lemma odd_patterns {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : Cover G} {U : Finset V} (h : Bad T U) :
    (∀ b c, Odd (count T U b c)) ∧ 4 ≤ across U (· ∈ T.A) := by
  have hA := across_even G U T.evenA
  have hB := across_even G U T.evenB
  have hC := across_even G U T.evenC
  have supB : across U (· ∈ T.B) = across U (fun e => e ∈ T.A ∧ e ∈ T.B) :=
    across_congr U (fun u hu v hv => ⟨fun he => ⟨h.1 u hu v hv (G.mem_edgeSet.mp (T.evenB.1 _ he)),he⟩, And.right⟩)
  have supC : across U (· ∈ T.C) = across U (fun e => e ∈ T.A ∧ e ∈ T.C) :=
    across_congr U (fun u hu v hv => ⟨fun he => ⟨h.1 u hu v hv (G.mem_edgeSet.mp (T.evenC.1 _ he)),he⟩, And.right⟩)
  have hBy : count T U true true + count T U true false = across U (· ∈ T.B) := by
    rw [supB]
    simpa [count, and_assoc] using across_split U (fun e => e ∈ T.A ∧ e ∈ T.B) (· ∈ T.C)
  have hCy : count T U true true + count T U false true = across U (· ∈ T.C) := by
    rw [supC]
    unfold count
    rw [← across_split U (fun e => e ∈ T.A ∧ e ∈ T.C) (· ∈ T.B)]
    congr 1 <;> apply across_congr U <;> intro u hu v hv <;> simp <;> tauto
  have hAall : count T U true true + count T U true false +
      (count T U false true + count T U false false) = across U (· ∈ T.A) := by
    have hb : count T U true true + count T U true false = across U (fun e => e ∈ T.A ∧ e ∈ T.B) := hBy.trans supB
    have hn : count T U false true + count T U false false = across U (fun e => e ∈ T.A ∧ e ∉ T.B) := by
      simpa [count, and_assoc] using across_split U (fun e => e ∈ T.A ∧ e ∉ T.B) (· ∈ T.C)
    rw [hb,hn,across_split]
  have h11 := h.2
  simp only [Nat.even_iff,Nat.odd_iff] at hA hB hC h11 ⊢
  refine ⟨?_, by omega⟩
  intro b c
  cases b <;> cases c <;> omega

private def HasPair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ A B, IsBinaryCycle G A ∧ IsBinaryCycle G B ∧ (∀ e ∈ G.edgeSet, e ∈ A ∨ e ∈ B)

private def Relevant {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) ∧ 3 ≤ G.maxDegree ∧ (∃ v, Odd (G.degree v)) ∧ G.Connected

/-- Construct a covering triple when no two binary cycles already cover all edges. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Relevant G → ¬ HasPair G → Nonempty (Cover G)

/-- Replace a triple with a four-pattern obstruction by one with fewer violating cuts. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Relevant G → ¬ HasPair G → ∀ (T : Cover G) (U : Finset V),
      Supported G U T.A → (∀ b c, Odd (count T U b c)) → 4 ≤ across U (· ∈ T.A) →
      ∃ T' : Cover G, badCount T' < badCount T

theorem main : H1 → H2 → OMA.R_opg_m_n_cycle_covers_R1_H1_R1.H1 := by
  intro h1 h2 V _ _ G _ hbr hdeg hodd hconn
  have pack (T : Cover G) (hT : ∀ U, ¬ Bad T U) :
      ∃ A B C : Finset (Sym2 V), IsBinaryCycle G A ∧ IsBinaryCycle G B ∧ IsBinaryCycle G C ∧
        (∀ e ∈ G.edgeSet, e ∈ A ∨ e ∈ B ∨ e ∈ C) ∧
        ∀ U : Finset V, (∀ u ∈ U, ∀ v ∉ U, G.Adj u v → s(u,v) ∈ A) →
          Even (∑ u ∈ U, ((univ \ U).filter fun v => s(u,v) ∈ A ∩ B ∩ C).card) := by
    refine ⟨T.A,T.B,T.C,T.evenA,T.evenB,T.evenC,T.covers,?_⟩
    intro U hU
    have hEven : Even (count T U true true) := Nat.not_odd_iff_even.mp fun h => hT U ⟨hU,h⟩
    simpa [count, across, and_assoc] using hEven
  by_cases hpair : HasPair G
  · obtain ⟨A,B,hA,hB,hcov⟩ := hpair
    have hzero : IsBinaryCycle G ∅ := ⟨by simp,by simp⟩
    let T : Cover G := ⟨A,B,∅,hA,hB,hzero,fun e he => (hcov e he).imp_right Or.inl⟩
    exact pack T (fun U h => by simpa [T,count,across] using h.2)
  have hrel : Relevant G := ⟨hbr,hdeg,hodd,hconn⟩
  obtain ⟨T⟩ := h1 V G hrel hpair
  have hExists : ∃ n, ∃ T : Cover G, badCount T = n := ⟨badCount T,T,rfl⟩
  obtain ⟨Tmin,hmin⟩ := Nat.find_spec hExists
  apply pack Tmin
  intro U hU
  obtain ⟨hpatterns,hsz⟩ := odd_patterns hU
  obtain ⟨T',hlt⟩ := h2 V G hrel hpair Tmin U hU.1 hpatterns hsz
  exact (not_lt_of_ge (Nat.find_min' hExists ⟨T',rfl⟩)) (hmin ▸ hlt)

end OMA.R_opg_m_n_cycle_covers_R1_H1_R1_H1_R1
