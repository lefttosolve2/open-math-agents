import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.Hall.Finite

/-!
# Attaching source leaves at distinct parents

A set of candidate parents that violates Hall must dominate every unused
vertex outside its candidate union. The outdegree cap then bounds its own
internal tournament degrees.
-/

open Finset Digraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H2_R1

-- Credit: @magnusbjorklof

namespace SumnerDistinctParents

-- Adapted from @Stefano299's dom_count.
-- Source: https://wiki.lefttosolve.com/api/problem/SumnerUniversalTournamentConjecture.sumner_conjecture (via LTS Wiki)
lemma internal_degree_sum {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (X : Finset V) :
    2 * (∑ y ∈ X, #{u ∈ X | G.Adj y u}) = X.card * (X.card-1) := by
  classical
  have htot : ∀ y ∈ X, #{u ∈ X | G.Adj u y} + #{u ∈ X | G.Adj y u} = X.card - 1 := by
    intro y hy
    have hdisj : Disjoint (X.filter (fun u => G.Adj u y)) (X.filter (fun u => G.Adj y u)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact not_adj_rev_tourn hG (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hun : X.filter (fun u => G.Adj u y) ∪ X.filter (fun u => G.Adj y u) = X.erase y := by
      ext u; simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hu, h⟩ | ⟨hu, h⟩)
        · exact ⟨ne_of_adj_tourn hG h, hu⟩
        · exact ⟨(ne_of_adj_tourn hG h).symm, hu⟩
      · rintro ⟨hne, hu⟩
        rcases adj_or_rev_tourn hG hne with h | h
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
    rw [← card_union_of_disjoint hdisj, hun, card_erase_of_mem hy]
  have hsum : ∑ y ∈ X, #{u ∈ X | G.Adj u y} = ∑ y ∈ X, #{u ∈ X | G.Adj y u} := by
    simp only [card_filter]; exact Finset.sum_comm
  have hS : ∑ y ∈ X, (#{u ∈ X | G.Adj u y} + #{u ∈ X | G.Adj y u}) = X.card * (X.card - 1) := by
    rw [sum_congr rfl htot, sum_const, smul_eq_mul]
  rw [sum_add_distrib] at hS
  rw [hsum] at hS
  omega

theorem matching {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    (n d : ℕ) (hn : 2 ≤ n) (size : Fintype.card V = 2*n-2)
    (cap : ∀ v, #{u | G.Adj v u} ≤ n-2+d)
    (C : Finset V) (sizeC : C.card + Fintype.card I = n)
    (p : I ↪ V) (memC : ∀ i, p i ∈ C) (enough : 2*d ≤ Fintype.card I ∨
      (2*d = Fintype.card I + 1 ∧ ∃ i v, v ∈ C ∧ v ∉ univ.map p ∧ G.Adj (p i) v)) :
    ∃ g : I → V, Function.Injective g ∧ ∀ i, g i ∉ C ∧ G.Adj (g i) (p i) := by
  classical
  let t (i : I) := Cᶜ.filter fun v => G.Adj v (p i)
  obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp (by
    intro S
    by_contra! fail
    let B := S.biUnion t
    let R := Cᶜ \ B
    let X := S.map p
    have Xcard : X.card = S.card := card_map _
    have XC : X ⊆ C := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
      exact memC i
    have BC : B ⊆ Cᶜ := by
      intro v hv
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp hv
      exact (mem_filter.mp hit).1
    have Rcard : R.card + B.card = Fintype.card V - C.card := by
      rw [← card_compl C, ← card_sdiff_add_card_eq_card BC]
    have dominates {y v} (hy : y ∈ X) (hv : v ∈ R) : G.Adj y v := by
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
      obtain ⟨hc,hb⟩ := mem_sdiff.mp hv
      have ne : p i ≠ v := fun eq => mem_compl.mp hc (eq ▸ memC i)
      rcases adj_or_rev_tourn hG ne with good | rev
      · exact good
      · exact (hb (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hc,rev⟩⟩)).elim
    have localCap (y : V) (hy : y ∈ X) :
        (X.filter (G.Adj y)).card + R.card ≤ n-2+d := by
      have disj : Disjoint (X.filter (G.Adj y)) R := by
        apply disjoint_left.mpr
        intro z hz hR
        exact mem_compl.mp (mem_sdiff.mp hR).1 (XC (mem_filter.mp hz).1)
      rw [← card_union_of_disjoint disj]
      apply le_trans (card_le_card ?_) (cap y)
      intro z hz
      rcases mem_union.mp hz with h | h
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨mem_univ _,dominates hy h⟩
    have rpos : X.Nonempty := card_pos.mp (by dsimp only [B] at *; omega)
    obtain ⟨y,hy⟩ := rpos
    have rle := localCap y hy
    have few := dom_count hG X (n-2+d-R.card) (Or.inr (by
      intro y hy
      have loc := localCap y hy
      exact Nat.le_sub_of_add_le loc))
    have smax := card_le_univ S
    change B.card < S.card at fail
    rcases enough with many | ⟨border,i,v,hvC,hvX,edge⟩
    · omega
    have eqS : S = univ := eq_univ_of_card S (by omega)
    have hi : p i ∈ X := mem_map.mpr ⟨i,eqS ▸ mem_univ i,rfl⟩
    have dR : R.card + (d-1) = n-2+d := by omega
    have dX : X.card = 2*(d-1)+1 := by omega
    have bounded (z : V) (hz : z ∈ X) : #{u ∈ X | G.Adj z u} ≤ d-1 := by
      exact Nat.le_of_add_le_add_right ((localCap z hz).trans_eq (by omega : n-2+d = (d-1)+R.card))
    let P := X.filter (G.Adj (p i))
    have noPX : v ∉ P := fun hv => hvX (by simpa only [X,eqS] using (mem_filter.mp hv).1)
    have noR : v ∉ R := fun hv => mem_compl.mp (mem_sdiff.mp hv).1 hvC
    have disj : Disjoint P R := disjoint_left.mpr fun z hz hr =>
      mem_compl.mp (mem_sdiff.mp hr).1 (XC (mem_filter.mp hz).1)
    have sub : insert v (P ∪ R) ⊆ univ.filter (G.Adj (p i)) := by
      intro z hz
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_insert.mp hz with rfl | hz
      · exact edge
      rcases mem_union.mp hz with hp | hr
      · exact (mem_filter.mp hp).2
      · exact dominates hi hr
    have strict := (card_le_card sub).trans (cap (p i))
    rw [card_insert_of_notMem (by simp [noPX,noR]),card_union_of_disjoint disj] at strict
    have tight : #{u ∈ X | G.Adj (p i) u} < d-1 := by change P.card < d-1; omega
    have lt : (∑ z ∈ X, #{u ∈ X | G.Adj z u}) < ∑ _z ∈ X, (d-1) :=
      sum_lt_sum bounded ⟨p i,hi,tight⟩
    rw [sum_const,smul_eq_mul] at lt
    have total := internal_degree_sum hG X
    have ar : X.card - 1 = 2*(d-1) := by omega
    rw [ar] at total
    have tid : X.card * (2*(d-1)) = 2*(X.card*(d-1)) := by ring
    omega)
  exact ⟨g,inj,fun i => ⟨mem_compl.mp (mem_filter.mp (mem i)).1,(mem_filter.mp (mem i)).2⟩⟩

end SumnerDistinctParents

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro V I _ _ _ _ G _ tourn n d hn sz cap C card p mem enough
  exact SumnerDistinctParents.matching G tourn n d hn sz cap C card p mem enough
