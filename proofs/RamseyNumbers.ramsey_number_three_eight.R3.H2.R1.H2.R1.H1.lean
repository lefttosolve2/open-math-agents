import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Fintype
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! The seven-set matching and the bound of seventeen size-two rows. The compact census
checks all three holes of a seven-color pair graph, its three extra supports, and
the triangle-free exclusion certificate for each remaining color orbit. -/
-- Credit: @ipt01titus

namespace RamseyPalette
open Finset SimpleGraph
open scoped Classical

abbrev Color := Fin 7
def palettes := (univ : Finset Color).powersetCard 4
def incid (a : Finset Color) := (palettes.filter (fun u => a ⊆ u)).card

lemma palette_count : palettes.card = 35 := by decide +kernel

lemma weight_table : ∀ a : Finset Color, 2 ≤ a.card →
    29 + (if a.card = 2 then 5 else 0) + (if 4 ≤ a.card then 1 else 0)
    ≤ 7 * a.card + 2 * incid a := by decide +kernel

lemma large_table : ∀ a : Finset Color, 4 ≤ a.card →
    incid a ≤ (if a.card = 4 then 1 else 0) := by decide +kernel

variable {V : Type} [Fintype V] [DecidableEq V]
def rows (A : V → Finset Color) (u : Finset Color) := univ.filter (fun i => A i ⊆ u)
noncomputable def arcs (G : SimpleGraph V) (s : Finset V) := ∑ i ∈ s, (s.filter (G.Adj i)).card

lemma insert_arcs (G : SimpleGraph V) (s : Finset V) (v : V) (hv : v ∉ s) :
    arcs G (insert v s) = arcs G s + 2*(s.filter (G.Adj v)).card := by
  classical
  have add (i : V) : ((insert v s).filter (G.Adj i)).card =
      (s.filter (G.Adj i)).card + (if G.Adj v i then 1 else 0) := by
    by_cases h : G.Adj v i
    · simp [Finset.filter_insert, h, h.symm, Finset.card_insert_of_notMem, hv, Nat.add_comm]
    · have h' : ¬ G.Adj i v := fun e => h e.symm
      simp [Finset.filter_insert,h,h']
  simp only [arcs, Finset.sum_insert hv, add, Finset.sum_add_distrib, Finset.sum_boole,
    G.loopless.irrefl, if_false, Nat.add_zero, Nat.cast_id, two_mul]
  ac_rfl

lemma many_stable (G : SimpleGraph V) (s : Finset V) :
    ∃ t ⊆ s, Gᶜ.IsClique t ∧ 2*s.card ≤ 2*t.card + arcs G s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp [arcs]⟩
  | @insert v s hv ih =>
    obtain ⟨t,sub,ind,bound⟩ := ih
    rw [Finset.card_insert_of_notMem hv, insert_arcs G s v hv]
    by_cases empty : (s.filter (G.Adj v)).card = 0
    · have vt : v ∉ t := fun h => hv (sub h)
      refine ⟨insert v t,insert_subset_insert v sub,?_,?_⟩
      · rw [Finset.coe_insert, SimpleGraph.isClique_insert]
        refine ⟨ind,fun x hx ne => ⟨ne,fun e => ?_⟩⟩
        have := Finset.mem_filter.mpr ⟨sub hx,e⟩
        exact (Finset.card_ne_zero_of_mem this) empty
      · rw [Finset.card_insert_of_notMem vt]; omega
    · exact ⟨t, sub.trans (subset_insert _ _),ind,by omega⟩

lemma count_filter {X : Type} (s : Finset X) (p : X → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, (if p i then 1 else 0 : ℕ) := by simp

lemma incidence_sum (A : V → Finset Color) :
    (∑ u ∈ palettes, (rows A u).card) = ∑ i, incid (A i) := by
  classical
  simp only [rows, incid, count_filter]
  rw [Finset.sum_comm]

lemma arcs_sum (G : SimpleGraph V) (A : V → Finset Color) :
    (∑ u ∈ palettes, arcs G (rows A u)) =
      ∑ i, ∑ j, if G.Adj i j then incid (A i ∪ A j) else 0 := by
  classical
  have local_eq (u : Finset Color) : arcs G (rows A u) =
      ∑ i, ∑ j, if G.Adj i j ∧ A i ∪ A j ⊆ u then 1 else 0 := by
    unfold arcs rows
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : A i ⊆ u
    · simp [hi,Finset.union_subset_iff, and_comm, Finset.filter_filter]
    · simp [hi,Finset.union_subset_iff]
  simp_rw [local_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : G.Adj i j <;> simp [e,incid,Finset.sum_boole]

lemma pure_row_bound (G : SimpleGraph V) (A : V → Finset Color)
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card) (i j : V) (e : G.Adj i j) :
    incid (A i ∪ A j) ≤ (if (A i).card = 2 ∧ (A j).card = 2 then 1 else 0) := by
  have eq := Finset.card_union_of_disjoint (dis i j e)
  have := size i
  have := size j
  have key := large_table (A i ∪ A j) (by omega)
  split at key <;> split <;> omega

lemma degree_bound (G : SimpleGraph V) (A : V → Finset Color)
    (neigh : ∀ i, Gᶜ.IsClique (G.neighborFinset i))
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) (i : V) :
    G.degree i + (A i).card ≤ 7 := by
  have sub : (G.neighborFinset i).biUnion A ⊆ (A i)ᶜ := by
    intro c hc
    obtain ⟨j,hj,hc⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_compl.mpr (fun hi => Finset.disjoint_left.mp (dis i j ((G.mem_neighborFinset i j).mp hj)) hi hc)
  have h := (hall _ (neigh i)).trans (card_le_card sub)
  rw [G.card_neighborFinset_eq_degree, Finset.card_compl, Fintype.card_fin] at h
  have cap := Finset.card_le_univ (A i)
  simp only [Fintype.card_fin] at cap
  omega

noncomputable def pureDegree (G : SimpleGraph V) (A : V → Finset Color) (i : V) :=
  if (A i).card = 2 then ((G.neighborFinset i).filter (fun j => (A j).card = 2)).card else 0

lemma arcs_cap (G : SimpleGraph V) (A : V → Finset Color)
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card) :
    (∑ u ∈ palettes, arcs G (rows A u)) ≤ ∑ i, pureDegree G A i := by
  classical
  rw [arcs_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : (A i).card = 2
  · have h (j : V) : (if G.Adj i j then incid (A i ∪ A j) else 0) ≤
        (if G.Adj i j ∧ (A j).card = 2 then 1 else 0) := by
      by_cases e : G.Adj i j
      · simpa [e,hi] using pure_row_bound G A dis size i j e
      · simp [e]
    have := Finset.sum_le_sum (s := univ) (fun j _ => h j)
    simpa [pureDegree,hi,Finset.sum_boole,SimpleGraph.neighborFinset_eq_filter,Finset.filter_filter] using this
  · have h (j : V) (e : G.Adj i j) : incid (A i ∪ A j) = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [hi] using pure_row_bound G A dis size i j e)
    simpa [pureDegree,hi] using h

lemma palette_bound (G : SimpleGraph V) (A : V → Finset Color)
    (hall : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) :
    2 * (∑ i, incid (A i)) ≤ 280 + ∑ u ∈ palettes, arcs G (rows A u) := by
  classical
  have local_bound (u : Finset Color) (hu : u ∈ palettes) : 2 * (rows A u).card ≤ 8 + arcs G (rows A u) := by
    obtain ⟨s,sub,ind,hs⟩ := many_stable G (rows A u)
    have cover : s.biUnion A ⊆ u := by
      intro c hc
      obtain ⟨i,hi,hc⟩ := Finset.mem_biUnion.mp hc
      exact (Finset.mem_filter.mp (sub hi)).2 hc
    have := (hall s ind).trans (Finset.card_le_card cover)
    have four := (Finset.mem_powersetCard.mp hu).2
    omega
  have h := Finset.sum_le_sum local_bound
  rw [← Finset.mul_sum, incidence_sum, Finset.sum_add_distrib] at h
  simpa [palette_count] using h


def fiber (A : V → Finset Color) (c : Color) := univ.filter (fun i => c ∈ A i)
def sur (A : V → Finset Color) (i : V) := (A i).card - 2
def mass (A : V → Finset Color) (c : Color) := ∑ i ∈ fiber A c, sur A i

lemma weighted (A : V → Finset Color) (f : V → ℕ) :
    (∑ c, ∑ i ∈ fiber A c, f i) = ∑ i, (A i).card * f i := by
  classical
  simp only [fiber, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [← Finset.sum_filter]

lemma common_sum (A : V → Finset Color) (c : Color) :
    (∑ b, (fiber A c ∩ fiber A b).card) = ∑ i ∈ fiber A c, (A i).card := by
  classical
  have point (b : Color) : (fiber A c ∩ fiber A b).card =
      ∑ i ∈ fiber A c, (if b ∈ A i then 1 else 0 : ℕ) := by
    rw [sum_boole]
    congr 1
    ext x
    simp [fiber]
  simp_rw [point]
  rw [sum_comm]
  simp

lemma unique_or_extra (G : SimpleGraph V) (A : V → Finset Color)
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card)
    (size : ∀ i, 2 ≤ (A i).card) :
    (∀ c, (fiber A c).card ≤ 7) ∧
    (∀ c b, (fiber A c).card = 7 → 1 ≤ (fiber A c ∩ fiber A b).card) := by
  classical
  have stable (c : Color) : Gᶜ.IsClique (fiber A c) := by
    intro x hx y hy hne
    exact ⟨hne,fun h => Finset.disjoint_left.mp (dis x y h) (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩
  have cover (c : Color) := hall _ (stable c)
  constructor
  · intro c
    exact (cover c).trans (Finset.card_le_univ _)
  · intro c b hc
    have eq : (fiber A c).biUnion A = univ :=
      eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa [hc] using cover c))
    have mem : b ∈ (fiber A c).biUnion A := eq ▸ mem_univ b
    obtain ⟨i,hi,bi⟩ := mem_biUnion.mp mem
    exact card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,bi⟩⟩⟩

lemma matching (G : SimpleGraph V) (L R : Finset V) (hL : Gᶜ.IsClique L)
    (hR : Gᶜ.IsClique R) (sizeL : L.card = 7) (sizeR : R.card = 7)
    (bound : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ 7) :
    ∃ f : ↥(L \ R) ≃ ↥(R \ L), ∀ i, G.Adj i.val (f i).val := by
  classical
  let nbr (i : ↥(L \ R)) : Finset ↥(R \ L) := univ.filter (fun j => G.Adj i.val j.val)
  have cond (s : Finset ↥(L \ R)) : s.card ≤ (s.biUnion nbr).card := by
    let x := s.map (Function.Embedding.subtype _)
    let y := (s.biUnion nbr).map (Function.Embedding.subtype _)
    have xsub {i} (hi : i ∈ x) : i ∈ L \ R := by
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact j.property
    have ysub : y ⊆ R := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact (mem_sdiff.mp j.property).1
    have cross {i j} (hi : i ∈ x) (hj : j ∈ R \ y) : Gᶜ.Adj i j := by
      have hy := mem_sdiff.mp hj
      have hx := mem_sdiff.mp (xsub hi)
      refine ⟨fun eq => hx.2 (eq ▸ hy.1),fun adj => ?_⟩
      have jl : j ∉ L := fun jl => (hL hx.1 jl adj.ne).2 adj
      let v : ↥(R \ L) := ⟨j,mem_sdiff.mpr ⟨hy.1,jl⟩⟩
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hi
      exact hy.2 (mem_map.mpr ⟨v,mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ _,adj⟩⟩,rfl⟩)
    have sep : Disjoint x (R \ y) := disjoint_left.mpr fun i hi hj =>
      (mem_sdiff.mp (xsub hi)).2 (mem_sdiff.mp hj).1
    have stable : Gᶜ.IsClique (↑(x ∪ (R \ y)) : Set V) := by
      intro i hi j hj ne
      rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
      · exact hL (mem_sdiff.mp (xsub hi)).1 (mem_sdiff.mp (xsub hj)).1 ne
      · exact cross hi hj
      · exact (cross hj hi).symm
      · exact hR (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 ne
    have h := bound _ stable
    rw [card_union_of_disjoint sep,card_sdiff_of_subset ysub] at h
    have xc : x.card = s.card := card_map _
    have yc : y.card = (s.biUnion nbr).card := card_map _
    have := card_le_card ysub
    omega
  obtain ⟨f,inj,edge⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp cond
  have card : Fintype.card ↥(L \ R) = Fintype.card ↥(R \ L) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff, Finset.card_sdiff, sizeL, sizeR, Finset.inter_comm L R]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩),
    fun i => (mem_filter.mp (edge i)).2⟩

lemma pure_cap (G : SimpleGraph V) (A : V → Finset Color)
    (neigh : ∀ i, Gᶜ.IsClique (G.neighborFinset i))
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) (i : V) :
    pureDegree G A i ≤ (if (A i).card = 2 then 5 else 0) := by
  by_cases h : (A i).card = 2
  · have le := card_le_card (filter_subset (fun j => (A j).card = 2) (G.neighborFinset i))
    rw [G.card_neighborFinset_eq_degree] at le
    have cap := degree_bound G A neigh dis hall i
    simpa [pureDegree,h] using (show ((G.neighborFinset i).filter _).card ≤ 5 from by omega)
  · simp [pureDegree,h]

lemma max_support (G : SimpleGraph V) (A : V → Finset Color) (order : Fintype.card V = 21)
    (neigh : ∀ i, Gᶜ.IsClique (G.neighborFinset i))
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card)
    (hall : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card)
    (hi : (∑ i, (A i).card) ≤ 49) (v : V) :
    (A v).card ≤ 6 ∧ ((∑ i, (A i).card) = 48 → (A v).card ≤ 5) := by
  let charge (n : ℕ) := (if 7 ≤ n then 19 else if 6 ≤ n then 13 else 0)
  have table : ∀ s : Finset Color, 2 ≤ s.card → 29 + (if s.card = 2 then 5 else 0) + charge s.card ≤
      7*s.card + 2*incid s := by decide +kernel
  have point := sum_le_sum (s := univ) (fun i _ => table (A i) (size i))
  have pure := sum_le_sum (s := univ) (fun i _ => pure_cap G A neigh dis hall i)
  have ar := arcs_cap G A dis size
  have pal := palette_bound G A hall
  simp only [sum_add_distrib, sum_const, card_univ,order,nsmul_eq_mul,← mul_sum] at point
  have one := single_le_sum (f := fun i => charge (A i).card) (fun _ _ => Nat.zero_le _) (mem_univ v)
  have ae : charge (A v).card + 609 ≤ 7 * (∑ i, (A i).card) + 280 := by omega
  by_cases h : 7 ≤ (A v).card
  · simp [charge,h] at ae
    omega
  · by_cases k : 6 ≤ (A v).card
    · simp [charge,h,k] at ae; omega
    · omega

open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3 in
lemma five_on_fourteen : RamseyNumbers.IsGraphRamsey 14 3 5 := by
  classical
  have base : RamseyNumbers.IsGraphRamsey 0 3 0 := by intro H bad; exact bad.2 ∅ ⟨by simp,by simp⟩
  have three : RamseyNumbers.IsGraphRamsey 6 3 3 := triangular_step (triangular_step (triangular_step base))
  have four : RamseyNumbers.IsGraphRamsey 9 3 4 := by
    intro G bad
    have reg (v : Fin 9) : G.degree v = 3 := by
      have u := degree_lt G bad.1 bad.2 v
      have l := nonneighbors_lt three G bad.1 bad.2 v
      rw [G.degree_compl, Fintype.card_fin] at l
      omega
    have parity := G.sum_degrees_eq_twice_card_edges
    simp [reg] at parity
    omega
  exact triangular_step four

lemma quintet (G : SimpleGraph V) (neigh : ∀ i, Gᶜ.IsClique (G.neighborFinset i))
    (s : Finset V) (hs : 14 ≤ s.card) : ∃ t ⊆ s, Gᶜ.IsClique t ∧ t.card = 5 := by
  classical
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 14) (s := s) (by simpa using hs)
  let H := G.comap f
  have tri : H.CliqueFree 3 := by
    intro x h
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := (SimpleGraph.is3Clique_iff.mp h)
    exact (neigh (f a) ((G.mem_neighborFinset _ _).mpr ab) ((G.mem_neighborFinset _ _).mpr ac)
      (show G.Adj _ _ from bc).ne).2 bc
  obtain ⟨u,hu⟩ : ∃ u, Hᶜ.IsNClique 5 u := by
    by_contra! h
    exact five_on_fourteen H ⟨tri,h⟩
  refine ⟨u.map f,fun i hi => ?_,?_,(card_map _).trans hu.card_eq⟩
  · obtain ⟨x,_,rfl⟩ := mem_map.mp hi
    exact hf ⟨x,rfl⟩
  · intro i hi j hj ne
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hj
    exact ⟨ne,(hu.isClique hx hy (fun eq => ne (congrArg f eq))).2⟩

lemma no_three_quads (G : SimpleGraph V) (A : V → Finset Color) (order : Fintype.card V = 21)
    (neigh : ∀ i, Gᶜ.IsClique (G.neighborFinset i))
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card)
    (choice : ∀ i, (A i).card = 2 ∨ (A i).card = 4) (wt : (∑ i, (A i).card) = 48) : False := by
  classical
  let large := univ.filter (fun i => (A i).card = 4)
  have decomp (i : V) : (A i).card = 2 + 2*(if (A i).card = 4 then 1 else 0) := by
    rcases choice i with h|h <;> simp [h]
  have totals := sum_congr (s₁ := univ) rfl (fun i _ => decomp i)
  simp only [sum_add_distrib, sum_const, card_univ,order,nsmul_eq_mul,← mul_sum,sum_boole] at totals
  change (∑ i, (A i).card) = 21*2 + 2*large.card at totals
  have three : large.card = 3 := by omega
  have uniqueTable : ∀ s : Finset Color, (s.card = 2 ∨ s.card = 4) →
      incid s + 9*(if s.card = 4 then 1 else 0) = 10 := by decide +kernel
  have vals := sum_congr (s₁ := univ) rfl (fun i _ => uniqueTable (A i) (choice i))
  simp only [sum_add_distrib, sum_const, card_univ,order,nsmul_eq_mul,← mul_sum,sum_boole] at vals
  change (∑ i, incid (A i)) + 9*large.card = 21*10 at vals
  have weight : (∑ i, incid (A i)) = 183 := by omega
  have s1 := palette_bound G A hall
  have s2 := arcs_cap G A dis (fun i => by rcases choice i with h|h <;> omega)
  let clean := univ.filter (fun i => pureDegree G A i = 5)
  have point (i) : pureDegree G A i + 4*(if (A i).card = 4 then 1 else 0) ≤
      4 + (if pureDegree G A i = 5 then 1 else 0) := by
    have h := pure_cap G A neigh dis hall i
    rcases choice i with k|k <;> simp [k] at h ⊢ <;> split <;> omega
  have b := sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_add_distrib, sum_const, card_univ,order,nsmul_eq_mul,← mul_sum,sum_boole] at b
  have big : 14 ≤ clean.card := by
    change (∑ i, pureDegree G A i) + 4*large.card ≤ 21*4 + clean.card at b
    omega
  obtain ⟨t,sub,ind,five⟩ := quintet G neigh clean big
  have allpairs (i) (hi : i ∈ clean) : (A i).card = 2 ∧ ∀ j, G.Adj i j → (A j).card = 2 := by
    have deg := (mem_filter.mp hi).2
    have cap := pure_cap G A neigh dis hall i
    rcases choice i with h|h
    · have eq : ((G.neighborFinset i).filter (fun j => (A j).card = 2)).card = 5 := by simpa [pureDegree,h] using deg
      have small := degree_bound G A neigh dis hall i
      have same := Finset.eq_of_subset_of_card_le (filter_subset (fun j => (A j).card = 2) (G.neighborFinset i))
        (by rw [eq,G.card_neighborFinset_eq_degree]; omega)
      refine ⟨h,fun j adj => ?_⟩
      have mem : j ∈ (G.neighborFinset i).filter (fun k => (A k).card = 2) := by rw [same]; exact (G.mem_neighborFinset i j).mpr adj
      exact (mem_filter.mp mem).2
    · simp [h] at cap
      omega
  have sep : Disjoint t large := disjoint_left.mpr fun i hi hj => by
    have := (allpairs i (sub hi)).1; have := (mem_filter.mp hj).2; omega
  have cross {i j} (hi : i ∈ t) (hj : j ∈ large) : Gᶜ.Adj i j := by
    refine ⟨fun h => disjoint_left.mp sep hi (h ▸ hj),fun e => ?_⟩
    have := (allpairs i (sub hi)).2 j e; have := (mem_filter.mp hj).2; omega
  have stable : Gᶜ.IsClique (↑(t ∪ large) : Set V) := by
    intro i hi j hj ne
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact ind hi hj ne
    · exact cross hi hj
    · exact (cross hj hi).symm
    · refine ⟨ne,fun e => ?_⟩
      have := Finset.card_union_of_disjoint (dis i j e)
      have := Finset.card_le_univ (A i ∪ A j)
      have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2
      simp only [Fintype.card_fin] at *
      omega
  have hh := (hall _ stable).trans (Finset.card_le_univ _)
  rw [card_union_of_disjoint sep,Fintype.card_fin] at hh
  omega

theorem frame_pair (G : SimpleGraph V) (A : V → Finset Color) (order : Fintype.card V = 21)
    (neigh : ∀ i, Gᶜ.IsClique (G.neighborFinset i))
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card)
    (hall : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card)
    (lo : 48 ≤ (∑ i, (A i).card)) (hi : (∑ i, (A i).card) ≤ 49) :
    ∃ a b : Color, a ≠ b ∧ (fiber A a).card = 7 ∧ (fiber A b).card = 7 ∧ (fiber A a ∩ fiber A b).card = 1 := by
  classical
  by_contra! no
  let d (c : Color) := 7 - (fiber A c).card
  let D := ∑ c, d c
  let W := ∑ i, (A i).card
  obtain ⟨cap,meet⟩ := unique_or_extra G A dis hall size
  have bal (c : Color) : (fiber A c).card + d c = 7 := Nat.add_sub_of_le (cap c)
  have wcols : (∑ c, (fiber A c).card) = W := by simpa [W] using weighted A (fun _ => 1)
  have db := sum_congr (s₁ := univ) rfl (fun c _ => bal c)
  rw [sum_add_distrib,wcols] at db
  change W + D = _ at db
  simp at db
  change 48 ≤ W at lo
  change W ≤ 49 at hi
  have dr : D ≤ 1 := by omega
  have sb (i : V) : sur A i + 2 = (A i).card := Nat.sub_add_cancel (size i)
  have es := sum_congr (s₁ := univ) rfl (fun i _ => sb i)
  simp only [sum_add_distrib,sum_const,card_univ,order,nsmul_eq_mul] at es
  change (∑ i, sur A i) + 21*2 = W at es
  have msum := weighted A (sur A)
  change (∑ c, mass A c) = _ at msum
  have ml (c : Color) (hc : (fiber A c).card = 7) : 5 ≤ mass A c + D := by
    have pt (b : Color) : 2 + (if b = c then 5 else 0) ≤ (fiber A c ∩ fiber A b).card + d b := by
      by_cases e : b = c
      · subst b; simp [hc]
      · simp only [e,if_false,Nat.add_zero]
        have yes := meet c b hc
        have h := bal b
        by_cases sat : (fiber A b).card = 7
        · have := no c b (Ne.symm e) hc sat
          omega
        · have := cap b; omega
    have tot := sum_le_sum (s := univ) (fun b _ => pt b)
    simp only [sum_add_distrib, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,common_sum] at tot
    have it : (∑ b : Color, if b = c then 5 else 0) = 5 := by simp
    rw [it] at tot
    have cv := sum_congr (s₁ := fiber A c) rfl (fun i _ => sb i)
    simp only [sum_add_distrib,sum_const,hc,nsmul_eq_mul] at cv
    change mass A c + 7*2 = _ at cv
    change 7*2 + 5 ≤ _ + D at tot
    omega
  have missing (i : V) : ∃ c : Color, c ∉ A i ∧ (fiber A c).card = 7 := by
    by_contra! bad
    have pt (c : Color) : (if c ∈ (A i)ᶜ then 1 else 0 : ℕ) ≤ d c := by
      split
      · next h => have := bad c (mem_compl.mp h); have := bal c; omega
      · omega
    have h := sum_le_sum (s := univ) (fun c _ => pt c)
    simp only [sum_boole,filter_mem_eq_inter,univ_inter,card_compl,Fintype.card_fin] at h
    change 7 - (A i).card ≤ D at h
    have ob := max_support G A order neigh dis size hall hi i
    by_cases w : W = 48
    · have h' := ob.2 w; omega
    · omega
  have small (i : V) : (A i).card ≤ 4 := by
    obtain ⟨c,miss,sat⟩ := missing i
    have hn : i ∉ fiber A c := fun p => miss (mem_filter.mp p).2
    have le := sum_le_sum_of_subset_of_nonneg (f := sur A) (subset_univ (insert i (fiber A c))) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hn] at le
    change sur A i + mass A c ≤ _ at le
    have := ml c sat; have := sb i; omega
  have each (c : Color) : 5-D ≤ mass A c + (5-D)*d c := by
    by_cases sat : (fiber A c).card = 7
    · have := ml c sat; omega
    · have h : 1 ≤ d c := by have := bal c; omega
      exact (Nat.le_mul_of_pos_right _ h).trans (Nat.le_add_left _ _)
  have ev := sum_le_sum (s := univ) (fun c _ => each c)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,←mul_sum] at ev
  change 7*(5-D) ≤ (∑ c, mass A c) + (5-D)*D at ev
  have up (i : V) : (A i).card * sur A i ≤ 4 * sur A i := Nat.mul_le_mul_right _ (small i)
  have ub := sum_le_sum (s := univ) (fun i _ => up i)
  rw [← mul_sum,← msum] at ub
  have one : D = 1 := by
    by_contra! hn
    have z : D = 0 := by omega
    rw [z] at ev
    omega
  rw [one] at ev
  have tight : (∑ i, (A i).card * sur A i) = ∑ i, 4 * sur A i := by
    rw [← msum,← mul_sum]
    omega
  have dich (i : V) : (A i).card = 2 ∨ (A i).card = 4 := by
    by_contra! fail
    have e : (A i).card = 3 := by have := size i; have := small i; omega
    have lt : (A i).card * sur A i < 4 * sur A i := by simp [sur,e]
    exact (ne_of_lt (sum_lt_sum (s := univ) (fun j _ => up j) ⟨i,mem_univ i,lt⟩)) tight
  exact no_three_quads G A order neigh dis hall dich (show W=48 by omega)
end RamseyPalette

namespace RamseyRowCertificate
open Finset SimpleGraph
abbrev V := Fin 21
abbrev C := Fin 7
abbrev Edge := V × V
abbrev Support := V → Finset C
def selected (m : Nat) := (List.finRange 21).filter (fun i => m.testBit i.val)
def decode (data : List Nat) : Support := fun i =>
  Finset.univ.filter (fun c => (data[i.val]?.getD 0).testBit c.val)
def edges (s : List V) : List Edge := (s.product s).filter (fun p => decide (p.1 < p.2))
def block (A : Support) (P N : List Edge) (e : Edge) : Bool :=
  !(decide (Disjoint (A e.1) (A e.2))) || N.contains e ||
  P.any (fun q => q.1 == e.1 && P.contains (e.2,q.2))
def push (e : Edge) (P : List Edge) := e :: (e.2,e.1) :: P

def branches (visit : List Nat → List Edge → List Edge → Option (List Nat))
    (A : Support) (P N : List Edge) (ts : List Nat) : List Edge → Option (List Nat)
  | [] => some ts
  | e :: es =>
    if block A P N e then branches visit A P N ts es
    else do
      let tail ← visit ts (push e P) N
      branches visit A P (e::N) tail es

def walk (A : Support) : Nat → List Nat → List Edge → List Edge → Option (List Nat)
  | 0, _, _, _ => none
  | _+1, [], _, _ => none
  | fuel+1, mask::ts, P, N =>
    let s := selected mask
    if (s.toFinset.biUnion A).card < s.toFinset.card then
      branches (walk A fuel) A P N ts (edges s)
    else none

def Pos (G : SimpleGraph V) (p : List Edge) := ∀ e ∈ p, G.Adj e.1 e.2
def Neg (G : SimpleGraph V) (p : List Edge) := ∀ e ∈ p, ¬ G.Adj e.1 e.2
def Tri (G : SimpleGraph V) := ∀ x y z, G.Adj x z → G.Adj y z → ¬G.Adj x y
def Compatible (G : SimpleGraph V) (A : Support) :=
  ∀ x y, G.Adj x y → Disjoint (A x) (A y)
def Hall (G : SimpleGraph V) (A : Support) :=
  ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card

lemma blocked {G : SimpleGraph V} {A : Support} (tri : Tri G) (dis : Compatible G A)
    {P N : List Edge} (hp : Pos G P) (hn : Neg G N) (e : Edge)
    (h : block A P N e = true) : ¬ G.Adj e.1 e.2 := by
  intro adj
  simp only [block,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    List.contains_iff_mem,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (h|h)|⟨q,hq,eq,mem⟩
  · exact h (dis _ _ adj)
  · exact hn e h adj
  · have eq' : q.1 = e.1 := eq
    exact tri _ _ q.2 (eq' ▸ hp q hq) (hp (e.2,q.2) mem) adj

lemma sweep {G : SimpleGraph V} {A : Support} (tri : Tri G) (dis : Compatible G A)
    (visit : List Nat → List Edge → List Edge → Option (List Nat))
    (sound : ∀ ts p n out, Pos G p → Neg G n → visit ts p n = some out → False)
    (es : List Edge) (P N : List Edge) (ts out : List Nat) (hp : Pos G P) (hn : Neg G N)
    (ok : branches visit A P N ts es = some out) : Neg G es := by
  induction es generalizing N ts out with
  | nil => simp [Neg]
  | cons e es ih =>
    simp only [branches] at ok
    by_cases b : block A P N e
    · rw [if_pos b] at ok
      intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact blocked tri dis hp hn q b
      · exact ih N ts out hn ok q h
    · rw [if_neg b] at ok
      cases h : visit ts (push e P) N with
      | none => simp [h] at ok
      | some rest =>
        simp [h] at ok
        have no : ¬G.Adj e.1 e.2 := by
          intro adj
          apply sound ts (push e P) N rest _ hn h
          intro q hq
          simp only [push,List.mem_cons] at hq
          rcases hq with rfl|rfl|m
          · exact adj
          · exact adj.symm
          · exact hp q m
        have hn' : Neg G (e::N) := by
          intro q hq; rcases List.mem_cons.mp hq with rfl|m; exact no; exact hn q m
        intro q hq
        rcases List.mem_cons.mp hq with rfl|m
        · exact no
        · exact ih (e::N) rest out hn' ok q m

lemma denied {G : SimpleGraph V} {A : Support} (tri : Tri G) (dis : Compatible G A)
    (hall : Hall G A) (fuel : Nat) (ts : List Nat) (P N : List Edge) (out : List Nat)
    (hp : Pos G P) (hn : Neg G N) (ok : walk A fuel ts P N = some out) : False := by
  induction fuel generalizing P N ts out with
  | zero => simp [walk] at ok
  | succ fuel ih =>
    cases ts with
    | nil => simp [walk] at ok
    | cons m ts =>
      simp only [walk] at ok
      split at ok
      · rename_i small
        have forbidden := sweep tri dis (walk A fuel) (fun ts p n out hp hn ok => ih ts p n out hp hn ok)
          (edges (selected m)) P N ts out hp hn ok
        apply (Nat.not_lt_of_ge (hall (selected m).toFinset ?_)) small
        intro x hx y hy ne
        refine ⟨ne,fun adj => ?_⟩
        have find {i j} (hi : i ∈ (selected m).toFinset) (hj : j ∈ (selected m).toFinset) (lt : i < j) :
            (i,j) ∈ edges (selected m) := by
          simp [edges,List.mem_product,List.mem_toFinset.mp hi,List.mem_toFinset.mp hj,lt]
        rcases lt_or_gt_of_ne ne with lt|gt
        · exact forbidden _ (find hx hy lt) adj
        · exact forbidden _ (find hy hx gt) adj.symm
      · simp at ok

theorem excluded {A : Support} {fuel : Nat} {data : List Nat}
    (checked : walk A fuel data [] [] = some []) (G : SimpleGraph V) (tri : Tri G)
    (dis : Compatible G A) : ¬ Hall G A :=
  fun hall => denied tri dis hall fuel data [] [] [] (by simp [Pos]) (by simp [Neg]) checked
end RamseyRowCertificate

namespace RamseyRowCertificate
open Finset SimpleGraph
abbrev Row := Option (Fin 20)
def Represents (A : Row → Finset C) (data : List Nat) : Prop :=
  ∃ (f : V ≃ Row) (e : C ≃ C), ∀ i c, c ∈ decode data i ↔ e c ∈ A (f i)

lemma transport (G : SimpleGraph Row) (A : Row → Finset C)
    (neigh : ∀ i, Gᶜ.IsClique (G.neighborSet i)) (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card)
    (data : List Nat) (rep : Represents A data) :
    ∃ H : SimpleGraph V, Tri H ∧ Compatible H (decode data) ∧ Hall H (decode data) := by
  classical
  obtain ⟨f,e,m⟩ := rep
  let H := G.comap f
  refine ⟨H,?_,?_,?_⟩
  · intro x y z xz yz xy
    exact (neigh (f z) (show G.Adj _ _ from xz).symm (show G.Adj _ _ from yz).symm
      (show G.Adj _ _ from xy).ne).2 xy
  · intro x y xy
    exact Finset.disjoint_left.mpr fun c hx hy => Finset.disjoint_left.mp (dis _ _ xy) ((m x c).mp hx) ((m y c).mp hy)
  · intro s hs
    have ind : Gᶜ.IsClique (↑(s.map f.toEmbedding) : Set Row) := by
      intro a ha b hb ne
      obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
      exact ⟨ne,(hs hx hy (fun eq => ne (congrArg f eq))).2⟩
    have same : (s.biUnion (decode data)).map e.toEmbedding = (s.map f.toEmbedding).biUnion A := by
      ext y
      constructor
      · intro h
        obtain ⟨c,hc,rfl⟩ := mem_map.mp h
        obtain ⟨i,hi,hic⟩ := mem_biUnion.mp hc
        exact mem_biUnion.mpr ⟨f i,mem_map.mpr ⟨i,hi,rfl⟩,(m i c).mp hic⟩
      · intro h
        obtain ⟨j,hj,hjy⟩ := mem_biUnion.mp h
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
        exact mem_map.mpr ⟨e.symm y,mem_biUnion.mpr ⟨i,hi,(m i (e.symm y)).mpr (by simpa using hjy)⟩,e.apply_symm_apply _⟩
    have hh := hall _ ind
    rwa [← same,Finset.card_map, Finset.card_map] at hh

end RamseyRowCertificate

namespace RamseyRowCertificate
open Finset SimpleGraph RamseyPalette
open scoped Classical
def pairs (A : Row → Finset C) := univ.filter (fun i => (A i).card = 2)
def uncovered (A : Row → Finset C) (i : Row) : Finset C :=
  univ.filter (fun c => c ∉ A i ∧ (fiber A c).card = 7 ∧
    ∀ j, 3 ≤ (A j).card → Disjoint (A i) (A j) → c ∉ A j)
def need (A : Row → Finset C) (i : Row) : Nat :=
  if (A i).card = 2 then 0 else ((uncovered A i).card+1)/2

def Admissible (A : Row → Finset C) : Prop :=
  (∀ i, 2 ≤ (A i).card) ∧ 48 ≤ (∑ i, (A i).card) ∧ (∑ i, (A i).card) ≤ 49 ∧
  (∀ c, (fiber A c).card ≤ 7) ∧
  (∀ t : Finset Row, (∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬ Disjoint (A i) (A j)) →
    t.card ≤ (t.biUnion A).card) ∧
  2*(∑ u ∈ palettes, ((rows A u).card-4)) + ∑ i, need A i ≤ 5*(pairs A).card

lemma covers_missing (G : SimpleGraph Row) (A : Row → Finset C)
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card)
    (i : Row) (c : C) (miss : c ∉ A i) (sat : (fiber A c).card = 7) :
    ∃ j, G.Adj i j ∧ c ∈ A j := by
  classical
  by_contra! h
  have stable : Gᶜ.IsClique (↑(insert i (fiber A c)) : Set Row) := by
    rw [coe_insert,SimpleGraph.isClique_insert]
    constructor
    · intro x hx y hy ne
      exact ⟨ne,fun e => Finset.disjoint_left.mp (dis _ _ e) (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩
    · intro j hj ne
      exact ⟨ne,fun e => h j e (mem_filter.mp hj).2⟩
  have bound := (hall _ stable).trans (Finset.card_le_univ _)
  have ni : i ∉ fiber A c := fun p => miss (mem_filter.mp p).2
  rw [card_insert_of_notMem ni,sat,Fintype.card_fin] at bound
  omega

noncomputable def cross (G : SimpleGraph Row) (A : Row → Finset C) (i : Row) :=
  if (A i).card = 2 then 0 else ((G.neighborFinset i).filter (fun j => (A j).card = 2)).card

lemma need_edges (G : SimpleGraph Row) (A : Row → Finset C)
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card)
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) (i : Row) :
    need A i ≤ cross G A i := by
  classical
  by_cases pair : (A i).card = 2
  · simp [need,cross,pair]
  simp only [need,cross,pair,if_false]
  let J := (G.neighborFinset i).filter (fun j => (A j).card = 2)
  have sub : uncovered A i ⊆ J.biUnion A := by
    intro c hc
    obtain ⟨miss,sat,no⟩ := (mem_filter.mp hc).2
    obtain ⟨j,ij,cj⟩ := covers_missing G A dis hall i c miss sat
    have pairj : (A j).card = 2 := by
      by_contra! other
      have := size j; exact no j (by omega) (dis _ _ ij) cj
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨(G.mem_neighborFinset i j).mpr ij,pairj⟩,cj⟩
  have cover := (card_le_card sub).trans (Finset.card_biUnion_le)
  have sum : (∑ j ∈ J, (A j).card) = J.card * 2 := by
    calc _ = ∑ _j ∈ J, 2 := sum_congr rfl fun j hj => (mem_filter.mp hj).2
         _ = _ := by simp
  change _ ≤ J.card
  omega

lemma edge_budget (G : SimpleGraph Row) (A : Row → Finset C)
    (neigh : ∀ i, Gᶜ.IsClique (G.neighborFinset i))
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) :
    (∑ i, pureDegree G A i) + (∑ i, cross G A i) ≤ 5*(pairs A).card := by
  classical
  let back (i : Row) := if (A i).card = 2 then ((G.neighborFinset i).filter (fun j => (A j).card ≠ 2)).card else 0
  have toeq (i : Row) : cross G A i = ∑ j : Row,
      (if (A i).card ≠ 2 ∧ G.Adj i j ∧ (A j).card = 2 then 1 else 0 : ℕ) := by
    by_cases h : (A i).card = 2 <;> simp [cross,h,SimpleGraph.neighborFinset_eq_filter,filter_filter,sum_boole]
  have rev (i : Row) : back i = ∑ j : Row,
      (if (A j).card ≠ 2 ∧ G.Adj j i ∧ (A i).card = 2 then 1 else 0 : ℕ) := by
    by_cases h : (A i).card = 2
    · simp [back,h,SimpleGraph.neighborFinset_eq_filter,filter_filter,sum_boole,G.adj_comm,and_comm]
    · simp [back,h]
  have counts : (∑ i, cross G A i) = ∑ i, back i := by simp_rw [toeq,rev]; rw [sum_comm]
  have localcap (i) : pureDegree G A i + back i ≤ 5*(if (A i).card = 2 then 1 else 0) := by
    by_cases h : (A i).card = 2
    · have eq := Finset.card_filter_add_card_filter_not (s := G.neighborFinset i) (fun j => (A j).card = 2)
      have cap := degree_bound G A neigh dis hall i
      rw [G.card_neighborFinset_eq_degree] at eq
      simpa [pureDegree,back,h] using eq.le.trans (show G.degree i ≤ 5 from by omega)
    · simp [pureDegree,back,h]
  have total := sum_le_sum (s := univ) (fun i _ => localcap i)
  simpa only [sum_add_distrib,←mul_sum,sum_boole,counts,pairs,Nat.cast_id] using total

lemma necessary (G : SimpleGraph Row) (A : Row → Finset C)
    (n : ∀ i, Gᶜ.IsClique (G.neighborSet i)) (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card) (lo : 48 ≤ (∑ i, (A i).card)) (hi : (∑ i, (A i).card) ≤ 49)
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) : Admissible A := by
  classical
  have neigh (i) : Gᶜ.IsClique (G.neighborFinset i) := by simpa using n i
  have cap := (unique_or_extra G A dis hall size).1
  refine ⟨size,lo,hi,cap,?_,?_⟩
  · intro s hs
    exact hall s (fun i hi j hj ne => ⟨ne,fun e => hs i hi j hj ne (dis i j e)⟩)
  · have rowbound (u) (hu : u ∈ palettes) : 2*((rows A u).card-4) ≤ arcs G (rows A u) := by
      obtain ⟨s,sub,ind,bound⟩ := many_stable G (rows A u)
      have subs : s.biUnion A ⊆ u := by
        intro c hc
        obtain ⟨i,hi,hc⟩ := mem_biUnion.mp hc
        exact (mem_filter.mp (sub hi)).2 hc
      have small := (hall s ind).trans (card_le_card subs)
      have four := (mem_powersetCard.mp hu).2
      omega
    have main := sum_le_sum rowbound
    rw [←mul_sum] at main
    have pal := arcs_cap G A dis size
    have mixed := sum_le_sum (s := univ) (fun i _ => need_edges G A dis size hall i)
    have budget := edge_budget G A neigh dis hall
    omega

lemma represents_of_counts (A : Row → Finset C) (data : List Nat) (e : C ≃ C)
    (h : ∀ t : Finset C, Fintype.card {i : V // (decode data i).map e.toEmbedding = t} =
      Fintype.card {j : Row // A j = t}) : Represents A data := by
  classical
  let f (t : Finset C) := Fintype.equivOfCardEq (h t)
  refine ⟨Equiv.ofFiberEquiv f,e,?_⟩
  intro i c
  have eq := Equiv.ofFiberEquiv_map f i
  change A (Equiv.ofFiberEquiv f i) = (decode data i).map e.toEmbedding at eq
  rw [eq]
  simp

end RamseyRowCertificate

namespace RamseyRowCertificate
open Finset SimpleGraph RamseyPalette
open scoped Classical

lemma columns (A : Row → Finset C) (h : Admissible A) :
    ((∑ i, (A i).card) = 49 → ∀ c, (fiber A c).card = 7) ∧
    ((∑ i, (A i).card) = 48 → ∃ w, (fiber A w).card = 6 ∧ ∀ c, c ≠ w → (fiber A c).card = 7) := by
  classical
  obtain ⟨_,_,_,cap,_,_⟩ := h
  let d (c : C) := 7 - (fiber A c).card
  have bal (c : C) : (fiber A c).card + d c = 7 := Nat.add_sub_of_le (cap c)
  have ss := sum_congr (s₁ := univ) rfl (fun c _ => bal c)
  rw [sum_add_distrib] at ss
  have cnt : (∑ c, (fiber A c).card) = ∑ i, (A i).card := by simpa using weighted A (fun _ => 1)
  rw [cnt] at ss
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ss
  constructor
  · intro eq c
    have le := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ c)
    have := bal c; omega
  · intro eq
    obtain ⟨w,hw⟩ : ∃ w, 0 < d w := by
      by_contra! none
      have z (c : C) : d c = 0 := Nat.eq_zero_of_le_zero (none c)
      simp [z,eq] at ss
    have ub := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ w)
    have base := bal w
    refine ⟨w,by omega,?_⟩
    intro c ne
    have outside := sum_erase_add univ d (mem_univ w)
    have sub := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_univ c⟩ : c ∈ univ.erase w)
    have := bal c
    omega

lemma small_palette (A : Row → Finset C) (ha : Admissible A) (u : Finset C) (hu : u.card ≤ 3) :
    (rows A u).card ≤ u.card := by
  obtain ⟨low,_,_,_,inter,_⟩ := ha
  have sub : (rows A u).biUnion A ⊆ u := by
    intro c h
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hi).2 mem
  apply (inter _ ?_).trans (card_le_card sub)
  intro i hi j hj _ d
  have ub := card_le_card (union_subset (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  rw [card_union_of_disjoint d] at ub
  have := low i; have := low j; omega

lemma pair_multiplicity (A : Row → Finset C) (ha : Admissible A) (u : Finset C) (hu : u.card = 2) :
    (univ.filter (fun i => A i = u)).card ≤ 2 := by
  have sub : univ.filter (fun i => A i = u) ⊆ rows A u := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hi).2 : A i = u).le⟩
  exact (card_le_card sub).trans (hu ▸ small_palette A ha u (by omega))

def multiplicity (A : Row → Finset C) (k : Nat) := (univ.filter (fun i => (A i).card = k)).card

lemma palette_numeric (A : Row → Finset C) (ha : Admissible A) :
    15*(pairs A).card + 8*multiplicity A 3 + 2*multiplicity A 4 ≤ 280 := by
  have table : ∀ s : Finset C, 2 ≤ s.card → 10*(if s.card = 2 then 1 else 0) +
      4*(if s.card = 3 then 1 else 0) + (if s.card = 4 then 1 else 0) = incid s := by decide +kernel
  have sums := sum_congr (s₁ := univ) rfl (fun i _ => table (A i) (ha.1 i))
  simp only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id] at sums
  have weighted : 10*(pairs A).card + 4*multiplicity A 3 + multiplicity A 4 = ∑ i, incid (A i) := by
    simpa [pairs,multiplicity] using sums
  have caps (u : Finset C) : (rows A u).card ≤ ((rows A u).card-4)+4 := by omega
  have all := sum_le_sum (s := palettes) (fun u _ => caps u)
  rw [incidence_sum,sum_add_distrib] at all
  simp only [sum_const,palette_count,nsmul_eq_mul] at all
  have bound := ha.2.2.2.2.2
  omega

end RamseyRowCertificate

namespace RamseyRowCertificate
open Finset
def rowCount (A : Row → Finset C) (p : Finset C) :=
  (univ.filter (fun i => A i = p)).card
end RamseyRowCertificate

namespace RamseyAtlas
abbrev C := Fin 7
def idx (i j : C) : Nat := (max i.val j.val)*((max i.val j.val)-1)/2 + min i.val j.val
def digit (p : Nat) (i : C) : C := Fin.ofNat 7 ((p >>> (3*i.val)) % 8)
def bits (b : C → Bool) : Nat :=
  (if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0) +
  (if b 3 then 8 else 0) + (if b 4 then 16 else 0) + (if b 5 then 32 else 0) +
  (if b 6 then 64 else 0)
theorem bits_spec (b : C → Bool) (i : C) : (bits b).testBit i = b i := by
  have t : ∀ a b c d e f g : Bool, ∀ i : Fin 7,
    (((if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) +
    (if d then 8 else 0) + (if e then 16 else 0) + (if f then 32 else 0) +
    (if g then 64 else 0) : Nat).testBit i) = ![a,b,c,d,e,f,g] i := by decide +kernel
  have eq : (![b 0,b 1,b 2,b 3,b 4,b 5,b 6] : Fin 7 → Bool) = b := by funext x; fin_cases x <;> rfl
  simpa only [bits,eq] using t (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) i

end RamseyAtlas

namespace RamseyShape
open Finset RamseyRowCertificate RamseyPalette
abbrev E := Fin 21
abbrev C := Fin 7
def ends : E → C × C := ![(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6)]
def pt (x : E) : Finset C := {(ends x).1,(ends x).2}
lemma pt_size : ∀ x : E, (pt x).card = 2 := by decide +kernel
lemma pt_unique : ∀ u : Finset C, u.card = 2 → ∃! x : E, pt x = u := by unfold ExistsUnique; decide +kernel
lemma edge_index : ∀ x : E, (ends x).1 ≠ (ends x).2 ∧ RamseyAtlas.idx (ends x).1 (ends x).2 = x.val := by decide +kernel

def inside (w : E → Nat) (u : Finset C) := ∑ x : E, if pt x ⊆ u then w x else 0
def total (w : E → Nat) := ∑ x : E, w x
def energy (w : E → Nat) := ∑ u ∈ palettes, (inside w u - 4)

structure Bounds (w : E → Nat) : Prop where
  perPair : ∀ x, w x ≤ 2
  perTriple : ∀ u : Finset C, u.card = 3 → inside w u ≤ 3
  lower : 14 ≤ total w
  upper : total w ≤ 19
  budget : 2*energy w ≤ 5*total w

def coord (A : Row → Finset C) (e : Equiv.Perm C) (x : E) := rowCount A ((pt x).map e.toEmbedding)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma coord_inside (A : Row → Finset C) (e : Equiv.Perm C) (u : Finset C) :
    inside (coord A e) u = (univ.filter (fun i => (A i).card = 2 ∧ A i ⊆ u.map e.toEmbedding)).card := by
  classical
  have term (x : E) : (if pt x ⊆ u then coord A e x else 0) =
      ∑ i : Row, if pt x ⊆ u ∧ (A i = (pt x).map e.toEmbedding) then 1 else 0 := by
    by_cases h : pt x ⊆ u <;> simp [h,coord,rowCount,sum_boole]
  unfold inside
  simp_rw [term]
  rw [sum_comm]
  rw [RamseyPalette.count_filter]
  apply sum_congr rfl
  intro i _
  by_cases hh : (A i).card = 2
  · let t := (A i).map e.symm.toEmbedding
    obtain ⟨x,hx,unique⟩ := pt_unique t (by simpa [t] using hh)
    have eq : (pt x).map e.toEmbedding = A i := by rw [hx]; ext c; simp [t]
    have ne (y : E) (h : A i = (pt y).map e.toEmbedding) : y = x := by
      apply unique
      rw [← hx]
      exact (Finset.map_injective e.toEmbedding) (h.symm.trans eq.symm)
    have sub : pt x ⊆ u ↔ A i ⊆ u.map e.toEmbedding := by rw [← eq, Finset.map_subset_map]
    rw [sum_eq_single x]
    · simp [eq,sub,hh]
    · intro y _ yx
      simp [show A i ≠ (pt y).map e.toEmbedding from fun h => yx (ne y h)]
    · simp
  · have no (x : E) : A i ≠ (pt x).map e.toEmbedding := by
      intro eq; apply hh; rw [eq,card_map,pt_size]
    simp [no,hh]

lemma coord_total (A : Row → Finset C) (e : Equiv.Perm C) : total (coord A e) = (pairs A).card := by
  have h := coord_inside A e univ
  simpa [inside,total,pairs] using h

lemma size_pair_count (A : Row → Finset C) (ha : Admissible A) : 14 ≤ (pairs A).card ∧ (pairs A).card ≤ 19 := by
  have each (i : Row) : 3 ≤ (A i).card + (if (A i).card = 2 then 1 else 0) ∧
      (A i).card + 5*(if (A i).card = 2 then 1 else 0) ≤ 7 := by
    have low := ha.1 i; have top := card_le_univ (A i); simp only [Fintype.card_fin] at top
    split <;> omega
  have lo := sum_le_sum (s := (univ : Finset Row)) (fun i _ => (each i).1)
  have hi := sum_le_sum (s := (univ : Finset Row)) (fun i _ => (each i).2)
  simp only [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,
    sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id] at lo hi
  have lower := ha.2.1; have upper := ha.2.2.1
  unfold pairs
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma coord_bounds (A : Row → Finset C) (ha : Admissible A) (e : Equiv.Perm C) : Bounds (coord A e) := by
  classical
  have sub (u : Finset C) : inside (coord A e) u ≤ (rows A (u.map e.toEmbedding)).card := by
    rw [coord_inside]
    apply card_le_card
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.2⟩
  have sum : (∑ u ∈ palettes, ((rows A (u.map e.toEmbedding)).card-4)) =
      ∑ u ∈ palettes, ((rows A u).card-4) := by
    apply sum_nbij (fun u : Finset C => u.map e.toEmbedding)
    · intro u hu; exact mem_powersetCard.mpr ⟨subset_univ _, (card_map _).trans (mem_powersetCard.mp hu).2⟩
    · intro a _ b _ eq; exact Finset.map_injective e.toEmbedding eq
    · intro b hb
      refine ⟨b.map e.symm.toEmbedding, mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans (mem_powersetCard.mp hb).2⟩,?_⟩
      ext x; simp
    · intro a _; rfl
  have pairCounts := size_pair_count A ha
  refine ⟨fun x => pair_multiplicity A ha _ (by simp [pt_size]),?_,by simpa [coord_total] using pairCounts.1,by simpa [coord_total] using pairCounts.2,?_⟩
  · intro u hu
    exact (sub u).trans ((small_palette A ha _ (by simp [hu])).trans (by simp [hu]))
  · have b := ha.2.2.2.2.2
    have le := sum_le_sum (s := palettes) (fun u _ => Nat.sub_le_sub_right (sub u) 4)
    rw [sum] at le
    unfold energy
    rw [coord_total]
    omega
end RamseyShape

namespace RamseyShape
open Finset RamseyAtlas RamseyRowCertificate
def apart (w : E → Nat) (x : E) (u : Finset C) := ∑ y : E, if y ≠ x ∧ pt y ⊆ u then w y else 0
lemma apart_add (w : E → Nat) (x : E) (u : Finset C) (h : pt x ⊆ u) :
    apart w x u + w x = inside w u := by
  have one : w x = ∑ y : E, (if y = x then w y else 0) := by simp
  unfold apart inside
  rw [one,←sum_add_distrib]
  apply sum_congr rfl
  intro y _; by_cases eq : y=x <;> simp [eq,h]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma split_pair (w : E → Nat) (x : E) (u : Finset C) :
    inside w u ≤ inside w (u \ pt x) + w x + ∑ c ∈ u \ pt x, apart w x (insert c (pt x)) := by
  have one : w x = ∑ y : E, (if y = x then w y else 0) := by simp
  unfold inside apart
  rw [one,sum_comm (s := u \ pt x),←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases sub : pt y ⊆ u
  · by_cases eq : y = x
    · subst y; simp [sub]
    by_cases sep : Disjoint (pt y) (pt x)
    · have h : pt y ⊆ u \ pt x := fun c hc => mem_sdiff.mpr ⟨sub hc,fun h => disjoint_left.mp sep hc h⟩
      simp [h,eq,sub]
    have geo : ∀ x y : E, y ≠ x → ¬ Disjoint (pt y) (pt x) → ∃ c ∈ pt y, c ∉ pt x ∧ pt y ⊆ insert c (pt x) := by decide +kernel
    obtain ⟨c,hc,miss,inc⟩ := geo _ _ eq sep
    have le := single_le_sum (f := fun z => if y ≠ x ∧ pt y ⊆ insert z (pt x) then w y else 0)
      (fun z _ => Nat.zero_le _) (mem_sdiff.mpr ⟨sub hc,miss⟩ : c ∈ u \ pt x)
    simp only [eq,ne_eq,not_false_eq_true,true_and,inc,if_true] at le
    simpa [sub,eq] using le.trans (Nat.le_add_left _ _)
  · simp [sub]

lemma split_double (w : E → Nat) (b : Bounds w) (x : E) (hx : w x = 2) (u : Finset C) :
    inside w u ≤ inside w (u \ pt x) + 2 + (u \ pt x).card := by
  have h (c) (hc : c ∈ u \ pt x) : apart w x (insert c (pt x)) ≤ 1 := by
    have cap := b.perTriple (insert c (pt x)) (by rw [card_insert_of_notMem (mem_sdiff.mp hc).2,pt_size])
    have eq := apart_add w x (insert c (pt x)) (subset_insert _ _)
    omega
  have s := sum_le_sum h
  simp only [sum_const,nsmul_eq_mul,Nat.mul_one,Nat.cast_id] at s
  have t := split_pair w x u
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma five_bound (w : E → Nat) (b : Bounds w) (u : Finset C) (five : u.card = 5) : inside w u ≤ 10 := by
  by_cases d : ∃ x : E, pt x ⊆ u ∧ w x = 2
  · obtain ⟨x,sub,hx⟩ := d
    have three : (u \ pt x).card = 3 := by rw [card_sdiff_of_subset sub,five,pt_size]
    have s := split_double w b x hx u
    have small := b.perTriple _ three
    omega
  · have each (x : E) (_ : x ∈ (univ : Finset E)) :
        (if pt x ⊆ u then w x else 0) ≤ (if pt x ⊆ u then 1 else 0) := by
      split <;> rename_i hh
      · have := b.perPair x; have no : w x ≠ 2 := fun eq => d ⟨x,hh,eq⟩; omega
      · omega
    have h := sum_le_sum each
    have table : ∀ u : Finset C, u.card = 5 → (∑ x : E, if pt x ⊆ u then 1 else 0 : Nat) = 10 := by decide +kernel
    exact h.trans (table u five).le

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem eighteen_simple (w : E → Nat) (b : Bounds w) (eighteen : total w = 18) : ∀ x, w x ≤ 1 := by
  intro x; by_contra! h
  have cap := b.perPair x
  have s := split_double w b x (by omega) univ
  have five : ((univ : Finset C) \ pt x).card = 5 := by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,pt_size]
  have low := five_bound w b _ five
  have eq : inside w univ = total w := by simp [inside,total]
  omega

def denseCodes : List Nat := [262143,507903,516095,524255,1048059]
end RamseyShape

namespace RamseyShape
open Finset RamseyAtlas RamseyRowCertificate
def rotIdx (p : Nat) (x : E) : E := Fin.ofNat 21 (idx (digit p (ends x).1) (digit p (ends x).2))
def holesOK (x y z : E) (s p : Nat) : Bool := denseCodes.contains s &&
  decide (∀ i j : C, digit p i = digit p j → i=j) &&
  decide (∀ t : E, (s.testBit t.val = false ↔ rotIdx p t ∈ ({x,y,z} : Finset E)))
def holeNorm (x y z : E) : Prop := ∃ s ∈ denseCodes, ∃ p, holesOK x y z s p = true
def lookupHole (tab : Array (Nat × Nat)) (x y z : E) :=
  let off := z.val*(z.val-1)*(z.val-2)/6 + y.val*(y.val-1)/2 + x.val
  tab[off]?.getD (0,0)
def checkHole (tab : Array (Nat × Nat)) (x y z : E) := !(x<y && y<z) ||
  let (s,p) := lookupHole tab x y z
  holesOK x y z s p
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem hole_norm_of_table (tab : Array (Nat × Nat))
    (ok : ∀ x y z : E, checkHole tab x y z = true) (x y z : E) (xy : x<y) (yz : y<z) : holeNorm x y z := by
  obtain ⟨s,p,hp⟩ : ∃ s p, lookupHole tab x y z = (s,p) := ⟨_,_,rfl⟩
  have hh := ok x y z
  simp [checkHole,xy,yz,hp] at hh
  exact ⟨s,by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).1,p,hh⟩

set_option maxHeartbeats 1500000 in
theorem compact_shape (norm : ∀ x y z : E, x<y → y<z → holeNorm x y z)
    (A : Row → Finset C) (ha : Admissible A) (hn : (pairs A).card = 18) :
    ∃ e : Equiv.Perm C, ∃ s ∈ denseCodes, ∀ x : E, coord A e x = (if s.testBit x.val then 1 else 0) := by
  classical
  let w := coord A (Equiv.refl C)
  have tot : total w = 18 := (coord_total A _).trans hn
  have cap := eighteen_simple w (coord_bounds A ha _) tot
  let zeros := (univ : Finset E).filter fun t => w t = 0
  have zz : zeros.card = 3 := by
    have ptw (t : E) : w t + (if w t=0 then 1 else 0) = 1 := by have := cap t; split <;> omega
    have sum := sum_congr (s₁ := univ) rfl (fun t _ => ptw t)
    simp only [sum_add_distrib,sum_boole,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one,Nat.cast_id] at sum
    change (∑ t, w t) = 18 at tot
    change (∑ t, w t) + zeros.card = _ at sum
    omega
  let f := zeros.orderIsoOfFin zz
  let x := (f 0).val; let y := (f 1).val; let z := (f 2).val
  have xy : x < y := f.strictMono (by decide : (0 : Fin 3)<1)
  have yz : y < z := f.strictMono (by decide : (1 : Fin 3)<2)
  have zero (t : E) : w t=0 ↔ t ∈ ({x,y,z} : Finset E) := by
    constructor
    · intro h
      have mem : t ∈ zeros := mem_filter.mpr ⟨mem_univ _,h⟩
      obtain ⟨q,hq⟩ := f.surjective ⟨t,mem⟩
      have eq := congrArg Subtype.val hq
      fin_cases q <;> simp_all [x,y,z]
    · intro h; simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact (mem_filter.mp (f 0).property).2
      · exact (mem_filter.mp (f 1).property).2
      · exact (mem_filter.mp (f 2).property).2
  obtain ⟨s,hs,p,good⟩ := norm x y z xy yz
  obtain ⟨b,rot⟩ := Bool.and_eq_true_iff.mp good
  have ii : ∀ i j : C, digit p i = digit p j → i = j := of_decide_eq_true (Bool.and_eq_true_iff.mp b).2
  let e := Equiv.ofBijective (digit p) (Finite.injective_iff_bijective.mp (fun _ _ h => ii _ _ h))
  have geo : ∀ a b : C, a ≠ b → pt (Fin.ofNat 21 (idx a b)) = {a,b} := by decide +kernel
  refine ⟨e,s,hs,?_⟩
  intro t
  have eq : coord A e t = w (rotIdx p t) := by
    have sets := geo (digit p (ends t).1) (digit p (ends t).2) (fun h => (edge_index t).1 (ii _ _ h))
    change rowCount A ((pt t).map e.toEmbedding) = rowCount A ((pt (rotIdx p t)).map (Equiv.refl C).toEmbedding)
    have rr : pt (rotIdx p t) = {digit p (ends t).1,digit p (ends t).2} := sets
    rw [rr]; apply congrArg (rowCount A)
    change ({(ends t).1,(ends t).2} : Finset C).map e.toEmbedding = _
    simp only [Finset.map_insert,Finset.map_singleton,Equiv.toEmbedding_apply,Equiv.refl_apply]
    rfl
  have spec : ∀ t : E, (s.testBit t.val = false ↔ rotIdx p t ∈ ({x,y,z} : Finset E)) := of_decide_eq_true rot
  have r := spec t
  have cc := cap (rotIdx p t)
  rw [eq]
  cases h : s.testBit t.val with
  | false =>
    rw [if_neg (by decide : ¬ false = true)]
    exact (zero _).mpr (r.mp h)
  | true =>
    rw [if_pos rfl]
    have ne : w (rotIdx p t) ≠ 0 := fun wz => Bool.noConfusion (h.symm.trans (r.mpr ((zero _).mp wz)))
    omega
end RamseyShape

namespace RamseyShape
def holeTable : Array (Nat × Nat) := #[(507903,560483), (262143,107436), (516095,46508), (516095,78764), (516095,275884), (262143,369068), (516095,340396), (507903,822626), (516095,107436), (516095,369068), (516095,537516), (516095,569772), (262143,627116), (516095,795564), (507903,855393), (516095,627116), (516095,827820), (516095,856492), (507903,859488), (262143,856492), (262143,140203), (516095,50603), (516095,82859), (262143,144298), (262143,144809), (524255,144501), (516095,51114), (524255,140917), (524255,370741), (516095,115626), (524255,136885), (516095,83881), (524255,628789), (516095,116137), (524255,858165), (516095,279979), (262143,401835), (516095,344491), (516095,280490), (524255,108661), (524255,402997), (262143,405930), (524255,406581), (262143,406952), (516095,377258), (524255,394933), (524255,624757), (516095,346024), (524255,854133), (516095,378280), (507903,1084762), (516095,140203), (516095,401835), (516095,144298), (516095,405930), (524255,1083061), (516095,541611), (516095,573867), (262143,659883), (524255,104629), (516095,542633), (524255,661045), (524255,362677), (524255,657013), (516095,575400), (524255,821429), (524255,668213), (262143,668073), (262143,668584), (516095,639401), (516095,639912), (516095,1057707), (507903,1117529), (516095,659883), (516095,144809), (524255,1115765), (516095,668073), (516095,1089963), (516095,1118635), (507903,1121624), (524255,1119797), (516095,406952), (516095,668584), (262143,1118635), (524255,71925), (524255,329973), (524255,559349), (516095,803754), (516095,804265), (524255,918645), (516095,836010), (524255,922677), (516095,837032), (262143,922026), (524255,926261), (516095,868777), (516095,869288), (262143,926121), (262143,926632), (516095,1061802), (516095,1062313), (524255,1148021), (507903,1150289), (516095,922026), (516095,926121), (516095,1094058), (524255,1152053), (516095,1095080), (516095,1151402), (507903,1154384), (516095,926632), (262143,1151402), (524255,1155637), (516095,1126825), (516095,1127336), (516095,1155497), (516095,1156008), (507903,1158472), (262143,1155497), (262143,1156008), (262143,172963), (516095,54691), (516095,86947), (262143,177058), (262143,177569), (524255,177268), (516095,55202), (524255,173684), (524255,371252), (516095,119714), (524255,169652), (516095,87969), (524255,629300), (516095,120225), (524255,858676), (262143,181146), (262143,181657), (524255,181363), (262143,182161), (524255,181874), (524255,181937), (516095,55706), (524255,174195), (524255,404019), (524255,178290), (524255,408114), (1048059,869190), (516095,152474), (524255,170163), (516095,88473), (524255,662067), (524255,178353), (1048059,1127238), (524255,670257), (516095,152985), (524255,1120819), (524255,170226), (524255,174321), (1048059,1155910), (516095,121233), (524255,924210), (524255,928305), (516095,153489), (524255,1153586), (524255,1157681), (516095,284067), (262143,434595), (516095,348579), (516095,284578), (524255,109172), (524255,435764), (262143,438690), (524255,439348), (262143,439712), (516095,381346), (524255,427700), (524255,625268), (516095,350112), (524255,854644), (516095,382368), (516095,285082), (524255,141939), (524255,436275), (524255,146034), (524255,440370), (1048059,873222), (262143,442778), (524255,443443), (262143,443800), (524255,443954), (262143,444304), (524255,444080), (516095,414106), (524255,428211), (524255,658035), (516095,350616), (1048059,1135302), (524255,440496), (524255,670320), (524255,1116787), (516095,415128), (524255,428274), (1048059,1168006), (524255,436464), (524255,920178), (516095,383376), (524255,928368), (524255,1149554), (516095,415632), (524255,1157744), (507903,1346842), (516095,172963), (516095,434595), (516095,177058), (516095,438690), (524255,1345204), (516095,181146), (516095,442778), (524255,1345715), (524255,1345778), (516095,545699), (516095,577955), (262143,692643), (524255,105140), (516095,546721), (524255,693812), (524255,363188), (524255,689780), (516095,579488), (524255,821940), (524255,700980), (262143,700833), (262143,701344), (516095,643489), (516095,644000), (524255,137907), (516095,547225), (524255,694323), (524255,146097), (1048059,1389318), (524255,702513), (524255,395955), (524255,690291), (516095,579992), (1048059,1393350), (524255,408240), (524255,702576), (524255,1084083), (524255,705075), (262143,704921), (262143,705432), (524255,706097), (524255,706160), (262143,706440), (516095,676249), (516095,676760), (1048059,1168454), (524255,690417), (524255,694512), (524255,920241), (524255,924336), (516095,645512), (524255,1149617), (524255,1153712), (516095,677768), (516095,1319843), (507903,1379609), (516095,692643), (516095,177569), (524255,1377908), (516095,700833), (516095,181657), (524255,1378419), (516095,704921), (524255,1378545), (516095,1352099), (516095,1380771), (507903,1383704), (524255,1381940), (516095,439712), (516095,701344), (524255,1382451), (516095,443800), (516095,705432), (524255,1382640), (262143,1380771), (524255,72436), (524255,330484), (524255,559860), (516095,807842), (516095,808353), (524255,951412), (516095,840098), (524255,955444), (516095,841120), (262143,954786), (524255,959028), (516095,872865), (516095,873376), (262143,958881), (262143,959392), (524255,137970), (524255,142065), (1048059,1417990), (516095,809361), (524255,956466), (524255,960561), (524255,396018), (1048059,1426054), (524255,404208), (524255,952434), (516095,842128), (524255,960624), (524255,1084146), (1048059,1426502), (524255,658161), (524255,662256), (524255,952497), (524255,956592), (516095,874888), (524255,1116913), (524255,1121008), (524255,967218), (524255,967729), (524255,967792), (262143,967057), (262143,967568), (262143,968072), (516095,938385), (516095,938896), (516095,939400), (516095,1323938), (516095,1324449), (524255,1410164), (507903,1412369), (516095,954786), (516095,958881), (516095,182161), (524255,1411186), (524255,1411249), (516095,967057), (516095,1356194), (524255,1414196), (516095,1357216), (516095,1413538), (507903,1416464), (516095,959392), (524255,1415218), (516095,444304), (524255,1415344), (516095,967568), (262143,1413538), (524255,1417780), (516095,1388961), (516095,1389472), (516095,1417633), (516095,1418144), (507903,1420552), (524255,1419313), (524255,1419376), (516095,706440), (516095,968072), (262143,1417633), (262143,1418144), (524255,72499), (524255,330547), (524255,559923), (524255,105266), (524255,109361), (1048059,1450694), (524255,363314), (1048059,1454726), (524255,371504), (524255,822066), (1048059,1455174), (524255,625457), (524255,629552), (524255,854833), (524255,858928), (516095,1069978), (516095,1070489), (524255,1213555), (516095,1070993), (524255,1214066), (524255,1214129), (516095,1102234), (524255,1217587), (516095,1103256), (524255,1218098), (516095,1103760), (524255,1218224), (262143,1216922), (524255,1221171), (516095,1135001), (516095,1135512), (524255,1222193), (524255,1222256), (516095,1136520), (262143,1221017), (262143,1221528), (524255,1225266), (524255,1225777), (524255,1225840), (516095,1167761), (516095,1168272), (516095,1168776), (262143,1225105), (262143,1225616), (262143,1226120), (516095,1328026), (516095,1328537), (524255,1442931), (516095,1329041), (524255,1443442), (524255,1443505), (507903,1445073), (516095,1216922), (516095,1221017), (516095,1225105), (516095,1360282), (524255,1446963), (516095,1361304), (524255,1447474), (516095,1361808), (524255,1447600), (516095,1446298), (507903,1449168), (516095,1221528), (516095,1225616), (262143,1446298), (524255,1450547), (516095,1393049), (516095,1393560), (524255,1451569), (524255,1451632), (516095,1394568), (516095,1450393), (516095,1450904), (507903,1453256), (516095,1226120), (262143,1450393), (262143,1450904), (524255,1454642), (524255,1455153), (524255,1455216), (516095,1425809), (516095,1426320), (516095,1426824), (516095,1454481), (516095,1454992), (516095,1455496), (507903,1457288), (262143,1454481), (262143,1454992), (262143,1455496), (262143,205667), (516095,58723), (516095,90979), (262143,209762), (262143,210273), (524255,210028), (516095,59234), (524255,206444), (524255,371756), (516095,123746), (524255,202412), (516095,92001), (524255,629804), (516095,124257), (524255,859180), (262143,213850), (262143,214361), (524255,214123), (262143,214865), (524255,214634), (524255,214697), (516095,59738), (524255,206955), (524255,404523), (524255,211050), (524255,408618), (1048059,869253), (516095,156506), (524255,202923), (516095,92505), (524255,662571), (524255,211113), (1048059,1127301), (524255,670761), (516095,157017), (524255,1121323), (524255,202986), (524255,207081), (1048059,1155973), (516095,125265), (524255,924714), (524255,928809), (516095,157521), (524255,1154090), (524255,1158185), (262143,217882), (262143,218393), (524255,218211), (262143,218897), (524255,218722), (524255,218785), (262143,219345), (524255,219226), (524255,219289), (524255,219345), (516095,60186), (524255,207459), (524255,437283), (524255,211554), (524255,441378), (1048059,873348), (524255,215642), (524255,445466), (1048059,1135491), (1048059,1168258), (516095,189210), (524255,203427), (516095,92953), (524255,695331), (524255,211617), (1048059,1389444), (524255,703521), (524255,215705), (1048059,1393539), (524255,707609), (1048059,1168769), (516095,189721), (524255,1383459), (524255,203490), (524255,207585), (1048059,1418116), (516095,125713), (524255,957474), (524255,961569), (524255,215761), (1048059,1426306), (1048059,1426817), (524255,969745), (516095,190225), (524255,1416226), (524255,1420321), (524255,203546), (524255,207641), (1048059,1450883), (524255,211729), (1048059,1454978), (1048059,1455489), (516095,158417), (524255,1219610), (524255,1223705), (524255,1227793), (516095,190673), (524255,1448986), (524255,1453081), (524255,1457169), (516095,288099), (262143,467299), (516095,352611), (516095,288610), (524255,109676), (524255,468524), (262143,471394), (524255,472108), (262143,472416), (516095,385378), (524255,460460), (524255,625772), (516095,354144), (524255,855148), (516095,386400), (516095,289114), (524255,142443), (524255,469035), (524255,146538), (524255,473130), (1048059,877317), (262143,475482), (524255,476203), (262143,476504), (524255,476714), (262143,477008), (524255,476840), (516095,418138), (524255,460971), (524255,658539), (516095,354648), (1048059,1139397), (524255,473256), (524255,670824), (524255,1117291), (516095,419160), (524255,461034), (1048059,1172101), (524255,469224), (524255,920682), (516095,387408), (524255,928872), (524255,1150058), (516095,419664), (524255,1158248), (516095,289562), (524255,175203), (524255,469539), (524255,179298), (524255,473634), (1048059,877380), (524255,183386), (524255,477722), (1048059,1139523), (1048059,1172290), (262143,479514), (524255,480291), (262143,480536), (524255,480802), (262143,481040), (524255,480928), (524255,481306), (262143,481488), (524255,481432), (524255,481488), (516095,450842), (524255,461475), (524255,691299), (516095,355096), (1048059,1401540), (524255,473760), (524255,703584), (1048059,1401603), (524255,477848), (524255,707672), (1048059,1168776), (524255,1379427), (516095,451864), (524255,461538), (1048059,1434244), (524255,469728), (524255,953442), (516095,387856), (524255,961632), (1048059,1434370), (524255,477904), (1048059,1426824), (524255,969808), (524255,1412194), (516095,452368), (524255,1420384), (524255,461594), (1048059,1467011), (524255,469784), (1048059,1467074), (524255,473872), (1048059,1455496), (524255,1215578), (516095,420560), (524255,1223768), (524255,1227856), (524255,1444954), (516095,452816), (524255,1453144), (524255,1457232), (507903,1608474), (516095,205667), (516095,467299), (516095,209762), (516095,471394), (524255,1607340), (516095,213850), (516095,475482), (524255,1607851), (524255,1607914), (516095,217882), (516095,479514), (524255,1608355), (524255,1608418), (524255,1608474), (516095,549731), (516095,581987), (262143,725347), (524255,105644), (516095,550753), (524255,726572), (524255,363692), (524255,722540), (516095,583520), (524255,822444), (524255,733740), (262143,733537), (262143,734048), (516095,647521), (516095,648032), (524255,138411), (516095,551257), (524255,727083), (524255,146601), (1048059,1651461), (524255,735273), (524255,396459), (524255,723051), (516095,584024), (1048059,1655493), (524255,408744), (524255,735336), (524255,1084587), (524255,737835), (262143,737625), (262143,738136), (524255,738857), (524255,738920), (262143,739144), (516095,680281), (516095,680792), (1048059,1172549), (524255,723177), (524255,727272), (524255,920745), (524255,924840), (516095,649544), (524255,1150121), (524255,1154216), (516095,681800), (524255,171171), (516095,551705), (524255,727587), (524255,179361), (1048059,1651524), (524255,735777), (524255,183449), (1048059,1655619), (524255,739865), (1048059,1172801), (524255,429219), (524255,723555), (516095,584472), (1048059,1659588), (524255,441504), (524255,735840), (1048059,1659651), (524255,445592), (524255,739928), (1048059,1172808), (524255,1346723), (524255,741923), (262143,741657), (262143,742168), (524255,742945), (524255,743008), (262143,743176), (524255,743449), (524255,743512), (262143,743624), (524255,743624), (516095,712985), (516095,713496), (1048059,1434692), (524255,723681), (524255,727776), (524255,953505), (524255,957600), (516095,649992), (1048059,1434881), (1048059,1434888), (524255,740040), (524255,969864), (524255,1412257), (524255,1416352), (516095,714504), (1048059,1467459), (524255,723737), (524255,727832), (1048059,1467585), (1048059,1467592), (524255,736008), (524255,1215641), (524255,1219736), (516095,682696), (524255,1227912), (524255,1445017), (524255,1449112), (516095,714952), (524255,1457288), (516095,1581923), (507903,1641241), (516095,725347), (516095,210273), (524255,1640044), (516095,733537), (516095,214361), (524255,1640555), (516095,737625), (524255,1640681), (516095,218393), (524255,1641059), (516095,741657), (524255,1641185), (524255,1641241), (516095,1614179), (516095,1642851), (507903,1645336), (524255,1644076), (516095,472416), (516095,734048), (524255,1644587), (516095,476504), (516095,738136), (524255,1644776), (524255,1645091), (516095,480536), (516095,742168), (524255,1645280), (524255,1645336), (262143,1642851), (524255,72940), (524255,330988), (524255,560364), (516095,811874), (516095,812385), (524255,984172), (516095,844130), (524255,988204), (516095,845152), (262143,987490), (524255,991788), (516095,876897), (516095,877408), (262143,991585), (262143,992096), (524255,138474), (524255,142569), (1048059,1680133), (516095,813393), (524255,989226), (524255,993321), (524255,396522), (1048059,1688197), (524255,404712), (524255,985194), (516095,846160), (524255,993384), (524255,1084650), (1048059,1688645), (524255,658665), (524255,662760), (524255,985257), (524255,989352), (516095,878920), (524255,1117417), (524255,1121512), (524255,999978), (524255,1000489), (524255,1000552), (262143,999761), (262143,1000272), (262143,1000776), (516095,942417), (516095,942928), (516095,943432), (524255,171234), (524255,175329), (1048059,1680196), (516095,813841), (524255,989730), (524255,993825), (524255,183505), (1048059,1688386), (1048059,1688897), (524255,1002001), (524255,429282), (1048059,1692292), (524255,437472), (524255,985698), (516095,846608), (524255,993888), (1048059,1692418), (524255,445648), (1048059,1688904), (524255,1002064), (524255,1346786), (1048059,1692740), (524255,691425), (524255,695520), (524255,985761), (524255,989856), (516095,879368), (1048059,1692929), (1048059,1692936), (524255,707784), (524255,1002120), (524255,1379553), (524255,1383648), (524255,1004066), (524255,1004577), (524255,1004640), (262143,1003793), (262143,1004304), (262143,1004808), (524255,1005585), (524255,1005648), (524255,1005704), (262143,1005704), (516095,975121), (516095,975632), (516095,976136), (1048059,1467970), (1048059,1468033), (1048059,1468040), (524255,985873), (524255,989968), (524255,994056), (524255,1215697), (524255,1219792), (524255,1223880), (516095,944776), (524255,1445073), (524255,1449168), (524255,1453256), (516095,977032), (516095,1586018), (516095,1586529), (524255,1672300), (507903,1674001), (516095,987490), (516095,991585), (516095,214865), (524255,1673322), (524255,1673385), (516095,999761), (516095,218897), (524255,1673826), (524255,1673889), (516095,1003793), (524255,1674001), (516095,1618274), (524255,1676332), (516095,1619296), (516095,1675618), (507903,1678096), (516095,992096), (524255,1677354), (516095,477008), (524255,1677480), (516095,1000272), (524255,1677858), (516095,481040), (524255,1677984), (516095,1004304), (524255,1678096), (262143,1675618), (524255,1679916), (516095,1651041), (516095,1651552), (516095,1679713), (516095,1680224), (507903,1682184), (524255,1681449), (524255,1681512), (516095,739144), (516095,1000776), (524255,1681953), (524255,1682016), (516095,743176), (516095,1004808), (524255,1682184), (262143,1679713), (262143,1680224), (524255,73003), (524255,331051), (524255,560427), (524255,105770), (524255,109865), (1048059,1712837), (524255,363818), (1048059,1716869), (524255,372008), (524255,822570), (1048059,1717317), (524255,625961), (524255,630056), (524255,855337), (524255,859432), (516095,1074010), (516095,1074521), (524255,1246315), (516095,1075025), (524255,1246826), (524255,1246889), (516095,1106266), (524255,1250347), (516095,1107288), (524255,1250858), (516095,1107792), (524255,1250984), (262143,1249626), (524255,1253931), (516095,1139033), (516095,1139544), (524255,1254953), (524255,1255016), (516095,1140552), (262143,1253721), (262143,1254232), (524255,1258026), (524255,1258537), (524255,1258600), (516095,1171793), (516095,1172304), (516095,1172808), (262143,1257809), (262143,1258320), (262143,1258824), (524255,171290), (524255,175385), (1048059,1712963), (524255,179473), (1048059,1717058), (1048059,1717569), (516095,1075921), (524255,1251866), (524255,1255961), (524255,1260049), (524255,429338), (1048059,1725059), (524255,437528), (1048059,1725122), (524255,441616), (1048059,1717576), (524255,1247834), (516095,1108688), (524255,1256024), (524255,1260112), (524255,1346842), (1048059,1725507), (524255,691481), (524255,695576), (1048059,1725633), (1048059,1725640), (524255,703752), (524255,1247897), (524255,1251992), (516095,1141448), (524255,1260168), (524255,1379609), (524255,1383704), (1048059,1726018), (1048059,1726081), (1048059,1726088), (524255,953617), (524255,957712), (524255,961800), (524255,1247953), (524255,1252048), (524255,1256136), (516095,1174152), (524255,1412369), (524255,1416464), (524255,1420552), (524255,1266202), (524255,1266713), (524255,1266776), (524255,1267217), (524255,1267280), (524255,1267336), (262143,1265873), (262143,1266384), (262143,1266888), (262143,1267336), (516095,1237201), (516095,1237712), (516095,1238216), (516095,1238664), (516095,1590106), (516095,1590617), (524255,1705067), (516095,1591121), (524255,1705578), (524255,1705641), (507903,1706705), (516095,1249626), (516095,1253721), (516095,1257809), (516095,219345), (524255,1706586), (524255,1706649), (524255,1706705), (516095,1265873), (516095,1622362), (524255,1709099), (516095,1623384), (524255,1709610), (516095,1623888), (524255,1709736), (516095,1708378), (507903,1710800), (516095,1254232), (516095,1258320), (524255,1710618), (516095,481488), (524255,1710744), (524255,1710800), (516095,1266384), (262143,1708378), (524255,1712683), (516095,1655129), (516095,1655640), (524255,1713705), (524255,1713768), (516095,1656648), (516095,1712473), (516095,1712984), (507903,1714888), (516095,1258824), (524255,1714713), (524255,1714776), (516095,743624), (524255,1714888), (516095,1266888), (262143,1712473), (262143,1712984), (524255,1716778), (524255,1717289), (524255,1717352), (516095,1687889), (516095,1688400), (516095,1688904), (516095,1716561), (516095,1717072), (516095,1717576), (507903,1718920), (524255,1718801), (524255,1718864), (524255,1718920), (516095,1005704), (516095,1267336), (262143,1716561), (262143,1717072), (262143,1717576), (524255,73059), (524255,331107), (524255,560483), (524255,105826), (524255,109921), (1048059,1745604), (524255,363874), (1048059,1749636), (524255,372064), (524255,822626), (1048059,1750084), (524255,626017), (524255,630112), (524255,855393), (524255,859488), (524255,138586), (524255,142681), (1048059,1745667), (524255,146769), (1048059,1749762), (1048059,1750273), (524255,396634), (1048059,1753731), (524255,404824), (1048059,1753794), (524255,408912), (1048059,1750280), (524255,1084762), (1048059,1754179), (524255,658777), (524255,662872), (1048059,1754305), (1048059,1754312), (524255,671048), (524255,1117529), (524255,1121624), (1048059,1754690), (1048059,1754753), (1048059,1754760), (524255,920913), (524255,925008), (524255,929096), (524255,1150289), (524255,1154384), (524255,1158472), (516095,1336090), (516095,1336601), (524255,1508451), (516095,1337105), (524255,1508962), (524255,1509025), (516095,1337553), (524255,1509466), (524255,1509529), (524255,1509585), (516095,1368346), (524255,1512483), (516095,1369368), (524255,1512994), (516095,1369872), (524255,1513120), (524255,1513498), (516095,1370320), (524255,1513624), (524255,1513680), (262143,1511706), (524255,1516067), (516095,1401113), (516095,1401624), (524255,1517089), (524255,1517152), (516095,1402632), (524255,1517593), (524255,1517656), (516095,1403080), (524255,1517768), (262143,1515801), (262143,1516312), (524255,1520162), (524255,1520673), (524255,1520736), (516095,1433873), (516095,1434384), (516095,1434888), (524255,1521681), (524255,1521744), (524255,1521800), (516095,1435784), (262143,1519889), (262143,1520400), (262143,1520904), (524255,1524250), (524255,1524761), (524255,1524824), (524255,1525265), (524255,1525328), (524255,1525384), (516095,1466577), (516095,1467088), (516095,1467592), (516095,1468040), (262143,1523921), (262143,1524432), (262143,1524936), (262143,1525384), (516095,1594138), (516095,1594649), (524255,1737827), (516095,1595153), (524255,1738338), (524255,1738401), (516095,1595601), (524255,1738842), (524255,1738905), (524255,1738961), (507903,1738961), (516095,1511706), (516095,1515801), (516095,1519889), (516095,1523921), (516095,1626394), (524255,1741859), (516095,1627416), (524255,1742370), (516095,1627920), (524255,1742496), (524255,1742874), (516095,1628368), (524255,1743000), (524255,1743056), (516095,1741082), (507903,1743056), (516095,1516312), (516095,1520400), (516095,1524432), (262143,1741082), (524255,1745443), (516095,1659161), (516095,1659672), (524255,1746465), (524255,1746528), (516095,1660680), (524255,1746969), (524255,1747032), (516095,1661128), (524255,1747144), (516095,1745177), (516095,1745688), (507903,1747144), (516095,1520904), (516095,1524936), (262143,1745177), (262143,1745688), (524255,1749538), (524255,1750049), (524255,1750112), (516095,1691921), (516095,1692432), (516095,1692936), (524255,1751057), (524255,1751120), (524255,1751176), (516095,1693832), (516095,1749265), (516095,1749776), (516095,1750280), (507903,1751176), (516095,1525384), (262143,1749265), (262143,1749776), (262143,1750280), (524255,1753626), (524255,1754137), (524255,1754200), (524255,1754641), (524255,1754704), (524255,1754760), (516095,1724625), (516095,1725136), (516095,1725640), (516095,1726088), (516095,1753297), (516095,1753808), (516095,1754312), (516095,1754760), (507903,1754760), (262143,1753297), (262143,1753808), (262143,1754312), (262143,1754760)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt0 : ∀ x y : E, checkHole holeTable x y 0 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt1 : ∀ x y : E, checkHole holeTable x y 1 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt2 : ∀ x y : E, checkHole holeTable x y 2 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt3 : ∀ x y : E, checkHole holeTable x y 3 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt4 : ∀ x y : E, checkHole holeTable x y 4 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt5 : ∀ x y : E, checkHole holeTable x y 5 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt6 : ∀ x y : E, checkHole holeTable x y 6 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt7 : ∀ x y : E, checkHole holeTable x y 7 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt8 : ∀ x y : E, checkHole holeTable x y 8 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt9 : ∀ x y : E, checkHole holeTable x y 9 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt10 : ∀ x y : E, checkHole holeTable x y 10 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt11 : ∀ x y : E, checkHole holeTable x y 11 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt12 : ∀ x y : E, checkHole holeTable x y 12 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt13 : ∀ x y : E, checkHole holeTable x y 13 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt14 : ∀ x y : E, checkHole holeTable x y 14 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt15 : ∀ x y : E, checkHole holeTable x y 15 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt16 : ∀ x y : E, checkHole holeTable x y 16 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt17 : ∀ x y : E, checkHole holeTable x y 17 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt18 : ∀ x y : E, checkHole holeTable x y 18 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt19 : ∀ x y : E, checkHole holeTable x y 19 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem holesAt20 : ∀ x y : E, checkHole holeTable x y 20 = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem normalized : ∀ x y z : E, x<y → y<z → holeNorm x y z := by
  apply hole_norm_of_table holeTable
  intro x y z; fin_cases z
  · exact holesAt0 x y
  · exact holesAt1 x y
  · exact holesAt2 x y
  · exact holesAt3 x y
  · exact holesAt4 x y
  · exact holesAt5 x y
  · exact holesAt6 x y
  · exact holesAt7 x y
  · exact holesAt8 x y
  · exact holesAt9 x y
  · exact holesAt10 x y
  · exact holesAt11 x y
  · exact holesAt12 x y
  · exact holesAt13 x y
  · exact holesAt14 x y
  · exact holesAt15 x y
  · exact holesAt16 x y
  · exact holesAt17 x y
  · exact holesAt18 x y
  · exact holesAt19 x y
  · exact holesAt20 x y
end RamseyShape

namespace RamseyShape
open RamseyAtlas RamseyRowCertificate Finset
abbrev Triple := Nat × Nat × Nat
def values (t : Triple) : List Nat := [t.1,t.2.1,t.2.2]
def tripleStep (c : C) (m : Nat) (t : Triple) : Triple :=
  ((if m.testBit 0 then 2^c.val else 0)+t.1,(if m.testBit 1 then 2^c.val else 0)+t.2.1,
   (if m.testBit 2 then 2^c.val else 0)+t.2.2)
def mass (m : Nat) := (if m.testBit 0 then 1 else 0)+(if m.testBit 1 then 1 else 0)+(if m.testBit 2 then 1 else 0 : Nat)
def make (l : List C) (F : C → Nat) := l.foldr (fun c t => tripleStep c (F c) t) (0,0,0)
def generate (degrees : C → Nat) : List C → List Triple
  | [] => [(0,0,0)]
  | c::cs => ((List.range 8).filter (fun m => decide (mass m = degrees c))).flatMap
      (fun m => (generate degrees cs).map (tripleStep c m))

theorem make_mem (l : List C) (F : C → Nat) (small : ∀ c, F c < 8) (deg : C → Nat)
    (matchDeg : ∀ c, mass (F c) = deg c) : make l F ∈ generate deg l := by
  induction l with
  | nil => simp [make,generate]
  | cons c cs ih =>
    exact List.mem_flatMap.mpr ⟨F c,List.mem_filter.mpr ⟨List.mem_range.mpr (small c),decide_eq_true (matchDeg c)⟩,
      List.mem_map.mpr ⟨make cs F,ih,rfl⟩⟩

def col (a b d : Bool) : Nat := (if a then 1 else 0)+(if b then 2 else 0)+(if d then 4 else 0)
theorem col_spec : ∀ a b d : Bool, col a b d < 8 ∧ (col a b d).testBit 0 = a ∧
    (col a b d).testBit 1 = b ∧ (col a b d).testBit 2 = d ∧
    mass (col a b d) = (if a then 1 else 0)+(if b then 1 else 0)+(if d then 1 else 0) := by decide +kernel

def bitSum (cs : List C) (f : C → Bool) := cs.foldr (fun c x => (if f c then 2^c.val else 0)+x) 0
theorem bitSum_all (f : C → Bool) : bitSum (List.finRange 7) f = bits f := by
  have t : ∀ a b c d e g h : Bool, bitSum (List.finRange 7) ![a,b,c,d,e,g,h] = bits ![a,b,c,d,e,g,h] := by decide +kernel
  have eq : (![f 0,f 1,f 2,f 3,f 4,f 5,f 6] : C → Bool) = f := by funext x; fin_cases x <;> rfl
  simpa only [eq] using t (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)
theorem make_cols (l : List C) (f g h : C → Bool) :
    make l (fun c => col (f c) (g c) (h c)) = (bitSum l f,bitSum l g,bitSum l h) := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    change tripleStep c _ (make cs _) = _
    rw [ih]
    simp only [tripleStep,(col_spec (f c) (g c) (h c)).2.1,(col_spec (f c) (g c) (h c)).2.2.1,
      (col_spec (f c) (g c) (h c)).2.2.2.1,bitSum,List.foldr_cons]

def pureCodes (s : Nat) : List Nat := ((List.finRange 21).filter (fun x => s.testBit x.val)).map
  (fun x => bits (fun c => decide (c ∈ pt x)))
def baseDegree (s : Nat) (c : C) := (pureCodes s).countP (fun n => n.testBit c.val)
def residual (s weak : Nat) (c : C) := 7-(if weak=c.val then 1 else 0)-baseDegree s c
def form (s : Nat) (t : Triple) := ((values t).insertionSort (· ≤ ·)) ++ pureCodes s
def largeEnough (t : Triple) := (values t).all fun m =>
  decide (3 ≤ ((List.finRange 7).filter fun c => m.testBit c.val).length)

theorem triple_generated (s weak : Nat) (f g h : C → Bool)
    (hd : ∀ c, (if f c then 1 else 0)+(if g c then 1 else 0)+(if h c then 1 else 0) = residual s weak c) :
    (bits f,bits g,bits h) ∈ generate (residual s weak) (List.finRange 7) := by
  have t := make_mem (List.finRange 7) (fun c => col (f c) (g c) (h c))
    (fun c => (col_spec _ _ _).1) (residual s weak) (fun c => (col_spec _ _ _).2.2.2.2.trans (hd c))
  simpa only [make_cols,bitSum_all] using t
end RamseyShape

namespace RamseyShape
open Finset RamseyAtlas RamseyRowCertificate
def colors (m : Nat) : Finset C := univ.filter (fun c => m.testBit c.val)
def mask (u : Finset C) : Nat := bits (fun c => decide (c ∈ u))
theorem colors_mask (u : Finset C) : colors (mask u) = u := by ext c; simp [colors,mask,bits_spec]
def family (l : List Nat) : Multiset (Finset C) := (l : Multiset Nat).map colors
def aligned (A : Row → Finset C) (e : Equiv.Perm C) (l : List Nat) : Prop :=
  (family l).map (fun u => u.map e.toEmbedding) = (univ : Finset Row).val.map A

lemma of_length (l : List Nat) (h : l.length = 21) :
    (univ : Finset V).val.map (decode l) = family l := by
  let f : V → Nat := fun i => l[i.val]?.getD 0
  have gen : List.ofFn f = l := by
    apply List.ext_getElem
    · simp [h]
    · intro i hi hj; rw [List.getElem_ofFn]; simp only [f,List.getElem?_eq_getElem hj,Option.getD_some]
  have list : (List.ofFn f : Multiset Nat) = (univ : Finset V).val.map f := by
    rw [List.ofFn_eq_map]
    have univ : ((List.finRange 21 : List V) : Multiset V) = (Finset.univ : Finset V).val := by decide +kernel
    change Multiset.map f ((List.finRange 21 : List V) : Multiset V) = _
    rw [univ]
  have ml : (l : Multiset Nat) = (univ : Finset V).val.map f := by rw [gen] at list; exact list
  unfold family
  rw [ml,Multiset.map_map]
  rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem aligned_rep (A : Row → Finset C) (e : Equiv.Perm C) (l : List Nat) (len : l.length = 21)
    (h : aligned A e l) : Represents A l := by
  apply represents_of_counts A l e
  intro u
  have eq := congrArg (Multiset.count u) h
  change Multiset.count u ((family l).map _) = _ at eq
  rw [←of_length l len,Multiset.map_map,Multiset.count_map,Multiset.count_map] at eq
  simpa only [Fintype.card_subtype,Function.comp_apply,←Finset.filter_val,Finset.card_def, eq_comm (a := u)] using eq

def relabel (p m : Nat) := bits (fun c => m.testBit (digit p c).val)
theorem color_relabel (p m : Nat) (f : Equiv.Perm C) (eq : ∀ c, f c = digit p c) :
    (colors (relabel p m)).map f.toEmbedding = colors m := by
  ext c
  simp [colors,relabel,bits_spec,←eq]

def witnessOK (src dst : List Nat) (p : Nat) : Bool :=
  decide (∀ i j : C, digit p i = digit p j → i=j) &&
    decide ((src.map (relabel p)).insertionSort (· ≤ ·) = dst.insertionSort (· ≤ ·))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem aligned_relabel (A : Row → Finset C) (e : Equiv.Perm C) (src dst : List Nat) (p : Nat)
    (h : aligned A e src) (ok : witnessOK src dst p = true) : ∃ f : Equiv.Perm C, aligned A f dst := by
  obtain ⟨inj,sort⟩ := Bool.and_eq_true_iff.mp ok
  have hi : ∀ i j : C, digit p i = digit p j → i=j := of_decide_eq_true inj
  let g := Equiv.ofBijective (digit p) (Finite.injective_iff_bijective.mp (fun _ _ h => hi _ _ h))
  have eq : ((src.map (relabel p) : List Nat) : Multiset Nat) = dst := by
    apply Quot.sound
    exact (List.perm_insertionSort _ _).symm.trans ((of_decide_eq_true sort) ▸ List.perm_insertionSort _ dst)
  have fam : (family dst).map (fun u => u.map g.toEmbedding) = family src := by
    unfold family
    rw [←eq]
    change ((src : Multiset Nat).map (relabel p) |>.map colors |>.map (fun u => u.map g.toEmbedding)) = _
    simp only [Multiset.map_map]
    congr 1; funext m; exact color_relabel p m g (fun _ => rfl)
  refine ⟨g.trans e,?_⟩
  unfold aligned at h ⊢
  rw [←fam,Multiset.map_map] at h
  simpa [Function.comp_def,Finset.map_map] using h
end RamseyShape

namespace RamseyShape
open RamseyRowCertificate RamseyAtlas

def Ruled (l : List Nat) : Prop := l.length = 21 ∧ ∀ G, Tri G → Compatible G (decode l) → ¬ Hall G (decode l)
def AllRows : List (List Nat) → Prop
  | [] => True
  | x :: xs => Ruled x ∧ AllRows xs
theorem ruled_mem (ls : List (List Nat)) (ok : AllRows ls) : ∀ l ∈ ls, Ruled l := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    intro l hl; rcases List.mem_cons.mp hl with rfl|m; exact ok.1; exact ih ok.2 l m

structure Link where
  a : Nat
  b : Nat
  c : Nat
  dst : Nat
  perm : Nat
deriving Inhabited
def Link.vals (l : Link) := [l.a,l.b,l.c]
def number (l : List Nat) := l.foldl (fun x y => 128*x+y) 0
def Link.key (l : Link) := (128*l.a+l.b)*128+l.c
inductive KeyTree where
  | entry (link : Link)
  | fork (split : Nat) (low high : KeyTree)

def leaf (a b c dst perm : Nat) : KeyTree := .entry ⟨a,b,c,dst,perm⟩

def KeyTree.pick (key : Nat) : KeyTree → Link
  | .entry link => link
  | .fork threshold low high =>
    if key ≤ threshold then low.pick key else high.pick key

def KeyTree.every (test : Link → Bool) : KeyTree → Bool
  | .entry link => test link
  | .fork _ low high => low.every test && high.every test

theorem KeyTree.pick_spec (tree : KeyTree) (test : Link → Bool)
    (checked : tree.every test = true) (key : Nat) : test (tree.pick key) = true := by
  induction tree with
  | entry link => exact checked
  | fork threshold low high il ih =>
    obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp checked
    unfold KeyTree.pick
    split
    · exact il hl
    · exact ih hh

def present (tree : KeyTree) (t : Triple) : Bool :=
  let v := (values t).insertionSort (· ≤ ·)
  decide ((tree.pick (number v)).vals = v)
def goodLink (rows : Array (List Nat)) (s : Nat) (l : Link) : Bool :=
  decide (l.dst < rows.size) && witnessOK (l.vals ++ pureCodes s) (rows[l.dst]?.getD []) l.perm

theorem dispatch (rows : Array (List Nat)) (tree : KeyTree) (s : Nat)
    (all : tree.every (goodLink rows s) = true)
    (A : Row → Finset C) (e : Equiv.Perm C) (t : Triple)
    (src : aligned A e (form s t)) (ok : present tree t = true) :
    ∃ r ∈ rows, ∃ f : Equiv.Perm C, aligned A f r := by
  let link := tree.pick (number ((values t).insertionSort (· ≤ ·)))
  have equal : link.vals = (values t).insertionSort (· ≤ ·) := of_decide_eq_true ok
  obtain ⟨dest,rename⟩ := Bool.and_eq_true_iff.mp (tree.pick_spec _ all (number ((values t).insertionSort (· ≤ ·))))
  have bd : link.dst < rows.size := of_decide_eq_true dest
  change witnessOK (link.vals ++ pureCodes s) (rows[link.dst]?.getD []) link.perm = true at rename
  have rr : witnessOK (form s t) rows[link.dst] link.perm = true := by simpa [form,equal,bd] using rename
  exact ⟨rows[link.dst],Array.getElem_mem bd,aligned_relabel A e _ _ _ src rr⟩
def coversWeak (s weak : Nat) (links : KeyTree) : Bool :=
  (generate (residual s weak) (List.finRange 7)).all fun t => !largeEnough t || present links t
theorem fromWeak (s weak : Nat) (links : KeyTree) (t : Triple)
    (all : coversWeak s weak links = true) (mem : t ∈ generate (residual s weak) (List.finRange 7))
    (large : largeEnough t = true) : present links t = true := by
  have := List.all_eq_true.mp all t mem
  simpa [large] using this
end RamseyShape

namespace RamseyShape
open Finset RamseyAtlas RamseyRowCertificate RamseyPalette
lemma pure_family (s : Nat) : family (pureCodes s) =
    ((univ : Finset E).filter fun x => s.testBit x.val).val.map pt := by
  have full : ((List.finRange 21 : List E) : Multiset E) = (univ : Finset E).val := by decide +kernel
  have fil : ((List.finRange 21).filter (fun x => s.testBit x.val) : Multiset E) =
      ((univ : Finset E).filter fun x => s.testBit x.val).val := by
    rw [Finset.filter_val,←full,Multiset.filter_coe]; simp
  unfold family pureCodes
  change (((List.finRange 21).filter (fun x => s.testBit x.val) : Multiset E).map (fun x => mask (pt x)) |>.map colors) = _
  rw [fil,Multiset.map_map]; simp [Function.comp_def,colors_mask]

lemma pure_align (A : Row → Finset C) (e : Equiv.Perm C) (s : Nat)
    (weights : ∀ x : E, coord A e x = (if s.testBit x.val then 1 else 0)) :
    (family (pureCodes s)).map (fun u => u.map e.toEmbedding) = (pairs A).val.map A := by
  classical
  rw [pure_family,Multiset.map_map]
  apply Multiset.ext.mpr; intro u
  simp only [Multiset.count_map,Function.comp_apply,← Finset.filter_val,← Finset.card_def]
  by_cases two : u.card = 2
  · obtain ⟨x,hx,uniq⟩ := pt_unique (u.map e.symm.toEmbedding) (by simpa using two)
    have eq : (pt x).map e.toEmbedding = u := by rw [hx]; ext c; simp
    have test (y : E) : u = (pt y).map e.toEmbedding ↔ y = x := by
      refine ⟨fun h => uniq _ ?_,fun h => h ▸ eq.symm⟩
      rw [←hx]; exact Finset.map_injective e.toEmbedding (h.symm.trans eq.symm)
    simp_rw [test]
    have right : (pairs A).filter (fun i => u = A i) = univ.filter (fun i => A i = u) := by
      ext i
      by_cases h : A i = u <;> simp [pairs,h,eq_comm (a := u),two]
    rw [right]
    have counts := weights x
    unfold coord rowCount at counts
    rw [eq] at counts
    rw [counts]
    have filtered : ((univ.filter (fun y : E => s.testBit y.val)).filter (fun y => y=x)) =
        (if s.testBit x.val then {x} else ∅) := by
      ext y; by_cases eq : y=x <;> by_cases yes : s.testBit x.val = true <;> simp [eq,yes]
    rw [filtered]; split <;> simp
  · have no (x : E) : u ≠ (pt x).map e.toEmbedding := fun h => two (by simp [h,pt_size])
    have empty : ((pairs A).filter (fun i => u = A i)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi; obtain ⟨hp,eq⟩ := (mem_filter.mp hi)
      exact two (eq ▸ (mem_filter.mp hp).2)
    simp [no,empty]

lemma degree_aligned (A : Row → Finset C) (e : Equiv.Perm C) (src : List Nat) (al : aligned A e src) (c : C) :
    src.countP (fun n => n.testBit c.val) = (fiber A (e c)).card := by
  have v := congrArg (Multiset.countP (fun z : Finset C => e c ∈ z)) al
  change Multiset.countP _ ((family src).map _) = _ at v
  have lhs (n : Nat) : e c ∈ (colors n).map e.toEmbedding ↔ n.testBit c.val = true := by simp [colors]
  have left (l : List Nat) : Multiset.countP (fun z : Finset C => e c ∈ z)
      ((family l).map (fun u => u.map e.toEmbedding)) = l.countP (fun n => n.testBit c.val) := by
    induction l with
    | nil => rfl
    | cons n l ih =>
      change Multiset.countP _ (((colors n).map e.toEmbedding) ::ₘ (family l).map _) = _
      rw [Multiset.countP_cons,List.countP_cons]
      rw [ih]
      by_cases yes : n.testBit c.val = true
      · rw [if_pos ((lhs n).mpr yes),if_pos yes]
      · rw [if_neg (fun h => yes ((lhs n).mp h)),if_neg yes]
  rw [left] at v
  rw [Multiset.countP_map,← Finset.filter_val] at v
  exact v

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
lemma mask_card : ∀ u : Finset C, ((List.finRange 7).filter fun c => (mask u).testBit c.val).length = u.card := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem realize (A : Row → Finset C) (ha : Admissible A) (hn : (pairs A).card = 18) (e : Equiv.Perm C)
    (s : Nat) (weights : ∀ x : E, coord A e x = (if s.testBit x.val then 1 else 0)) :
    ∃ weak : Fin 8, ∃ t ∈ generate (residual s weak.val) (List.finRange 7),
      largeEnough t = true ∧ aligned A e (form s t) := by
  classical
  let rest := univ.filter (fun i : Row => (A i).card ≠ 2)
  have hc : rest.card = 3 := by
    have eq := card_filter_add_card_filter_not (s := (univ : Finset Row)) (fun i => (A i).card = 2)
    change (pairs A).card + rest.card = _ at eq
    simp only [card_univ,Fintype.card_option,Fintype.card_fin] at eq
    omega
  obtain ⟨i,j,k,restEq⟩ := Multiset.card_eq_three.mp hc
  let B (i : Row) := (A i).map e.symm.toEmbedding
  let f (i : Row) (c : C) := decide (c ∈ B i)
  let t : Triple := (mask (B i),mask (B j),mask (B k))
  have split : (pairs A).val + rest.val = (univ : Finset Row).val := by
    simpa only [pairs,rest,Finset.filter_val] using Multiset.filter_add_not (fun z : Row => (A z).card = 2) (univ : Finset Row).val
  have al : aligned A e (form s t) := by
    have sorted : ((((values t).insertionSort (· ≤ ·)) : List Nat) : Multiset Nat) = values t := Quot.sound (List.perm_insertionSort _ _)
    unfold aligned form family
    change ((↑(((values t).insertionSort (· ≤ ·))) + (pureCodes s : Multiset Nat)).map colors |>.map _) = _
    rw [sorted,Multiset.map_add,Multiset.map_add]
    change _ + (family (pureCodes s)).map _ = _
    rw [pure_align A e s weights,←split,Multiset.map_add,add_comm]
    congr 1
    rw [restEq]
    have back (z : Row) : (B z).map e.toEmbedding = A z := by ext c; simp [B]
    simp [values,t,colors_mask,back]
    rfl
  have big (a : Row) (hm : a ∈ rest.val) : 3 ≤ (B a).card := by
    have ne := (mem_filter.mp (show a ∈ rest from hm)).2
    have lo := ha.1 a
    simp [B]; omega
  have bi := big i (restEq ▸ (by simp))
  have bj := big j (restEq ▸ (by simp))
  have bk := big k (restEq ▸ (by simp))
  have large : largeEnough t = true := by simpa [largeEnough,values,t,mask_card] using And.intro bi ⟨bj,bk⟩
  have column (c : C) : (if f i c then 1 else 0)+(if f j c then 1 else 0)+(if f k c then 1 else 0)+baseDegree s c =
      (fiber A (e c)).card := by
    have rr := degree_aligned A e (form s t) al c
    have sorted := (List.perm_insertionSort (· ≤ ·) (values t)).countP_eq (p := fun n => n.testBit c.val)
    unfold form at rr
    rw [List.countP_append,sorted] at rr
    simp only [values,t,List.countP_cons,List.countP_nil,mask,bits_spec] at rr
    unfold f baseDegree; split_ifs at * <;> simp_all <;> omega
  have finish (weak : Fin 8) (hs : ∀ c : C, (fiber A (e c)).card = 7-(if weak.val = c.val then 1 else 0)) :
      t ∈ generate (residual s weak.val) (List.finRange 7) := by
    apply triple_generated s weak.val (f i) (f j) (f k)
    intro c; have h := column c; rw [hs] at h; unfold residual; omega
  by_cases full : (∑ i, (A i).card) = 49
  · refine ⟨7,t,finish 7 (fun c => ?_),large,al⟩
    have := (columns A ha).1 full (e c)
    have ne : (7 : Fin 8).val ≠ c.val := by have := c.isLt; omega
    change _ = 7 - (if (7:Fin 8).val = c.val then 1 else 0); rw [if_neg ne]; exact this
  · have lo := ha.2.1; have hi := ha.2.2.1
    obtain ⟨w,weak,other⟩ := (columns A ha).2 (by omega)
    let ix : Fin 8 := ⟨(e.symm w).val,by have := (e.symm w).isLt; omega⟩
    refine ⟨ix,t,finish ix (fun c => ?_),large,al⟩
    by_cases eq : e c = w
    · have h : ix.val = c.val := by simp [ix,←eq]
      simp [h,eq,weak]
    · have h : ix.val ≠ c.val := fun z => eq (by have p : e.symm w = c := Fin.ext z; rw [←p]; simp)
      simp [h,other _ eq]
end RamseyShape

open RamseyRowCertificate
namespace TripleProof000
def row0 : List Nat := [67,120,124,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no0 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row0)) : ¬ Hall G (decode row0) := excluded (data := [786441]) (fuel := 2) (by decide +kernel) G ht hc
def row1 : List Nat := [71,120,120,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no1 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row1)) : ¬ Hall G (decode row1) := excluded (data := [270918]) (fuel := 2) (by decide +kernel) G ht hc
def row2 : List Nat := [73,112,126,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no2 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row2)) : ¬ Hall G (decode row2) := excluded (data := [270941]) (fuel := 2) (by decide +kernel) G ht hc
def row3 : List Nat := [73,114,124,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no3 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row3)) : ¬ Hall G (decode row3) := excluded (data := [270933]) (fuel := 2) (by decide +kernel) G ht hc
def row4 : List Nat := [73,118,120,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no4 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row4)) : ¬ Hall G (decode row4) := excluded (data := [270917]) (fuel := 2) (by decide +kernel) G ht hc
def row5 : List Nat := [3,5,6,17,18,20,33,34,36,48,9,10,12,24,40,65,66,68,112,75,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no5 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row5)) : ¬ Hall G (decode row5) := excluded (data := [1606731,560129,592897,295496,10896,19088,328336,9800,17992,1319712,1327904,394016,1446176,31,17730,20802,196996,47,574531,558105,98329,608385,18820,164162,20868,199,9258,12330,217,196660,391,10293,600085,9241,10265,566281,98497,55,608389,591897,98329,574529]) (fuel := 43) (by decide +kernel) G ht hc
def row6 : List Nat := [75,116,120,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no6 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row6)) : ¬ Hall G (decode row6) := excluded (data := [1083654]) (fuel := 2) (by decide +kernel) G ht hc
def row7 : List Nat := [79,112,120,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no7 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row7)) : ¬ Hall G (decode row7) := excluded (data := [200710]) (fuel := 2) (by decide +kernel) G ht hc
def row8 : List Nat := [88,104,119,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no8 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row8)) : ¬ Hall G (decode row8) := excluded (data := [70087]) (fuel := 2) (by decide +kernel) G ht hc
def row9 : List Nat := [3,6,5,10,9,12,34,33,36,40,18,17,20,24,48,66,65,68,105,88,118]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no9 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row9)) : ¬ Hall G (decode row9) := excluded (data := [1378453,566280,328336,854160,797200,811536,862224,667680,31,17730,20802,1098818,295001,98329,360593,1200386,393524,3097,9241,163847,12340,55,199,1606730,1708322,327,3079,618,810,1581610,98311,196615,795161,9241,10265,1704490,1184546,202756,6151,591895,1581610,98311,196615,10263,795161,9241,10265,1184546,10292,12340,394020,1603072,1184007,3079,618,810,1581610,98311,196615,9241,10265,1321349,1378693,591895,98311,1581610,196615,10263,9241,10265,795188,295497,1603072,1581610,5127,6151,9241,10265,618,810,6533,1378693,327833,13323,98311,1321349,391,327831,618,810,1581610,9258,12330,663,3079,5127,13090,9243,10265,1184546,163847,1509509,12342,1082690,330132,163847,9243,10265,1184546,1120389,219,327833,295113,1086531,12311,9419,698,12342,10292,3265,18625,438,694,1082954,6151,13090,10263,163847,1184546,603,667,295497,163847,9243,1411205,795161,10265,6532,1116295,98311,196615,9241,10265,618,810,10292,3265,18625,1200418,12340,6532,18820,1860136]) (fuel := 154) (by decide +kernel) G ht hc
def row10 : List Nat := [89,106,116,3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no10 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row10)) : ¬ Hall G (decode row10) := excluded (data := [270923,541835,270933,1083669,266817,541862,1083686,606338,1214468,5323,525515,73931,270539,786635,787595,200899,1050961,1311057,1311313,672806,672898,401941,248,401985,262857,802954,218118,336449,249862,152706,1081762,303636,794699,787017,203269,209413,201281,1050961,1311057,1311313,336449,272917,527529,540874,543780,78019,24778,549002,545922,200899,1050961,1311057,1311313,52260,150564,1081714,543780,141845,272917,203013,203269,787017,401985,335947,82122,786635,204875,1310776,102694,114982,1147174,245798,401941,401985,70115,1311321,203269,1345556,656523,1050961,543780,794699,787017,203269,1313045,272917,1313301,209413,264785,543780,70851,1737,263753,335947,336449,9419,136387,1050961,663045,1311057,1311313,1118659,1147174,672806,1049066,1589418,249862,1607716,208963,467011,802954,249862,1081762,303636,270539,78019,24778,549002,545922,136387,660611,401941,663045,1050961,467011,69835,529547,4809,12491,786635,136331,1310776,1572920,6933,71957,1054997,137749,6745,7705,672806,401985,1311321,1311057,1049066,233734,1607716,1081762,1573282,1589410,43540,166420,1051057,1083924,149000,794699,208963,145925,209413,787017,549002]) (fuel := 161) (by decide +kernel) G ht hc
def row11 : List Nat := [49,112,126,3,5,6,9,10,12,17,18,20,24,33,34,36,40,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no11 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row11)) : ¬ Hall G (decode row11) := excluded (data := [139779]) (fuel := 2) (by decide +kernel) G ht hc
def row12 : List Nat := [49,114,124,3,5,6,9,10,12,17,18,20,24,33,34,36,40,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no12 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row12)) : ¬ Hall G (decode row12) := excluded (data := [139787]) (fuel := 2) (by decide +kernel) G ht hc
def row13 : List Nat := [12,5,9,6,10,3,20,24,17,18,36,40,33,34,68,72,65,66,51,112,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no13 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row13)) : ¬ Hall G (decode row13) := excluded (data := [1590337,1380646,267040,271136,856352,47,55,199,327,9241,10265,3079,5127,270905,601,665,1188377,463136,12327,1091729,49159,98311,1151238,272532,1074249,1098819,1083589,49345,98630,1606084,98692,1974808,803914,1622338,680456,1070147,87042,692,81962,217,6197,12345,1606344,9259,12331,270890,271434,264852,272944,10896,49159,1084049,559760,1904902,803914,542280,1069127,86023,1134854,87042,98356,1098817,1617408,98311,1066569,1204760,542280,1904902,821396,148040,157192,163892,1098819,58379,62467,1087637,217,1066185,1099905,266598,1151238,362,6151,270905,601,665,1188377,463136,266535,601,665,807,3079,1084049,49159,98311,1151238,264852,1066569,1098819,1084549,52225,103430,1612804,104452,1974808,803914,1627138,148040,163892,363,49177,163865,993,263274,49159,1084049,164496,147498,196650,98692,1221144,363,825,266538,263498,3097,104580,98311,1083655,363,3097,10265,467488,208928,147481,163865,1151238,1084049,164497,147499,5162,12330,196650,98692,825,266538,263498,3097,9241,268436,266660,467488,208928,147481,163865,1151238,1098819,52227,163893,1197129,268582,1382662,264596,6532,266538,49177,1066307,1098827,52227,49195,3097,81962,619,811,270890,263754,3079,272532,271024,10896,49159,1091729,567440,1904902,803914,926280,163892,1083585,174096,98311,1073737,1204760,156232,163892,1098819,49739,49987,1083797,3097,1068105,49857,267558,1151238,5162,1118471,5127,6151,49159,363,5163,5443,1066307,437,3097,6533,1083781,217,6197,665,1082521,9241,467488,820,263754,1084049,266548,217,6533,1087621,1083481,49241,3097,10265,467488,267554,156680,163892,1098817,1087621,217,6197,665,1084545,437,49177,1083781,52225,1070147,266594,148040,163892,1083585,6197,49177,1083781,1085829,49345,12330,1091729,267338,272532,270952,9800,692,3265,6197,217,601,467488,810,1084049,266538,263498,264852,271912,9800,10292,3265,437,3097,9241,467488,1085703,174096,147498,196650,363,180235,49177,1221144,1087621,104452,1083545,5163,3097,10265,12330,267338,272532,270952,9800,1098827,54283,1598144,810,266538,263498,1098819,1084545,52225,272944,1083781,98692,164496,147498,196650,217,665,197408,174096,467488,10393,363,9241,810,10896,391,9241,10265,1083527,5127,270905,601,665,1188377,463136,12327,49159,1091729,174096,147498,196650,104452,1221144,5163,12345,266538,267338,217,100740,98311,1085575,5163,217,665,197408,147481,163865,1151238,1091729,174097,147499,362,810,196650,104452,12345,266538,267338,217,601,264596,268580,197408,147481,163865,98694,1151238,49347,1098819,163893,1197129,266662,1380742,268436,6532,362,810,1084049,266538,49177,1070147,1098827,49347,49195,217,81962,271434,3079,6151,270905,601,665,1188377,463136]) (fuel := 407) (by decide +kernel) G ht hc
end TripleProof000

open RamseyRowCertificate
namespace TripleProof001
def row14 : List Nat := [51,116,120,3,5,6,9,10,12,17,18,20,24,33,34,36,40,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no14 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row14)) : ¬ Hall G (decode row14) := excluded (data := [559366]) (fuel := 2) (by decide +kernel) G ht hc
def row15 : List Nat := [55,112,120,3,5,6,9,10,12,17,18,20,24,33,34,36,40,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no15 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row15)) : ¬ Hall G (decode row15) := excluded (data := [1118214]) (fuel := 2) (by decide +kernel) G ht hc
def row16 : List Nat := [63,112,112,3,5,6,9,10,12,17,18,20,24,33,34,36,40,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no16 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row16)) : ¬ Hall G (decode row16) := excluded (data := [139782]) (fuel := 2) (by decide +kernel) G ht hc
def row17 : List Nat := [112,112,119,3,5,6,9,10,12,17,18,20,24,33,34,36,40,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no17 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row17)) : ¬ Hall G (decode row17) := excluded (data := [139779]) (fuel := 2) (by decide +kernel) G ht hc
def row18 : List Nat := [112,112,127,3,5,6,9,10,12,17,18,20,24,33,34,36,40,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no18 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row18)) : ¬ Hall G (decode row18) := excluded (data := [139779]) (fuel := 2) (by decide +kernel) G ht hc
def row19 : List Nat := [112,113,118,3,5,6,9,10,12,17,18,20,24,33,34,36,40,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no19 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row19)) : ¬ Hall G (decode row19) := excluded (data := [139779]) (fuel := 2) (by decide +kernel) G ht hc
def row20 : List Nat := [112,113,126,3,5,6,9,10,12,17,18,20,24,33,34,36,40,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no20 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row20)) : ¬ Hall G (decode row20) := excluded (data := [139779]) (fuel := 2) (by decide +kernel) G ht hc
def row21 : List Nat := [112,115,124,3,5,6,9,10,12,17,18,20,24,33,34,36,40,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no21 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row21)) : ¬ Hall G (decode row21) := excluded (data := [139787,559365,139870,559414,376,440,559159,279719,1118407,139863]) (fuel := 11) (by decide +kernel) G ht hc
def row22 : List Nat := [113,114,116,3,5,6,9,10,12,17,18,20,24,33,34,36,40,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no22 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row22)) : ¬ Hall G (decode row22) := excluded (data := [139787]) (fuel := 2) (by decide +kernel) G ht hc
def row23 : List Nat := [113,114,124,3,5,6,9,10,12,17,18,20,24,33,34,36,40,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no23 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row23)) : ¬ Hall G (decode row23) := excluded (data := [139787]) (fuel := 2) (by decide +kernel) G ht hc
def row24 : List Nat := [35,120,124,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no24 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row24)) : ¬ Hall G (decode row24) := excluded (data := [24585]) (fuel := 2) (by decide +kernel) G ht hc
def row25 : List Nat := [39,120,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no25 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row25)) : ¬ Hall G (decode row25) := excluded (data := [139846]) (fuel := 2) (by decide +kernel) G ht hc
def row26 : List Nat := [41,112,126,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no26 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row26)) : ¬ Hall G (decode row26) := excluded (data := [139869]) (fuel := 2) (by decide +kernel) G ht hc
def row27 : List Nat := [41,114,124,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no27 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row27)) : ¬ Hall G (decode row27) := excluded (data := [139861]) (fuel := 2) (by decide +kernel) G ht hc
def row28 : List Nat := [41,118,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no28 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row28)) : ¬ Hall G (decode row28) := excluded (data := [139845]) (fuel := 2) (by decide +kernel) G ht hc
def row29 : List Nat := [43,112,124,5,6,3,12,9,10,20,17,18,24,36,33,34,48,68,65,66,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no29 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row29)) : ¬ Hall G (decode row29) := excluded (data := [73223,279725,16801,33185,139846,78342,205318,345090,624642,279695,559383,89095,105479,279715,249,377,8313,16617,6513,35185,5353,5601,6625,21665,49209,39201,559395,441,123911,36129,8537,559395,249,8313,16617,6513,35185,6625,21665,49209,5353,72737,393272,1315207,1315975,108807,72454,267910,100880,117767,124935,19617,8409,279715,377,8313,16617,33137,5353,5601,39201,49209,6513,72737,393272,655416,1577351,91271,1579271,71302,107032,377,279715,441,33081,8537,108567,83105,393272,122903,72214,89095,21665,24745,3489,123911,72833,786849,100657,1573281,802977,104705,1053133,283789,401464,91151,655416,83105,802985,786849,100641,122895,71182,105479,39201,8313,559395,24633,24745,41265,3489,124935,72961,786849,567319,441,83113,1311137,819489,87169,1053141,563477,663608]) (fuel := 124) (by decide +kernel) G ht hc
def row30 : List Nat := [43,116,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no30 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row30)) : ¬ Hall G (decode row30) := excluded (data := [559366]) (fuel := 2) (by decide +kernel) G ht hc
def row31 : List Nat := [47,112,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no31 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row31)) : ¬ Hall G (decode row31) := excluded (data := [73223]) (fuel := 2) (by decide +kernel) G ht hc
def row32 : List Nat := [49,104,126,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no32 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row32)) : ¬ Hall G (decode row32) := excluded (data := [139869]) (fuel := 2) (by decide +kernel) G ht hc
def row33 : List Nat := [49,106,124,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no33 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row33)) : ¬ Hall G (decode row33) := excluded (data := [139861]) (fuel := 2) (by decide +kernel) G ht hc
def row34 : List Nat := [49,110,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no34 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row34)) : ¬ Hall G (decode row34) := excluded (data := [139845]) (fuel := 2) (by decide +kernel) G ht hc
def row35 : List Nat := [5,6,3,12,9,10,20,17,18,24,36,33,34,48,68,65,66,72,51,104,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no35 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row35)) : ¬ Hall G (decode row35) := excluded (data := [1345685,264580,266628,270724,1590344,1720840,672776,690192,197408,725024,164496,31,47,199,327,263239,821396,856358,3079,1704490,49159,264852,6151,265283,1704473,81927,267044,264389,266566,163892,196660,6151,147481,163865,49159,618,164053,6196,98311,725,264853,665,1704473,52225,5162,277505,147498,196650,271264,49345,196966,104452,266503,263491,147481,163865,270785,821396,856358,271264,13088,601,665,545802,391,264327,263363,147498,196650,270786,821396,856356,271248,10896,543753,810,9800,52225,82242,87042,49345,264852,263239,3079,5127,50183,82951,619,147499,821300,55,9800,52225,82242,87042,49345,264852,263239,3079,5127,50183,82951,603,147483,856116]) (fuel := 106) (by decide +kernel) G ht hc
def row36 : List Nat := [51,108,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no36 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row36)) : ¬ Hall G (decode row36) := excluded (data := [559366]) (fuel := 2) (by decide +kernel) G ht hc
def row37 : List Nat := [3,5,6,17,18,20,9,10,12,24,65,66,68,72,33,34,36,48,55,104,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no37 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row37)) : ¬ Hall G (decode row37) := excluded (data := [1590344,1607824,1642784,1844160,1582656,549952,1583744,567424,1585920,602368,1712640,31,47,278543,199,327,3079,618,810,5127,279115,601,665,543809,575617,52225,295573,803911,49159,81927,313365,1581761,9409,348198,872710,436,328486,607298,595202,87042,279115,81927,98311,345099,362517,886917,217,6151,295573,601,665,574529,560257,52225,279115,49159,98311,312331,1581761,10433,364582,889094,362,856327,601,665,1835969,3079,843,279115,543809,575617,52225,295573,49159,81927,9539,295317,281621,872710,917,295573,574529,560257,52225,279115,49159,98311,312331,10629,278859,889094,5127,6151,9409,10433,328486,843,279115,87042,391,821383,618,810,1835970,5127,715,279115,601,543809,575617,52225,295573,49159,81927,9411,313365,1581761,348198,328102,87046,934,328486,607298,595202,87042,279115,81927,98311,345099,362517,886917,217,3079,6151,295573,715,279115,52225,294941,327726,393276,10628,12676,199,327,3079,618,810,3097,98692,217,665,5127,328486,98311,869443,362517,6151,669,295573,601,574529,560257,52225,279115,98311,1581761,10433,364582,104454,82242,148040,543809,575617,52225,295573,5127,1197128,391,148040,543809,575617,52225,295573,5127,1197128,327719,278571,294965,393273,9409,10433,199,327,197408,601,665,607298,595202,87042,279115,3079,6151,1249568,3079,618,49345,437,810,692,5127,279115,49159,9539,3125,298005,6151,807,693,821,295573,49159,312331,52227,3115,10629,278859,391,197408,601,665,607298,595202,87042,279115,3079,6151,1249568,55,294935,278555,327734,393274,9538,12610,199,164496,574529,560257,52225,279115,5127,6151,1214608,391,3079,618,810,1214608,663,5127,694,822,3097,328486,596228,5127,603,667,279115,81927,9411,837765,52229,1581761,10433,6196,6151,663,295573]) (fuel := 282) (by decide +kernel) G ht hc
def row38 : List Nat := [56,97,126,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no38 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row38)) : ¬ Hall G (decode row38) := excluded (data := [139870]) (fuel := 2) (by decide +kernel) G ht hc
def row39 : List Nat := [3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72,56,99,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no39 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row39)) : ¬ Hall G (decode row39) := excluded (data := [1590347,543745,560129,263752,270920,264848,148040,270992,164496,267040,271136,1442592,1380640,31,9538,672777,327,391,147498,549955,47,196650,602374,1781766,12610,55,567429,559129,49177,549953]) (fuel := 31) (by decide +kernel) G ht hc
def row40 : List Nat := [3,5,6,17,18,20,9,10,12,24,65,66,68,72,33,34,36,48,56,103,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no40 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row40)) : ¬ Hall G (decode row40) := excluded (data := [1966648,1319496,279112,393800,1328200,1319568,295568,393872,1345680,1319712,328480,394016,1380640,1450496,31,9538,12610,47,549955,1982520,602374,2031672,55,567429,1998904]) (fuel := 26) (by decide +kernel) G ht hc
def row41 : List Nat := [56,104,119,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no41 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row41)) : ¬ Hall G (decode row41) := excluded (data := [1053127]) (fuel := 2) (by decide +kernel) G ht hc
def row42 : List Nat := [3,6,5,10,9,12,18,17,20,24,34,33,36,48,66,65,68,72,56,105,118]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no42 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row42)) : ¬ Hall G (decode row42) := excluded (data := [1607829,263752,270920,264848,270992,918160,821392,690192,267040,271136,31,9538,12610,1074242,541721,49177,147481,575505,81962,1126658,55,1616005,559129,49177,1074243,49159,98311,163865,574473,9409,10433,98358,163898,1083527]) (fuel := 35) (by decide +kernel) G ht hc
end TripleProof001

open RamseyRowCertificate
namespace TripleProof002
def row43 : List Nat := [56,116,107,3,5,6,17,18,20,9,10,12,24,65,66,68,72,33,34,36,48]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no43 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row43)) : ¬ Hall G (decode row43) := excluded (data := [1053127,71939,530691,1054979,559363,135745,1053249,267393,1053825,1605890,43536,1187922,36404,1311138,1573282,1327266,52276]) (fuel := 18) (by decide +kernel) G ht hc
def row44 : List Nat := [56,111,112,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no44 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row44)) : ¬ Hall G (decode row44) := excluded (data := [73223]) (fuel := 2) (by decide +kernel) G ht hc
def row45 : List Nat := [57,98,124,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no45 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row45)) : ¬ Hall G (decode row45) := excluded (data := [139861]) (fuel := 2) (by decide +kernel) G ht hc
def row46 : List Nat := [57,102,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no46 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row46)) : ¬ Hall G (decode row46) := excluded (data := [139845]) (fuel := 2) (by decide +kernel) G ht hc
def row47 : List Nat := [3,6,5,10,9,12,18,17,20,24,34,33,36,48,66,65,68,72,57,104,118]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no47 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row47)) : ¬ Hall G (decode row47) := excluded (data := [1345685,672776,264848,270992,821392,950800,952336,725024,31,9538,12610,1074242,49177,147481,5127,6151,618,810,1704490,199,391,147498,196650,148042,575505,52225,263753,9802,1126690,55,199,1590346,1642786,327,3079,1704490,6151,918041,147481,163865,1074242,163892,196660,267044,9800,1353861,274724,1118471,147481,163865,1074242,3079,1704490,918068,263753,163892,196660,9800,1353861,274724,5127,6151,1704490,391,264343,618,810,1704490,147498,196650,663,5127,147483,163865,1119010,81927,98311,1149061,219,264345,263369,1131587,196631,147659,698,196662,1126658,163892,49345,438,694,698,1118630,1070155,197030,163991,147483,1066306,603,667,263753,5127,147483,1346693,918041,163865,98692,1083527,3079,6151,147481,163865,618,810,1074242,163892,49345,196660,98692,663,1119010,81927,1120518,3099,1131587,219,85003,213003,264281,148040,263753]) (fuel := 132) (by decide +kernel) G ht hc
def row48 : List Nat := [3,6,5,10,9,12,18,17,20,24,34,33,36,48,66,65,68,72,57,106,116]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no48 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row48)) : ¬ Hall G (decode row48) := excluded (data := [803913,821393,1590346,1642786,1345684,1380644,672776,264848,270992,1126656,98356,196660,3079,5127,618,49345,810,31,9538,12610,1582658,1598530,541721,49177,147481,1249568,55,98327,271433,11397,271041,1119010,81927,199,327,603,1119010,624661,267044,542282,607243,101381,594978,665,918041,1249568,918104,148040,543753,264597,575505,82243,52225,5162,541738,692,391,918104,148040,663,267044]) (fuel := 62) (by decide +kernel) G ht hc
def row49 : List Nat := [6,3,5,10,12,9,18,20,17,24,34,36,33,48,66,68,65,72,57,110,112]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no49 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row49)) : ¬ Hall G (decode row49) := excluded (data := [856358,267040,271136,1380640,1074240,81962,147498,1091712,98356,163892,1388800,271434,49159,272532]) (fuel := 15) (by decide +kernel) G ht hc
def row50 : List Nat := [59,100,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no50 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row50)) : ¬ Hall G (decode row50) := excluded (data := [559366]) (fuel := 2) (by decide +kernel) G ht hc
def row51 : List Nat := [5,6,3,20,17,18,12,9,10,24,68,65,66,72,36,33,34,48,59,116,104]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no51 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row51)) : ¬ Hall G (decode row51) := excluded (data := [803915,1590344,672776,1582656,1598528,1091712,1126656,31,47,199,327,3079,5127,49159,9538,12610,459044,394032,3097,541721,560145,82242,295572,360740,5162,541738,594978,197408,98311,9409,10433,426132,10628,12676,393904,5162,217,665,541738,13088,393780,393780,3079,5127,49159,9538,12610,459044,148040,394032,3097,541721,278859,560145,82242,295572,82183,10629,1712704,98311,10629,9409,10433,426132,12676,148040,692,5162,217,665,332580,393780,393780,391,3079,5127,49159,9538,12610,459044,148040,394032,3097,541721,560145,82242,295572,81927,9411,164496,98311,9409,10433,426132,10628,12676,148040,692,5162,278731,541738,393780,393780,1345684,1380646,327975,199,3079,5127,49159,9538,12610,459044,394032,3097,541721,560145,82242,1134850,6196,295572,360740,541739,5162,594978,197408,98311,9409,10433,2080770,690193,428180,1319812,10628,12676,148040,9287,1450880,393780,393780,3079,5127,49159,1319874,9538,12610,297620,459044,148040,81927,9411,164496,98311,9409,10433,2080770,690193,428180,1319812,148040,393780,393780,327,391,9409,10433,426132,3079,5127,148040,393904,541739,49345,5162,594978,360596,3125,363,3097,10629,926264,55,1345684,1380644,295063,327,3079,5127,49159,9538,12610,459044,394032,541723,3097,560145,82242,295572,360740,5174,217,601,13088,98311,9409,10433,426132,1319812,10628,12676,148040,9287,690193,725026,1450880,393780,393780,3079,5127,49159,9538,12610,459044,148040,394032,541723,278859,3097,1345925,558105,98311,10629,1319873,9409,10433,426132,332580,148040,393780,393780,199,391,9538,12610,459044,3079,5127,148040,394032,541723,3097,560145,82242,295572,81927,9411,164496]) (fuel := 258) (by decide +kernel) G ht hc
def row52 : List Nat := [5,3,6,17,20,18,9,12,10,24,65,68,66,72,33,36,34,48,59,112,108]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no52 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row52)) : ¬ Hall G (decode row52) := excluded (data := [1345685,672776,1607824,1737232,690192,725024,1091712,31,47,199,803914,856354,327,3079,393770,49159,98311,147498,196650,409674,3265,10433,1083585,1068097,340258,10896,6151,426133,409675,3265,3079,393770,49159,98311,147498,196650,409674,3265,426133,5127,5443,459046,6151,426133,409675,3265,391,3079,393770,49159,98311,147498,196650,409674,3265,426119,459046,6151,426133,3267,409675,147481,163865,9409,1066177,1084545,9800,327975,199,803914,856354,3079,393770,49159,98311,147498,196650,409674,3265,10433,1083585,1068097,459042,5442,6151,163893,426133,196647,147499,409675,3265,3079,393770,49159,98311,147498,196650,409674,3265,426119,459046,6151,163893,426133,3267,409675,393785,13088,327,391,803914,856358,3079,393770,49159,147498,196650,409674,3265,426133,5127,5443,459046,6151,163893,426133,393511,6532,55,295063,803914,856354,327,3079,393786,49159,98311,147498,196650,409674,3265,10433,1083585,1068097,340258,459042,5442,6151,426133,163863,393786,3079,393786,49159,98311,147498,196650,409674,163863,5127,5443,459046,6151,426133,163863,393786,199,391,393786,3079,6151,426133,15490]) (fuel := 174) (by decide +kernel) G ht hc
def row53 : List Nat := [3,5,6,17,18,20,9,10,12,24,65,66,68,72,33,34,36,48,63,112,104]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no53 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row53)) : ¬ Hall G (decode row53) := excluded (data := [672776,690192,725024,1074240,1091712,1126656,1712640,31,47,199,327,3079,147498,196650,9800,13088,5127,409675,601,665,147481,163865,3265,426133,15428,459046,409675,5442,6151,426133,409675,3265,3079,147498,196650,9800,13088,5127,409675,426133,3265,459046,5443,409675,15617,6151,426133,409675,3265,391,3079,147498,196650,9800,13088,5127,409675,426133,3265,459046,409675,5442,6151,426133,3267,409675,15490,327975,199,3079,147498,196650,9800,13088,5127,393785,459046,196647,409675,10433,6151,163893,426133,196647,9409,3079,147498,196650,9800,13088,5127,393785,459046,196647,409675,10433,6151,163893,426133,3267,409675,15490,327,391,9409,10433,148040,164496,3079,409675,5127,459046,15617,6151,426133,55,295063,327,3079,393786,147498,196650,9800,10896,278619,147483,5127,196662,6151,426133,163863,147483,409675,3265,3079,393786,147498,196650,9800,10896,278619,147483,5127,196662,6151,426133,163863,147483,409675,3265,199,391,9538,12610,148040,197408,3079,409675,5127,459046,6151,409675,426133,15490]) (fuel := 165) (by decide +kernel) G ht hc
end TripleProof002

open RamseyRowCertificate
namespace TripleProof003
def row54 : List Nat := [97,104,126,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no54 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row54)) : ¬ Hall G (decode row54) := excluded (data := [139331]) (fuel := 2) (by decide +kernel) G ht hc
def row55 : List Nat := [97,106,124,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no55 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row55)) : ¬ Hall G (decode row55) := excluded (data := [139339]) (fuel := 2) (by decide +kernel) G ht hc
def row56 : List Nat := [97,110,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no56 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row56)) : ¬ Hall G (decode row56) := excluded (data := [139355]) (fuel := 2) (by decide +kernel) G ht hc
def row57 : List Nat := [97,120,122,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no57 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row57)) : ¬ Hall G (decode row57) := excluded (data := [139847]) (fuel := 2) (by decide +kernel) G ht hc
def row58 : List Nat := [97,120,126,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no58 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row58)) : ¬ Hall G (decode row58) := excluded (data := [139843]) (fuel := 2) (by decide +kernel) G ht hc
def row59 : List Nat := [97,122,124,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no59 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row59)) : ¬ Hall G (decode row59) := excluded (data := [139851]) (fuel := 2) (by decide +kernel) G ht hc
def row60 : List Nat := [3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72,99,104,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no60 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row60)) : ¬ Hall G (decode row60) := excluded (data := [1328203,803849,281601,297985,933912,950296,934920,952336,1642784,327,391,1770016,725024,31,47,3079,147498,196650,6196,283651,348166,87042,9800,305281,1126688,6151,296967,333830,163892,5162,196660,10896,287811,1126690,3079,147498,196650,6196,283651,348166,87042,9800,305285,1353876,1126694,340230,9538,12610,217,106884,6151,296967,163893,333830,5162,196660,10896,287811,1336394,1126694,14598,340230,9538,110852,55,296983,147498,196650,6196,283651,348166,87042,9800,305285,1126692,3079,6151,333830,163892,5162,196660,10896,287809,1126688]) (fuel := 85) (by decide +kernel) G ht hc
def row61 : List Nat := [99,108,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no61 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row61)) : ¬ Hall G (decode row61) := excluded (data := [559366]) (fuel := 2) (by decide +kernel) G ht hc
def row62 : List Nat := [99,120,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no62 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row62)) : ¬ Hall G (decode row62) := excluded (data := [139847]) (fuel := 2) (by decide +kernel) G ht hc
def row63 : List Nat := [99,120,124,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no63 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row63)) : ¬ Hall G (decode row63) := excluded (data := [559366]) (fuel := 2) (by decide +kernel) G ht hc
def row64 : List Nat := [3,5,6,17,18,20,9,10,12,24,65,66,68,72,33,34,36,48,103,104,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no64 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row64)) : ¬ Hall G (decode row64) := excluded (data := [1590344,1607824,1642784,1844160,1582656,549952,1583744,567424,1585920,602368,1712640,31,803907,47,856326,55,821381]) (fuel := 18) (by decide +kernel) G ht hc
def row65 : List Nat := [103,120,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no65 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row65)) : ¬ Hall G (decode row65) := excluded (data := [139846]) (fuel := 2) (by decide +kernel) G ht hc
def row66 : List Nat := [104,104,119,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no66 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row66)) : ¬ Hall G (decode row66) := excluded (data := [1053127]) (fuel := 2) (by decide +kernel) G ht hc
def row67 : List Nat := [104,105,118,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no67 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row67)) : ¬ Hall G (decode row67) := excluded (data := [139331]) (fuel := 2) (by decide +kernel) G ht hc
def row68 : List Nat := [5,6,3,12,9,10,20,17,18,24,36,33,34,48,68,65,66,72,104,107,116]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no68 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row68)) : ¬ Hall G (decode row68) := excluded (data := [1590347,821268,1328200,199,327,1458696,410632,950320,983088,428048,462880,1074240,31,47,3079,147498,196650,13088,1070146,1134850,87042,3097,596004,1068097,1099905,52225,362,618,5162,436,575509,692,6151,147481,163865,10896,543755,1068099,1099905,52225,5162,563220,1070146,217,601,1134850,809986,87042,436,610342,820,593959,917561,147481,163865,10896,1068097,1099905,52225,541739,5162,436,1066306,2081024,5127,6151,147498,196650,13088,545803,1070147,1134850,87042,3097,596004,1068097,1099905,245,563221,49177,436,55,559127,917562,147498,196650,13088,1070146,1134850,87042,541723,3097,436,1066177,2080896,3079,6151,147481,163865,10896,543755,1068099,1099905,52225,5162,563220,1070146,217,601,1134850,374,164053,9409,13088]) (fuel := 115) (by decide +kernel) G ht hc
def row69 : List Nat := [3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72,104,111,112]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no69 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row69)) : ¬ Hall G (decode row69) := excluded (data := [410632,428048,462880,1074240,1091712,1126656,1450496,31,47,199,327,3079,147498,196650,9800,13088,5127,601,665,147481,163865,98692,362,810,10896,692,49345,820,163892,362,618,196660,10896,6151,147481,163865,163892,196660,9800,692,820,82242,217,601,13088,3079,147498,196650,9800,13088,5127,601,665,147481,163865,98692,843,10896,692,49345,820,163892,362,618,196660,10896,6151,147481,163865,163892,196660,9800,692,820,82242,217,601,13088,391,3079,147498,196650,9800,13088,5127,601,665,147481,163865,98692,362,810,10896,692,49345,820,163892,362,618,196660,10896,6151,147481,163865,163892,196660,9800,692,820,82242,217,601,13088,593959,917561,147481,163865,9800,10896,199,327,1380640,1323776,601,665,3079,619,147499,810,196650,98692,693,163893,820,82242,196660,3079,147499,618,810,196650,98692,217,665,13088,163893,692,820,82242,196660,217,601,13088,391,1380640,1323776,601,665,3079,619,147499,810,196650,98692,693,163893,820,82242,196660,5127,6151,9409,10433,147498,196650,163892,196660,9800,692,5163,49345,9323,49159,14469,217,665,10393,147657,362,10628,55,559127,917562,147498,196650,9800,13088,199,1345680,1321600,618,810,327,5127,603,147483,665,163865,98692,822,196662,692,49345,163892,5127,603,147483,665,163865,98692,822,196662,692,49345,163892,391,5127,147483,601,665,163865,98692,362,810,10896,196662,692,49345,820,163892,362,618,10896,3079,6151,147481,163865,9538,12610,163892,196660,9800,692,820,3099,82242,9307,81927,217,601,13092]) (fuel := 262) (by decide +kernel) G ht hc
def row70 : List Nat := [104,112,123,5,6,3,12,9,10,20,17,18,24,36,33,34,48,68,65,66,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no70 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row70)) : ¬ Hall G (decode row70) := excluded (data := [1118211,1187905,1327233,1605889,205314,345090,624642,1053063,559367,1577223,87047,118791,1839111,835591,1577349,1579264,117766,109058,76304,393272,85024,105478,104704,1835397,1704257,1179984,24632,1311136,835591,1315205,1315968,105478,117766,91650,75272,655416,101408,89094,87168,1577349,1835397,1441985,1179848,41016,1573280,115719,1315847,1836039,279717,1054085,835591,1577349,1579264,109058,76304,393272,85024,104704,1835397,1704257,1736,5320,1179984,24632,1311136,1835271,102663,114951,559398,72966,87047,835591,89094,87168,1441985,1179848,41016,1573280,1315968,117766,91650,75272,655416,101408,115719,1315847,835591,72711,104455,116743,1579015,1837063,559397,1055109,835591,87168,1835397,1441985,1179848,41016,1573280,1315205,1315968,91650,75272,655416,101408,279687,1314951,1835143,86151,114823,279718,72838,104455,835591,1579264,117766,109058,1736,4808,41296,76304,393272,85024,105478,104704,1704257,1179984,24632,1311136,116743,1579015,835591]) (fuel := 135) (by decide +kernel) G ht hc
def row71 : List Nat := [3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72,104,112,127]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no71 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row71)) : ¬ Hall G (decode row71) := excluded (data := [410632,428048,462880,549952,567424,602368,926208,31,47,199,327,3079,147498,196650,9800,13088,5127,601,665,147481,163865,98692,362,810,10896,692,49345,820,163892,362,618,196660,10896,6151,147481,163865,163892,196660,9800,692,820,82242,217,601,13088,3079,147498,196650,9800,13088,5127,601,665,147481,163865,98692,843,10896,692,49345,820,163892,362,618,196660,10896,6151,147481,163865,163892,196660,9800,692,820,82242,217,601,13088,391,3079,147498,196650,9800,13088,5127,601,665,147481,163865,98692,362,810,10896,692,49345,820,163892,362,618,196660,10896,6151,147481,163865,163892,196660,9800,692,820,82242,217,601,13088,199,327,3079,147498,196650,9800,13088,5127,1442361,601,665,147481,163865,98692,362,810,10896,692,49345,820,163892,362,618,196660,10896,6151,163893,147481,163865,196660,9800,692,820,82242,217,601,13088,1118503,147481,163865,9800,10896,3079,147499,618,810,196650,98692,217,665,13088,163893,692,820,82242,196660,217,601,13088,5127,6151,9409,10433,147498,196650,163892,196660,9800,692,5163,49345,363,9323,49159,10629,12677,10393,391,3079,147498,196650,9800,13088,5127,1442361,601,665,147481,163865,98692,362,810,10896,692,49345,820,163892,362,618,196660,10896,6151,163893,147481,163865,196660,9800,692,820,82242,217,601,13088,55,199,327,3079,147498,196650,9800,13088,5127,147483,601,665,163865,98692,362,810,10896,196662,692,49345,820,163892,362,618,10896,6151,147481,163865,163892,196660,9800,692,820,82242,217,601,13088,3079,147498,196650,9800,13088,5127,147483,601,665,163865,98692,843,10896,196662,692,49345,820,163892,362,618,10896,6151,147481,163865,163892,196660,9800,692,820,82242,217,601,13088,391,1083543,147498,196650,9800,13088,5127,147483,601,665,163865,98692,362,810,10896,196662,692,49345,820,163892,362,618,10896,3079,6151,147481,163865,9538,12610,163892,196660,9800,692,820,3099,82242,219,9307,81927,601,13092]) (fuel := 338) (by decide +kernel) G ht hc
end TripleProof003

open RamseyRowCertificate
namespace TripleProof004
def row72 : List Nat := [104,113,118,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no72 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row72)) : ¬ Hall G (decode row72) := excluded (data := [139806]) (fuel := 2) (by decide +kernel) G ht hc
def row73 : List Nat := [104,113,122,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no73 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row73)) : ¬ Hall G (decode row73) := excluded (data := [139854]) (fuel := 2) (by decide +kernel) G ht hc
def row74 : List Nat := [104,113,126,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no74 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row74)) : ¬ Hall G (decode row74) := excluded (data := [139870]) (fuel := 2) (by decide +kernel) G ht hc
def row75 : List Nat := [104,115,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no75 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row75)) : ¬ Hall G (decode row75) := excluded (data := [1052871]) (fuel := 2) (by decide +kernel) G ht hc
def row76 : List Nat := [115,104,124,5,6,3,20,17,18,12,9,10,24,68,65,66,72,36,33,34,48]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no76 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row76)) : ¬ Hall G (decode row76) := excluded (data := [73223,279725,139846,78342,205318,345090,624642,279695,559383,89095,105479,279715,248,376,7559,1054087,1315207,104711,72454,394760,690439,1184135,1704327,1118599,87175,1458311,1579271,712711,1835399,87175,1966343,1118599,104711,819489,72967,1966343,1055111,72839,1966215,559395,440,123911,101408,393272,655416,83464,76304,100880,279715,139385,248,376,5536,41296,6560,24776,6512,1315207,283783,1315975,123143,72454,559395,440,117767,124935,85024,393272,655416,75272,83464,100880,279715,139385,248,376,5536,41296,5352,1577351,72839,123015,71302,559395,440,376,279715,440,108567,1966103,1118726,393272,72739,85027,101411,24632,1327265,1592,1121287,1135623,1328269,2616,122903,72214,89095,100886,87558,87168,557473,786849,1573281,802977,657942,410765,409769,72739,101411,696343,1970183,417800,91151,1966095,1118726,655416,786488,76304,100880,1605921,1592,2616,1607943,1121287,1607957,122895,71182,105479,83470,104966,104704,1966343,278945,786849,1311137,819489,394766,690453,688433,401934,1315269,172373,688469,1316229,1744903,793607,2896]) (fuel := 156) (by decide +kernel) G ht hc
def row77 : List Nat := [104,119,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no77 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row77)) : ¬ Hall G (decode row77) := excluded (data := [1053127]) (fuel := 2) (by decide +kernel) G ht hc
def row78 : List Nat := [105,106,116,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no78 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row78)) : ¬ Hall G (decode row78) := excluded (data := [139339]) (fuel := 2) (by decide +kernel) G ht hc
def row79 : List Nat := [105,114,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no79 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row79)) : ¬ Hall G (decode row79) := excluded (data := [139845]) (fuel := 2) (by decide +kernel) G ht hc
def row80 : List Nat := [105,114,124,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no80 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row80)) : ¬ Hall G (decode row80) := excluded (data := [139861]) (fuel := 2) (by decide +kernel) G ht hc
def row81 : List Nat := [105,118,120,3,5,6,9,10,12,17,18,20,24,33,34,36,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no81 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row81)) : ¬ Hall G (decode row81) := excluded (data := [139845]) (fuel := 2) (by decide +kernel) G ht hc
def row82 : List Nat := [7,120,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no82 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row82)) : ¬ Hall G (decode row82) := excluded (data := [57]) (fuel := 2) (by decide +kernel) G ht hc
def row83 : List Nat := [13,112,126,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no83 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row83)) : ¬ Hall G (decode row83) := excluded (data := [135517]) (fuel := 2) (by decide +kernel) G ht hc
def row84 : List Nat := [13,114,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no84 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row84)) : ¬ Hall G (decode row84) := excluded (data := [135509]) (fuel := 2) (by decide +kernel) G ht hc
def row85 : List Nat := [3,9,10,5,6,17,18,24,20,33,34,40,36,48,65,66,72,68,13,122,116]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no85 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row85)) : ¬ Hall G (decode row85) := excluded (data := [262159,262167,803371,262314,262442,1327658,264714,266762,344074,409610,1606740,1192192,8866,10402,103,1708368,199,558151,1709328,1741072]) (fuel := 21) (by decide +kernel) G ht hc
def row86 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,15,112,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no86 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row86)) : ¬ Hall G (decode row86) := excluded (data := [262159,262167,1327659,549408,566336,1583488,1585536,600192,667904,103,167,266763,267349,4633,5145,269825,262443,262485,313,345,5457,1543,4905,9000,507912,262315,262357,262625,2567,3079,264715,265237,269825,49159,8866,1561,3269,121,10402,98311,1773824,199,262251,266763,267285,4633,5145,269825,262443,262485,313,4905,1543,5457,12584,507912]) (fuel := 57) (by decide +kernel) G ht hc
def row87 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,15,116,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no87 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row87)) : ¬ Hall G (decode row87) := excluded (data := [262159,262167,1843680,1583488,1585536,600192,1716480,103,167,266763,267349,4633,5145,269825,262443,262485,313,345,5457,1543,4905,9000,344075,9317,12625,9057,10406,11398,213002,1184080,262315,262357,262625,2567,3079,264715,265237,269825,854151,1773824,81927,98311,344075,360469,507905,8801,9313,9000,12584,1073704,10375,566340,199,262251,266763,267285,4633,5145,269825,262443,262485,313,4905,1543,5457,12584,344075,9797,9553,9569,10438,10886,213002,1185040]) (fuel := 75) (by decide +kernel) G ht hc
def row88 : List Nat := [19,108,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no88 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row88)) : ¬ Hall G (decode row88) := excluded (data := [777]) (fuel := 2) (by decide +kernel) G ht hc
def row89 : List Nat := [21,104,126,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no89 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row89)) : ¬ Hall G (decode row89) := excluded (data := [135517]) (fuel := 2) (by decide +kernel) G ht hc
def row90 : List Nat := [21,106,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no90 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row90)) : ¬ Hall G (decode row90) := excluded (data := [135509]) (fuel := 2) (by decide +kernel) G ht hc
def row91 : List Nat := [21,108,122,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no91 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row91)) : ¬ Hall G (decode row91) := excluded (data := [1297]) (fuel := 2) (by decide +kernel) G ht hc
def row92 : List Nat := [21,110,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no92 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row92)) : ¬ Hall G (decode row92) := excluded (data := [1297]) (fuel := 2) (by decide +kernel) G ht hc
def row93 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,23,104,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no93 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row93)) : ¬ Hall G (decode row93) := excluded (data := [262183,262215,262279,1327659,545288,659976,562192,660496,1587456,667904,31,1543,213002,2567,262443,263509,313,345,360517,98500,5456,311365,49249,6666,7188,272608,264739,265285,273921,147481,163865,229396,147471,49159,6666,121,344099,345,82082,468,7188,4904,98311,311331,362630,426,7188,51715,121,313,4778,5456,262237,360517,6666,311331,362630,426,5456,3079,262443,263715,262485,313,345,265350,273922,213002,360517,229396,82082,50689,98500,2722,1588240,262203,1543,213002,2567,262427,263509,345,360517,98500,5456,311365,49249,6666,7188,272608,264739,265301,273921,163863,147483,163865,6666,345,7188,81927,311365,52229,346246,1378454,84482,4635,1126816,3079,262427,263715,262485,345,265350,273922,213002,360517,229396,82082,50689,98500,2722,7188,4904]) (fuel := 124) (by decide +kernel) G ht hc
def row94 : List Nat := [3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72,23,108,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no94 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row94)) : ¬ Hall G (decode row94) := excluded (data := [262663,263175,264199,1843680,1583488,313,345,1585536,1648768,1716480,31,103,167,266763,267349,4633,5145,5457,426,540970,312325,50689,84482,468,274048,262819,263365,270561,81927,98311,344579,361477,147481,163865,427,1082704,263197,98501,213003,1213520,199,266763,262755,267285,4633,5145,4905,264390,270562,671786,213002,12584,262683,103,167,266267,267349,5145,5457,426,540970,312325,50689,84482,468,274048,262819,469,263381,270561,81927,1065768,199,266267,262755,267285,5145,4905,343,5457,264390,270562,671786,213002,12584]) (fuel := 86) (by decide +kernel) G ht hc
def row95 : List Nat := [28,97,126,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no95 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row95)) : ¬ Hall G (decode row95) := excluded (data := [135518]) (fuel := 2) (by decide +kernel) G ht hc
def row96 : List Nat := [3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72,28,99,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no96 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row96)) : ¬ Hall G (decode row96) := excluded (data := [1589803,540769,557153,264714,266762,265236,267284,272768,274816,1386624,1454336,31,103,5456,12624,8866,10402,121,313,2567,3079,560197,540729,549411,589959,83975,100359,606243,84483,622677,213003,169041,199,557127,4633,5145,590022,4904,12584,213002,1581538,557393,2567,3079,1606996,557143,5456,12624,229396,9412,10436,121,345,2567,3079,543267,557145,426,557253,5209,103,199,4633,5145,590022,4904,12584,213002,10438,123,10402]) (fuel := 72) (by decide +kernel) G ht hc
def row97 : List Nat := [28,100,123,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no97 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row97)) : ¬ Hall G (decode row97) := excluded (data := [541751]) (fuel := 2) (by decide +kernel) G ht hc
def row98 : List Nat := [3,6,5,10,9,34,33,36,40,18,17,20,24,48,66,65,68,72,28,101,122]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no98 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row98)) : ¬ Hall G (decode row98) := excluded (data := [1606741,264714,266762,265236,267284,557252,590020,272768,274816,168976,31,103,1086545,167,589959,540835,1069608,199,557127,540771,4633,5145,1069609,1086545,557143,1086545,167,589959,540835,1069608,103,199,540771,4633,5145,1069609,1086545]) (fuel := 38) (by decide +kernel) G ht hc
end TripleProof004

open RamseyRowCertificate
namespace TripleProof005
def row99 : List Nat := [3,9,10,5,6,33,34,40,36,17,18,24,20,48,65,66,72,68,28,103,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no99 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row99)) : ¬ Hall G (decode row99) := excluded (data := [1902726,264714,266762,265236,267284,272768,274816,1386624,1454336,31,103,5456,12624,8866,10402,121,313,2567,3079,540729,1073698,199,4633,5145,545321,49159,81927,12841,562257,540779,573525,1067206,557143,5456,12624,229396,9412,10436,121,345,2567,3079,557145,540777,1067554,103,199,4633,5145,545321,81927,12841,562257,540759,1132678]) (fuel := 56) (by decide +kernel) G ht hc
def row100 : List Nat := [28,108,115,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no100 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row100)) : ¬ Hall G (decode row100) := excluded (data := [541751]) (fuel := 2) (by decide +kernel) G ht hc
def row101 : List Nat := [3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72,28,109,114]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no101 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row101)) : ¬ Hall G (decode row101) := excluded (data := [1606741,1902726,264714,266762,265236,267284,1970456,1090624,272768,274816,31,103,5456,12624,8866,10402,121,313,2567,3079,1084485,573483,1085776,199,4633,5145,4904,12584,49177,163865,84482,229396,671786,655784,3268,540779,557149,9412,557143,5456,12624,1184080,671786,213002,1086544,49159,98311,1082564,98500,121,345,2567,3079,426,5209,557207,167,163863,2723,1561,103,199,4633,5145,1086545,8866,10402,123,540731,313,3143,2567,1084485,1216784]) (fuel := 75) (by decide +kernel) G ht hc
def row102 : List Nat := [28,111,112,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no102 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row102)) : ¬ Hall G (decode row102) := excluded (data := [69383]) (fuel := 2) (by decide +kernel) G ht hc
def row103 : List Nat := [29,98,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no103 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row103)) : ¬ Hall G (decode row103) := excluded (data := [135509]) (fuel := 2) (by decide +kernel) G ht hc
def row104 : List Nat := [29,100,122,3,9,10,5,6,17,18,24,20,33,34,40,36,48,65,66,72,68]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no104 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row104)) : ¬ Hall G (decode row104) := excluded (data := [1083591,126983,1361,2385,168002,1085506,303234,1089666,1148930,120839,135507,118851,249,377,825,271014,100999,69969,607285,655697,1704017,1084039,118801,37201,393992,1593,857,542261,655697,1704017,83509,69969,745,26148,45250,83492,542244,655697,1704017,69969,70929,1705,83217,118801,3745,12408,697,473,271014,100999,1084039,37201,393992,119303,2761,1179985,13064,37201,393992,20817,53329,393272,786488,57504,473,937,969,2505,3969,1607815,1099843,20536,1083559,24632,1179985,1590325,1704017,593445,593669,70929,108678,1179985,70929,1182017,1576193,117761,124934,45250,271908,1837190,397596,37321,70929,100743,101253,135965,1575559,542261,1966613,1593,1179985,1835174,541751,377,825,1337,937,3873,135485,1182017,12604,1704019,108678,124934,13100,271148,37201,43648,271014,544823,1083559,671799,1703991,118807,393272,12344,1704019,1179985,108678,124934,20536,2729,2505,2761,3849,135231,53303,1966103,118823,1589303,1048767,83217,104515,39233,72961,393992,43648,12344,24632,2729,2505,2761,3849,1835168,655697,593669,795172]) (fuel := 158) (by decide +kernel) G ht hc
def row105 : List Nat := [3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72,29,102,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no105 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row105)) : ¬ Hall G (decode row105) := excluded (data := [1327658,264714,266762,1606740,557252,590020,1843680,1192192,31,262671,103,5456,12624,270890,862342,344586,1633,8801,589959,81927,98311,1086544,199,557127,540771,1086544,1331752,267285,7188,269828,1462536,152072,688212,1633,8801,147481,163865,426,1216784,263197,103,5456,12624,270890,270754,3079,8866,50689,10402,1327912,468,4633,557396,49159,98311,573475,101382,1511688,199,557127,540771,1086544,1331752,266269,7188,1462536,152072,688212,1633,8801,163869,147481,426,1216784,263191,262683,557143,5456,426,49177,163865,8801,9313,262954,344586,121,345,270754,410122,1184088,103,199,540771,1086544,1331752,267285,7188,269828,1462536,152072,688212,1633,8801,147481,163865,426,1606992]) (fuel := 108) (by decide +kernel) G ht hc
def row106 : List Nat := [29,108,114,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no106 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row106)) : ¬ Hall G (decode row106) := excluded (data := [541751,1083591,126983,135507,1361,2385,271014,336388,607271,1149063,117767,120839,53331,151635,659539,1183827,87059,1148995,249,607251,69969,1179985,87059,249,1148995,697,473,100673,1319078,1835174,656657,1214531,233539,1441970,607251,69969,1704019,1607747,1706051,655697,100673,249,87059,607251,377,745,83217,794790,1835174,1837190,397402,917618,527527,543783,217107,118851,249,87059,607251,544851,1607815,1704019,1706051,543783,135291,1099843,377,20601,1310920,168019,672787,118803,249,1148995,1085523,1704019,1704979,545811,697,473,37201,1179985,21777,1097895,1966130,104515,1087555,249,87059,607251,659539,1704019,118803,377,745,655697,83217,39233,573607,1605799,1607815,1736771,672787,1182145,119815,101633,123910,12488,1084551,1183827,1087555,1216579,1705,3745,3969,1319078,1167367,1148995,1319112,1319078,1835174,108678,123014,100996,12344,24632,1083559,104583,120839,659539,545811,101511,675859,1214599,199815,1180839,1087555,2729,543783,117767,120839,659539,545811,675859,3745,3873,37201,697,1593,37064,91174,122918,83492,12488,41160,85031,87079,120839,104515,659539,1704019,1087555,1835174,1705,101511,541863,1084551,117767,1183827,1087555,1216579,3969,20817,857,1319564,69413,2729,37201,3745,87079,119815,87059,545811,1593,21785,39233,1575079,1607815,786488]) (fuel := 190) (by decide +kernel) G ht hc
def row107 : List Nat := [3,6,5,10,9,34,33,36,40,18,17,20,24,48,66,65,68,72,29,110,112]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no107 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row107)) : ¬ Hall G (decode row107) := excluded (data := [820309,265236,267284,1843680,1073696,1090624,1124480,1192192,31,262671,103,167,1543,2567,49159,8866,10402,121,313,272832,6666,269832,5456,426,540970,50689,1581474,1348688,98311,271445,49177,147481,8801,9313,8866,10402,121,313,2034048,264715,269825,1585568,274880,14720,1849984,277632,49159,10402,557173,121,313,1849474,1344596,1970456,98311,271445,10279,557173,495632,3079,263691,269826,5456,12624,49177,147481,9763,8801,8866,10402,121,313,361492,606250,4904,12584,49177,271444,199,4904,12584,49177,271444,263197,540719,4904,468,263508,270788,49159,81927,8801,9313,8866,4633,10402,121,313,427028,671786,3079,854406,278018,2068736,103,167,271444,49177,147481,9317,8801,10406,125,557173,313,8866,361492,606250,263191,262683,819287,167,2567,49159,8866,10402,540731,270800,98311,271445,540731,49179,147481,8801,9313,245778,10402,264715,269825,1585568,274880,14720,1849984,468,263380,9000,49177,270548,4904,12584,49177,271444,103,199,8866,10402,123,540731,270800]) (fuel := 160) (by decide +kernel) G ht hc
end TripleProof005

open RamseyRowCertificate
namespace TripleProof006
def row108 : List Nat := [31,100,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no108 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row108)) : ¬ Hall G (decode row108) := excluded (data := [126983]) (fuel := 2) (by decide +kernel) G ht hc
def row109 : List Nat := [31,108,112,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no109 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row109)) : ¬ Hall G (decode row109) := excluded (data := [126983]) (fuel := 2) (by decide +kernel) G ht hc
def row110 : List Nat := [49,76,126,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no110 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row110)) : ¬ Hall G (decode row110) := excluded (data := [135517]) (fuel := 2) (by decide +kernel) G ht hc
def row111 : List Nat := [49,78,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no111 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row111)) : ¬ Hall G (decode row111) := excluded (data := [135509]) (fuel := 2) (by decide +kernel) G ht hc
def row112 : List Nat := [49,92,110,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no112 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row112)) : ¬ Hall G (decode row112) := excluded (data := [69889]) (fuel := 2) (by decide +kernel) G ht hc
def row113 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,51,76,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no113 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row113)) : ¬ Hall G (decode row113) := excluded (data := [1327659,262753,263265,270433,606218,671754,622612,688148,31,103,164176,167,262695,147752,1543,168976,2567,49159,426,6666,81927,1648768,540687,262955,1640834,313,345,266521,1644674,557085,1673348,468,262955,1640838,1837446,1579394,266795,267349,4633,5145,274048,263509,50689,98311,468,1648768,573451,311843,266793,1128576,262953,1640836,264739,265285,152072,49159,426,6666,121,345,263257,82082,1579394,101380,98311,468,7188,121,313,262713,6666,267349,1118660,3079,265350,273922,274712,152072,270704,82082,312385,12624,264358,270564,152072,1716480,540687,274712,1335850,573461,557085,7188,125,313,262713,84482,147481,98500,426,98311,1253824,264327,262819,263365,147752,1543,168976,49159,426,263257,1561,5145,6666,84482,1579394,98500,98311,468,262713,1561,4633,426,263509,1640836,273922,274712,152072,270704,82082,312385,12624,199,263239,264390,270562,274712,147752,270704,82082,9552,312385,50689,426,84482,275984,263255,164176,557079,1583488,1673348,101380,263257,1561,5145,82082,84482,267544,147752,167,1585536,540699,426,167,262695,147752,1543,168976,1839386,6666,2567,81927,1648768,315,1640834,266523,1644674,770049,1771648,264739,265285,121,345,263257,82082,468,81927,267034,4906,7188,3079,265350,1563,263257,5145,273922,84482,14720,264358,270564,274712,1335850,270696,98500,163865,9000,311849,50689,468,82082,101380,264327,262819,263365,263257,1561,5145,84482,1837206,468,7188,98500,163865,311849,50697,82082,266552,103,199,264390,270562,147752,168976,1716480,557079,540699,6666,123,345,263257,82082,468,81927,101380,163865,1253792]) (fuel := 246) (by decide +kernel) G ht hc
def row114 : List Nat := [51,92,108,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no114 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row114)) : ¬ Hall G (decode row114) := excluded (data := [541751,1083591,4873,8969,66313,84998,101382,607238,1148934,655416,786488,1179848,1310920,82999,1704022,100551,68417,787106,67345,70929,83217,94225,1835174,100551,68481,655698]) (fuel := 27) (by decide +kernel) G ht hc
def row115 : List Nat := [52,73,126,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no115 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row115)) : ¬ Hall G (decode row115) := excluded (data := [82945]) (fuel := 2) (by decide +kernel) G ht hc
def row116 : List Nat := [52,75,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no116 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row116)) : ¬ Hall G (decode row116) := excluded (data := [82945]) (fuel := 2) (by decide +kernel) G ht hc
def row117 : List Nat := [52,76,123,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no117 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row117)) : ¬ Hall G (decode row117) := excluded (data := [541751]) (fuel := 2) (by decide +kernel) G ht hc
def row118 : List Nat := [52,77,122,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no118 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row118)) : ¬ Hall G (decode row118) := excluded (data := [82945]) (fuel := 2) (by decide +kernel) G ht hc
def row119 : List Nat := [52,79,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no119 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row119)) : ¬ Hall G (decode row119) := excluded (data := [82945]) (fuel := 2) (by decide +kernel) G ht hc
def row120 : List Nat := [52,88,111,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no120 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row120)) : ¬ Hall G (decode row120) := excluded (data := [69383]) (fuel := 2) (by decide +kernel) G ht hc
def row121 : List Nat := [52,89,110,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no121 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row121)) : ¬ Hall G (decode row121) := excluded (data := [82945]) (fuel := 2) (by decide +kernel) G ht hc
def row122 : List Nat := [52,91,108,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no122 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row122)) : ¬ Hall G (decode row122) := excluded (data := [82945]) (fuel := 2) (by decide +kernel) G ht hc
def row123 : List Nat := [53,74,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no123 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row123)) : ¬ Hall G (decode row123) := excluded (data := [135509]) (fuel := 2) (by decide +kernel) G ht hc
def row124 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,53,76,122]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no124 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row124)) : ¬ Hall G (decode row124) := excluded (data := [1327659,606218,671754,262818,264354,270498,622612,688148,1192208,31,557079,103,1184080,266794,6666,164176,1213520,1543,3079,263715,1196585,265350,147752,152072,49249,1673348,50689,82082,101380,199,263239,262755,264390,147752,1213520,1196585,152072,1185040,50689,426,262954,98500,123,344610,540699,103,1184080,266794,6666,164176,426,262954,50689,1213520,1543,3079,263715,1196585,265350,1563,468,199,263239,262755,264390,147752,1213520,1196585,156200,271429,9412,1910916,273924,152072,1185040,50689,426,1561,5145,1708432]) (fuel := 81) (by decide +kernel) G ht hc
def row125 : List Nat := [53,78,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no125 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row125)) : ¬ Hall G (decode row125) := excluded (data := [135509,5393,17681,66833,271014,786594,1310882,1148932,74281,1179738]) (fuel := 11) (by decide +kernel) G ht hc
def row126 : List Nat := [3,6,5,10,9,18,17,20,24,34,33,36,40,48,66,65,68,72,53,88,110]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no126 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row126)) : ¬ Hall G (decode row126) := excluded (data := [1344597,263364,264388,270532,540968,655656,557392,655696,667904,229396,31,103,1196554,263749,1633,1213461,8801,199,263239,262755,1196554,270562,1581480,1561,5145,1131018,84482,49249,9000,50689,277760]) (fuel := 32) (by decide +kernel) G ht hc
def row127 : List Nat := [3,10,9,6,5,18,17,24,20,34,33,40,36,48,66,65,72,68,53,90,108]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no127 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row127)) : ¬ Hall G (decode row127) := excluded (data := [1589802,540834,589986,1344596,263504,266576,270672,31,8866,10402,549410,49177,147481,600194,1147924,263721,263281,1633,9313,589959,81927,98311,622661,1655306,103,6666,1069578,573509,49249,7188,1348628,266793,269444,50689,276612,12584,199,557127,540771,590022,1069578,1348628,266793,266552,1282064]) (fuel := 46) (by decide +kernel) G ht hc
def row128 : List Nat := [55,76,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no128 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row128)) : ¬ Hall G (decode row128) := excluded (data := [1083591,655442,1179730,786594,1310882,1148932,82993]) (fuel := 8) (by decide +kernel) G ht hc
def row129 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,55,88,108]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no129 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row129)) : ¬ Hall G (decode row129) := excluded (data := [1970456,540968,655656,557392,655696,1585536,667904,31,103,1196554,263749,1633,1213460,199,263239,262755,4633,5145,264390,1196554,270562,263255,1196554,263749,1633,1213460,103,199,262755,4633,5145,264390,1196554,270562]) (fuel := 35) (by decide +kernel) G ht hc
def row130 : List Nat := [60,67,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no130 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row130)) : ¬ Hall G (decode row130) := excluded (data := [393226]) (fuel := 2) (by decide +kernel) G ht hc
def row131 : List Nat := [60,69,122,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no131 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row131)) : ¬ Hall G (decode row131) := excluded (data := [655378]) (fuel := 2) (by decide +kernel) G ht hc
def row132 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,60,71,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no132 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row132)) : ¬ Hall G (decode row132) := excluded (data := [540679,557063,589831,272768,274816,1386624,8801,9313,1454336,31,103,167,4633,5145,1543,2567,313,345,803371,1589803,671755,1509504,1213520,1606741,1184025,1509504,820309,262955,1082704,426,270754,1090640,543235,560133,278017,1065768,468,262826,2722,557157,49249,3268,3079,542211,313,345,592902,589990,213002,270890,270754,164176,540835,557253,1069608,267348,6666,276994,1090640,199,540771,4633,5145,590022,592390,84482,265300,49177,147481,3268,426,262826,468,1065768,540699,103,167,4633,5145,1543,2567,313,345,655387,1509504,1213520,543235,7189,1200392,3079,542211,313,345,592902,589990,213002,270890,11398,82090,540835,557269,468,1200392,199,540771,4633,5145,590022,592390,84482,265300]) (fuel := 112) (by decide +kernel) G ht hc
def row133 : List Nat := [60,76,115,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no133 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row133)) : ¬ Hall G (decode row133) := excluded (data := [541751]) (fuel := 2) (by decide +kernel) G ht hc
def row134 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,60,77,114]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no134 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row134)) : ¬ Hall G (decode row134) := excluded (data := [1902726,803370,606218,671754,1344596,1970456,1090624,272768,274816,31,540687,103,1446224,266794,6666,545290,1065569,49249,1098817,540842,82082,276994,1450320,199,4633,5145,1147972,121,345,2567,3079,1379460,490,1447184,557085,270890,1454352,557079,540699,270890,1386628]) (fuel := 42) (by decide +kernel) G ht hc
end TripleProof006

open RamseyRowCertificate
namespace TripleProof007
def row135 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,60,79,112]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no135 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row135)) : ¬ Hall G (decode row135) := excluded (data := [1843680,1073696,1090624,272768,274816,1386624,1454336,31,540687,103,167,4633,5145,1543,2567,313,345,49159,270890,770056,98311,573451,12569,270890,49159,270890,770056,98311,573451,11333,12841,8801,9313,278017,270890,770050,3079,313,345,49159,270890,770056,98311,573451,12569,270890,1543,2567,313,345,49159,270890,770056,98311,573451,9413,9001,270817,8801,9313,270890,770050,854151,8801,9313,10375,770050,270890,81927,98311,10375,770049,3079,313,345,49159,270890,770056,98311,573451,9413,9001,270788,199,4633,5145,1543,2567,313,345,49159,270890,770056,98311,573451,12569,270890,49159,270890,770056,98311,573451,11333,12841,277508,3079,313,345,49159,270890,770056,98311,9287,770050,557085,270890,770050,557079,540699,270890,271444]) (fuel := 122) (by decide +kernel) G ht hc
def row136 : List Nat := [3,6,5,10,9,18,17,20,24,34,33,36,40,48,66,65,68,72,60,81,110]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no136 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row136)) : ¬ Hall G (decode row136) := excluded (data := [1606741,540769,557153,1327658,820308,557252,590020,557392,655696,566336,272768,101380,274816,168976,31,103,1196554,1633,8801,1442090,49159,98311,213034,121,345,1909152,199,1086485,4633,5145,266794,1131018,1633,1446184,1082391,1196554,1633,8801,1442090,49159,98311,213034,121,345,1909152,270754]) (fuel := 47) (by decide +kernel) G ht hc
def row137 : List Nat := [60,108,83,3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no137 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row137)) : ¬ Hall G (decode row137) := excluded (data := [541751,1083591,84995,101379,607235,1148931,143372,274444,135511,271015,126983,3411,83219,1179986,1704018,68931,100675,72001,118849,264866,1313410,12348,43649,76417,540855,1573047,1081559,824,69969,70929,118801,655698,1704018,263842,788002,12492,37068,135372,132434,26145,75297,540791,1049319,1592,68883,1050963,1083475,6481,133458,10913,135228,135518,544823,20823,37207,69975,1179986,1704018,102727,68931,72003,264866,86295,68883,70931,655698,1704018,263842,1085639,1836066,118807,1081559,1085527,1589303,1083475,69251,100995,74401,76417,123009,1179986,21779,1836066,53335,118855,540791,544855,541779,69155,6483,83491,39235,1087555,72963,1836066,12348,20540,135228,2504,2760,4471,20791,53303,86071,1179986,1589303,20823,86791,542243,69975,37207,25249,53335,53447,540855,1097927,118855,69943,74401,20599,83491,1081575,37207,102727,1572983,86295,25249,271021,802871,787111,69251,100995,74401,1311399,76417,123009,133458,264867,330371,83219,1345667,126997,1835175,69155,83491,74401,75297,122913,132434,656658,12492,41164,270540,263843,329251,69969,264867,1313411,1345667,263843,788003,331267,270396,393276,133458,43649,1607683,1622019,83491,1835063,262839,82711,1182018,135517,671799,655703,68931,100675,69969,1179991,72001,118849,264866,133459,198979,83491,1214531,127013,1704023,68883,83219,69969,70929,118801,263842,788002,12492,37068,135372,132435,197907,74401,133459,1182019,1214531,132435,656659,199939,135228,393276,264866,39233,1607683,1622019,83219,1703991,131447,1704023,72001]) (fuel := 220) (by decide +kernel) G ht hc
def row138 : List Nat := [3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72,60,107,84]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no138 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row138)) : ¬ Hall G (decode row138) := excluded (data := [1902726,1067522,1116674,1084420,1117188,272768,540969,2567,3079,672024,265300,540777,49249,264746]) (fuel := 15) (by decide +kernel) G ht hc
def row139 : List Nat := [3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72,60,106,85]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no139 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row139)) : ¬ Hall G (decode row139) := excluded (data := [1327658,1067522,1116674,820308,557392,655696,272768,1084421,540969]) (fuel := 10) (by decide +kernel) G ht hc
def row140 : List Nat := [61,70,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no140 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row140)) : ¬ Hall G (decode row140) := excluded (data := [786466]) (fuel := 2) (by decide +kernel) G ht hc
def row141 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,61,76,114]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no141 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row141)) : ¬ Hall G (decode row141) := excluded (data := [1344597,1902726,606218,671754,622612,688148,1970456,1090624,31,103,1184080,266794,6666,276994,1188176,199,147752,1543,1213520,1185040,1066529,1098817,50689,426,262954,270818,1192208,3079,152072,49159,270890,49177,163865,270818,8866,10402,862338,278018,1741072,98311,468,7188,262763,98502,1116356,264746,313,1902980,121,345,1902980,263255,1184080,266794,6666,276994,557079,49159,98311,1188176,1124484,1073697,930056,103,199,147752,1213520,1185040,1066529,1098817,50689,426,262954,270818,557079,49159,343,98311,470,557398,854406,2567,622982,49179,870530]) (fuel := 86) (by decide +kernel) G ht hc
def row142 : List Nat := [61,78,112,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no142 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row142)) : ¬ Hall G (decode row142) := excluded (data := [271019,786594,1310882,200964,336388,607236,1148932,74409,1966090]) (fuel := 10) (by decide +kernel) G ht hc
def row143 : List Nat := [61,108,82,3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no143 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row143)) : ¬ Hall G (decode row143) := excluded (data := [135507,271021,271014,143372,274444,286756,548900,303236,1089668,336388,541751,1083591,3411,100999,1084039,69383,132435,3751,83495,542247,117767,263846,788006,271908,656659,672787,1704979,12633,101635,119809,263846,788006,574503,640007,1607815,273028,85511,1313414,26148,656659,672787,1707015,273028,607271,787110,1607815,1835174,75300,656659,672787,1704979,12633,69159,264870,120833,68931,5457,263842,393416,132435,68931,5457,263842,393416,43652,1182019,1214531,1706051,12633,1149063,76420,1182019,1214531,1706051,12633,133459,68883,6481,264866,393272,3411,133459,68883,6481,264866,393272,671799,1083591,3411,132435,68931,5457,263842,393416,135517,1704023,12348,24636,270396,126997,1179987,12633,12492,41164,270540,127045,135228,393276,118801]) (fuel := 110) (by decide +kernel) G ht hc
def row144 : List Nat := [61,84,106,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no144 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row144)) : ¬ Hall G (decode row144) := excluded (data := [271021,132370,525586,263714,525858,607234,303236,101633,117761,119809,397388,3409,68929,274572,405516,9897,336516,1607877,794788,77569]) (fuel := 21) (by decide +kernel) G ht hc
def row145 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,63,76,112]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no145 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row145)) : ¬ Hall G (decode row145) := excluded (data := [606218,671754,622612,688148,1073696,1090624,1124480,9000,12584,9552,12624,1192192,270891,81927,98311,147481,163865,770049,8866,10402,9412,10436,1583488,1585536,31,103,6666,121,345,2567,3079,101381,263261,1561,468,199,4633,5145,270570,272526,426,1543,468,263255,274714,278018,270818]) (fuel := 48) (by decide +kernel) G ht hc
end TripleProof007

open RamseyRowCertificate
namespace TripleProof008
def row146 : List Nat := [3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72,63,104,84]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no146 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row146)) : ¬ Hall G (decode row146) := excluded (data := [1067522,1116674,1084420,1117188,540968,655656,557392,655696,14720,1124480,667904,31,103,213002,1561,5145,167,229396,199,4633,229396,263255,213002,1561,5145,167,229396,103,199,4633,229396]) (fuel := 32) (by decide +kernel) G ht hc
def row147 : List Nat := [67,92,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no147 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row147)) : ¬ Hall G (decode row147) := excluded (data := [393225]) (fuel := 2) (by decide +kernel) G ht hc
def row148 : List Nat := [67,116,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no148 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row148)) : ¬ Hall G (decode row148) := excluded (data := [393225]) (fuel := 2) (by decide +kernel) G ht hc
def row149 : List Nat := [67,124,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no149 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row149)) : ¬ Hall G (decode row149) := excluded (data := [135511]) (fuel := 2) (by decide +kernel) G ht hc
def row150 : List Nat := [69,88,126,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no150 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row150)) : ¬ Hall G (decode row150) := excluded (data := [135517]) (fuel := 2) (by decide +kernel) G ht hc
def row151 : List Nat := [69,90,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no151 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row151)) : ¬ Hall G (decode row151) := excluded (data := [135509]) (fuel := 2) (by decide +kernel) G ht hc
def row152 : List Nat := [69,92,122,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no152 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row152)) : ¬ Hall G (decode row152) := excluded (data := [131411]) (fuel := 2) (by decide +kernel) G ht hc
def row153 : List Nat := [69,94,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no153 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row153)) : ¬ Hall G (decode row153) := excluded (data := [131419]) (fuel := 2) (by decide +kernel) G ht hc
def row154 : List Nat := [69,112,126,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no154 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row154)) : ¬ Hall G (decode row154) := excluded (data := [135517]) (fuel := 2) (by decide +kernel) G ht hc
def row155 : List Nat := [69,114,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no155 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row155)) : ¬ Hall G (decode row155) := excluded (data := [135509]) (fuel := 2) (by decide +kernel) G ht hc
def row156 : List Nat := [69,116,122,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no156 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row156)) : ¬ Hall G (decode row156) := excluded (data := [541747]) (fuel := 2) (by decide +kernel) G ht hc
def row157 : List Nat := [69,118,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no157 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row157)) : ¬ Hall G (decode row157) := excluded (data := [135451]) (fuel := 2) (by decide +kernel) G ht hc
def row158 : List Nat := [69,120,122,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no158 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row158)) : ¬ Hall G (decode row158) := excluded (data := [655377]) (fuel := 2) (by decide +kernel) G ht hc
def row159 : List Nat := [69,120,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no159 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row159)) : ¬ Hall G (decode row159) := excluded (data := [135495]) (fuel := 2) (by decide +kernel) G ht hc
def row160 : List Nat := [69,120,126,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no160 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row160)) : ¬ Hall G (decode row160) := excluded (data := [135517]) (fuel := 2) (by decide +kernel) G ht hc
def row161 : List Nat := [69,122,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no161 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row161)) : ¬ Hall G (decode row161) := excluded (data := [135509]) (fuel := 2) (by decide +kernel) G ht hc
def row162 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,71,88,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no162 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row162)) : ¬ Hall G (decode row162) := excluded (data := [278535,294919,327687,1327659,540968,468,655656,557392,426,655696,1585536,667904,31,103,409611,8801,9313,213002,152072,278691,4633,5145,330886,2722,1509510,9412,199,278627,426005,4633,5145,8801,9313,327878,330374,2722,1509510,8866,278555,278691,4633,5145,2722,8866,393243,8801,9313,1509510,9412]) (fuel := 50) (by decide +kernel) G ht hc
def row163 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,71,92,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no163 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row163)) : ¬ Hall G (decode row163) := excluded (data := [278535,294919,327687,802859,1583488,1585536,1648768,8801,9313,1716480,31,103,167,4633,5145,1543,2567,313,345,1327659,409611,1771648,1213520,1344597,1184025,1771648,281091,297989,540970,1082704,3079,280067,313,345,330758,868394,278691,295109,1069608,7188,1724680,281091,469,313,345,49177,427,557396,199,278627,4633,5145,327878,330246,84482,540970,557396,1065768,278555,103,167,4633,5145,1543,2567,313,345,393243,1771648,1213520,281091,7189,1724680,3079,280067,313,345,330758,868394,278691,295125,852118,1581520,199,278627,4633,5145,786646,327878,330374,802986,2722,8866,393243,999554]) (fuel := 96) (by decide +kernel) G ht hc
def row164 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,71,112,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no164 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row164)) : ¬ Hall G (decode row164) := excluded (data := [278535,294919,327687,1327659,549408,9412,10436,566336,8866,10402,1583488,1585536,600192,8801,9313,667904,31,103,167,4633,5145,426,468,147752,164176,410123,1771648,10375,278691,280067,295109,50689,199,9287,278627,281091,313,345,4633,5145,327878,84490,278555,9552,12624,9303,6666,121,345,3095,10375,6167,2567,4635,283147,281091,298005,49257,103,199,278627,281091,343,315,347,278827,12569,507912]) (fuel := 69) (by decide +kernel) G ht hc
def row165 : List Nat := [71,116,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no165 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row165)) : ¬ Hall G (decode row165) := excluded (data := [541747]) (fuel := 2) (by decide +kernel) G ht hc
def row166 : List Nat := [71,120,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no166 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row166)) : ¬ Hall G (decode row166) := excluded (data := [1083590]) (fuel := 2) (by decide +kernel) G ht hc
def row167 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,71,120,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no167 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row167)) : ¬ Hall G (decode row167) := excluded (data := [278535,294919,327687,1327659,1851946,1868884,1583488,1585536,1648768,8801,9313,667904,31,103,167,4633,5145,1543,2567,313,345,409611,1771648,1999952,281091,297989,541480,468,2722,295013,49249,11333,426005,8866,565584,3079,280067,313,345,330758,327846,1393194,213002,2064464,278691,295109,545320,1086548,6666,7188,676104,281091,469,313,345,49177,427,692496,199,278627,4633,5145,327878,330246,84482,3268,426,10436,426005,229396,13393,676104,278555,103,167,4633,5145,1543,2567,313,345,393243,1771648,1999952,281091,7189,676104,3079,280067,313,345,330758,327846,1393194,458778,2064464,278691,295125,468,676104,199,278627,4633,5145,327878,330246,84482,1312982,1313878,1327786,3268]) (fuel := 112) (by decide +kernel) G ht hc
def row168 : List Nat := [76,81,126,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no168 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row168)) : ¬ Hall G (decode row168) := excluded (data := [135518]) (fuel := 2) (by decide +kernel) G ht hc
def row169 : List Nat := [3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72,76,83,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no169 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row169)) : ¬ Hall G (decode row169) := excluded (data := [1589803,542209,558593,1902726,344074,409610,360468,426004,1970456,31,103,164176,4904,9000,1386624,167,1543,689233,660504,623621,101380,168976,558177,49249,14720,4633,545289,592390,82082,1654272,3079,558087,672265,1509504,7188,147752,5456,858118,6666,82082,3268,121,345,2722,98500,199,147752,5456,9552,8866,10402,1386626,98500,121,345,82082,1082580,541209,558103,689169,660504,623621,101380,168976,294935,103,164176,4904,558177,49249,9000,9412,426,49159,1065642,49315,278698,1447184,199,147752,5456,9552,1447184,1446272,4633,545289,541283,49249,592390,2722,10402,82082,123,98500,790555,278555,803339,820245,858118,6666,1382530,167,199,1593898,541191,49349,1394822,788503,1711184,1543,3079,672265,592902,1563,606723,5145,464896]) (fuel := 118) (by decide +kernel) G ht hc
def row170 : List Nat := [76,84,123,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no170 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row170)) : ¬ Hall G (decode row170) := excluded (data := [541751]) (fuel := 2) (by decide +kernel) G ht hc
def row171 : List Nat := [3,9,10,5,6,33,34,40,36,17,18,24,20,48,65,66,72,68,76,85,122]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no171 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row171)) : ¬ Hall G (decode row171) := excluded (data := [1589803,803338,344074,409610,870402,360468,426004,545288,659976,1543,2567,689169,660504,1147972,121,345,82082,14720]) (fuel := 19) (by decide +kernel) G ht hc
def row172 : List Nat := [3,9,10,5,6,17,18,24,20,33,34,40,36,48,65,66,72,68,76,87,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no172 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row172)) : ¬ Hall G (decode row172) := excluded (data := [1902726,344074,409610,360468,426004,1124480,667928,8866,10402,1073698,9412,10436,1090628,9000,12584,9552,12624,31,103,688209,8801,9313,6666,655704,199,671785,9287,1581538,557143,688209,8801,9313,6666,655704,103,199,671785,9303,1581538]) (fuel := 40) (by decide +kernel) G ht hc
def row173 : List Nat := [76,92,115,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no173 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row173)) : ¬ Hall G (decode row173) := excluded (data := [541751]) (fuel := 2) (by decide +kernel) G ht hc
def row174 : List Nat := [3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72,76,93,114]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no174 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row174)) : ¬ Hall G (decode row174) := excluded (data := [1606741,1902726,803338,344074,409610,870402,360468,426004,1970456,937992,1090624,31,103,1184080,1065569,49249,1098817,6666,858114,1344596,1378500,121,345,82082,9412,1082564,1115332,1561,5145,81927,98311,1073249,549418,558109,199,147752,14720,4633,5145,82082,121,1147972,558103,1213520,103,199,147752,1185040,1066529,1098817,50689,426,854402,3268,1561,5145,14784,1543,3079,8866,10402,787479,103,1184080,1065569,49249,1098817,6666,858114,1344596,1378500,121,345,7190,81927,4635,5147,1147972,199,147752,14720,4633,5145,855046,82082,123,1147972,278555,7188,81927,103,1184080,790555,858114,199,4904,468,1563,4633,7698,82082,123,1147972]) (fuel := 104) (by decide +kernel) G ht hc
end TripleProof008

open RamseyRowCertificate
namespace TripleProof009
def row175 : List Nat := [3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72,76,95,112]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no175 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row175)) : ¬ Hall G (decode row175) := excluded (data := [344074,409610,360468,426004,1073696,1090624,1124480,9000,12584,9552,12624,1192192,8866,10402,9412,10436,31,103,6666,121,345,82082,50689,164176,199,7188,121,313,6666,98500,50689,147752,558103,426,1561,5145,84482,49249,168976,1543,3079,468,1563,541211,4633,855046,426,278698,9763,81927,163865,1633,507905,82082,121,313,1321344]) (fuel := 58) (by decide +kernel) G ht hc
def row176 : List Nat := [3,9,10,5,6,17,18,24,20,33,34,40,36,48,65,66,72,68,76,112,119]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no176 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row176)) : ¬ Hall G (decode row176) := excluded (data := [344074,409610,360468,426004,549408,566336,600192,1192216,8866,10402,9412,10436,9000,12584,9552,12624,31,103,6666,121,345,82082,50689,164176,199,7188,121,313,6666,98500,50689,147752,294935,103,6666,121,345,82082,50689,164176,199,7188,123,313,6666,98500,50689,147752,278555,103,6666,121,345,82082,50689,164176,199,7188,123,313,6666,281098,84482,8763,507905]) (fuel := 66) (by decide +kernel) G ht hc
def row177 : List Nat := [76,112,125,3,6,5,10,9,18,17,20,24,34,33,36,40,48,66,65,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no177 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row177)) : ¬ Hall G (decode row177) := excluded (data := [541735,1083527,655441,1179729,786593,1310881,200962,336386,607234,1148930,70928,83216,75296,83488,72000,100672,76416,100992,69127,52231,84999,543751,1575943,1216576,393992,1351808,1590279,1836039,1345543,811040,1099783,675856,393992,811040,122887,1575943,1216576,393992,1351808,1590279,1836039,1345543,811040,101383,1084423,574471,656656,405512,788000,271013,265735,405512,656656,574471,1867783,787975,574471,803847,543751,1836039,1099783,1970183,1867783,263845,1970438,968]) (fuel := 67) (by decide +kernel) G ht hc
def row178 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,76,112,127]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no178 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row178)) : ¬ Hall G (decode row178) := excluded (data := [344074,409610,360468,426004,549408,566336,600192,9000,12584,9552,12624,667904,8866,10402,9412,10436,31,103,6666,121,345,82082,50689,164176,199,7188,121,313,6666,98500,50689,147752,294935,103,6666,121,345,82082,50689,164176,199,7188,123,313,6666,98500,50689,147752,278555,103,6666,121,345,82082,50689,164176,199,7188,123,313,6666,281098,84482,8763,507905]) (fuel := 66) (by decide +kernel) G ht hc
def row179 : List Nat := [76,113,118,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no179 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row179)) : ¬ Hall G (decode row179) := excluded (data := [135454]) (fuel := 2) (by decide +kernel) G ht hc
def row180 : List Nat := [76,113,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no180 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row180)) : ¬ Hall G (decode row180) := excluded (data := [541719]) (fuel := 2) (by decide +kernel) G ht hc
def row181 : List Nat := [76,113,126,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no181 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row181)) : ¬ Hall G (decode row181) := excluded (data := [135518]) (fuel := 2) (by decide +kernel) G ht hc
def row182 : List Nat := [76,115,116,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no182 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row182)) : ¬ Hall G (decode row182) := excluded (data := [541751]) (fuel := 2) (by decide +kernel) G ht hc
def row183 : List Nat := [76,115,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no183 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row183)) : ¬ Hall G (decode row183) := excluded (data := [541751]) (fuel := 2) (by decide +kernel) G ht hc
def row184 : List Nat := [76,116,121,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no184 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row184)) : ¬ Hall G (decode row184) := excluded (data := [541719]) (fuel := 2) (by decide +kernel) G ht hc
def row185 : List Nat := [76,116,123,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no185 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row185)) : ¬ Hall G (decode row185) := excluded (data := [541751]) (fuel := 2) (by decide +kernel) G ht hc
def row186 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,76,117,122]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no186 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row186)) : ¬ Hall G (decode row186) := excluded (data := [1589803,1606741,344074,409610,360468,426004,31,103,1184080,6666,164176,1213520,1543,3079,152072,49249,167,49159,426,81927,5643,858242,593030,7188,5643,858246,623685,1561,606755,542251,121,313,792962,593030,98311,7188,5643,858246,4633,593030,101382,311307,49177,543266,1720873,147752,464896,98500,2080832,49159,426,49177,81927,5643,593030,623685,5643,1082457,1561,606755,1184056,98311,5643,4633,593030,101382,311307,49177,426,2722,468,199,147752,558151,1213520,1185040,50689,426,168976,2567,49159,6666,81927,363,854402,592070,468,363,854406,623685,121,606755,541291,1625,4633,792962,592070,98311,468,363,854406,313,592070,98502,311307,49177,541346,1720873,152072,459136,101380,2081792,49159,6666,49177,81927,363,592070,623685,363,121,606755,1184536,98311,363,313,592070,98502,311307,49177,6666,2722,7188,1543,3079,1720873,152072,459136,464896,81927,313,345,4633,606754,468,7188,590919,121,592034,1561,592514,294935,103,1184080,6666,164176,1213520,1543,3079,152072,49249,5143,167,858242,81927,98311,623685,1563,606755,315,792962,1720873,147752,464896,81927,98311,98501,623685,1563,606755,1184056,49159,81927,4635,5147,574533,593030,426,199,147752,558151,1213520,1185040,50689,426,168976,343,2567,854402,81927,98311,623685,123,606755,4635,792962,1720873,152072,459136,81927,98311,623685,123,606755,1184536,49159,81927,315,347,574533,592070,6666,1543,3079,1720873,152072,459136,464896,81927,313,345,4633,606754,468,7188,343,1841540,5143,1086549,590919,5145,1082709,590919,345,278555,103,1184080,6666,164176,426,1213520,1543,3079,152072,49249,5143,167,792962,315,345,592034,1084500,1720873,147752,464896,81927,98501,1900741,623685,1563,606755,1184056,81927,4635,5147,593030,199,147752,1543,1213520,1185040,50689,426,168976,6666,343,2567,792962,4635,5145,606754,123,592070,1720873,152072,459136,81927,623685,123,606755,1184536,81927,315,347,592070,3079,1720873,152072,459136,464896,81927,313,345,4633,606754,468,541346,1563,590919,123,82082]) (fuel := 322) (by decide +kernel) G ht hc
def row187 : List Nat := [77,82,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no187 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row187)) : ¬ Hall G (decode row187) := excluded (data := [135509]) (fuel := 2) (by decide +kernel) G ht hc
def row188 : List Nat := [3,10,9,6,5,34,33,40,36,18,17,24,20,48,66,65,72,68,77,84,122]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no188 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row188)) : ¬ Hall G (decode row188) := excluded (data := [1344597,820244,360468,426004,545288,659976,1543,2567,793616,824336,922640,409611,213002,507906,6666,667904,9797,1090629,8743,1073699,9313,10886,1124486,12842,49249,13396]) (fuel := 27) (by decide +kernel) G ht hc
def row189 : List Nat := [3,10,9,6,5,18,17,24,20,34,33,40,36,48,66,65,72,68,77,86,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no189 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row189)) : ¬ Hall G (decode row189) := excluded (data := [802859,819285,1589802,1344596,360468,426004,540968,655656,103,167,1124480,9552,50689,12624,6666,31,278543,1543,426,1581474,2567,49159,1090628,667928,98311,311307,1411206,660232,295252,3079,660232,295252,294941,468,295252,298004,1346628,125,1116326,294935,278555,1543,786715,921882,950353,426,1581474,173136,3079,660232,295252]) (fuel := 52) (by decide +kernel) G ht hc
end TripleProof009

open RamseyRowCertificate
namespace TripleProof010
def row190 : List Nat := [77,92,114,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no190 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row190)) : ¬ Hall G (decode row190) := excluded (data := [131411]) (fuel := 2) (by decide +kernel) G ht hc
def row191 : List Nat := [77,94,112,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no191 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row191)) : ¬ Hall G (decode row191) := excluded (data := [131419]) (fuel := 2) (by decide +kernel) G ht hc
def row192 : List Nat := [3,6,5,10,9,18,17,20,24,34,33,36,40,48,66,65,68,72,77,112,118]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no192 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row192)) : ¬ Hall G (decode row192) := excluded (data := [1344597,1589794,360468,426004,1581728,1583264,549408,566336,600192,9552,12624,667904,9412,10436,31,820308,278543,103,6666,121,345,82082,50689,1131042,1561,4633,426,1543,3079,1066531,295124,312341,147993,923920,199,659752,7188,121,313,6666,300052,1344583,49159,98311,311307,1587720,294941,9000,12584,327695,8801,9313,103,6666,9309,121,298004,199,7188,121,313,8761,6666,1131042,334852,98311,507905,8801,9313,8751,7188,121,1410117,1131043,8761,103,167,6666,125,298004,294935,278555,103,6666,121,345,82082,50689,295124,199,147752,50689,295124,1561,4633,426,9303,507905]) (fuel := 99) (by decide +kernel) G ht hc
def row193 : List Nat := [77,112,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no193 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row193)) : ¬ Hall G (decode row193) := excluded (data := [135509]) (fuel := 2) (by decide +kernel) G ht hc
def row194 : List Nat := [77,112,126,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no194 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row194)) : ¬ Hall G (decode row194) := excluded (data := [135517]) (fuel := 2) (by decide +kernel) G ht hc
def row195 : List Nat := [77,114,116,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no195 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row195)) : ¬ Hall G (decode row195) := excluded (data := [270886]) (fuel := 2) (by decide +kernel) G ht hc
def row196 : List Nat := [77,114,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no196 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row196)) : ¬ Hall G (decode row196) := excluded (data := [135509]) (fuel := 2) (by decide +kernel) G ht hc
def row197 : List Nat := [77,116,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no197 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row197)) : ¬ Hall G (decode row197) := excluded (data := [135447,135495,68871,655441,1179729,84998,101382,607238,1148934,70930,83218,200978,72004,100676,134407,1214471,184327,672775]) (fuel := 19) (by decide +kernel) G ht hc
def row198 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,77,116,122]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no198 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row198)) : ¬ Hall G (decode row198) := excluded (data := [1327659,803370,344074,409610,1606740,600192,9000,12584,31,278543,103,1184080,6666,283146,49249,164176,50689,1213520,1543,3079,468,1581508,167,49159,426,278826,1574340,5643,1561,803490,98311,1073705,7188,1612804,311819,788898,199,7188,1588228,1543,1213520,1185040,426,278826,50689,1216784,49249,2567,49159,6666,283146,1580100,363,121,788898,98311,1073705,468,1606084,311339,793218,3079,468,558151,49159,81927,1073705,311317,870534,360469,1073705,507905,1192216,98311,1073705,81927,1073705,311317,870534,360469,1073705,507905,1192216,294941,103,1184080,6666,283146,49249,1612804,199,7188,1588228,1073705,98311,360469,507905,1192216,294935,278555,327703,1073705,1090641,8801,9313,8866,10402,1192216,9552,12624,103,6666,283146,49249,801282,560196,121,345,9305,101380,199,7188,123,8763,313,592070,281098,81927,507905,1192216,1073705,1090645,8801,9313,8866,10402,1581508,8743,1588740]) (fuel := 140) (by decide +kernel) G ht hc
def row199 : List Nat := [3,9,10,5,6,17,18,24,20,33,34,40,36,48,65,66,72,68,79,84,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no199 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row199)) : ¬ Hall G (decode row199) := excluded (data := [540968,655656,557392,655696,1843680,1585536,1124480,667904,31,278543,103,409611,8801,9313,213002,507906,426,9000,50689,12584,152072,1065634,82082,1132674,1147972,121,361493,345,1773824,199,426005,4633,5145,8801,9313,229396,13393,1131042,121,313,1116802,786928,294941,468,327695,8801,9313,152072,1065634,1561,4633,167,199,393231,278699,1082564,98311,360469,507905,8801,9313,426,1082564,9305,98500,294935,278555,426,327703,8801,9313,152072,1065634,82082,1132674,7188,1147972,1117316,1561,5145,215,167,475142,81927,344075,507905,8801,9313,468,1065634,8761,82082]) (fuel := 93) (by decide +kernel) G ht hc
def row200 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,79,92,112]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no200 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row200)) : ¬ Hall G (decode row200) := excluded (data := [802859,1843680,1073696,1090624,1583488,1585536,1648768,1716480,31,278543,103,167,4633,5145,1543,2567,313,345,49159,8866,10402,468,819412,300053,50689,168976,409611,1771648,98311,311307,12569,507920,49159,8866,10402,468,819412,300053,302593,49249,1098273,50689,954648,9000,98311,311307,11333,12841,8801,9313,884870,300053,283147,13393,507920,3079,313,345,49159,8866,10402,468,4905,819412,300053,50689,852134,360469,9763,9001,495640,98311,311307,12569,507920,1543,2567,313,345,49159,8866,10402,7188,4904,12584,507912,98311,311307,9413,9001,8801,9313,884870,427,278699,9553,507920,49159,8866,10402,10375,507905,507908,98311,10375,507906,3079,313,345,49159,8866,10402,7188,4904,469,295253,427,278827,1561,4633,50689,852358,84482,98311,311307,9413,9001,469,295253,50691,278699,886918,199,4633,5145,852166,786914,1543,5456,9552,507920,3079,313,345,344075,8801,9313,868394,213002,9287,229396,294941,9412,10436,9000,12584,327695,8801,9313,103,167,4633,5145,786606,300053,49249,852110,884870,4623,283147,802986,7188,10375,313,345,10794,507906,507906,199,5149,300053,4633,49249,786638,281099,313,12569,507920,98311,360469,507905,8801,9313,8866,10402,9552,12624,8751,7188,121,313,2575,10375,6159,300053,786916,294935,278555,8866,10402,9552,12624,327703,8801,9313,103,6666,167,4635,283147,5145,49249,852118,868486,5143,300053,819412,10375,313,345,11348,507908,507908,199,4633,786646,81927,344075,507905,8801,9313,9412,10436,9000,12584,9303,6666,121,345,3095,10375,6167,283147,786914]) (fuel := 255) (by decide +kernel) G ht hc
def row201 : List Nat := [79,112,116,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no201 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row201)) : ¬ Hall G (decode row201) := excluded (data := [82950]) (fuel := 2) (by decide +kernel) G ht hc
def row202 : List Nat := [79,112,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no202 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row202)) : ¬ Hall G (decode row202) := excluded (data := [69383,135517,84998,101382,607238,1148934,200962,336386,541751,271015,1083591,249,131193,262377,75296,83488,72000,100672,3975,43655,273031,1313415,1590278,1106055,1351815,265991,283911,1110023,1319559,1052295,1052423,323591,275207,291079,1852423,1091719,323591,1852423,1052295,1052423,291079,1084039,303751,265991,1852423,1106055,283911,1110023,968,2504,20601,151641,134023,134919,249,262329,131289,70928,83216,76416,100992,3911,39239,137543,1182023,1590278,1101895,1216583,134919,157191,1110023,1184071,1051975,1052423,192519,144135,1705223,160263,1721351,1087559,192519,1721351,1051975,1052423,160263,1083719,168263,134919,1721351,1101895,157191,1110023,968,2760,24761,286889,265031,265991,249,262329,131289,70928,83216,76416,100992,3879,26151,271911,788007,1607686,581671,811047,265991,301319,585735,795175,527911,528135,323591,275207,307463,1869831,549927,323591,1869831,527911,528135,307463,542247,287271,265991,1869831,581671,301319,585735,824,1336,37081,168025,132903,134919,135511,249,131193,262377,75296,83488,72000,100672,3863,21783,136471,656663,1607686,577559,675863,134919,174599,585735,659735,527639,528135,192519,144135,1706247,176647,1738759,545815,192519,1738759,527639,528135,176647,541975,151831,134919,1738759,577559,174599,585735,824,1592,41193,303273,263959,265991]) (fuel := 187) (by decide +kernel) G ht hc
end TripleProof010

open RamseyRowCertificate
namespace TripleProof011
def row203 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,79,116,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no203 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row203)) : ¬ Hall G (decode row203) := excluded (data := [1843680,1583488,1585536,600192,1716480,31,278543,103,167,4633,5145,1543,2567,313,345,49159,81927,8801,9313,278827,1082704,426,543266,608386,283147,1086544,344075,623684,98311,311307,8801,9313,507906,1213520,49159,81927,8801,9313,803371,1327659,6667,1086544,283147,541346,82082,608386,468,1065768,1344597,6667,1348689,283147,541346,82082,608386,468,1065768,820309,1588737,6667,1086544,283147,541346,82082,608386,468,1065768,344075,361493,84483,101381,335361,507905,12569,12841,606754,98311,311307,8801,9313,507906,1213520,3079,313,345,49159,81927,8801,9313,278827,295253,4905,9001,14081,213002,164176,426,855174,213002,11398,9003,295253,393557,1771648,344075,623684,98311,311307,8801,9313,507906,8866,10402,549410,11398,426,468,1065768,1543,2567,313,345,49159,81927,8801,9313,427,1082704,278827,543266,608386,84482,7188,1069608,344075,360533,82083,98501,328161,507905,12569,9001,606754,98311,311307,8801,9313,507906,1213520,854151,8801,9313,10375,409611,213002,507906,1090640,8867,10403,426005,549410,507908,81927,98311,344075,360469,507905,8801,9313,9000,468,12584,7188,1073704,10375,566340,3079,313,345,49159,81927,8801,9313,427,295253,9001,9413,213002,164176,278827,543266,608386,84482,7188,1069608,344075,360533,82083,98501,328161,507905,12569,9001,606754,98311,311307,8801,9313,507906,8867,10402,549410,9351,7188,1069608,199,4633,5145,1543,2567,313,345,49159,81927,8801,9313,278827,1082704,426,1835490,543266,608386,283147,300053,1069608,344075,623684,98311,311307,8801,9313,507906,8866,10402,549410,10438,6666,468,278827,1185040,49159,81927,8801,9313,278635,803371,1327659,6667,300053,12841,11333,281099,49249,213002,168976,283147,11333,426005,12841,7189,300053,2080896,1344597,6667,300053,12841,11333,281099,1317417,1331753,1851872,283147,11333,426005,12841,7189,300053,2080896,820309,1588737,6667,300053,12841,11333,281099,566341,507912,283147,11333,426005,822341,49177,12841,792647,7189,608386,121,345,1769856,409611,10787,7189,298005,427029,1184040,344075,361493,84483,101381,335361,507905,12569,12841,606754,98311,311307,8801,9313,507906,10787,8866,549410,10311,468,1065768,3079,313,345,820295,49159,81927,8801,9313,9287,1090640,426005,1771648,344075,623684,98311,311307,8801,9313,507906,9287,549410,803371,820309,81927,8801,9313,9287,1090640,549411,507908,344075,853063,294941,327695,8801,9313,103,167,4633,5145,1543,2567,313,345,278827,5457,283147,4623,300053,9553,49249,12843,4905,296277,886918,303,295253,426,558276,803371,1327659,6667,13393,10787,8866,549410,507920,283147,7189,300053,624772,1344597,6667,13393,10787,1348689,886918,1868256,283147,7189,300053,624772,820309,1588737,6667,13393,10787,549411,507920,283147,7189,300053,624772,3079,313,345,278827,803371,1327659,283147,5457,12625,12641,8866,10402,549410,507920,300053,6666,559300,1344597,1446169,1771648,820309,1327659,283147,5457,12625,549411,507920,300053,6666,559300,1344597,1446169,1771648,303,295253,426,558276,1543,2567,313,345,427,9553,8867,10402,549410,507920,278827,469,295253,624772,10375,409611,213002,507906,1090640,549410,3079,313,345,427,278699,295125,558276,280075,1561,541346,1069608,7188,2722,10402,409611,9553,213002,12569,1775616,278827,469,295253,624772,199,4633,5145,1543,2567,313,345,278827,5457,9553,14081,8866,10402,549410,507920,295253,426,558276,278635,803371,1327659,6667,281099,560196,1065768,468,2722,8866,409611,13393,213002,623684,560196,1344597,6667,281099,560196,1065768,468,2722,8866,409611,13393,1090641,507906,560196,820309,1588737,6667,281099,822341,1065768,468,2722,8866,409611,13393,213002,623684,822341,121,345,1769856,409611,10787,393245,1196584,3079,313,345,9287,409611,1771648,549410,98311,360469,507905,8801,9313,9000,12584,1073704,9412,10436,566340,8866,10402,9552,12624,8751,7188,121,313,2575,10375,6159,300053,103,167,283147,12573,6159,3079,333831,82082,294935,278555,327703,8801,9313,103,167,4633,5145,1543,2567,313,345,393243,1771648,1213520,393243,1769856,313,345,1771648,278827,1082704,281099,11333,12569,229396,1213520,3079,313,345,5143,1086544,283147,870534,278827,295253,1065768,1543,2567,313,345,393243,1771648,1775616,4633,5145,427,1082704,278827,9413,12569,229396,1213520,10375,393243,213002,566340,458774,1090640,8867,10403,426005,549410,507908,3079,313,345,1563,393243,1771648,1775616,4633,5143,1086544,283179,278699,9413,12585,8867,426069,1196584,280075,5145,1773824,1775616,393243,8867,469,295125,426069,1180456,199,4633,5145,1543,2567,313,345,343,1082704,278827,870534,283147,300053,1069608,123,393243,1769856,313,1771648,343,1082704,279339,281099,11333,9001,10787,427029,1196584,278635,345,1769856,393243,10787,7189,298005,427029,1184040,3079,313,345,343,295253,4905,5143,300053,279339,4905,5143,300053,81927,344075,507905,8801,9313,9000,12584,1073704,9412,10436,566340,8866,10402,9552,12624,9303,6666,121,345,3095,10375,6167,283147,103,199,300053,12571,6167,2567,333831,98500]) (fuel := 786) (by decide +kernel) G ht hc
end TripleProof011

open RamseyRowCertificate
namespace TripleProof012
def row204 : List Nat := [81,92,110,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no204 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row204)) : ¬ Hall G (decode row204) := excluded (data := [131411]) (fuel := 2) (by decide +kernel) G ht hc
def row205 : List Nat := [81,94,108,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no205 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row205)) : ¬ Hall G (decode row205) := excluded (data := [131419]) (fuel := 2) (by decide +kernel) G ht hc
def row206 : List Nat := [81,100,126,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no206 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row206)) : ¬ Hall G (decode row206) := excluded (data := [135517]) (fuel := 2) (by decide +kernel) G ht hc
def row207 : List Nat := [81,102,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no207 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row207)) : ¬ Hall G (decode row207) := excluded (data := [135509]) (fuel := 2) (by decide +kernel) G ht hc
def row208 : List Nat := [81,108,110,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no208 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row208)) : ¬ Hall G (decode row208) := excluded (data := [270502]) (fuel := 2) (by decide +kernel) G ht hc
def row209 : List Nat := [81,108,118,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no209 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row209)) : ¬ Hall G (decode row209) := excluded (data := [135453]) (fuel := 2) (by decide +kernel) G ht hc
def row210 : List Nat := [81,108,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no210 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row210)) : ¬ Hall G (decode row210) := excluded (data := [135255]) (fuel := 2) (by decide +kernel) G ht hc
def row211 : List Nat := [81,108,126,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no211 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row211)) : ¬ Hall G (decode row211) := excluded (data := [135517]) (fuel := 2) (by decide +kernel) G ht hc
def row212 : List Nat := [81,110,116,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no212 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row212)) : ¬ Hall G (decode row212) := excluded (data := [135445]) (fuel := 2) (by decide +kernel) G ht hc
def row213 : List Nat := [81,110,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no213 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row213)) : ¬ Hall G (decode row213) := excluded (data := [135509]) (fuel := 2) (by decide +kernel) G ht hc
def row214 : List Nat := [83,92,108,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no214 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row214)) : ¬ Hall G (decode row214) := excluded (data := [541751,1083591,131419,131849,262921,84998,101382,607238,1148934,656439,787511,135511,1704023,70928,83216,803878,274953,405513,1345670,68887,3411,1441991,1966151,133459,68663,527415,1050855,1835175,76416,1179987,1183828,72000,100672,1345670,1050839,1181783,527415,675860,659543,104518,118854,100672,1345670,3411,133459,527415,675862,1704023,1966151,655699,87062,118806,1345670,3411,803878,1966103,262713,1311395,1051331,1313411,786489,200985,336425,1311369,70409,74505,286884,303268,1214534,68663,69159,3747,3875,1051075,83216,917559,1966119,131385,1179987,1051075,1182019,655417,200985,336425,1179977,70409,74505,151636,168020,1345670,68663,68887,3411,3859,1051331,83488]) (fuel := 97) (by decide +kernel) G ht hc
def row215 : List Nat := [83,100,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no215 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row215)) : ¬ Hall G (decode row215) := excluded (data := [541751,135517,131849,262921,115718,607238,151570,544786,286754,548898,21776,83216,26144,83488,656439,200969,525369,786489,655641,786985,13065,917559,1966119,401451,131385,655417,336393]) (fuel := 28) (by decide +kernel) G ht hc
def row216 : List Nat := [83,108,108,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no216 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row216)) : ¬ Hall G (decode row216) := excluded (data := [135254]) (fuel := 2) (by decide +kernel) G ht hc
def row217 : List Nat := [83,108,116,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no217 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row217)) : ¬ Hall G (decode row217) := excluded (data := [541751,135453,131849,262921,84998,101382,607238,1148934,656439,787511,135511,271015,1845,525621,70933,336421,1573943,200969,525369,1179993,1704025,655641,1311401,1835177,786985,969,200981,75301,336421,118806,122918,1216578,1575942,1590278,1351810,83220,1179977,70409,74505,1051073,286882,67365,200981,1573943,1337,1179993,1311401,1050825,1179849,1310921,200969,1704025,1835177,786985,969,525877,67349,336421,1573943,1593,1179993,1311401,1050825,1179849,1310921,200969,1704025,655641,1835177,969,271019,525879,69159,133449,1181889,1182017,20536,24632,39232,303266,525621,1998855,67365,235526,200981,1573943,200969,525369,1179993,1704025,655641,1311401,1835177,786985,969,1845,67349,336423,1573943,1593,1179993,1311401,1050825,1179849,1310921,200969,1704025,655641,1835177,969,69383,135515,525623,68887,264841,1312961,1313409,20536,24632,43648,168018,525877,1998855,67349,370694,336421,1573943,200969,525369,1179993,1704025,655641,1311401,1835177,786985,969,1845,67365,200983,1573943,1337,1179993,1311401,1050825,1179849,1310921,200969,1704025,1835177,786985,969,1966103,67349,70933,921623,200981,66869,75301,336421,786489,1311369,70409,795173,74505,656661,405513,917559,1966119,67365,75301,925735,336421,67125,70933,200981,655417,1179977,70409,74505,659733,788005,405513]) (fuel := 183) (by decide +kernel) G ht hc
def row218 : List Nat := [83,108,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no218 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row218)) : ¬ Hall G (decode row218) := excluded (data := [541751,135511,271015,1083591,135517,131849,262921,84998,101382,607238,1148934,656439,787511,659543,104518,118854,100672,303270,825,1337,525617,168022,1214534,69413,233542,1704023,1966151,87062,118806,303270,1214534,151638,672790,217110,68663,1345670,1966103,262713,786489,200985,336425,1311369,70409,74505,1051329,1313409,87062,397399,66679,68695,921623,405513,83030,83488,917559,1966119,131385,655417,336425,200985,1179977,70409,74505,1051073,1182017,151638,168022,87062,675862,525873,788001,405513,91174]) (fuel := 74) (by decide +kernel) G ht hc
def row219 : List Nat := [84,88,111,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no219 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row219)) : ¬ Hall G (decode row219) := excluded (data := [69383]) (fuel := 2) (by decide +kernel) G ht hc
def row220 : List Nat := [3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,84,89,110]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no220 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row220)) : ¬ Hall G (decode row220) := excluded (data := [1589803,802858,786850,278690,327842,999426,295108,327876,540968,655656,338048,31,103,688209,655704,164176,49159,98311,8801,9313,84482,468,540729,1147924,199,1213460,1543,3079,1635,9313,81927,98311,1655307,540779,121,229396,1082391,1213460,103,167,688209,655704,5456,6666,3268,50689,2722,8866,1974720,1543,3079,557393,688408,164176,103,199,1213460,1635,9313,81927,1655307,123,229396]) (fuel := 64) (by decide +kernel) G ht hc
def row221 : List Nat := [3,9,10,5,6,17,18,24,20,33,34,40,36,48,65,66,72,68,91,84,108]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no221 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row221)) : ¬ Hall G (decode row221) := excluded (data := [1970456,540968,655656,557392,655696,1585536,667904,31,103,1196554,1633,8801,147481,163865,213002,1213460,167,279079,1543,2567,295013,296517,4633,5145,168977,4904,199,294983,278627,4633,5145,327878,426,786914,1213460,1633,9313,147481,163865,152073,344198,1131018,363,121,330886,1196554,294999,1196554,1633,8801,147483,163865,213002,1213460,167,279079,1543,2567,295013,296517,4633,5145,168977,4904,103,199,278627,4633,5145,327878,426,786914,1213460,1633,9313,147481,163865,152073,344198,343,470,330374,1131018,123,330886,1196554]) (fuel := 87) (by decide +kernel) G ht hc
def row222 : List Nat := [84,92,107,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no222 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row222)) : ¬ Hall G (decode row222) := excluded (data := [541751,131411,3347,132371,525587,1703955,262819,3619,263715,525859,1835043,84995,527363,1051651,607235,671799,1181955,1843,1313283,802871,917559,1181955,1843,1313283]) (fuel := 25) (by decide +kernel) G ht hc
def row223 : List Nat := [84,93,106,3,9,10,5,6,17,18,24,20,33,34,40,36,48,65,66,72,68]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no223 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row223)) : ¬ Hall G (decode row223) := excluded (data := [131411,3395,133443,1050947,1704003,264833,1051265,1148929,271022,286756,548900,12488,41160,117760,1336,1319076,1835172,659484,544820,675860,1592,13064,74504,1183838,607268,1179848,57508,100675,1048826,1179770,1216576]) (fuel := 32) (by decide +kernel) G ht hc
def row224 : List Nat := [3,9,10,5,6,17,18,24,20,33,34,40,36,48,65,66,72,68,84,95,104]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no224 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row224)) : ¬ Hall G (decode row224) := excluded (data := [1067522,1116674,1084420,1117188,278824,393512,295248,393552,14720,1124480,405760,31,103,213002,1561,5145,167,229396,199,4633,229396,557143,213002,1561,5145,167,229396,103,199,4633,229396]) (fuel := 32) (by decide +kernel) G ht hc
def row225 : List Nat := [84,100,123,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no225 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row225)) : ¬ Hall G (decode row225) := excluded (data := [541751]) (fuel := 2) (by decide +kernel) G ht hc
def row226 : List Nat := [84,101,122,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no226 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row226)) : ¬ Hall G (decode row226) := excluded (data := [541747]) (fuel := 2) (by decide +kernel) G ht hc
def row227 : List Nat := [84,103,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no227 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row227)) : ¬ Hall G (decode row227) := excluded (data := [541747]) (fuel := 2) (by decide +kernel) G ht hc
end TripleProof012

open RamseyRowCertificate
namespace TripleProof013
def row228 : List Nat := [84,104,119,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no228 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row228)) : ¬ Hall G (decode row228) := excluded (data := [541749]) (fuel := 2) (by decide +kernel) G ht hc
def row229 : List Nat := [3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72,104,84,125]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no229 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row229)) : ¬ Hall G (decode row229) := excluded (data := [543234,592386,560132,592900,278824,393512,295248,393552,14720,600192,405760,31,103,213002,1561,5145,167,229396,199,4633,229396,103,213002,1561,5145,167,229396,199,4633,229396]) (fuel := 31) (by decide +kernel) G ht hc
def row230 : List Nat := [3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72,104,84,127]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no230 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row230)) : ¬ Hall G (decode row230) := excluded (data := [543234,592386,560132,592900,278824,393512,295248,393552,14720,600192,405760,31,103,213002,1561,5145,167,229396,199,4633,229396,103,213002,1561,5145,167,229396,199,4633,229396]) (fuel := 31) (by decide +kernel) G ht hc
def row231 : List Nat := [84,105,110,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no231 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row231)) : ¬ Hall G (decode row231) := excluded (data := [135262]) (fuel := 2) (by decide +kernel) G ht hc
def row232 : List Nat := [84,105,118,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no232 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row232)) : ¬ Hall G (decode row232) := excluded (data := [541749]) (fuel := 2) (by decide +kernel) G ht hc
def row233 : List Nat := [84,105,122,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no233 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row233)) : ¬ Hall G (decode row233) := excluded (data := [135502]) (fuel := 2) (by decide +kernel) G ht hc
def row234 : List Nat := [84,105,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no234 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row234)) : ¬ Hall G (decode row234) := excluded (data := [135510]) (fuel := 2) (by decide +kernel) G ht hc
def row235 : List Nat := [84,105,126,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no235 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row235)) : ¬ Hall G (decode row235) := excluded (data := [135518]) (fuel := 2) (by decide +kernel) G ht hc
def row236 : List Nat := [107,108,84,3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no236 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row236)) : ¬ Hall G (decode row236) := excluded (data := [541751,131419,115718,607238,151572,544788,286756,548900,656439,787511,1843,525619,3411,264867,1181891,1312963,1182019,1311395,1573943,1704019,1835171,110785,133459,527411,3747,264867,84998,39232,43680,55376,1441987,59552,3875,133459,1181891,1312963,1182019,1313411,1704019,1968131,80193,525875,3859,264867,1181891,1312963,1182019,1311395,1835171,1968131,80513,1966103,786488,70408,525875,787107,1311395,1051331,1313411,1966595,336521,1311369,110729,1998855,100992,917559,1966119,655416,70408,525875,787107,788003,1998855,110729]) (fuel := 75) (by decide +kernel) G ht hc
def row237 : List Nat := [84,107,116,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no237 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row237)) : ¬ Hall G (decode row237) := excluded (data := [541749]) (fuel := 2) (by decide +kernel) G ht hc
def row238 : List Nat := [84,107,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no238 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row238)) : ¬ Hall G (decode row238) := excluded (data := [1083590]) (fuel := 2) (by decide +kernel) G ht hc
def row239 : List Nat := [84,107,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no239 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row239)) : ¬ Hall G (decode row239) := excluded (data := [541751,84997,607237,132369,525585,263713,525857,135518,671799,802871,135511,271015,68885,1313408,330503,1968135,69157,273062,225302,258054,101381,143450,548919,143639,155927,483335,1182016,199431,83221,330279,336423,12490,41162,270538,143434,1089730,13064,544823,675863,26144,338439,548919,1509383,1589303,273062,548919,143450,26144,1851431,1982471,287271,83493,200983,12490,69157,83493,1590277,75296,143434,336423,90167,403975,83221,393992,70928,397642,201046,69157,1444103,1968135,83493,1720343,66359,1851431,1590309,118870,127046,74295,1353862,3408,270538,336423,26149,549925,76551,336647,1575941,393418,1310922,397386,1343682,36117,39254,1968135,3744,12490,41162,270538,143434,1089730,3408,264871,1313415,1443975,1968135,69253,1835175,199431,541861,675856,72455,203078,330503,1509383,75296,133463,1313408,1179991,1841,1592,131927,1966151,541781,287271,83493,68933,330503,287398,248,26144,143434,401546,475655,1982471,258054,50725,303782,57910,43648,68423,1966151,330503,541781,968,2760,286890,83221,1117189,1148933,1081546,1179850,1982471,287271,344615,1509383,3808,1704023,68423,3413,1966151,68423,1966103,786488,70408,74504,675856,1968135,137546,273034,2504,2760,1835168,1182016,1841,1313408,917559,1966119,655416,70408,74504,811040,1968135,137546,273034,2504,2760,1704016,1182016,131385,1841,1313408]) (fuel := 192) (by decide +kernel) G ht hc
def row240 : List Nat := [84,108,115,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no240 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row240)) : ¬ Hall G (decode row240) := excluded (data := [541751]) (fuel := 2) (by decide +kernel) G ht hc
def row241 : List Nat := [84,108,121,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no241 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row241)) : ¬ Hall G (decode row241) := excluded (data := [541719]) (fuel := 2) (by decide +kernel) G ht hc
def row242 : List Nat := [84,108,123,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no242 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row242)) : ¬ Hall G (decode row242) := excluded (data := [541751]) (fuel := 2) (by decide +kernel) G ht hc
def row243 : List Nat := [84,109,114,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no243 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row243)) : ¬ Hall G (decode row243) := excluded (data := [541733]) (fuel := 2) (by decide +kernel) G ht hc
def row244 : List Nat := [84,109,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no244 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row244)) : ¬ Hall G (decode row244) := excluded (data := [68871]) (fuel := 2) (by decide +kernel) G ht hc
def row245 : List Nat := [109,84,122,3,9,10,5,6,33,34,40,36,17,18,24,20,48,65,66,72,68]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no245 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row245)) : ¬ Hall G (decode row245) := excluded (data := [1083591,126983,168002,1085506,303234,1089666,1148930,1966215,120839,135507,118851,3409,132433,655697,1179985,12344,24632,70928,83216,3744,656657,45250,549940,13064,74504,1311405,135485,118823,69413,12604,108678,124934,271148,119077,1982471,57504,1704017,12344,24632,70928,83216,3744,45250,91188,549940,78108,1311405,13084,3744,12344,1179985,1704017,108678,124934,20536,2504,2760,542244,133457,69397,271014,100999,1084039,393992,100672,1313415,201479,201485,1179993,13064,1966599,1622018,405512,124934,479239,937991,397839,1607815,201479,217607,1607747,266925,1311405,201485,119303,1050961,13064,76422,336518,123014,401964,393992,405512,1313415,264877,1083729,144140,1050961,1704017,824,1592,13064,1311405,74504,53328,393272,786488,57504,151889,968,2504,675856,1607815,45250,37064,1607747,647174,1837191,397597,1982471,1083783,413725,803893,117760,541751,824,1336,118807,1966103,1084039,12344,1311405,200989,100992,1966103,1083475,53331,1704019,1179985,271148,336420,13064,1313408,271014,544823,1083559,1966119,12344,1966103,53303,135231,151607,1703991,86071,336420,104515,39232,393992,43648,100992,1084039,203015,200989,1310920,336420,1311405,73477,248,13064,1179993,69397,1051969,329493,331525,1179985,74504,217351,135507,824,1592,405512,675856,57504,968,2504,159772,69397,262845,33469,34485,35509,672821,104967,1441986,1179848,70408,74504,1179985,200989,1182017,94236,1622018,12344,70928,1051969,1312421,1836581,1084039,1852453,1099843,675856]) (fuel := 212) (by decide +kernel) G ht hc
def row246 : List Nat := [84,111,112,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no246 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row246)) : ¬ Hall G (decode row246) := excluded (data := [69383]) (fuel := 2) (by decide +kernel) G ht hc
def row247 : List Nat := [84,111,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no247 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row247)) : ¬ Hall G (decode row247) := excluded (data := [69383]) (fuel := 2) (by decide +kernel) G ht hc
def row248 : List Nat := [108,85,90,3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no248 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row248)) : ¬ Hall G (decode row248) := excluded (data := [135507,271013,135262,270510,151570,544786,303236,1089668,1966119,1966151,132435,263841,788001,13064,1179987,1182017,264869,117761,12346,24634,270394,143386,548914,655699,541971,656659,168018,3409,17747,286766,811046,802866,264869,1313413,1182017,168018,574515,34131,525651,541971,1851431,115731,330373,117761,45134,143438,1966094,61478,525626,1082451,1164291,541779,61510,794670,811046,548914,1179987,1066067,1097811,1101894,397594,70930,794788,37068,581670,135372,1099973,273028,397390,1441870,270540,794670,811046,548914,1179987,1183826,393420,57508,1212499,168014,549028,13064,1311397,1084037,824,401454,917550,135226,1183822,1216582,393274,53330,1085522,24634,548914,1085636,787109,13064,655699,541971,656659,115731,574483,45134]) (fuel := 105) (by decide +kernel) G ht hc
end TripleProof013

open RamseyRowCertificate
namespace TripleProof014
def row249 : List Nat := [85,92,106,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no249 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row249)) : ¬ Hall G (decode row249) := excluded (data := [131411]) (fuel := 2) (by decide +kernel) G ht hc
def row250 : List Nat := [85,102,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no250 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row250)) : ¬ Hall G (decode row250) := excluded (data := [541747]) (fuel := 2) (by decide +kernel) G ht hc
def row251 : List Nat := [85,106,116,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no251 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row251)) : ¬ Hall G (decode row251) := excluded (data := [541749]) (fuel := 2) (by decide +kernel) G ht hc
def row252 : List Nat := [85,106,124,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no252 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row252)) : ¬ Hall G (decode row252) := excluded (data := [135509]) (fuel := 2) (by decide +kernel) G ht hc
def row253 : List Nat := [108,85,114,3,9,10,5,6,33,34,40,36,17,18,24,20,48,65,66,72,68]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no253 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row253)) : ¬ Hall G (decode row253) := excluded (data := [1083591,135507,271013,270990,168002,1085506,336388,1149063,1345671,1966215,200974,201026,270538,1310922,397386,104710,203014,112646,143630,1343682,393996,1084037,101893,263845,788005,803877,1165319,85509,607269,401550,1441934,135370,393418,100675,1148995,1311397,70412,264869,1313413,13068,70412,135948,101893,263845,788005,803877,132433,656657,274956,271908,12490,41162,270538,100675,116803,1148995,1312910,1319054,1442062,69253,100997,108678,110726,135948,1311397,68261,83493,607269,1313413,393996,401932,133459,12344]) (fuel := 74) (by decide +kernel) G ht hc
def row254 : List Nat := [85,108,120,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no254 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row254)) : ¬ Hall G (decode row254) := excluded (data := [135255,135495,1083463,1181767,1183815,1704007,84999,151623,87047,1051719,1117191,1575943,607239,71751,675847]) (fuel := 16) (by decide +kernel) G ht hc
def row255 : List Nat := [85,108,122,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no255 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row255)) : ¬ Hall G (decode row255) := excluded (data := [541751,135507,132369,525585,271014,607271,803879,1966119,200977,1083591,1966151,3409,126983,21587,286886,811046,13064,74504,1851431,1149062,248,1117255,1148999,1247303,1249351,545831,72775,543783,1982471,69445,786985,592967,999431,262713,393497,21777,1179985,1673222,41420,1319078,1835174,271244,968,2504,26144,1051969,85765,151833,21777,405512,541779,151635,53330,405512,549926,127046,987143,2031623,1183827,1051751,1066087,1049937,1319078,1835174,12748,549927,225287,405512,21587,811047,545811,143693,1704019,209165,143641,1091718,95239,77573,143641,1706055,1968135,270905,274489,786489,274713,1182017,123910,303270,1214662,25766,151635,356359,202823,3744,393416,1310920,3744,1443911,133457,262713,786489,393561,1182017,397391,202823,248,101510,1214535,303270,108678,1149062,1183827,1319078,74504,1247303,201037,137295,202823,1185863,89095,278639,286767,596999,1771527,87055,217103,286894,271021,1835175,1149062,248,1247303,1249351,201037,12344,20536,3744,1441991,1117255,545831,72775,543783,87111,1966215,135629,1319078,968,2504,1310895,1050855,201037,72000,100672,1622018,1312935,1181895,1247303,1181779,1183827,1704019,1311405,69509,1310905,1312967,1051847,30240,1083558,263085,4005,1181895,1441991,135629,545811,1310951,1181895,1049831,69509,248,262383,200783,1116359,1247303,1312935,1249351,1769543,2031623,262841,786489,543783,278703,151631,413711,72000,1050855,1181895,1263,1049831,131385,393273,655417,393769,1179985,1182017,1149062,933927,85765,117766,303270,1345670,85011,543763,3409,1474631,1966151,1474758,1507399,2031623,151635,1966151,675859,151825,397645,87059,1442125,248,1148999,1378375,89095,263721,787505,788001,1836071,1149062,1083591,1148999,1966151,151635,53330,303270,1345670,19539,22611,85011,543763,1970183,545831,921639,1133575,1901575,544851,1247303,201037,790575,544825,787622,1179848,271052,794790,968,126983,248,87059,607251,1966151,541799,53331,1411079,85011,271021,787623,1181895,1441991,1966215,151635,609287,607251,131545,607251,1901575,2031623,131545,1966119,200977,1319078,271526,1179848,91174,122918,405512,83488,85031,87079,39232,825,1337,131385,170055,1185863,137299,137549,262953,1182017,1319078,1590311,1836071,21777,803879,94247,263721,787505,788001,12344,20536,1836071,1083591,1966151,151635,131865,393769,1214535,393993,133457,273028,69445,271052,787623,135375,1181895,135399,917671,135629,69509,1319078,69413,3744,402060,151635,675859,151825,968,1966215,90278,286886,393416]) (fuel := 345) (by decide +kernel) G ht hc
def row256 : List Nat := [3,10,9,6,5,18,17,24,20,34,33,40,36,48,66,65,72,68,85,110,112]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no256 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row256)) : ¬ Hall G (decode row256) := excluded (data := [820309,295248,393552,1344592,1073696,1320256,1323328,1352768,1124480,1454336,31,1589802,103,6666,545290,278633,311377,49249,659978,1633,8801,81927,10436,199,1543,426,1581474,49159,98311,8801,672266,3079,49159,1581474,98311,9287,8801,672266,558103,426,103,921882,6666,545290,278633,311377,49249,659978,1633,8801,81927,10436,199,343,294999,1581474,8866,10402,2567,14720,4633,5145,470,498,3284,296148,824341,295001,167961,8803,662024,81927,8803,9313,672266,152072,278633,311377,49249,560149,543243,10311,8763,498,10438,9412,1561,5145,470,541482,49159,98311,8801,9313,672266,10438,1581474,8866,10402,9412,1561,5145,470,541482,2567,14720,315,347,393497,278825,49159,81927,8803,836629,1319265,9313,50689,9003,311337,10438,662024,1543,3079,426,1581474,8866,10402,103,921882,6666,545290,278633,311377,49249,659978,1633,8801,656407,409641,199,343,14720,4633,5145,470,1587968,315,347,541483,541719,81927,9303,9003]) (fuel := 154) (by decide +kernel) G ht hc
def row257 : List Nat := [3,10,9,6,5,18,17,24,20,34,33,40,36,48,66,65,72,68,85,110,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no257 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row257)) : ¬ Hall G (decode row257) := excluded (data := [820309,1589802,1344596,295248,393552,1124480,31,103,672266,1633,8801,81927,98311,426,213002,1581474,304208,199,1543,2567,49159,426,1581474,304208,98311,8801,9313,672266,152072,7188,398608,426,1581474,405776,49159,426,1581474,304208,98311,8801,9313,672266,152072,7188,398608,426,1581474,405776,3079,1082439,49159,426,1581474,304208,98311,8801,9313,672266,152072,7188,9287,405776,1597986,426,1581474,304208,558103,103,672266,1633,8801,81927,98311,426,213002,1581474,1352772,9000,50689,12584,304208,360533,885781,121,345,1625,296025,5145,278633,1638818,1655330,199,294999,426,1581474,1352772,9000,50689,12584,7188,304208,360532,229396,409641,1974688,49159,98311,8801,9313,672266,152072,7188,398608,426,1581474,405776,360532,606730,123,347,295001,278633,1673350,1575330,1543,3079,426,1581474,1352772,9000,50689,468,12584,304208,360532,229396,672266,343,103,199,409641,1974688]) (fuel := 143) (by decide +kernel) G ht hc
end TripleProof014

open RamseyRowCertificate
namespace TripleProof015
def row258 : List Nat := [3,9,10,5,6,33,34,40,36,17,18,24,20,48,65,66,72,68,108,87,112]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no258 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row258)) : ¬ Hall G (decode row258) := excluded (data := [1843680,1073696,1090624,1321344,1323392,1386624,1454336,31,103,167,4633,5145,659481,545289,562193,8801,9313,1586689,278698,82082,475266,8866,295124,1543,2567,313,345,49159,8866,10402,7188,4904,12584,558105,49177,163865,573961,9553,427,9413,245772,98311,9413,1581409,8801,9313,10436,6666,5456,427,1561,5145,558105,9001,542217,278826,49159,8866,10402,10375,81927,659481,147481,163865,672265,689173,458887,722951,409642,81927,8801,9313,426068,672267,409642,1001478,278826,558417,2081024,98311,10375,9413,10437,8801,9313,409642,689173,213002,2080770,1582161,426068,1017862,295252,9000,3079,313,345,49159,8866,10402,7188,4904,469,1561,4633,541209,558609,295252,98311,9413,1581409,8801,9313,10436,6666,5456,12624,8867,541209,469,541481,199,4633,5145,659481,545289,562193,8801,9313,1586689,278698,82082,475266,8866,295124,558103,103,167,4633,5145,659481,545289,562193,8801,9313,1586689,278698,82082,475266,8866,295124,2567,313,345,49159,8866,10402,7188,4904,12584,558105,49177,163865,9413,427,9553,98311,9413,1581409,8801,9313,10436,6666,5456,427,1561,5145,558105,9001,542217,278826,49159,8866,10402,10375,81927,659481,147481,163865,672265,689173,196631,458887,722951,409642,81927,8801,9313,426068,672267,409642,1001478,278826,558417,2081024,98311,10375,9413,10437,8801,9313,409642,163863,229398,213002,2080770,426068,1017862,295252,9000,199,4633,5145,659481,545289,562193,8801,9313,1586689,278698,82082,475266,8866,295124,1543,3079,313,345,8866,10402,7188,103,167,659737,1509504,4904,469,1563,541211,4633,558609,295252,199,659737,1509504]) (fuel := 256) (by decide +kernel) G ht hc
def row259 : List Nat := [108,87,120,3,9,10,5,6,33,34,40,36,17,18,24,20,48,65,66,72,68]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no259 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row259)) : ¬ Hall G (decode row259) := excluded (data := [541751,84997,101381,607237,1148933,671799,802871,135511,271015,1083591,101127,68885,264865,1968135,1182017,1313409,1345671,199431,330503,1476615,363015,1345731,83221,311847,1982471,83221,1590277,1622021,656661,1476615,1214659,263841,396039,1476615,1345731,656661,573495,835623,1867815,82231,336420,265095,1443975,330503,396039,83221,263845,197909,82103,114743,66359,1589303,1228823,82599,3409,133457,1720343,672789,69157,1574967,1050961,151828,39232,100672,655697,1704017,68885,83221,264865,1968135,1182017,1590277,1622021,542245,788005,1345671,1476615,199431,127014,135518,133463,264865,1182023,1214535,1443911,1968135,132437,656661,672789,788005,803877,199941,83493,133959,540791,1704023,114743,396039,83221,3413,68885,1050967,1083479,1704023,1720343,151828,271019,548919,90663,1311393,1835169,200980,1589303,287271,330503,90887,338439,123399,541973,549415,581671,1736727,1998855,336423,122919,68885,76327,1214535,76551,109063,1476615,1968135,1214659,83221,75301,788005,704535,1736727,199431,76416,12344,24632,2504,2760,25143,57399,303655,101127,109063,123399,369159,90167,200980,122903,1212503,1736727,336423,1589303,1179985,541973,57623,824,1592,1083594,1590277,126983,135515,544823,86295,1179985,1704017,336420,1589303,151831,199431,86791,203015,119047,21781,541973,542245,577559,1708055,1052197,200983,118807,68885,1345671,1345731,70933,69157,72455,104711,1476615,1968135,656661,835623,1867815,330503,72000,12344,20536,2504,2760,20791,53303,303242,1343682,1351810,1179985,1589303,86295,151831,119047,1343655,118823,1867815,541973,168215,824,1336,1083594,1590277,1966103,68885,83221,917783,330503,264865,396039,1444103,1968135,1590277,1622021,101127,786999,1313409,917559,1966119,69157,83493,918055,199431,133457,396039,1444359,1968135,1590277,1622021,101127,655671,1182017]) (fuel := 253) (by decide +kernel) G ht hc
def row260 : List Nat := [92,108,113,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no260 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row260)) : ¬ Hall G (decode row260) := excluded (data := [541719]) (fuel := 2) (by decide +kernel) G ht hc
def row261 : List Nat := [92,108,115,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no261 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row261)) : ¬ Hall G (decode row261) := excluded (data := [541751]) (fuel := 2) (by decide +kernel) G ht hc
def row262 : List Nat := [92,109,112,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no262 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row262)) : ¬ Hall G (decode row262) := excluded (data := [68871]) (fuel := 2) (by decide +kernel) G ht hc
def row263 : List Nat := [109,92,114,3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no263 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row263)) : ¬ Hall G (decode row263) := excluded (data := [541751,1083591,126983,135507,271014,336388,1835175,607271,1149063,1148995,262889,248,87059,607251,1966215,659539,1704019,118803,217107,541863,802983,656467,786665,200972,91174,122918,83492,85031,87079,1087555,12344,20536,803879,274988,397580,405516,672787,132433,656657,12488,41160,393416,83111,541863,788004,787623,12488,3409,132433,1966215,108678,83111,101511,1149063,263853,69509,655697,104515,118851,262889,656657,168019,1214531,233539,1216579,1313927,405548,69413,1179985,1182017,151635,672787,675859,143628,401932,405516,968,2760,20536,1087555,788647,68775,789543,1149063,87059,1966119,1319078,1310895,1083559,1214531,1343655,133457,1182017,57510,122918,13068,74508,271116,143628,39232,12344,1183827,1704019,1311405,1149063,1771527,545831,1590311,20536,1312935,168019,1214531,1216579,3744,85031,249863,543783,117767,120839,659539,545811,1068071,1836071,430215,116871,315527,1770503,643079,607251,1704979,607271,1116327,803879,1851431,249863,151635,672787,1474695,119815,1575975,104583,937991,1083559,1214531,1343655,133457,1182017,57510,122918,13068,74508,1149063,1771527,607251,1148995,262395,1312935,168019,1214531,1216579,3744,85031,249863,543783,117767,120839,921615,659539,545811,266415,397455,18607,1067175,607271,1116327,67759,82095,82991,86063,802863,1575975]) (fuel := 182) (by decide +kernel) G ht hc
end TripleProof015

open RamseyRowCertificate
namespace TripleProof016
def row264 : List Nat := [92,111,112,3,5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no264 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row264)) : ¬ Hall G (decode row264) := excluded (data := [69383]) (fuel := 2) (by decide +kernel) G ht hc
def row265 : List Nat := [110,93,112,3,5,6,9,10,33,34,36,40,17,18,20,24,48,65,66,68,72]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no265 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row265)) : ¬ Hall G (decode row265) := excluded (data := [69383,126983,200964,336388,607236,1148932,541751,1083591,85255,101639,117767,124935,271013,248,1345671,123015,968,2504,68999,1351815,1966215,672819,100997,151634,83488,100997,393416,1179848,70088,72966,659538,788001,1474695,136530,1319557,263081,788001,659538,1704018,78596,1592,41195,70424,1089679,655483,655707,1613959,37064,1966215,1966215,265861,1313413,264865,788001,393992,1313159,123015,1966215,263081,265097,1835169,123015,100997,1753095,393615,395655,401579,248,91175,1966119,122919,68903,83493,824,1336,37064,41160,3408,270523,1313409,1183826,1704018,811047,795173,263081,24763,90291,549043,77317,109061,76416,1966215,131547,541875,787105,1835169,135386,72966,248,122919,68903,83493,71460,659538,577554,824,123911,101893,119814,271013,248,101511,12488,37064,3408,108679,1966215,123015,12344,24632,2504,1966215,248,115751,824,53330,168018,1966119,68903,83493,393897,394025,803879,811047,933927,286891,133961,1966119,104710,100672,659538,1704018,393416,1310920,70408,787105,527905,788001,1345731,274602,87302,119046,83216,1183826,1704018,393272,786488,70408,1311393,1052289,1313409,803891,274602,248,68935,100679,1966151,72006,118854,1182023,108615,123911,77317,91653,968,2760,75296,1966119,1311393,1835169,393272,655416,70472,1216582,656656,12488,41160,1214535,143450,405512,264865,401579,1313409,20536,393272,68051,100563,1345607,803879,263841,70928,133455,1443911,803879,803891,263841,70928,1966151,397402,133467,405578,393416,68051,100563,1351751,78596,1310920,78152,74063,1966095,70412,1351808,393551,803879,803891,263841,70928,1184070,1179983,1442119,803879,803891,263841,788001,70928,1852423,1967111,135386,1345607,1474631,1966151,397402,393416,68051,100563,1310920,67803,70408,1311393,73915,274602,69944,122919,106667,123043,83216,67919,70412,1311393,1313409,274602,74508,397580,405516,108615,77317,1966151,135510,248,68887,83223,1966103,70934,118806,656663,91159,124935,77317,109061,824,1592,76416,1966215,787105,1835169,393416,1179848,70424,675862,1182016,12344,24632,672791,143450,405512,263841,401579,788001,37064,393416,66931,83059,803863,1345671,264865,72000,132383,918551,1345671,1345731,264865,72000,1966103,397402,132443,405530,393272,66931,83059,811031,78596,786488,78104,74015,1966095,70412,811040,393503,1345671,1345731,264865,72000,659734,655647,917783,1345671,1345731,264865,1313409,72000,1869831,1968135,135290,803863,933911,1966103,397402,393272,66931,83059,786488,66683,70408,787105,73963,274602,70088,123015,90283,123043,100672,66847,70412,787105,788001,274602,74508,397580,405516,91159,77317,1966103]) (fuel := 373) (by decide +kernel) G ht hc
def row266 : List Nat := [7,56,126,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no266 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row266)) : ¬ Hall G (decode row266) := excluded (data := [67901]) (fuel := 2) (by decide +kernel) G ht hc
def row267 : List Nat := [3,5,33,34,36,65,66,68,9,10,12,40,72,17,18,20,48,80,7,58,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no267 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row267)) : ¬ Hall G (decode row267) := excluded (data := [262159,262167,1319207,794887,262243,262307,262915,263427,286723,303107,543240,2326,3094,592392,73750,98326,264455,1084562,2317,2573,591885,1148050]) (fuel := 23) (by decide +kernel) G ht hc
def row268 : List Nat := [7,62,120,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no268 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row268)) : ¬ Hall G (decode row268) := excluded (data := [2363]) (fuel := 2) (by decide +kernel) G ht hc
def row269 : List Nat := [7,120,122,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no269 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row269)) : ¬ Hall G (decode row269) := excluded (data := [135750]) (fuel := 2) (by decide +kernel) G ht hc
def row270 : List Nat := [7,120,126,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no270 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row270)) : ¬ Hall G (decode row270) := excluded (data := [67901]) (fuel := 2) (by decide +kernel) G ht hc
def row271 : List Nat := [3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80,7,122,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no271 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row271)) : ¬ Hall G (decode row271) := excluded (data := [262159,262167,794919,1319207,262243,262307,262915,263427,286723,303107,109,781,2317,1608848,264455,543305,2326,3094,5824,182,1709248,663845,672329,401447,1771548,2573,1608848,803405,2317,1608848,264455,543305,2326,3094,24589,73741,1672336,335879,606793,73750,98326,76039,591949,794981,606793,1654872,25345,3608,1442,1638616,534821,865,4449,1610896,2405,794981,543305,865,4449,1610896,598309,591949,794981,24673,139361,1737872,543305,6728,1061158,1627648,81933,1672336,781,2573,1608848]) (fuel := 76) (by decide +kernel) G ht hc
def row272 : List Nat := [11,52,126,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no272 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row272)) : ¬ Hall G (decode row272) := excluded (data := [67901]) (fuel := 2) (by decide +kernel) G ht hc
def row273 : List Nat := [11,54,124,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no273 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row273)) : ¬ Hall G (decode row273) := excluded (data := [105]) (fuel := 2) (by decide +kernel) G ht hc
def row274 : List Nat := [11,62,116,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no274 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row274)) : ¬ Hall G (decode row274) := excluded (data := [2363]) (fuel := 2) (by decide +kernel) G ht hc
def row275 : List Nat := [11,100,126,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no275 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row275)) : ¬ Hall G (decode row275) := excluded (data := [67901]) (fuel := 2) (by decide +kernel) G ht hc
def row276 : List Nat := [11,102,124,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no276 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row276)) : ¬ Hall G (decode row276) := excluded (data := [105]) (fuel := 2) (by decide +kernel) G ht hc
def row277 : List Nat := [11,108,118,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no277 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row277)) : ¬ Hall G (decode row277) := excluded (data := [540899]) (fuel := 2) (by decide +kernel) G ht hc
def row278 : List Nat := [11,110,116,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no278 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row278)) : ¬ Hall G (decode row278) := excluded (data := [67643]) (fuel := 2) (by decide +kernel) G ht hc
def row279 : List Nat := [11,116,118,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no279 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row279)) : ¬ Hall G (decode row279) := excluded (data := [105]) (fuel := 2) (by decide +kernel) G ht hc
def row280 : List Nat := [11,116,126,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no280 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row280)) : ¬ Hall G (decode row280) := excluded (data := [67901]) (fuel := 2) (by decide +kernel) G ht hc
def row281 : List Nat := [11,118,124,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no281 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row281)) : ¬ Hall G (decode row281) := excluded (data := [105]) (fuel := 2) (by decide +kernel) G ht hc
def row282 : List Nat := [14,50,125,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no282 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row282)) : ¬ Hall G (decode row282) := excluded (data := [135759]) (fuel := 2) (by decide +kernel) G ht hc
def row283 : List Nat := [5,3,65,68,66,33,36,34,9,12,10,72,40,17,20,18,80,48,14,51,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no283 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row283)) : ¬ Hall G (decode row283) := excluded (data := [1581351,262915,263427,532642,557218,655522,264728,265240,1196616,31,660640,109,266944,25345,267456,1302,3094,114712,1186368,227,532579,42242,262415,1057069,781,2317,190,873,1065577,4705,7312]) (fuel := 32) (by decide +kernel) G ht hc
def row284 : List Nat := [14,54,121,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no284 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row284)) : ¬ Hall G (decode row284) := excluded (data := [135759]) (fuel := 2) (by decide +kernel) G ht hc
def row285 : List Nat := [3,5,33,34,36,65,66,68,17,18,20,48,80,9,10,12,40,72,55,14,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no285 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row285)) : ¬ Hall G (decode row285) := excluded (data := [548867,565251,1851977,1868946,606232,622616,671936,688320,2088960,31,262415,262919,263431,264455,1084560,227,1067592,2326,25345,3094,822290,84488,100374,109,73750,101394,336135,860167,73741,81933,262567,182,24673,147553,1737872,2317,2573,805385,42242,1067592,227,84488,73750,98326,262503,109,885778,336135,860167,81997,73741,182,24673,147553,1705168,265985,1084560,227,1067592,2326,25345,822290,84488,100374,109,73750,101394,41122,76038,164002,1720904,1795,265986,1067592,227,84488,1084560,2317,805385,42242,101392,83981,73741,182,24673,76037,147553,1737872,264222,42242,1067592,227,84488,1084560,2573,805385,265985,101392,83981,73741,263198,182,24673,1853000,262423,264221,25345,1084560,227,1067592,3094,822290,265986,84488,100374,109,73750,262685,101394,41122,1869456]) (fuel := 122) (by decide +kernel) G ht hc
end TripleProof016

open RamseyRowCertificate
namespace TripleProof017
def row286 : List Nat := [14,56,119,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no286 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row286)) : ¬ Hall G (decode row286) := excluded (data := [540903]) (fuel := 2) (by decide +kernel) G ht hc
def row287 : List Nat := [17,9,3,18,10,5,20,12,33,48,40,34,36,65,80,72,66,68,14,57,118]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no287 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row287)) : ¬ Hall G (decode row287) := excluded (data := [1581351,525059,525571,262198,262294,1902620,265360,267408,360592,426128,1970400,31,528675,528609,526599,2317,2573,73741,81933,4449,4705,139361,147553,3608,42242,114712,524567,526365,227,524707,528609,76036,41122,139426,1196616]) (fuel := 36) (by decide +kernel) G ht hc
def row288 : List Nat := [9,17,65,72,80,33,40,48,3,10,18,66,34,5,12,20,68,36,58,117,14]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no288 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row288)) : ¬ Hall G (decode row288) := excluded (data := [1851977,1057537,1065729,1067528,1116680,266944,761984]) (fuel := 8) (by decide +kernel) G ht hc
def row289 : List Nat := [9,17,3,10,18,5,12,20,65,72,80,66,68,33,40,48,34,36,14,59,116]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no289 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row289)) : ¬ Hall G (decode row289) := excluded (data := [262189,262221,264776,266824,344136,409672,1970400,1086592,622620,6436,114712,647176,1061154,31,589854,227,1192096,557274,143648,781,2317,7312,266533,4449,592156]) (fuel := 26) (by decide +kernel) G ht hc
def row290 : List Nat := [3,5,17,18,20,9,10,12,33,34,36,48,40,65,66,68,80,72,14,62,113]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no290 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row290)) : ¬ Hall G (decode row290) := excluded (data := [1581351,262243,262307,1059076,1116420,791112,791696,266944,267456,409792,426176,794112,31,4449,4705,1089798,109,1082642,42242,24673,139361,262360,787032,182,1065485,4514,1073413,1065737,25345,182,5282,41122,139426,262360,787608,109,1082390]) (fuel := 38) (by decide +kernel) G ht hc
def row291 : List Nat := [3,5,17,18,20,9,10,12,33,34,36,48,40,65,66,68,80,72,14,63,112]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no291 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row291)) : ¬ Hall G (decode row291) := excluded (data := [262243,262307,1059076,1116420,1067528,1116680,1084432,1117200,266944,229520,267456,213064,409792,7312,426176,6728,31,4449,4705,139361,42242,4514,25345,139426]) (fuel := 25) (by decide +kernel) G ht hc
def row292 : List Nat := [99,124,14,9,17,33,40,48,65,72,80,3,10,18,34,66,5,12,20,36,68]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no292 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row292)) : ¬ Hall G (decode row292) := excluded (data := [135759,63495,18721,35105,71692,137228,151620,544836,168452,196922,59409]) (fuel := 12) (by decide +kernel) G ht hc
def row293 : List Nat := [14,102,121,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no293 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row293)) : ¬ Hall G (decode row293) := excluded (data := [135759]) (fuel := 2) (by decide +kernel) G ht hc
def row294 : List Nat := [14,103,120,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no294 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row294)) : ¬ Hall G (decode row294) := excluded (data := [540903]) (fuel := 2) (by decide +kernel) G ht hc
def row295 : List Nat := [14,104,119,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no295 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row295)) : ¬ Hall G (decode row295) := excluded (data := [540903]) (fuel := 2) (by decide +kernel) G ht hc
def row296 : List Nat := [14,105,118,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no296 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row296)) : ¬ Hall G (decode row296) := excluded (data := [540899]) (fuel := 2) (by decide +kernel) G ht hc
def row297 : List Nat := [14,106,117,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no297 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row297)) : ¬ Hall G (decode row297) := excluded (data := [540899]) (fuel := 2) (by decide +kernel) G ht hc
def row298 : List Nat := [14,107,116,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no298 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row298)) : ¬ Hall G (decode row298) := excluded (data := [540899]) (fuel := 2) (by decide +kernel) G ht hc
def row299 : List Nat := [14,110,113,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no299 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row299)) : ¬ Hall G (decode row299) := excluded (data := [540899]) (fuel := 2) (by decide +kernel) G ht hc
def row300 : List Nat := [14,111,112,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no300 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row300)) : ¬ Hall G (decode row300) := excluded (data := [540899]) (fuel := 2) (by decide +kernel) G ht hc
def row301 : List Nat := [3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80,14,112,126]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no301 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row301)) : ¬ Hall G (decode row301) := excluded (data := [262159,262167,264728,265240,344088,360472,536864,659744,545344,7312,660032,229520,562304,6728,660608,213064,227,2317,2573,73741,42242,2326,25345,73750]) (fuel := 25) (by decide +kernel) G ht hc
def row302 : List Nat := [3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80,14,112,127]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no302 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row302)) : ¬ Hall G (decode row302) := excluded (data := [262159,262167,264728,265240,344088,360472,536864,659744,545344,7312,660032,229520,562304,6728,660608,213064,227,2317,2573,73741,42242,2326,25345,73750]) (fuel := 25) (by decide +kernel) G ht hc
def row303 : List Nat := [14,113,118,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no303 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row303)) : ¬ Hall G (decode row303) := excluded (data := [67870]) (fuel := 2) (by decide +kernel) G ht hc
def row304 : List Nat := [14,113,122,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no304 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row304)) : ¬ Hall G (decode row304) := excluded (data := [67886]) (fuel := 2) (by decide +kernel) G ht hc
def row305 : List Nat := [14,113,126,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no305 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row305)) : ¬ Hall G (decode row305) := excluded (data := [67902]) (fuel := 2) (by decide +kernel) G ht hc
def row306 : List Nat := [14,114,117,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no306 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row306)) : ¬ Hall G (decode row306) := excluded (data := [1083142]) (fuel := 2) (by decide +kernel) G ht hc
def row307 : List Nat := [14,114,121,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no307 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row307)) : ¬ Hall G (decode row307) := excluded (data := [135759]) (fuel := 2) (by decide +kernel) G ht hc
def row308 : List Nat := [14,114,124,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no308 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row308)) : ¬ Hall G (decode row308) := excluded (data := [135751]) (fuel := 2) (by decide +kernel) G ht hc
def row309 : List Nat := [14,114,125,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no309 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row309)) : ¬ Hall G (decode row309) := excluded (data := [135759]) (fuel := 2) (by decide +kernel) G ht hc
def row310 : List Nat := [33,65,5,36,68,3,34,66,9,40,72,12,10,17,48,80,20,18,14,115,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no310 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row310)) : ¬ Hall G (decode row310) := excluded (data := [1581347,264484,266532,264776,266824,265360,267408,1842944,31,4449,4705,1593921,24589,536867,548903,1132568,4514,5282,1610882,40982,536867,565287,1148952]) (fuel := 24) (by decide +kernel) G ht hc
def row311 : List Nat := [17,9,5,20,12,3,18,10,33,48,40,36,34,65,80,72,68,66,14,124,115]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no311 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row311)) : ¬ Hall G (decode row311) := excluded (data := [1581351,262198,262294,1868946,265360,267408,360592,426128,31,1183841,532759,1188129,1184096,262360,143648,40982,73750,227,591901,854104,3094,213064,139426,600092,1061153,1302,2326,1192032,262360,143648,227,591901,854104,98326,6728,4514,592156]) (fuel := 38) (by decide +kernel) G ht hc
def row312 : List Nat := [14,118,120,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no312 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row312)) : ¬ Hall G (decode row312) := excluded (data := [540871]) (fuel := 2) (by decide +kernel) G ht hc
def row313 : List Nat := [14,118,121,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no313 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row313)) : ¬ Hall G (decode row313) := excluded (data := [135759]) (fuel := 2) (by decide +kernel) G ht hc
def row314 : List Nat := [14,119,120,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no314 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row314)) : ¬ Hall G (decode row314) := excluded (data := [540903]) (fuel := 2) (by decide +kernel) G ht hc
def row315 : List Nat := [15,50,124,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no315 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row315)) : ¬ Hall G (decode row315) := excluded (data := [37378]) (fuel := 2) (by decide +kernel) G ht hc
def row316 : List Nat := [3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80,15,54,120]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no316 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row316)) : ¬ Hall G (decode row316) := excluded (data := [262159,262167,786727,1851977,1868946,529088,529600,794368,262247,262311,262919,263431,264455,789650,6728,528675,7312,789065,787747,109,263945,265737,530177,7312,787235,1795,182,263954,265746,789065,530178,6728,262919,786851,781,2573,262377,528609,264732,265988,7312,1610896,303111,57347,385025,6436,1061156,1120516,1119376,787619,1249380,529560,319497,263431,227,786787,1302,3094,262386,528610,265244,265988,6728,1593928,286727,57347,385026,6436,1061156,1120516,1118792,787043,1249444,528984,319506]) (fuel := 76) (by decide +kernel) G ht hc
def row317 : List Nat := [15,116,58,33,65,3,34,66,5,36,68,9,40,72,10,12,17,48,80,18,20]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no317 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row317)) : ¬ Hall G (decode row317) := excluded (data := [135759,67885,18721,35105,1181186,1312258,151620,25745,196890]) (fuel := 10) (by decide +kernel) G ht hc
def row318 : List Nat := [15,102,120,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no318 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row318)) : ¬ Hall G (decode row318) := excluded (data := [135759,271511,540903,63495,2031623,121,185,28871,544967,671943,803015,152135,660039,675911,287879,795783,46598,811143,794771,14363,71707,860295,590049,1836166,1184326,1091078,58502,168518,1345030,659531,546887,329755,272531,985095,198683,202763,286867,18489,137799,18657,1704518,1320070,1086982,795783,1091078,1607174,1705478,1836550,287879,999431,1114888,53830,304262,1213958,287879,54790,58886,1099270,1345030,1217030,1320070,1704518,550023,555015,35592,983111,75803,336019,96263,71707,202763,26771,272531,10417,18657,786657,1966150,1320070,1086982,1091078,825,152135,458779,466963,196665,917703,983175,71707,200779,96263,75803,202763,337939,22603,6249,18657,655585,1966214,1184326,1086982,1337,287879,458779,462859,327737,30855,20705,61574,35592,21191,135879,198683,137291,202763,168518,1213958,1217030,1116452,1050310,36112,549063,30791,24801,61510,36112,25799,271559,329755,272531,337939,304262,1345030,1352710,1116452,1050310,35592]) (fuel := 137) (by decide +kernel) G ht hc
def row319 : List Nat := [15,106,116,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no319 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row319)) : ¬ Hall G (decode row319) := excluded (data := [540899]) (fuel := 2) (by decide +kernel) G ht hc
def row320 : List Nat := [15,114,116,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no320 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row320)) : ¬ Hall G (decode row320) := excluded (data := [1083142]) (fuel := 2) (by decide +kernel) G ht hc
def row321 : List Nat := [15,114,120,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no321 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row321)) : ¬ Hall G (decode row321) := excluded (data := [135750]) (fuel := 2) (by decide +kernel) G ht hc
def row322 : List Nat := [33,65,3,34,66,5,36,68,17,48,80,18,20,9,40,72,10,12,114,15,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no322 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row322)) : ¬ Hall G (decode row322) := excluded (data := [1581351,1851977,1868946,598052,663588,264728,265240,31,262415,794919,262919,263431,264455,227,7312,4449,4705,182,532534,1585443,536869,1331785,548903,57347,1346704,532647,1581475,57347,362520,1346704,101392,73741,81933,1851593,781,1184448,565287,41123,1876099,1876227,109,1884233,532781,781,1184448,540749,532581,1851593,781,1184448,42242,532525,24589,73741,1851593,781,1184448,565394,25345,1851593,781,1106561,1614115,557234,865,1884233,781,1082081,40982,25345,1851593,781,1184448,1442,109,532525,540777,1851593,81933,4514,1577193,1906712,182,865,4705,557206,7312,534820,76036,1917001,1383440,2317,2573,1184448,182,865,4705,557206,532646,25345,7312,534821,76036,1917001,1383440,265985,1184960,109,1058083,532557,1795,265986,1184448,182,1057571,532630,1970400,262919,263431,264455,227,7312,1839395,1839209,1331785,57347,1346704,1835427,1839329,7312,1348752,1867939,57347,532647,109,532525,1884233,1949705,1383440,1835241,781,1184448,540749,532581,1851593,781,1184448,182,865,557206,6436,536868,76036,1917001,1381520,2317,2573,1184448,182,865,4705,557206,532646,25345,7312,534821,76036,1917001,1383440,265985,1184960,109,1058083,532557,1795,265986,1184448,182,1057571,532630,264222,532527,1442,1867930,1614115,565542,557234,865,4705,1348752,109,540777,42242,1867930,1581475,532902,1933338,565394,25345,1442,4514,41122,139426,362520,6436,534820,114712,1302,1184960,262423,264221,532535,865,1851481,1597731,549157,540777,4705,24673,147553,25377,40982,73750,565394,1442,5282,1331784,25345,1851481,1581411,532837,1916953,548937,865,4449,24673,139361,182,557234,42242,346136,6436,534820,114712,781,1184448]) (fuel := 247) (by decide +kernel) G ht hc
end TripleProof017

open RamseyRowCertificate
namespace TripleProof018
def row323 : List Nat := [15,118,120,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no323 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row323)) : ¬ Hall G (decode row323) := excluded (data := [135759,271511,540903,63495,2031623,121,185,28871,544967,671943,803015,152135,660039,675911,287879,795783,46598,811143,1086982,1312390,1320070,1589446,1345030,38470,168518,573638,1443334,153671,273543,7943,265991,541127,18657,1836166,1184326,1091078,58502,168518,1345030,546887,337936,725063,590049,137799,18657,1704518,1320070,1086982,795783,1091078,1607174,1705478,1836550,287879,999431,1114888,53830,304262,1213958,287879,54790,58886,1099270,1345030,1217030,1320070,1704518,550023,555015,35592,983111,786657,1966150,1320070,1086982,1091078,1217030,58502,304262,1110022,1116442,18657,917703,983175,655585,1966214,1184326,1086982,1091078,1217030,1352710,53830,1110022,1116442,18657,30855,20705,61574,35592,21191,135879,168518,1213958,1217030,100634,590049,549063,30791,24801,61510,36112,25799,271559,304262,1345030,1352710,100634,590049]) (fuel := 119) (by decide +kernel) G ht hc
def row324 : List Nat := [30,42,117,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no324 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row324)) : ¬ Hall G (decode row324) := excluded (data := [61443]) (fuel := 2) (by decide +kernel) G ht hc
def row325 : List Nat := [33,65,5,36,68,3,34,66,17,48,80,20,18,9,40,72,12,10,116,43,30]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no325 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row325)) : ¬ Hall G (decode row325) := excluded (data := [1581349,532577,540769,655457,264728,265240,31,1213584,263431,1795,265985,1509404,1771532,729100,42242,737292,1712420,204836,1255428,6728,536865,1585444,1329736,1182280,655586,139426,7312,262423,264221,1251328,263191,1213584,1712420,1720904,655586,139426,164002,712706,659808,660064,182,1186080,346136,25345,532535,40982,73750,606281,101392,1795,794919,227,7312,1346704,565283,57347,6436,1059108,6728,4514,5282,109,269504,532643,183,1443,109,532525,42242,5824,781,533285,249,532535,4449,73751,868937,5282,73750,533281,25345,98326,1327320,532781,781,24589,1361040,865,4705,81949,73741,221,598053,606281,73751,533281,1970400,227,7312,1346704,565283,57347,6436,1059108,6728,4514,5282,109,269504,532643,183,263347,865,4705,81949,1361040,109,532525,249,532535,865,4449,73751,868937,262567,865,4705,81949,73741,221,598053,606281,73751,533281]) (fuel := 135) (by decide +kernel) G ht hc
def row326 : List Nat := [30,102,120,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no326 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row326)) : ¬ Hall G (decode row326) := excluded (data := [540871]) (fuel := 2) (by decide +kernel) G ht hc
def row327 : List Nat := [30,102,121,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no327 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row327)) : ¬ Hall G (decode row327) := excluded (data := [135759]) (fuel := 2) (by decide +kernel) G ht hc
def row328 : List Nat := [30,106,116,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no328 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row328)) : ¬ Hall G (decode row328) := excluded (data := [61447]) (fuel := 2) (by decide +kernel) G ht hc
def row329 : List Nat := [106,117,30,33,65,3,34,66,5,36,68,9,40,72,10,12,17,48,80,18,20]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no329 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row329)) : ¬ Hall G (decode row329) := excluded (data := [135759,271511,540903,20673,24769,655591,786663,917703,168519,304263,1352708,1184324,1704516,1836164,1573095,46599,811141,925831,169479,675909,585733,427527,872,304391,327962,18489,16617,21097,309255,19049,430599,6201,6249,306183,538663,178183,48135,170503,308231,178183,30753,671941,10297,10417,24753,30753,308231,309255,831495,2169,18537,458778,304647,47623,306183,309255,530535,675909,61957,287877,811141,6201,20585,30753,402567,173575,30753,53829,51492,100644,557287,983175,671941,2031750,196890,18489,16625,18609,24753,402567,925831,287877,327962,304263,58501,33511,1312514,811141,1443330,34023,42151,42631,46599,47623,35047,36007,37479,872,327962,328978,1312018,1312514,811141,1507586,671941,42375,675909,421893,42151,43175,35624,803013,787655,168519,397895,152133,61957,872,11536,2169,42256,918087,6201,6249,48135,20585,30753,327962,458778,459274,1442314,1443330,55588,304263,304647,795783,1345031,306183,178183,700423,991239,675909,19633,557287,304263,53829,397895,37479,39015,47143,918087,42631,44167,44551,263879,38471,136775,660039,921671,675909,6201,6249,20585,30753,327962,458778,16625,18609,6920,46599,48135,62469,152133,267847,5735,30753,168519,34023,557287,37479,394823,1767,525031,136775,921671,18117,53829,152133,61957,585733,6201,21097,6249,30753,1818,66842,263450,88356,327856,202760,786608,271527,1181442,1443330,1508354,794791,402567,2233,18609,18657,788647,273543,136775,656967,795783,47623,10297,10417,402567,918663,671941,24753,30753,136775,589928,787623,1456,71962,660039,675909,1818,66330,1050386,1087238,2035718,1184324,249,2169,1095687,16625,1088262,788647,854055,402567,1108996,196712,655464,337936,786663,135783,1312514,1443330,1507842,659559,397895,2169,18537,18657,657511,137799,660039,272007,788103,48135,6201,6249,397895,918087,803013,20585,30753,272007,590000,655975,872,76058,795783,811141,1818,66842,1050378,1091334,2039814,1320068,249,2233,1095687,16617,1092870,657511,722983,397895,1104388,983079,2169,6249,18537,18657,657511,137799,525031,660039,272007,271527,794791,10297]) (fuel := 307) (by decide +kernel) G ht hc
def row330 : List Nat := [31,42,116,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no330 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row330)) : ¬ Hall G (decode row330) := excluded (data := [63495]) (fuel := 2) (by decide +kernel) G ht hc
def row331 : List Nat := [31,106,116,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no331 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row331)) : ¬ Hall G (decode row331) := excluded (data := [63495]) (fuel := 2) (by decide +kernel) G ht hc
def row332 : List Nat := [42,52,95,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no332 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row332)) : ¬ Hall G (decode row332) := excluded (data := [63495]) (fuel := 2) (by decide +kernel) G ht hc
def row333 : List Nat := [42,53,94,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no333 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row333)) : ¬ Hall G (decode row333) := excluded (data := [63491]) (fuel := 2) (by decide +kernel) G ht hc
def row334 : List Nat := [42,54,93,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no334 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row334)) : ¬ Hall G (decode row334) := excluded (data := [63491]) (fuel := 2) (by decide +kernel) G ht hc
def row335 : List Nat := [42,55,92,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no335 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row335)) : ¬ Hall G (decode row335) := excluded (data := [63491]) (fuel := 2) (by decide +kernel) G ht hc
def row336 : List Nat := [42,62,85,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no336 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row336)) : ¬ Hall G (decode row336) := excluded (data := [63491]) (fuel := 2) (by decide +kernel) G ht hc
def row337 : List Nat := [42,63,84,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no337 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row337)) : ¬ Hall G (decode row337) := excluded (data := [63491]) (fuel := 2) (by decide +kernel) G ht hc
def row338 : List Nat := [42,84,126,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no338 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row338)) : ¬ Hall G (decode row338) := excluded (data := [20545]) (fuel := 2) (by decide +kernel) G ht hc
def row339 : List Nat := [42,84,127,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no339 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row339)) : ¬ Hall G (decode row339) := excluded (data := [20545]) (fuel := 2) (by decide +kernel) G ht hc
def row340 : List Nat := [42,85,94,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no340 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row340)) : ¬ Hall G (decode row340) := excluded (data := [20545]) (fuel := 2) (by decide +kernel) G ht hc
def row341 : List Nat := [42,85,126,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no341 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row341)) : ¬ Hall G (decode row341) := excluded (data := [20545]) (fuel := 2) (by decide +kernel) G ht hc
def row342 : List Nat := [42,86,93,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no342 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row342)) : ¬ Hall G (decode row342) := excluded (data := [20545]) (fuel := 2) (by decide +kernel) G ht hc
def row343 : List Nat := [42,86,124,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no343 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row343)) : ¬ Hall G (decode row343) := excluded (data := [135751]) (fuel := 2) (by decide +kernel) G ht hc
def row344 : List Nat := [42,86,125,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no344 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row344)) : ¬ Hall G (decode row344) := excluded (data := [135759]) (fuel := 2) (by decide +kernel) G ht hc
def row345 : List Nat := [42,87,124,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no345 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row345)) : ¬ Hall G (decode row345) := excluded (data := [20545]) (fuel := 2) (by decide +kernel) G ht hc
def row346 : List Nat := [43,54,92,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no346 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row346)) : ¬ Hall G (decode row346) := excluded (data := [63491]) (fuel := 2) (by decide +kernel) G ht hc
def row347 : List Nat := [43,86,92,3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no347 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row347)) : ¬ Hall G (decode row347) := excluded (data := [2031622]) (fuel := 2) (by decide +kernel) G ht hc
def row348 : List Nat := [3,5,17,18,20,9,10,12,65,66,68,80,72,33,34,36,48,40,86,43,124]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no348 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row348)) : ¬ Hall G (decode row348) := excluded (data := [1581351,532577,540769,655457,264728,265240,31,1213584,263431,1795,265985,1509404,729100,42242,737292,204836,213064,229520,1280016,565283,58371,6436,545345,1856072,7312,227,532643,73750,533281,58881,262423,264221,263191,1213584,659808,660064,182,143648,152128,1186944,243,532643,76036,606281,1378392,3094,1059110,265986,1392728,25345,532535,75798,1917512,1795,794919,227,7312,1346704,565283,57347,6436,269952,1186944,729100,42243,737292,545345,204836,1856072,4514,5282,109,1332800,532643,183,1443,109,532525,42242,5824,781,533285,249,532535,4449,541505,114712,5282,6728,1059110,76036,346136,541505,606281,25345,532535,75798,1905224,865,4705,533281,40982,73750,1392728,1970400,227,7312,1346704,565283,57347,6436,269952,1186944,729100,42243,737292,545345,204836,1856072,1839330,4514,5282,109,1332800,532643,183,263347,865,4705,533281,1839840,109,532525,249,532535,865,4449,541505,40982,73750,1917512,262567,865,4705,533281,1839840]) (fuel := 147) (by decide +kernel) G ht hc
end TripleProof018

open RamseyRowCertificate
namespace TripleProof019
def row349 : List Nat := [3,5,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80,46,90,116]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no349 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row349)) : ¬ Hall G (decode row349) := excluded (data := [264728,265240,1902616,606280,671816,1184896]) (fuel := 7) (by decide +kernel) G ht hc
def row350 : List Nat := [33,65,3,34,66,5,36,68,17,48,80,18,20,9,40,72,10,12,117,46,90]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem no350 (G : SimpleGraph V) (ht : Tri G) (hc : Compatible G (decode row350)) : ¬ Hall G (decode row350) := excluded (data := [1902620,606280,671816,1084432,1117200,267488,598053,1795,264001,267841,1122566,227,266466,1116436,204836,76036,1640984,596488,31,84488,7312,778368]) (fuel := 23) (by decide +kernel) G ht hc
end TripleProof019

namespace RamseyShape
def orbitRows : Array (List Nat) := #[TripleProof000.row0, TripleProof000.row1, TripleProof000.row2, TripleProof000.row3, TripleProof000.row4, TripleProof000.row5, TripleProof000.row6, TripleProof000.row7, TripleProof000.row8, TripleProof000.row9, TripleProof000.row10, TripleProof000.row11, TripleProof000.row12, TripleProof000.row13, TripleProof001.row14, TripleProof001.row15, TripleProof001.row16, TripleProof001.row17, TripleProof001.row18, TripleProof001.row19, TripleProof001.row20, TripleProof001.row21, TripleProof001.row22, TripleProof001.row23, TripleProof001.row24, TripleProof001.row25, TripleProof001.row26, TripleProof001.row27, TripleProof001.row28, TripleProof001.row29, TripleProof001.row30, TripleProof001.row31, TripleProof001.row32, TripleProof001.row33, TripleProof001.row34, TripleProof001.row35, TripleProof001.row36, TripleProof001.row37, TripleProof001.row38, TripleProof001.row39, TripleProof001.row40, TripleProof001.row41, TripleProof001.row42, TripleProof002.row43, TripleProof002.row44, TripleProof002.row45, TripleProof002.row46, TripleProof002.row47, TripleProof002.row48, TripleProof002.row49, TripleProof002.row50, TripleProof002.row51, TripleProof002.row52, TripleProof002.row53, TripleProof003.row54, TripleProof003.row55, TripleProof003.row56, TripleProof003.row57, TripleProof003.row58, TripleProof003.row59, TripleProof003.row60, TripleProof003.row61, TripleProof003.row62, TripleProof003.row63, TripleProof003.row64, TripleProof003.row65, TripleProof003.row66, TripleProof003.row67, TripleProof003.row68, TripleProof003.row69, TripleProof003.row70, TripleProof003.row71, TripleProof004.row72, TripleProof004.row73, TripleProof004.row74, TripleProof004.row75, TripleProof004.row76, TripleProof004.row77, TripleProof004.row78, TripleProof004.row79, TripleProof004.row80, TripleProof004.row81, TripleProof004.row82, TripleProof004.row83, TripleProof004.row84, TripleProof004.row85, TripleProof004.row86, TripleProof004.row87, TripleProof004.row88, TripleProof004.row89, TripleProof004.row90, TripleProof004.row91, TripleProof004.row92, TripleProof004.row93, TripleProof004.row94, TripleProof004.row95, TripleProof004.row96, TripleProof004.row97, TripleProof004.row98, TripleProof005.row99, TripleProof005.row100, TripleProof005.row101, TripleProof005.row102, TripleProof005.row103, TripleProof005.row104, TripleProof005.row105, TripleProof005.row106, TripleProof005.row107, TripleProof006.row108, TripleProof006.row109, TripleProof006.row110, TripleProof006.row111, TripleProof006.row112, TripleProof006.row113, TripleProof006.row114, TripleProof006.row115, TripleProof006.row116, TripleProof006.row117, TripleProof006.row118, TripleProof006.row119, TripleProof006.row120, TripleProof006.row121, TripleProof006.row122, TripleProof006.row123, TripleProof006.row124, TripleProof006.row125, TripleProof006.row126, TripleProof006.row127, TripleProof006.row128, TripleProof006.row129, TripleProof006.row130, TripleProof006.row131, TripleProof006.row132, TripleProof006.row133, TripleProof006.row134, TripleProof007.row135, TripleProof007.row136, TripleProof007.row137, TripleProof007.row138, TripleProof007.row139, TripleProof007.row140, TripleProof007.row141, TripleProof007.row142, TripleProof007.row143, TripleProof007.row144, TripleProof007.row145, TripleProof008.row146, TripleProof008.row147, TripleProof008.row148, TripleProof008.row149, TripleProof008.row150, TripleProof008.row151, TripleProof008.row152, TripleProof008.row153, TripleProof008.row154, TripleProof008.row155, TripleProof008.row156, TripleProof008.row157, TripleProof008.row158, TripleProof008.row159, TripleProof008.row160, TripleProof008.row161, TripleProof008.row162, TripleProof008.row163, TripleProof008.row164, TripleProof008.row165, TripleProof008.row166, TripleProof008.row167, TripleProof008.row168, TripleProof008.row169, TripleProof008.row170, TripleProof008.row171, TripleProof008.row172, TripleProof008.row173, TripleProof008.row174, TripleProof009.row175, TripleProof009.row176, TripleProof009.row177, TripleProof009.row178, TripleProof009.row179, TripleProof009.row180, TripleProof009.row181, TripleProof009.row182, TripleProof009.row183, TripleProof009.row184, TripleProof009.row185, TripleProof009.row186, TripleProof009.row187, TripleProof009.row188, TripleProof009.row189, TripleProof010.row190, TripleProof010.row191, TripleProof010.row192, TripleProof010.row193, TripleProof010.row194, TripleProof010.row195, TripleProof010.row196, TripleProof010.row197, TripleProof010.row198, TripleProof010.row199, TripleProof010.row200, TripleProof010.row201, TripleProof010.row202, TripleProof011.row203, TripleProof012.row204, TripleProof012.row205, TripleProof012.row206, TripleProof012.row207, TripleProof012.row208, TripleProof012.row209, TripleProof012.row210, TripleProof012.row211, TripleProof012.row212, TripleProof012.row213, TripleProof012.row214, TripleProof012.row215, TripleProof012.row216, TripleProof012.row217, TripleProof012.row218, TripleProof012.row219, TripleProof012.row220, TripleProof012.row221, TripleProof012.row222, TripleProof012.row223, TripleProof012.row224, TripleProof012.row225, TripleProof012.row226, TripleProof012.row227, TripleProof013.row228, TripleProof013.row229, TripleProof013.row230, TripleProof013.row231, TripleProof013.row232, TripleProof013.row233, TripleProof013.row234, TripleProof013.row235, TripleProof013.row236, TripleProof013.row237, TripleProof013.row238, TripleProof013.row239, TripleProof013.row240, TripleProof013.row241, TripleProof013.row242, TripleProof013.row243, TripleProof013.row244, TripleProof013.row245, TripleProof013.row246, TripleProof013.row247, TripleProof013.row248, TripleProof014.row249, TripleProof014.row250, TripleProof014.row251, TripleProof014.row252, TripleProof014.row253, TripleProof014.row254, TripleProof014.row255, TripleProof014.row256, TripleProof014.row257, TripleProof015.row258, TripleProof015.row259, TripleProof015.row260, TripleProof015.row261, TripleProof015.row262, TripleProof015.row263, TripleProof016.row264, TripleProof016.row265, TripleProof016.row266, TripleProof016.row267, TripleProof016.row268, TripleProof016.row269, TripleProof016.row270, TripleProof016.row271, TripleProof016.row272, TripleProof016.row273, TripleProof016.row274, TripleProof016.row275, TripleProof016.row276, TripleProof016.row277, TripleProof016.row278, TripleProof016.row279, TripleProof016.row280, TripleProof016.row281, TripleProof016.row282, TripleProof016.row283, TripleProof016.row284, TripleProof016.row285, TripleProof017.row286, TripleProof017.row287, TripleProof017.row288, TripleProof017.row289, TripleProof017.row290, TripleProof017.row291, TripleProof017.row292, TripleProof017.row293, TripleProof017.row294, TripleProof017.row295, TripleProof017.row296, TripleProof017.row297, TripleProof017.row298, TripleProof017.row299, TripleProof017.row300, TripleProof017.row301, TripleProof017.row302, TripleProof017.row303, TripleProof017.row304, TripleProof017.row305, TripleProof017.row306, TripleProof017.row307, TripleProof017.row308, TripleProof017.row309, TripleProof017.row310, TripleProof017.row311, TripleProof017.row312, TripleProof017.row313, TripleProof017.row314, TripleProof017.row315, TripleProof017.row316, TripleProof017.row317, TripleProof017.row318, TripleProof017.row319, TripleProof017.row320, TripleProof017.row321, TripleProof017.row322, TripleProof018.row323, TripleProof018.row324, TripleProof018.row325, TripleProof018.row326, TripleProof018.row327, TripleProof018.row328, TripleProof018.row329, TripleProof018.row330, TripleProof018.row331, TripleProof018.row332, TripleProof018.row333, TripleProof018.row334, TripleProof018.row335, TripleProof018.row336, TripleProof018.row337, TripleProof018.row338, TripleProof018.row339, TripleProof018.row340, TripleProof018.row341, TripleProof018.row342, TripleProof018.row343, TripleProof018.row344, TripleProof018.row345, TripleProof018.row346, TripleProof018.row347, TripleProof018.row348, TripleProof019.row349, TripleProof019.row350]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem orbitRows_checked : AllRows orbitRows.toList := ⟨⟨rfl,TripleProof000.no0⟩, ⟨rfl,TripleProof000.no1⟩, ⟨rfl,TripleProof000.no2⟩, ⟨rfl,TripleProof000.no3⟩, ⟨rfl,TripleProof000.no4⟩, ⟨rfl,TripleProof000.no5⟩, ⟨rfl,TripleProof000.no6⟩, ⟨rfl,TripleProof000.no7⟩, ⟨rfl,TripleProof000.no8⟩, ⟨rfl,TripleProof000.no9⟩, ⟨rfl,TripleProof000.no10⟩, ⟨rfl,TripleProof000.no11⟩, ⟨rfl,TripleProof000.no12⟩, ⟨rfl,TripleProof000.no13⟩, ⟨rfl,TripleProof001.no14⟩, ⟨rfl,TripleProof001.no15⟩, ⟨rfl,TripleProof001.no16⟩, ⟨rfl,TripleProof001.no17⟩, ⟨rfl,TripleProof001.no18⟩, ⟨rfl,TripleProof001.no19⟩, ⟨rfl,TripleProof001.no20⟩, ⟨rfl,TripleProof001.no21⟩, ⟨rfl,TripleProof001.no22⟩, ⟨rfl,TripleProof001.no23⟩, ⟨rfl,TripleProof001.no24⟩, ⟨rfl,TripleProof001.no25⟩, ⟨rfl,TripleProof001.no26⟩, ⟨rfl,TripleProof001.no27⟩, ⟨rfl,TripleProof001.no28⟩, ⟨rfl,TripleProof001.no29⟩, ⟨rfl,TripleProof001.no30⟩, ⟨rfl,TripleProof001.no31⟩, ⟨rfl,TripleProof001.no32⟩, ⟨rfl,TripleProof001.no33⟩, ⟨rfl,TripleProof001.no34⟩, ⟨rfl,TripleProof001.no35⟩, ⟨rfl,TripleProof001.no36⟩, ⟨rfl,TripleProof001.no37⟩, ⟨rfl,TripleProof001.no38⟩, ⟨rfl,TripleProof001.no39⟩, ⟨rfl,TripleProof001.no40⟩, ⟨rfl,TripleProof001.no41⟩, ⟨rfl,TripleProof001.no42⟩, ⟨rfl,TripleProof002.no43⟩, ⟨rfl,TripleProof002.no44⟩, ⟨rfl,TripleProof002.no45⟩, ⟨rfl,TripleProof002.no46⟩, ⟨rfl,TripleProof002.no47⟩, ⟨rfl,TripleProof002.no48⟩, ⟨rfl,TripleProof002.no49⟩, ⟨rfl,TripleProof002.no50⟩, ⟨rfl,TripleProof002.no51⟩, ⟨rfl,TripleProof002.no52⟩, ⟨rfl,TripleProof002.no53⟩, ⟨rfl,TripleProof003.no54⟩, ⟨rfl,TripleProof003.no55⟩, ⟨rfl,TripleProof003.no56⟩, ⟨rfl,TripleProof003.no57⟩, ⟨rfl,TripleProof003.no58⟩, ⟨rfl,TripleProof003.no59⟩, ⟨rfl,TripleProof003.no60⟩, ⟨rfl,TripleProof003.no61⟩, ⟨rfl,TripleProof003.no62⟩, ⟨rfl,TripleProof003.no63⟩, ⟨rfl,TripleProof003.no64⟩, ⟨rfl,TripleProof003.no65⟩, ⟨rfl,TripleProof003.no66⟩, ⟨rfl,TripleProof003.no67⟩, ⟨rfl,TripleProof003.no68⟩, ⟨rfl,TripleProof003.no69⟩, ⟨rfl,TripleProof003.no70⟩, ⟨rfl,TripleProof003.no71⟩, ⟨rfl,TripleProof004.no72⟩, ⟨rfl,TripleProof004.no73⟩, ⟨rfl,TripleProof004.no74⟩, ⟨rfl,TripleProof004.no75⟩, ⟨rfl,TripleProof004.no76⟩, ⟨rfl,TripleProof004.no77⟩, ⟨rfl,TripleProof004.no78⟩, ⟨rfl,TripleProof004.no79⟩, ⟨rfl,TripleProof004.no80⟩, ⟨rfl,TripleProof004.no81⟩, ⟨rfl,TripleProof004.no82⟩, ⟨rfl,TripleProof004.no83⟩, ⟨rfl,TripleProof004.no84⟩, ⟨rfl,TripleProof004.no85⟩, ⟨rfl,TripleProof004.no86⟩, ⟨rfl,TripleProof004.no87⟩, ⟨rfl,TripleProof004.no88⟩, ⟨rfl,TripleProof004.no89⟩, ⟨rfl,TripleProof004.no90⟩, ⟨rfl,TripleProof004.no91⟩, ⟨rfl,TripleProof004.no92⟩, ⟨rfl,TripleProof004.no93⟩, ⟨rfl,TripleProof004.no94⟩, ⟨rfl,TripleProof004.no95⟩, ⟨rfl,TripleProof004.no96⟩, ⟨rfl,TripleProof004.no97⟩, ⟨rfl,TripleProof004.no98⟩, ⟨rfl,TripleProof005.no99⟩, ⟨rfl,TripleProof005.no100⟩, ⟨rfl,TripleProof005.no101⟩, ⟨rfl,TripleProof005.no102⟩, ⟨rfl,TripleProof005.no103⟩, ⟨rfl,TripleProof005.no104⟩, ⟨rfl,TripleProof005.no105⟩, ⟨rfl,TripleProof005.no106⟩, ⟨rfl,TripleProof005.no107⟩, ⟨rfl,TripleProof006.no108⟩, ⟨rfl,TripleProof006.no109⟩, ⟨rfl,TripleProof006.no110⟩, ⟨rfl,TripleProof006.no111⟩, ⟨rfl,TripleProof006.no112⟩, ⟨rfl,TripleProof006.no113⟩, ⟨rfl,TripleProof006.no114⟩, ⟨rfl,TripleProof006.no115⟩, ⟨rfl,TripleProof006.no116⟩, ⟨rfl,TripleProof006.no117⟩, ⟨rfl,TripleProof006.no118⟩, ⟨rfl,TripleProof006.no119⟩, ⟨rfl,TripleProof006.no120⟩, ⟨rfl,TripleProof006.no121⟩, ⟨rfl,TripleProof006.no122⟩, ⟨rfl,TripleProof006.no123⟩, ⟨rfl,TripleProof006.no124⟩, ⟨rfl,TripleProof006.no125⟩, ⟨rfl,TripleProof006.no126⟩, ⟨rfl,TripleProof006.no127⟩, ⟨rfl,TripleProof006.no128⟩, ⟨rfl,TripleProof006.no129⟩, ⟨rfl,TripleProof006.no130⟩, ⟨rfl,TripleProof006.no131⟩, ⟨rfl,TripleProof006.no132⟩, ⟨rfl,TripleProof006.no133⟩, ⟨rfl,TripleProof006.no134⟩, ⟨rfl,TripleProof007.no135⟩, ⟨rfl,TripleProof007.no136⟩, ⟨rfl,TripleProof007.no137⟩, ⟨rfl,TripleProof007.no138⟩, ⟨rfl,TripleProof007.no139⟩, ⟨rfl,TripleProof007.no140⟩, ⟨rfl,TripleProof007.no141⟩, ⟨rfl,TripleProof007.no142⟩, ⟨rfl,TripleProof007.no143⟩, ⟨rfl,TripleProof007.no144⟩, ⟨rfl,TripleProof007.no145⟩, ⟨rfl,TripleProof008.no146⟩, ⟨rfl,TripleProof008.no147⟩, ⟨rfl,TripleProof008.no148⟩, ⟨rfl,TripleProof008.no149⟩, ⟨rfl,TripleProof008.no150⟩, ⟨rfl,TripleProof008.no151⟩, ⟨rfl,TripleProof008.no152⟩, ⟨rfl,TripleProof008.no153⟩, ⟨rfl,TripleProof008.no154⟩, ⟨rfl,TripleProof008.no155⟩, ⟨rfl,TripleProof008.no156⟩, ⟨rfl,TripleProof008.no157⟩, ⟨rfl,TripleProof008.no158⟩, ⟨rfl,TripleProof008.no159⟩, ⟨rfl,TripleProof008.no160⟩, ⟨rfl,TripleProof008.no161⟩, ⟨rfl,TripleProof008.no162⟩, ⟨rfl,TripleProof008.no163⟩, ⟨rfl,TripleProof008.no164⟩, ⟨rfl,TripleProof008.no165⟩, ⟨rfl,TripleProof008.no166⟩, ⟨rfl,TripleProof008.no167⟩, ⟨rfl,TripleProof008.no168⟩, ⟨rfl,TripleProof008.no169⟩, ⟨rfl,TripleProof008.no170⟩, ⟨rfl,TripleProof008.no171⟩, ⟨rfl,TripleProof008.no172⟩, ⟨rfl,TripleProof008.no173⟩, ⟨rfl,TripleProof008.no174⟩, ⟨rfl,TripleProof009.no175⟩, ⟨rfl,TripleProof009.no176⟩, ⟨rfl,TripleProof009.no177⟩, ⟨rfl,TripleProof009.no178⟩, ⟨rfl,TripleProof009.no179⟩, ⟨rfl,TripleProof009.no180⟩, ⟨rfl,TripleProof009.no181⟩, ⟨rfl,TripleProof009.no182⟩, ⟨rfl,TripleProof009.no183⟩, ⟨rfl,TripleProof009.no184⟩, ⟨rfl,TripleProof009.no185⟩, ⟨rfl,TripleProof009.no186⟩, ⟨rfl,TripleProof009.no187⟩, ⟨rfl,TripleProof009.no188⟩, ⟨rfl,TripleProof009.no189⟩, ⟨rfl,TripleProof010.no190⟩, ⟨rfl,TripleProof010.no191⟩, ⟨rfl,TripleProof010.no192⟩, ⟨rfl,TripleProof010.no193⟩, ⟨rfl,TripleProof010.no194⟩, ⟨rfl,TripleProof010.no195⟩, ⟨rfl,TripleProof010.no196⟩, ⟨rfl,TripleProof010.no197⟩, ⟨rfl,TripleProof010.no198⟩, ⟨rfl,TripleProof010.no199⟩, ⟨rfl,TripleProof010.no200⟩, ⟨rfl,TripleProof010.no201⟩, ⟨rfl,TripleProof010.no202⟩, ⟨rfl,TripleProof011.no203⟩, ⟨rfl,TripleProof012.no204⟩, ⟨rfl,TripleProof012.no205⟩, ⟨rfl,TripleProof012.no206⟩, ⟨rfl,TripleProof012.no207⟩, ⟨rfl,TripleProof012.no208⟩, ⟨rfl,TripleProof012.no209⟩, ⟨rfl,TripleProof012.no210⟩, ⟨rfl,TripleProof012.no211⟩, ⟨rfl,TripleProof012.no212⟩, ⟨rfl,TripleProof012.no213⟩, ⟨rfl,TripleProof012.no214⟩, ⟨rfl,TripleProof012.no215⟩, ⟨rfl,TripleProof012.no216⟩, ⟨rfl,TripleProof012.no217⟩, ⟨rfl,TripleProof012.no218⟩, ⟨rfl,TripleProof012.no219⟩, ⟨rfl,TripleProof012.no220⟩, ⟨rfl,TripleProof012.no221⟩, ⟨rfl,TripleProof012.no222⟩, ⟨rfl,TripleProof012.no223⟩, ⟨rfl,TripleProof012.no224⟩, ⟨rfl,TripleProof012.no225⟩, ⟨rfl,TripleProof012.no226⟩, ⟨rfl,TripleProof012.no227⟩, ⟨rfl,TripleProof013.no228⟩, ⟨rfl,TripleProof013.no229⟩, ⟨rfl,TripleProof013.no230⟩, ⟨rfl,TripleProof013.no231⟩, ⟨rfl,TripleProof013.no232⟩, ⟨rfl,TripleProof013.no233⟩, ⟨rfl,TripleProof013.no234⟩, ⟨rfl,TripleProof013.no235⟩, ⟨rfl,TripleProof013.no236⟩, ⟨rfl,TripleProof013.no237⟩, ⟨rfl,TripleProof013.no238⟩, ⟨rfl,TripleProof013.no239⟩, ⟨rfl,TripleProof013.no240⟩, ⟨rfl,TripleProof013.no241⟩, ⟨rfl,TripleProof013.no242⟩, ⟨rfl,TripleProof013.no243⟩, ⟨rfl,TripleProof013.no244⟩, ⟨rfl,TripleProof013.no245⟩, ⟨rfl,TripleProof013.no246⟩, ⟨rfl,TripleProof013.no247⟩, ⟨rfl,TripleProof013.no248⟩, ⟨rfl,TripleProof014.no249⟩, ⟨rfl,TripleProof014.no250⟩, ⟨rfl,TripleProof014.no251⟩, ⟨rfl,TripleProof014.no252⟩, ⟨rfl,TripleProof014.no253⟩, ⟨rfl,TripleProof014.no254⟩, ⟨rfl,TripleProof014.no255⟩, ⟨rfl,TripleProof014.no256⟩, ⟨rfl,TripleProof014.no257⟩, ⟨rfl,TripleProof015.no258⟩, ⟨rfl,TripleProof015.no259⟩, ⟨rfl,TripleProof015.no260⟩, ⟨rfl,TripleProof015.no261⟩, ⟨rfl,TripleProof015.no262⟩, ⟨rfl,TripleProof015.no263⟩, ⟨rfl,TripleProof016.no264⟩, ⟨rfl,TripleProof016.no265⟩, ⟨rfl,TripleProof016.no266⟩, ⟨rfl,TripleProof016.no267⟩, ⟨rfl,TripleProof016.no268⟩, ⟨rfl,TripleProof016.no269⟩, ⟨rfl,TripleProof016.no270⟩, ⟨rfl,TripleProof016.no271⟩, ⟨rfl,TripleProof016.no272⟩, ⟨rfl,TripleProof016.no273⟩, ⟨rfl,TripleProof016.no274⟩, ⟨rfl,TripleProof016.no275⟩, ⟨rfl,TripleProof016.no276⟩, ⟨rfl,TripleProof016.no277⟩, ⟨rfl,TripleProof016.no278⟩, ⟨rfl,TripleProof016.no279⟩, ⟨rfl,TripleProof016.no280⟩, ⟨rfl,TripleProof016.no281⟩, ⟨rfl,TripleProof016.no282⟩, ⟨rfl,TripleProof016.no283⟩, ⟨rfl,TripleProof016.no284⟩, ⟨rfl,TripleProof016.no285⟩, ⟨rfl,TripleProof017.no286⟩, ⟨rfl,TripleProof017.no287⟩, ⟨rfl,TripleProof017.no288⟩, ⟨rfl,TripleProof017.no289⟩, ⟨rfl,TripleProof017.no290⟩, ⟨rfl,TripleProof017.no291⟩, ⟨rfl,TripleProof017.no292⟩, ⟨rfl,TripleProof017.no293⟩, ⟨rfl,TripleProof017.no294⟩, ⟨rfl,TripleProof017.no295⟩, ⟨rfl,TripleProof017.no296⟩, ⟨rfl,TripleProof017.no297⟩, ⟨rfl,TripleProof017.no298⟩, ⟨rfl,TripleProof017.no299⟩, ⟨rfl,TripleProof017.no300⟩, ⟨rfl,TripleProof017.no301⟩, ⟨rfl,TripleProof017.no302⟩, ⟨rfl,TripleProof017.no303⟩, ⟨rfl,TripleProof017.no304⟩, ⟨rfl,TripleProof017.no305⟩, ⟨rfl,TripleProof017.no306⟩, ⟨rfl,TripleProof017.no307⟩, ⟨rfl,TripleProof017.no308⟩, ⟨rfl,TripleProof017.no309⟩, ⟨rfl,TripleProof017.no310⟩, ⟨rfl,TripleProof017.no311⟩, ⟨rfl,TripleProof017.no312⟩, ⟨rfl,TripleProof017.no313⟩, ⟨rfl,TripleProof017.no314⟩, ⟨rfl,TripleProof017.no315⟩, ⟨rfl,TripleProof017.no316⟩, ⟨rfl,TripleProof017.no317⟩, ⟨rfl,TripleProof017.no318⟩, ⟨rfl,TripleProof017.no319⟩, ⟨rfl,TripleProof017.no320⟩, ⟨rfl,TripleProof017.no321⟩, ⟨rfl,TripleProof017.no322⟩, ⟨rfl,TripleProof018.no323⟩, ⟨rfl,TripleProof018.no324⟩, ⟨rfl,TripleProof018.no325⟩, ⟨rfl,TripleProof018.no326⟩, ⟨rfl,TripleProof018.no327⟩, ⟨rfl,TripleProof018.no328⟩, ⟨rfl,TripleProof018.no329⟩, ⟨rfl,TripleProof018.no330⟩, ⟨rfl,TripleProof018.no331⟩, ⟨rfl,TripleProof018.no332⟩, ⟨rfl,TripleProof018.no333⟩, ⟨rfl,TripleProof018.no334⟩, ⟨rfl,TripleProof018.no335⟩, ⟨rfl,TripleProof018.no336⟩, ⟨rfl,TripleProof018.no337⟩, ⟨rfl,TripleProof018.no338⟩, ⟨rfl,TripleProof018.no339⟩, ⟨rfl,TripleProof018.no340⟩, ⟨rfl,TripleProof018.no341⟩, ⟨rfl,TripleProof018.no342⟩, ⟨rfl,TripleProof018.no343⟩, ⟨rfl,TripleProof018.no344⟩, ⟨rfl,TripleProof018.no345⟩, ⟨rfl,TripleProof018.no346⟩, ⟨rfl,TripleProof018.no347⟩, ⟨rfl,TripleProof018.no348⟩, ⟨rfl,TripleProof019.no349⟩, ⟨rfl,TripleProof019.no350⟩,trivial⟩
end RamseyShape

namespace RamseyShape
def kt262143b0 : KeyTree := (.fork 1340542 (.fork 1227512 (.fork 1210748 (.fork 1162361 (.fork 1113212 (leaf 67 120 124 0 1754760) (.fork 1145978 (leaf 69 120 122 0 1754704) (leaf 70 120 121 0 1754641))) (.fork 1178744 (leaf 71 120 120 1 1754760) (.fork 1210494 (leaf 73 112 126 2 1754760) (leaf 73 114 124 3 1754760)))) (.fork 1226877 (.fork 1211002 (leaf 73 116 122 3 1754704) (.fork 1211256 (leaf 73 118 120 4 1754760) (leaf 74 112 125 2 1754753))) (.fork 1227004 (leaf 74 113 124 3 1754753) (.fork 1227385 (leaf 74 116 121 3 1754641) (leaf 74 117 120 4 1754753))))) (.fork 1260024 (.fork 1259643 (.fork 1243260 (leaf 75 112 124 5 1754760) (.fork 1243768 (leaf 75 116 120 6 1754760) (leaf 76 112 123 2 1754690))) (.fork 1259770 (leaf 76 113 122 3 1754690) (.fork 1259897 (leaf 76 114 121 3 1754634) (leaf 76 115 120 4 1754690)))) (.fork 1292409 (.fork 1276026 (leaf 77 112 122 5 1754704) (.fork 1276280 (leaf 77 114 120 6 1754704) (leaf 78 112 121 5 1754641))) (.fork 1292536 (leaf 78 113 120 6 1754641) (.fork 1308792 (leaf 79 112 120 7 1754760) (leaf 81 104 126 2 1751176)))))) (.fork 1389945 (.fork 1357433 (.fork 1341304 (.fork 1340796 (leaf 81 106 124 3 1751176) (.fork 1341050 (leaf 81 108 122 3 1751120) (leaf 81 110 120 4 1751176))) (.fork 1356925 (leaf 82 104 125 2 1751169) (.fork 1357052 (leaf 82 105 124 3 1751169) (leaf 82 108 121 3 1751057)))) (.fork 1373816 (.fork 1357560 (leaf 82 109 120 4 1751169) (.fork 1373308 (leaf 83 104 124 5 1751176) (leaf 83 108 120 6 1751176))) (.fork 1389691 (leaf 84 104 123 2 1751106) (.fork 1389818 (leaf 84 105 122 3 1751106) (leaf 84 106 121 3 1751050))))) (.fork 1438840 (.fork 1406328 (.fork 1390072 (leaf 84 107 120 4 1751106) (.fork 1406074 (leaf 85 104 122 5 1751120) (leaf 85 106 120 6 1751120))) (.fork 1422457 (leaf 86 104 121 5 1751057) (.fork 1422584 (leaf 86 105 120 6 1751057) (leaf 87 104 120 7 1751176)))) (.fork 1454588 (.fork 1454334 (leaf 88 97 126 2 1718920) (.fork 1454461 (leaf 88 98 125 2 1718913) (leaf 88 99 124 5 1718920))) (.fork 1454715 (leaf 88 100 123 2 1718850) (.fork 1454842 (leaf 88 101 122 5 1718864) (leaf 88 102 121 5 1718801)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt262143b0_ok : kt262143b0.every (goodLink orbitRows 262143) = true := by decide +kernel
def kt262143b48 : KeyTree := (.fork 1487989 (.fork 1470844 (.fork 1455604 (.fork 1455223 (.fork 1455096 (leaf 88 103 120 7 1718920) (leaf 88 104 119 8 1754760)) (.fork 1455350 (leaf 88 105 118 9 1754760) (.fork 1455477 (leaf 88 106 117 9 1754753) (leaf 88 107 116 9 1751106)))) (.fork 1455858 (.fork 1455731 (leaf 88 108 115 9 1754690) (leaf 88 109 114 9 1751169)) (.fork 1455985 (leaf 88 110 113 9 1751176) (.fork 1456112 (leaf 88 111 112 8 1751176) (leaf 89 98 124 3 1718913))))) (.fork 1472114 (.fork 1471352 (.fork 1471098 (leaf 89 100 122 3 1718850) (leaf 89 102 120 6 1718801)) (.fork 1471606 (leaf 89 104 118 9 1726088) (.fork 1471860 (leaf 89 106 116 10 1754760) (leaf 89 108 114 10 1751176)))) (.fork 1487100 (.fork 1472368 (leaf 89 110 112 9 1693832) (leaf 90 97 124 3 1718920)) (.fork 1487481 (leaf 90 100 121 3 1718794) (.fork 1487608 (leaf 90 101 120 6 1718864) (leaf 90 104 117 9 1726081)))))) (.fork 1520755 (.fork 1504372 (.fork 1488497 (.fork 1488116 (leaf 90 105 116 10 1726088) (leaf 90 108 113 10 1693832)) (.fork 1488624 (leaf 90 109 112 9 1693825) (.fork 1503864 (leaf 91 100 120 4 1718850) (leaf 91 104 116 9 1718850)))) (.fork 1519866 (.fork 1504880 (leaf 91 108 112 9 1690178) (leaf 92 97 122 3 1718864)) (.fork 1519993 (leaf 92 98 121 3 1718801) (.fork 1520120 (leaf 92 99 120 6 1718920) (leaf 92 104 115 9 1726018))))) (.fork 1537138 (.fork 1521009 (.fork 1520882 (leaf 92 105 114 10 1718920) (leaf 92 106 113 10 1690248)) (.fork 1521136 (leaf 92 107 112 9 1693762) (.fork 1536376 (leaf 93 98 120 4 1718913) (leaf 93 104 114 9 1718913)))) (.fork 1552632 (.fork 1537392 (leaf 93 106 112 9 1690241) (leaf 94 97 120 4 1718920)) (.fork 1553521 (leaf 94 104 113 9 1718920) (.fork 1553648 (leaf 94 105 112 9 1690248) (leaf 95 104 112 8 1718920)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt262143b48_ok : kt262143b48.every (goodLink orbitRows 262143) = true := by decide +kernel
def links262143 : KeyTree := (.fork 1454969 kt262143b0 kt262143b48)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem good262143 : (links262143).every (goodLink orbitRows 262143) = true := by
  simp only [links262143,KeyTree.every,kt262143b0_ok,kt262143b48_ok,Bool.true_and]
end RamseyShape

namespace RamseyShape
def kt507903b0 : KeyTree := (.fork 948342 (.fork 866554 (.fork 833788 (.fork 817786 (.fork 817278 (leaf 49 112 126 11 1754760) (.fork 817532 (leaf 49 114 124 12 1754760) (leaf 49 116 122 12 1754704))) (.fork 818040 (leaf 49 118 120 12 1754200) (.fork 833661 (leaf 50 112 125 11 1754753) (leaf 50 113 124 12 1754753)))) (.fork 850044 (.fork 834169 (leaf 50 116 121 12 1754641) (.fork 834296 (leaf 50 117 120 12 1754137) (leaf 51 112 124 13 1754760))) (.fork 850552 (leaf 51 116 120 14 1754760) (.fork 866427 (leaf 52 112 123 11 1754690) (leaf 52 113 122 12 1754690))))) (.fork 899320 (.fork 882810 (.fork 866681 (leaf 52 114 121 12 1754634) (.fork 866808 (leaf 52 115 120 12 1753626) (leaf 53 112 122 13 1754704))) (.fork 883064 (leaf 53 114 120 14 1754704) (.fork 899193 (leaf 54 112 121 13 1754641) (leaf 54 113 120 14 1754641)))) (.fork 932086 (.fork 915576 (leaf 55 112 120 15 1754760) (.fork 931959 (leaf 56 112 119 11 1754179) (leaf 56 113 118 12 1754179))) (.fork 932213 (leaf 56 114 117 12 1754123) (.fork 932340 (leaf 56 115 116 12 1753619) (leaf 57 112 118 13 1754200)))))) (.fork 1342074 (.fork 997618 (.fork 964852 (.fork 948596 (leaf 57 114 116 14 1754200) (.fork 964725 (leaf 58 112 117 13 1754137) (leaf 58 113 116 14 1754137))) (.fork 981108 (leaf 59 112 116 15 1754312) (.fork 997491 (leaf 60 112 115 13 1753626) (leaf 60 113 114 14 1753626)))) (.fork 1046640 (.fork 1013874 (leaf 61 112 114 15 1753808) (.fork 1030257 (leaf 62 112 113 15 1753297) (leaf 63 112 112 16 1754760))) (.fork 1341566 (leaf 81 112 126 11 1525384) (.fork 1341820 (leaf 81 114 124 12 1525384) (leaf 81 116 122 12 1525328))))) (.fork 1374332 (.fork 1358076 (.fork 1342328 (leaf 81 118 120 12 1524824) (.fork 1357949 (leaf 82 112 125 11 1525377) (leaf 82 113 124 12 1525377))) (.fork 1358457 (leaf 82 116 121 12 1525265) (.fork 1358584 (leaf 82 117 120 12 1524761) (leaf 83 112 124 13 1525384)))) (.fork 1390842 (.fork 1374840 (leaf 83 116 120 14 1525384) (.fork 1390715 (leaf 84 112 123 11 1525314) (leaf 84 113 122 12 1525314))) (.fork 1390969 (leaf 84 114 121 12 1525258) (.fork 1391096 (leaf 84 115 120 12 1524250) (leaf 85 112 122 13 1525328)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt507903b0_ok : kt507903b0.every (goodLink orbitRows 507903) = true := by decide +kernel
def kt507903b48 : KeyTree := (.fork 1620220 (.fork 1489140 (.fork 1456374 (.fork 1423608 (.fork 1407352 (leaf 85 114 120 14 1525328) (.fork 1423481 (leaf 86 112 121 13 1525265) (leaf 86 113 120 14 1525265))) (.fork 1439864 (leaf 87 112 120 15 1525384) (.fork 1456247 (leaf 88 112 119 11 1524803) (leaf 88 113 118 12 1524803)))) (.fork 1472630 (.fork 1456501 (leaf 88 114 117 12 1524747) (.fork 1456628 (leaf 88 115 116 12 1524243) (leaf 89 112 118 13 1524824))) (.fork 1472884 (leaf 89 114 116 14 1524824) (.fork 1489013 (leaf 90 112 117 13 1524761) (leaf 90 113 116 14 1524761))))) (.fork 1570928 (.fork 1521906 (.fork 1505396 (leaf 91 112 116 15 1524936) (.fork 1521779 (leaf 92 112 115 13 1524250) (leaf 92 113 114 14 1524250))) (.fork 1538162 (leaf 93 112 114 15 1524432) (.fork 1554545 (leaf 94 112 113 15 1523921) (leaf 95 112 112 16 1525384)))) (.fork 1604218 (.fork 1603710 (leaf 97 112 126 11 1267336) (.fork 1603964 (leaf 97 114 124 12 1267336) (leaf 97 116 122 12 1267280))) (.fork 1604472 (leaf 97 118 120 12 1266776) (.fork 1620093 (leaf 98 112 125 11 1267329) (leaf 98 113 124 12 1267329)))))) (.fork 1685752 (.fork 1652986 (.fork 1636476 (.fork 1620601 (leaf 98 116 121 12 1267217) (.fork 1620728 (leaf 98 117 120 12 1266713) (leaf 99 112 124 13 1267336))) (.fork 1636984 (leaf 99 116 120 14 1267336) (.fork 1652859 (leaf 100 112 123 11 1267266) (leaf 100 113 122 12 1267266)))) (.fork 1669242 (.fork 1653113 (leaf 100 114 121 12 1267210) (.fork 1653240 (leaf 100 115 120 12 1266202) (leaf 101 112 122 13 1267280))) (.fork 1669496 (leaf 101 114 120 14 1267280) (.fork 1685625 (leaf 102 112 121 13 1267217) (leaf 102 113 120 14 1267217))))) (.fork 1734774 (.fork 1718518 (.fork 1702008 (leaf 103 112 120 15 1267336) (.fork 1718391 (leaf 104 112 119 11 1266755) (leaf 104 113 118 12 1266755))) (.fork 1718645 (leaf 104 114 117 12 1266699) (.fork 1718772 (leaf 104 115 116 12 1266195) (leaf 105 112 118 13 1266776)))) (.fork 1751284 (.fork 1735028 (leaf 105 114 116 14 1266776) (.fork 1751157 (leaf 106 112 117 13 1266713) (leaf 106 113 116 14 1266713))) (.fork 1767540 (leaf 107 112 116 15 1266888) (.fork 1783923 (leaf 108 112 115 13 1266202) (leaf 108 113 114 14 1266202)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt507903b48_ok : kt507903b48.every (goodLink orbitRows 507903) = true := by decide +kernel
def kt507903b96 : KeyTree := (.fork 1849848 (.fork 1849590 (.fork 1849463 (.fork 1816689 (.fork 1800306 (leaf 109 112 114 15 1266384) (leaf 110 112 113 15 1265873)) (.fork 1833072 (leaf 111 112 112 16 1267336) (leaf 112 112 119 17 1754760))) (.fork 1849469 (.fork 1849467 (leaf 112 112 123 17 1754312) (leaf 112 112 125 17 1753808)) (.fork 1849470 (leaf 112 112 126 17 1753297) (.fork 1849471 (leaf 112 112 127 18 1754760) (leaf 112 113 118 19 1754760))))) (.fork 1849717 (.fork 1849596 (.fork 1849594 (leaf 112 113 122 19 1754312) (leaf 112 113 124 19 1753808)) (.fork 1849598 (leaf 112 113 126 20 1754760) (leaf 112 114 117 19 1754753))) (.fork 1849724 (.fork 1849721 (leaf 112 114 121 19 1754305) (leaf 112 114 124 19 1753297)) (.fork 1849725 (leaf 112 114 125 20 1754753) (.fork 1849844 (leaf 112 115 116 19 1754690) (leaf 112 115 120 19 1754179)))))) (.fork 1850360 (.fork 1849979 (.fork 1849977 (.fork 1849852 (leaf 112 115 124 21 1754760) (leaf 112 116 121 19 1753794)) (.fork 1849978 (leaf 112 116 122 19 1753290) (leaf 112 116 123 20 1754690))) (.fork 1850106 (.fork 1850104 (leaf 112 117 120 19 1753731) (leaf 112 117 122 21 1754704)) (.fork 1850232 (leaf 112 118 120 19 1753227) (.fork 1850233 (leaf 112 118 121 21 1754200) (leaf 112 119 120 20 1754179))))) (.fork 1866362 (.fork 1866104 (.fork 1866100 (leaf 113 114 116 22 1754760) (leaf 113 114 120 22 1754312)) (.fork 1866108 (leaf 113 114 124 23 1754760) (.fork 1866360 (leaf 113 116 120 22 1753808) (leaf 113 116 122 23 1754704)))) (.fork 1882744 (.fork 1866616 (leaf 113 118 120 23 1754200) (leaf 114 116 120 22 1753297)) (.fork 1882745 (leaf 114 116 121 23 1754641) (.fork 1882872 (leaf 114 117 120 23 1754137) (leaf 115 116 120 23 1753626)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt507903b96_ok : kt507903b96.every (goodLink orbitRows 507903) = true := by decide +kernel
def links507903 : KeyTree := (.fork 1407098 kt507903b0 (.fork 1784050 kt507903b48 kt507903b96))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem good507903 : (links507903).every (goodLink orbitRows 507903) = true := by
  simp only [links507903,KeyTree.every,kt507903b0_ok,kt507903b48_ok,kt507903b96_ok,Bool.true_and]
end RamseyShape

namespace RamseyShape
def kt516095b0 : KeyTree := (.fork 816254 (.fork 703224 (.fork 686460 (.fork 638073 (.fork 588924 (leaf 35 120 124 24 1754760) (.fork 621690 (leaf 37 120 122 24 1754704) (leaf 38 120 121 24 1754641))) (.fork 654456 (leaf 39 120 120 25 1754760) (.fork 686206 (leaf 41 112 126 26 1754760) (leaf 41 114 124 27 1754760)))) (.fork 702589 (.fork 686714 (leaf 41 116 122 27 1754704) (.fork 686968 (leaf 41 118 120 28 1754760) (leaf 42 112 125 26 1754753))) (.fork 702716 (leaf 42 113 124 27 1754753) (.fork 703097 (leaf 42 116 121 27 1754641) (leaf 42 117 120 28 1754753))))) (.fork 735736 (.fork 735355 (.fork 718972 (leaf 43 112 124 29 1754760) (.fork 719480 (leaf 43 116 120 30 1754760) (leaf 44 112 123 26 1754690))) (.fork 735482 (leaf 44 113 122 27 1754690) (.fork 735609 (leaf 44 114 121 27 1754634) (leaf 44 115 120 28 1754690)))) (.fork 768121 (.fork 751738 (leaf 45 112 122 29 1754704) (.fork 751992 (leaf 45 114 120 30 1754704) (leaf 46 112 121 29 1754641))) (.fork 768248 (leaf 46 113 120 30 1754641) (.fork 784504 (leaf 47 112 120 31 1754760) (leaf 49 104 126 32 1754760)))))) (.fork 865657 (.fork 833145 (.fork 817016 (.fork 816508 (leaf 49 106 124 33 1754760) (.fork 816762 (leaf 49 108 122 33 1754704) (leaf 49 110 120 34 1754760))) (.fork 832637 (leaf 50 104 125 32 1754753) (.fork 832764 (leaf 50 105 124 33 1754753) (leaf 50 108 121 33 1754641)))) (.fork 849528 (.fork 833272 (leaf 50 109 120 34 1754753) (.fork 849020 (leaf 51 104 124 35 1754760) (leaf 51 108 120 36 1754760))) (.fork 865403 (leaf 52 104 123 32 1754690) (.fork 865530 (leaf 52 105 122 33 1754690) (leaf 52 106 121 33 1754634))))) (.fork 914552 (.fork 882040 (.fork 865784 (leaf 52 107 120 34 1754690) (.fork 881786 (leaf 53 104 122 35 1754704) (leaf 53 106 120 36 1754704))) (.fork 898169 (leaf 54 104 121 35 1754641) (.fork 898296 (leaf 54 105 120 36 1754641) (leaf 55 104 120 37 1754760)))) (.fork 930300 (.fork 930046 (leaf 56 97 126 38 1754760) (.fork 930173 (leaf 56 98 125 38 1754753) (leaf 56 99 124 39 1754760))) (.fork 930427 (leaf 56 100 123 38 1754690) (.fork 930554 (leaf 56 101 122 39 1754704) (leaf 56 102 121 39 1754641)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt516095b0_ok : kt516095b0.every (goodLink orbitRows 516095) = true := by decide +kernel
def kt516095b48 : KeyTree := (.fork 979576 (.fork 947064 (.fork 931443 (.fork 931062 (.fork 930808 (leaf 56 103 120 40 1754760) (.fork 930935 (leaf 56 104 119 41 1754760) (leaf 56 105 118 42 1754760))) (.fork 931189 (leaf 56 106 117 42 1754753) (.fork 931316 (leaf 56 107 116 43 1754760) (leaf 56 108 115 42 1754690)))) (.fork 931824 (.fork 931570 (leaf 56 109 114 43 1754704) (.fork 931697 (leaf 56 110 113 43 1754641) (leaf 56 111 112 44 1754760))) (.fork 946556 (leaf 57 98 124 45 1754760) (.fork 946810 (leaf 57 100 122 45 1754704) (leaf 57 102 120 46 1754760))))) (.fork 963193 (.fork 947826 (.fork 947318 (leaf 57 104 118 47 1754760) (.fork 947572 (leaf 57 106 116 48 1754760) (leaf 57 108 114 48 1754704))) (.fork 948080 (leaf 57 110 112 49 1754760) (.fork 962812 (leaf 58 97 124 45 1754753) (leaf 58 100 121 45 1754641)))) (.fork 963828 (.fork 963320 (leaf 58 101 120 46 1754753) (.fork 963701 (leaf 58 104 117 47 1754753) (leaf 58 105 116 48 1754753))) (.fork 964209 (leaf 58 108 113 48 1754641) (.fork 964336 (leaf 58 109 112 49 1754753) (leaf 59 100 120 50 1754760)))))) (.fork 1013104 (.fork 996467 (.fork 995578 (.fork 980084 (leaf 59 104 116 51 1754760) (.fork 980592 (leaf 59 108 112 52 1754760) (leaf 60 97 122 45 1754690))) (.fork 995705 (leaf 60 98 121 45 1754634) (.fork 995832 (leaf 60 99 120 46 1754690) (leaf 60 104 115 47 1754690)))) (.fork 996848 (.fork 996594 (leaf 60 105 114 48 1754690) (.fork 996721 (leaf 60 106 113 48 1754634) (leaf 60 107 112 49 1754690))) (.fork 1012088 (leaf 61 98 120 50 1754704) (.fork 1012850 (leaf 61 104 114 51 1754704) (leaf 61 106 112 52 1754704))))) (.fork 1145978 (.fork 1029360 (.fork 1028344 (leaf 62 97 120 50 1754641) (.fork 1029233 (leaf 62 104 113 51 1754641) (leaf 62 105 112 52 1754641))) (.fork 1045616 (leaf 63 104 112 53 1754760) (.fork 1113212 (leaf 67 120 124 24 1521800) (leaf 69 120 122 24 1521744)))) (.fork 1210494 (.fork 1162361 (leaf 70 120 121 24 1521681) (.fork 1178744 (leaf 71 120 120 25 1521800) (leaf 73 112 126 32 1521800))) (.fork 1210748 (leaf 73 114 124 33 1521800) (.fork 1211002 (leaf 73 116 122 33 1521744) (leaf 73 118 120 34 1521800)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt516095b48_ok : kt516095b48.every (goodLink orbitRows 516095) = true := by decide +kernel
def kt516095b96 : KeyTree := (.fork 1373308 (.fork 1276280 (.fork 1243768 (.fork 1227385 (.fork 1226877 (leaf 74 112 125 32 1521793) (.fork 1227004 (leaf 74 113 124 33 1521793) (leaf 74 116 121 33 1521681))) (.fork 1227512 (leaf 74 117 120 34 1521793) (.fork 1243260 (leaf 75 112 124 35 1521800) (leaf 75 116 120 36 1521800)))) (.fork 1259897 (.fork 1259643 (leaf 76 112 123 32 1521730) (.fork 1259770 (leaf 76 113 122 33 1521730) (leaf 76 114 121 33 1521674))) (.fork 1260024 (leaf 76 115 120 34 1521730) (.fork 1276026 (leaf 77 112 122 35 1521744) (leaf 77 114 120 36 1521744))))) (.fork 1341050 (.fork 1308792 (.fork 1292409 (leaf 78 112 121 35 1521681) (.fork 1292536 (leaf 78 113 120 36 1521681) (leaf 79 112 120 37 1521800))) (.fork 1340542 (leaf 81 104 126 26 1521800) (.fork 1340796 (leaf 81 106 124 27 1521800) (leaf 81 108 122 27 1521744)))) (.fork 1357052 (.fork 1341304 (leaf 81 110 120 28 1521800) (.fork 1356925 (leaf 82 104 125 26 1521793) (leaf 82 105 124 27 1521793))) (.fork 1357433 (leaf 82 108 121 27 1521681) (.fork 1357560 (leaf 82 109 120 28 1521793) (leaf 83 104 124 29 1521800)))))) (.fork 1454461 (.fork 1406074 (.fork 1389818 (.fork 1373816 (leaf 83 108 120 30 1521800) (.fork 1389691 (leaf 84 104 123 26 1521730) (leaf 84 105 122 27 1521730))) (.fork 1389945 (leaf 84 106 121 27 1521674) (.fork 1390072 (leaf 84 107 120 28 1521730) (leaf 85 104 122 29 1521744)))) (.fork 1422584 (.fork 1406328 (leaf 85 106 120 30 1521744) (.fork 1422457 (leaf 86 104 121 29 1521681) (leaf 86 105 120 30 1521681))) (.fork 1438840 (leaf 87 104 120 31 1521800) (.fork 1454334 (leaf 88 97 126 38 1521800) (leaf 88 98 125 38 1521793))))) (.fork 1455223 (.fork 1454842 (.fork 1454588 (leaf 88 99 124 39 1521800) (.fork 1454715 (leaf 88 100 123 38 1521730) (leaf 88 101 122 39 1521744))) (.fork 1454969 (leaf 88 102 121 39 1521681) (.fork 1455096 (leaf 88 103 120 40 1521800) (leaf 88 104 119 44 1521800)))) (.fork 1455604 (.fork 1455350 (leaf 88 105 118 43 1521681) (.fork 1455477 (leaf 88 106 117 43 1521744) (leaf 88 107 116 42 1521730))) (.fork 1455731 (leaf 88 108 115 43 1521800) (.fork 1455858 (leaf 88 109 114 42 1521793) (leaf 88 110 113 42 1521800)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt516095b96_ok : kt516095b96.every (goodLink orbitRows 516095) = true := by decide +kernel
def kt516095b144 : KeyTree := (.fork 1521009 (.fork 1487989 (.fork 1471860 (.fork 1471098 (.fork 1456112 (leaf 88 111 112 41 1521800) (.fork 1470844 (leaf 89 98 124 45 1521800) (leaf 89 100 122 45 1521744))) (.fork 1471352 (leaf 89 102 120 46 1521800) (.fork 1471606 (leaf 89 104 118 49 1521800) (leaf 89 106 116 48 1521744)))) (.fork 1487100 (.fork 1472114 (leaf 89 108 114 48 1521800) (.fork 1472368 (leaf 89 110 112 47 1521800) (leaf 90 97 124 45 1521793))) (.fork 1487481 (leaf 90 100 121 45 1521681) (.fork 1487608 (leaf 90 101 120 46 1521793) (leaf 90 104 117 49 1521793))))) (.fork 1504880 (.fork 1488624 (.fork 1488116 (leaf 90 105 116 48 1521681) (.fork 1488497 (leaf 90 108 113 48 1521793) (leaf 90 109 112 47 1521793))) (.fork 1503864 (leaf 91 100 120 50 1521800) (.fork 1504372 (leaf 91 104 116 52 1521800) (leaf 91 108 112 51 1521800)))) (.fork 1520120 (.fork 1519866 (leaf 92 97 122 45 1521730) (.fork 1519993 (leaf 92 98 121 45 1521674) (leaf 92 99 120 46 1521730))) (.fork 1520755 (leaf 92 104 115 49 1521730) (.fork 1520882 (leaf 92 105 114 48 1521674) (leaf 92 106 113 48 1521730)))))) (.fork 1603448 (.fork 1553521 (.fork 1537138 (.fork 1521136 (leaf 92 107 112 47 1521730) (.fork 1536376 (leaf 93 98 120 50 1521744) (leaf 93 104 114 52 1521744))) (.fork 1537392 (leaf 93 106 112 51 1521744) (.fork 1552632 (leaf 94 97 120 50 1521681) (leaf 94 104 113 52 1521681)))) (.fork 1602686 (.fork 1553648 (leaf 94 105 112 51 1521681) (.fork 1569904 (leaf 95 104 112 53 1521800) (leaf 97 104 126 54 1754760))) (.fork 1602940 (leaf 97 106 124 55 1754760) (.fork 1603194 (leaf 97 108 122 55 1754704) (leaf 97 110 120 56 1754760))))) (.fork 1604732 (.fork 1604218 (.fork 1603710 (leaf 97 112 126 54 1521800) (.fork 1603964 (leaf 97 114 124 55 1521800) (leaf 97 116 122 55 1521744))) (.fork 1604472 (leaf 97 118 120 56 1521800) (.fork 1604730 (leaf 97 120 122 57 1754760) (leaf 97 120 124 57 1754704)))) (.fork 1619069 (.fork 1604734 (leaf 97 120 126 58 1754760) (.fork 1604988 (leaf 97 122 124 59 1754760) (leaf 98 104 125 54 1754753))) (.fork 1619196 (leaf 98 105 124 55 1754753) (.fork 1619577 (leaf 98 108 121 55 1754641) (leaf 98 109 120 56 1754753)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt516095b144_ok : kt516095b144.every (goodLink orbitRows 516095) = true := by decide +kernel
def kt516095b192 : KeyTree := (.fork 1653882 (.fork 1636984 (.fork 1621116 (.fork 1620601 (.fork 1620093 (leaf 98 112 125 54 1521793) (.fork 1620220 (leaf 98 113 124 55 1521793) (leaf 98 116 121 55 1521681))) (.fork 1620728 (leaf 98 117 120 56 1521793) (.fork 1621113 (leaf 98 120 121 57 1754753) (leaf 98 120 124 57 1754641)))) (.fork 1635452 (.fork 1621117 (leaf 98 120 125 58 1754753) (.fork 1621244 (leaf 98 121 124 59 1754753) (leaf 99 104 124 60 1754760))) (.fork 1635960 (leaf 99 108 120 61 1754760) (.fork 1636476 (leaf 99 112 124 60 1521800) (leaf 99 116 120 61 1521800))))) (.fork 1652216 (.fork 1651835 (.fork 1637496 (leaf 99 120 120 62 1754760) (.fork 1637500 (leaf 99 120 124 63 1754760) (leaf 100 104 123 54 1754690))) (.fork 1651962 (leaf 100 105 122 55 1754690) (.fork 1652089 (leaf 100 106 121 55 1754634) (leaf 100 107 120 56 1754690)))) (.fork 1653113 (.fork 1652859 (leaf 100 112 123 54 1521730) (.fork 1652986 (leaf 100 113 122 55 1521730) (leaf 100 114 121 55 1521674))) (.fork 1653240 (leaf 100 115 120 56 1521730) (.fork 1653881 (leaf 100 120 121 57 1754690) (leaf 100 120 122 57 1754634)))))) (.fork 1685752 (.fork 1669496 (.fork 1668218 (.fork 1653883 (leaf 100 120 123 58 1754690) (.fork 1654010 (leaf 100 121 122 59 1754690) (leaf 101 104 122 60 1754704))) (.fork 1668472 (leaf 101 106 120 61 1754704) (.fork 1669242 (leaf 101 112 122 60 1521744) (leaf 101 114 120 61 1521744)))) (.fork 1684601 (.fork 1670264 (leaf 101 120 120 62 1754704) (.fork 1670266 (leaf 101 120 122 63 1754704) (leaf 102 104 121 60 1754641))) (.fork 1684728 (leaf 102 105 120 61 1754641) (.fork 1685625 (leaf 102 112 121 60 1521681) (leaf 102 113 120 61 1521681))))) (.fork 1717367 (.fork 1700984 (.fork 1686648 (leaf 102 120 120 62 1754641) (.fork 1686649 (leaf 102 120 121 63 1754641) (leaf 103 104 120 64 1754760))) (.fork 1702008 (leaf 103 112 120 64 1521800) (.fork 1703032 (leaf 103 120 120 65 1754760) (leaf 104 104 119 66 1754760)))) (.fork 1717748 (.fork 1717494 (leaf 104 105 118 67 1754760) (.fork 1717621 (leaf 104 106 117 67 1754753) (leaf 104 107 116 68 1754760))) (.fork 1717875 (leaf 104 108 115 67 1754690) (.fork 1718002 (leaf 104 109 114 68 1754704) (leaf 104 110 113 68 1754641)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt516095b192_ok : kt516095b192.every (goodLink orbitRows 516095) = true := by decide +kernel
def kt516095b240 : KeyTree := (.fork 1719161 (.fork 1718649 (.fork 1718399 (.fork 1718395 (.fork 1718256 (leaf 104 111 112 69 1754760) (.fork 1718391 (leaf 104 112 119 69 1521800) (leaf 104 112 123 70 1754760))) (.fork 1718397 (leaf 104 112 125 70 1754704) (.fork 1718398 (leaf 104 112 126 70 1754641) (leaf 104 112 127 71 1754760)))) (.fork 1718524 (.fork 1718518 (leaf 104 113 118 72 1754760) (.fork 1718522 (leaf 104 113 122 73 1754760) (leaf 104 113 124 73 1754704))) (.fork 1718526 (leaf 104 113 126 74 1754760) (.fork 1718645 (leaf 104 114 117 72 1754753) (leaf 104 114 121 73 1754753))))) (.fork 1718905 (.fork 1718772 (.fork 1718652 (leaf 104 114 124 73 1754641) (.fork 1718653 (leaf 104 114 125 74 1754753) (leaf 104 115 116 72 1754690))) (.fork 1718776 (leaf 104 115 120 75 1754760) (.fork 1718780 (leaf 104 115 124 76 1754760) (leaf 104 116 121 73 1754690)))) (.fork 1719032 (.fork 1718906 (leaf 104 116 122 73 1754634) (.fork 1718907 (leaf 104 116 123 74 1754690) (leaf 104 117 120 75 1754704))) (.fork 1719034 (leaf 104 117 122 76 1754704) (.fork 1719160 (leaf 104 118 120 75 1754641) (leaf 104 118 121 76 1754641)))))) (.fork 1735288 (.fork 1734778 (.fork 1734258 (.fork 1719288 (leaf 104 119 120 77 1754760) (.fork 1734004 (leaf 105 106 116 78 1754760) (leaf 105 108 114 78 1754704))) (.fork 1734512 (leaf 105 110 112 72 1521800) (.fork 1734774 (leaf 105 112 118 68 1521681) (leaf 105 112 122 73 1521800)))) (.fork 1735028 (.fork 1734780 (leaf 105 112 124 73 1521744) (.fork 1734782 (leaf 105 112 126 74 1521800) (leaf 105 114 116 78 1521681))) (.fork 1735032 (leaf 105 114 120 79 1754760) (.fork 1735036 (leaf 105 114 124 80 1754760) (leaf 105 116 120 79 1754704))))) (.fork 1751161 (.fork 1750641 (.fork 1735290 (leaf 105 116 122 80 1754704) (.fork 1735544 (leaf 105 118 120 81 1754760) (leaf 106 108 113 78 1754641))) (.fork 1750768 (leaf 106 109 112 72 1521793) (.fork 1751157 (leaf 106 112 117 68 1521744) (leaf 106 112 121 73 1521793)))) (.fork 1751284 (.fork 1751164 (leaf 106 112 124 73 1521681) (.fork 1751165 (leaf 106 112 125 74 1521793) (leaf 106 113 116 78 1521744))) (.fork 1751288 (leaf 106 113 120 79 1521800) (.fork 1751292 (leaf 106 113 124 80 1521800) (leaf 106 116 120 79 1754641)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt516095b240_ok : kt516095b240.every (goodLink orbitRows 516095) = true := by decide +kernel
def kt516095b288 : KeyTree := (.fork 1784056 (.fork 1767548 (.fork 1767024 (.fork 1751673 (leaf 106 116 121 80 1754641) (.fork 1751800 (leaf 106 117 120 81 1754753) (leaf 107 108 112 72 1521730))) (.fork 1767540 (leaf 107 112 116 67 1521730) (.fork 1767544 (leaf 107 112 120 75 1521800) (leaf 107 112 124 76 1521800)))) (.fork 1783929 (.fork 1768056 (leaf 107 116 120 81 1521730) (.fork 1783923 (leaf 108 112 115 68 1521800) (leaf 108 112 121 73 1521730))) (.fork 1783931 (.fork 1783930 (leaf 108 112 122 73 1521674) (leaf 108 112 123 74 1521730)) (.fork 1784050 (leaf 108 113 114 78 1521800) (leaf 108 113 120 79 1521744))))) (.fork 1800314 (.fork 1784185 (.fork 1784058 (leaf 108 113 122 80 1521744) (.fork 1784184 (leaf 108 114 120 79 1521681) (leaf 108 114 121 80 1521681))) (.fork 1800306 (.fork 1784312 (leaf 108 115 120 81 1754690) (leaf 109 112 114 67 1521793)) (.fork 1800312 (leaf 109 112 120 75 1521744) (leaf 109 112 122 76 1521744)))) (.fork 1816696 (.fork 1800568 (leaf 109 114 120 81 1521793) (.fork 1816689 (leaf 110 112 113 67 1521800) (leaf 110 112 120 75 1521681))) (.fork 1816824 (.fork 1816697 (leaf 110 112 121 76 1521681) (leaf 110 113 120 81 1521800)) (.fork 1833072 (leaf 111 112 112 66 1521800) (leaf 111 112 120 77 1521800))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt516095b288_ok : kt516095b288.every (goodLink orbitRows 516095) = true := by decide +kernel
def links516095 : KeyTree := (.fork 1455985 (.fork 930681 kt516095b0 (.fork 1211256 kt516095b48 kt516095b96)) (.fork 1718129 (.fork 1619704 kt516095b144 kt516095b192) (.fork 1751672 kt516095b240 kt516095b288)))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem good516095 : (links516095).every (goodLink orbitRows 516095) = true := by
  simp only [links516095,KeyTree.every,kt516095b0_ok,kt516095b48_ok,kt516095b96_ok,kt516095b144_ok,kt516095b192_ok,kt516095b240_ok,kt516095b288_ok,Bool.true_and]
end RamseyShape

namespace RamseyShape
def kt524255b0 : KeyTree := (.fork 422526 (.fork 260728 (.fork 228216 (.fork 227454 (.fork 130172 (leaf 7 120 124 82 1754760) (.fork 195196 (leaf 11 116 124 82 1754312) (leaf 13 112 126 83 1754760))) (.fork 227708 (leaf 13 114 124 84 1754760) (.fork 227962 (leaf 13 116 122 85 1754760) (leaf 13 118 120 85 1754312)))) (.fork 244345 (.fork 243837 (leaf 14 112 125 83 1754753) (.fork 243964 (leaf 14 113 124 84 1754753) (leaf 14 116 121 85 1754753))) (.fork 244472 (leaf 14 117 120 85 1754305) (.fork 260220 (leaf 15 112 124 86 1754760) (leaf 15 116 120 87 1754760))))) (.fork 373885 (.fork 357756 (.fork 325244 (leaf 19 108 124 88 1754760) (.fork 357502 (leaf 21 104 126 89 1754760) (leaf 21 106 124 90 1754760))) (.fork 358010 (leaf 21 108 122 91 1754760) (.fork 358264 (leaf 21 110 120 92 1754760) (leaf 22 104 125 89 1754753)))) (.fork 374520 (.fork 374012 (leaf 22 105 124 90 1754753) (.fork 374393 (leaf 22 108 121 91 1754753) (leaf 22 109 120 92 1754753))) (.fork 390268 (leaf 23 104 124 93 1754760) (.fork 390776 (leaf 23 108 120 94 1754760) (leaf 25 100 126 89 1754312)))))) (.fork 471548 (.fork 439925 (.fork 423796 (.fork 422780 (leaf 25 102 124 90 1754312) (.fork 423542 (leaf 25 108 118 91 1754312) (leaf 25 110 116 92 1754312))) (.fork 438909 (leaf 26 100 125 89 1754305) (.fork 439036 (leaf 26 101 124 90 1754305) (leaf 26 108 117 91 1754305)))) (.fork 456308 (.fork 440052 (leaf 26 109 116 92 1754305) (.fork 455292 (leaf 27 100 124 93 1754312) (leaf 27 108 116 94 1754312))) (.fork 471294 (leaf 28 97 126 95 1754760) (.fork 471421 (leaf 28 98 125 95 1754753) (leaf 28 99 124 96 1754760))))) (.fork 472310 (.fork 471929 (.fork 471675 (leaf 28 100 123 97 1754760) (.fork 471802 (leaf 28 101 122 98 1754760) (leaf 28 102 121 98 1754753))) (.fork 472056 (leaf 28 103 120 99 1754760) (.fork 472183 (leaf 28 104 119 97 1754312) (leaf 28 105 118 98 1754312)))) (.fork 472691 (.fork 472437 (leaf 28 106 117 98 1754305) (.fork 472564 (leaf 28 107 116 99 1754312) (leaf 28 108 115 100 1754760))) (.fork 472818 (leaf 28 109 114 101 1754760) (.fork 472945 (leaf 28 110 113 101 1754753) (leaf 28 111 112 102 1754760)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b0_ok : kt524255b0.every (goodLink orbitRows 524255) = true := by decide +kernel
def kt524255b48 : KeyTree := (.fork 634108 (.fork 505076 (.fork 489074 (.fork 488312 (.fork 487804 (leaf 29 98 124 103 1754760) (.fork 488058 (leaf 29 100 122 104 1754760) (leaf 29 102 120 105 1754760))) (.fork 488566 (leaf 29 104 118 104 1754312) (.fork 488820 (leaf 29 106 116 105 1754312) (leaf 29 108 114 106 1754760)))) (.fork 504441 (.fork 489328 (leaf 29 110 112 107 1754760) (.fork 504060 (leaf 30 97 124 103 1754753) (leaf 30 100 121 104 1754753))) (.fork 504568 (leaf 30 101 120 105 1754753) (.fork 504949 (leaf 30 104 117 104 1754305) (leaf 30 105 116 105 1754305))))) (.fork 585340 (.fork 520824 (.fork 505457 (leaf 30 108 113 106 1754753) (.fork 505584 (leaf 30 109 112 107 1754753) (leaf 31 100 120 108 1754760))) (.fork 521332 (leaf 31 104 116 108 1754312) (.fork 521840 (leaf 31 108 112 109 1754760) (leaf 35 92 124 88 1726088)))) (.fork 618106 (.fork 617598 (leaf 37 88 126 89 1726088) (.fork 617852 (leaf 37 90 124 90 1726088) (leaf 37 92 122 91 1726088))) (.fork 618360 (leaf 37 94 120 92 1726088) (.fork 633981 (leaf 38 88 125 89 1726081) (leaf 38 89 124 90 1726081)))))) (.fork 700148 (.fork 682876 (.fork 650364 (.fork 634489 (leaf 38 92 121 91 1726081) (.fork 634616 (leaf 38 93 120 92 1726081) (leaf 39 88 124 93 1726088))) (.fork 650872 (leaf 39 92 120 94 1726088) (.fork 682622 (leaf 41 84 126 89 1725640) (leaf 41 86 124 90 1725640)))) (.fork 699005 (.fork 683638 (leaf 41 92 118 91 1725640) (.fork 683892 (leaf 41 94 116 92 1725640) (leaf 42 84 125 89 1725633))) (.fork 699132 (leaf 42 85 124 90 1725633) (.fork 700021 (leaf 42 92 117 91 1725633) (leaf 42 93 116 92 1725633))))) (.fork 731771 (.fork 731390 (.fork 715388 (leaf 43 84 124 93 1725640) (.fork 716404 (leaf 43 92 116 94 1725640) (leaf 44 81 126 95 1726088))) (.fork 731517 (leaf 44 82 125 95 1726081) (.fork 731644 (leaf 44 83 124 96 1726088) (leaf 44 84 123 97 1726088)))) (.fork 732152 (.fork 731898 (leaf 44 85 122 98 1726088) (.fork 732025 (leaf 44 86 121 98 1726081) (leaf 44 87 120 99 1726088))) (.fork 732279 (leaf 44 88 119 97 1725640) (.fork 732406 (leaf 44 89 118 98 1725640) (leaf 44 90 117 98 1725633)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b48_ok : kt524255b48.every (goodLink orbitRows 524255) = true := by decide +kernel
def kt524255b96 : KeyTree := (.fork 812924 (.fork 749424 (.fork 747900 (.fork 732914 (.fork 732660 (leaf 44 91 116 99 1725640) (.fork 732787 (leaf 44 92 115 100 1726088) (leaf 44 93 114 101 1726088))) (.fork 733041 (leaf 44 94 113 101 1726081) (.fork 733168 (leaf 44 95 112 102 1726088) (leaf 45 82 124 103 1726088)))) (.fork 748662 (.fork 748154 (leaf 45 84 122 104 1726088) (.fork 748408 (leaf 45 86 120 105 1726088) (leaf 45 88 118 104 1725640))) (.fork 748916 (leaf 45 90 116 105 1725640) (.fork 749170 (leaf 45 92 114 106 1726088) (leaf 45 94 112 107 1726088))))) (.fork 765553 (.fork 764664 (.fork 764156 (leaf 46 81 124 103 1726081) (.fork 764537 (leaf 46 84 121 104 1726081) (leaf 46 85 120 105 1726081))) (.fork 765045 (leaf 46 88 117 104 1725633) (.fork 765172 (leaf 46 89 116 105 1725633) (leaf 46 92 113 106 1726081)))) (.fork 781428 (.fork 765680 (leaf 46 93 112 107 1726081) (.fork 780920 (leaf 47 84 120 108 1726088) (leaf 47 88 116 108 1725640))) (.fork 781936 (leaf 47 92 112 109 1726088) (.fork 812670 (leaf 49 76 126 110 1754760) (leaf 49 78 124 111 1754760)))))) (.fork 861819 (.fork 831212 (.fork 829053 (.fork 814702 (leaf 49 92 110 112 1754760) (.fork 814956 (leaf 49 94 108 112 1726088) (leaf 50 76 125 110 1754753))) (.fork 829180 (leaf 50 77 124 111 1754753) (.fork 831085 (leaf 50 92 109 112 1754753) (leaf 50 93 108 112 1726081)))) (.fork 861438 (.fork 845436 (leaf 51 76 124 113 1754760) (.fork 847468 (leaf 51 92 108 114 1754760) (leaf 52 73 126 115 1754760))) (.fork 861565 (leaf 52 74 125 115 1754753) (.fork 861692 (leaf 52 75 124 116 1754760) (leaf 52 76 123 117 1754760))))) (.fork 863597 (.fork 862200 (.fork 861946 (leaf 52 77 122 118 1754760) (.fork 862073 (leaf 52 78 121 118 1754753) (leaf 52 79 120 119 1754760))) (.fork 863343 (leaf 52 88 111 120 1754760) (.fork 863470 (leaf 52 89 110 121 1754760) (leaf 52 90 109 121 1754753)))) (.fork 863978 (.fork 863724 (leaf 52 91 108 122 1754760) (.fork 863851 (leaf 52 92 107 122 1726088) (leaf 52 93 106 121 1726081))) (.fork 864105 (leaf 52 94 105 121 1726088) (.fork 864232 (leaf 52 95 104 120 1726088) (leaf 53 74 124 123 1754760)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b96_ok : kt524255b96.every (goodLink orbitRows 524255) = true := by decide +kernel
def kt524255b144 : KeyTree := (.fork 928367 (.fork 896617 (.fork 880488 (.fork 879726 (.fork 878202 (leaf 53 76 122 124 1754760) (.fork 878456 (leaf 53 78 120 125 1754760) (leaf 53 88 110 126 1754760))) (.fork 879980 (leaf 53 90 108 127 1754760) (.fork 880234 (leaf 53 92 106 127 1726088) (leaf 53 94 104 126 1726088)))) (.fork 894712 (.fork 894204 (leaf 54 73 124 123 1754753) (.fork 894585 (leaf 54 76 121 124 1754753) (leaf 54 77 120 125 1754753))) (.fork 896109 (leaf 54 88 109 126 1754753) (.fork 896236 (leaf 54 89 108 127 1754753) (leaf 54 92 105 127 1726081))))) (.fork 926589 (.fork 912492 (.fork 896744 (leaf 54 93 104 126 1726081) (.fork 910968 (leaf 55 76 120 128 1754760) (leaf 55 88 108 129 1754760))) (.fork 913000 (leaf 55 92 104 129 1726088) (.fork 926462 (leaf 56 69 126 115 1754312) (leaf 56 70 125 115 1754305)))) (.fork 927478 (.fork 926716 (leaf 56 71 124 116 1754312) (.fork 927351 (leaf 56 76 119 117 1754312) (leaf 56 77 118 118 1754312))) (.fork 927605 (leaf 56 78 117 118 1754305) (.fork 927732 (leaf 56 79 116 119 1754312) (leaf 56 84 111 120 1754312)))))) (.fork 945004 (.fork 929637 (.fork 928748 (.fork 928494 (leaf 56 85 110 121 1754312) (.fork 928621 (leaf 56 86 109 121 1754305) (leaf 56 87 108 122 1754312))) (.fork 929383 (leaf 56 92 103 122 1725640) (.fork 929510 (leaf 56 93 102 121 1725633) (leaf 56 94 101 121 1725640)))) (.fork 943734 (.fork 929764 (leaf 56 95 100 120 1725640) (.fork 942972 (leaf 57 70 124 123 1754312) (leaf 57 76 118 124 1754312))) (.fork 943988 (leaf 57 78 116 125 1754312) (.fork 944750 (leaf 57 84 110 126 1754312) (leaf 57 86 108 127 1754312))))) (.fork 961133 (.fork 959228 (.fork 945766 (leaf 57 92 102 127 1725640) (.fork 946020 (leaf 57 94 100 126 1725640) (leaf 58 69 124 123 1754305))) (.fork 960117 (leaf 58 76 117 124 1754305) (.fork 960244 (leaf 58 77 116 125 1754305) (leaf 58 84 109 126 1754305)))) (.fork 962276 (.fork 961260 (leaf 58 85 108 127 1754305) (.fork 962149 (leaf 58 92 101 127 1725633) (leaf 58 93 100 126 1725633))) (.fork 976500 (leaf 59 76 116 128 1754312) (.fork 977516 (leaf 59 84 108 129 1754312) (leaf 59 92 100 129 1725640)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b144_ok : kt524255b144.every (goodLink orbitRows 524255) = true := by decide +kernel
def kt524255b192 : KeyTree := (.fork 995042 (.fork 993518 (.fork 992629 (.fork 992121 (.fork 991740 (leaf 60 67 124 130 1754760) (.fork 991994 (leaf 60 69 122 131 1754760) (leaf 60 70 121 131 1754753))) (.fork 992248 (leaf 60 71 120 132 1754760) (.fork 992502 (leaf 60 73 118 131 1754312) (leaf 60 74 117 131 1754305)))) (.fork 993010 (.fork 992756 (leaf 60 75 116 132 1754312) (.fork 992883 (leaf 60 76 115 133 1754760) (leaf 60 77 114 134 1754760))) (.fork 993137 (leaf 60 78 113 134 1754753) (.fork 993264 (leaf 60 79 112 135 1754760) (leaf 60 81 110 136 1754760))))) (.fork 994280 (.fork 993899 (.fork 993645 (leaf 60 82 109 136 1754753) (.fork 993772 (leaf 60 83 108 137 1754760) (leaf 60 84 107 138 1754760))) (.fork 994026 (leaf 60 85 106 139 1754760) (.fork 994153 (leaf 60 86 105 139 1725640) (leaf 60 87 104 138 1725640)))) (.fork 994661 (.fork 994407 (leaf 60 88 103 138 1754312) (.fork 994534 (leaf 60 89 102 139 1754312) (leaf 60 90 101 139 1726088))) (.fork 994788 (leaf 60 91 100 138 1726088) (.fork 994915 (leaf 60 92 99 137 1726088) (leaf 60 93 98 136 1726081)))))) (.fork 1024760 (.fork 1010028 (.fork 1009012 (.fork 995169 (leaf 60 94 97 136 1726088) (.fork 1008504 (leaf 61 70 120 140 1754760) (leaf 61 74 116 140 1754312))) (.fork 1009266 (leaf 61 76 114 141 1754760) (.fork 1009520 (leaf 61 78 112 142 1754760) (leaf 61 82 108 143 1754760)))) (.fork 1010790 (.fork 1010282 (leaf 61 84 106 144 1754760) (.fork 1010536 (leaf 61 86 104 144 1725640) (leaf 61 88 102 144 1754312))) (.fork 1011044 (leaf 61 90 100 144 1726088) (.fork 1011298 (leaf 61 92 98 143 1726088) (leaf 62 69 120 140 1754753))))) (.fork 1026792 (.fork 1025776 (.fork 1025268 (leaf 62 73 116 140 1754305) (.fork 1025649 (leaf 62 76 113 141 1754753) (leaf 62 77 112 142 1754753))) (.fork 1026284 (leaf 62 81 108 143 1754753) (.fork 1026665 (leaf 62 84 105 144 1754753) (leaf 62 85 104 144 1725633)))) (.fork 1027681 (.fork 1027173 (leaf 62 88 101 144 1754305) (.fork 1027300 (leaf 62 89 100 144 1726081) (leaf 62 92 97 143 1726081))) (.fork 1042032 (leaf 63 76 112 145 1754760) (.fork 1043048 (leaf 63 84 104 146 1754760) (leaf 63 88 100 146 1726088)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b192_ok : kt524255b192.every (goodLink orbitRows 524255) = true := by decide +kernel
def kt524255b240 : KeyTree := (.fork 1158777 (.fork 1144442 (.fork 1141886 (.fork 1112700 (.fork 1109628 (leaf 67 92 124 147 1754760) (.fork 1111676 (leaf 67 108 124 147 1726088) (leaf 67 116 124 148 1754760))) (.fork 1113212 (leaf 67 120 124 148 1754312) (.fork 1113724 (leaf 67 124 124 149 1754760) (leaf 69 88 126 150 1754760)))) (.fork 1142648 (.fork 1142140 (leaf 69 90 124 151 1754760) (.fork 1142394 (leaf 69 92 122 152 1754760) (leaf 69 94 120 153 1754760))) (.fork 1143934 (leaf 69 104 126 150 1726088) (.fork 1144188 (leaf 69 106 124 151 1726088) (leaf 69 108 122 152 1726088))))) (.fork 1145978 (.fork 1145212 (.fork 1144696 (leaf 69 110 120 153 1726088) (.fork 1144958 (leaf 69 112 126 154 1754760) (leaf 69 114 124 155 1754760))) (.fork 1145466 (leaf 69 116 122 156 1754760) (.fork 1145720 (leaf 69 118 120 157 1754760) (leaf 69 120 122 158 1754760)))) (.fork 1146236 (.fork 1145980 (leaf 69 120 124 159 1754760) (.fork 1145982 (leaf 69 120 126 160 1754760) (leaf 69 122 124 161 1754760))) (.fork 1158269 (leaf 70 88 125 150 1754753) (.fork 1158396 (leaf 70 89 124 151 1754753) (leaf 70 92 121 152 1754753)))))) (.fork 1162365 (.fork 1161341 (.fork 1160444 (.fork 1158904 (leaf 70 93 120 153 1754753) (.fork 1160317 (leaf 70 104 125 150 1726081) (leaf 70 105 124 151 1726081))) (.fork 1160825 (leaf 70 108 121 152 1726081) (.fork 1160952 (leaf 70 109 120 153 1726081) (leaf 70 112 125 154 1754753)))) (.fork 1161976 (.fork 1161468 (leaf 70 113 124 155 1754753) (.fork 1161849 (leaf 70 116 121 156 1754753) (leaf 70 117 120 157 1754753))) (.fork 1162361 (leaf 70 120 121 158 1754753) (.fork 1162364 (leaf 70 120 124 159 1754753) (leaf 70 120 125 160 1754753))))) (.fork 1177724 (.fork 1175160 (.fork 1162492 (leaf 70 121 124 161 1754753) (.fork 1174652 (leaf 71 88 124 162 1754760) (leaf 71 92 120 163 1754760))) (.fork 1176700 (leaf 71 104 124 162 1726088) (.fork 1177208 (leaf 71 108 120 163 1726088) (leaf 71 112 124 164 1754760)))) (.fork 1178748 (.fork 1178232 (leaf 71 116 120 165 1754760) (.fork 1178744 (leaf 71 120 120 166 1754760) (leaf 71 120 124 167 1754760))) (.fork 1206910 (leaf 73 84 126 150 1754312) (.fork 1207164 (leaf 73 86 124 151 1754312) (leaf 73 92 118 152 1754312)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b240_ok : kt524255b240.every (goodLink orbitRows 524255) = true := by decide +kernel
def kt524255b288 : KeyTree := (.fork 1227381 (.fork 1211256 (.fork 1210494 (.fork 1209212 (.fork 1208180 (leaf 73 94 116 153 1754312) (.fork 1208958 (leaf 73 100 126 150 1725640) (leaf 73 102 124 151 1725640))) (.fork 1209974 (leaf 73 108 118 152 1725640) (.fork 1210228 (leaf 73 110 116 153 1725640) (leaf 73 112 126 154 1754312)))) (.fork 1211002 (.fork 1210748 (leaf 73 114 124 155 1754312) (.fork 1210998 (leaf 73 116 118 158 1754312) (leaf 73 116 122 157 1754312))) (.fork 1211004 (leaf 73 116 124 159 1754312) (.fork 1211006 (leaf 73 116 126 160 1754312) (leaf 73 118 120 156 1754312))))) (.fork 1225341 (.fork 1223420 (.fork 1211260 (leaf 73 118 124 161 1754312) (.fork 1223293 (leaf 74 84 125 150 1754305) (leaf 74 85 124 151 1754305))) (.fork 1224309 (leaf 74 92 117 152 1754305) (.fork 1224436 (leaf 74 93 116 153 1754305) (leaf 74 100 125 150 1725633)))) (.fork 1226484 (.fork 1225468 (leaf 74 101 124 151 1725633) (.fork 1226357 (leaf 74 108 117 152 1725633) (leaf 74 109 116 153 1725633))) (.fork 1226877 (leaf 74 112 125 154 1754305) (.fork 1227004 (leaf 74 113 124 155 1754305) (leaf 74 116 117 158 1754305)))))) (.fork 1243768 (.fork 1239676 (.fork 1227389 (.fork 1227385 (leaf 74 116 121 157 1754305) (.fork 1227388 (leaf 74 116 124 159 1754305) (leaf 74 116 125 160 1754305))) (.fork 1227512 (leaf 74 117 120 156 1754305) (.fork 1227516 (leaf 74 117 124 161 1754305) (leaf 75 84 124 162 1754312)))) (.fork 1242740 (.fork 1240692 (leaf 75 92 116 163 1754312) (.fork 1241724 (leaf 75 100 124 162 1725640) (leaf 75 108 116 163 1725640))) (.fork 1243260 (leaf 75 112 124 164 1754312) (.fork 1243764 (leaf 75 116 116 166 1754312) (leaf 75 116 120 165 1754312))))) (.fork 1256186 (.fork 1255805 (.fork 1243772 (leaf 75 116 124 167 1754312) (.fork 1255678 (leaf 76 81 126 168 1754760) (leaf 76 82 125 168 1754753))) (.fork 1255932 (leaf 76 83 124 169 1754760) (.fork 1256059 (leaf 76 84 123 170 1754760) (leaf 76 85 122 171 1754760)))) (.fork 1256567 (.fork 1256313 (leaf 76 86 121 171 1754753) (.fork 1256440 (leaf 76 87 120 172 1754760) (leaf 76 88 119 170 1754312))) (.fork 1256694 (leaf 76 89 118 171 1754312) (.fork 1256821 (leaf 76 90 117 171 1754305) (leaf 76 91 116 172 1754312)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b288_ok : kt524255b288.every (goodLink orbitRows 524255) = true := by decide +kernel
def kt524255b336 : KeyTree := (.fork 1259647 (.fork 1258615 (.fork 1257853 (.fork 1257329 (.fork 1257075 (leaf 76 92 115 173 1754760) (.fork 1257202 (leaf 76 93 114 174 1754760) (leaf 76 94 113 174 1754753))) (.fork 1257456 (leaf 76 95 112 175 1754760) (.fork 1257726 (leaf 76 97 126 168 1726088) (leaf 76 98 125 168 1726081)))) (.fork 1258234 (.fork 1257980 (leaf 76 99 124 169 1726088) (.fork 1258107 (leaf 76 100 123 170 1726088) (leaf 76 101 122 171 1726088))) (.fork 1258361 (leaf 76 102 121 171 1726081) (.fork 1258488 (leaf 76 103 120 172 1726088) (leaf 76 104 119 170 1725640))))) (.fork 1259377 (.fork 1258996 (.fork 1258742 (leaf 76 105 118 171 1725640) (.fork 1258869 (leaf 76 106 117 171 1725633) (leaf 76 107 116 172 1725640))) (.fork 1259123 (leaf 76 108 115 173 1726088) (.fork 1259250 (leaf 76 109 114 174 1726088) (leaf 76 110 113 174 1726081)))) (.fork 1259643 (.fork 1259504 (leaf 76 111 112 175 1726088) (.fork 1259639 (leaf 76 112 119 176 1754760) (leaf 76 112 123 176 1754312))) (.fork 1259645 (leaf 76 112 125 177 1754760) (.fork 1259646 (leaf 76 112 126 177 1754753) (leaf 76 112 127 178 1754760)))))) (.fork 1260153 (.fork 1259897 (.fork 1259772 (.fork 1259766 (leaf 76 113 118 179 1754760) (.fork 1259770 (leaf 76 113 122 179 1754312) (leaf 76 113 124 180 1754760))) (.fork 1259774 (leaf 76 113 126 181 1754760) (.fork 1259893 (leaf 76 114 117 179 1754753) (leaf 76 114 121 179 1754305)))) (.fork 1260020 (.fork 1259900 (leaf 76 114 124 180 1754753) (.fork 1259901 (leaf 76 114 125 181 1754753) (leaf 76 115 116 182 1754760))) (.fork 1260024 (leaf 76 115 120 182 1754312) (.fork 1260028 (leaf 76 115 124 183 1754760) (leaf 76 116 121 184 1754760))))) (.fork 1260409 (.fork 1260280 (.fork 1260154 (leaf 76 116 122 184 1754753) (.fork 1260155 (leaf 76 116 123 185 1754760) (leaf 76 117 120 184 1754312))) (.fork 1260282 (leaf 76 117 122 186 1754760) (.fork 1260408 (leaf 76 118 120 184 1754305) (leaf 76 118 121 186 1754312)))) (.fork 1272442 (.fork 1260536 (leaf 76 119 120 185 1754312) (.fork 1272188 (leaf 77 82 124 187 1754760) (leaf 77 84 122 188 1754760))) (.fork 1272696 (leaf 77 86 120 189 1754760) (.fork 1272950 (leaf 77 88 118 188 1754312) (leaf 77 90 116 189 1754312)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b336_ok : kt524255b336.every (goodLink orbitRows 524255) = true := by decide +kernel
def kt524255b384 : KeyTree := (.fork 1289460 (.fork 1276028 (.fork 1274998 (.fork 1274236 (.fork 1273458 (leaf 77 92 114 190 1754760) (.fork 1273712 (leaf 77 94 112 191 1754760) (leaf 77 98 124 187 1726088))) (.fork 1274490 (leaf 77 100 122 188 1726088) (.fork 1274744 (leaf 77 102 120 189 1726088) (leaf 77 104 118 188 1725640)))) (.fork 1275760 (.fork 1275252 (leaf 77 106 116 189 1725640) (.fork 1275506 (leaf 77 108 114 190 1726088) (leaf 77 110 112 191 1726088))) (.fork 1276022 (leaf 77 112 118 192 1754760) (.fork 1276026 (leaf 77 112 122 192 1754312) (leaf 77 112 124 193 1754760))))) (.fork 1276538 (.fork 1276280 (.fork 1276030 (leaf 77 112 126 194 1754760) (.fork 1276276 (leaf 77 114 116 195 1754760) (leaf 77 114 120 195 1754312))) (.fork 1276284 (leaf 77 114 124 196 1754760) (.fork 1276536 (leaf 77 116 120 197 1754760) (leaf 77 116 122 198 1754760)))) (.fork 1288825 (.fork 1276792 (leaf 77 118 120 198 1754312) (.fork 1288444 (leaf 78 81 124 187 1754753) (leaf 78 84 121 188 1754753))) (.fork 1288952 (leaf 78 85 120 189 1754753) (.fork 1289333 (leaf 78 88 117 188 1754305) (leaf 78 89 116 189 1754305)))))) (.fork 1292412 (.fork 1291381 (.fork 1290492 (.fork 1289841 (leaf 78 92 113 190 1754753) (.fork 1289968 (leaf 78 93 112 191 1754753) (leaf 78 97 124 187 1726081))) (.fork 1290873 (leaf 78 100 121 188 1726081) (.fork 1291000 (leaf 78 101 120 189 1726081) (leaf 78 104 117 188 1725633)))) (.fork 1292016 (.fork 1291508 (leaf 78 105 116 189 1725633) (.fork 1291889 (leaf 78 108 113 190 1726081) (leaf 78 109 112 191 1726081))) (.fork 1292405 (leaf 78 112 117 192 1754753) (.fork 1292409 (leaf 78 112 121 192 1754305) (leaf 78 112 124 193 1754753))))) (.fork 1292921 (.fork 1292536 (.fork 1292413 (leaf 78 112 125 194 1754753) (.fork 1292532 (leaf 78 113 116 195 1754753) (leaf 78 113 120 195 1754305))) (.fork 1292540 (leaf 78 113 124 196 1754753) (.fork 1292920 (leaf 78 116 120 197 1754753) (leaf 78 116 121 198 1754753)))) (.fork 1305716 (.fork 1293048 (leaf 78 117 120 198 1754305) (.fork 1305208 (leaf 79 84 120 199 1754760) (leaf 79 88 116 199 1754312))) (.fork 1306224 (leaf 79 92 112 200 1754760) (.fork 1307256 (leaf 79 100 120 199 1726088) (leaf 79 104 116 199 1725640)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b384_ok : kt524255b384.every (goodLink orbitRows 524255) = true := by decide +kernel
def kt524255b432 : KeyTree := (.fork 1356925 (.fork 1341038 (.fork 1338990 (.fork 1308792 (.fork 1308272 (leaf 79 108 112 200 1726088) (.fork 1308788 (leaf 79 112 116 201 1754760) (leaf 79 112 120 201 1754312))) (.fork 1308796 (leaf 79 112 124 202 1754760) (.fork 1309304 (leaf 79 116 120 203 1754760) (leaf 81 92 110 204 1754760)))) (.fork 1340284 (.fork 1339244 (leaf 81 94 108 205 1754760) (.fork 1340030 (leaf 81 100 126 206 1754760) (leaf 81 102 124 207 1754760))) (.fork 1340542 (leaf 81 104 126 206 1754312) (.fork 1340796 (leaf 81 106 124 207 1754312) (leaf 81 108 110 208 1754760))))) (.fork 1341304 (.fork 1341052 (.fork 1341046 (leaf 81 108 118 209 1754760) (.fork 1341050 (leaf 81 108 122 209 1754312) (leaf 81 108 124 210 1754760))) (.fork 1341054 (leaf 81 108 126 211 1754760) (.fork 1341300 (leaf 81 110 116 212 1754760) (leaf 81 110 120 212 1754312)))) (.fork 1355500 (.fork 1341308 (leaf 81 110 124 213 1754760) (.fork 1355373 (leaf 82 92 109 204 1754753) (leaf 82 93 108 205 1754753))) (.fork 1356413 (leaf 82 100 125 206 1754753) (.fork 1356540 (leaf 82 101 124 207 1754753) (leaf 82 104 125 206 1754305)))))) (.fork 1373308 (.fork 1357437 (.fork 1357429 (.fork 1357052 (leaf 82 105 124 207 1754305) (.fork 1357421 (leaf 82 108 109 208 1754753) (leaf 82 108 117 209 1754753))) (.fork 1357433 (leaf 82 108 121 209 1754305) (.fork 1357436 (leaf 82 108 124 210 1754753) (leaf 82 108 125 211 1754753)))) (.fork 1357564 (.fork 1357556 (leaf 82 109 116 212 1754753) (.fork 1357560 (leaf 82 109 120 212 1754305) (leaf 82 109 124 213 1754753))) (.fork 1371756 (leaf 83 92 108 214 1754760) (.fork 1372796 (leaf 83 100 124 215 1754760) (leaf 83 104 124 215 1754312))))) (.fork 1387758 (.fork 1373816 (.fork 1373804 (leaf 83 108 108 216 1754760) (.fork 1373812 (leaf 83 108 116 217 1754760) (leaf 83 108 120 217 1754312))) (.fork 1373820 (leaf 83 108 124 218 1754760) (.fork 1387631 (leaf 84 88 111 219 1754760) (leaf 84 89 110 220 1754760)))) (.fork 1388139 (.fork 1387885 (leaf 84 90 109 220 1754753) (.fork 1388012 (leaf 84 91 108 221 1754760) (leaf 84 92 107 222 1754760))) (.fork 1388266 (leaf 84 93 106 223 1754760) (.fork 1388393 (leaf 84 94 105 223 1754753) (leaf 84 95 104 224 1754760)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b432_ok : kt524255b432.every (goodLink orbitRows 524255) = true := by decide +kernel
def kt524255b480 : KeyTree := (.fork 1390060 (.fork 1389694 (.fork 1389433 (.fork 1389052 (.fork 1388798 (leaf 84 97 126 206 1726088) (.fork 1388925 (leaf 84 98 125 206 1726081) (leaf 84 99 124 215 1726088))) (.fork 1389179 (leaf 84 100 123 225 1754760) (.fork 1389306 (leaf 84 101 122 226 1754760) (leaf 84 102 121 226 1754753)))) (.fork 1389687 (.fork 1389560 (leaf 84 103 120 227 1754760) (.fork 1389679 (leaf 84 104 111 224 1725640) (leaf 84 104 119 228 1754760))) (.fork 1389691 (leaf 84 104 123 228 1725640) (.fork 1389693 (leaf 84 104 125 229 1754760) (leaf 84 104 126 229 1754753))))) (.fork 1389822 (.fork 1389814 (.fork 1389695 (leaf 84 104 127 230 1754760) (.fork 1389806 (leaf 84 105 110 231 1754760) (leaf 84 105 118 232 1754760))) (.fork 1389818 (leaf 84 105 122 233 1754760) (.fork 1389820 (leaf 84 105 124 234 1754760) (leaf 84 105 126 235 1754760)))) (.fork 1389945 (.fork 1389933 (leaf 84 106 109 231 1754753) (.fork 1389941 (leaf 84 106 117 232 1754753) (leaf 84 106 121 233 1754753))) (.fork 1389948 (leaf 84 106 124 234 1754753) (.fork 1389949 (leaf 84 106 125 235 1754753) (leaf 84 107 108 236 1754760)))))) (.fork 1390456 (.fork 1390202 (.fork 1390076 (.fork 1390068 (leaf 84 107 116 237 1754760) (.fork 1390072 (leaf 84 107 120 238 1754760) (leaf 84 107 124 239 1754760))) (.fork 1390195 (leaf 84 108 115 240 1754760) (.fork 1390201 (leaf 84 108 121 241 1754760) (leaf 84 108 122 241 1754753)))) (.fork 1390328 (.fork 1390203 (leaf 84 108 123 242 1754760) (.fork 1390322 (leaf 84 109 114 243 1754760) (leaf 84 109 120 244 1754760))) (.fork 1390330 (leaf 84 109 122 245 1754760) (.fork 1390449 (leaf 84 110 113 243 1754753) (leaf 84 110 120 244 1754753))))) (.fork 1404522 (.fork 1390584 (.fork 1390457 (leaf 84 110 121 245 1754753) (.fork 1390576 (leaf 84 111 112 246 1754760) (leaf 84 111 120 247 1754760))) (.fork 1404014 (leaf 85 88 110 220 1754312) (.fork 1404268 (leaf 85 90 108 248 1754760) (leaf 85 92 106 249 1754760)))) (.fork 1405562 (.fork 1404776 (leaf 85 94 104 231 1725640) (.fork 1405308 (leaf 85 98 124 207 1726081) (leaf 85 100 122 226 1726088))) (.fork 1405816 (leaf 85 102 120 250 1754760) (.fork 1406062 (leaf 85 104 110 223 1725633) (leaf 85 104 118 233 1725640)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b480_ok : kt524255b480.every (goodLink orbitRows 524255) = true := by decide +kernel
def kt524255b528 : KeyTree := (.fork 1422461 (.fork 1406840 (.fork 1406328 (.fork 1406078 (.fork 1406074 (leaf 85 104 122 232 1725640) (.fork 1406076 (leaf 85 104 124 234 1725640) (leaf 85 104 126 235 1725640))) (.fork 1406316 (leaf 85 106 108 249 1725633) (.fork 1406324 (leaf 85 106 116 251 1754760) (leaf 85 106 120 251 1725633)))) (.fork 1406584 (.fork 1406332 (leaf 85 106 124 252 1754760) (.fork 1406578 (leaf 85 108 114 253 1754760) (leaf 85 108 120 254 1754760))) (.fork 1406586 (leaf 85 108 122 255 1754760) (.fork 1406832 (leaf 85 110 112 256 1754760) (leaf 85 110 120 257 1754760))))) (.fork 1421945 (.fork 1420905 (.fork 1420397 (leaf 86 88 109 220 1754305) (.fork 1420524 (leaf 86 89 108 248 1754312) (leaf 86 92 105 249 1754753))) (.fork 1421032 (leaf 86 93 104 231 1725633) (.fork 1421564 (leaf 86 97 124 207 1726088) (leaf 86 100 121 226 1726081)))) (.fork 1422453 (.fork 1422072 (leaf 86 101 120 250 1726088) (.fork 1422445 (leaf 86 104 109 223 1725640) (leaf 86 104 117 233 1725633))) (.fork 1422457 (leaf 86 104 121 232 1725633) (.fork 1422460 (leaf 86 104 124 234 1725633) (leaf 86 104 125 235 1725633)))))) (.fork 1438328 (.fork 1422968 (.fork 1422584 (.fork 1422572 (leaf 86 105 108 249 1725640) (.fork 1422580 (leaf 86 105 116 251 1754753) (leaf 86 105 120 251 1725640))) (.fork 1422588 (leaf 86 105 124 252 1725640) (.fork 1422961 (leaf 86 108 113 253 1754753) (leaf 86 108 120 254 1754753)))) (.fork 1423096 (.fork 1422969 (leaf 86 108 121 255 1754753) (.fork 1423088 (leaf 86 109 112 256 1754753) (leaf 86 109 120 257 1754753))) (.fork 1436780 (leaf 87 88 108 221 1754312) (.fork 1437288 (leaf 87 92 104 236 1725640) (leaf 87 100 120 227 1726088))))) (.fork 1439352 (.fork 1438840 (.fork 1438828 (leaf 87 104 108 222 1725640) (.fork 1438836 (leaf 87 104 116 238 1725640) (leaf 87 104 120 237 1725640))) (.fork 1438844 (leaf 87 104 124 239 1725640) (.fork 1439344 (leaf 87 108 112 258 1754760) (leaf 87 108 120 259 1754760)))) (.fork 1453925 (.fork 1453671 (leaf 88 92 103 222 1754312) (.fork 1453798 (leaf 88 93 102 223 1754312) (leaf 88 94 101 223 1754305))) (.fork 1454052 (leaf 88 95 100 224 1754312) (.fork 1454334 (leaf 88 97 126 206 1725640) (leaf 88 98 125 206 1725633)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b528_ok : kt524255b528.every (goodLink orbitRows 524255) = true := by decide +kernel
def kt524255b576 : KeyTree := (.fork 1455477 (.fork 1454846 (.fork 1454718 (.fork 1454711 (.fork 1454588 (leaf 88 99 124 215 1725640) (.fork 1454703 (leaf 88 100 111 224 1726088) (leaf 88 100 119 228 1726088))) (.fork 1454715 (leaf 88 100 123 228 1754312) (.fork 1454717 (leaf 88 100 125 229 1726088) (leaf 88 100 126 229 1726081)))) (.fork 1454838 (.fork 1454719 (leaf 88 100 127 230 1726088) (.fork 1454830 (leaf 88 101 110 231 1754312) (leaf 88 101 118 233 1754312))) (.fork 1454842 (leaf 88 101 122 232 1754312) (.fork 1454844 (leaf 88 101 124 234 1754312) (leaf 88 101 126 235 1754312))))) (.fork 1455084 (.fork 1454969 (.fork 1454957 (leaf 88 102 109 231 1754305) (.fork 1454965 (leaf 88 102 117 233 1754305) (leaf 88 102 121 232 1754305))) (.fork 1454972 (leaf 88 102 124 234 1754305) (.fork 1454973 (leaf 88 102 125 235 1754305) (leaf 88 103 108 236 1754312)))) (.fork 1455100 (.fork 1455092 (leaf 88 103 116 238 1754312) (.fork 1455096 (leaf 88 103 120 237 1754312) (leaf 88 103 124 239 1754312))) (.fork 1455223 (leaf 88 104 119 225 1754312) (.fork 1455350 (leaf 88 105 118 226 1754312) (leaf 88 106 117 226 1754305)))))) (.fork 1456112 (.fork 1455858 (.fork 1455733 (.fork 1455604 (leaf 88 107 116 227 1754312) (.fork 1455731 (leaf 88 108 115 240 1754312) (leaf 88 108 117 241 1754312))) (.fork 1455734 (leaf 88 108 118 241 1754305) (.fork 1455735 (leaf 88 108 119 242 1754312) (leaf 88 109 114 243 1754312)))) (.fork 1455985 (.fork 1455860 (leaf 88 109 116 244 1754312) (.fork 1455862 (leaf 88 109 118 245 1754312) (leaf 88 110 113 243 1754305))) (.fork 1455988 (leaf 88 110 116 244 1754305) (.fork 1455989 (leaf 88 110 117 245 1754305) (leaf 88 111 112 246 1754312))))) (.fork 1471094 (.fork 1470308 (.fork 1456116 (leaf 88 111 116 247 1754312) (.fork 1470054 (leaf 89 92 102 249 1754312) (leaf 89 94 100 231 1726088))) (.fork 1470844 (leaf 89 98 124 207 1725633) (.fork 1471086 (leaf 89 100 110 223 1726081) (leaf 89 100 118 232 1726088)))) (.fork 1471102 (.fork 1471098 (leaf 89 100 122 233 1726088) (.fork 1471100 (leaf 89 100 124 234 1726088) (leaf 89 100 126 235 1726088))) (.fork 1471340 (leaf 89 102 108 249 1726081) (.fork 1471348 (leaf 89 102 116 251 1726081) (leaf 89 102 120 251 1754312)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b576_ok : kt524255b576.every (goodLink orbitRows 524255) = true := by decide +kernel
def kt524255b624 : KeyTree := (.fork 1488500 (.fork 1487469 (.fork 1472118 (.fork 1471860 (.fork 1471356 (leaf 89 102 124 252 1754312) (.fork 1471606 (leaf 89 104 118 226 1725640) (leaf 89 106 116 250 1754312))) (.fork 1472114 (leaf 89 108 114 253 1754312) (.fork 1472116 (leaf 89 108 116 254 1754312) (leaf 89 108 118 255 1754312)))) (.fork 1486437 (.fork 1472368 (leaf 89 110 112 256 1754312) (.fork 1472372 (leaf 89 110 116 257 1754312) (leaf 90 92 101 249 1754305))) (.fork 1486564 (leaf 90 93 100 231 1726081) (.fork 1487100 (leaf 90 97 124 207 1725640) (leaf 90 100 109 223 1726088))))) (.fork 1487604 (.fork 1487484 (.fork 1487477 (leaf 90 100 117 232 1726081) (.fork 1487481 (leaf 90 100 121 233 1726081) (leaf 90 100 124 234 1726081))) (.fork 1487485 (leaf 90 100 125 235 1726081) (.fork 1487596 (leaf 90 101 108 249 1726088) (leaf 90 101 116 251 1726088)))) (.fork 1487989 (.fork 1487608 (leaf 90 101 120 251 1754305) (.fork 1487612 (leaf 90 101 124 252 1726088) (leaf 90 104 117 226 1725633))) (.fork 1488116 (leaf 90 105 116 250 1725640) (.fork 1488497 (leaf 90 108 113 253 1754305) (leaf 90 108 116 254 1754305)))))) (.fork 1519203 (.fork 1503860 (.fork 1488628 (.fork 1488501 (leaf 90 108 117 255 1754305) (.fork 1488624 (leaf 90 109 112 256 1754305) (leaf 90 109 116 257 1754305))) (.fork 1502820 (leaf 91 92 100 236 1726088) (.fork 1503852 (leaf 91 100 108 222 1726088) (leaf 91 100 116 237 1726088)))) (.fork 1504372 (.fork 1503864 (leaf 91 100 120 238 1726088) (.fork 1503868 (leaf 91 100 124 239 1726088) (leaf 91 104 116 227 1725640))) (.fork 1504880 (leaf 91 108 112 258 1754312) (.fork 1504884 (leaf 91 108 116 259 1754312) (leaf 92 92 99 216 1726088))))) (.fork 1519868 (.fork 1519854 (.fork 1519330 (leaf 92 93 98 208 1726081) (.fork 1519457 (leaf 92 94 97 208 1726088) (leaf 92 97 110 205 1726088))) (.fork 1519862 (leaf 92 97 118 209 1726088) (.fork 1519866 (leaf 92 97 122 209 1725640) (leaf 92 97 124 210 1726088)))) (.fork 1519989 (.fork 1519870 (leaf 92 97 126 211 1726088) (.fork 1519981 (leaf 92 98 109 205 1726081) (leaf 92 98 117 209 1726081))) (.fork 1519993 (leaf 92 98 121 209 1725633) (.fork 1519996 (leaf 92 98 124 210 1726081) (leaf 92 98 125 211 1726081)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b624_ok : kt524255b624.every (goodLink orbitRows 524255) = true := by decide +kernel
def kt524255b672 : KeyTree := (.fork 1520759 (.fork 1520376 (.fork 1520243 (.fork 1520120 (.fork 1520108 (leaf 92 99 108 214 1726088) (.fork 1520116 (leaf 92 99 116 217 1726088) (leaf 92 99 120 217 1725640))) (.fork 1520124 (leaf 92 99 124 218 1726088) (.fork 1520235 (leaf 92 100 107 221 1726088) (leaf 92 100 115 240 1726088)))) (.fork 1520251 (.fork 1520249 (leaf 92 100 121 241 1726088) (.fork 1520250 (leaf 92 100 122 241 1726081) (leaf 92 100 123 242 1726088))) (.fork 1520362 (leaf 92 101 106 248 1726088) (.fork 1520370 (leaf 92 101 114 253 1726088) (leaf 92 101 120 254 1726088))))) (.fork 1520616 (.fork 1520497 (.fork 1520378 (leaf 92 101 122 255 1726088) (.fork 1520489 (leaf 92 102 105 248 1725640) (leaf 92 102 113 253 1726081))) (.fork 1520504 (leaf 92 102 120 254 1726081) (.fork 1520505 (leaf 92 102 121 255 1726081) (leaf 92 103 104 221 1725640)))) (.fork 1520755 (.fork 1520624 (leaf 92 103 112 258 1726088) (.fork 1520632 (leaf 92 103 120 259 1726088) (leaf 92 104 115 240 1725640))) (.fork 1520757 (leaf 92 104 117 241 1725640) (.fork 1520758 (leaf 92 104 118 241 1725633) (leaf 92 104 119 242 1725640)))))) (.fork 1521392 (.fork 1521013 (.fork 1520886 (.fork 1520882 (leaf 92 105 114 253 1725640) (.fork 1520884 (leaf 92 105 116 254 1725640) (leaf 92 105 118 255 1725640))) (.fork 1521009 (leaf 92 106 113 253 1725633) (.fork 1521012 (leaf 92 106 116 254 1725633) (leaf 92 106 117 255 1725633)))) (.fork 1521265 (.fork 1521136 (leaf 92 107 112 258 1725640) (.fork 1521140 (leaf 92 107 116 259 1725640) (leaf 92 108 113 260 1754760))) (.fork 1521266 (leaf 92 108 114 260 1754753) (.fork 1521267 (leaf 92 108 115 261 1754760) (leaf 92 109 112 262 1754760))))) (.fork 1536372 (.fork 1521521 (.fork 1521394 (leaf 92 109 114 263 1754760) (.fork 1521520 (leaf 92 110 112 262 1754753) (leaf 92 110 113 263 1754753))) (.fork 1521648 (leaf 92 111 112 264 1754760) (.fork 1536364 (leaf 93 98 108 204 1726081) (leaf 93 98 116 212 1726081)))) (.fork 1536618 (.fork 1536376 (leaf 93 98 120 212 1725633) (.fork 1536380 (leaf 93 98 124 213 1726081) (leaf 93 100 106 220 1726081))) (.fork 1536626 (leaf 93 100 114 243 1726088) (.fork 1536632 (leaf 93 100 120 244 1726088) (leaf 93 100 122 245 1726088)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b672_ok : kt524255b672.every (goodLink orbitRows 524255) = true := by decide +kernel
def kt524255b720 : KeyTree := (.fork 1553016 (.fork 1537648 (.fork 1537138 (.fork 1536880 (.fork 1536872 (leaf 93 102 104 220 1725633) (leaf 93 102 112 256 1726081)) (.fork 1536888 (leaf 93 102 120 257 1726081) (leaf 93 104 114 243 1725640))) (.fork 1537142 (.fork 1537140 (leaf 93 104 116 244 1725640) (leaf 93 104 118 245 1725640)) (.fork 1537392 (leaf 93 106 112 256 1725633) (.fork 1537396 (leaf 93 106 116 257 1725633) (leaf 93 108 112 262 1726088))))) (.fork 1552628 (.fork 1537904 (.fork 1537650 (leaf 93 108 114 263 1726088) (leaf 93 110 112 265 1754760)) (.fork 1552620 (leaf 94 97 108 204 1726088) (leaf 94 97 116 212 1726088))) (.fork 1552636 (.fork 1552632 (leaf 94 97 120 212 1725640) (leaf 94 97 124 213 1726088)) (.fork 1553001 (leaf 94 100 105 220 1726088) (.fork 1553009 (leaf 94 100 113 243 1726081) (leaf 94 100 120 244 1726081)))))) (.fork 1553652 (.fork 1553144 (.fork 1553128 (.fork 1553017 (leaf 94 100 121 245 1726081) (leaf 94 101 104 220 1725640)) (.fork 1553136 (leaf 94 101 112 256 1726088) (leaf 94 101 120 257 1726088))) (.fork 1553524 (.fork 1553521 (leaf 94 104 113 243 1725633) (leaf 94 104 116 244 1725633)) (.fork 1553525 (leaf 94 104 117 245 1725633) (.fork 1553648 (leaf 94 105 112 256 1725640) (leaf 94 105 116 257 1725640))))) (.fork 1569384 (.fork 1554033 (.fork 1554032 (leaf 94 108 112 262 1726081) (leaf 94 108 113 263 1726081)) (.fork 1554160 (leaf 94 109 112 265 1726088) (leaf 95 100 104 219 1726088))) (.fork 1569400 (.fork 1569392 (leaf 95 100 112 246 1726088) (leaf 95 100 120 247 1726088)) (.fork 1569904 (leaf 95 104 112 246 1725640) (.fork 1569908 (leaf 95 104 116 247 1725640) (leaf 95 108 112 264 1726088)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt524255b720_ok : kt524255b720.every (goodLink orbitRows 524255) = true := by decide +kernel
def links524255 : KeyTree := (.fork 1273204 (.fork 978532 (.fork 732533 (.fork 473072 kt524255b0 kt524255b48) (.fork 877948 kt524255b96 kt524255b144)) (.fork 1207926 (.fork 1043556 kt524255b192 kt524255b240) (.fork 1256948 kt524255b288 kt524255b336))) (.fork 1454461 (.fork 1388520 (.fork 1307764 kt524255b384 kt524255b432) (.fork 1406070 kt524255b480 kt524255b528)) (.fork 1519997 (.fork 1471352 kt524255b576 kt524255b624) (.fork 1536634 kt524255b672 kt524255b720))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem good524255 : (links524255).every (goodLink orbitRows 524255) = true := by
  simp only [links524255,KeyTree.every,kt524255b0_ok,kt524255b48_ok,kt524255b96_ok,kt524255b144_ok,kt524255b192_ok,kt524255b240_ok,kt524255b288_ok,kt524255b336_ok,kt524255b384_ok,kt524255b432_ok,kt524255b480_ok,kt524255b528_ok,kt524255b576_ok,kt524255b624_ok,kt524255b672_ok,kt524255b720_ok,Bool.true_and]
end RamseyShape

namespace RamseyShape
def kt1048059b0 : KeyTree := (.fork 188276 (.fork 128888 (.fork 126332 (.fork 122490 (.fork 121982 (leaf 7 56 126 266 1754760) (.fork 122236 (leaf 7 58 124 267 1754760) (leaf 7 60 122 267 1754704))) (.fork 122744 (leaf 7 62 120 268 1754760) (.fork 126078 (leaf 7 88 126 266 1525384) (leaf 7 90 124 267 1525384)))) (.fork 128126 (.fork 126586 (leaf 7 92 122 267 1525328) (.fork 126840 (leaf 7 94 120 268 1525384) (leaf 7 104 126 266 1174152))) (.fork 128380 (leaf 7 106 124 267 1174152) (.fork 128634 (leaf 7 108 122 267 1174096) (leaf 7 110 120 268 1174152))))) (.fork 130172 (.fork 129658 (.fork 129150 (leaf 7 112 126 266 944776) (.fork 129404 (leaf 7 114 124 267 944776) (leaf 7 116 122 267 944720))) (.fork 129912 (leaf 7 118 120 268 944776) (.fork 130170 (leaf 7 120 122 269 1754760) (leaf 7 120 124 269 1754704)))) (.fork 187006 (.fork 130174 (leaf 7 120 126 270 1754760) (.fork 130428 (leaf 7 122 124 271 1754760) (leaf 11 52 126 272 1754760))) (.fork 187260 (leaf 11 54 124 273 1754760) (.fork 188022 (leaf 11 60 118 273 1745688) (leaf 11 62 116 274 1754760)))))) (.fork 195194 (.fork 193404 (.fork 192118 (.fork 191102 (leaf 11 84 126 272 1525384) (.fork 191356 (leaf 11 86 124 273 1525384) (leaf 11 92 118 273 1516312))) (.fork 192372 (leaf 11 94 116 274 1525384) (.fork 193150 (leaf 11 100 126 275 1754760) (leaf 11 102 124 276 1754760)))) (.fork 194686 (.fork 194166 (leaf 11 108 118 277 1754760) (.fork 194420 (leaf 11 110 116 278 1754760) (leaf 11 112 126 275 1745688))) (.fork 194940 (leaf 11 114 124 277 1745688) (.fork 195190 (leaf 11 116 118 279 1754760) (leaf 11 116 122 278 1745688))))) (.fork 220026 (.fork 195448 (.fork 195196 (leaf 11 116 124 279 1745688) (.fork 195198 (leaf 11 116 126 280 1754760) (leaf 11 118 120 276 1745688))) (.fork 195452 (leaf 11 118 124 281 1754760) (.fork 219518 (leaf 13 50 126 272 1754704) (leaf 13 54 122 273 1754704)))) (.fork 223614 (.fork 220534 (leaf 13 58 118 273 1742104) (.fork 221042 (leaf 13 62 114 274 1754704) (leaf 13 82 126 272 1525328))) (.fork 224122 (leaf 13 86 122 273 1525328) (.fork 224630 (leaf 13 90 118 273 1512728) (leaf 13 94 114 274 1525328)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b0_ok : kt1048059b0.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b48 : KeyTree := (.fork 237171 (.fork 228218 (.fork 227702 (.fork 226678 (.fork 225662 (leaf 13 98 126 275 1754704) (.fork 226170 (leaf 13 102 122 276 1754704) (leaf 13 106 118 277 1754704))) (.fork 227186 (leaf 13 110 114 278 1754704) (.fork 227454 (leaf 13 112 126 275 1742104) (leaf 13 114 118 279 1754704)))) (.fork 227710 (.fork 227706 (leaf 13 114 122 279 1742104) (.fork 227708 (leaf 13 114 124 278 1742104) (leaf 13 114 126 280 1754704))) (.fork 227962 (leaf 13 116 122 277 1742104) (.fork 228216 (leaf 13 118 120 276 1742104) (leaf 13 118 122 281 1754704))))) (.fork 236409 (.fork 236028 (.fork 235774 (leaf 14 49 126 275 584416) (.fork 235901 (leaf 14 50 125 282 1754760) (leaf 14 51 124 283 1754760))) (.fork 236155 (leaf 14 52 123 282 1754704) (.fork 236282 (leaf 14 53 122 283 1754704) (leaf 14 54 121 284 1754760)))) (.fork 236790 (.fork 236536 (leaf 14 55 120 285 1754760) (.fork 236663 (leaf 14 56 119 286 1754760) (leaf 14 57 118 287 1754760))) (.fork 236917 (leaf 14 58 117 288 1754760) (.fork 237044 (leaf 14 59 116 289 1754760) (leaf 14 60 115 288 1754704)))))) (.fork 240886 (.fork 240124 (.fork 237552 (.fork 237298 (leaf 14 61 114 289 1754704) (.fork 237425 (leaf 14 62 113 290 1754760) (leaf 14 63 112 291 1754760))) (.fork 239870 (leaf 14 81 126 275 580832) (.fork 239997 (leaf 14 82 125 282 1525384) (leaf 14 83 124 283 1525384)))) (.fork 240505 (.fork 240251 (leaf 14 84 123 282 1525328) (.fork 240378 (leaf 14 85 122 283 1525328) (leaf 14 86 121 284 1525384))) (.fork 240632 (leaf 14 87 120 285 1525384) (.fork 240759 (leaf 14 88 119 286 1525384) (leaf 14 89 118 287 1525384))))) (.fork 241648 (.fork 241267 (.fork 241013 (leaf 14 90 117 288 1525384) (.fork 241140 (leaf 14 91 116 289 1525384) (leaf 14 92 115 288 1525328))) (.fork 241394 (leaf 14 93 114 289 1525328) (.fork 241521 (leaf 14 94 113 290 1525384) (leaf 14 95 112 291 1525384)))) (.fork 242172 (.fork 241918 (leaf 14 97 126 266 1156008) (.fork 242045 (leaf 14 98 125 286 1156008) (leaf 14 99 124 292 1754760))) (.fork 242299 (leaf 14 100 123 286 1152424) (.fork 242426 (leaf 14 101 122 292 1754704) (leaf 14 102 121 293 1754760)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b48_ok : kt1048059b48.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b96 : KeyTree := (.fork 244216 (.fork 243837 (.fork 243315 (.fork 242934 (.fork 242680 (leaf 14 103 120 294 1754760) (.fork 242807 (leaf 14 104 119 295 1754760) (leaf 14 105 118 296 1754760))) (.fork 243061 (leaf 14 106 117 297 1754760) (.fork 243188 (leaf 14 107 116 298 1754760) (leaf 14 108 115 297 1754704)))) (.fork 243696 (.fork 243442 (leaf 14 109 114 298 1754704) (.fork 243569 (leaf 14 110 113 299 1754760) (leaf 14 111 112 300 1754760))) (.fork 243831 (leaf 14 112 119 300 571816) (.fork 243835 (leaf 14 112 123 291 571816) (leaf 14 112 125 291 342440))))) (.fork 243966 (.fork 243958 (.fork 243838 (leaf 14 112 126 301 1754760) (.fork 243839 (leaf 14 112 127 302 1754760) (leaf 14 113 118 303 1754760))) (.fork 243962 (leaf 14 113 122 304 1754760) (.fork 243964 (leaf 14 113 124 304 1754704) (leaf 14 113 126 305 1754760)))) (.fork 244092 (.fork 244085 (leaf 14 114 117 306 1754760) (.fork 244089 (leaf 14 114 121 307 1754760) (leaf 14 114 124 308 1754760))) (.fork 244093 (leaf 14 114 125 309 1754760) (.fork 244212 (leaf 14 115 116 306 1754704) (leaf 14 115 120 310 1754760)))))) (.fork 252792 (.fork 244474 (.fork 244346 (.fork 244220 (leaf 14 115 124 311 1754760) (.fork 244345 (leaf 14 116 121 307 1754704) (leaf 14 116 122 308 1754704))) (.fork 244347 (leaf 14 116 123 309 1754704) (.fork 244472 (leaf 14 117 120 310 1754704) (leaf 14 117 122 311 1754704)))) (.fork 244728 (.fork 244600 (leaf 14 118 120 312 1754760) (.fork 244601 (leaf 14 118 121 313 1754760) (leaf 14 119 120 314 1754760))) (.fork 252284 (leaf 15 50 124 315 1754760) (.fork 252538 (leaf 15 52 122 315 1754704) (leaf 15 54 120 316 1754760))))) (.fork 256634 (.fork 253554 (.fork 253046 (leaf 15 56 118 292 584472) (.fork 253300 (leaf 15 58 116 317 1754760) (leaf 15 60 114 317 1754704))) (.fork 253808 (leaf 15 62 112 304 571816) (.fork 256380 (leaf 15 82 124 315 1525384) (leaf 15 84 122 315 1525328)))) (.fork 257396 (.fork 256888 (leaf 15 86 120 316 1525384) (.fork 257142 (leaf 15 88 118 292 580888) (leaf 15 90 116 317 1525384))) (.fork 257650 (leaf 15 92 114 317 1525328) (.fork 257904 (leaf 15 94 112 304 571760) (leaf 15 98 124 287 1156008)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b96_ok : kt1048059b96.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b144 : KeyTree := (.fork 323436 (.fork 260472 (.fork 259952 (.fork 259190 (.fork 258682 (leaf 15 100 122 287 1152424) (.fork 258936 (leaf 15 102 120 318 1754760) (leaf 15 104 118 296 575400))) (.fork 259444 (leaf 15 106 116 319 1754760) (.fork 259698 (leaf 15 108 114 319 1754704) (leaf 15 110 112 303 571816)))) (.fork 260220 (.fork 260214 (leaf 15 112 118 299 571816) (.fork 260218 (leaf 15 112 122 290 571816) (leaf 15 112 124 290 342440))) (.fork 260222 (leaf 15 112 126 305 571816) (.fork 260468 (leaf 15 114 116 320 1754760) (leaf 15 114 120 321 1754760))))) (.fork 317308 (.fork 260730 (.fork 260476 (leaf 15 114 124 322 1754760) (.fork 260728 (leaf 15 116 120 321 1754704) (leaf 15 116 122 322 1754704))) (.fork 260984 (leaf 15 118 120 323 1754760) (.fork 317054 (leaf 19 44 126 272 1751176) (leaf 19 46 124 273 1751176)))) (.fork 321150 (.fork 319086 (leaf 19 60 110 273 1745632) (.fork 319340 (leaf 19 62 108 274 1751176) (leaf 19 76 126 272 1521800))) (.fork 321404 (leaf 19 78 124 273 1521800) (.fork 323182 (leaf 19 92 110 273 1516256) (leaf 19 94 108 274 1521800)))))) (.fork 325500 (.fork 325238 (.fork 324734 (.fork 324222 (leaf 19 100 126 275 1751176) (.fork 324476 (leaf 19 102 124 276 1751176) (leaf 19 104 126 275 1745632))) (.fork 324988 (leaf 19 106 124 277 1745632) (.fork 325230 (leaf 19 108 110 279 1751176) (leaf 19 108 118 278 1751176)))) (.fork 325246 (.fork 325242 (leaf 19 108 122 278 1745632) (.fork 325244 (leaf 19 108 124 279 1745632) (leaf 19 108 126 280 1751176))) (.fork 325492 (leaf 19 110 116 277 1751176) (.fork 325496 (leaf 19 110 120 276 1745632) (leaf 19 110 124 281 1751176))))) (.fork 354170 (.fork 351598 (.fork 349566 (leaf 21 42 126 272 1751120) (.fork 350074 (leaf 21 46 122 273 1751120) (leaf 21 58 110 273 1742048))) (.fork 352106 (leaf 21 62 106 274 1751120) (.fork 353662 (leaf 21 74 126 272 1521744) (leaf 21 78 122 273 1521744)))) (.fork 356734 (.fork 355694 (leaf 21 90 110 273 1512672) (.fork 356202 (leaf 21 94 106 274 1521744) (leaf 21 98 126 275 1751120))) (.fork 357242 (leaf 21 102 122 276 1751120) (.fork 357502 (leaf 21 104 126 275 1742048) (leaf 21 106 110 279 1751120)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b144_ok : kt1048059b144.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b192 : KeyTree := (.fork 369918 (.fork 366203 (.fork 358258 (.fork 357756 (.fork 357750 (leaf 21 106 118 278 1751120) (.fork 357754 (leaf 21 106 122 279 1742048) (leaf 21 106 124 278 1742048))) (.fork 357758 (leaf 21 106 126 280 1751120) (.fork 358010 (leaf 21 108 122 277 1742048) (leaf 21 110 114 277 1751120)))) (.fork 365822 (.fork 358264 (leaf 21 110 120 276 1742048) (.fork 358266 (leaf 21 110 122 281 1751120) (leaf 22 41 126 275 584472))) (.fork 365949 (leaf 22 42 125 282 1751176) (.fork 366076 (leaf 22 43 124 283 1751176) (leaf 22 44 123 282 1751120))))) (.fork 367981 (.fork 366584 (.fork 366330 (leaf 22 45 122 283 1751120) (.fork 366457 (leaf 22 46 121 284 1751176) (leaf 22 47 120 285 1751176))) (.fork 367727 (leaf 22 56 111 286 1751176) (.fork 367854 (leaf 22 57 110 287 1751176) (leaf 22 58 109 288 1751176)))) (.fork 368362 (.fork 368108 (leaf 22 59 108 289 1751176) (.fork 368235 (leaf 22 60 107 288 1751120) (leaf 22 61 106 289 1751120))) (.fork 368489 (leaf 22 62 105 290 1751176) (.fork 368616 (leaf 22 63 104 291 1751176) (leaf 22 73 126 275 580888)))))) (.fork 372458 (.fork 370680 (.fork 370299 (.fork 370045 (leaf 22 74 125 282 1521800) (.fork 370172 (leaf 22 75 124 283 1521800) (leaf 22 76 123 282 1521744))) (.fork 370426 (leaf 22 77 122 283 1521744) (.fork 370553 (leaf 22 78 121 284 1521800) (leaf 22 79 120 285 1521800)))) (.fork 372077 (.fork 371823 (leaf 22 88 111 286 1521800) (.fork 371950 (leaf 22 89 110 287 1521800) (leaf 22 90 109 288 1521800))) (.fork 372204 (leaf 22 91 108 289 1521800) (.fork 372331 (leaf 22 92 107 288 1521744) (leaf 22 93 106 289 1521744))))) (.fork 373371 (.fork 372990 (.fork 372585 (leaf 22 94 105 290 1521800) (.fork 372712 (leaf 22 95 104 291 1521800) (leaf 22 97 126 266 926632))) (.fork 373117 (leaf 22 98 125 286 926632) (.fork 373244 (leaf 22 99 124 292 1751176) (leaf 22 100 123 286 923048)))) (.fork 373752 (.fork 373498 (leaf 22 101 122 292 1751120) (.fork 373625 (leaf 22 102 121 293 1751176) (leaf 22 103 120 294 1751176))) (.fork 373871 (leaf 22 104 111 300 575400) (.fork 373879 (leaf 22 104 119 300 1751176) (leaf 22 104 123 291 575400)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b192_ok : kt1048059b192.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b240 : KeyTree := (.fork 374522 (.fork 374140 (.fork 374010 (.fork 373887 (.fork 373885 (leaf 22 104 125 291 346024) (.fork 373886 (leaf 22 104 126 301 1751176) (leaf 22 104 127 302 1751176))) (.fork 373998 (leaf 22 105 110 303 1751176) (.fork 374006 (leaf 22 105 118 299 1751176) (leaf 22 105 122 304 1751176)))) (.fork 374125 (.fork 374012 (leaf 22 105 124 304 1751120) (.fork 374014 (leaf 22 105 126 305 1751176) (leaf 22 106 109 306 1751176))) (.fork 374133 (leaf 22 106 117 298 1751120) (.fork 374137 (leaf 22 106 121 307 1751176) (leaf 22 106 124 308 1751176))))) (.fork 374387 (.fork 374260 (.fork 374141 (leaf 22 106 125 309 1751176) (.fork 374252 (leaf 22 107 108 306 1751120) (leaf 22 107 116 297 1751120))) (.fork 374264 (leaf 22 107 120 310 1751176) (.fork 374268 (leaf 22 107 124 311 1751176) (leaf 22 108 115 298 1751176)))) (.fork 374395 (.fork 374393 (leaf 22 108 121 307 1751120) (.fork 374394 (leaf 22 108 122 308 1751120) (leaf 22 108 123 309 1751120))) (.fork 374514 (leaf 22 109 114 297 1751176) (.fork 374520 (leaf 22 109 120 310 1751120) (leaf 22 109 122 311 1751120)))))) (.fork 384872 (.fork 382332 (.fork 374649 (.fork 374641 (leaf 22 110 113 296 1751176) (.fork 374648 (leaf 22 110 120 312 1751176) (leaf 22 110 121 313 1751176))) (.fork 374768 (leaf 22 111 112 295 1751176) (.fork 374776 (leaf 22 111 120 314 1751176) (leaf 23 42 124 315 1751176)))) (.fork 384110 (.fork 382586 (leaf 23 44 122 315 1751120) (.fork 382840 (leaf 23 46 120 316 1751176) (leaf 23 56 110 292 584416))) (.fork 384364 (leaf 23 58 108 317 1751176) (.fork 384618 (leaf 23 60 106 317 1751120) (leaf 23 62 104 304 575400))))) (.fork 388714 (.fork 386936 (.fork 386428 (leaf 23 74 124 315 1521800) (.fork 386682 (leaf 23 76 122 315 1521744) (leaf 23 78 120 316 1521800))) (.fork 388206 (leaf 23 88 110 292 580832) (.fork 388460 (leaf 23 90 108 317 1521800) (leaf 23 92 106 317 1521744)))) (.fork 389754 (.fork 388968 (leaf 23 94 104 304 575344) (.fork 389500 (leaf 23 98 124 287 926632) (leaf 23 100 122 287 923048))) (.fork 390008 (leaf 23 102 120 318 1751176) (.fork 390254 (leaf 23 104 110 299 575400) (leaf 23 104 118 303 575400)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b240_ok : kt1048059b240.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b288 : KeyTree := (.fork 422774 (.fork 391032 (.fork 390520 (.fork 390270 (.fork 390266 (leaf 23 104 122 290 575400) (.fork 390268 (leaf 23 104 124 290 346024) (leaf 23 104 126 305 575400))) (.fork 390508 (leaf 23 106 108 320 1751176) (.fork 390516 (leaf 23 106 116 319 1751120) (leaf 23 106 120 321 1751176)))) (.fork 390776 (.fork 390524 (leaf 23 106 124 322 1751176) (.fork 390770 (leaf 23 108 114 319 1751176) (leaf 23 108 120 321 1751120))) (.fork 390778 (leaf 23 108 122 322 1751120) (.fork 391024 (leaf 23 110 112 296 571816) (leaf 23 110 120 323 1751176))))) (.fork 419702 (.fork 416622 (.fork 414590 (leaf 25 38 126 266 1745688) (.fork 415606 (leaf 25 46 118 267 1745688) (leaf 25 54 110 267 1745632))) (.fork 417638 (leaf 25 62 102 268 1745688) (.fork 418686 (leaf 25 70 126 266 1516312) (leaf 25 78 118 267 1516312)))) (.fork 422270 (.fork 420718 (leaf 25 86 110 267 1516256) (.fork 421734 (leaf 25 94 102 268 1516312) (leaf 25 98 126 266 584472))) (.fork 422526 (leaf 25 100 126 266 355096) (.fork 422766 (leaf 25 102 110 269 1745688) (leaf 25 102 118 269 1745632)))))) (.fork 431735 (.fork 423794 (.fork 422782 (.fork 422778 (leaf 25 102 122 268 584472) (.fork 422780 (leaf 25 102 124 268 355096) (leaf 25 102 126 270 1745688))) (.fork 423286 (leaf 25 106 118 267 584472) (.fork 423542 (leaf 25 108 118 267 355096) (leaf 25 110 114 267 584416)))) (.fork 430846 (.fork 423796 (leaf 25 110 116 267 355040) (.fork 423798 (leaf 25 110 118 271 1745688) (leaf 26 37 126 275 1174096))) (.fork 430973 (leaf 26 38 125 286 1745688) (.fork 431100 (leaf 26 39 124 287 1745688) (leaf 26 44 119 282 1745688))))) (.fork 433005 (.fork 432116 (.fork 431862 (leaf 26 45 118 283 1745688) (.fork 431989 (leaf 26 46 117 288 1745688) (leaf 26 47 116 289 1745688))) (.fork 432751 (leaf 26 52 111 282 1745632) (.fork 432878 (leaf 26 53 110 283 1745632) (leaf 26 54 109 288 1745632)))) (.fork 433894 (.fork 433132 (leaf 26 55 108 289 1745632) (.fork 433767 (leaf 26 60 103 284 1745688) (leaf 26 61 102 285 1745688))) (.fork 434021 (leaf 26 62 101 290 1745688) (.fork 434148 (leaf 26 63 100 291 1745688) (leaf 26 69 126 275 1170512)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b288_ok : kt1048059b288.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b336 : KeyTree := (.fork 439022 (.fork 437990 (.fork 436212 (.fork 435831 (.fork 435069 (leaf 26 70 125 286 1516312) (.fork 435196 (leaf 26 71 124 287 1516312) (leaf 26 76 119 282 1516312))) (.fork 435958 (leaf 26 77 118 283 1516312) (.fork 436085 (leaf 26 78 117 288 1516312) (leaf 26 79 116 289 1516312)))) (.fork 437101 (.fork 436847 (leaf 26 84 111 282 1516256) (.fork 436974 (leaf 26 85 110 283 1516256) (leaf 26 86 109 288 1516256))) (.fork 437228 (leaf 26 87 108 289 1516256) (.fork 437863 (leaf 26 92 103 284 1516312) (leaf 26 93 102 285 1516312))))) (.fork 438895 (.fork 438526 (.fork 438117 (leaf 26 94 101 290 1516312) (.fork 438244 (leaf 26 95 100 291 1516312) (leaf 26 97 126 266 575400))) (.fork 438653 (leaf 26 98 125 295 1745688) (.fork 438780 (leaf 26 99 124 296 1745688) (leaf 26 100 111 291 1152424)))) (.fork 438909 (.fork 438903 (leaf 26 100 119 291 923048) (.fork 438907 (leaf 26 100 123 300 1745688) (leaf 26 100 125 300 1152424))) (.fork 438910 (leaf 26 100 126 301 1745688) (.fork 438911 (leaf 26 100 127 302 1745688) (leaf 26 101 110 304 1745688)))))) (.fork 439288 (.fork 439157 (.fork 439036 (.fork 439030 (leaf 26 101 118 304 1745632) (.fork 439034 (leaf 26 101 122 299 1745688) (leaf 26 101 124 303 1745688))) (.fork 439038 (leaf 26 101 126 305 1745688) (.fork 439149 (leaf 26 102 109 310 1745688) (leaf 26 102 117 310 1745632)))) (.fork 439165 (.fork 439161 (leaf 26 102 121 294 1745688) (.fork 439164 (leaf 26 102 124 312 1745688) (leaf 26 102 125 314 1745688))) (.fork 439276 (leaf 26 103 108 307 1745688) (.fork 439284 (leaf 26 103 116 307 1745632) (leaf 26 103 120 293 1745688))))) (.fork 439923 (.fork 439542 (.fork 439292 (leaf 26 103 124 313 1745688) (.fork 439415 (leaf 26 104 119 286 575400) (leaf 26 105 118 292 1745688))) (.fork 439669 (leaf 26 106 117 297 1745688) (.fork 439796 (leaf 26 107 116 298 1745688) (leaf 26 108 115 298 1745632)))) (.fork 439927 (.fork 439925 (leaf 26 108 117 306 1745688) (.fork 439926 (leaf 26 108 118 308 1745688) (leaf 26 108 119 309 1745688))) (.fork 440050 (leaf 26 109 114 297 1745632) (.fork 440052 (leaf 26 109 116 306 1745632) (leaf 26 109 118 311 1745688)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b336_ok : kt1048059b336.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b384 : KeyTree := (.fork 455292 (.fork 450404 (.fork 447356 (.fork 440181 (.fork 440177 (leaf 26 110 113 292 1745632) (.fork 440180 (leaf 26 110 116 308 1745632) (leaf 26 110 117 311 1745632))) (.fork 440304 (leaf 26 111 112 286 571816) (.fork 440308 (leaf 26 111 116 309 1745632) (leaf 27 38 124 292 1174152)))) (.fork 449134 (.fork 448118 (leaf 27 44 118 315 1745688) (.fork 448372 (leaf 27 46 116 317 1745688) (leaf 27 52 110 315 1745632))) (.fork 449388 (leaf 27 54 108 317 1745632) (.fork 450150 (leaf 27 60 102 316 1745688) (leaf 27 62 100 304 1152424))))) (.fork 454246 (.fork 452468 (.fork 451452 (leaf 27 70 124 292 1170568) (.fork 452214 (leaf 27 76 118 315 1516312) (leaf 27 78 116 317 1516312))) (.fork 453230 (leaf 27 84 110 315 1516256) (.fork 453484 (leaf 27 86 108 317 1516256) (leaf 27 92 102 316 1516312)))) (.fork 455278 (.fork 454500 (leaf 27 94 100 304 1152368) (.fork 455036 (leaf 27 98 124 296 1156008) (leaf 27 100 110 290 1152424))) (.fork 455286 (leaf 27 100 118 290 923048) (.fork 455290 (leaf 27 100 122 303 1152424) (leaf 27 100 124 299 1152424)))))) (.fork 456564 (.fork 455798 (.fork 455540 (.fork 455294 (leaf 27 100 126 305 1152424) (.fork 455532 (leaf 27 102 108 321 1745688) (leaf 27 102 116 321 1745632))) (.fork 455544 (leaf 27 102 120 318 1745688) (.fork 455548 (leaf 27 102 124 323 1745688) (leaf 27 104 118 287 575400)))) (.fork 456308 (.fork 456052 (leaf 27 106 116 319 1745688) (.fork 456306 (leaf 27 108 114 319 1745632) (leaf 27 108 116 320 1745688))) (.fork 456310 (leaf 27 108 118 322 1745688) (.fork 456560 (leaf 27 110 112 287 571816) (leaf 27 110 116 322 1745632))))) (.fork 464755 (.fork 463866 (.fork 463358 (leaf 28 35 126 275 1174152) (.fork 463739 (leaf 28 38 123 286 1742104) (leaf 28 39 122 287 1742104))) (.fork 464247 (leaf 28 42 119 282 1742104) (.fork 464374 (leaf 28 43 118 283 1742104) (leaf 28 46 115 288 1742104)))) (.fork 465390 (.fork 464882 (leaf 28 47 114 289 1742104) (.fork 465263 (leaf 28 50 111 282 1742048) (leaf 28 51 110 283 1742048))) (.fork 465771 (leaf 28 54 107 288 1742048) (.fork 465898 (leaf 28 55 106 289 1742048) (leaf 28 58 103 284 1742104)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b384_ok : kt1048059b384.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b432 : KeyTree := (.fork 471422 (.fork 469486 (.fork 467962 (.fork 466914 (.fork 466406 (leaf 28 59 102 285 1742104) (.fork 466787 (leaf 28 62 99 290 1742104) (leaf 28 63 98 291 1742104))) (.fork 467454 (leaf 28 67 126 275 1170568) (.fork 467835 (leaf 28 70 123 286 1512728) (leaf 28 71 122 287 1512728)))) (.fork 468851 (.fork 468343 (leaf 28 74 119 282 1512728) (.fork 468470 (leaf 28 75 118 283 1512728) (leaf 28 78 115 288 1512728))) (.fork 468978 (leaf 28 79 114 289 1512728) (.fork 469359 (leaf 28 82 111 282 1512672) (leaf 28 83 110 283 1512672))))) (.fork 471010 (.fork 470375 (.fork 469867 (leaf 28 86 107 288 1512672) (.fork 469994 (leaf 28 87 106 289 1512672) (leaf 28 90 103 284 1512728))) (.fork 470502 (leaf 28 91 102 285 1512728) (.fork 470883 (leaf 28 94 99 290 1512728) (leaf 28 95 98 291 1512728)))) (.fork 471415 (.fork 471294 (leaf 28 97 126 266 346024) (.fork 471407 (leaf 28 98 111 291 1156008) (leaf 28 98 119 291 926632))) (.fork 471419 (leaf 28 98 123 300 1156008) (.fork 471421 (leaf 28 98 125 300 1742104) (leaf 28 98 126 301 1156008)))))) (.fork 471930 (.fork 471550 (.fork 471542 (.fork 471423 (leaf 28 98 127 302 1156008) (.fork 471534 (leaf 28 99 110 304 1742104) (leaf 28 99 118 304 1742048))) (.fork 471546 (leaf 28 99 122 303 1742104) (.fork 471548 (leaf 28 99 124 299 1742104) (leaf 28 99 126 305 1742104)))) (.fork 471915 (.fork 471675 (leaf 28 100 123 295 1742104) (.fork 471802 (leaf 28 101 122 296 1742104) (leaf 28 102 107 310 1742104))) (.fork 471923 (leaf 28 102 115 310 1742048) (.fork 471929 (leaf 28 102 121 294 1742104) (leaf 28 102 122 312 1742104))))) (.fork 472183 (.fork 472050 (.fork 471931 (leaf 28 102 123 314 1742104) (.fork 472042 (leaf 28 103 106 307 1742104) (leaf 28 103 114 307 1742048))) (.fork 472056 (leaf 28 103 120 293 1742104) (.fork 472058 (leaf 28 103 122 313 1742104) (leaf 28 104 119 286 346024)))) (.fork 472437 (.fork 472310 (leaf 28 105 118 292 1742104) (.fork 472435 (leaf 28 106 115 306 1742104) (leaf 28 106 117 298 1742048))) (.fork 472438 (leaf 28 106 118 308 1742104) (.fork 472439 (leaf 28 106 119 309 1742104) (leaf 28 107 114 306 1742048)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b432_ok : kt1048059b432.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b480 : KeyTree := (.fork 487790 (.fork 481138 (.fork 472946 (.fork 472691 (.fork 472564 (leaf 28 107 116 297 1742048) (.fork 472566 (leaf 28 107 118 311 1742104) (leaf 28 108 115 297 1742104))) (.fork 472818 (leaf 28 109 114 298 1742104) (.fork 472945 (leaf 28 110 113 292 1742048) (leaf 28 110 114 308 1742048)))) (.fork 473074 (.fork 472947 (leaf 28 110 115 311 1742048) (.fork 473072 (leaf 28 111 112 286 342440) (leaf 28 111 114 309 1742048))) (.fork 480122 (leaf 29 38 122 292 1174096) (.fork 480630 (leaf 29 42 118 315 1742104) (leaf 29 46 114 317 1742104))))) (.fork 484726 (.fork 482662 (.fork 481646 (leaf 29 50 110 315 1742048) (.fork 482154 (leaf 29 54 106 317 1742048) (leaf 29 58 102 316 1742104))) (.fork 483170 (leaf 29 62 98 304 1156008) (.fork 484218 (leaf 29 70 122 292 1170512) (leaf 29 74 118 315 1512728)))) (.fork 486250 (.fork 485234 (leaf 29 78 114 317 1512728) (.fork 485742 (leaf 29 82 110 315 1512672) (leaf 29 86 106 317 1512672))) (.fork 486758 (leaf 29 90 102 316 1512728) (.fork 487266 (leaf 29 94 98 304 1155952) (leaf 29 98 110 290 1156008)))))) (.fork 488820 (.fork 488298 (.fork 487804 (.fork 487798 (leaf 29 98 118 290 926632) (.fork 487802 (leaf 29 98 122 299 1156008) (leaf 29 98 124 303 1156008))) (.fork 487806 (leaf 29 98 126 305 1156008) (.fork 488058 (leaf 29 100 122 296 1152424) (leaf 29 102 106 321 1742104)))) (.fork 488314 (.fork 488306 (leaf 29 102 114 321 1742048) (.fork 488312 (leaf 29 102 120 318 1742104) (leaf 29 102 122 323 1742104))) (.fork 488566 (leaf 29 104 118 287 346024) (.fork 488818 (leaf 29 106 114 320 1742104) (leaf 29 106 116 319 1742048))))) (.fork 496378 (.fork 489328 (.fork 488822 (leaf 29 106 118 322 1742104) (.fork 489074 (leaf 29 108 114 319 1742104) (leaf 29 110 112 287 342440))) (.fork 489330 (leaf 29 110 114 322 1742048) (.fork 496124 (leaf 30 35 124 276 1174152) (leaf 30 37 122 276 1174096)))) (.fork 496886 (.fork 496505 (leaf 30 38 121 293 1174152) (.fork 496632 (leaf 30 39 120 318 1174152) (leaf 30 41 118 276 584472))) (.fork 497013 (leaf 30 42 117 324 1754760) (.fork 497140 (leaf 30 43 116 325 1754760) (leaf 30 44 115 324 1754704)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b480_ok : kt1048059b480.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b528 : KeyTree := (.fork 501236 (.fork 498918 (.fork 498156 (.fork 497648 (.fork 497394 (leaf 30 45 114 325 1754704) (.fork 497521 (leaf 30 46 113 321 571816) (leaf 30 47 112 310 571816))) (.fork 497902 (leaf 30 49 110 276 584416) (.fork 498029 (leaf 30 50 109 324 1751176) (leaf 30 51 108 325 1751176)))) (.fork 498537 (.fork 498283 (leaf 30 52 107 324 1751120) (.fork 498410 (leaf 30 53 106 325 1751120) (leaf 30 54 105 321 575400))) (.fork 498664 (leaf 30 55 104 310 575400) (.fork 498791 (leaf 30 56 103 293 584472) (leaf 30 57 102 318 584472))))) (.fork 500220 (.fork 499299 (.fork 499045 (leaf 30 58 101 321 1152424) (.fork 499172 (leaf 30 59 100 310 1152424) (leaf 30 60 99 321 1156008))) (.fork 499426 (leaf 30 61 98 310 1156008) (.fork 499553 (leaf 30 62 97 269 1156008) (leaf 30 67 124 276 1170568)))) (.fork 500728 (.fork 500474 (leaf 30 69 122 276 1170512) (.fork 500601 (leaf 30 70 121 293 1170568) (leaf 30 71 120 318 1170568))) (.fork 500982 (leaf 30 73 118 276 580888) (.fork 501109 (leaf 30 74 117 324 1525384) (leaf 30 75 116 325 1525384)))))) (.fork 502887 (.fork 502125 (.fork 501617 (.fork 501363 (leaf 30 76 115 324 1525328) (.fork 501490 (leaf 30 77 114 325 1525328) (leaf 30 78 113 321 571760))) (.fork 501744 (leaf 30 79 112 310 571760) (.fork 501998 (leaf 30 81 110 276 580832) (leaf 30 82 109 324 1521800)))) (.fork 502506 (.fork 502252 (leaf 30 83 108 325 1521800) (.fork 502379 (leaf 30 84 107 324 1521744) (leaf 30 85 106 325 1521744))) (.fork 502633 (leaf 30 86 105 321 575344) (.fork 502760 (leaf 30 87 104 310 575344) (leaf 30 88 103 293 580888))))) (.fork 503649 (.fork 503268 (.fork 503014 (leaf 30 89 102 318 580888) (.fork 503141 (leaf 30 90 101 321 1152368) (leaf 30 91 100 310 1152368))) (.fork 503395 (leaf 30 92 99 321 1155952) (.fork 503522 (leaf 30 93 98 310 1155952) (leaf 30 94 97 269 1155952)))) (.fork 504058 (.fork 504046 (leaf 30 97 110 268 1156008) (.fork 504054 (leaf 30 97 118 268 926632) (leaf 30 97 122 268 575400))) (.fork 504060 (leaf 30 97 124 268 346024) (.fork 504062 (leaf 30 97 126 270 1156008) (leaf 30 98 109 285 1156008)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b528_ok : kt1048059b528.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b576 : KeyTree := (.fork 504824 (.fork 504442 (.fork 504308 (.fork 504188 (.fork 504181 (leaf 30 98 117 285 926632) (.fork 504185 (leaf 30 98 121 294 1156008) (leaf 30 98 124 312 1156008))) (.fork 504189 (leaf 30 98 125 314 1156008) (.fork 504300 (leaf 30 99 108 316 1156008) (leaf 30 99 116 316 926632)))) (.fork 504427 (.fork 504312 (leaf 30 99 120 318 1156008) (.fork 504316 (leaf 30 99 124 323 1156008) (leaf 30 100 107 285 1152424))) (.fork 504435 (leaf 30 100 115 285 923048) (.fork 504441 (leaf 30 100 121 294 1152424) (leaf 30 100 122 312 1152424))))) (.fork 504681 (.fork 504562 (.fork 504443 (leaf 30 100 123 314 1152424) (.fork 504554 (leaf 30 101 106 316 1152424) (leaf 30 101 114 316 923048))) (.fork 504568 (leaf 30 101 120 318 1152424) (.fork 504570 (leaf 30 101 122 323 1152424) (leaf 30 102 105 318 575400)))) (.fork 504697 (.fork 504689 (leaf 30 102 113 318 571816) (.fork 504696 (leaf 30 102 120 326 1754760) (leaf 30 102 121 327 1754760))) (.fork 504808 (leaf 30 103 104 294 575400) (.fork 504816 (leaf 30 103 112 294 571816) (leaf 30 103 120 327 1745688)))))) (.fork 505332 (.fork 505076 (.fork 504950 (.fork 504947 (leaf 30 104 115 285 575400) (.fork 504949 (leaf 30 104 117 285 346024) (leaf 30 104 118 312 575400))) (.fork 504951 (leaf 30 104 119 314 575400) (.fork 505074 (leaf 30 105 114 316 575400) (leaf 30 105 116 316 346024)))) (.fork 505204 (.fork 505078 (leaf 30 105 118 323 575400) (.fork 505201 (leaf 30 106 113 316 571816) (leaf 30 106 116 328 1754760))) (.fork 505205 (leaf 30 106 117 329 1754760) (.fork 505328 (leaf 30 107 112 285 571816) (leaf 30 107 116 329 1751120))))) (.fork 505712 (.fork 505459 (.fork 505457 (leaf 30 108 113 316 342440) (.fork 505458 (leaf 30 108 114 328 1751176) (leaf 30 108 115 329 1754704))) (.fork 505584 (leaf 30 109 112 285 342440) (.fork 505586 (leaf 30 109 114 329 1751176) (leaf 30 110 112 312 571816)))) (.fork 512888 (.fork 505713 (leaf 30 110 113 323 571816) (.fork 505840 (leaf 30 111 112 314 571816) (leaf 31 38 120 294 1174152))) (.fork 513396 (leaf 31 42 116 330 1754760) (.fork 513650 (leaf 31 44 114 330 1754704) (leaf 31 46 112 307 571816)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b576_ok : kt1048059b576.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b624 : KeyTree := (.fork 520826 (.fork 518762 (.fork 515682 (.fork 514920 (.fork 514412 (leaf 31 50 108 330 1751176) (.fork 514666 (leaf 31 52 106 330 1751120) (leaf 31 54 104 307 575400))) (.fork 515174 (leaf 31 56 102 294 584472) (.fork 515428 (leaf 31 58 100 307 1152424) (leaf 31 60 98 307 1156008)))) (.fork 517746 (.fork 516984 (leaf 31 70 120 294 1170568) (.fork 517492 (leaf 31 74 116 330 1525384) (leaf 31 76 114 330 1525328))) (.fork 518000 (leaf 31 78 112 307 571760) (.fork 518508 (leaf 31 82 108 330 1521800) (leaf 31 84 106 330 1521744))))) (.fork 520564 (.fork 519524 (.fork 519016 (leaf 31 86 104 307 575344) (.fork 519270 (leaf 31 88 102 294 580888) (leaf 31 90 100 307 1152368))) (.fork 519778 (leaf 31 92 98 307 1155952) (.fork 520556 (leaf 31 98 108 284 1156008) (leaf 31 98 116 284 926632)))) (.fork 520810 (.fork 520568 (leaf 31 98 120 293 1156008) (.fork 520572 (leaf 31 98 124 313 1156008) (leaf 31 100 106 284 1152424))) (.fork 520818 (leaf 31 100 114 284 923048) (.fork 520824 (leaf 31 100 120 293 1152424) (leaf 31 100 122 313 1152424)))))) (.fork 581214 (.fork 521334 (.fork 521080 (.fork 521064 (leaf 31 102 104 293 575400) (.fork 521072 (leaf 31 102 112 293 571816) (leaf 31 102 120 327 1156008))) (.fork 521330 (leaf 31 104 114 284 575400) (.fork 521332 (leaf 31 104 116 284 346024) (leaf 31 104 118 313 575400)))) (.fork 521840 (.fork 521584 (leaf 31 106 112 284 571816) (.fork 521588 (leaf 31 106 116 331 1754760) (leaf 31 108 112 284 342440))) (.fork 521842 (leaf 31 108 114 331 1751176) (.fork 522096 (leaf 31 110 112 313 571816) (leaf 35 60 94 277 1174152))))) (.fork 584830 (.fork 583548 (.fork 581468 (leaf 35 62 92 278 1174152) (.fork 583294 (leaf 35 76 126 272 1174152) (leaf 35 78 124 273 1174152))) (.fork 584318 (leaf 35 84 126 272 944776) (.fork 584572 (leaf 35 86 124 273 944776) (leaf 35 88 126 275 1156008)))) (.fork 585326 (.fork 585084 (leaf 35 90 124 277 1156008) (.fork 585310 (leaf 35 92 94 279 1174152) (leaf 35 92 110 274 1174152))) (.fork 585334 (leaf 35 92 118 274 944776) (.fork 585338 (leaf 35 92 122 278 1156008) (leaf 35 92 124 279 1156008)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b624_ok : kt1048059b624.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b672 : KeyTree := (.fork 629855 (.fork 617598 (.fork 613726 (.fork 585588 (.fork 585342 (leaf 35 92 126 280 1174152) (.fork 585580 (leaf 35 94 108 273 1156008) (leaf 35 94 116 273 926632))) (.fork 585592 (leaf 35 94 120 276 1156008) (.fork 585596 (leaf 35 94 124 281 1174152) (leaf 37 58 94 277 1174096)))) (.fork 616314 (.fork 614234 (leaf 37 62 90 278 1174096) (.fork 615806 (leaf 37 74 126 272 1174096) (leaf 37 78 122 273 1174096))) (.fork 616830 (leaf 37 82 126 272 944720) (.fork 617338 (leaf 37 86 122 273 944720) (leaf 37 88 126 275 1152424))))) (.fork 617854 (.fork 617846 (.fork 617822 (leaf 37 90 94 279 1174096) (.fork 617838 (leaf 37 90 110 274 1174096) (leaf 37 90 118 274 944720))) (.fork 617850 (leaf 37 90 122 279 1152424) (.fork 617852 (leaf 37 90 124 278 1152424) (leaf 37 90 126 280 1174096)))) (.fork 618354 (.fork 618106 (leaf 37 92 122 277 1152424) (.fork 618346 (leaf 37 94 106 273 1152424) (leaf 37 94 114 273 923048))) (.fork 618360 (leaf 37 94 120 276 1152424) (.fork 618362 (leaf 37 94 122 281 1174096) (leaf 38 56 95 295 1174152)))))) (.fork 632570 (.fork 630617 (.fork 630236 (.fork 629982 (leaf 38 57 94 296 1174152) (.fork 630109 (leaf 38 58 93 297 1174152) (leaf 38 59 92 298 1174152))) (.fork 630363 (leaf 38 60 91 297 1174096) (.fork 630490 (leaf 38 61 90 298 1174096) (leaf 38 62 89 299 1174152)))) (.fork 632189 (.fork 630744 (leaf 38 63 88 300 1174152) (.fork 632062 (leaf 38 73 126 275 575344) (leaf 38 74 125 282 1174152))) (.fork 632316 (leaf 38 75 124 283 1174152) (.fork 632443 (leaf 38 76 123 282 1174096) (leaf 38 77 122 283 1174096))))) (.fork 633467 (.fork 633086 (.fork 632697 (leaf 38 78 121 284 1174152) (.fork 632824 (leaf 38 79 120 285 1174152) (leaf 38 81 126 275 571760))) (.fork 633213 (leaf 38 82 125 282 944776) (.fork 633340 (leaf 38 83 124 283 944776) (leaf 38 84 123 282 944720)))) (.fork 633848 (.fork 633594 (leaf 38 85 122 283 944720) (.fork 633721 (leaf 38 86 121 284 944776) (leaf 38 87 120 285 944776))) (.fork 633951 (leaf 38 88 95 300 580888) (.fork 633967 (leaf 38 88 111 291 1174152) (leaf 38 88 119 291 944776)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b672_ok : kt1048059b672.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b720 : KeyTree := (.fork 634489 (.fork 634221 (.fork 634094 (.fork 633982 (.fork 633979 (leaf 38 88 123 291 580888) (.fork 633981 (leaf 38 88 125 291 351512) (leaf 38 88 126 301 1174152))) (.fork 633983 (leaf 38 88 127 302 1174152) (.fork 634078 (leaf 38 89 94 303 1174152) (leaf 38 89 110 290 1174152)))) (.fork 634108 (.fork 634102 (leaf 38 89 118 290 944776) (.fork 634106 (leaf 38 89 122 304 1174152) (leaf 38 89 124 304 1174096))) (.fork 634110 (leaf 38 89 126 305 1174152) (.fork 634205 (leaf 38 90 93 306 1174152) (leaf 38 90 109 289 1174096))))) (.fork 634348 (.fork 634236 (.fork 634229 (leaf 38 90 117 289 944720) (.fork 634233 (leaf 38 90 121 307 1174152) (leaf 38 90 124 308 1174152))) (.fork 634237 (leaf 38 90 125 309 1174152) (.fork 634332 (leaf 38 91 92 306 1174096) (leaf 38 91 108 288 1174096)))) (.fork 634364 (.fork 634356 (leaf 38 91 116 288 944720) (.fork 634360 (leaf 38 91 120 310 1174152) (leaf 38 91 124 311 1174152))) (.fork 634475 (leaf 38 92 107 289 1174152) (.fork 634483 (leaf 38 92 115 289 944776) (leaf 38 92 121 307 1174096)))))) (.fork 634864 (.fork 634618 (.fork 634602 (.fork 634490 (leaf 38 92 122 308 1174096) (.fork 634491 (leaf 38 92 123 309 1174096) (leaf 38 93 106 288 1174152))) (.fork 634610 (leaf 38 93 114 288 944776) (.fork 634616 (leaf 38 93 120 310 1174096) (leaf 38 93 122 311 1174096)))) (.fork 634744 (.fork 634729 (leaf 38 94 105 287 1174152) (.fork 634737 (leaf 38 94 113 287 944776) (leaf 38 94 120 312 1174152))) (.fork 634745 (leaf 38 94 121 313 1174152) (.fork 634856 (leaf 38 95 104 286 1174152) (leaf 38 95 112 286 944776))))) (.fork 648572 (.fork 646492 (.fork 634872 (leaf 38 95 120 314 1174152) (.fork 646238 (leaf 39 56 94 296 584472) (leaf 39 58 92 319 1174152))) (.fork 646746 (leaf 39 60 90 319 1174096) (.fork 647000 (leaf 39 62 88 303 580888) (leaf 39 74 124 315 1174152)))) (.fork 649596 (.fork 648826 (leaf 39 76 122 315 1174096) (.fork 649080 (leaf 39 78 120 316 1174152) (leaf 39 82 124 315 944776))) (.fork 649850 (leaf 39 84 122 315 944720) (.fork 650104 (leaf 39 86 120 316 944776) (leaf 39 88 94 299 580888)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b720_ok : kt1048059b720.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b768 : KeyTree := (.fork 682846 (.fork 650866 (.fork 650588 (.fork 650362 (.fork 650350 (leaf 39 88 110 304 580888) (.fork 650358 (leaf 39 88 118 304 580832) (leaf 39 88 122 290 580888))) (.fork 650364 (leaf 39 88 124 290 351512) (.fork 650366 (leaf 39 88 126 305 580888) (leaf 39 90 92 320 1174152)))) (.fork 650616 (.fork 650604 (leaf 39 90 108 317 1174096) (.fork 650612 (leaf 39 90 116 317 944720) (leaf 39 90 120 321 1174152))) (.fork 650620 (leaf 39 90 124 322 1174152) (.fork 650858 (leaf 39 92 106 317 1174152) (leaf 39 92 114 317 944776))))) (.fork 678750 (.fork 651112 (.fork 650872 (leaf 39 92 120 321 1174096) (.fork 650874 (leaf 39 92 122 322 1174096) (leaf 39 94 104 292 575400))) (.fork 651120 (leaf 39 94 112 292 571816) (.fork 651128 (leaf 39 94 120 323 1174152) (leaf 41 54 94 277 584472)))) (.fork 681846 (.fork 679766 (leaf 41 62 86 278 584472) (.fork 680830 (leaf 41 70 126 275 575400) (leaf 41 78 118 277 575400))) (.fork 682366 (leaf 41 82 126 272 584472) (.fork 682622 (leaf 41 84 126 272 355096) (leaf 41 86 94 279 584472)))))) (.fork 694879 (.fork 683382 (.fork 682874 (.fork 682862 (leaf 41 86 110 278 575400) (.fork 682870 (leaf 41 86 118 279 575400) (leaf 41 86 122 274 584472))) (.fork 682876 (leaf 41 86 124 274 355096) (.fork 682878 (leaf 41 86 126 280 584472) (leaf 41 90 118 273 584472)))) (.fork 683890 (.fork 683638 (leaf 41 92 118 273 355096) (.fork 683878 (leaf 41 94 102 276 575400) (leaf 41 94 114 273 575400))) (.fork 683892 (leaf 41 94 116 273 346024) (.fork 683894 (leaf 41 94 118 281 584472) (leaf 42 52 95 332 1754760))))) (.fork 696149 (.fork 695260 (.fork 695006 (leaf 42 53 94 333 1754760) (.fork 695133 (leaf 42 54 93 334 1754760) (leaf 42 55 92 335 1754760))) (.fork 695895 (leaf 42 60 87 334 1745688) (.fork 696022 (leaf 42 61 86 335 1745688) (leaf 42 62 85 336 1754760)))) (.fork 697213 (.fork 696276 (leaf 42 63 84 337 1754760) (.fork 697086 (leaf 42 69 126 272 1170512) (leaf 42 70 125 282 1170568))) (.fork 697340 (leaf 42 71 124 315 1170568) (.fork 697975 (leaf 42 76 119 332 1174152) (leaf 42 77 118 333 1174152)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b768_ok : kt1048059b768.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b816 : KeyTree := (.fork 699261 (.fork 699007 (.fork 698975 (.fork 698622 (.fork 698229 (leaf 42 78 117 334 1174152) (.fork 698356 (leaf 42 79 116 335 1174152) (leaf 42 81 126 272 580832))) (.fork 698749 (leaf 42 82 125 332 584472) (.fork 698876 (leaf 42 83 124 333 584472) (leaf 42 84 95 337 1521744)))) (.fork 699003 (.fork 698991 (leaf 42 84 111 337 1174152) (.fork 698999 (leaf 42 84 119 337 941136) (leaf 42 84 123 337 584472))) (.fork 699005 (leaf 42 84 125 337 351456) (.fork 699006 (leaf 42 84 126 338 1754760) (leaf 42 84 127 339 1754760))))) (.fork 699134 (.fork 699126 (.fork 699102 (leaf 42 85 94 340 1754760) (.fork 699118 (leaf 42 85 110 336 1174152) (leaf 42 85 118 340 1174152))) (.fork 699130 (leaf 42 85 122 336 584472) (.fork 699132 (leaf 42 85 124 340 584472) (leaf 42 85 126 341 1754760)))) (.fork 699253 (.fork 699229 (leaf 42 86 93 342 1754760) (.fork 699245 (leaf 42 86 109 335 1156008) (leaf 42 86 117 342 1174152))) (.fork 699257 (leaf 42 86 121 330 584472) (.fork 699260 (leaf 42 86 124 343 1754760) (leaf 42 86 125 344 1754760)))))) (.fork 700021 (.fork 699511 (.fork 699380 (.fork 699356 (leaf 42 87 92 342 1745688) (.fork 699372 (leaf 42 87 108 334 1156008) (leaf 42 87 116 342 1156008))) (.fork 699384 (leaf 42 87 120 324 584472) (.fork 699388 (leaf 42 87 124 345 1754760) (leaf 42 88 119 282 580888)))) (.fork 699892 (.fork 699638 (leaf 42 89 118 315 580888) (.fork 699765 (leaf 42 90 117 334 584472) (leaf 42 91 116 335 584472))) (.fork 700007 (leaf 42 92 103 330 1174152) (.fork 700019 (leaf 42 92 115 335 575400) (leaf 42 92 117 342 584472))))) (.fork 700150 (.fork 700134 (.fork 700022 (leaf 42 92 118 343 1745688) (.fork 700023 (leaf 42 92 119 344 1745688) (leaf 42 93 102 324 1174152))) (.fork 700146 (leaf 42 93 114 334 575400) (.fork 700148 (leaf 42 93 116 342 575400) (leaf 42 93 118 345 1745688)))) (.fork 700276 (.fork 700261 (leaf 42 94 101 315 1152424) (.fork 700273 (leaf 42 94 113 315 571816) (leaf 42 94 116 343 1156008))) (.fork 700277 (leaf 42 94 117 345 1156008) (.fork 700388 (leaf 42 95 100 282 1152424) (leaf 42 95 112 282 571816)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b816_ok : kt1048059b816.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b864 : KeyTree := (.fork 716402 (.fork 715382 (.fork 713596 (.fork 711516 (.fork 700404 (leaf 42 95 116 344 1156008) (.fork 711262 (leaf 43 52 94 333 1751120) (leaf 43 54 92 346 1754760))) (.fork 712278 (leaf 43 60 86 346 1745688) (.fork 712532 (leaf 43 62 84 340 1521744) (leaf 43 70 124 283 1170568)))) (.fork 715132 (.fork 714358 (leaf 43 76 118 333 1170512) (.fork 714612 (leaf 43 78 116 346 1174152) (leaf 43 82 124 333 580832))) (.fork 715358 (leaf 43 84 94 336 1521744) (.fork 715374 (leaf 43 84 110 340 941136) (leaf 43 84 118 336 941136))))) (.fork 715636 (.fork 715390 (.fork 715386 (leaf 43 84 122 340 351456) (.fork 715388 (leaf 43 84 124 336 351456) (leaf 43 84 126 341 1521744))) (.fork 715612 (leaf 43 86 92 347 1754760) (.fork 715628 (leaf 43 86 108 346 1156008) (leaf 43 86 116 347 1174152)))) (.fork 715894 (.fork 715640 (leaf 43 86 120 325 584472) (.fork 715644 (leaf 43 86 124 348 1754760) (leaf 43 88 118 283 580888))) (.fork 716148 (leaf 43 90 116 346 584472) (.fork 716390 (leaf 43 92 102 325 1174152) (leaf 43 92 114 346 575400)))))) (.fork 728915 (.fork 727391 (.fork 716644 (.fork 716404 (leaf 43 92 116 347 584472) (.fork 716406 (leaf 43 92 118 348 1745688) (leaf 43 94 100 283 1152424))) (.fork 716656 (leaf 43 94 112 283 571816) (.fork 716660 (leaf 43 94 116 348 1156008) (leaf 44 50 95 332 1751176)))) (.fork 728026 (.fork 727518 (leaf 44 51 94 333 1754704) (.fork 727899 (leaf 44 54 91 334 1754704) (leaf 44 55 90 335 1754704))) (.fork 728407 (leaf 44 58 87 334 1742104) (.fork 728534 (leaf 44 59 86 335 1742104) (leaf 44 62 83 336 1754704))))) (.fork 730614 (.fork 729979 (.fork 729042 (leaf 44 63 82 337 1754704) (.fork 729598 (leaf 44 67 126 272 1170568) (leaf 44 70 123 282 1170512))) (.fork 730106 (leaf 44 71 122 315 1170512) (.fork 730487 (leaf 44 74 119 332 1170568) (leaf 44 75 118 333 1174096)))) (.fork 731390 (.fork 730995 (leaf 44 78 115 334 1174096) (.fork 731122 (leaf 44 79 114 335 1174096) (leaf 44 81 126 272 351456))) (.fork 731487 (leaf 44 82 95 337 1521800) (.fork 731503 (leaf 44 82 111 337 1174096) (leaf 44 82 119 337 941192)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b864_ok : kt1048059b864.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b912 : KeyTree := (.fork 732279 (.fork 731898 (.fork 731630 (.fork 731518 (.fork 731515 (leaf 44 82 123 337 580832) (.fork 731517 (leaf 44 82 125 337 355096) (leaf 44 82 126 338 1521800))) (.fork 731519 (leaf 44 82 127 339 1521800) (.fork 731614 (leaf 44 83 94 340 1754704) (leaf 44 83 110 336 1174096)))) (.fork 731644 (.fork 731638 (leaf 44 83 118 340 1174096) (.fork 731642 (leaf 44 83 122 340 355096) (leaf 44 83 124 336 355096))) (.fork 731646 (leaf 44 83 126 341 1754704) (.fork 731771 (leaf 44 84 123 332 355096) (leaf 44 85 122 333 355096))))) (.fork 732027 (.fork 732019 (.fork 731995 (leaf 44 86 91 342 1754704) (.fork 732011 (leaf 44 86 107 335 1152424) (leaf 44 86 115 342 1174096))) (.fork 732025 (leaf 44 86 121 330 355096) (.fork 732026 (leaf 44 86 122 343 1754704) (leaf 44 86 123 344 1754704)))) (.fork 732146 (.fork 732122 (leaf 44 87 90 342 1742104) (.fork 732138 (leaf 44 87 106 334 1152424) (leaf 44 87 114 342 1152424))) (.fork 732152 (leaf 44 87 120 324 355096) (.fork 732154 (leaf 44 87 122 345 1754704) (leaf 44 88 119 282 351512)))))) (.fork 732914 (.fork 732535 (.fork 732531 (.fork 732406 (leaf 44 89 118 315 351512) (.fork 732519 (leaf 44 90 103 330 1174096) (leaf 44 90 115 342 355096))) (.fork 732533 (leaf 44 90 117 335 346024) (.fork 732534 (leaf 44 90 118 343 1742104) (leaf 44 90 119 344 1742104)))) (.fork 732660 (.fork 732646 (leaf 44 91 102 324 1174096) (.fork 732658 (leaf 44 91 114 342 346024) (leaf 44 91 116 334 346024))) (.fork 732662 (leaf 44 91 118 345 1742104) (.fork 732787 (leaf 44 92 115 334 355096) (leaf 44 93 114 335 355096))))) (.fork 733168 (.fork 733042 (.fork 733027 (leaf 44 94 99 315 1156008) (.fork 733041 (leaf 44 94 113 315 342440) (leaf 44 94 114 343 1152424))) (.fork 733043 (leaf 44 94 115 345 1152424) (.fork 733154 (leaf 44 95 98 282 1156008) (leaf 44 95 112 282 342440)))) (.fork 744282 (.fork 733170 (leaf 44 95 114 344 1152424) (.fork 743774 (leaf 45 50 94 333 1751176) (leaf 45 54 90 346 1754704))) (.fork 744790 (leaf 45 58 86 346 1742104) (.fork 745298 (leaf 45 62 82 340 1521800) (leaf 45 70 122 283 1170512)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b912_ok : kt1048059b912.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b960 : KeyTree := (.fork 760030 (.fork 748402 (.fork 747898 (.fork 747870 (.fork 746870 (leaf 45 74 118 333 1170568) (.fork 747378 (leaf 45 78 114 346 1174096) (leaf 45 82 94 336 1521800))) (.fork 747886 (leaf 45 82 110 340 941192) (.fork 747894 (leaf 45 82 118 336 941192) (leaf 45 82 122 336 580832)))) (.fork 748154 (.fork 747900 (leaf 45 82 124 340 580832) (.fork 747902 (leaf 45 82 126 341 1521800) (leaf 45 84 122 333 351456))) (.fork 748378 (leaf 45 86 90 347 1754704) (.fork 748394 (leaf 45 86 106 346 1152424) (leaf 45 86 114 347 1174096))))) (.fork 748916 (.fork 748662 (.fork 748408 (leaf 45 86 120 325 355096) (.fork 748410 (leaf 45 86 122 348 1754704) (leaf 45 88 118 283 351512))) (.fork 748902 (leaf 45 90 102 325 1174096) (.fork 748914 (leaf 45 90 114 347 355096) (leaf 45 90 116 346 346024)))) (.fork 749410 (.fork 748918 (leaf 45 90 118 348 1742104) (.fork 749170 (leaf 45 92 114 346 355096) (leaf 45 94 98 283 1156008))) (.fork 749424 (leaf 45 94 112 283 342440) (.fork 749426 (leaf 45 94 114 348 1152424) (leaf 46 49 94 277 584416)))))) (.fork 761554 (.fork 760792 (.fork 760411 (.fork 760157 (leaf 46 50 93 334 1751176) (.fork 760284 (leaf 46 51 92 346 1751176) (leaf 46 52 91 334 1751120))) (.fork 760538 (leaf 46 53 90 346 1751120) (.fork 760665 (leaf 46 54 89 320 580888) (leaf 46 55 88 306 580888)))) (.fork 761173 (.fork 760919 (leaf 46 56 87 297 584472) (.fork 761046 (leaf 46 57 86 319 584472) (leaf 46 58 85 347 1521744))) (.fork 761300 (leaf 46 59 84 342 1521744) (.fork 761427 (leaf 46 60 83 347 1521800) (leaf 46 61 82 342 1521800))))) (.fork 763126 (.fork 762618 (.fork 761681 (leaf 46 62 81 279 580832) (.fork 762364 (leaf 46 67 124 273 1170568) (leaf 46 69 122 273 1170512))) (.fork 762745 (leaf 46 70 121 284 1170568) (.fork 762872 (leaf 46 71 120 316 1170568) (leaf 46 73 118 277 575344)))) (.fork 763507 (.fork 763253 (leaf 46 74 117 334 1170568) (.fork 763380 (leaf 46 75 116 346 1170568) (leaf 46 76 115 334 1170512))) (.fork 763634 (leaf 46 77 114 346 1170512) (.fork 763761 (leaf 46 78 113 320 571816) (leaf 46 79 112 306 571816)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b960_ok : kt1048059b960.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1008 : KeyTree := (.fork 764634 (.fork 764285 (.fork 764158 (.fork 764150 (.fork 764126 (leaf 46 81 94 278 580832) (.fork 764142 (leaf 46 81 110 279 571760) (leaf 46 81 118 278 571760))) (.fork 764154 (leaf 46 81 122 274 580832) (.fork 764156 (leaf 46 81 124 274 351456) (leaf 46 81 126 280 580832)))) (.fork 764277 (.fork 764253 (leaf 46 82 93 335 1516256) (.fork 764269 (leaf 46 82 109 342 941192) (leaf 46 82 117 335 926576))) (.fork 764281 (leaf 46 82 121 330 580832) (.fork 764284 (leaf 46 82 124 343 1521800) (leaf 46 82 125 344 1521800))))) (.fork 764507 (.fork 764404 (.fork 764380 (leaf 46 83 92 346 1516256) (.fork 764396 (leaf 46 83 108 347 941192) (leaf 46 83 116 346 926576))) (.fork 764408 (leaf 46 83 120 325 580832) (.fork 764412 (leaf 46 83 124 348 1521800) (leaf 46 84 91 335 1512672)))) (.fork 764537 (.fork 764523 (leaf 46 84 107 342 941136) (.fork 764531 (leaf 46 84 115 335 922992) (leaf 46 84 121 330 351456))) (.fork 764538 (leaf 46 84 122 343 1521744) (.fork 764539 (leaf 46 84 123 344 1521744) (leaf 46 85 90 346 1512672)))))) (.fork 764912 (.fork 764777 (.fork 764664 (.fork 764650 (leaf 46 85 106 347 941136) (.fork 764658 (leaf 46 85 114 346 922992) (leaf 46 85 120 325 351456))) (.fork 764666 (leaf 46 85 122 348 1521744) (.fork 764761 (leaf 46 86 89 319 580832) (leaf 46 86 105 319 575400)))) (.fork 764793 (.fork 764785 (leaf 46 86 113 319 571760) (.fork 764792 (leaf 46 86 120 328 584472) (leaf 46 86 121 331 584472))) (.fork 764888 (leaf 46 87 88 298 580832) (.fork 764904 (leaf 46 87 104 297 575400) (leaf 46 87 112 298 571760))))) (.fork 765047 (.fork 765043 (.fork 764920 (leaf 46 87 120 329 584472) (.fork 765031 (leaf 46 88 103 307 580888) (leaf 46 88 115 289 580832))) (.fork 765045 (leaf 46 88 117 289 351456) (.fork 765046 (leaf 46 88 118 308 580888) (leaf 46 88 119 309 580888)))) (.fork 765172 (.fork 765158 (leaf 46 89 102 321 580888) (.fork 765170 (leaf 46 89 114 317 580832) (leaf 46 89 116 317 351456))) (.fork 765174 (leaf 46 89 118 322 580888) (.fork 765285 (leaf 46 90 101 317 1152424) (leaf 46 90 113 317 571760)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1008_ok : kt1048059b1008.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1056 : KeyTree := (.fork 779636 (.fork 765682 (.fork 765539 (.fork 765412 (.fork 765300 (leaf 46 90 116 349 1754760) (.fork 765301 (leaf 46 90 117 350 1754760) (leaf 46 91 100 288 1152424))) (.fork 765424 (leaf 46 91 112 289 571760) (.fork 765428 (leaf 46 91 116 350 1174096) (leaf 46 92 99 317 1156008)))) (.fork 765555 (.fork 765553 (leaf 46 92 113 317 342384) (.fork 765554 (leaf 46 92 114 349 1174152) (leaf 46 92 115 350 1754704))) (.fork 765666 (leaf 46 93 98 288 1156008) (.fork 765680 (leaf 46 93 112 289 342384) (leaf 46 93 114 350 1174152))))) (.fork 776794 (.fork 765809 (.fork 765793 (leaf 46 94 97 267 1156008) (.fork 765808 (leaf 46 94 112 308 571816) (leaf 46 94 113 322 571816))) (.fork 765936 (leaf 46 95 112 309 571816) (.fork 776540 (leaf 47 50 92 335 1751176) (leaf 47 52 90 335 1751120)))) (.fork 777556 (.fork 777048 (leaf 47 54 88 306 580832) (.fork 777302 (leaf 47 56 86 298 584472) (leaf 47 58 84 342 1512672))) (.fork 777810 (leaf 47 60 82 342 1516256) (.fork 779128 (leaf 47 70 120 285 1170568) (leaf 47 74 116 335 1170568)))))) (.fork 780922 (.fork 780664 (.fork 780636 (.fork 779890 (leaf 47 76 114 335 1170512) (.fork 780144 (leaf 47 78 112 306 571760) (leaf 47 82 92 334 1516256))) (.fork 780652 (leaf 47 82 108 342 926576) (.fork 780660 (leaf 47 82 116 334 926576) (leaf 47 82 120 324 580832)))) (.fork 780906 (.fork 780668 (leaf 47 82 124 345 1521800) (.fork 780890 (leaf 47 84 90 334 1512672) (leaf 47 84 106 342 922992))) (.fork 780914 (leaf 47 84 114 334 922992) (.fork 780920 (leaf 47 84 120 324 351456) (leaf 47 84 122 345 1521744))))) (.fork 781426 (.fork 781168 (.fork 781144 (leaf 47 86 88 297 580832) (.fork 781160 (leaf 47 86 104 298 575400) (leaf 47 86 112 297 571760))) (.fork 781176 (leaf 47 86 120 329 580832) (.fork 781414 (leaf 47 88 102 310 580888) (leaf 47 88 114 288 580832)))) (.fork 781668 (.fork 781428 (leaf 47 88 116 288 351456) (.fork 781430 (leaf 47 88 118 311 580888) (leaf 47 90 100 289 1152424))) (.fork 781680 (leaf 47 90 112 288 571760) (.fork 781684 (leaf 47 90 116 350 580832) (leaf 47 92 98 289 1156008)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1056_ok : kt1048059b1056.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1104 : KeyTree := (.fork 827340 (.fork 812924 (.fork 812414 (.fork 782192 (.fork 781936 (leaf 47 92 112 288 342384) (.fork 781938 (leaf 47 92 114 350 571760) (leaf 47 94 112 311 571816))) (.fork 810830 (leaf 49 62 78 278 584416) (.fork 811902 (leaf 49 70 126 275 571816) (leaf 49 74 126 272 584416)))) (.fork 812910 (.fork 812670 (leaf 49 76 126 272 355040) (.fork 812894 (leaf 49 78 94 279 584416) (leaf 49 78 110 279 571816))) (.fork 812918 (leaf 49 78 118 278 571816) (.fork 812922 (leaf 49 78 122 274 584416) (leaf 49 78 124 274 355040))))) (.fork 814954 (.fork 814446 (.fork 812926 (leaf 49 78 126 280 584416) (.fork 813934 (leaf 49 86 110 277 571816) (leaf 49 90 110 273 584416))) (.fork 814702 (leaf 49 92 110 273 355040) (.fork 814950 (leaf 49 94 102 276 571816) (leaf 49 94 106 273 571816)))) (.fork 826959 (.fork 814956 (leaf 49 94 108 273 342440) (.fork 814958 (leaf 49 94 110 281 584416) (leaf 50 60 79 334 1745632))) (.fork 827086 (leaf 50 61 78 335 1745632) (.fork 827213 (leaf 50 62 77 336 1751176) (leaf 50 63 76 337 1751176)))))) (.fork 829054 (.fork 828924 (.fork 828412 (.fork 828158 (leaf 50 69 126 272 941136) (.fork 828285 (leaf 50 70 125 282 941192) (leaf 50 71 124 315 941192))) (.fork 828670 (leaf 50 73 126 272 580888) (.fork 828797 (leaf 50 74 125 332 580888) (leaf 50 75 124 333 584416)))) (.fork 829047 (.fork 829023 (leaf 50 76 95 337 1525328) (.fork 829039 (leaf 50 76 111 337 1170512) (leaf 50 76 119 337 944776))) (.fork 829051 (leaf 50 76 123 337 584416) (.fork 829053 (leaf 50 76 125 337 351512) (leaf 50 76 126 338 1751176))))) (.fork 829180 (.fork 829166 (.fork 829055 (leaf 50 76 127 339 1751176) (.fork 829150 (leaf 50 77 94 340 1751176) (leaf 50 77 110 340 944776))) (.fork 829174 (leaf 50 77 118 336 944776) (.fork 829178 (leaf 50 77 122 336 584416) (leaf 50 77 124 340 584416)))) (.fork 829293 (.fork 829182 (leaf 50 77 126 341 1751176) (.fork 829277 (leaf 50 78 93 342 1751176) (leaf 50 78 109 342 944776))) (.fork 829301 (leaf 50 78 117 335 926632) (.fork 829305 (leaf 50 78 121 330 584416) (leaf 50 78 124 343 1751176)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1104_ok : kt1048059b1104.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1152 : KeyTree := (.fork 831333 (.fork 830702 (.fork 829436 (.fork 829420 (.fork 829309 (leaf 50 78 125 344 1751176) (.fork 829404 (leaf 50 79 92 342 1745632) (leaf 50 79 108 342 926632))) (.fork 829428 (leaf 50 79 116 334 926632) (.fork 829432 (leaf 50 79 120 324 584416) (leaf 50 79 124 345 1751176)))) (.fork 830317 (.fork 830063 (leaf 50 84 111 332 944776) (.fork 830190 (leaf 50 85 110 333 944776) (leaf 50 86 109 334 944776))) (.fork 830444 (leaf 50 87 108 335 944776) (.fork 830575 (leaf 50 88 111 282 580832) (leaf 50 89 110 315 580832))))) (.fork 831086 (.fork 831079 (.fork 830829 (leaf 50 90 109 334 584416) (.fork 830956 (leaf 50 91 108 335 584416) (leaf 50 92 103 330 944776))) (.fork 831083 (leaf 50 92 107 335 571816) (.fork 831085 (leaf 50 92 109 342 584416) (leaf 50 92 110 343 1745632)))) (.fork 831210 (.fork 831087 (leaf 50 92 111 344 1745632) (.fork 831206 (leaf 50 93 102 324 944776) (leaf 50 93 106 334 571816))) (.fork 831212 (leaf 50 93 108 342 571816) (.fork 831214 (leaf 50 93 110 345 1745632) (leaf 50 94 101 315 923048)))))) (.fork 845422 (.fork 831468 (.fork 831341 (.fork 831337 (leaf 50 94 105 315 575400) (.fork 831340 (leaf 50 94 108 343 926632) (leaf 50 94 109 345 926632))) (.fork 831460 (leaf 50 95 100 282 923048) (.fork 831464 (leaf 50 95 104 282 575400) (leaf 50 95 108 344 926632)))) (.fork 844668 (.fork 843342 (leaf 51 60 78 346 1745632) (.fork 843596 (leaf 51 62 76 340 1525328) (leaf 51 70 124 283 941192))) (.fork 845180 (leaf 51 74 124 333 580888) (.fork 845406 (leaf 51 76 94 336 1525328) (leaf 51 76 110 336 1170512))))) (.fork 845676 (.fork 845436 (.fork 845430 (leaf 51 76 118 340 1170512) (.fork 845434 (leaf 51 76 122 340 351512) (leaf 51 76 124 336 351512))) (.fork 845438 (leaf 51 76 126 341 1525328) (.fork 845660 (leaf 51 78 92 347 1751176) (leaf 51 78 108 347 944776)))) (.fork 845692 (.fork 845684 (leaf 51 78 116 346 926632) (.fork 845688 (leaf 51 78 120 325 584416) (leaf 51 78 124 348 1751176))) (.fork 846446 (leaf 51 84 110 333 941136) (.fork 846700 (leaf 51 86 108 346 944776) (leaf 51 88 110 283 580832)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1152_ok : kt1048059b1152.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1200 : KeyTree := (.fork 861662 (.fork 860106 (.fork 847716 (.fork 847466 (.fork 847212 (leaf 51 90 108 346 584416) (.fork 847462 (leaf 51 92 102 325 944776) (leaf 51 92 106 346 571816))) (.fork 847468 (leaf 51 92 108 347 584416) (.fork 847470 (leaf 51 92 110 348 1745632) (leaf 51 94 100 283 923048)))) (.fork 859471 (.fork 847720 (leaf 51 94 104 283 575400) (.fork 847724 (leaf 51 94 108 348 926632) (leaf 52 58 79 334 1742048))) (.fork 859598 (leaf 52 59 78 335 1742048) (.fork 859979 (leaf 52 62 75 336 1751120) (leaf 52 63 74 337 1751120))))) (.fork 861551 (.fork 861178 (.fork 860670 (leaf 52 67 126 272 941192) (.fork 861051 (leaf 52 70 123 282 941136) (leaf 52 71 122 315 941136))) (.fork 861438 (leaf 52 73 126 272 351512) (.fork 861535 (leaf 52 74 95 337 1525384) (leaf 52 74 111 337 1170568)))) (.fork 861565 (.fork 861559 (leaf 52 74 119 337 944720) (.fork 861563 (leaf 52 74 123 337 580888) (leaf 52 74 125 337 355040))) (.fork 861566 (leaf 52 74 126 338 1525384) (.fork 861567 (leaf 52 74 127 339 1525384) (leaf 52 75 94 340 1751120)))))) (.fork 862074 (.fork 861819 (.fork 861690 (.fork 861678 (leaf 52 75 110 340 944720) (.fork 861686 (leaf 52 75 118 336 944720) (leaf 52 75 122 340 355040))) (.fork 861692 (leaf 52 75 124 336 355040) (.fork 861694 (leaf 52 75 126 341 1751120) (leaf 52 76 123 332 351512)))) (.fork 862059 (.fork 861946 (leaf 52 77 122 333 355040) (.fork 862043 (leaf 52 78 91 342 1751120) (leaf 52 78 107 342 944720))) (.fork 862067 (leaf 52 78 115 335 923048) (.fork 862073 (leaf 52 78 121 330 355040) (leaf 52 78 122 343 1751120))))) (.fork 862202 (.fork 862186 (.fork 862075 (leaf 52 78 123 344 1751120) (.fork 862170 (leaf 52 79 90 342 1742048) (leaf 52 79 106 342 923048))) (.fork 862194 (leaf 52 79 114 334 923048) (.fork 862200 (leaf 52 79 120 324 355040) (leaf 52 79 122 345 1751120)))) (.fork 863083 (.fork 862575 (leaf 52 82 111 332 941192) (.fork 862702 (leaf 52 83 110 333 944720) (leaf 52 86 107 334 944720))) (.fork 863210 (leaf 52 87 106 335 944720) (.fork 863343 (leaf 52 88 111 282 351456) (leaf 52 89 110 315 351456)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1200_ok : kt1048059b1200.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1248 : KeyTree := (.fork 877942 (.fork 864099 (.fork 863718 (.fork 863597 (.fork 863591 (leaf 52 90 103 330 944720) (.fork 863595 (leaf 52 90 107 342 355040) (leaf 52 90 109 335 342440))) (.fork 863598 (leaf 52 90 110 343 1742048) (.fork 863599 (leaf 52 90 111 344 1742048) (leaf 52 91 102 324 944720)))) (.fork 863726 (.fork 863722 (leaf 52 91 106 342 342440) (.fork 863724 (leaf 52 91 108 334 342440) (leaf 52 91 110 345 1742048))) (.fork 863851 (leaf 52 92 107 334 355040) (.fork 863978 (leaf 52 93 106 335 355040) (leaf 52 94 99 315 926632))))) (.fork 864234 (.fork 864107 (.fork 864105 (leaf 52 94 105 315 346024) (.fork 864106 (leaf 52 94 106 343 923048) (leaf 52 94 107 345 923048))) (.fork 864226 (leaf 52 95 98 282 926632) (.fork 864232 (leaf 52 95 104 282 346024) (leaf 52 95 106 344 923048)))) (.fork 877434 (.fork 875854 (leaf 53 58 78 346 1742048) (.fork 876362 (leaf 53 62 74 340 1525384) (leaf 53 70 122 283 941136))) (.fork 877918 (leaf 53 74 94 336 1525384) (.fork 877934 (leaf 53 74 110 336 1170568) (leaf 53 74 118 340 1170568)))))) (.fork 879726 (.fork 878442 (.fork 877950 (.fork 877946 (leaf 53 74 122 336 580888) (.fork 877948 (leaf 53 74 124 340 580888) (leaf 53 74 126 341 1525384))) (.fork 878202 (leaf 53 76 122 333 351512) (.fork 878426 (leaf 53 78 90 347 1751120) (leaf 53 78 106 347 944720)))) (.fork 878458 (.fork 878450 (leaf 53 78 114 346 923048) (.fork 878456 (leaf 53 78 120 325 355040) (leaf 53 78 122 348 1751120))) (.fork 878958 (leaf 53 82 110 333 941192) (.fork 879466 (leaf 53 86 106 346 944720) (leaf 53 88 110 283 351456))))) (.fork 880482 (.fork 879980 (.fork 879974 (leaf 53 90 102 325 944720) (.fork 879978 (leaf 53 90 106 347 355040) (leaf 53 90 108 346 342440))) (.fork 879982 (leaf 53 90 110 348 1742048) (.fork 880234 (leaf 53 92 106 346 355040) (leaf 53 94 98 283 926632)))) (.fork 891983 (.fork 880488 (leaf 53 94 104 283 346024) (.fork 880490 (leaf 53 94 106 348 923048) (leaf 54 56 79 297 584416))) (.fork 892110 (leaf 54 57 78 319 584416) (.fork 892237 (leaf 54 58 77 347 1525328) (leaf 54 59 76 342 1525328)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1248_ok : kt1048059b1248.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1296 : KeyTree := (.fork 894460 (.fork 894204 (.fork 893817 (.fork 892745 (.fork 892491 (leaf 54 60 75 347 1525384) (.fork 892618 (leaf 54 61 74 342 1525384) (leaf 54 62 73 279 580888))) (.fork 893436 (leaf 54 67 124 273 941192) (.fork 893690 (leaf 54 69 122 273 941136) (leaf 54 70 121 284 941192)))) (.fork 894190 (.fork 893944 (leaf 54 71 120 316 941192) (.fork 894174 (leaf 54 73 94 278 580888) (leaf 54 73 110 278 575344))) (.fork 894198 (leaf 54 73 118 279 575344) (.fork 894202 (leaf 54 73 122 274 580888) (leaf 54 73 124 274 351512))))) (.fork 894332 (.fork 894317 (.fork 894206 (leaf 54 73 126 280 580888) (.fork 894301 (leaf 54 74 93 335 1516312) (leaf 54 74 109 335 1155952))) (.fork 894325 (leaf 54 74 117 342 1170568) (.fork 894329 (leaf 54 74 121 330 580888) (leaf 54 74 124 343 1525384)))) (.fork 894444 (.fork 894333 (leaf 54 74 125 344 1525384) (.fork 894428 (leaf 54 75 92 346 1516312) (leaf 54 75 108 346 1155952))) (.fork 894452 (leaf 54 75 116 347 1170568) (.fork 894456 (leaf 54 75 120 325 580888) (leaf 54 75 124 348 1525384)))))) (.fork 894809 (.fork 894587 (.fork 894579 (.fork 894555 (leaf 54 76 91 335 1512728) (.fork 894571 (leaf 54 76 107 335 1152368) (leaf 54 76 115 342 1170512))) (.fork 894585 (leaf 54 76 121 330 351512) (.fork 894586 (leaf 54 76 122 343 1525328) (leaf 54 76 123 344 1525328)))) (.fork 894706 (.fork 894682 (leaf 54 77 90 346 1512728) (.fork 894698 (leaf 54 77 106 346 1152368) (leaf 54 77 114 347 1170512))) (.fork 894712 (leaf 54 77 120 325 351512) (.fork 894714 (leaf 54 77 122 348 1525328) (leaf 54 78 89 319 580888))))) (.fork 894952 (.fork 894840 (.fork 894825 (leaf 54 78 105 319 575344) (.fork 894833 (leaf 54 78 113 319 571816) (leaf 54 78 120 328 580888))) (.fork 894841 (leaf 54 78 121 331 580888) (.fork 894936 (leaf 54 79 88 298 580888) (leaf 54 79 104 298 575344)))) (.fork 895214 (.fork 894960 (leaf 54 79 112 297 571816) (.fork 894968 (leaf 54 79 120 329 584416) (leaf 54 81 110 277 571760))) (.fork 895341 (leaf 54 82 109 334 941192) (.fork 895468 (leaf 54 83 108 346 941192) (leaf 54 84 107 334 941136)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1296_ok : kt1048059b1296.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1344 : KeyTree := (.fork 896738 (.fork 896238 (.fork 896109 (.fork 895976 (.fork 895722 (leaf 54 85 106 346 941136) (.fork 895849 (leaf 54 86 105 320 575400) (leaf 54 87 104 306 575400))) (.fork 896103 (leaf 54 88 103 307 580832) (.fork 896107 (leaf 54 88 107 289 580888) (leaf 54 88 109 289 351512)))) (.fork 896230 (.fork 896110 (leaf 54 88 110 308 580832) (.fork 896111 (leaf 54 88 111 309 580832) (leaf 54 89 102 321 580832))) (.fork 896234 (leaf 54 89 106 317 580888) (.fork 896236 (leaf 54 89 108 317 351512) (leaf 54 89 110 322 580832))))) (.fork 896488 (.fork 896364 (.fork 896357 (leaf 54 90 101 317 923048) (.fork 896361 (leaf 54 90 105 317 575344) (leaf 54 90 108 349 1751176))) (.fork 896365 (leaf 54 90 109 350 1751176) (.fork 896484 (leaf 54 91 100 288 923048) (leaf 54 91 104 289 575344)))) (.fork 896617 (.fork 896492 (leaf 54 91 108 350 944720) (.fork 896611 (leaf 54 92 99 317 926632) (leaf 54 92 105 317 345968))) (.fork 896618 (leaf 54 92 106 349 944776) (.fork 896619 (leaf 54 92 107 350 1751120) (leaf 54 93 98 288 926632)))))) (.fork 910700 (.fork 897000 (.fork 896865 (.fork 896744 (leaf 54 93 104 289 345968) (.fork 896746 (leaf 54 93 106 350 944776) (leaf 54 94 97 267 926632))) (.fork 896872 (leaf 54 94 104 308 575400) (.fork 896873 (leaf 54 94 105 322 575400) (leaf 54 95 104 309 575400)))) (.fork 908874 (.fork 908366 (leaf 55 56 78 298 584416) (.fork 908620 (leaf 55 58 76 342 1512728) (leaf 55 60 74 342 1516312))) (.fork 910200 (leaf 55 70 120 285 941192) (.fork 910684 (leaf 55 74 92 334 1516312) (leaf 55 74 108 334 1155952))))) (.fork 910962 (.fork 910716 (.fork 910708 (leaf 55 74 116 342 1155952) (.fork 910712 (leaf 55 74 120 324 580888) (leaf 55 74 124 345 1525384))) (.fork 910938 (leaf 55 76 90 334 1512728) (.fork 910954 (leaf 55 76 106 334 1152368) (leaf 55 76 114 342 1152368)))) (.fork 911192 (.fork 910968 (leaf 55 76 120 324 351512) (.fork 910970 (leaf 55 76 122 345 1525328) (leaf 55 78 88 297 580888))) (.fork 911208 (leaf 55 78 104 297 575344) (.fork 911216 (leaf 55 78 112 298 571816) (leaf 55 78 120 329 580888)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1344_ok : kt1048059b1344.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1392 : KeyTree := (.fork 926590 (.fork 913000 (.fork 912492 (.fork 912232 (.fork 911724 (leaf 55 82 108 335 941192) (.fork 911978 (leaf 55 84 106 335 941136) (leaf 55 86 104 306 575344))) (.fork 912486 (leaf 55 88 102 310 580832) (.fork 912490 (leaf 55 88 106 288 580888) (leaf 55 88 108 288 351512)))) (.fork 912744 (.fork 912494 (leaf 55 88 110 311 580832) (.fork 912740 (leaf 55 90 100 289 923048) (leaf 55 90 104 288 575344))) (.fork 912748 (leaf 55 90 108 350 580888) (.fork 912994 (leaf 55 92 98 289 926632) (leaf 55 92 104 288 345968))))) (.fork 926462 (.fork 925511 (.fork 913002 (leaf 55 92 106 350 575344) (.fork 913256 (leaf 55 94 104 311 575400) (leaf 56 62 71 299 584472))) (.fork 925638 (leaf 56 63 70 300 584472) (.fork 926206 (leaf 56 67 126 275 1155952) (leaf 56 69 126 275 1152368)))) (.fork 926583 (.fork 926559 (leaf 56 70 95 300 1170568) (.fork 926575 (leaf 56 70 111 291 1170568) (leaf 56 70 119 291 941192))) (.fork 926587 (leaf 56 70 123 291 584472) (.fork 926589 (leaf 56 70 125 291 355096) (leaf 56 70 126 301 1170568)))))) (.fork 927575 (.fork 926716 (.fork 926702 (.fork 926591 (leaf 56 70 127 302 1170568) (.fork 926686 (leaf 56 71 94 303 584472) (leaf 56 71 110 304 584472))) (.fork 926710 (leaf 56 71 118 304 584416) (.fork 926714 (leaf 56 71 122 290 584472) (leaf 56 71 124 290 355096)))) (.fork 927222 (.fork 926718 (leaf 56 71 126 305 584472) (.fork 927095 (leaf 56 74 119 282 584472) (leaf 56 75 118 283 584472))) (.fork 927351 (leaf 56 76 119 282 355096) (.fork 927478 (leaf 56 77 118 283 355096) (leaf 56 78 87 306 584472))))) (.fork 927702 (.fork 927605 (.fork 927591 (leaf 56 78 103 307 584472) (.fork 927603 (leaf 56 78 115 289 584416) (leaf 56 78 117 289 355040))) (.fork 927606 (leaf 56 78 118 308 584472) (.fork 927607 (leaf 56 78 119 309 584472) (leaf 56 79 86 306 584416)))) (.fork 927732 (.fork 927718 (leaf 56 79 102 310 584472) (.fork 927730 (leaf 56 79 114 288 584416) (leaf 56 79 116 288 355040))) (.fork 927734 (leaf 56 79 118 311 584472) (.fork 928111 (leaf 56 82 111 282 584416) (leaf 56 83 110 283 584416)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1392_ok : kt1048059b1392.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1440 : KeyTree := (.fork 942942 (.fork 929127 (.fork 928622 (.fork 928615 (.fork 928367 (leaf 56 84 111 282 355040) (.fork 928494 (leaf 56 85 110 283 355040) (leaf 56 86 103 307 584416))) (.fork 928619 (leaf 56 86 107 289 584472) (.fork 928621 (leaf 56 86 109 289 355096) (leaf 56 86 110 308 584416)))) (.fork 928746 (.fork 928623 (leaf 56 86 111 309 584416) (.fork 928742 (leaf 56 87 102 310 584416) (leaf 56 87 106 288 584472))) (.fork 928748 (leaf 56 87 108 288 355096) (.fork 928750 (leaf 56 87 110 311 584416) (leaf 56 90 103 284 584472))))) (.fork 929638 (.fork 929510 (.fork 929254 (leaf 56 91 102 285 584472) (.fork 929383 (leaf 56 92 103 284 355096) (leaf 56 93 102 285 355096))) (.fork 929635 (leaf 56 94 99 287 584472) (.fork 929637 (leaf 56 94 101 287 355096) (leaf 56 94 102 312 584472)))) (.fork 929764 (.fork 929639 (leaf 56 94 103 313 584472) (.fork 929762 (leaf 56 95 98 286 584472) (leaf 56 95 100 286 355096))) (.fork 929766 (leaf 56 95 102 314 584472) (.fork 941894 (leaf 57 62 70 303 1170568) (leaf 57 70 94 299 1170568)))))) (.fork 943990 (.fork 943478 (.fork 942970 (.fork 942958 (leaf 57 70 110 290 1170568) (.fork 942966 (leaf 57 70 118 290 941192) (leaf 57 70 122 304 1170568))) (.fork 942972 (leaf 57 70 124 304 1170512) (.fork 942974 (leaf 57 70 126 305 1170568) (leaf 57 74 118 315 584472)))) (.fork 943974 (.fork 943734 (leaf 57 76 118 315 355096) (.fork 943958 (leaf 57 78 86 320 584472) (leaf 57 78 102 321 584472))) (.fork 943986 (leaf 57 78 114 317 584416) (.fork 943988 (leaf 57 78 116 317 355040) (leaf 57 78 118 322 584472))))) (.fork 945006 (.fork 944998 (.fork 944494 (leaf 57 82 110 315 584416) (.fork 944750 (leaf 57 84 110 315 355040) (leaf 57 86 102 321 584416))) (.fork 945002 (leaf 57 86 106 317 584472) (.fork 945004 (leaf 57 86 108 317 355096) (leaf 57 86 110 322 584416)))) (.fork 946018 (.fork 945510 (leaf 57 90 102 316 584472) (.fork 945766 (leaf 57 92 102 316 355096) (leaf 57 94 98 292 1156008))) (.fork 946020 (leaf 57 94 100 292 1152424) (.fork 946022 (leaf 57 94 102 323 584472) (leaf 58 60 71 320 1170568)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1440_ok : kt1048059b1440.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1488 : KeyTree := (.fork 960087 (.fork 959349 (.fork 959222 (.fork 958972 (.fork 958150 (leaf 58 61 70 306 1170568) (.fork 958277 (leaf 58 62 69 279 1170512) (leaf 58 67 124 277 1155952))) (.fork 959198 (leaf 58 69 94 278 1170512) (.fork 959214 (leaf 58 69 110 274 1170512) (leaf 58 69 118 274 941136)))) (.fork 959230 (.fork 959226 (leaf 58 69 122 279 1152368) (.fork 959228 (leaf 58 69 124 278 1152368) (leaf 58 69 126 280 1170512))) (.fork 959325 (leaf 58 70 93 298 1170512) (.fork 959341 (leaf 58 70 109 289 1170512) (leaf 58 70 117 289 941136))))) (.fork 959476 (.fork 959357 (.fork 959353 (leaf 58 70 121 307 1170568) (.fork 959356 (leaf 58 70 124 308 1170568) (leaf 58 70 125 309 1170568))) (.fork 959452 (leaf 58 71 92 319 1170512) (.fork 959468 (leaf 58 71 108 317 1170512) (leaf 58 71 116 317 941136)))) (.fork 959734 (.fork 959480 (leaf 58 71 120 321 1170568) (.fork 959484 (leaf 58 71 124 322 1170568) (leaf 58 73 118 273 580888))) (.fork 959861 (leaf 58 74 117 334 580888) (.fork 959988 (leaf 58 75 116 346 580888) (leaf 58 76 87 335 1525328)))))) (.fork 960357 (.fork 960214 (.fork 960117 (.fork 960103 (leaf 58 76 103 330 1170512) (.fork 960115 (leaf 58 76 115 342 351512) (leaf 58 76 117 335 345968))) (.fork 960118 (leaf 58 76 118 343 1512728) (.fork 960119 (leaf 58 76 119 344 1512728) (leaf 58 77 86 346 1525328)))) (.fork 960244 (.fork 960230 (leaf 58 77 102 325 1170512) (.fork 960242 (leaf 58 77 114 347 351512) (leaf 58 77 116 346 345968))) (.fork 960246 (leaf 58 77 118 348 1512728) (.fork 960341 (leaf 58 78 85 346 1521744) (leaf 58 78 101 317 1152368))))) (.fork 960496 (.fork 960373 (.fork 960369 (leaf 58 78 113 317 571816) (.fork 960372 (leaf 58 78 116 349 1525384) (leaf 58 78 117 350 1525384))) (.fork 960468 (leaf 58 79 84 335 1521744) (.fork 960484 (leaf 58 79 100 289 1152368) (leaf 58 79 112 288 571816)))) (.fork 960877 (.fork 960500 (leaf 58 79 116 350 584416) (.fork 960750 (leaf 58 81 110 273 580832) (leaf 58 82 109 334 580832))) (.fork 961004 (leaf 58 83 108 346 580832) (.fork 961127 (leaf 58 84 103 330 941136) (leaf 58 84 107 342 351456)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1488_ok : kt1048059b1488.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1536 : KeyTree := (.fork 962276 (.fork 961508 (.fork 961260 (.fork 961135 (.fork 961133 (leaf 58 84 109 335 342384) (.fork 961134 (leaf 58 84 110 343 1512672) (leaf 58 84 111 344 1512672))) (.fork 961254 (leaf 58 85 102 325 941136) (.fork 961258 (leaf 58 85 106 347 351456) (leaf 58 85 108 346 342384)))) (.fork 961385 (.fork 961262 (leaf 58 85 110 348 1512672) (.fork 961381 (leaf 58 86 101 317 922992) (leaf 58 86 105 317 575400))) (.fork 961388 (leaf 58 86 108 349 1521800) (.fork 961389 (leaf 58 86 109 350 1521800) (leaf 58 87 100 289 922992))))) (.fork 962020 (.fork 961639 (.fork 961512 (leaf 58 87 104 288 575400) (.fork 961516 (leaf 58 87 108 350 584472) (leaf 58 88 103 284 580888))) (.fork 961766 (leaf 58 89 102 316 580888) (.fork 961893 (leaf 58 90 101 320 1152424) (leaf 58 91 100 306 1152424)))) (.fork 962150 (.fork 962147 (leaf 58 92 99 319 1156008) (.fork 962149 (leaf 58 92 101 319 1152368) (leaf 58 92 102 328 1174152))) (.fork 962151 (leaf 58 92 103 331 1174152) (.fork 962274 (leaf 58 93 98 297 1156008) (leaf 58 93 100 298 1152368)))))) (.fork 976244 (.fork 974406 (.fork 962404 (.fork 962278 (leaf 58 93 102 329 1174152) (.fork 962401 (leaf 58 94 97 267 575400) (leaf 58 94 100 308 1152424))) (.fork 962405 (leaf 58 94 101 322 1152424) (.fork 962532 (leaf 58 95 100 309 1152424) (leaf 59 60 70 306 1170512)))) (.fork 975732 (.fork 975708 (leaf 59 70 92 297 1170512) (.fork 975724 (leaf 59 70 108 288 1170512) (leaf 59 70 116 288 941136))) (.fork 975736 (leaf 59 70 120 310 1170568) (.fork 975740 (leaf 59 70 124 311 1170568) (leaf 59 74 116 335 580888))))) (.fork 976724 (.fork 976498 (.fork 976470 (leaf 59 76 86 334 1525328) (.fork 976486 (leaf 59 76 102 324 1170512) (leaf 59 76 114 342 345968))) (.fork 976500 (leaf 59 76 116 334 345968) (.fork 976502 (leaf 59 76 118 345 1512728) (leaf 59 78 84 334 1521744)))) (.fork 976756 (.fork 976740 (leaf 59 78 100 288 1152368) (.fork 976752 (leaf 59 78 112 289 571816) (leaf 59 78 116 350 1170512))) (.fork 977260 (leaf 59 82 108 335 580832) (.fork 977510 (leaf 59 84 102 324 941136) (leaf 59 84 106 342 342384)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1536_ok : kt1048059b1536.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1584 : KeyTree := (.fork 992122 (.fork 991043 (.fork 978022 (.fork 977764 (.fork 977516 (leaf 59 84 108 334 342384) (.fork 977518 (leaf 59 84 110 345 1512672) (leaf 59 86 100 288 922992))) (.fork 977768 (leaf 59 86 104 289 575400) (.fork 977772 (leaf 59 86 108 350 941136) (leaf 59 88 102 285 580888)))) (.fork 978532 (.fork 978276 (leaf 59 90 100 306 1152368) (.fork 978530 (leaf 59 92 98 298 1156008) (leaf 59 92 100 297 1152368))) (.fork 978534 (leaf 59 92 102 329 1170512) (.fork 978788 (leaf 59 94 100 311 1152424) (leaf 60 62 67 279 1170568))))) (.fork 991742 (.fork 991734 (.fork 991710 (leaf 60 67 94 278 1170568) (.fork 991726 (leaf 60 67 110 274 1170568) (leaf 60 67 118 274 941192))) (.fork 991738 (leaf 60 67 122 278 1155952) (.fork 991740 (leaf 60 67 124 279 1155952) (leaf 60 67 126 280 1170568)))) (.fork 992107 (.fork 991994 (leaf 60 69 122 277 1152368) (.fork 992091 (leaf 60 70 91 298 1170568) (leaf 60 70 107 289 1170568))) (.fork 992115 (leaf 60 70 115 289 941192) (.fork 992121 (leaf 60 70 121 307 1170512) (leaf 60 70 122 308 1170512)))))) (.fork 992630 (.fork 992250 (.fork 992234 (.fork 992123 (leaf 60 70 123 309 1170512) (.fork 992218 (leaf 60 71 90 319 1170568) (leaf 60 71 106 317 1170568))) (.fork 992242 (leaf 60 71 114 317 941192) (.fork 992248 (leaf 60 71 120 321 1170512) (leaf 60 71 122 322 1170512)))) (.fork 992615 (.fork 992502 (leaf 60 73 118 273 351512) (.fork 992599 (leaf 60 74 87 335 1525384) (leaf 60 74 103 330 1170568))) (.fork 992627 (leaf 60 74 115 335 575344) (.fork 992629 (leaf 60 74 117 342 580888) (leaf 60 74 118 343 1516312))))) (.fork 992758 (.fork 992742 (.fork 992631 (leaf 60 74 119 344 1516312) (.fork 992726 (leaf 60 75 86 346 1525384) (leaf 60 75 102 325 1170568))) (.fork 992754 (leaf 60 75 114 346 575344) (.fork 992756 (leaf 60 75 116 347 580888) (leaf 60 75 118 348 1516312)))) (.fork 993107 (.fork 992883 (leaf 60 76 115 334 351512) (.fork 993010 (leaf 60 77 114 346 351512) (leaf 60 78 83 346 1521800))) (.fork 993123 (leaf 60 78 99 317 1155952) (.fork 993137 (leaf 60 78 113 317 342440) (leaf 60 78 114 349 1170568)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1584_ok : kt1048059b1584.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1632 : KeyTree := (.fork 994282 (.fork 993766 (.fork 993518 (.fork 993250 (.fork 993139 (leaf 60 78 115 350 1525328) (.fork 993234 (leaf 60 79 82 335 1521800) (leaf 60 79 98 289 1155952))) (.fork 993264 (leaf 60 79 112 288 342440) (.fork 993266 (leaf 60 79 114 350 571816) (leaf 60 81 110 273 351456)))) (.fork 993645 (.fork 993639 (leaf 60 82 103 330 941192) (.fork 993643 (leaf 60 82 107 335 571760) (leaf 60 82 109 342 580832))) (.fork 993646 (leaf 60 82 110 343 1516256) (.fork 993647 (leaf 60 82 111 344 1516256) (leaf 60 83 102 325 941192))))) (.fork 994147 (.fork 993774 (.fork 993770 (leaf 60 83 106 346 571760) (.fork 993772 (leaf 60 83 108 347 580832) (leaf 60 83 110 348 1516256))) (.fork 993899 (leaf 60 84 107 334 351456) (.fork 994026 (leaf 60 85 106 346 351456) (leaf 60 86 99 317 926576)))) (.fork 994155 (.fork 994153 (leaf 60 86 105 317 346024) (.fork 994154 (leaf 60 86 106 349 941192) (leaf 60 86 107 350 1521744))) (.fork 994274 (leaf 60 87 98 289 926576) (.fork 994280 (leaf 60 87 104 288 346024) (leaf 60 87 106 350 575400)))))) (.fork 995169 (.fork 994663 (.fork 994659 (.fork 994407 (leaf 60 88 103 284 351512) (.fork 994534 (leaf 60 89 102 316 351512) (leaf 60 90 99 319 1155952))) (.fork 994661 (leaf 60 90 101 319 1152424) (.fork 994662 (leaf 60 90 102 328 1170568) (leaf 60 90 103 331 1170568)))) (.fork 994790 (.fork 994786 (leaf 60 91 98 298 1155952) (.fork 994788 (leaf 60 91 100 297 1152424) (leaf 60 91 102 329 1174096))) (.fork 994915 (leaf 60 92 99 320 1156008) (.fork 995042 (leaf 60 93 98 306 1156008) (leaf 60 94 97 267 346024))))) (.fork 1008498 (.fork 995298 (.fork 995170 (leaf 60 94 98 308 1156008) (.fork 995171 (leaf 60 94 99 322 1156008) (leaf 60 95 98 309 1156008))) (.fork 1008474 (leaf 61 70 90 297 1170568) (.fork 1008490 (leaf 61 70 106 288 1170568) (leaf 61 70 114 288 941192)))) (.fork 1008982 (.fork 1008504 (leaf 61 70 120 310 1170512) (.fork 1008506 (leaf 61 70 122 311 1170512) (leaf 61 74 86 334 1525384))) (.fork 1008998 (leaf 61 74 102 324 1170568) (.fork 1009010 (leaf 61 74 114 334 575344) (leaf 61 74 116 342 575344)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1632_ok : kt1048059b1632.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1680 : KeyTree := (.fork 1024504 (.fork 1010530 (.fork 1009522 (.fork 1009490 (.fork 1009014 (leaf 61 74 118 345 1516312) (.fork 1009266 (leaf 61 76 114 335 351512) (leaf 61 78 82 334 1521800))) (.fork 1009506 (leaf 61 78 98 288 1155952) (.fork 1009520 (leaf 61 78 112 289 342440) (leaf 61 78 114 350 1170568)))) (.fork 1010028 (.fork 1010022 (leaf 61 82 102 324 941192) (.fork 1010026 (leaf 61 82 106 334 571760) (leaf 61 82 108 342 571760))) (.fork 1010030 (leaf 61 82 110 345 1516256) (.fork 1010282 (leaf 61 84 106 335 351456) (leaf 61 86 98 288 926576))))) (.fork 1011046 (.fork 1010790 (.fork 1010536 (leaf 61 86 104 289 346024) (.fork 1010538 (leaf 61 86 106 350 941192) (leaf 61 88 102 285 351512))) (.fork 1011042 (leaf 61 90 98 297 1155952) (.fork 1011044 (leaf 61 90 100 298 1152424) (leaf 61 90 102 329 1170568)))) (.fork 1024476 (.fork 1011298 (leaf 61 92 98 306 1155952) (.fork 1011554 (leaf 61 94 98 311 1156008) (leaf 62 67 92 277 1170568))) (.fork 1024492 (leaf 62 67 108 273 1155952) (.fork 1024500 (leaf 62 67 116 273 926576) (leaf 62 67 120 276 1155952)))))) (.fork 1024984 (.fork 1024762 (.fork 1024746 (.fork 1024508 (leaf 62 67 124 281 1170568) (.fork 1024730 (leaf 62 69 90 277 1170512) (leaf 62 69 106 273 1152368))) (.fork 1024754 (leaf 62 69 114 273 922992) (.fork 1024760 (leaf 62 69 120 276 1152368) (leaf 62 69 122 281 1170512)))) (.fork 1024881 (.fork 1024857 (leaf 62 70 89 296 1170568) (.fork 1024873 (leaf 62 70 105 287 1170568) (leaf 62 70 113 287 941192))) (.fork 1024888 (leaf 62 70 120 312 1170568) (.fork 1024889 (leaf 62 70 121 313 1170568) (leaf 62 71 88 296 580888))))) (.fork 1025266 (.fork 1025016 (.fork 1025000 (leaf 62 71 104 292 575344) (.fork 1025008 (leaf 62 71 112 292 571760) (leaf 62 71 120 323 1170568))) (.fork 1025238 (leaf 62 73 86 277 580888) (.fork 1025254 (leaf 62 73 102 276 575344) (leaf 62 73 114 273 575344)))) (.fork 1025365 (.fork 1025268 (leaf 62 73 116 273 345968) (.fork 1025270 (leaf 62 73 118 281 580888) (leaf 62 74 85 333 1525384))) (.fork 1025381 (leaf 62 74 101 315 1152368) (.fork 1025393 (leaf 62 74 113 315 571760) (leaf 62 74 116 343 1155952)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1680_ok : kt1048059b1680.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1728 : KeyTree := (.fork 1026405 (.fork 1025762 (.fork 1025619 (.fork 1025508 (.fork 1025397 (leaf 62 74 117 345 1155952) (.fork 1025492 (leaf 62 75 84 333 1521744) (leaf 62 75 100 283 1152368))) (.fork 1025520 (leaf 62 75 112 283 571760) (.fork 1025524 (leaf 62 75 116 348 1155952) (leaf 62 76 83 333 1525328)))) (.fork 1025650 (.fork 1025635 (leaf 62 76 99 315 1155952) (.fork 1025649 (leaf 62 76 113 315 342384) (leaf 62 76 114 343 1152368))) (.fork 1025651 (leaf 62 76 115 345 1152368) (.fork 1025746 (leaf 62 77 82 333 1521800) (leaf 62 77 98 283 1155952))))) (.fork 1025905 (.fork 1025873 (.fork 1025776 (leaf 62 77 112 283 342384) (.fork 1025778 (leaf 62 77 114 348 1152368) (leaf 62 78 81 277 580832))) (.fork 1025889 (leaf 62 78 97 267 1155952) (.fork 1025904 (leaf 62 78 112 308 571760) (leaf 62 78 113 322 571760)))) (.fork 1026282 (.fork 1026032 (leaf 62 79 112 311 571760) (.fork 1026278 (leaf 62 81 102 276 571760) (leaf 62 81 106 273 571760))) (.fork 1026284 (leaf 62 81 108 273 342384) (.fork 1026286 (leaf 62 81 110 281 580832) (leaf 62 82 101 315 922992)))))) (.fork 1026792 (.fork 1026540 (.fork 1026413 (.fork 1026409 (leaf 62 82 105 315 575344) (.fork 1026412 (leaf 62 82 108 343 926576) (leaf 62 82 109 345 926576))) (.fork 1026532 (leaf 62 83 100 283 922992) (.fork 1026536 (leaf 62 83 104 283 575344) (leaf 62 83 108 348 926576)))) (.fork 1026666 (.fork 1026659 (leaf 62 84 99 315 926576) (.fork 1026665 (leaf 62 84 105 315 345968) (leaf 62 84 106 343 922992))) (.fork 1026667 (leaf 62 84 107 345 922992) (.fork 1026786 (leaf 62 85 98 283 926576) (leaf 62 85 104 283 345968))))) (.fork 1027171 (.fork 1026920 (.fork 1026794 (leaf 62 85 106 348 922992) (.fork 1026913 (leaf 62 86 97 267 926576) (leaf 62 86 104 308 575344))) (.fork 1026921 (leaf 62 86 105 322 575344) (.fork 1027048 (leaf 62 87 104 311 575344) (leaf 62 88 99 287 580888)))) (.fork 1027175 (.fork 1027173 (leaf 62 88 101 287 351512) (.fork 1027174 (leaf 62 88 102 312 580888) (leaf 62 88 103 313 580888))) (.fork 1027298 (leaf 62 89 98 292 1155952) (.fork 1027300 (leaf 62 89 100 292 1152368) (leaf 62 89 102 323 580888)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1728_ok : kt1048059b1728.every (goodLink orbitRows 1048059) = true := by decide +kernel
def kt1048059b1776 : KeyTree := (.fork 1041780 (.fork 1027810 (.fork 1027556 (.fork 1027428 (.fork 1027425 (leaf 62 90 97 267 575344) (leaf 62 90 100 308 1152368)) (.fork 1027429 (leaf 62 90 101 322 1152368) (leaf 62 91 100 311 1152368))) (.fork 1027682 (.fork 1027681 (leaf 62 92 97 267 345968) (leaf 62 92 98 308 1155952)) (.fork 1027683 (leaf 62 92 99 322 1155952) (leaf 62 93 98 311 1155952)))) (.fork 1041264 (.fork 1041240 (.fork 1027937 (leaf 62 94 97 271 1156008) (leaf 63 70 88 295 1170568)) (.fork 1041256 (leaf 63 70 104 286 1170568) (leaf 63 70 112 286 941192))) (.fork 1041748 (.fork 1041272 (leaf 63 70 120 314 1170568) (leaf 63 74 84 332 1525384)) (.fork 1041764 (leaf 63 74 100 282 1152368) (.fork 1041776 (leaf 63 74 112 282 571760) (leaf 63 74 116 344 1155952)))))) (.fork 1042796 (.fork 1042034 (.fork 1042018 (.fork 1042002 (leaf 63 76 82 332 1521800) (leaf 63 76 98 282 1155952)) (.fork 1042032 (leaf 63 76 112 282 342384) (leaf 63 76 114 344 1152368))) (.fork 1042788 (.fork 1042288 (leaf 63 78 112 309 571760) (leaf 63 82 100 282 922992)) (.fork 1042792 (leaf 63 82 104 282 575344) (leaf 63 82 108 344 926576)))) (.fork 1043304 (.fork 1043048 (.fork 1043042 (leaf 63 84 98 282 926576) (leaf 63 84 104 282 345968)) (.fork 1043050 (leaf 63 84 106 344 922992) (leaf 63 86 104 309 575344))) (.fork 1043556 (.fork 1043554 (leaf 63 88 98 286 580888) (leaf 63 88 100 286 351512)) (.fork 1043558 (leaf 63 88 102 314 580888) (.fork 1043812 (leaf 63 90 100 309 1152368) (leaf 63 92 98 309 1155952)))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem kt1048059b1776_ok : kt1048059b1776.every (goodLink orbitRows 1048059) = true := by decide +kernel
def links1048059 : KeyTree := (.fork 731511 (.fork 466279 (.fork 357742 (.fork 242553 (.fork 225138 kt1048059b0 kt1048059b48) (.fork 258428 kt1048059b96 kt1048059b144)) (.fork 390262 (.fork 373883 kt1048059b192 kt1048059b240) (.fork 434942 kt1048059b288 (.fork 440054 kt1048059b336 kt1048059b384)))) (.fork 585340 (.fork 497267 (.fork 472562 kt1048059b432 kt1048059b480) (.fork 504173 kt1048059b528 (.fork 513904 kt1048059b576 kt1048059b624))) (.fork 650334 (.fork 633975 kt1048059b672 kt1048059b720) (.fork 698102 kt1048059b768 (.fork 700400 kt1048059b816 kt1048059b864))))) (.fork 895595 (.fork 781922 (.fork 763888 (.fork 746362 kt1048059b912 kt1048059b960) (.fork 765297 kt1048059b1008 kt1048059b1056)) (.fork 846958 (.fork 829308 kt1048059b1104 kt1048059b1152) (.fork 863470 kt1048059b1200 (.fork 892364 kt1048059b1248 kt1048059b1296)))) (.fork 977514 (.fork 928238 (.fork 911224 kt1048059b1344 kt1048059b1392) (.fork 958023 kt1048059b1440 (.fork 961131 kt1048059b1488 kt1048059b1536))) (.fork 1009012 (.fork 993138 kt1048059b1584 kt1048059b1632) (.fork 1025396 kt1048059b1680 (.fork 1027302 kt1048059b1728 kt1048059b1776))))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem good1048059 : (links1048059).every (goodLink orbitRows 1048059) = true := by
  simp only [links1048059,KeyTree.every,kt1048059b0_ok,kt1048059b48_ok,kt1048059b96_ok,kt1048059b144_ok,kt1048059b192_ok,kt1048059b240_ok,kt1048059b288_ok,kt1048059b336_ok,kt1048059b384_ok,kt1048059b432_ok,kt1048059b480_ok,kt1048059b528_ok,kt1048059b576_ok,kt1048059b624_ok,kt1048059b672_ok,kt1048059b720_ok,kt1048059b768_ok,kt1048059b816_ok,kt1048059b864_ok,kt1048059b912_ok,kt1048059b960_ok,kt1048059b1008_ok,kt1048059b1056_ok,kt1048059b1104_ok,kt1048059b1152_ok,kt1048059b1200_ok,kt1048059b1248_ok,kt1048059b1296_ok,kt1048059b1344_ok,kt1048059b1392_ok,kt1048059b1440_ok,kt1048059b1488_ok,kt1048059b1536_ok,kt1048059b1584_ok,kt1048059b1632_ok,kt1048059b1680_ok,kt1048059b1728_ok,kt1048059b1776_ok,Bool.true_and]
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage262143_0 : coversWeak 262143 0 links262143 = true := by
  have raw : residual 262143 0 = ![0,1,1,2,2,2,4] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage262143_1 : coversWeak 262143 1 links262143 = true := by
  have raw : residual 262143 1 = ![1,0,1,2,2,2,4] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage262143_2 : coversWeak 262143 2 links262143 = true := by
  have raw : residual 262143 2 = ![1,1,0,2,2,2,4] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage262143_3 : coversWeak 262143 3 links262143 = true := by
  have raw : residual 262143 3 = ![1,1,1,1,2,2,4] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage262143_4 : coversWeak 262143 4 links262143 = true := by
  have raw : residual 262143 4 = ![1,1,1,2,1,2,4] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage262143_5 : coversWeak 262143 5 links262143 = true := by
  have raw : residual 262143 5 = ![1,1,1,2,2,1,4] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage262143_6 : coversWeak 262143 6 links262143 = true := by
  have raw : residual 262143 6 = ![1,1,1,2,2,2,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage262143_7 : coversWeak 262143 7 links262143 = true := by
  have raw : residual 262143 7 = ![1,1,1,2,2,2,4] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage507903_0 : coversWeak 507903 0 links507903 = true := by
  have raw : residual 507903 0 = ![0,1,1,1,3,3,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage507903_1 : coversWeak 507903 1 links507903 = true := by
  have raw : residual 507903 1 = ![1,0,1,1,3,3,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage507903_2 : coversWeak 507903 2 links507903 = true := by
  have raw : residual 507903 2 = ![1,1,0,1,3,3,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage507903_3 : coversWeak 507903 3 links507903 = true := by
  have raw : residual 507903 3 = ![1,1,1,0,3,3,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage507903_4 : coversWeak 507903 4 links507903 = true := by
  have raw : residual 507903 4 = ![1,1,1,1,2,3,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage507903_5 : coversWeak 507903 5 links507903 = true := by
  have raw : residual 507903 5 = ![1,1,1,1,3,2,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage507903_6 : coversWeak 507903 6 links507903 = true := by
  have raw : residual 507903 6 = ![1,1,1,1,3,3,2] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage507903_7 : coversWeak 507903 7 links507903 = true := by
  have raw : residual 507903 7 = ![1,1,1,1,3,3,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage516095_0 : coversWeak 516095 0 links516095 = true := by
  have raw : residual 516095 0 = ![0,1,1,2,2,3,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage516095_1 : coversWeak 516095 1 links516095 = true := by
  have raw : residual 516095 1 = ![1,0,1,2,2,3,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage516095_2 : coversWeak 516095 2 links516095 = true := by
  have raw : residual 516095 2 = ![1,1,0,2,2,3,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage516095_3 : coversWeak 516095 3 links516095 = true := by
  have raw : residual 516095 3 = ![1,1,1,1,2,3,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage516095_4 : coversWeak 516095 4 links516095 = true := by
  have raw : residual 516095 4 = ![1,1,1,2,1,3,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage516095_5 : coversWeak 516095 5 links516095 = true := by
  have raw : residual 516095 5 = ![1,1,1,2,2,2,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage516095_6 : coversWeak 516095 6 links516095 = true := by
  have raw : residual 516095 6 = ![1,1,1,2,2,3,2] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage516095_7 : coversWeak 516095 7 links516095 = true := by
  have raw : residual 516095 7 = ![1,1,1,2,2,3,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage524255_0 : coversWeak 524255 0 links524255 = true := by
  have raw : residual 524255 0 = ![0,1,2,2,2,2,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage524255_1 : coversWeak 524255 1 links524255 = true := by
  have raw : residual 524255 1 = ![1,0,2,2,2,2,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage524255_2 : coversWeak 524255 2 links524255 = true := by
  have raw : residual 524255 2 = ![1,1,1,2,2,2,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage524255_3 : coversWeak 524255 3 links524255 = true := by
  have raw : residual 524255 3 = ![1,1,2,1,2,2,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage524255_4 : coversWeak 524255 4 links524255 = true := by
  have raw : residual 524255 4 = ![1,1,2,2,1,2,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage524255_5 : coversWeak 524255 5 links524255 = true := by
  have raw : residual 524255 5 = ![1,1,2,2,2,1,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage524255_6 : coversWeak 524255 6 links524255 = true := by
  have raw : residual 524255 6 = ![1,1,2,2,2,2,2] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage524255_7 : coversWeak 524255 7 links524255 = true := by
  have raw : residual 524255 7 = ![1,1,2,2,2,2,3] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage1048059_0 : coversWeak 1048059 0 links1048059 = true := by
  have raw : residual 1048059 0 = ![0,2,2,2,2,2,2] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage1048059_1 : coversWeak 1048059 1 links1048059 = true := by
  have raw : residual 1048059 1 = ![1,1,2,2,2,2,2] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage1048059_2 : coversWeak 1048059 2 links1048059 = true := by
  have raw : residual 1048059 2 = ![1,2,1,2,2,2,2] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage1048059_3 : coversWeak 1048059 3 links1048059 = true := by
  have raw : residual 1048059 3 = ![1,2,2,1,2,2,2] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage1048059_4 : coversWeak 1048059 4 links1048059 = true := by
  have raw : residual 1048059 4 = ![1,2,2,2,1,2,2] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage1048059_5 : coversWeak 1048059 5 links1048059 = true := by
  have raw : residual 1048059 5 = ![1,2,2,2,2,1,2] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage1048059_6 : coversWeak 1048059 6 links1048059 = true := by
  have raw : residual 1048059 6 = ![1,2,2,2,2,2,1] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape

namespace RamseyShape
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem coverage1048059_7 : coversWeak 1048059 7 links1048059 = true := by
  have raw : residual 1048059 7 = ![1,2,2,2,2,2,2] := by
    funext c; fin_cases c <;> decide +kernel
  unfold coversWeak
  rw [raw]
  decide +kernel
end RamseyShape
namespace RamseyShape
open RamseyRowCertificate RamseyAtlas Finset SimpleGraph
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem validatedShape (s : Nat) (hs : s ∈ denseCodes) :
    ∃ links : KeyTree, links.every (goodLink orbitRows s) = true ∧
      ∀ weak : Fin 8, coversWeak s weak.val links = true := by
  simp only [denseCodes,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · refine ⟨links262143,good262143,?_⟩
    intro weak; fin_cases weak
    · exact coverage262143_0
    · exact coverage262143_1
    · exact coverage262143_2
    · exact coverage262143_3
    · exact coverage262143_4
    · exact coverage262143_5
    · exact coverage262143_6
    · exact coverage262143_7
  · refine ⟨links507903,good507903,?_⟩
    intro weak; fin_cases weak
    · exact coverage507903_0
    · exact coverage507903_1
    · exact coverage507903_2
    · exact coverage507903_3
    · exact coverage507903_4
    · exact coverage507903_5
    · exact coverage507903_6
    · exact coverage507903_7
  · refine ⟨links516095,good516095,?_⟩
    intro weak; fin_cases weak
    · exact coverage516095_0
    · exact coverage516095_1
    · exact coverage516095_2
    · exact coverage516095_3
    · exact coverage516095_4
    · exact coverage516095_5
    · exact coverage516095_6
    · exact coverage516095_7
  · refine ⟨links524255,good524255,?_⟩
    intro weak; fin_cases weak
    · exact coverage524255_0
    · exact coverage524255_1
    · exact coverage524255_2
    · exact coverage524255_3
    · exact coverage524255_4
    · exact coverage524255_5
    · exact coverage524255_6
    · exact coverage524255_7
  · refine ⟨links1048059,good1048059,?_⟩
    intro weak; fin_cases weak
    · exact coverage1048059_0
    · exact coverage1048059_1
    · exact coverage1048059_2
    · exact coverage1048059_3
    · exact coverage1048059_4
    · exact coverage1048059_5
    · exact coverage1048059_6
    · exact coverage1048059_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem pair_bound (G : SimpleGraph Row) (A : Row → Finset C)
    (n : ∀ i, Gᶜ.IsClique (G.neighborSet i)) (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card) (lo : 48 ≤ (∑ i, (A i).card)) (hi : (∑ i, (A i).card) ≤ 49)
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) : (pairs A).card ≤ 17 := by
  have ha := necessary G A n dis size lo hi hall
  by_contra! h
  have budget := palette_numeric A ha
  have eighteen : (pairs A).card = 18 := by omega
  obtain ⟨e,s,hs,w⟩ := compact_shape normalized A ha eighteen
  obtain ⟨weak,t,candidates,large,align⟩ := realize A ha eighteen e s w
  obtain ⟨links,good,cov⟩ := validatedShape s hs
  have seen := fromWeak s weak.val links t (cov weak) candidates large
  obtain ⟨r,hr,f,al⟩ := dispatch orbitRows links s good A e t align seen
  have denied := ruled_mem _ orbitRows_checked r (by simpa using hr)
  have rep := aligned_rep A f r denied.1 al
  obtain ⟨H,tri,comp,hall'⟩ := RamseyRowCertificate.transport G A n dis hall r rep
  exact denied.2 H tri comp hall'
end RamseyShape

namespace RamseyRowCertificate
open Finset SimpleGraph RamseyPalette
open scoped Classical
lemma surplus_decomposition (A : Row → Finset C) (ha : Admissible A) :
    (∑ i, (A i).card) = 42 + multiplicity A 3 + 2*multiplicity A 4 +
      3*multiplicity A 5 + 4*multiplicity A 6 + 5*multiplicity A 7 := by
  have low := ha.1
  have pt (i : Row) : (A i).card = 2 + (if (A i).card = 3 then 1 else 0) +
      2*(if (A i).card = 4 then 1 else 0) + 3*(if (A i).card = 5 then 1 else 0) +
      4*(if (A i).card = 6 then 1 else 0) + 5*(if (A i).card = 7 then 1 else 0) := by
    have lo := low i
    have hi := card_le_univ (A i)
    simp only [Fintype.card_fin] at hi
    split <;> split <;> split <;> split <;> split <;> omega
  have sum := sum_congr (s₁ := univ) rfl (fun i _ => pt i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_option,Fintype.card_fin,
    nsmul_eq_mul,←mul_sum,sum_boole,Nat.cast_id] at sum
  convert sum using 1
  norm_num [multiplicity]

lemma maximum_five (G : SimpleGraph Row) (A : Row → Finset C)
    (n : ∀ i, Gᶜ.IsClique (G.neighborSet i)) (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card) (lo : 48 ≤ (∑ i, (A i).card)) (hi : (∑ i, (A i).card) ≤ 49)
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) (i : Row) : (A i).card ≤ 5 := by
  classical
  have neigh (v) : Gᶜ.IsClique (G.neighborFinset v) := by simpa using n v
  have largest := max_support G A (by simp) neigh dis size hall hi i
  by_cases w : (∑ i, (A i).card) = 48
  · exact largest.2 w
  · have full := (columns A (necessary G A n dis size lo hi hall)).1 (by omega)
    by_contra! h
    obtain ⟨c,hc⟩ : ∃ c : C, c ∉ A i := by
      by_contra! all
      have eq := Finset.eq_univ_of_forall all
      rw [eq] at largest
      simp at largest
    obtain ⟨j,ij,_⟩ := covers_missing G A dis hall i c hc (full c)
    have upper := card_le_univ (A i ∪ A j)
    rw [card_union_of_disjoint (dis i j ij),Fintype.card_fin] at upper
    have := size j; omega

end RamseyRowCertificate

namespace RamseyExtra
open Finset SimpleGraph RamseyPalette RamseyRowCertificate

/-- With seventeen pair supports, three triples and one quintuple cannot coexist. -/
theorem no_three_triples_and_five (G : SimpleGraph Row) (A : Row → Finset C)
    (n : ∀ i, Gᶜ.IsClique (G.neighborSet i))
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j)) (size : ∀ i, 2 ≤ (A i).card)
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card)
    (n2 : (pairs A).card = 17) (n3 : multiplicity A 3 = 3) (n5 : multiplicity A 5 = 1) : False := by
  classical
  have neigh (i : Row) : Gᶜ.IsClique (G.neighborFinset i) := by simpa using n i
  have table : ∀ u : Finset (Fin 7), 2 ≤ u.card →
      10*(if u.card=2 then 1 else 0)+4*(if u.card=3 then 1 else 0) ≤ incid u := by decide +kernel
  have counts := sum_le_sum (s := (univ : Finset Row)) (fun i _ => table (A i) (size i))
  simp only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id] at counts
  change 10*(pairs A).card + 4*multiplicity A 3 ≤ _ at counts
  have b := palette_bound G A hall
  have cap := arcs_cap G A dis size
  have total : 84 ≤ ∑ i, pureDegree G A i := by omega
  let clean := univ.filter (fun i => pureDegree G A i = 5)
  have pd (i : Row) : pureDegree G A i ≤ 4*(if (A i).card=2 then 1 else 0) +
      (if pureDegree G A i = 5 then 1 else 0) := by
    have bound := pure_cap G A neigh dis hall i
    by_cases h : (A i).card = 2
    · rw [if_pos h] at bound ⊢
      by_cases e : pureDegree G A i = 5
      · simp [e]
      · rw [if_neg e]; omega
    · rw [if_neg h] at bound ⊢
      exact bound.trans (Nat.zero_le _)
  have all := sum_le_sum (s := (univ : Finset Row)) (fun i _ => pd i)
  simp only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id] at all
  change _ ≤ 4*(pairs A).card + clean.card at all
  obtain ⟨t,sub,ind,five⟩ := quintet G neigh clean (by omega)
  have onlyPairs {i} (hi : i ∈ t) : (A i).card = 2 ∧ ∀ j, G.Adj i j → (A j).card = 2 := by
    have val := (mem_filter.mp (sub hi)).2
    have pc := pure_cap G A neigh dis hall i
    have two : (A i).card = 2 := by by_contra h; simp [h] at pc; omega
    have eq : ((G.neighborFinset i).filter (fun j => (A j).card = 2)).card = 5 := by simpa [pureDegree,two] using val
    have small := degree_bound G A neigh dis hall i
    have same := Finset.eq_of_subset_of_card_le (filter_subset (fun j => (A j).card = 2) (G.neighborFinset i))
      (by rw [eq,G.card_neighborFinset_eq_degree]; omega)
    refine ⟨two,fun j adj => ?_⟩
    have hj : j ∈ (G.neighborFinset i).filter (fun j => (A j).card=2) := by rw [same]; exact (G.mem_neighborFinset i j).mpr adj
    exact (mem_filter.mp hj).2
  obtain ⟨a,b,c,ab,ac,bc,tr⟩ := Finset.card_eq_three.mp n3
  have h3 {x : Row} (h : x ∈ ({a,b,c} : Finset Row)) : (A x).card = 3 := by
    have hx : x ∈ univ.filter (fun i : Row => (A i).card = 3) := by rw [tr]; exact h
    exact (mem_filter.mp hx).2
  have pair : ∃ a b : Row, (A a).card=3 ∧ (A b).card=3 ∧ a ≠ b ∧ ¬ G.Adj a b := by
    by_cases e : G.Adj a b
    · by_cases f : G.Adj a c
      · exact ⟨b,c,h3 (by simp),h3 (by simp),bc,(neigh a ((G.mem_neighborFinset _ _).mpr e) ((G.mem_neighborFinset _ _).mpr f) bc).2⟩
      · exact ⟨a,c,h3 (by simp),h3 (by simp),ac,f⟩
    · exact ⟨a,b,h3 (by simp),h3 (by simp),ab,e⟩
  obtain ⟨x,y,hx,hy,xy,non⟩ := pair
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (univ.filter (fun i => (A i).card=5)).card from by change 0 < multiplicity A 5; omega)
  have hz5 := (mem_filter.mp hz).2
  have xz : x ≠ z := fun eq => by rw [eq] at hx; omega
  have yz : y ≠ z := fun eq => by rw [eq] at hy; omega
  have avoid {u : Row} (hu : (A u).card = 3) : ¬ G.Adj u z := by
    intro adj
    have ub := card_le_univ (A u ∪ A z)
    rw [card_union_of_disjoint (dis _ _ adj),Fintype.card_fin] at ub
    omega
  let large : Finset Row := {x,y,z}
  have stable : Gᶜ.IsClique (large : Set Row) := by
    intro i hi j hj ne
    change i ∈ ({x,y,z}:Finset Row) at hi; change j ∈ ({x,y,z}:Finset Row) at hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact ⟨ne,non⟩ | exact ⟨ne,fun h => non h.symm⟩ | exact ⟨ne,avoid hx⟩ | exact ⟨ne,avoid hy⟩ |
        exact ⟨ne,fun h => avoid hx h.symm⟩ | exact ⟨ne,fun h => avoid hy h.symm⟩ | exact False.elim (ne rfl)
  have lar {i} (h : i ∈ large) : 3 ≤ (A i).card := by
    change i ∈ ({x,y,z}:Finset Row) at h; simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> omega
  have sep : Disjoint t large := disjoint_left.mpr fun i hi hj => by have := (onlyPairs hi).1; have := lar hj; omega
  have cross {i j} (hi : i ∈ t) (hj : j ∈ large) : Gᶜ.Adj i j :=
    ⟨fun eq => disjoint_left.mp sep hi (eq ▸ hj),fun e => by have := (onlyPairs hi).2 j e; have := lar hj; omega⟩
  have together : Gᶜ.IsClique ((t ∪ large : Finset Row) : Set Row) := by
    intro i hi j hj ne
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact ind hi hj ne
    · exact cross hi hj
    · exact (cross hj hi).symm
    · exact stable hi hj ne
  have cap := (hall _ together).trans (card_le_univ _)
  have three : large.card = 3 := by simp [large,xy,xz,yz]
  rw [card_union_of_disjoint sep,Fintype.card_fin,three,five] at cap
  omega
end RamseyExtra

namespace RamseyRowCertificate
open Finset SimpleGraph
def left48 : List (List Nat) := [[2,2,0],[4,1,0],[6,0,0]]
def left49 : List (List Nat) := [[2,1,1],[1,3,0],[4,0,1],[3,2,0],[5,1,0],[7,0,0]]
theorem nine_profiles (G : SimpleGraph Row) (A : Row → Finset C)
    (n : ∀ i, Gᶜ.IsClique (G.neighborSet i)) (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card) (lo : 48 ≤ (∑ i, (A i).card)) (hi : (∑ i, (A i).card) ≤ 49)
    (hall : ∀ s : Finset Row, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card)
    (paircap : (pairs A).card ≤ 17) :
    let a := multiplicity A 3; let b := multiplicity A 4; let c := multiplicity A 5
    ((∑ i, (A i).card) = 48 ∧ [a,b,c] ∈ left48) ∨
    ((∑ i, (A i).card) = 49 ∧ [a,b,c] ∈ left49) := by
  let a := multiplicity A 3; let b := multiplicity A 4; let c := multiplicity A 5
  change _ ∧ [a,b,c] ∈ _ ∨ _ ∧ [a,b,c] ∈ _
  have large := maximum_five G A n dis size lo hi hall
  have point (i : Row) : (if (A i).card = 2 then 1 else 0) + (if (A i).card = 3 then 1 else 0) +
      (if (A i).card = 4 then 1 else 0) + (if (A i).card = 5 then 1 else 0) = 1 := by
    have := large i; have := size i; split <;> split <;> split <;> split <;> omega
  have rows := sum_congr (s₁ := (univ : Finset Row)) rfl (fun i _ => point i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one,sum_boole,Nat.cast_id] at rows
  change (pairs A).card + a + b + c = 21 at rows
  have cap : 4 ≤ a+b+c := by omega
  have vanish (k : Nat) (hk : 5 < k) : multiplicity A k = 0 := by
    simp [multiplicity, show ∀ i, (A i).card ≠ k from fun i => by have := large i; omega]
  have wt := surplus_decomposition A (necessary G A n dis size lo hi hall)
  rw [vanish 6 (by decide),vanish 7 (by decide)] at wt
  change (∑ i, (A i).card) = 42 + a + 2*b + 3*c + 4*0 + 5*0 at wt
  have excluded : ¬(a = 3 ∧ b = 0 ∧ c = 1) := by
    rintro ⟨ha,hb,hc⟩
    exact RamseyExtra.no_three_triples_and_five G A n dis size hall (by omega) ha hc
  have table : ∀ (a : Fin 8) (b : Fin 4) (c : Fin 3), 4 ≤ a.val+b.val+c.val →
      ¬(a.val = 3 ∧ b.val = 0 ∧ c.val = 1) →
      (a.val+2*b.val+3*c.val=6 → [a.val,b.val,c.val] ∈ left48) ∧
      (a.val+2*b.val+3*c.val=7 → [a.val,b.val,c.val] ∈ left49) := by decide +kernel
  have tested := table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ cap excluded
  dsimp only at tested
  by_cases h : (∑ i, (A i).card) = 48
  · exact Or.inl ⟨h,tested.1 (by omega)⟩
  · exact Or.inr ⟨by omega,tested.2 (by omega)⟩
end RamseyRowCertificate

open Finset SimpleGraph RamseyPalette
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H2_R1.H1 := by
  classical
  intro G A n dis size lo hi hall
  have neigh (i) : Gᶜ.IsClique (G.neighborFinset i) := by simpa using n i
  obtain ⟨a,b,ab,ca,cb,one⟩ := frame_pair G A (by simp) neigh dis size hall lo hi
  have stable (c : Color) : Gᶜ.IsClique (fiber A c) := by
    intro x hx y hy ne
    exact ⟨ne,fun h => Finset.disjoint_left.mp (dis x y h) (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩
  have bound := RamseyShape.pair_bound G A n dis size lo hi hall
  refine ⟨?_,bound,RamseyRowCertificate.nine_profiles G A n dis size lo hi hall bound⟩
  exact ⟨a,b,ab,ca,cb,one,matching G _ _ (stable a) (stable b) ca cb
    (fun s hs => (hall s hs).trans (card_le_univ _))⟩
