import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Four-color counting for the minimum-support-two branch of R(3,8)

For each of the 35 four-color subsets, count the vertices whose support
is contained in it. An independent set among them has size at most four
if no Hall witness exists. An edge contributes to at most one such subset,
and only when both endpoint supports have size two. Comparing these counts
leaves total support at least 47. At equality the size-two vertices use
all five neighbors on other size-two vertices. Five of those neighbors
and three size-three vertices sharing a color give an independent eight.
-/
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


theorem weight_lower (G : SimpleGraph V) (A : V → Finset Color) (order : Fintype.card V = 21)
    (neigh : ∀ i, Gᶜ.IsClique (G.neighborFinset i))
    (dis : ∀ i j, G.Adj i j → Disjoint (A i) (A j))
    (size : ∀ i, 2 ≤ (A i).card)
    (hall : ∀ s : Finset V, Gᶜ.IsClique s → s.card ≤ (s.biUnion A).card) :
    48 ≤ ∑ i, (A i).card := by
  classical
  by_contra! low
  let p (i : V) : ℕ := if (A i).card = 2 then 5 else 0
  let q (i : V) : ℕ := if 4 ≤ (A i).card then 1 else 0
  have point (i) : pureDegree G A i ≤ p i := by
    by_cases h : (A i).card = 2
    · have h' := card_le_card (filter_subset (fun j => (A j).card = 2) (G.neighborFinset i))
      rw [G.card_neighborFinset_eq_degree] at h'
      have cap := degree_bound G A neigh dis hall i
      simpa [pureDegree,p,h] using (show ((G.neighborFinset i).filter _).card ≤ 5 from by omega)
    · simp [pureDegree,p,h]
  have s1 := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  have s2 := arcs_cap G A dis size
  have s3 := palette_bound G A hall
  have w : (∑ i, (29 + p i + q i)) ≤ ∑ i, (7 * (A i).card + 2 * incid (A i)) :=
    sum_le_sum (fun i _ => weight_table _ (size i))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, order,
    nsmul_eq_mul, ← Finset.mul_sum] at w
  have total : (∑ i, (A i).card) = 47 := by omega
  have tight : (∑ i, pureDegree G A i) = ∑ i, p i := by omega
  have zero : (∑ i, q i) = 0 := by omega
  have small (i : V) : (A i).card ≤ 3 := by
    have le := Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ i)
    by_contra! fail
    have eq : q i = 1 := if_pos fail
    omega
  have tight_at (i : V) : pureDegree G A i = p i := by
    by_contra! ne
    have lt := lt_of_le_of_ne (point i) ne
    have := Finset.sum_lt_sum (s := univ) (fun j _ => point j) ⟨i,mem_univ i,lt⟩
    omega
  have full (i : V) (h : (A i).card = 2) :
      G.degree i = 5 ∧ ∀ j, G.Adj i j → (A j).card = 2 := by
    have five : ((G.neighborFinset i).filter (fun j => (A j).card = 2)).card = 5 := by
      simpa [pureDegree,p,h] using tight_at i
    have sub := filter_subset (fun j => (A j).card = 2) (G.neighborFinset i)
    have le := card_le_card sub
    have cap := degree_bound G A neigh dis hall i
    rw [G.card_neighborFinset_eq_degree] at le
    have deg : G.degree i = 5 := by omega
    have same := Finset.eq_of_subset_of_card_le sub (by rw [five,G.card_neighborFinset_eq_degree,deg])
    refine ⟨deg,?_⟩
    intro j adj
    have mem : j ∈ (G.neighborFinset i).filter (fun k => (A k).card = 2) := by
      rw [same]
      exact (G.mem_neighborFinset i j).mpr adj
    exact (mem_filter.mp mem).2
  let triples := univ.filter (fun i => (A i).card = 3)
  have decomp (i : V) : (A i).card = 2 + (if (A i).card = 3 then 1 else 0) := by
    have := size i; have := small i; split <;> omega
  have sides := Finset.sum_congr (s₁ := univ) rfl (fun i _ => decomp i)
  have count : triples.card = 5 := by
    rw [Finset.sum_add_distrib, Finset.sum_boole] at sides
    simp only [Finset.sum_const, card_univ, order, nsmul_eq_mul, Nat.cast_id] at sides
    change (univ.filter (fun i => (A i).card = 3)).card = 5
    omega
  have exists_pair : ∃ v, (A v).card = 2 := by
    by_contra! fail
    have le : (∑ _ : V, 3) ≤ ∑ i, (A i).card :=
      Finset.sum_le_sum fun i _ => by have := size i; have := fail i; omega
    simp [order] at le
    omega
  obtain ⟨v,hv⟩ := exists_pair
  have triple_sum : (∑ c : Color, (triples.filter (fun i => c ∈ A i)).card) = ∑ i ∈ triples, (A i).card := by
    simp only [count_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp
  have weight : (∑ i ∈ triples, (A i).card) = 15 := by
    calc _ = ∑ _i ∈ triples, 3 := sum_congr rfl fun i hi => (mem_filter.mp hi).2
         _ = 15 := by simp [count]
  obtain ⟨c,hc⟩ : ∃ c : Color, 3 ≤ (triples.filter (fun i => c ∈ A i)).card := by
    by_contra! fail
    have le : (∑ c : Color, (triples.filter (fun i => c ∈ A i)).card) ≤ ∑ _c : Color, 2 :=
      sum_le_sum fun c _ => by have := fail c; omega
    simp at le
    omega
  let X := G.neighborFinset v
  let Y := triples.filter (fun i => c ∈ A i)
  have px {x} (hx : x ∈ X) : (A x).card = 2 := (full v hv).2 x ((G.mem_neighborFinset v x).mp hx)
  have ty {y} (hy : y ∈ Y) : (A y).card = 3 := (mem_filter.mp (mem_filter.mp hy).1).2
  have separated : Disjoint X Y := Finset.disjoint_left.mpr fun x hx hy => by
    have := px hx; have := ty hy; omega
  have cross {x y} (hx : x ∈ X) (hy : y ∈ Y) : Gᶜ.Adj x y := by
    refine ⟨fun h => Finset.disjoint_left.mp separated hx (h ▸ hy),fun adj => ?_⟩
    have := (full x (px hx)).2 y adj; have := ty hy; omega
  have independent : Gᶜ.IsClique (↑(X ∪ Y) : Set V) := by
    intro x hx y hy ne
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact neigh v hx hy ne
    · exact cross hx hy
    · exact (cross hy hx).symm
    · exact ⟨ne,fun h => Finset.disjoint_left.mp (dis x y h) (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩
  have hh := (hall _ independent).trans (Finset.card_le_univ _)
  rw [card_union_of_disjoint separated, Fintype.card_fin] at hh
  have x5 : X.card = 5 := (G.card_neighborFinset_eq_degree v).trans (full v hv).1
  change 3 ≤ Y.card at hc
  omega


end RamseyPalette

open Finset SimpleGraph

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1.H1 := by
  classical
  intro F A B D two tri ind dis marked size total
  by_contra! fails
  let L : Option (Fin 20) → Finset (Fin 7) := fun i => i.elim D A
  let r : Option (Fin 20) → Option (Fin 20) → Prop
    | none, none => False
    | none, some b => b ∈ B
    | some a, none => a ∈ B
    | some a, some b => F.Adj a b
  let G : SimpleGraph (Option (Fin 20)) :=
    { Adj := r
      symm := ⟨by rintro (_|a) (_|b) h <;> first | exact h | exact F.adj_symm h⟩
      loopless := ⟨by rintro (_|a) <;> first | exact id | exact F.loopless.irrefl a⟩ }
  have inside {i j : Fin 20} (hi : i ∈ B) (hj : j ∈ B) (h : F.Adj i j) : False :=
    (ind hi hj h.ne).2 h
  have triangle (a b c : Option (Fin 20)) (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False := by
    cases a <;> cases b <;> cases c
    · exact ab
    · exact ab
    · exact ac
    · exact inside ab ac bc
    · exact bc
    · exact inside ab bc ac
    · exact inside ac bc ab
    · exact F.isIndepSet_neighborSet_of_triangleFree tri _ ab ac (show F.Adj _ _ from bc).ne bc
  have neigh (v) : Gᶜ.IsClique (G.neighborFinset v) := by
    intro x hx y hy ne
    exact ⟨ne,triangle v x y ((G.mem_neighborFinset v x).mp hx) ((G.mem_neighborFinset v y).mp hy)⟩
  have links (i j) (h : G.Adj i j) : Disjoint (L i) (L j) := by
    cases i <;> cases j <;> first | exact False.elim h | exact (marked _ h).symm | exact marked _ h | exact dis _ _ h
  have low (i) : 2 ≤ (L i).card := by cases i <;> first | exact two.ge | exact size _
  have hall (s : Finset (Option (Fin 20))) (hs : Gᶜ.IsClique s) : s.card ≤ (s.biUnion L).card := by
    let J := s.eraseNone
    have ji : Fᶜ.IsClique J := by
      intro i hi j hj ne
      exact ⟨ne,(hs (Finset.mem_eraseNone.mp hi) (Finset.mem_eraseNone.mp hj) (fun h => ne (Option.some.inj h))).2⟩
    have sub : J.biUnion A ⊆ s.biUnion L := by
      intro c hc
      obtain ⟨i,hi,hc⟩ := Finset.mem_biUnion.mp hc
      exact Finset.mem_biUnion.mpr ⟨some i,Finset.mem_eraseNone.mp hi,hc⟩
    have bad := fails J ji
    by_cases hn : none ∈ s
    · have dj : Disjoint J B := Finset.disjoint_left.mpr fun i hi hb =>
        (hs hn (Finset.mem_eraseNone.mp hi) (by simp)).2 hb
      have subD : D ⊆ s.biUnion L := fun c hc => Finset.mem_biUnion.mpr ⟨none,hn,hc⟩
      have le := card_le_card (Finset.union_subset sub subD)
      have js : J.card = s.card - 1 := Finset.card_eraseNone_of_mem hn
      have pos := Finset.card_pos.mpr ⟨none,hn⟩
      have outside := bad.2 dj
      omega
    · have js : J.card = s.card := Finset.card_eraseNone_of_not_mem hn
      exact js ▸ (bad.1.trans (card_le_card sub))
  have strong := RamseyPalette.weight_lower G L (by simp) neigh links low hall
  rw [univ_option, Finset.sum_insertNone] at strong
  change 48 ≤ D.card + ∑ i, (A i).card at strong
  omega

