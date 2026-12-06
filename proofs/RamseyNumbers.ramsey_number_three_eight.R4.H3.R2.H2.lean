import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2
import Mathlib

/-!
In the degree-seven root reduction, add an isolated vertex with all seven
labels. The other vertices keep their supports in the root neighborhood.
Hall's inequality forces adjacency from a singleton to each row whose
support lies in its pair-link labels. Triangle-freeness makes those rows an
independent set, which bounds the label-pair patterns.
The remaining patterns are covered by permutations of labels and rows, then
excluded by kernel-checked resolution.

The double-counting and relabeling helpers come from the R(3,8) uniform and
rooted pair-support proofs in this project. The singleton support instances,
permutation tables and resolution traces were generated specifically for this
proof. The kernel checks each certificate and all required table coverage.
-/

open Finset SimpleGraph

namespace UniformSupports

private def triples : Finset (Finset (Fin 7)) :=
  (univ : Finset (Fin 7)).powersetCard 3

-- Weight triples meeting a fixed pair in zero, one, or two points by 2, 0, 6.
private def weight (p t : Finset (Fin 7)) : ℕ :=
  if p ⊆ t then 6 else if Disjoint p t then 2 else 0

set_option maxRecDepth 10000 in
private theorem weight_total :
    ∀ p : Finset (Fin 7), p.card = 2 → ∑ t ∈ triples, weight p t = 50 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem weight_pair :
    ∀ p q : Finset (Fin 7), p.card = 2 → q.card = 2 →
      ∑ t ∈ triples, (if q ⊆ t then weight p t else 0) = (if p = q then 30 else 6) := by
  decide +kernel

/-- A Hall inequality on independent sets forces 21 two-point supports on seven points
to be distinct. For each chosen pair the weighted triple count isolates its multiplicity. -/
theorem pair_injective
    (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (numPairs : 18 ≤ (univ.filter (fun i : Fin 21 => (P i).card = 2)).card)
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) :
    Set.InjOn P {i | (P i).card = 2} := by
  classical
  let pairs := univ.filter (fun i : Fin 21 => (P i).card = 2)
  let inside (t : Finset (Fin 7)) := pairs.filter (fun i => P i ⊆ t)
  have cap (t : Finset (Fin 7)) (ht : t ∈ triples) : (inside t).card ≤ 3 := by
    have ht3 : t.card = 3 := (mem_powersetCard.mp ht).2
    have clique : Gᶜ.IsClique (inside t) := by
      intro i hi j hj ne
      refine ⟨ne, fun adj => ?_⟩
      have hsubset : P i ∪ P j ⊆ t :=
        union_subset (mem_filter.mp hi).2 (mem_filter.mp hj).2
      have count := card_le_card hsubset
      have si : (P i).card = 2 := (mem_filter.mp (mem_filter.mp hi).1).2
      have sj : (P j).card = 2 := (mem_filter.mp (mem_filter.mp hj).1).2
      rw [card_union_of_disjoint (apart i j adj), si, sj, ht3] at count
      omega
    have cover : (inside t).biUnion P ⊆ t := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hi).2 hxi
    exact (hall _ clique).trans (ht3 ▸ card_le_card cover)
  intro i sizeI j _ same
  change (P i).card = 2 at sizeI
  by_contra ne
  let p := P i
  let copies := univ.filter (fun k : Fin 21 => P k = p)
  have two : 2 ≤ copies.card := by
    have sub : {i, j} ⊆ copies := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      · exact mem_filter.mpr ⟨mem_univ _, same.symm⟩
    simpa [ne] using card_le_card sub
  have bound : ∑ t ∈ triples, (inside t).card * weight p t ≤ 150 := by
    calc
      _ ≤ ∑ t ∈ triples, 3 * weight p t :=
        sum_le_sum fun t ht => Nat.mul_le_mul_right _ (cap t ht)
      _ = 150 := by rw [← Finset.mul_sum, weight_total p sizeI]
                    decide
  have count : ∑ t ∈ triples, (inside t).card * weight p t = 6 * pairs.card + 24 * copies.card := by
    calc
      _ = ∑ t ∈ triples, ∑ k ∈ pairs, if P k ⊆ t then weight p t else 0 := by
        apply sum_congr rfl
        intro t _
        rw [← sum_filter]
        simp [inside]
      _ = ∑ k ∈ pairs, ∑ t ∈ triples, if P k ⊆ t then weight p t else 0 :=
        sum_comm
      _ = ∑ k ∈ pairs, (6 + if P k = p then 24 else 0) := by
        apply sum_congr rfl
        intro k hk
        rw [weight_pair p (P k) sizeI (mem_filter.mp hk).2]
        by_cases h : P k = p
        · simp [h]
        · have hr : p ≠ P k := Ne.symm h
          simp [h, hr]
      _ = 6 * pairs.card + 24 * copies.card := by
        have hf : pairs.filter (fun k => P k = p) = copies := by
          ext k
          simp only [pairs, copies, mem_filter, mem_univ, true_and]
          exact and_iff_right_of_imp (fun eq => eq.symm ▸ (show p.card = 2 from sizeI))
        rw [sum_add_distrib, ← sum_filter]
        simp [hf, Nat.mul_comm]
  change 18 ≤ pairs.card at numPairs
  omega

theorem injective
    (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (size : ∀ i, (P i).card = 2)
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) :
    Function.Injective P := by
  have count : 18 ≤ (univ.filter (fun i : Fin 21 => (P i).card = 2)).card := by simp [size]
  exact fun i j eq => pair_injective G P count apart hall (size i) (size j) eq

private theorem set_card : Fintype.card {p : Finset (Fin 7) // p.card = 2} = 21 := by
  decide +kernel

/-- Transport the uniformly supported case to any fixed enumeration of all pairs. -/
theorem relabel
    (U : Fin 21 → Finset (Fin 7)) (u_size : ∀ i, (U i).card = 2)
    (u_inj : Function.Injective U)
    (impossible : ∀ (G : SimpleGraph (Fin 21)), G.CliqueFree 3 →
      (∀ i j, G.Adj i j → Disjoint (U i) (U j)) →
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion U).card) → False)
    (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (tri : G.CliqueFree 3) (p_size : ∀ i, (P i).card = 2)
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) : False := by
  classical
  let toEquiv (Q : Fin 21 → Finset (Fin 7)) (sz : ∀ i, (Q i).card = 2)
      (inj : Function.Injective Q) : Fin 21 ≃ {p : Finset (Fin 7) // p.card = 2} :=
    Equiv.ofBijective (fun i => ⟨Q i, sz i⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ eq => inj (congrArg Subtype.val eq), by rw [Fintype.card_fin, set_card]⟩)
  let e := (toEquiv U u_size u_inj).trans
    (toEquiv P p_size (injective G P p_size apart hall)).symm
  have agrees (i : Fin 21) : P (e i) = U i := by
    exact congrArg Subtype.val
      ((toEquiv P p_size (injective G P p_size apart hall)).apply_symm_apply
        (toEquiv U u_size u_inj i))
  apply impossible (G.comap e) (CliqueFree.comap (SimpleGraph.Embedding.comap e.toEmbedding G).isContained tri)
  · intro i j adj
    simpa only [agrees] using apart (e i) (e j) adj
  · intro I free
    have independent : Gᶜ.IsClique (I.map e.toEmbedding) := by
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact ⟨ne, (free hi hj (fun eq => ne (congrArg e eq))).2⟩
    have covered : (I.map e.toEmbedding).biUnion P = I.biUnion U := by
      ext a
      simp only [mem_biUnion, mem_map]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, ha⟩
        exact ⟨i, hi, agrees i ▸ ha⟩
      · rintro ⟨i, hi, ha⟩
        exact ⟨e i, ⟨i, hi, rfl⟩, (agrees i).symm ▸ ha⟩
    simpa only [card_map, covered] using hall _ independent

end UniformSupports

namespace OMA.Ramsey38.Resolution

abbrev Clause := Nat × Nat
abbrev Step := Nat × Nat × Nat

def Sat (a : Nat → Bool) (c : Clause) : Prop :=
  ∃ v, (c.1.testBit v = true ∧ a v = true) ∨ (c.2.testBit v = true ∧ a v = false)

private def bit (v : Nat) := Nat.shiftLeft 1 v

private theorem testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private def clear (x v : Nat) : Nat := x ^^^ (x &&& bit v)

private theorem clear_of_ne (x v w : Nat) (h : v ≠ w) :
    (clear x v).testBit w = x.testBit w := by
  rw [clear, Nat.testBit_xor, Nat.testBit_and, testBit_bit, decide_eq_false h]
  simp

def resolvent (v : Nat) (p q : Clause) : Clause :=
  (Nat.lor (clear p.1 v) q.1, Nat.lor p.2 (clear q.2 v))

theorem resolution (a : Nat → Bool) (v : Nat) (p q : Clause)
    (hp : Sat a p) (hq : Sat a q) : Sat a (resolvent v p q) := by
  cases hv : a v
  · obtain ⟨w, h | h⟩ := hp
    · have hne : v ≠ w := fun e => by rw [e, h.2] at hv; cases hv
      exact ⟨w, Or.inl ⟨by simp [resolvent, Nat.testBit_or, clear_of_ne _ _ _ hne, h.1], h.2⟩⟩
    · exact ⟨w, Or.inr ⟨by simp [resolvent, Nat.testBit_or, h.1], h.2⟩⟩
  · obtain ⟨w, h | h⟩ := hq
    · exact ⟨w, Or.inl ⟨by simp [resolvent, Nat.testBit_or, h.1], h.2⟩⟩
    · have hne : v ≠ w := fun e => by rw [e, h.2] at hv; cases hv
      exact ⟨w, Or.inr ⟨by simp [resolvent, Nat.testBit_or, clear_of_ne _ _ _ hne, h.1], h.2⟩⟩

inductive IndexTree where
  | leaf (v : Clause)
  | node (left right : IndexTree)

def IndexTree.make (base : Clause) : Nat → IndexTree
  | 0 => .leaf base
  | d + 1 => let sub := IndexTree.make base d; .node sub sub

def IndexTree.get : IndexTree → Nat → Clause
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)

def IndexTree.set : IndexTree → Nat → Clause → IndexTree
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)

def IndexTree.All (P : Clause → Prop) : IndexTree → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P

private theorem IndexTree.make_all {P : Clause → Prop} {x : Clause} (hx : P x) :
    ∀ d, (IndexTree.make x d).All P
  | 0 => hx
  | d + 1 => ⟨IndexTree.make_all hx d, IndexTree.make_all hx d⟩

private theorem IndexTree.get_all {P : Clause → Prop} :
    ∀ (t : IndexTree), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold IndexTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _

private theorem IndexTree.set_all {P : Clause → Prop} :
    ∀ (t : IndexTree), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold IndexTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩

def load (t : IndexTree) (id : Nat) (cs : List Clause) : IndexTree :=
  match cs with
  | [] => t
  | c :: rest => load (t.set id c) (id + 1) rest

private theorem load_all {a : Nat → Bool} :
    ∀ (cs : List Clause) (t : IndexTree) (id : Nat),
      t.All (Sat a) → (∀ c ∈ cs, Sat a c) → (load t id cs).All (Sat a)
  | [], _, _, ht, _ => ht
  | c :: rest, t, id, ht, hcs =>
    load_all rest (t.set id c) (id + 1) (t.set_all ht id c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))

def execute (t : IndexTree) (id : Nat) (steps : List Step) : IndexTree :=
  match steps with
  | [] => t
  | (l, r, v) :: rest => execute (t.set id (resolvent v (t.get l) (t.get r))) (id + 1) rest

private theorem execute_all {a : Nat → Bool} :
    ∀ (steps : List Step) (t : IndexTree) (id : Nat),
      t.All (Sat a) → (execute t id steps).All (Sat a)
  | [], _, _, ht => ht
  | (l,r,v) :: rest, t, id, ht =>
    execute_all rest (t.set id _) (id + 1)
      (t.set_all ht id _ (resolution a v _ _ (t.get_all ht l) (t.get_all ht r)))

private def base : Clause := (1, 1)

private theorem base_sat (a : Nat → Bool) : Sat a base := by
  cases h : a 0
  · exact ⟨0, Or.inr ⟨rfl, h⟩⟩
  · exact ⟨0, Or.inl ⟨rfl, h⟩⟩

def verify (depth : Nat) (cs : List Clause) (steps : List Step) (last : Nat) : Bool :=
  let t := load (IndexTree.make base depth) 0 cs
  (execute t cs.length steps).get last == (0, 0)

theorem verify_sound (a : Nat → Bool) (depth : Nat) (cs : List Clause)
    (steps : List Step) (last : Nat) (hc : ∀ c ∈ cs, Sat a c)
    (h : verify depth cs steps last = true) : False := by
  let t := load (IndexTree.make base depth) 0 cs
  have ht := load_all cs (IndexTree.make base depth) 0 (IndexTree.make_all (base_sat a) depth) hc
  have ex := (execute t cs.length steps).get_all (execute_all steps t cs.length ht) last
  have eq : (execute t cs.length steps).get last = (0, 0) := beq_iff_eq.mp h
  rw [eq] at ex
  obtain ⟨v, h | h⟩ := ex <;> simp at h

end OMA.Ramsey38.Resolution

namespace OMA.Ramsey38.Resolution

open Finset SimpleGraph

def edgeVariable (i j : Fin 21) : Nat := i.val * 21 + j.val

def adjacency (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj] (t : Nat) : Bool :=
  decide (G.Adj (Fin.ofNat 21 (t / 21)) (Fin.ofNat 21 (t % 21)))

theorem adjacency_var (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj] (i j : Fin 21) :
    adjacency G (edgeVariable i j) = decide (G.Adj i j) := by
  have hi : Fin.ofNat 21 ((i.val * 21 + j.val) / 21) = i := by
    apply Fin.ext
    change ((i.val * 21 + j.val) / 21) % 21 = i.val
    omega
  have hj : Fin.ofNat 21 ((i.val * 21 + j.val) % 21) = j := by
    apply Fin.ext
    change ((i.val * 21 + j.val) % 21) % 21 = j.val
    omega
  simp only [adjacency, edgeVariable, hi, hj]

inductive GraphClause where
  | triangle (i j k : Fin 21)
  | hall (vertices : Finset (Fin 21)) (mask : Nat)

def GraphClause.interpret : GraphClause → Clause
  | .triangle i j k => (0, bit (edgeVariable i j) ||| bit (edgeVariable i k) ||| bit (edgeVariable j k))
  | .hall _ mask => (mask, 0)

def GraphClause.valid (P : Fin 21 → Finset (Fin 7)) : GraphClause → Prop
  | .triangle _ _ _ => True
  | .hall S mask => (S.biUnion P).card < S.card ∧
      ∀ i j : S, i.val < j.val → Disjoint (P i) (P j) → mask.testBit (edgeVariable i j) = true

instance (P : Fin 21 → Finset (Fin 7)) (c : GraphClause) : Decidable (c.valid P) := by
  cases c <;> unfold GraphClause.valid <;> infer_instance

private theorem no_independent_has_edge (G : SimpleGraph (Fin 21)) (S : Finset (Fin 21))
    (noInd : ¬ Gᶜ.IsClique S) : ∃ i j : S, i.val < j.val ∧ G.Adj i j := by
  classical
  by_contra! noEdge
  apply noInd
  intro i hi j hj hne
  refine ⟨hne, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact noEdge ⟨i, hi⟩ ⟨j, hj⟩ hlt
  · exact fun e => noEdge ⟨j, hj⟩ ⟨i, hi⟩ hgt e.symm

theorem GraphClause.sound (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj]
    (P : Fin 21 → Finset (Fin 7)) (c : GraphClause)
    (tri : G.CliqueFree 3) (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ J : Finset (Fin 21), Gᶜ.IsClique J → J.card ≤ (J.biUnion P).card)
    (hc : c.valid P) : Sat (adjacency G) c.interpret := by
  cases c with
  | triangle i j k =>
    by_cases eij : G.Adj i j
    · by_cases eik : G.Adj i k
      · have ejk : ¬ G.Adj j k := fun e =>
          G.isIndepSet_neighborSet_of_triangleFree tri i eij eik e.ne e
        exact ⟨edgeVariable j k, Or.inr ⟨by simp [interpret, Nat.testBit_or, testBit_bit],
          (adjacency_var G j k).trans (decide_eq_false ejk)⟩⟩
      · exact ⟨edgeVariable i k, Or.inr ⟨by simp [interpret, Nat.testBit_or, testBit_bit],
          (adjacency_var G i k).trans (decide_eq_false eik)⟩⟩
    · exact ⟨edgeVariable i j, Or.inr ⟨by simp [interpret, Nat.testBit_or, testBit_bit],
        (adjacency_var G i j).trans (decide_eq_false eij)⟩⟩
  | hall S mask =>
    have hc' : (S.biUnion P).card < S.card ∧
        ∀ i j : S, i.val < j.val → Disjoint (P i) (P j) → mask.testBit (edgeVariable i j) = true := hc
    obtain ⟨i, j, hlt, e⟩ := no_independent_has_edge G S (fun h => (Nat.not_le_of_gt hc'.1) (hall S h))
    exact ⟨edgeVariable i j, Or.inl ⟨hc'.2 i j hlt (dis i j e),
      (adjacency_var G i j).trans (decide_eq_true e)⟩⟩

def checkInputs (P : Fin 21 → Finset (Fin 7)) (clauses : List GraphClause) : Bool :=
  clauses.all (fun c => decide (c.valid P))

theorem graph_unsat (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (tri : G.CliqueFree 3) (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ J : Finset (Fin 21), Gᶜ.IsClique J → J.card ≤ (J.biUnion P).card)
    (depth : Nat) (clauses : List GraphClause) (steps : List Step) (last : Nat)
    (hc : checkInputs P clauses = true)
    (h : verify depth (clauses.map GraphClause.interpret) steps last = true) : False := by
  classical
  apply verify_sound (adjacency G) depth _ steps last _ h
  intro c hmem
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hmem
  exact row.sound G P tri dis hall
    (of_decide_eq_true (List.all_eq_true.mp hc row hrow))

end OMA.Ramsey38.Resolution

namespace OMA.Ramsey38.Profile

open Finset SimpleGraph
open scoped BigOperators

def pairUniverse : Finset (Finset (Fin 7)) := (Finset.univ : Finset (Fin 7)).powersetCard 2
def pairRows (P : Fin 21 → Finset (Fin 7)) : Finset (Fin 21) :=
  Finset.univ.filter (fun i => (P i).card = 2)

theorem pairUniverse_card : pairUniverse.card = 21 := by decide +kernel

theorem pairUniverse_mem (S : Finset (Fin 7)) :
    S ∈ pairUniverse ↔ S.card = 2 := by
  simp [pairUniverse, Finset.mem_powersetCard]

theorem pairRows_mem (P : Fin 21 → Finset (Fin 7)) (i : Fin 21) :
    i ∈ pairRows P ↔ (P i).card = 2 := by
  simp [pairRows]

theorem pair_image_subset (P : Fin 21 → Finset (Fin 7)) :
    (pairRows P).image P ⊆ pairUniverse := by
  intro s hs
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
  exact (pairUniverse_mem _).mpr ((pairRows_mem P i).mp hi)

theorem permutation_extension {n : Nat} (f : Fin n → Fin 7)
    (hf : Function.Injective f) (bound : n ≤ 7) :
    ∃ σ : Equiv.Perm (Fin 7), ∀ i, σ (f i) = Fin.castLE bound i := by
  exact Equiv.Perm.exists_extending_pair f (Fin.castLE bound) hf
    (fun _ _ e => Fin.ext (congrArg (fun x : Fin 7 => x.val) e))

def missingQuad : Finset (Finset (Fin 7)) := {{0,1}}
def missingTriples (apart : Bool) : Finset (Finset (Fin 7)) :=
  if apart then {{0,1}, {2,3}} else {{0,1}, {0,2}}

theorem normalize_one (Q : Finset (Fin 7)) (hq : Q.card = 2) :
    ∃ σ : Equiv.Perm (Fin 7), Q.map σ.toEmbedding = {0,1} := by
  obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp hq
  have inj : Function.Injective (![a,b] : Fin 2 → Fin 7) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨σ, hσ⟩ := permutation_extension ![a,b] inj (by decide : 2 ≤ 7)
  have ha : σ a = 0 := hσ 0
  have hb : σ b = 1 := hσ 1
  exact ⟨σ, by simp [ha, hb]⟩

theorem normalize_two (Q R : Finset (Fin 7))
    (hq : Q.card = 2) (hr : R.card = 2) (ne : Q ≠ R) :
    ∃ apart : Bool, ∃ σ : Equiv.Perm (Fin 7),
      ({Q, R} : Finset (Finset (Fin 7))).image (fun x => x.map σ.toEmbedding) =
        missingTriples apart := by
  classical
  by_cases h : Disjoint Q R
  · obtain ⟨a,b,nab,rfl⟩ := card_eq_two.mp hq
    obtain ⟨c,d,ncd,rfl⟩ := card_eq_two.mp hr
    have cross (x : Fin 7) (hx : x ∈ ({a,b} : Finset (Fin 7)))
        (y : Fin 7) (hy : y ∈ ({c,d} : Finset (Fin 7))) : x ≠ y :=
      fun e => Finset.disjoint_left.mp h hx (e.symm ▸ hy)
    have nac : a ≠ c := cross a (by simp) c (by simp)
    have nad : a ≠ d := cross a (by simp) d (by simp)
    have nbc : b ≠ c := cross b (by simp) c (by simp)
    have nbd : b ≠ d := cross b (by simp) d (by simp)
    have inj : Function.Injective (![a,b,c,d] : Fin 4 → Fin 7) := by
      intro i j e
      fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨σ, hσ⟩ := permutation_extension ![a,b,c,d] inj (by decide : 4 ≤ 7)
    have ha : σ a = 0 := hσ 0
    have hb : σ b = 1 := hσ 1
    have hc : σ c = 2 := hσ 2
    have hd : σ d = 3 := hσ 3
    exact ⟨true, σ, by simp [missingTriples, ha, hb, hc, hd]⟩
  · obtain ⟨a, haq, har⟩ := Finset.not_disjoint_iff.mp h
    have qc : (Q.erase a).card = 1 := by rw [card_erase_of_mem haq, hq]
    have rc : (R.erase a).card = 1 := by rw [card_erase_of_mem har, hr]
    obtain ⟨b, hb⟩ := card_eq_one.mp qc
    obtain ⟨c, hc⟩ := card_eq_one.mp rc
    have eqQ : Q = {a,b} := (insert_erase haq).symm.trans (congrArg (insert a) hb)
    have eqR : R = {a,c} := (insert_erase har).symm.trans (congrArg (insert a) hc)
    have nab : a ≠ b := fun eq => (notMem_erase a Q) (by rw [hb, eq]; simp)
    have nac : a ≠ c := fun eq => (notMem_erase a R) (by rw [hc, eq]; simp)
    have nbc : b ≠ c := fun e => ne (eqQ.trans (e.symm ▸ eqR.symm))
    have inj : Function.Injective (![a,b,c] : Fin 3 → Fin 7) := by
      intro i j e
      fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨σ, hσ⟩ := permutation_extension ![a,b,c] inj (by decide : 3 ≤ 7)
    have ha : σ a = 0 := hσ 0
    have hb : σ b = 1 := hσ 1
    have hc : σ c = 2 := hσ 2
    exact ⟨false, σ, by simp [eqQ, eqR, missingTriples, ha, hb, hc]⟩


theorem remap_pairs (P : Fin 21 → Finset (Fin 7))
    (σ : Equiv.Perm (Fin 7)) (M : Finset (Finset (Fin 7)))
    (h : (pairRows P).image P = pairUniverse \ M) :
    (pairRows (fun i => (P i).map σ.toEmbedding)).image (fun i => (P i).map σ.toEmbedding) =
      pairUniverse \ M.image (fun s => s.map σ.toEmbedding) := by
  let f := σ.finsetCongr
  have fU : pairUniverse.image f = pairUniverse := by
    ext u
    constructor
    · intro hu
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      simpa [f, pairUniverse_mem] using (pairUniverse_mem _).mp hp
    · intro hu
      refine mem_image.mpr ⟨f.symm u, ?_, f.apply_symm_apply u⟩
      simpa [f, pairUniverse_mem] using (pairUniverse_mem _).mp hu
  have rows : pairRows (fun i => (P i).map σ.toEmbedding) = pairRows P := by
    ext i
    simp [pairRows_mem]
  rw [rows]
  change (pairRows P).image (f ∘ P) = pairUniverse \ M.image f
  rw [← image_image, h, image_sdiff _ _ f.injective, fU]

theorem match_rows
    (V Q : Fin 21 → Finset (Fin 7)) (S : Finset (Finset (Fin 7)))
    (vpairs : (pairRows V).image V = S)
    (qpairs : ∀ i, i ∈ pairRows Q → Q i ∈ S)
    (qinj : Set.InjOn Q ↑(pairRows Q))
    (extras : Fin 21 → Fin 21)
    (agreeE : ∀ i, i ∉ pairRows Q → V (extras i) = Q i)
    (extraInj : ∀ i j, i ∉ pairRows Q → j ∉ pairRows Q → extras i = extras j → i = j) :
    ∃ g : Fin 21 ↪ Fin 21, ∀ i, V (g i) = Q i := by
  classical
  have agreeP (i : Fin 21) (hi : i ∈ pairRows Q) : ∃ j, V j = Q i := by
    obtain ⟨j, -, e⟩ := mem_image.mp (vpairs.symm ▸ qpairs i hi)
    exact ⟨j,e⟩
  let g (i : Fin 21) := if hi : i ∈ pairRows Q then (agreeP i hi).choose else extras i
  have rowAgreement (i : Fin 21) : V (g i) = Q i := by
    by_cases hi : i ∈ pairRows Q
    · simpa only [g, dif_pos hi] using (agreeP i hi).choose_spec
    · simpa only [g, dif_neg hi] using agreeE i hi
  refine ⟨⟨g, ?_⟩, rowAgreement⟩
  intro i j h
  have eqV := congrArg V h
  rw [rowAgreement, rowAgreement] at eqV
  have hm : i ∈ pairRows Q ↔ j ∈ pairRows Q := by simp [pairRows_mem, eqV]
  by_cases hi : i ∈ pairRows Q
  · exact qinj hi (hm.mp hi) eqV
  · have hj := mt hm.mpr hi
    exact extraInj i j hi hj (by simpa only [g, dif_neg hi, dif_neg hj] using h)


theorem missing_data (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (count : 18 ≤ (pairRows P).card) :
    ∃ M : Finset (Finset (Fin 7)), M ⊆ pairUniverse ∧
      M.card = 21 - (pairRows P).card ∧ (pairRows P).image P = pairUniverse \ M := by
  have hi : Set.InjOn P ↑(pairRows P) := by
    intro i hi j hj e
    exact UniformSupports.pair_injective G P count dis hall
      ((pairRows_mem P i).mp hi) ((pairRows_mem P j).mp hj) e
  have sub := pair_image_subset P
  refine ⟨pairUniverse \ (pairRows P).image P, sdiff_subset, ?_, (Finset.sdiff_sdiff_eq_self sub).symm⟩
  rw [card_sdiff_of_subset sub, pairUniverse_card, card_image_of_injOn hi]


end OMA.Ramsey38.Profile

namespace OMA.Ramsey38.RootedH2
open Finset SimpleGraph

theorem relabel
    (G : SimpleGraph (Fin 21)) (P Q : Fin 21 → Finset (Fin 7))
    (tri : G.CliqueFree 3) (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (f : Fin 7 ↪ Fin 7) (g : Fin 21 ↪ Fin 21)
    (matching : ∀ i, ((P (g i)).map f) = Q i)
    (closed : ∀ (K : SimpleGraph (Fin 21)), K.CliqueFree 3 →
      (∀ i j, K.Adj i j → Disjoint (Q i) (Q j)) →
      (∀ I : Finset (Fin 21), Kᶜ.IsClique I → I.card ≤ (I.biUnion Q).card) → False) : False := by
  classical
  apply closed (G.comap g) (CliqueFree.comap (SimpleGraph.Embedding.comap g G).isContained tri)
  · intro i j edge
    rw [← matching i, ← matching j]
    exact (Finset.disjoint_map _).mpr (dis _ _ edge)
  · intro I free
    have independent : Gᶜ.IsClique (I.map g) := by
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact ⟨ne, (free hi hj (fun eq => ne (congrArg g eq))).2⟩
    have covered : ((I.map g).biUnion P).map f = I.biUnion Q := by
      ext x
      simp only [mem_map, mem_biUnion, ← matching]
      constructor
      · rintro ⟨y, ⟨_, ⟨i, hi, rfl⟩, hy⟩, rfl⟩
        exact ⟨i, hi, y, hy, rfl⟩
      · rintro ⟨i, hi, y, hy, rfl⟩
        exact ⟨y, ⟨g i, ⟨i, hi, rfl⟩, hy⟩, rfl⟩
    have c := hall _ independent
    rw [card_map, ← card_map f, covered] at c
    exact c

end OMA.Ramsey38.RootedH2

namespace OMA.Ramsey38.Singleton

open Finset SimpleGraph

/-- The supported pair links out of one label. -/
def pairLinks (P : Fin 21 → Finset (Fin 7)) (a : Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter (fun b => b ≠ a ∧ ∃ i, P i = {a,b})

private theorem row_edge (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    {a b c : Fin 7} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {z x y w : Fin 21} (hz : P z = {a}) (hx : P x = {a,b}) (hy : P y = {a,c})
    (hw : P w = {b,c}) : G.Adj z w := by
  classical
  by_contra missing
  have forbid {i j : Fin 21} (v : Fin 7) (hi : v ∈ P i) (hj : v ∈ P j) : ¬ G.Adj i j :=
    fun e => Finset.disjoint_left.mp (apart i j e) hi hj
  have zx : ¬ G.Adj z x := forbid a (by simp [hz]) (by simp [hx])
  have zy : ¬ G.Adj z y := forbid a (by simp [hz]) (by simp [hy])
  have xy : ¬ G.Adj x y := forbid a (by simp [hx]) (by simp [hy])
  have xw : ¬ G.Adj x w := forbid b (by simp [hx]) (by simp [hw])
  have yw : ¬ G.Adj y w := forbid c (by simp [hy]) (by simp [hw])
  let I : Finset (Fin 21) := {z,x,y,w}
  have hI : Gᶜ.IsClique I := by
    intro i hi j hj ne
    change i ∈ I at hi
    change j ∈ I at hj
    simp only [I, mem_insert, mem_singleton] at hi hj
    refine ⟨ne, ?_⟩
    intro edge
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    all_goals first | exact ne rfl | exact zx edge | exact zx edge.symm |
      exact zy edge | exact zy edge.symm | exact xy edge | exact xy edge.symm |
      exact xw edge | exact xw edge.symm | exact yw edge | exact yw edge.symm |
      exact missing edge | exact missing edge.symm
  have support : I.biUnion P ⊆ {a,b,c} := by
    intro v hv
    obtain ⟨i, hi, vi⟩ := mem_biUnion.mp hv
    simp only [I, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · simp [hz] at vi
      simp [vi]
    · simp only [hx, mem_insert, mem_singleton] at vi
      rcases vi with rfl | rfl <;> simp
    · simp only [hy, mem_insert, mem_singleton] at vi
      rcases vi with rfl | rfl <;> simp
    · simp only [hw, mem_insert, mem_singleton] at vi
      rcases vi with rfl | rfl <;> simp
  have cz : (P z).card = 1 := by simp [hz]
  have cx : (P x).card = 2 := by simp [hx, ab]
  have cy : (P y).card = 2 := by simp [hy, ac]
  have cw : (P w).card = 2 := by simp [hw, bc]
  have dzx : z ≠ x := fun e => by rw [e, cx] at cz; omega
  have dzy : z ≠ y := fun e => by rw [e, cy] at cz; omega
  have dzw : z ≠ w := fun e => by rw [e, cw] at cz; omega
  have dxy : x ≠ y := by
    intro e
    have h : b ∈ P y := by rw [← e, hx]; simp
    simpa [hy, ab.symm, bc] using h
  have dxw : x ≠ w := by
    intro e
    have h : a ∈ P w := by rw [← e, hx]; simp
    simpa [hw, ab, ac] using h
  have dyw : y ≠ w := by
    intro e
    have h : a ∈ P w := by rw [← e, hy]; simp
    simpa [hw, ab, ac] using h
  have ci : I.card = 4 := by simp [I, dzx, dzy, dzw, dxy, dxw, dyw]
  have cb : ({a,b,c} : Finset (Fin 7)).card = 3 := by simp [ab, ac, bc]
  have h := hall I hI
  have c := card_le_card support
  omega

/-- In a Hall-feasible support profile, every pair row inside the link of a
singleton support must be adjacent to that singleton. -/
theorem forced (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (a : Fin 7) (z : Fin 21) (hz : P z = {a}) (w : Fin 21)
    (size : (P w).card = 2) (inLink : P w ⊆ pairLinks P a) : G.Adj z w := by
  classical
  obtain ⟨b,c,bc,hw⟩ := card_eq_two.mp size
  have hb := mem_filter.mp (inLink (show b ∈ P w by simp [hw]))
  have hc := mem_filter.mp (inLink (show c ∈ P w by simp [hw]))
  obtain ⟨x,hx⟩ := hb.2.2
  obtain ⟨y,hy⟩ := hc.2.2
  exact row_edge G P apart hall hb.2.1.symm hc.2.1.symm bc hz hx hy hw

/-- Counting the forced neighbors of a singleton bounds the pair rows internal
to its link. The statement permits repeated pair supports. -/
theorem link_bound (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (tri : G.CliqueFree 3) (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (a : Fin 7) (z : Fin 21) (hz : P z = {a}) :
    (Finset.univ.filter (fun i : Fin 21 => (P i).card = 2 ∧ P i ⊆ pairLinks P a)).card ≤
      (pairLinks P a).card := by
  classical
  let I := Finset.univ.filter (fun i : Fin 21 => (P i).card = 2 ∧ P i ⊆ pairLinks P a)
  have az (i : Fin 21) (hi : i ∈ I) : G.Adj z i := by
    obtain ⟨hsize, hlink⟩ := (mem_filter.mp hi).2
    exact forced G P apart hall a z hz i hsize hlink
  have free : Gᶜ.IsClique I := by
    intro i hi j hj ne
    exact ⟨ne, G.isIndepSet_neighborSet_of_triangleFree tri z (az i hi) (az j hj) ne⟩
  have sub : I.biUnion P ⊆ pairLinks P a := by
    intro b hb
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp hi).2.2 h
  exact (hall I free).trans (card_le_card sub)

/-- The singleton forces adjacency to any row supported entirely in its
pair link. The witness uses one star pair for each point of that support. -/
theorem forced_general (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (a : Fin 7) (z : Fin 21) (hz : P z = {a}) (w : Fin 21)
    (sub : P w ⊆ pairLinks P a) : G.Adj z w := by
  classical
  have ha : a ∉ P w := fun h => (mem_filter.mp (sub h)).2.1 rfl
  have hne : z ≠ w := fun e => ha (by rw [← e, hz]; simp)
  have choosePair (b : P w) : ∃ i : Fin 21, P i = {a,b.val} :=
    (mem_filter.mp (sub b.property)).2.2
  let f (b : P w) := (choosePair b).choose
  have hf (b : P w) : P (f b) = {a,b.val} := (choosePair b).choose_spec
  have bne (b : P w) : b.val ≠ a := fun e => ha (e ▸ b.property)
  have fi : Function.Injective f := by
    intro b c e
    have sets := congrArg (fun i => (P i).erase a) e
    rw [hf, hf, erase_insert (by simp [Ne.symm (bne b)]),
      erase_insert (by simp [Ne.symm (bne c)])] at sets
    exact Subtype.ext (by simpa using sets)
  let emb : (P w : Finset (Fin 7)) ↪ Fin 21 := ⟨f, fi⟩
  let J := (Finset.univ : Finset (P w)).map emb
  have support (i : Fin 21) (hi : i ∈ J) : ∃ b ∈ P w, P i = {a,b} := by
    obtain ⟨b,_,rfl⟩ := mem_map.mp hi
    exact ⟨b.val,b.property,hf b⟩
  have notZ : z ∉ J := by
    intro h
    obtain ⟨b,hb,eq⟩ := support z h
    have no := bne ⟨b,hb⟩
    have mem : b ∈ P z := by simp [eq]
    exact no (by simpa [hz] using mem)
  have notW : w ∉ J := by
    intro h
    obtain ⟨_,_,eq⟩ := support w h
    exact ha (by simp [eq])
  have inter (i j : Fin 21) (b : Fin 7) (hi : b ∈ P i) (hj : b ∈ P j) : ¬ G.Adj i j :=
    fun e => Finset.disjoint_left.mp (apart i j e) hi hj
  by_contra miss
  have freeJ : Gᶜ.IsClique J := by
    intro i hi j hj ne
    obtain ⟨_,_,ei⟩ := support i hi
    obtain ⟨_,_,ej⟩ := support j hj
    exact ⟨ne, inter i j a (by simp [ei]) (by simp [ej])⟩
  have freeW : Gᶜ.IsClique (insert w J : Finset (Fin 21)) := by
    rw [Finset.coe_insert]
    apply SimpleGraph.isClique_insert.mpr
    exact ⟨freeJ, fun i hi ne => by
      obtain ⟨b,hb,e⟩ := support i hi
      exact ⟨ne, inter w i b hb (by simp [e])⟩⟩
  have free : Gᶜ.IsClique (insert z (insert w J) : Finset (Fin 21)) := by
    rw [Finset.coe_insert]
    apply SimpleGraph.isClique_insert.mpr
    refine ⟨freeW, fun i hi ne => ⟨ne, ?_⟩⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact miss
    · obtain ⟨_,_,e⟩ := support i hi
      exact inter z i a (by simp [hz]) (by simp [e])
  have c := hall _ free
  have notZ' : z ∉ insert w J := by simp [hne,notZ]
  rw [card_insert_of_notMem notZ', card_insert_of_notMem notW, card_map, card_univ,
    Fintype.card_coe] at c
  have covers : ((insert z (insert w J)).biUnion P) ⊆ insert a (P w) := by
    intro b hb
    obtain ⟨i,hi,bi⟩ := mem_biUnion.mp hb
    rcases mem_insert.mp hi with rfl | hi
    · exact mem_insert.mpr (Or.inl (by simpa [hz] using bi))
    · rcases mem_insert.mp hi with rfl | hi
      · exact mem_insert.mpr (Or.inr bi)
      · obtain ⟨d,hd,ed⟩ := support i hi
        rw [ed] at bi
        rcases mem_insert.mp bi with rfl | hb'
        · simp
        · rw [mem_singleton] at hb'
          exact mem_insert.mpr (Or.inr (hb'.symm ▸ hd))
  have d := card_le_card covers
  rw [card_insert_of_notMem ha] at d
  omega

end OMA.Ramsey38.Singleton

namespace OMA.Ramsey38.Singleton

open Finset SimpleGraph OMA.Ramsey38.Profile
open scoped BigOperators

private theorem pair_triangle_cap (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (T : Finset (Fin 7)) (tcard : T.card = 3) :
    ((pairRows P).filter (fun i => P i ⊆ T)).card ≤ 3 := by
  classical
  let I := (pairRows P).filter (fun i => P i ⊆ T)
  have free : Gᶜ.IsClique I := by
    intro i hi j hj ne
    refine ⟨ne, fun e => ?_⟩
    obtain ⟨hi,his⟩ := mem_filter.mp hi
    obtain ⟨hj,hjs⟩ := mem_filter.mp hj
    have k := card_le_card (union_subset his hjs)
    rw [card_union_of_disjoint (apart i j e), (pairRows_mem _ _).mp hi,
      (pairRows_mem _ _).mp hj, tcard] at k
    omega
  have sub : I.biUnion P ⊆ T := by
    intro a ha
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp hi).2 h
  exact (hall I free).trans ((card_le_card sub).trans_eq tcard)

private def weight (q T : Finset (Fin 7)) : Nat :=
  if q ⊆ T ∨ Disjoint q T then 1 else 0

private def five : Finset (Fin 7) := {0,1,2,3,4}
private theorem five_card : five.card = 5 := by decide +kernel
private abbrev FivePair := ↥(five.powersetCard 2)

private theorem normalize_five (O : Finset (Fin 7)) (os : O.card = 5) :
    ∃ σ : Equiv.Perm (Fin 7), O.map σ.toEmbedding = five := by
  classical
  let f := (O.orderEmbOfFin os).toEmbedding
  let g := (five.orderEmbOfFin five_card).toEmbedding
  obtain ⟨σ, e⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  refine ⟨σ, ?_⟩
  have eq : f.trans σ.toEmbedding = g := Function.Embedding.ext e
  have hf : Finset.univ.map f = O := O.map_orderEmbOfFin_univ os
  have hg : Finset.univ.map g = five := five.map_orderEmbOfFin_univ five_card
  rw [← hf,Finset.map_map,eq,hg]

private theorem map_triples (O : Finset (Fin 7)) (σ : Equiv.Perm (Fin 7)) :
    (O.powersetCard 3).map σ.finsetCongr.toEmbedding = (O.map σ.toEmbedding).powersetCard 3 := by
  ext S
  constructor
  · intro hx
    obtain ⟨T,hT,rfl⟩ := mem_map.mp hx
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT
    exact mem_powersetCard.mpr ⟨map_subset_map.mpr sub, (card_map _).trans sz⟩
  · intro hx
    let T := σ.finsetCongr.symm S
    have eq : σ.finsetCongr T = S := σ.finsetCongr.apply_symm_apply S
    change T.map σ.toEmbedding = S at eq
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
    refine mem_map.mpr ⟨T, ?_, eq⟩
    have cond : T.map σ.toEmbedding ⊆ O.map σ.toEmbedding := eq.symm ▸ sub
    exact mem_powersetCard.mpr ⟨map_subset_map.mp cond, by rw [← card_map σ.toEmbedding, eq, sz]⟩

private theorem map_filtered (O q : Finset (Fin 7)) (σ : Equiv.Perm (Fin 7)) :
    ((O.powersetCard 3).filter (fun T => q ⊆ T)).map σ.finsetCongr.toEmbedding =
      ((O.map σ.toEmbedding).powersetCard 3).filter (fun T => q.map σ.toEmbedding ⊆ T) := by
  classical
  ext S
  constructor
  · intro sx
    obtain ⟨T,hT,rfl⟩ := mem_map.mp sx
    obtain ⟨ht,hq⟩ := mem_filter.mp hT
    refine mem_filter.mpr ⟨?_,map_subset_map.mpr hq⟩
    rw [← map_triples O σ]
    exact mem_map.mpr ⟨T,ht,rfl⟩
  · intro sx
    obtain ⟨st,sq⟩ := mem_filter.mp sx
    rw [← map_triples O σ] at st
    obtain ⟨T,ht,rfl⟩ := mem_map.mp st
    exact mem_map.mpr ⟨T,mem_filter.mpr ⟨ht,map_subset_map.mp sq⟩,rfl⟩

private theorem weight_map (q T : Finset (Fin 7)) (σ : Equiv.Perm (Fin 7)) :
    weight (q.map σ.toEmbedding) (T.map σ.toEmbedding) = weight q T := by
  classical
  simp only [weight, map_subset_map, disjoint_map]

private theorem mapped_pair (O q : Finset (Fin 7)) (σ : Equiv.Perm (Fin 7))
    (eq : O.map σ.toEmbedding = five) (n : q.card = 2) (sub : q ⊆ O) :
    q.map σ.toEmbedding ∈ five.powersetCard 2 := by
  exact mem_powersetCard.mpr ⟨eq ▸ map_subset_map.mpr sub, (card_map _).trans n⟩

private theorem finite_containment : ∀ q : FivePair,
    ((five.powersetCard 3).filter (fun T => q.val ⊆ T)).card = 3 := by decide +kernel

private theorem finite_total : ∀ q : FivePair,
    ∑ T ∈ five.powersetCard 3, weight q.val T = 4 := by decide +kernel

private theorem finite_pairs : ∀ q p : FivePair,
    ∑ T ∈ (five.powersetCard 3).filter (fun T => p.val ⊆ T), weight q.val T =
      if q.val = p.val then 3 else 1 := by decide +kernel

private theorem five_containment (O q : Finset (Fin 7)) (os : O.card = 5) (qs : q.card = 2)
    (sub : q ⊆ O) : ((O.powersetCard 3).filter (fun T => q ⊆ T)).card = 3 := by
  classical
  obtain ⟨σ,hσ⟩ := normalize_five O os
  have hq := mapped_pair O q σ hσ qs sub
  rw [← card_map σ.finsetCongr.toEmbedding, map_filtered, hσ]
  exact finite_containment ⟨_, hq⟩

private theorem five_weight_total (O q : Finset (Fin 7)) (os : O.card = 5) (qs : q.card = 2)
    (sub : q ⊆ O) : ∑ T ∈ O.powersetCard 3, weight q T = 4 := by
  classical
  obtain ⟨σ,hσ⟩ := normalize_five O os
  have hq := mapped_pair O q σ hσ qs sub
  have cert := finite_total ⟨_,hq⟩
  change ∑ T ∈ five.powersetCard 3, weight (q.map σ.toEmbedding) T = 4 at cert
  rw [← hσ, ← map_triples, Finset.sum_map] at cert
  simpa only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply,weight_map] using cert

private theorem five_weight_pairs (O q p : Finset (Fin 7)) (os : O.card = 5) (qs : q.card = 2)
    (ps : p.card = 2) (qo : q ⊆ O) (po : p ⊆ O) :
    ∑ T ∈ (O.powersetCard 3).filter (fun T => p ⊆ T), weight q T =
      if q = p then 3 else 1 := by
  classical
  obtain ⟨σ,hσ⟩ := normalize_five O os
  have hq := mapped_pair O q σ hσ qs qo
  have hp := mapped_pair O p σ hσ ps po
  have cert := finite_pairs ⟨_,hq⟩ ⟨_,hp⟩
  change ∑ T ∈ (five.powersetCard 3).filter (fun T => p.map σ.toEmbedding ⊆ T),
      weight (q.map σ.toEmbedding) T = if q.map σ.toEmbedding = p.map σ.toEmbedding then 3 else 1 at cert
  rw [← hσ, ← map_filtered, Finset.sum_map] at cert
  simpa only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, weight_map,
    (Finset.map_injective σ.toEmbedding).eq_iff] using cert

private theorem five_pair_cap (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (O : Finset (Fin 7)) (os : O.card = 5) :
    let B := (pairRows P).filter (fun i => P i ⊆ O)
    B.card ≤ 10 ∧
    (B.card = 10 → ∀ q : Finset (Fin 7), q.card = 2 → q ⊆ O → ∃ i, P i = q) := by
  classical
  let B := (pairRows P).filter (fun i => P i ⊆ O)
  let C := O.powersetCard 3
  let cnt (T : Finset (Fin 7)) := ((pairRows P).filter (fun i => P i ⊆ T)).card
  have Csize : C.card = 10 := by rw [show C = O.powersetCard 3 from rfl, card_powersetCard, os]; decide
  have hb (T : Finset (Fin 7)) (ht : T ∈ C) :
      (B.filter (fun i => P i ⊆ T)).card = cnt T := by
    have sub := (mem_powersetCard.mp ht).1
    apply congrArg Finset.card
    ext i
    simp only [B, mem_filter, and_assoc]
    exact and_congr_right (fun _ => and_iff_right_of_imp (fun e => e.trans sub))
  have summation : (∑ T ∈ C, cnt T) = 3 * B.card := by
    calc
      _ = ∑ T ∈ C, ∑ i ∈ B, (if P i ⊆ T then 1 else 0 : Nat) := by
        apply sum_congr rfl
        intro T ht
        rw [← sum_filter, ← hb T ht]
        simp
      _ = ∑ i ∈ B, ∑ T ∈ C, (if P i ⊆ T then 1 else 0 : Nat) := sum_comm
      _ = _ := by
        have eq (i : Fin 21) (hi : i ∈ B) :
            (∑ T ∈ C, (if P i ⊆ T then 1 else 0 : Nat)) = 3 := by
          rw [← sum_filter]
          simp only [sum_const, smul_eq_mul, Nat.mul_one]
          exact five_containment O (P i) os ((pairRows_mem _ _).mp (mem_filter.mp hi).1)
            (mem_filter.mp hi).2
        rw [sum_const_nat eq, Nat.mul_comm]
  have maxC (T : Finset (Fin 7)) (ht : T ∈ C) : cnt T ≤ 3 :=
    pair_triangle_cap G P apart hall T (mem_powersetCard.mp ht).2
  have c30 : (∑ _T ∈ C, (3 : Nat)) = 30 := by simp [Csize]
  have u := sum_le_sum maxC
  change B.card ≤ 10 ∧ (B.card = 10 → ∀ q : Finset (Fin 7),
    q.card = 2 → q ⊆ O → ∃ i : Fin 21, P i = q)
  refine ⟨by omega, ?_⟩
  intro b10 q hq qO
  have s30 : (∑ T ∈ C, cnt T) = ∑ _T ∈ C, (3 : Nat) := by omega
  have all3 := (Finset.sum_eq_sum_iff_of_le maxC).mp s30
  have weighted : ∑ T ∈ C, cnt T * weight q T = 12 := by
    calc
      _ = ∑ T ∈ C, 3 * weight q T := sum_congr rfl (fun T ht => by rw [all3 T ht])
      _ = 12 := by rw [← Finset.mul_sum, five_weight_total O q os hq qO]; decide
  by_contra missing
  have val : ∑ T ∈ C, cnt T * weight q T = B.card := by
    calc
      _ = ∑ T ∈ C, ∑ i ∈ B, if P i ⊆ T then weight q T else 0 := by
        apply sum_congr rfl
        intro T ht
        rw [← sum_filter, ← hb T ht]
        simp
      _ = ∑ i ∈ B, ∑ T ∈ C, if P i ⊆ T then weight q T else 0 := sum_comm
      _ = B.card := by
        have eq (i : Fin 21) (hi : i ∈ B) :
            ∑ T ∈ C, (if P i ⊆ T then weight q T else 0) = 1 := by
          rw [← sum_filter, five_weight_pairs O q (P i) os hq
            ((pairRows_mem _ _).mp (mem_filter.mp hi).1) qO (mem_filter.mp hi).2]
          simp [show q ≠ P i from fun e => missing ⟨i,e.symm⟩]
        rw [sum_const_nat eq, Nat.mul_one]
  omega

theorem pair_injective17 (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (tri : G.CliqueFree 3) (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (a : Fin 7) (z : Fin 21) (hz : P z = {a}) (num : 17 ≤ (pairRows P).card) :
    Set.InjOn P ↑(pairRows P) := by
  classical
  intro i hi j hj eq
  by_contra ne
  let p := P i
  have ps : p.card = 2 := (pairRows_mem P i).mp hi
  let O := pᶜ
  have o5 : O.card = 5 := by simp [O,Finset.card_compl,ps]
  let C := univ.filter (fun i : Fin 21 => P i = p)
  have countC : 2 ≤ C.card := by
    have h : ({i,j} : Finset (Fin 21)) ⊆ C := by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · simp [C,p]
      · rw [mem_singleton] at hk
        simp [C,hk,p,eq.symm]
    simpa [ne] using card_le_card h
  let X (b : Fin 7) := (pairRows P).filter (fun k => b ∈ P k ∧ ¬Disjoint (P k) p)
  have xBound (b : Fin 7) (hb : b ∈ O) : C.card + (X b).card ≤ 3 := by
    have nb : b ∉ p := mem_compl.mp hb
    have apart : Disjoint C (X b) := by
      apply Finset.disjoint_left.mpr
      intro k ck xk
      exact nb ((mem_filter.mp ck).2 ▸ (mem_filter.mp xk).2.1)
    have sub : C ∪ X b ⊆ (pairRows P).filter (fun k => P k ⊆ insert b p) := by
      intro k hk
      rcases mem_union.mp hk with ck | xk
      · have ek := (mem_filter.mp ck).2
        exact mem_filter.mpr ⟨(pairRows_mem _ _).mpr (ek.symm ▸ ps), ek.symm ▸ subset_insert _ _⟩
      · obtain ⟨kr,kb,inter⟩ := mem_filter.mp xk
        obtain ⟨c,hc,cp⟩ := not_disjoint_iff.mp inter
        have bc : b ≠ c := fun e => nb (e.symm ▸ cp)
        have ks : ({b,c} : Finset (Fin 7)) ⊆ P k := by
          intro y hy
          simp only [mem_insert,mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        have ke := eq_of_subset_of_card_le ks (by rw [(pairRows_mem _ _).mp kr,card_pair bc])
        have sc : ({b,c} : Finset (Fin 7)) ⊆ insert b p :=
          insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem cp))
        exact mem_filter.mpr ⟨kr,ke ▸ sc⟩
    have u := (card_le_card sub).trans (pair_triangle_cap G P dis hall (insert b p) (by rw [card_insert_of_notMem nb,ps]))
    rwa [card_union_of_disjoint apart] at u
  let B := (pairRows P).filter (fun k => P k ⊆ O)
  obtain ⟨boundB, completeB⟩ := five_pair_cap G P dis hall O o5
  have covering : pairRows P ⊆ C ∪ B ∪ O.biUnion X := by
    intro k hk
    by_cases e : P k = p
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (by simp [C,e]))))
    · by_cases d : Disjoint (P k) p
      · have sub : P k ⊆ O := fun b hb => mem_compl.mpr (fun h => disjoint_left.mp d hb h)
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hk,sub⟩))))
      · obtain ⟨b,bk,bp⟩ := not_subset.mp (show ¬P k ⊆ p from fun sub =>
          e (eq_of_subset_of_card_le sub (by rw [ps,(pairRows_mem _ _).mp hk])))
        exact mem_union.mpr (Or.inr (mem_biUnion.mpr
          ⟨b,mem_compl.mpr bp,mem_filter.mpr ⟨hk,bk,d⟩⟩))
  have uC : (O.biUnion X).card ≤ O.card * (3 - C.card) := by
    calc
      _ ≤ ∑ b ∈ O, (X b).card := card_biUnion_le
      _ ≤ ∑ _b ∈ O, (3 - C.card) := sum_le_sum (fun b hb => by have := xBound b hb; omega)
      _ = _ := by simp
  have ce := (card_le_card covering).trans ((card_union_le (C ∪ B) (O.biUnion X)).trans
    (Nat.add_le_add_right (card_union_le C B) _))
  change B.card ≤ 10 at boundB
  rw [o5] at uC
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < O.card)
  have xc := xBound b hb
  have c2 : C.card = 2 := by omega
  have b10 : B.card = 10 := by omega
  have aO : a ∈ O := by
    apply mem_compl.mpr
    intro ha
    have noZ : z ∉ C := by
      intro h
      have e := (mem_filter.mp h).2
      have : (P z).card = p.card := congrArg Finset.card e
      simp [hz,ps] at this
    have Gfree : Gᶜ.IsClique (insert z C : Finset (Fin 21)) := by
      intro x hx y hy n
      have all (k : Fin 21) (hk : k ∈ insert z C) : a ∈ P k := by
        rcases mem_insert.mp hk with rfl | h
        · simp [hz]
        · simpa [(mem_filter.mp h).2] using ha
      exact ⟨n, fun e => disjoint_left.mp (dis x y e) (all x hx) (all y hy)⟩
    have cover : ((insert z C).biUnion P) ⊆ p := by
      intro x hx
      obtain ⟨k,hk,hkx⟩ := mem_biUnion.mp hx
      rcases mem_insert.mp hk with rfl | hk
      · rw [hz] at hkx
        exact (singleton_subset_iff.mpr ha) hkx
      · simpa [(mem_filter.mp hk).2] using hkx
    have h := hall _ Gfree
    have low := card_le_card cover
    rw [card_insert_of_notMem noZ,c2] at h
    omega
  let L := pairLinks P a
  have subL : O.erase a ⊆ L := by
    intro b hb
    have bO := mem_of_mem_erase hb
    have bn := (mem_erase.mp hb).1
    have s : ({a,b} : Finset (Fin 7)) ⊆ O := insert_subset aO (singleton_subset_iff.mpr bO)
    obtain ⟨k,e⟩ := completeB b10 {a,b} (card_pair bn.symm) s
    exact mem_filter.mpr ⟨mem_univ _,bn,⟨k,e⟩⟩
  have cardL : L.card ≤ 5 := by
    have n : (L ∩ p).card ≤ 1 := by
      have inX (b : ↥(L ∩ p)) : ∃ k ∈ X a, P k = {a,b.val} := by
        obtain ⟨_,bn,k,e⟩ := mem_filter.mp (mem_inter.mp b.property).1
        have bp := (mem_inter.mp b.property).2
        have i : ¬Disjoint (P k) p := not_disjoint_iff.mpr ⟨b,(by simp [e]),bp⟩
        exact ⟨k,mem_filter.mpr ⟨(pairRows_mem _ _).mpr (e.symm ▸ card_pair bn.symm), by simp [e],i⟩,e⟩
      let f (b : ↥(L ∩ p)) := (inX b).choose
      have hInj : Function.Injective f := by
        intro x y eq
        apply Subtype.ext
        have ex := (inX x).choose_spec.2
        have ey := (inX y).choose_spec.2
        change P (f x) = _ at ex
        change P (f y) = _ at ey
        have e := ex.symm.trans (eq.symm ▸ ey)
        have xn := (mem_filter.mp (mem_inter.mp x.property).1).2.1
        have yn := (mem_filter.mp (mem_inter.mp y.property).1).2.1
        have both := congrArg (fun p : Finset (Fin 7) => p.erase a) e
        have nx : a ∉ ({x.val} : Finset (Fin 7)) := fun e => xn (mem_singleton.mp e).symm
        have ny : a ∉ ({y.val} : Finset (Fin 7)) := fun e => yn (mem_singleton.mp e).symm
        rw [erase_insert nx, erase_insert ny] at both
        exact singleton_injective both
      have h := Fintype.card_le_of_injective (f := fun b => (⟨f b,(inX b).choose_spec.1⟩ : X a))
        (fun _ _ eq => hInj (congrArg Subtype.val eq))
      simp only [Fintype.card_coe] at h
      have u := xBound a aO
      omega
    have s : L \ p ⊆ O.erase a := by
      intro b h
      exact mem_erase.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).2.1,mem_compl.mpr (mem_sdiff.mp h).2⟩
    have u := card_le_card s
    rw [card_erase_of_mem aO, o5] at u
    have e := card_sdiff_add_card_inter L p
    omega
  let U := (O.erase a).powersetCard 2
  let Z := univ.filter (fun k : Fin 21 => (P k).card = 2 ∧ P k ⊆ L)
  have sub : U ⊆ Z.image P := by
    intro q hq
    obtain ⟨sub,qs⟩ := mem_powersetCard.mp hq
    obtain ⟨k,e⟩ := completeB b10 q qs (sub.trans (erase_subset _ _))
    exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, e.symm ▸ qs, e.symm ▸ sub.trans subL⟩,e⟩
  have u6 : U.card = 6 := by
    rw [show U = (O.erase a).powersetCard 2 from rfl, card_powersetCard, card_erase_of_mem aO, o5]
    decide
  have up := (card_le_card sub).trans card_image_le
  have final := link_bound G P tri dis hall a z hz
  change Z.card ≤ L.card at final
  omega

end OMA.Ramsey38.Singleton

namespace OMA.Ramsey38.Singleton17Reps
open Finset SimpleGraph OMA.Ramsey38.Resolution

structure Package where
  support : Fin 21 → Finset (Fin 7)
  inputs : List GraphClause
  proof : List Step
  depth : Nat
  last : Nat

def Package.checked (p : Package) : Bool :=
  checkInputs p.support p.inputs && verify p.depth (p.inputs.map GraphClause.interpret) p.proof p.last

theorem Package.sound (p : Package) (checked : p.checked = true)
    (G : SimpleGraph (Fin 21)) (triangle : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (p.support i) (p.support j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion p.support).card) : False := by
  have eq : (checkInputs p.support p.inputs && verify p.depth (p.inputs.map GraphClause.interpret) p.proof p.last) = true :=
    checked
  simp only [Bool.and_eq_true] at eq
  obtain ⟨hi,hp⟩ := eq
  exact graph_unsat G p.support triangle apart hall p.depth p.inputs p.proof p.last hi hp

private def unpack : Nat → Nat → List Step
  | 0, _ => []
  | n + 1, v => (v % 65536, (v / 65536) % 65536, (v / 4294967296) % 4096) ::
      unpack n (v / 17592186044416)

def layer0 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {1}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {2,3} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer0_checked : (layer0.all Package.checked) = true := by decide +kernel

def layer1 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 13 19,
    .triangle 2 14 18,
    .hall {2,4,11,13} 0x80000000000000,
    .hall {2,4,16,18} 0x1000000000000000,
    .hall {2,7,11,14} 0x100000000000000,
    .hall {2,7,16,19} 0x2000000000000000,
    .hall {9,13,14,18,19} 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x37000b000203c000a00030380009000403d000800051240000000713800010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 13 19,
    .triangle 2 14 18,
    .hall {2,4,11,13} 0x80000000000000,
    .hall {2,4,16,18} 0x1000000000000000,
    .hall {2,7,11,14} 0x100000000000000,
    .hall {2,7,16,19} 0x2000000000000000,
    .hall {9,13,14,18,19} 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x37000b000203c000a00030380009000403d000800051240000000713800010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 3 14,
    .hall {2,3,4} 0x200000000000,
    .hall {2,7,11,14} 0x100000000000000,
    .hall {3,9,13,14} 0x20000000000000000000], [
  unpack 3 0x2d000500010380004000204d00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,1,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 13 19,
    .triangle 2 14 18,
    .hall {2,3,4,11,13} 0x80000000000000,
    .hall {2,3,4,16,18} 0x1000000000000000,
    .hall {2,7,11,14} 0x100000000000000,
    .hall {2,7,16,19} 0x2000000000000000,
    .hall {9,13,14,18,19} 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x37000b000203c000a00030380009000403d000800051240000000713800010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 13 19,
    .triangle 2 14 18,
    .hall {2,4,11,13} 0x80000000000000,
    .hall {2,4,16,18} 0x1000000000000000,
    .hall {2,7,11,14} 0x100000000000000,
    .hall {2,7,16,19} 0x2000000000000000,
    .hall {9,13,14,18,19} 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x37000b000203c000a00030380009000403d000800051240000000713800010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {1,2,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 13 19,
    .triangle 2 14 18,
    .hall {2,3,4,11,13} 0x80000000000000,
    .hall {2,3,4,16,18} 0x1000000000000000,
    .hall {2,7,11,14} 0x100000000000000,
    .hall {2,7,16,19} 0x2000000000000000,
    .hall {9,13,14,18,19} 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x37000b000203c000a00030380009000403d000800051240000000713800010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,1,2,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 13 19,
    .triangle 2 14 18,
    .hall {2,4,11,13} 0x80000000000000,
    .hall {2,4,16,18} 0x1000000000000000,
    .hall {2,7,11,14} 0x100000000000000,
    .hall {2,7,16,19} 0x2000000000000000,
    .hall {9,13,14,18,19} 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x37000b000203c000a00030380009000403d000800051240000000713800010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {0,1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {2,3,6,7,8} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer1_checked : (layer1.all Package.checked) = true := by decide +kernel

def layer2 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 3 7 12,
    .triangle 3 8 11,
    .hall {3,4,7,9} 0x400000000000000000,
    .hall {3,4,11,13} 0x4000000000000000000,
    .hall {3,5,8,9} 0x800000000000000000,
    .hall {3,5,12,13} 0x8000000000000000000,
    .hall {7,8,11,12,14} 0x800008000000000000000000000000000000000000000], [
  unpack 6 0x46000b000204a000a00030470009000404b0008000509f000000070b300010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {0,1,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 4 14,
    .triangle 1 5 14,
    .triangle 1 5 19,
    .triangle 1 5 20,
    .triangle 1 7 13,
    .triangle 1 7 20,
    .triangle 1 8 20,
    .triangle 1 9 11,
    .triangle 1 9 20,
    .triangle 1 11 19,
    .triangle 1 12 18,
    .triangle 1 12 19,
    .triangle 1 14 16,
    .hall {1,6,10,14} 0x800000000,
    .hall {1,6,15,19} 0x10000000000,
    .hall {1,10,15,20} 0x20000000000,
    .hall {1,2,3,4,5} 0x6000000,
    .hall {1,2,6,7,8} 0x30000000,
    .hall {1,2,10,11,12} 0x300000000,
    .hall {1,3,6,7,9} 0x50000000,
    .hall {1,3,10,11,13} 0x500000000,
    .hall {1,3,15,16,18} 0xa000000000,
    .hall {4,7,9,11,14} 0x100000000000000000000000004000000000000000000000000,
    .hall {4,7,9,13,14} 0x10000000000000004000000000000000000000000,
    .hall {5,12,13,18,20} 0x40000000000000000000000000000000000020000000000000000000000000000000,
    .hall {7,11,14,16,20} 0x400000000000000000000000000000000000800000000000000000000000000000000000000000,
    .hall {7,11,14,19,20} 0x400000000000000000000800000000000000000000000000000000000000000,
    .hall {8,12,14,19,20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
    .hall {5,8,9,14,19,20} 0x20000100000000000000030800000000000000000000000000000], [
  unpack 15 0x1e002a00130bc000600290d10008001c0230027000d0280026000e0290025000f07d0003002410e002300180a700050022136002100190fa0020001a0200009001f025000c001e021001d0012027000a0015,
  unpack 15 0x1900390010062000000380a000370017022000400360a700050035020003400140fa0009001a01c002800320230031000d0280030000e029002f000f0770001002e07c0002002d07d0003002c01d002b0011,
  unpack 15 0x230048000d0280047000e0290046000f01900450010062000000440c80043001601d0042001101e004100130bc000600400200007003f021003e001210f000b001b023003c000d028003b000e029003a000f,
  unpack 2 0x1a0033004a01c003d0049,
].flatten, 7, 75⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {1,2,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 3 14,
    .triangle 1 3 19,
    .triangle 1 3 20,
    .triangle 1 4 12,
    .triangle 1 4 17,
    .triangle 1 5 11,
    .triangle 1 5 16,
    .triangle 1 7 20,
    .triangle 1 8 20,
    .triangle 1 11 19,
    .triangle 1 12 19,
    .triangle 1 14 16,
    .triangle 1 14 17,
    .triangle 4 12 19,
    .triangle 4 14 17,
    .triangle 5 7 20,
    .triangle 5 11 19,
    .triangle 7 12 18,
    .triangle 7 13 17,
    .triangle 8 11 18,
    .triangle 9 11 17,
    .triangle 9 12 16,
    .hall {1,6,10,14} 0x800000000,
    .hall {1,6,15,19} 0x10000000000,
    .hall {1,10,15,20} 0x20000000000,
    .hall {3,4,5,7,9} 0x10000000000000000000000000000,
    .hall {3,4,5,11,13} 0x100000000000000000000000000000,
    .hall {3,4,5,12,13} 0x1000000000000000000000000,
    .hall {3,4,5,16,18} 0x2000000000000000000000000000000,
    .hall {3,4,5,17,18} 0x20000000000000000000000000,
    .hall {1,2,6,7,8} 0x30000000,
    .hall {1,2,10,11,12} 0x300000000,
    .hall {1,2,15,16,17} 0x6000000000,
    .hall {4,7,9,11,14} 0x100000000000000000000000004000000000000000000000000,
    .hall {4,7,9,16,19} 0x2000000000000000000000000080000000000000000000000000,
    .hall {4,7,9,18,19} 0x200000000000000080000000000000000000000000,
    .hall {5,8,9,18,19} 0x40000000000000010000000000000000000000000000000,
    .hall {5,12,13,17,20} 0x4000000000000000000000000000000000000000020000000000000000000000000000000,
    .hall {5,12,13,18,20} 0x40000000000000000000000000000000000020000000000000000000000000000000,
    .hall {7,8,11,12,14} 0x800008000000000000000000000000000000000000000,
    .hall {7,11,14,16,19} 0x400000000000000400000000000000000000000000000000000000000000000000000000000000,
    .hall {7,11,14,16,20} 0x400000000000000000000000000000000000800000000000000000000000000000000000000000,
    .hall {7,11,14,19,20} 0x400000000000000000000800000000000000000000000000000000000000000,
    .hall {8,12,14,17,19} 0x800000000080000000000000000000000000000000000000000000000000000000000000000000,
    .hall {8,12,14,17,20} 0x800000000000000000000000000000100000000000000000000000000000000000000000000000,
    .hall {8,12,14,19,20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
    .hall {11,12,16,17,20} 0x10000100000000000000000000000000000000000000000000000000000000000000,
    .hall {1,2,3,4,5} 0x7000000,
    .hall {3,7,8,9,12,14} 0x200000000008000000000000000000020000000000000000000,
    .hall {3,7,8,9,17,19} 0x4000000000100000000000000000000400000000000000000000,
    .hall {3,7,11,12,13,14} 0x18000000000000000000020000000000000000000,
    .hall {3,11,16,17,18,20} 0x300000000000000000000000000000000000000000800000000000000000000], [
  unpack 15 0x25000600410210040001f026003f002010f000a003e137000c002b023003c0016028003b0017060003a001b0650039001d02100030038026000400370200036001f025003500200fa00090034136000b0028,
  unpack 15 0x2300500016028004f0017070004e001910e0011004d07d004c00260a7000f004b136004a00290fa0049002a02000090048025000b004102300460016028004500170740044001a0790043001c02000050042,
  unpack 15 0x7d004c00250a50051005e023005d0016029005c0018060005b001b067005a002310f000d00591370058002b0bc0057002d01d00080056026000c005501c0054001e025005300200a700070052136000b0029,
  unpack 15 0x10f006e002b0bc006d002c01d0008006c021000a006b01c006a001e0200069001f0a7000700680fa0009002a0230066001602800650017070006400190180063002f04d000000620a00061003212200120060,
  unpack 15 0x10f000d007d0fa0010007c0a7007b002a0bc007a002d01c0007007901d0008001e02800770017029007600180650075001d0180074002f052000100730ce007200310c80014007106200700021137000e006f,
  unpack 15 0x23008c0016029008b0018074008a001a0600089001b0180088002f04d00000087053000200860b3008500270c90084003010c0083002e0f9008200330ba001300810cd00150080067007f002207c007e0024,
  unpack 5 0x19003d009101a0047009009f005f008f0a40067008e0f80078008d,
].flatten, 8, 146⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {0,1,2,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 4 8,
    .triangle 1 4 12,
    .triangle 1 4 14,
    .triangle 1 4 17,
    .triangle 1 4 19,
    .triangle 1 4 20,
    .triangle 1 5 7,
    .triangle 1 5 11,
    .triangle 1 5 14,
    .triangle 1 5 16,
    .triangle 1 5 19,
    .triangle 1 5 20,
    .triangle 1 7 12,
    .triangle 1 7 17,
    .triangle 1 7 20,
    .triangle 1 8 11,
    .triangle 1 8 20,
    .triangle 1 11 17,
    .triangle 1 11 19,
    .triangle 1 12 19,
    .triangle 1 14 16,
    .triangle 1 14 17,
    .triangle 2 9 20,
    .triangle 2 13 19,
    .triangle 2 14 18,
    .triangle 4 6 12,
    .triangle 4 6 17,
    .triangle 4 8 10,
    .triangle 4 8 15,
    .triangle 4 10 17,
    .triangle 4 12 15,
    .triangle 5 6 11,
    .triangle 5 6 16,
    .triangle 5 7 10,
    .triangle 5 7 15,
    .triangle 5 10 16,
    .triangle 5 11 15,
    .triangle 6 11 17,
    .triangle 6 11 18,
    .triangle 6 12 16,
    .triangle 6 12 18,
    .triangle 6 13 16,
    .triangle 6 13 17,
    .triangle 7 10 17,
    .triangle 7 10 18,
    .triangle 7 12 15,
    .triangle 7 12 18,
    .triangle 7 13 15,
    .triangle 7 13 17,
    .triangle 8 10 16,
    .triangle 8 10 18,
    .triangle 8 11 15,
    .triangle 8 11 18,
    .triangle 8 13 15,
    .triangle 8 13 16,
    .triangle 9 10 16,
    .triangle 9 10 17,
    .triangle 9 11 15,
    .triangle 9 11 17,
    .triangle 9 12 15,
    .triangle 9 12 16,
    .hall {1,6,10,14} 0x800000000,
    .hall {1,6,15,19} 0x10000000000,
    .hall {1,10,15,20} 0x20000000000,
    .hall {2,3,6,7,8,9} 0x8000000000000,
    .hall {2,3,10,11,12,13} 0x80000000000000,
    .hall {2,3,15,16,17,18} 0x1000000000000000,
    .hall {1,2,3,4,5} 0x6000000,
    .hall {1,2,3,6,7,8} 0x30000000,
    .hall {1,2,3,10,11,12} 0x300000000,
    .hall {1,2,3,15,16,17} 0x6000000000,
    .hall {2,3,4,5,7,8} 0x10000100000000000000000000000,
    .hall {2,3,4,5,11,12} 0x100001000000000000000000000000,
    .hall {2,3,4,5,16,17} 0x2000020000000000000000000000000,
    .hall {2,3,4,6,7,8} 0x140000000000000000000000,
    .hall {2,3,4,10,11,12} 0x1400000000000000000000000,
    .hall {2,3,4,15,16,17} 0x28000000000000000000000000,
    .hall {2,3,5,6,7,8} 0x18000000000000000000000000000,
    .hall {2,3,5,10,11,12} 0x180000000000000000000000000000,
    .hall {2,3,5,15,16,17} 0x3000000000000000000000000000000,
    .hall {4,7,9,11,13} 0x100000000010000000000000000000000000000000000000000,
    .hall {4,7,9,11,14} 0x100000000000000000000000004000000000000000000000000,
    .hall {4,7,9,13,14} 0x10000000000000004000000000000000000000000,
    .hall {4,7,9,16,18} 0x2000000000200000000000000000000000000000000000000000,
    .hall {4,7,9,16,19} 0x2000000000000000000000000080000000000000000000000000,
    .hall {4,7,9,18,19} 0x200000000000000080000000000000000000000000,
    .hall {4,11,13,16,18} 0x2000000000200000000000000000000000000000000000000000000000000000000000000,
    .hall {4,11,13,16,20} 0x2000000000000000000000000000000000000000000000100000000000000000000000000,
    .hall {4,11,13,18,20} 0x200000000000000000000000000000000000100000000000000000000000000,
    .hall {5,8,9,12,13} 0x200002000000000000000000000000000000000000000000000,
    .hall {5,8,9,12,14} 0x200000000000000000000800000000000000000000000000000,
    .hall {5,8,9,13,14} 0x2000000000000000800000000000000000000000000000,
    .hall {5,8,9,17,18} 0x4000040000000000000000000000000000000000000000000000,
    .hall {5,8,9,17,19} 0x4000000000000000000010000000000000000000000000000000,
    .hall {5,8,9,18,19} 0x40000000000000010000000000000000000000000000000,
    .hall {5,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000,
    .hall {5,12,13,17,20} 0x4000000000000000000000000000000000000000020000000000000000000000000000000,
    .hall {5,12,13,18,20} 0x40000000000000000000000000000000000020000000000000000000000000000000,
    .hall {6,7,10,11,14} 0x2000020000000000000000000000000000000000,
    .hall {6,7,15,16,19} 0x40000400000000000000000000000000000000000,
    .hall {6,8,10,12,14} 0x400000000040000000000000000000000000000000000,
    .hall {6,8,15,17,19} 0x8000000000800000000000000000000000000000000000,
    .hall {6,9,10,13,14} 0x80000000000000080000000000000000000000000000000000,
    .hall {6,9,15,18,19} 0x1000000000000001000000000000000000000000000000000000,
    .hall {7,8,11,12,14} 0x800008000000000000000000000000000000000000000,
    .hall {7,8,16,17,19} 0x10000100000000000000000000000000000000000000000,
    .hall {7,11,14,16,19} 0x400000000000000400000000000000000000000000000000000000000000000000000000000000,
    .hall {7,11,14,16,20} 0x400000000000000000000000000000000000800000000000000000000000000000000000000000,
    .hall {7,11,14,19,20} 0x400000000000000000000800000000000000000000000000000000000000000,
    .hall {8,12,14,17,19} 0x800000000080000000000000000000000000000000000000000000000000000000000000000000,
    .hall {8,12,14,17,20} 0x800000000000000000000000000000100000000000000000000000000000000000000000000000,
    .hall {8,12,14,19,20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
    .hall {9,13,14,18,19} 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {9,13,14,18,20} 0x1000000000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {9,13,14,19,20} 0x10000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {10,11,15,16,20} 0x40000400000000000000000000000000000000000000000000000000000000,
    .hall {10,12,15,17,20} 0x8000000000800000000000000000000000000000000000000000000000000000000,
    .hall {10,13,15,18,20} 0x1000000000000001000000000000000000000000000000000000000000000000000000000,
    .hall {11,12,16,17,20} 0x10000100000000000000000000000000000000000000000000000000000000000000,
    .hall {0,1,2,3,6,8,10,15} 0x8400000000000000000000000000000000000020000000,
    .hall {0,1,2,3,6,10,11,15} 0x40000000000000000000000000020000000000000000000000000100000000,
    .hall {0,1,2,3,6,10,12,15} 0x8000000000000000000000000000000040000000000000000000000000200000000,
    .hall {0,1,2,3,6,10,15,17} 0x800000000000000000000800000000000000000000000004000000000,
    .hall {0,2,3,4,5,7,11,16} 0x2110000000000000000000000000000,
    .hall {0,2,3,4,5,8,12,17} 0x21100000000000000000000000,
    .hall {0,2,3,4,6,7,11,16} 0x420000000000040000000000000000000000,
    .hall {0,2,3,4,7,8,11,16} 0x10800000000000000000000100000000000000000000000,
    .hall {0,2,3,4,7,10,11,16} 0x400000000000000002000000000000000400000000000000000000000,
    .hall {0,2,3,4,7,11,12,16} 0x10000000000000000000000000008000000000000001000000000000000000000000,
    .hall {0,2,3,4,7,11,15,16} 0x40000000000000000000040000000000000008000000000000000000000000,
    .hall {0,2,3,4,7,11,16,17} 0x100000000000000000000100000000000000020000000000000000000000000,
    .hall {0,2,3,5,6,8,12,17} 0x840000008000000000000000000000000000,
    .hall {0,2,3,5,7,8,12,17} 0x108000000000010000000000000000000000000000,
    .hall {0,2,3,5,8,10,12,17} 0x800000000000400000000000000080000000000000000000000000000,
    .hall {0,2,3,5,8,11,12,17} 0x100000000000000000800000000000000100000000000000000000000000000,
    .hall {0,2,3,5,8,12,15,17} 0x8000000000000000000008000000000000001000000000000000000000000000000,
    .hall {0,2,3,5,8,12,16,17} 0x10000000000000000000010000000000000002000000000000000000000000000000,
    .hall {1,2,3,4,6,7} 0x40000000000000012000000,
    .hall {1,2,3,4,10,11} 0x400000000000000102000000,
    .hall {1,2,3,4,15,16} 0x8000000000000002002000000,
    .hall {1,2,3,5,6,8} 0x8000000000000000000024000000,
    .hall {1,2,3,5,10,12} 0x80000000000000000000204000000,
    .hall {1,2,3,5,15,17} 0x1000000000000000000004004000000,
    .hall {2,6,7,8,10,14} 0x400002000000000000000000000000100000000000000,
    .hall {2,6,7,8,11,14} 0x800000000020000000000000000000100000000000000,
    .hall {2,6,7,8,12,14} 0x8000040000000000000000000100000000000000,
    .hall {2,6,7,8,15,19} 0x8000040000000000000000000000002000000000000000,
    .hall {2,6,7,8,16,19} 0x10000000000400000000000000000002000000000000000,
    .hall {2,6,7,8,17,19} 0x100000800000000000000000002000000000000000,
    .hall {2,6,10,11,12,14} 0x60000000000000000000100000000000000,
    .hall {2,6,15,16,17,19} 0xc00000000000000000002000000000000000,
    .hall {2,7,10,11,12,14} 0xa000000000000000000000000100000000000000,
    .hall {2,7,15,16,17,19} 0x140000000000000000000000002000000000000000,
    .hall {2,8,10,11,12,14} 0xc00000000000000000000000000000100000000000000,
    .hall {2,8,15,16,17,19} 0x18000000000000000000000000000002000000000000000,
    .hall {2,10,11,12,15,20} 0x8000040000000000000000000000000000000000000000000004000000000000000,
    .hall {2,10,11,12,16,20} 0x10000000000400000000000000000000000000000000000000004000000000000000,
    .hall {2,10,11,12,17,20} 0x100000800000000000000000000000000000000000000004000000000000000,
    .hall {2,10,15,16,17,20} 0xc00000000000000000000000000000000000000004000000000000000,
    .hall {2,11,15,16,17,20} 0x140000000000000000000000000000000000000000000004000000000000000,
    .hall {2,12,15,16,17,20} 0x18000000000000000000000000000000000000000000000000004000000000000000,
    .hall {0,1,2,3,5,6,10,15} 0x1088000000000000000000004000000,
    .hall {0,1,2,3,5,8,12,17} 0x4224000000,
    .hall {0,6,7,8,9,12,14,19} 0x80000000000000000200000000008000040000000000000000000000000000000000,
    .hall {0,8,15,16,17,18,19,20} 0x158000000000000000000000000000000000000000000000,
    .hall {0,2,3,4,6,7,10,15} 0x42000000000000008440000000000000000000000,
    .hall {0,2,3,7,8,11,15,16} 0x40000000000000018800040000000000000000000000000000000000000000,
    .hall {0,2,3,7,11,12,15,16} 0x18000040000000000000000000048000000000000000000000000000000000000000,
    .hall {0,2,3,8,10,11,12,16} 0x10000000000400000000010c00000000000000000000000000000000000000000000,
    .hall {4,6,15,16,18,19} 0x1400000000088040000000000000000000000,
    .hall {4,7,9,14,19,20} 0x20000000000800000000000000184000000000000000000000000,
    .hall {4,11,13,14,19,20} 0x10000000000400000000000000000000000000000000000184000000000000000000000000,
    .hall {4,14,16,18,19,20} 0x1400000000000000000000000000000000000000000000000000184000000000000000000000000,
    .hall {5,8,9,14,19,20} 0x20000100000000000000030800000000000000000000000000000,
    .hall {5,14,17,18,19,20} 0x1800000000000000000000000000000000000000000000030800000000000000000000000000000], [
  unpack 15 0x77000800bc07c000a00bb07d000b00ba0c900b9005a0ba00b8005e10e00b700610a5002e00b60b3003400b510b003b00b40cd00b3005303800b20099138001800b110c003c00b00d100af007103e001600a0,
  unpack 15 0x124001700cb1380018007002300c9003d02800c8003e02900c7003f03300c6004003c00c500420b2003100c4121003600c30f900c2005606800c10057019000500c0090002600bf01a00be00430cc00bd0067,
  unpack 15 0x62000200da067000400d9068000500d80c800d700510a000d600520a500d500550f900d4005810e002e00d30ce003a00d20ba00d1005c12200d0005f0a4003000cf0b3003400ce03d00cd009403800cc0099,
  unpack 15 0xba00e9005e12200e800600a4003000e70b2003200ce0b500ca00e502300e4003d02800e3003e02900e2003f03700e1004103c00e0004208f002500df0b2003100de07700dd005b01a000800dc01900db0043,
  unpack 15 0xf600f800730b3003300f7120003500f6121003600f50f900f4005606800f300570e400f20075019000500f1090002600f001a00ef00430cc00ee006707c000a00ed07d000b00ec0c8003900eb0a000ea0050,
  unpack 15 0x770107005b01a000801060190105004306200020104068000501030c8010200510f901010058090002601000cc0039006702800fe003e02900fd003f03700fc004103c00fb004208f002500fa0b700f90065,
  unpack 15 0xa4003001160b5003601150c9011400590c70113006603d01120098124001701110e20037011010c003c010f0d1010e007203e0016009c0e200e6010c0b500ff010b023010a003d0290109003f0f601080073,
  unpack 15 0x37012500410a2002d012408e0123006310e002e01221220121005f07d0120006101a000b011f019011e00430620002011d0670004011c0680005011b0a0011a00520cd011900541210118005708b00290117,
  unpack 15 0xce0134005d0ba0133005e12201320060121003601310c8003a01300a0012f00500f9012e00560a40030012d0b30034012c038012b009003d00cc00980230129003d0280128003e0290127003f03301260040,
  unpack 15 0xd100af00720a5012a01420230141003d0280140003e029013f003f037013e004103c013d00420a2002d013c067013b00550190004013a01a013900430770008013807c000a013707d000b01360b50135005b,
  unpack 15 0xe3015200740a4002b01510e4002c015010e002e014f07d014e0061120014d007501a000b014c019014b00430620002014a0a0014900520a2002f014808e0147006303d014600981240017014510c00270144,
  unpack 15 0xce0161005d122016000600c70038015f10c003c015e08b015d006603e015c00a00d10016015b08f002a015a1240159007203d001700940230157003d0290156003f033015500400370154004109d01530062,
  unpack 15 0x280170003e029016f003f033016e0040037016d004109d016c00620e3016b00740a4002b016a0cd01690053067016800550190004016701a016600430770008016507c000a016407d000b01630c90162005a,
  unpack 15 0x60017f007c08a0019017e10b001e0178089010d017c10b0143017b08a0173017a0280179003e0290178003f0210177007901c000c017610f0013017501d017400440bc0010006f0a5015801720230171003d,
  unpack 15 0x770008018e0250009018d07c000a018c07d000b018b026018a0046137001500ae0280188003e0290187003f09d002b01860e20031018505e0184007f05c001b0183065001d018205a0181004a0630180004c,
  unpack 15 0x6f001f019d0780024019c01d019b008c026019a008e0bc001001991370015006e0230197003d0280196003e0290195003f03c0194004209d002b01930380192008f1380018019107800240190079018f004f,
  unpack 15 0x6001ac00480b301ab008605a001901aa0b7003301a905c01a8004a01d01a70077019000001a6020000f01a502101a4004501c000c008901a019801a202301a1003d02901a0003f09d002b019f089019e0062,
  unpack 15 0xb301bb008601c000e01ba01d000f004402801b8003e02901b7003f10c01b60076067000401b5068000501b40cd01b3005412101b200570b5003601b10c9003c00590b2018901af07401a301ae08a01ad0064,
  unpack 15 0x67000401ca068000501c901c01c800440a7000e00aa0a401b001c601901b901c502801c4003e02901c3003f06501c2008205e001d01c101a01c0004302001bf008a074000701be0fa001201bd0a701bc006c,
  unpack 15 0xb2003101d908a01d8006413801d7007112401d6007203d001701d5038001801d408e002701d309d01d2008f08f01d100960a4002b01d006501cf008205a001a01ce05c01cd004a01d000001cc062000201cb,
  unpack 15 0x5e001d01e801c01e7008902001e6008a0a7000e01e50fa0012006c02301e3003d02801e2003e02901e1003f03301e0004003701df004103c01de004210c01dd00760e201dc007303e01db009f0d1001601da,
  unpack 15 0xe201f7007303e01f6009f0d1001601f50b2003101f408a01f3006413801f2007112401f1007203d001701f0038001801ef08e002701ee09d01ed008f08f01ec00960a4002b01eb06501ea008205a001a01e9,
  unpack 15 0x700206004d01c000602050770008020407c000a020307d000b020201d020100440bc001000ad0f601c701ff01901e401fe02801fd003e02901fc003f03301fb004003701fa004103c01f9004210c01f80076,
  unpack 15 0xa2002d021508e02140063138021300711240212007203d001702110380018021008a0027020f0b2020e00640b7020d0092089020c00950e20031020b0f6020a00730b3003302090740208008606f001f0207,
  unpack 15 0x89022400950e2003102230f6022200730b300330221074019e0086023021f003d028021e003e029021d003f033021c0040037021b004103c021a004210c0219007610b0218007403e0217009d0d100160216,
  unpack 15 0x370233004103c0232004210c0231007610b0230007403e022f009d0d10016022e0a2002d022d08e022c0063138022b0071124022a007203d001702290380018022808a002702270b2022600640b702250092,
  unpack 15 0x5e0242004b0650241007c08f001a02400e3001d023f026023e007a01c000d023d1370015023c01d023b00440bc0010006e0f8017d02390e30200023801a022002370230236003d0290235003f03302340040,
  unpack 15 0x290251003f033025000400f60033024f03e024e009b0d10016024d06f00200207023024b003d029024a003f0a4024900690f6003302480a2002d02470630246008105c001c0245060001e024405a0243004a,
  unpack 15 0x1d02600044020000f008a01a0254025e028025d003e029025c003f0f60033025b0e2025a007306f002002590730023025801d0257008c0210256008d0bc0010025510f0013006f0230253003d0280252003e,
  unpack 15 0xa0026f00520a5026e005510e002e026d1220030005f10b024c026b079025f026a0e3026900740650268004910c0267008805e001d026608a002702650600264004b021026300790190001026201c000c0261,
  unpack 15 0x23027e003d028027d003e05c027c007e063001c027b065027a004c05e001d02790200278008a0250277008b0fa001202761360014006a0230274003d0280273003e0a4027200690620002027106700040270,
  unpack 15 0xb3026c028d0e30280028c0b20286028b08a028a00640730289008510c00270288079028700880e2002300a8019027502850230284003d0280283003e05c0282007e063001c028105e001b02790190275027f,
  unpack 15 0x3e0016029c0380018029b09d002b029a0b20299008f0f60298009b0b30033029705c0296007e05e001b02950600294004b02100010293062000202920670004029106800050290020028f00450fa001200ab,
  unpack 15 0xb30033028302302aa003d02802a9003e02902a8003f03302a7004003702a6004103c02a500420a402a400690a202a3006303d02a20093124001702a110b002d02a0138029f00700d1029e00720e3029d0074,
  unpack 15 0x3702ba004103c02b900420a402b800690a202b7006303d02b60093124001702b510b002d02b413802b300700d102b200720e302b1007403e001602b0038001802af09d002b02ae0b202ad008f0f602ac009b,
  unpack 15 0x2302c9003d02902c8003f0a2002d02c708e02c6006306f002002c507002c4004d01c000602c3025000902c201d02c10044026019a004608e028e02bf01902ab02be02302bd003d02802bc003e03302bb0040,
  unpack 15 0x63001e02d809d002100a501a02ca02d602902d5003f0a2002d02d408e02d3006306f002002d201902d1004301d02d0008c05c000002cf068000502ce0bc001002cd0f902cc00580b302cb007e0ba003400a4,
  unpack 15 0x26001102e701c02e60044021000c00a207902d702e408f02e300650a2002d02e206502e1004907802e0004f05a001a02df074002402de06002dd004805c02dc004a07302db004e07002da007b05e001b02d9,
  unpack 15 0x8f02f6006503d02f5009a124001702f40d102f3007203e001602f20a2002d02f106302f000810f802ef009f0b302ee00a6060001e02ed089002502ec07402eb004802002ea007801a000702e901d000f02e8,
  unpack 15 0x280305003e0290304003f033030300400370302004103d0301009a124001703000d102ff007203e001602fe07802fd00870f602fc009b074002402fb060029400480f602e502f903302f8004003702f70041,
  unpack 15 0x33031400400370313004103d0312009a124001703110d10310007203e0016030f10c030e00a001a030d00430770008030c07d000b030b0c9030a005a10e030900610a5002e03080cd003c00530230306003d,
  unpack 15 0x370323004103c0322004203d0321009a12400170320138031f00700380018031e01d031d00770b3031c0099020000f031b0bc0010031a0210255004510b02fa0318019030703170230316003d0290315003f,
  unpack 15 0x290332003f0b30331006810c002703300f8032f00760620002032e0680005032d0c8032c00510f9032b00580ba0034032a0ce003a005c0b8023a03280b702c003270b2031903260280325003e0290324003f,
  unpack 15 0x90002600a901903340340023033f003d029033e003f0e3002b033d10b033c007410c0027033b060033a008005a00190339063001e033801c033700890250336008b0a7000e03351360014006b0230333003d,
  unpack 15 0x19034c0350023034f003d029034e003f0e3002b034d10b033a0074028034b003e029034a003f0e3002b034910b0348007405a00190347063001e03460890345007d06700040344068000503430f903420058,
  unpack 15 0xe4002c035f120002f0075028035d003e029035c003f0e3002b035b10b035a007410c035900800cc003b03580cd003c035706703560054090035500670190004035410e0028035301a0352004307d000b0061,
  unpack 15 0xf90034036e1210036005608e0341036c0600351036b0c9035e036a0230369003d0280368003e0a2036700630770366005a01a000803650190364004306200020363067000403620a0036100520a503600055,
  unpack 15 0x730021037d074037c004e0780024037b021037a008d0260379008e10f001303781370015006d0230376003d0280375003e0b3037400680b8037300690770008037207c000a03710b50370005b0ba036f005e,
  unpack 15 0x8e038c0063063038b008110c0027038a0600389008010b001e00a701a037703870230386003d0280385003e07003840084073002103830780022037b01a037703810230380003d028037f003e070037e0084,
  unpack 15 0x8f039b00960f80025039a0e30399009d0f60398009f0b70033039705a001a039605e001d039505c0394004a0e20393007f0b20031039201d03910077019000002600a4036d038f0f60382038e0a20388038d,
  unpack 15 0x138001803aa079018f004903303a8004003703a7004103c03a600420b303a5006808903a4006203803a30097138001803a212403a100700d103a0007103e0016039f03d0017039e08e0027039d0b8039c0093,
  unpack 15 0x2903b9003f03703b8004103c03b7004203803b60097138001803b512403b4007003d001703b308e002703b20b803b1009301901b6004302303af003d02803ae003e02903ad003f03c03ac004203803ab0097,
  unpack 15 0xd103c8007103e001603c706003c6008010b03c500a0063001e03c406503c3004c062000203c2026000303c1067000403c0068000503bf02503be0046136001400ac06503a903bc01a03b003bb02803ba003e,
  unpack 15 0x3303d7004003c03d6004203803d50097138001803d40d103d3007103e001603d206003d1008010b033a00a002303cf003d02803ce003e02903cd003f03303cc004003c03cb004203803ca0097138001803c9,
  unpack 15 0xe303e6009e09d002b03e505e03e4007f05c001b03e3065001d03e207003e1004706303e0004c06003df007c10b001e03de0780022008709d039003dc10c03bd03db01903d003da02303d9003d02903d8003f,
  unpack 15 0x3303f5004003703f4004103c03f300420b303f200680b203f1006403803f00091138001803ef12403ee00700d103ed007103e001603ec03d001703eb0b7003303ea0a203e900920b803e8009a0e2003103e7,
  unpack 15 0x3804040091138001804030d10402007103e001604010f80400009f0cd003c03ff06703fe0054019000403fd01a03fc004307c000a03fb07d000b03fa0ce03f9005d12203f800600a0003003f70c8003a0050,
  unpack 15 0x138001804130d10412007103e001604110f80410009f077040f005a10f040e00a301a0008040d0210013040c020040b004501d000f040a026001100a20280408003e0290407003f0330406004003c04050042,
  unpack 15 0x740422004e0a20421008108f042000830780022041f0890025041e020041d007801a000700a10f603f6041b0c90409041a0230419003d0280418003e0330417004003c041600420b30415006803804140091,
  unpack 15 0x3e0016043103d001704300f8042f0076060042e00800e2042d009c10b042c00a0063001e042b0b80031042a0790429008808e042800930b70427009a06f00200426073002304250f6003304240700423004d,
  unpack 15 0x1240440007003d0017043f070043e00840a2043d00980780022019010c041c043b033043a00400370439004103c043800420b3043700680b2043600640380435009113800180434124043300700d104320071,
  unpack 15 0x19044f0043026044e008e0650003044d1370015044c10f044b006d0f8044a008202000110449021001300450230447003d0280446003e0290445003f0370444004103c044300420380442009113800180441,
  unpack 15 0x9f0329045e08a03dd045d0a4043c045c01a0448045b023045a003d0280459003e0370458004103c0457004203804560091138001804551240454007003d00170453070045200840a20451009807800220450,
].flatten, 11, 1119⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer2_checked : (layer2.all Package.checked) = true := by decide +kernel

def layer3 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2,3}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3,4}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2,3,4}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 3 9,
    .hall {2,3,4} 0x200000000000,
    .hall {2,5,7,9} 0x8000000000000,
    .hall {3,6,8,9} 0x1000000000000000000], [
  unpack 3 0x2d000500010330004000204800000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 8 13,
    .triangle 2 9 12,
    .hall {2,4,7,8} 0x4000000000000,
    .hall {2,4,11,12} 0x40000000000000,
    .hall {2,5,7,9} 0x8000000000000,
    .hall {2,5,11,13} 0x80000000000000,
    .hall {3,6,8,9,12,13} 0x200002000000000000000000000000000000000000000000000], [
  unpack 6 0x32000b0002036000a000303300090004037000800050b5000000070c900010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2,3,4}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {3,6,8,9} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3,4}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 8 13,
    .triangle 2 9 12,
    .hall {2,4,7,8} 0x4000000000000,
    .hall {2,4,11,12} 0x40000000000000,
    .hall {2,5,7,9} 0x8000000000000,
    .hall {2,5,11,13} 0x80000000000000,
    .hall {3,6,8,9,12,13} 0x200002000000000000000000000000000000000000000000000], [
  unpack 6 0x32000b0002036000a000303300090004037000800050b5000000070c900010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {0,3,4}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 4 13,
    .triangle 1 4 14,
    .triangle 1 4 18,
    .triangle 1 4 19,
    .triangle 1 4 20,
    .triangle 1 5 8,
    .triangle 1 5 12,
    .triangle 1 5 14,
    .triangle 1 5 19,
    .triangle 1 5 20,
    .triangle 1 6 7,
    .triangle 1 6 14,
    .triangle 1 6 16,
    .triangle 1 6 19,
    .triangle 1 6 20,
    .triangle 1 7 12,
    .triangle 1 7 13,
    .triangle 1 7 17,
    .triangle 1 7 18,
    .triangle 1 7 20,
    .triangle 1 8 13,
    .triangle 1 8 18,
    .triangle 1 9 11,
    .triangle 1 9 12,
    .triangle 1 9 16,
    .triangle 1 9 20,
    .triangle 1 11 17,
    .triangle 1 11 18,
    .triangle 1 11 19,
    .triangle 1 12 18,
    .triangle 1 13 16,
    .triangle 1 13 17,
    .triangle 4 9 10,
    .triangle 4 10 18,
    .triangle 4 10 19,
    .triangle 4 13 15,
    .triangle 4 13 19,
    .triangle 4 14 15,
    .triangle 4 14 18,
    .triangle 5 8 20,
    .triangle 5 12 19,
    .triangle 5 14 17,
    .triangle 6 7 20,
    .triangle 6 11 19,
    .triangle 6 14 16,
    .triangle 7 12 18,
    .triangle 7 13 17,
    .triangle 8 11 18,
    .triangle 8 13 16,
    .triangle 9 10 16,
    .triangle 9 10 17,
    .triangle 9 11 15,
    .triangle 9 11 17,
    .triangle 9 12 15,
    .triangle 9 12 16,
    .hall {1,10,15,20} 0x20000000000,
    .hall {2,4,10,11,12} 0x400000000000000000000000,
    .hall {2,4,15,16,17} 0x8000000000000000000000000,
    .hall {3,9,10,13,14} 0x80000000000000000000000000000000000000000000000000,
    .hall {3,9,15,18,19} 0x1000000000000000000000000000000000000000000000000000,
    .hall {1,2,10,11,12} 0x300000000,
    .hall {1,2,15,16,17} 0x6000000000,
    .hall {1,3,10,13,14} 0xc00000000,
    .hall {1,3,15,18,19} 0x18000000000,
    .hall {2,4,7,8,11,12} 0x800008000000000000000000000000000000000000000,
    .hall {2,4,7,8,16,17} 0x10000100000000000000000000000000000000000000000,
    .hall {2,4,11,12,16,17} 0x10000100000000000000000000000000000000000000000000000000000000000000,
    .hall {4,5,6,7,9} 0x2000000000200000000000000000000000,
    .hall {4,5,6,8,9} 0x20000200000000000000000000000,
    .hall {4,5,6,11,13} 0x20000000002000000000000000000000000,
    .hall {4,5,6,12,13} 0x200002000000000000000000000000,
    .hall {4,5,6,16,18} 0x400000000040000000000000000000000000,
    .hall {4,5,6,17,18} 0x4000040000000000000000000000000,
    .hall {4,7,8,11,14} 0x800000000000000000004000000000000000000000000,
    .hall {4,7,8,12,14} 0x8000000000000004000000000000000000000000,
    .hall {4,7,8,16,19} 0x10000000000000000000080000000000000000000000000,
    .hall {4,7,8,17,19} 0x100000000000000080000000000000000000000000,
    .hall {4,11,12,16,20} 0x10000000000000000000000000000000000000000100000000000000000000000000,
    .hall {4,11,12,17,20} 0x100000000000000000000000000000000000100000000000000000000000000,
    .hall {5,7,9,11,13} 0x100000000010000000000000000000000000000000000000000,
    .hall {5,7,9,11,14} 0x100000000000000000000800000000000000000000000000000,
    .hall {5,7,9,16,18} 0x2000000000200000000000000000000000000000000000000000,
    .hall {5,7,9,16,19} 0x2000000000000000000010000000000000000000000000000000,
    .hall {5,11,13,16,20} 0x2000000000000000000000000000000000000000020000000000000000000000000000000,
    .hall {5,11,13,18,20} 0x200000000000000000000000000000020000000000000000000000000000000,
    .hall {6,8,9,12,13} 0x200002000000000000000000000000000000000000000000000,
    .hall {6,8,9,12,14} 0x200000000000000100000000000000000000000000000000000,
    .hall {6,8,9,17,18} 0x4000040000000000000000000000000000000000000000000000,
    .hall {6,8,9,17,19} 0x4000000000000002000000000000000000000000000000000000,
    .hall {6,12,13,17,20} 0x4000000000000000000000000000000000004000000000000000000000000000000000000,
    .hall {6,12,13,18,20} 0x40000000000000000000000000000004000000000000000000000000000000000000,
    .hall {7,11,14,16,19} 0x400000000000000400000000000000000000000000000000000000000000000000000000000000,
    .hall {7,11,14,16,20} 0x400000000000000000000000000000000000800000000000000000000000000000000000000000,
    .hall {7,11,14,19,20} 0x400000000000000000000800000000000000000000000000000000000000000,
    .hall {8,12,14,17,20} 0x800000000000000000000000000000100000000000000000000000000000000000000000000000,
    .hall {8,12,14,19,20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
    .hall {9,13,14,19,20} 0x10000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {10,11,15,16,20} 0x40000400000000000000000000000000000000000000000000000000000000,
    .hall {10,12,15,17,20} 0x8000000000800000000000000000000000000000000000000000000000000000000,
    .hall {10,13,15,18,20} 0x1000000000000001000000000000000000000000000000000000000000000000000000000,
    .hall {10,14,15,19,20} 0x200000000000000000002000000000000000000000000000000000000000000000000000000000,
    .hall {1,2,4,5,6} 0xe000000,
    .hall {1,2,4,7,8} 0x32000000,
    .hall {1,3,5,7,9} 0x54000000,
    .hall {1,3,6,8,9} 0x68000000,
    .hall {0,1,2,4,6,8,12,17} 0x422a000000,
    .hall {1,3,10,13,15,19} 0x11000000000000002000000000000000000000000000000000000000000000010400000000,
    .hall {1,3,10,14,15,18} 0x1200000000000000000001000000000000000000000000000000000000000000000008800000000,
    .hall {4,9,11,12,13,14} 0x300000000000000000000000006200000000000000000000000,
    .hall {4,9,16,17,18,19} 0x60000000000000000000000000c0200000000000000000000000,
    .hall {5,7,9,11,16,20} 0x22100000000800000000020000000000000000000000000000000], [
  unpack 15 0x230001007c0750006007b022007a003e06100000046029007800370ce0034007709100760058025000c0075028000d0074092000e00730260072003d0270071003f10e0070005a020001a006f021001d003c,
  unpack 15 0xcd0031008b0a5008a005107c0089005201d000500880280008008707d000900860270085003f0f90084005401e0083006801c00120082020001600810b3002f0080021007f003c062007e0049019007d0066,
  unpack 15 0x660021009a0670099006d028000300980e5002200971240024006a0290095003705e009400380c70093003a0cc0092003b05d00200091071009000440f60033008f0ce0034008e0ba008d00570e2008c0061,
  unpack 15 0x20001600a90210017003c05e00a7003806300a600390c700a5003a0cc00a4003b05d002000a30f6003300a20ce003400a10e200a000610cd0031009f019009e00650220000009d1200023009c0e4009b0063,
  unpack 15 0xb3002f004001b007900b701a009600b606100a800b502900b400370ce003400b309100b2005808900b100450fa002b00b013600af005b0a700ae005d01c001300ad08c002c00ac0c900ab005601e00aa0067,
  unpack 15 0x6600c700470e4002100c612000c50063061002300c408900c3004507500c2004610f002800c10fa002b00c00a700bf005d0bc00be005f07d002700bd092002a00bc0f900bb005410e00ba005a09f002d00b9,
  unpack 15 0x5e00d6003806300d500390c700d4003a0cc00d3003b05d002000d208500d1004307100d000440f6003300cf0ce003400ce0ba00cd005709100cc00580e200cb00610cd003100ca0a500c9005107c00c80052,
  unpack 15 0x2900e5003705e00e400380c700e3003a05d002000e207100e100440a000e0004f07700df005010c003600de06800dd004d019000400dc01d000500db023000700da02200d9003e01c0010006608e00b800d7,
  unpack 15 0x5d002000f408500f3004310b003500f210c003600f106800f0004d0e300ef0062019000400ee0ce003200ed0ba00ec005709100eb005801b00ea006501c000a00e9028000d00e802700e7003f01d00150066,
  unpack 15 0x290103003707701020050021000601010230007010007d000900ff02000fe003c02200fd003e12100fc0053026001a00fb025001e003d01a00e600f902900f8003705e00f700380c700f6003a0cc00f5003b,
  unpack 15 0x1380026006b0290111003705e011000380c7010f003a05d0020010e085010d004308c010c005601c000a010b023000b010a092000e01090220108003e1220107005901e0106006702500180105026001f003d,
  unpack 15 0x122012100590a4002e01200b80030004105e011e0038063011d00390c7011c003a05d0020011b019011a0065027000201190e40021011812001170063061002301160620115006c0230001011413500250113,
  unpack 15 0x8501300043071012f00440a0012e004f077012d00500b5012c005508c012b005608e012a004707a0129004813700290128136002c01270a70126005c0bc0125005e07d00270124092002a012312101220053,
  unpack 15 0x71013f00440a0013e004f077013d00500b5013c005508c013b0056061013a0046120002301390e4013800630660021012b01a0104013601b01120135066011f013405e013300380c70132003a05d00200131,
  unpack 15 0x27014e003f0f9014d005401c0010014c020001b014b021014a003c0190149006606100000148075000600460c900fa01460750137014505e01440038063014300390c70142003a05d0020014108501400043,
  unpack 15 0x21015d003c09f000f004a029015b003705e015a00380c70159003a05d00200158071015700440a00156004f0770155005007c0154005201d00050153023000701520280008015107d00090150022014f003e,
  unpack 15 0xc7016c003a05d0020016b085016a00430a00169004f0a50168005101b000a016702200100166027001201650a7001301640230163003e0280162003f0fa0161005d019016000650620001015f020001c015e,
  unpack 15 0x1e017b00670d10019017a0a7002a017907d0178006e0bc002701771370176005e10f0175005f0750028017407a0029017306101720046066017100480e40021017012000230063029016e003705e016d0038,
  unpack 15 0x9f002d018a0a4002e01890620188004a0670187004c0e500220186135002500640290184003705e01830038063018200390c70181003a05d00200180085017f0043071017e0044077017d005007c017c0052,
  unpack 15 0x1d00050199028000801980270197003f01c001200660c800d801950cd0147019401a015c019301c016f01920920185019105e01900038063018f00390a0018e004f0a5018d0051122018c005910e018b005a,
  unpack 15 0x6801a8004e019000401a710b003501a60e300ee006202901a4003705e01a300380c701a2003a05d002001a107101a0004410c019f0042068019e004e0190004019d0cd0036019c0a5019b005107c019a0052,
  unpack 15 0x6801b7004e019000401b60b501b5005508c01b4005601c000a01b3023000b01b202201b1003e01d0014006601a01a501af02901ae003705e01ad00380c701ac003a0cc01ab003b05d002001aa08501a90043,
  unpack 15 0x1e01c600680d1001901c50b8003001c40a401c3004106701c2004b12401c10060026001101c0061002401bf07501be00460210006006902901bc003705e01bb00380c701ba003a05d002001b908501b80043,
  unpack 15 0xc901b001d501b01bd01d402901d3003705e01d200380c701d1003a05d002001d007101cf004406801ce004e019000401cd0b501cc005501a01cb006501d000501ca07d000901c912101c8005301c01c70066,
  unpack 1 0xf8019601d6,
].flatten, 9, 471⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer3_checked : (layer3.all Package.checked) = true := by decide +kernel

def layer4 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {2}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,2,3}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2,3}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer4_checked : (layer4.all Package.checked) = true := by decide +kernel

def layer5 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,2,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {2,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,2,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer5_checked : (layer5.all Package.checked) = true := by decide +kernel

def layer6 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {1}, {1}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {2,3} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 3 13,
    .hall {2,3,4} 0x200000000000,
    .hall {2,5,11,13} 0x80000000000000,
    .hall {3,6,12,13} 0x10000000000000000000], [
  unpack 3 0x2d000500010370004000204c00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,1,2}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,3,4,11,12} 0x40000000000000,
    .hall {2,3,4,16,17} 0x800000000000000,
    .hall {2,5,11,13} 0x80000000000000,
    .hall {2,5,16,18} 0x1000000000000000,
    .hall {6,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,4,11,12} 0x40000000000000,
    .hall {2,4,16,17} 0x800000000000000,
    .hall {2,5,11,13} 0x80000000000000,
    .hall {2,5,16,18} 0x1000000000000000,
    .hall {3,6,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {1,2,3}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {2,3,4,5} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,1,2,3}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,4,11,12} 0x40000000000000,
    .hall {2,4,16,17} 0x800000000000000,
    .hall {2,5,11,13} 0x80000000000000,
    .hall {2,5,16,18} 0x1000000000000000,
    .hall {6,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 3 20,
    .hall {1,3,7} 0x1000000,
    .hall {1,10,15,20} 0x20000000000,
    .hall {3,14,19,20} 0x800000000000000000000], [
  unpack 3 0x18000500010290004000205300000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,1,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,4,11,12} 0x40000000000000,
    .hall {2,4,16,17} 0x800000000000000,
    .hall {2,5,11,13} 0x80000000000000,
    .hall {2,5,16,18} 0x1000000000000000,
    .hall {6,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer6_checked : (layer6.all Package.checked) = true := by decide +kernel

def layer7 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,4,11,12} 0x40000000000000,
    .hall {2,4,16,17} 0x800000000000000,
    .hall {2,5,11,13} 0x80000000000000,
    .hall {2,5,16,18} 0x1000000000000000,
    .hall {6,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {1,2,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,3,4,11,12} 0x40000000000000,
    .hall {2,3,4,16,17} 0x800000000000000,
    .hall {2,5,11,13} 0x80000000000000,
    .hall {2,5,16,18} 0x1000000000000000,
    .hall {6,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,1,2,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,4,11,12} 0x40000000000000,
    .hall {2,4,16,17} 0x800000000000000,
    .hall {2,5,11,13} 0x80000000000000,
    .hall {2,5,16,18} 0x1000000000000000,
    .hall {6,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {3,6,8,9} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,4,11,12} 0x40000000000000,
    .hall {2,4,16,17} 0x800000000000000,
    .hall {2,5,11,13} 0x80000000000000,
    .hall {2,5,16,18} 0x1000000000000000,
    .hall {6,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {1,2,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,4,11,12} 0x40000000000000,
    .hall {2,4,16,17} 0x800000000000000,
    .hall {2,5,11,13} 0x80000000000000,
    .hall {2,5,16,18} 0x1000000000000000,
    .hall {6,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,1,2,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,4,11,12} 0x40000000000000,
    .hall {2,4,16,17} 0x800000000000000,
    .hall {2,5,11,13} 0x80000000000000,
    .hall {2,5,16,18} 0x1000000000000000,
    .hall {6,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {2}, {3}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 3 11,
    .hall {2,3,6} 0x200000000000,
    .hall {2,4,11,12} 0x20000000000000,
    .hall {3,5,11,13} 0x4000000000000000000], [
  unpack 3 0x2d000500010350004000204a00000003,
].flatten, 3, 6⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer7_checked : (layer7.all Package.checked) = true := by decide +kernel

def layer8 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {2}, {0,1,3}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 11 18,
    .triangle 2 13 16,
    .hall {2,4,11,12} 0x20000000000000,
    .hall {2,4,16,17} 0x400000000000000,
    .hall {2,6,12,13} 0x80000000000000,
    .hall {2,6,17,18} 0x1000000000000000,
    .hall {3,5,11,13,16,18} 0x2000000000200000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x35000b000203a000a00030370009000403c000800050f90000000712100010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {2}, {4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 3 20,
    .hall {1,3,7} 0x1000000,
    .hall {1,10,15,20} 0x20000000000,
    .hall {3,14,19,20} 0x800000000000000000000], [
  unpack 3 0x18000500010290004000205300000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {2}, {0,1,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 5 14,
    .triangle 2 9 11,
    .hall {2,4,5,6} 0x800000000000,
    .hall {2,4,11,12} 0x20000000000000,
    .hall {2,6,8,9} 0x8000000000000,
    .hall {2,8,12,14} 0x100000000000000,
    .hall {5,9,11,13,14} 0x100000000000000000000800000000000000000000000000000], [
  unpack 6 0x2f000b0002035000a00030330009000403800080005077000000070c800010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {2}, {0,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 13 19,
    .triangle 2 14 18,
    .hall {2,6,12,13} 0x80000000000000,
    .hall {2,6,17,18} 0x1000000000000000,
    .hall {2,8,12,14} 0x100000000000000,
    .hall {2,8,17,19} 0x2000000000000000,
    .hall {3,9,13,14,18,19} 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x37000b000203c000a00030380009000403d000800051240000000713800010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {2}, {1,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 5 14,
    .hall {2,4,5,6} 0x800000000000,
    .hall {2,8,12,14} 0x100000000000000,
    .hall {3,5,9,13,14} 0x800000000000000000000000000000], [
  unpack 3 0x2f000500010380004000207700000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {2}, {0,1,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 5 14,
    .triangle 2 9 11,
    .hall {2,4,5,6} 0x800000000000,
    .hall {2,4,11,12} 0x20000000000000,
    .hall {2,6,8,9} 0x8000000000000,
    .hall {2,8,12,14} 0x100000000000000,
    .hall {3,5,9,11,13,14} 0x100000000000000000000800000000000000000000000000000], [
  unpack 6 0x2f000b0002035000a00030330009000403800080005077000000070c800010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {0,1,3}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {2,3,4,5,6} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 3 20,
    .hall {1,3,7} 0x1000000,
    .hall {1,10,15,20} 0x20000000000,
    .hall {3,14,19,20} 0x800000000000000000000], [
  unpack 3 0x18000500010290004000205300000003,
].flatten, 3, 6⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer8_checked : (layer8.all Package.checked) = true := by decide +kernel

def layer9 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {0,1,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 8 20,
    .triangle 1 11 19,
    .triangle 1 12 19,
    .triangle 1 14 16,
    .triangle 1 14 17,
    .hall {1,2,3,7,8} 0x20000000,
    .hall {1,3,7,10,14} 0x800000000,
    .hall {1,3,7,15,19} 0x10000000000,
    .hall {1,10,15,20} 0x20000000000,
    .hall {1,2,10,11,12} 0x300000000,
    .hall {1,2,15,16,17} 0x6000000000,
    .hall {8,12,14,17,20} 0x800000000000000000000000000000100000000000000000000000000000000000000000000000,
    .hall {8,12,14,19,20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
    .hall {11,14,16,19,20} 0x400000000000000400000000000000000000000000000000000000000000000000000000000000], [
  unpack 13 0x1d001900050230018000602800170007029001600080bc000000151370014000b10f0013000c021000200120260004001102000100009025000f000a0fa0001000e1360003000d,
].flatten, 5, 26⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {0,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 4 14,
    .triangle 1 4 19,
    .triangle 1 4 20,
    .triangle 1 5 12,
    .triangle 1 5 14,
    .triangle 1 5 17,
    .triangle 1 5 19,
    .triangle 1 6 11,
    .triangle 1 6 14,
    .triangle 1 6 16,
    .triangle 1 8 20,
    .triangle 1 9 11,
    .triangle 1 9 12,
    .triangle 1 9 16,
    .triangle 1 9 17,
    .triangle 1 9 20,
    .triangle 1 11 17,
    .triangle 1 11 19,
    .triangle 1 12 16,
    .triangle 1 12 19,
    .triangle 1 13 19,
    .triangle 1 14 16,
    .triangle 1 14 17,
    .triangle 1 14 18,
    .triangle 4 9 10,
    .triangle 4 10 18,
    .triangle 4 13 15,
    .triangle 4 13 19,
    .triangle 4 14 18,
    .triangle 5 8 10,
    .triangle 5 8 15,
    .triangle 5 14 17,
    .triangle 6 11 19,
    .triangle 6 14 16,
    .triangle 8 10 18,
    .triangle 8 13 15,
    .triangle 9 11 17,
    .triangle 9 12 16,
    .hall {1,3,7,9} 0x40000000,
    .hall {1,3,7,10,14} 0x800000000,
    .hall {1,3,7,15,19} 0x10000000000,
    .hall {1,10,15,20} 0x20000000000,
    .hall {2,4,10,11,12} 0x400000000000000000000000,
    .hall {2,4,15,16,17} 0x8000000000000000000000000,
    .hall {3,7,9,10,14} 0x80000000000000000000000000000000000000000000000000,
    .hall {1,2,10,11,12} 0x300000000,
    .hall {1,2,15,16,17} 0x6000000000,
    .hall {2,4,5,6,11,12} 0x20000200000000000000000000000000000,
    .hall {4,5,6,8,9} 0x20000200000000000000000000000,
    .hall {4,5,6,11,13} 0x20000000002000000000000000000000000,
    .hall {4,5,6,12,13} 0x200002000000000000000000000000,
    .hall {4,5,6,16,18} 0x400000000040000000000000000000000000,
    .hall {4,5,6,17,18} 0x4000040000000000000000000000000,
    .hall {4,11,12,16,20} 0x10000000000000000000000000000000000000000100000000000000000000000000,
    .hall {4,11,12,17,20} 0x100000000000000000000000000000000000100000000000000000000000000,
    .hall {5,9,11,13,14} 0x100000000000000000000800000000000000000000000000000,
    .hall {5,9,16,18,19} 0x2000000000000000000010000000000000000000000000000000,
    .hall {6,8,9,12,13} 0x200002000000000000000000000000000000000000000000000,
    .hall {6,8,9,12,14} 0x200000000000000100000000000000000000000000000000000,
    .hall {6,8,9,17,18} 0x4000040000000000000000000000000000000000000000000000,
    .hall {6,8,9,17,19} 0x4000000000000002000000000000000000000000000000000000,
    .hall {8,12,14,17,20} 0x800000000000000000000000000000100000000000000000000000000000000000000000000000,
    .hall {8,12,14,19,20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
    .hall {9,13,14,18,20} 0x1000000000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {9,13,14,19,20} 0x10000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {10,13,15,18,20} 0x1000000000000001000000000000000000000000000000000000000000000000000000000,
    .hall {11,14,16,19,20} 0x400000000000000400000000000000000000000000000000000000000000000000000000000000,
    .hall {0,1,2,3,7,8,10,15} 0x8400000000000000000000000000000000000020000000,
    .hall {1,2,4,5,6} 0xe000000,
    .hall {1,5,10,11,13} 0x80000000000000000000504000000,
    .hall {1,5,15,16,18} 0x100000000000000000000a004000000,
    .hall {4,9,11,12,13,14} 0x300000000000000000000000006200000000000000000000000,
    .hall {4,9,16,17,18,19} 0x60000000000000000000000000c0200000000000000000000000,
    .hall {4,14,16,17,19,20} 0xc00000000000000000000000000000000000000000000000000184000000000000000000000000], [
  unpack 15 0x25001500570260056002e0f80010003601e005400260230053002705e0052002a0630051002b0e400190050120004f0041061001a004e075004d00320210003004c0770004004b020004a002d0c8000b0037,
  unpack 15 0x10f001300660b2001d00650bc0064003e01d000a004301e006200260230061002702800600028029005f0029021000c005e020005d002d01b0007005c0fa0011005b136005a00420190059004406800020058,
  unpack 15 0x5d00180075071007400301380073003f12400720040022001400710e400190070062001c006f120006e0041061001a006d0b5006c00390c8006b0047020000b006a0b7002300690210068002d07300670045,
  unpack 15 0x280084002807a008300340260005008207c000600810250080002e0cd000d003801a0055007e0c90063007d01e007c0026028007b0028029007a002905e0079002a0630078002b0c70077002c0d1000f0076,
  unpack 15 0x68000200930f800920036026000e00910c800240090025008f002e077008e00371360015008d137001f004901e008b0026023008a00270200007008908c000800880210087002d0c9000c003a01e00850026,
  unpack 15 0x10c00a2003509100a1003c0cd00a000480fa0020009f0c90025009e08c009d003a1360021004201e009b0026023009a0027028009900280290098002907a00970034019009600440620000009506700010094,
  unpack 15 0x2300b10027075004d002f066007f00af01a008600ae01b008c00ad0ce009c00ac02800ab002802900aa002905e00a9002a0c700a8002c05d001800a708e00a6003301900a50044067000100a4068000200a3,
  unpack 15 0x120001a00c00e400bf0041066001900be08e00bd0033026000e00bc02500bb002e01b000900ba136001500b90fa00b8004201900b70044068000200b6020001100b502100b4002d10c0012003501e00b20026,
  unpack 15 0xcd00cf0048025000d00ce0b2002200cd02600cc002e07800cb0046137001600ca0b7001e00c90bc0064003d01e00c7002602300c6002702800c5002802900c4002905e00c3002a06300c2002b06100c10031,
  unpack 15 0x5e00de002a06300dd002b0c700dc002c0d1000f00db05d001800da07100d9003013800d8003f12400d70040027001700d606100d50031120001a00d4067001b00d30e400d20041066001900d10ba00d0003b,
  unpack 6 0x8900b000e401a00b300e30ce00c800e201e00e1002602300e0002702900df0029,
].flatten, 8, 229⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {1,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 4 14,
    .triangle 1 4 19,
    .triangle 1 4 20,
    .triangle 1 5 14,
    .triangle 1 6 14,
    .triangle 1 6 19,
    .triangle 8 11 18,
    .triangle 8 13 16,
    .triangle 9 11 17,
    .triangle 9 12 16,
    .hall {1,7,10,14} 0x800000000,
    .hall {1,7,15,19} 0x10000000000,
    .hall {1,10,15,20} 0x20000000000,
    .hall {3,5,9,11,13} 0x100000000000000000000000000000000000000000000000000,
    .hall {3,5,9,13,14} 0x800000000000000000000000000000,
    .hall {3,5,9,16,18} 0x2000000000000000000000000000000000000000000000000000,
    .hall {2,4,11,12,16,17} 0x10000100000000000000000000000000000000000000000000000000000000000000,
    .hall {3,5,11,13,16,18} 0x2000000000200000000000000000000000000000000000000000000000000000000000000,
    .hall {4,8,11,12,14} 0x800000000000000000004000000000000000000000000,
    .hall {4,8,16,17,19} 0x10000000000000000000080000000000000000000000000,
    .hall {4,11,12,16,20} 0x10000000000000000000000000000000000000000100000000000000000000000000,
    .hall {4,11,12,17,20} 0x100000000000000000000000000000000000100000000000000000000000000,
    .hall {6,8,9,12,13} 0x200002000000000000000000000000000000000000000000000,
    .hall {6,8,9,12,14} 0x200000000000000100000000000000000000000000000000000,
    .hall {6,8,9,17,18} 0x4000040000000000000000000000000000000000000000000000,
    .hall {6,8,9,17,19} 0x4000000000000002000000000000000000000000000000000000,
    .hall {1,2,4,5,6} 0xe000000], [
  unpack 15 0xce000800280ba002700180910026001901b000500250190024001a0620000002306700010022068000200210b3002000120b8001f001310c001e00140f90006001d0c90009001c121001b00110b500070016,
  unpack 15 0xcd0037000f01a0003003610c0035001006800340015019000200330c90009003208c0031001701b0004001a023002f000a028002e000b029002d000c0c8002c000d077002b000e0cd002a000f01a00030029,
  unpack 4 0xf80030003b023003a000a0290039000c0770038000e,
].flatten, 6, 60⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {0,1,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 4 13,
    .triangle 1 4 14,
    .triangle 1 4 18,
    .triangle 1 4 19,
    .triangle 1 4 20,
    .triangle 1 5 8,
    .triangle 1 5 12,
    .triangle 1 5 14,
    .triangle 1 5 19,
    .triangle 1 6 11,
    .triangle 1 6 14,
    .triangle 1 6 16,
    .triangle 1 6 19,
    .triangle 1 6 20,
    .triangle 1 8 20,
    .triangle 1 9 20,
    .triangle 1 11 17,
    .triangle 1 11 18,
    .triangle 1 11 19,
    .triangle 1 12 16,
    .triangle 1 12 19,
    .triangle 1 13 19,
    .triangle 1 14 16,
    .triangle 1 14 17,
    .triangle 1 14 18,
    .triangle 2 9 20,
    .triangle 2 13 19,
    .triangle 2 14 18,
    .triangle 4 7 13,
    .triangle 4 7 18,
    .triangle 4 9 10,
    .triangle 4 9 15,
    .triangle 4 10 18,
    .triangle 4 10 19,
    .triangle 4 13 15,
    .triangle 4 14 15,
    .triangle 5 7 12,
    .triangle 5 7 17,
    .triangle 5 7 20,
    .triangle 5 8 10,
    .triangle 5 8 15,
    .triangle 5 8 20,
    .triangle 5 10 17,
    .triangle 5 10 19,
    .triangle 5 12 15,
    .triangle 5 12 19,
    .triangle 5 14 15,
    .triangle 5 14 17,
    .triangle 6 7 11,
    .triangle 6 7 16,
    .triangle 6 10 16,
    .triangle 6 10 19,
    .triangle 6 11 15,
    .triangle 6 11 19,
    .triangle 7 11 17,
    .triangle 7 11 18,
    .triangle 7 12 16,
    .triangle 7 12 18,
    .triangle 7 13 16,
    .triangle 7 13 17,
    .triangle 8 10 16,
    .triangle 8 11 15,
    .triangle 8 11 18,
    .triangle 8 13 16,
    .triangle 9 10 17,
    .triangle 9 11 17,
    .triangle 9 12 15,
    .triangle 9 12 16,
    .hall {1,7,10,14} 0x800000000,
    .hall {1,7,15,19} 0x10000000000,
    .hall {1,10,15,20} 0x20000000000,
    .hall {2,3,4,5,6,8} 0x20000000000000000000000000000,
    .hall {2,4,10,11,12} 0x400000000000000000000000,
    .hall {2,4,15,16,17} 0x8000000000000000000000000,
    .hall {0,2,3,4,5,6,11,16} 0x420000000000000000000000000000000000,
    .hall {1,2,10,11,12} 0x300000000,
    .hall {1,2,15,16,17} 0x6000000000,
    .hall {2,3,4,5,6,9} 0x200000000008000000000000,
    .hall {2,3,4,6,7,8} 0x2000000000080000000000000000000000,
    .hall {2,4,5,6,11,12} 0x20000200000000000000000000000000000,
    .hall {2,4,5,6,16,17} 0x400004000000000000000000000000000000,
    .hall {2,4,11,12,16,17} 0x10000100000000000000000000000000000000000000000000000000000000000000,
    .hall {3,5,10,11,13,14} 0x880000000000000000000000000000,
    .hall {3,5,15,16,18,19} 0x11000000000000000000000000000000,
    .hall {3,7,9,10,13,14} 0x80000000010000000000000000000000000000000000000000,
    .hall {3,7,9,15,18,19} 0x1000000000200000000000000000000000000000000000000000,
    .hall {3,7,10,11,13,14} 0x14000000000000000000000000000000000000000,
    .hall {3,7,15,16,18,19} 0x280000000000000000000000000000000000000000,
    .hall {3,9,10,11,13,14} 0x180000000000000000000000000000000000000000000000000,
    .hall {3,9,15,16,18,19} 0x3000000000000000000000000000000000000000000000000000,
    .hall {4,5,6,11,13} 0x20000000002000000000000000000000000,
    .hall {4,5,6,12,13} 0x200002000000000000000000000000,
    .hall {4,5,6,16,18} 0x400000000040000000000000000000000000,
    .hall {4,5,6,17,18} 0x4000040000000000000000000000000,
    .hall {4,8,11,12,14} 0x800000000000000000004000000000000000000000000,
    .hall {4,8,16,17,19} 0x10000000000000000000080000000000000000000000000,
    .hall {4,11,12,16,20} 0x10000000000000000000000000000000000000000100000000000000000000000000,
    .hall {4,11,12,17,20} 0x100000000000000000000000000000000000100000000000000000000000000,
    .hall {5,11,13,16,20} 0x2000000000000000000000000000000000000000020000000000000000000000000000000,
    .hall {5,11,13,18,20} 0x200000000000000000000000000000020000000000000000000000000000000,
    .hall {6,8,9,12,13} 0x200002000000000000000000000000000000000000000000000,
    .hall {6,8,9,13,14} 0x2000000000100000000000000000000000000000000000,
    .hall {6,8,9,17,18} 0x4000040000000000000000000000000000000000000000000000,
    .hall {6,8,9,18,19} 0x40000000002000000000000000000000000000000000000,
    .hall {6,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000,
    .hall {6,12,13,17,20} 0x4000000000000000000000000000000000004000000000000000000000000000000000000,
    .hall {7,8,10,12,14} 0x400008000000000000000000000000000000000000000,
    .hall {7,8,15,17,19} 0x8000100000000000000000000000000000000000000000,
    .hall {7,10,14,15,19} 0x200000000000000000002000000000000000000000000000000000000000000000000000000000,
    .hall {7,10,14,19,20} 0x2000000000000000800000000000000000000000000000000000000000,
    .hall {8,12,14,17,19} 0x800000000080000000000000000000000000000000000000000000000000000000000000000000,
    .hall {8,12,14,17,20} 0x800000000000000000000000000000100000000000000000000000000000000000000000000000,
    .hall {8,12,14,19,20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
    .hall {9,13,14,18,19} 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {9,13,14,18,20} 0x1000000000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {9,13,14,19,20} 0x10000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {10,11,15,16,20} 0x40000400000000000000000000000000000000000000000000000000000000,
    .hall {10,12,15,17,20} 0x8000000000800000000000000000000000000000000000000000000000000000000,
    .hall {10,13,15,18,20} 0x1000000000000001000000000000000000000000000000000000000000000000000000000,
    .hall {11,14,16,19,20} 0x400000000000000400000000000000000000000000000000000000000000000000000000000000,
    .hall {0,1,2,3,7,8,10,15} 0x8400000000000000000000000000000000000020000000,
    .hall {0,1,2,3,7,10,11,15} 0x40000000000000000000004000000000000000000000000000000100000000,
    .hall {0,1,2,3,7,10,15,16} 0x400000000000000080000000000000000000000000000002000000000,
    .hall {0,2,3,4,5,11,13,16} 0x2000000000000000000000000000000000000000000000002000000000080000000000000,
    .hall {0,2,10,11,12,13,14,20} 0x4180000000000000,
    .hall {0,2,15,16,17,18,19,20} 0x7000000000000000,
    .hall {0,3,5,6,9,13,14,18} 0x1000000000000000000000000000000000000000000100000800000000000000000000000000000,
    .hall {0,3,5,6,9,13,18,19} 0x10000000000000000000000000000000000002000010000000000000000000000000000000,
    .hall {0,3,6,7,8,9,14,19} 0x2102000000000000000000000000000000000,
    .hall {0,3,7,8,9,10,14,19} 0x2000000080000400000000000000000000000000000000000000000000,
    .hall {0,3,7,8,9,14,15,19} 0x200000000000000000000000001000008000000000000000000000000000000000000000000000,
    .hall {1,2,3,4,5,6} 0xe000000,
    .hall {1,2,3,4,6,8} 0x2a000000,
    .hall {1,2,3,6,7,8} 0x2000000000000000000000000028000000,
    .hall {1,3,5,7,9} 0x10000000000000000000044000000,
    .hall {2,5,10,11,12,13} 0x280000000000000080000000000000,
    .hall {2,5,15,16,17,18} 0x5000000000000001000000000000000,
    .hall {2,6,10,11,12,13} 0x30000000000000000000080000000000000,
    .hall {2,6,15,16,17,18} 0x600000000000000000001000000000000000,
    .hall {2,7,10,11,12,14} 0xc000000000000000000000000100000000000000,
    .hall {2,7,15,16,17,19} 0x180000000000000000000000002000000000000000,
    .hall {2,8,10,11,12,14} 0xc00000000000000000000000000000100000000000000,
    .hall {2,8,15,16,17,19} 0x18000000000000000000000000000002000000000000000,
    .hall {0,1,2,3,5,7,10,15} 0x1090000000000000000000004000000,
    .hall {0,1,2,3,6,7,10,15} 0x212000000000000000000000000008000000,
    .hall {0,1,2,3,7,10,13,15} 0x1000000000000000000000000000000010000000000000000000000000080000400000000,
    .hall {0,1,2,3,7,10,15,18} 0x1000000000000000200000000000000000000000001000008000000000,
    .hall {0,2,3,4,5,7,11,16} 0x84000000000010000080000000000000000000000,
    .hall {0,2,3,4,5,11,14,16} 0x400000000000000000000000000000000000000000000000800004000000000100000000000000,
    .hall {0,2,3,4,5,11,16,19} 0x400000000000000000000000000000010000080000000002000000000000000,
    .hall {0,2,3,5,11,15,16,18} 0x240000000000000000000000000000001000000000000001000000000000000,
    .hall {0,2,3,7,8,10,14,15} 0x200000000000000000000000000000008400000000000000000000000000000100000000000000,
    .hall {0,2,3,7,8,10,14,19} 0x2000000000000400000000000000000000000000002100000000000000,
    .hall {0,2,3,7,8,10,15,19} 0x2000000000008400000000000000000000000000002000000000000000,
    .hall {0,2,3,7,8,14,15,19} 0x200000000000000000000000000000008000000000000000000000000000002100000000000000,
    .hall {0,2,4,6,8,12,14,17} 0x800000000000000000000000000000000000000000100000000004000000000100000000000000,
    .hall {0,2,4,6,8,12,17,18} 0x40000000000000000000040000000000000000000040000000001000000000000000,
    .hall {0,2,4,6,8,12,17,19} 0x80000000000000000000000000000002000000000080000000002000000000000000,
    .hall {0,3,4,7,8,9,14,19} 0x84280000000000000000000000,
    .hall {1,3,5,10,11,13} 0x80000000000000000000504000000,
    .hall {1,3,5,15,16,18} 0x100000000000000000000a004000000,
    .hall {1,6,10,12,13} 0x10000000000000000000000000608000000,
    .hall {1,6,15,17,18} 0x20000000000000000000000000c008000000,
    .hall {0,1,2,3,5,10,11,16} 0x400000000000000000000000000080000000000000000002104000000,
    .hall {0,1,2,3,5,10,15,16} 0x400000000000000000000000001080000000000000000002004000000,
    .hall {0,1,2,3,5,11,15,16} 0x40000000000000000000000000000001000000000000000000002104000000,
    .hall {0,1,3,5,6,9,13,18} 0x844c000000,
    .hall {1,3,5,7,10,13} 0x10000000000090000000000000000000404000000,
    .hall {5,10,15,16,18,20} 0x1400000000000000000000000021080000000000000000000000000000,
    .hall {6,12,13,14,19,20} 0x10000080000000000000000000000000000006100000000000000000000000000000000000,
    .hall {6,14,17,18,19,20} 0x1800000000000000000000000000000000000000006100000000000000000000000000000000000,
    .hall {8,10,15,17,19,20} 0x2800000000108400000000000000000000000000000000000000000000], [
  unpack 15 0x13700b900aa026001700b807a002f00b702500b6004c08e000b005002300b4004402800b3004507100b2004701d000500b1077000700b007c000800af07300ae005207800ad00530b2002700ac0b700280078,
  unpack 15 0xf6003d00c80e200c70074088003200c602100c500a1025001300c402600c3004c020001000a502300c1004402800c0004502900bf0046138001b00be08c000a00bd091000c00bc092000d00bb07700ba007e,
  unpack 15 0x22001500d707000d6008601900d5008302700d400a6062000100d3066000200d2068000400d108e00d0005c07a00cf005d0b300ce005e10c00cd00600f800cc00610a4002500cb0b700ca006b078002800c9,
  unpack 15 0x8500e600800a3003100e50a0003b00e409e00e300560a50037005701a00b500e101b00c200e002300df004402800de004502900dd004607100dc0047138001b00db12400da00710d100d9007201e000f00d8,
  unpack 15 0xe3004000f510b00f4007505b00f3009e061001c00f2075002c005b02300f0004402800ef004502900ee004607100ed00470b7002800ec0a400eb006b08c000a00ea091000c00e9092000d00e812200e70069,
  unpack 15 0xb7002801040a40103006b019010200830620001010106700030100068000400ff0b300fe005e0f800fd006109e003600fc0ba003e00fb0a000fa00560ce00f900660c8004100f80c700f7005805d001e00f6,
  unpack 15 0xbc002901131370112006f10f01110070021001401100260017010f020010e004b025010d004c0fa0012010c1360016007701b00f1010a0230109004402801080045029010700460710106004705e01050048,
  unpack 15 0x10b002c01220e3012100751210120007b0a5011f009205b001d011e073002a011d085011c004e0a0011b00a709e0030011a0a3003a00930f9010b011802301170044028011600450710115004707d01140063,
  unpack 15 0x890131004a07a01300050066012f005c0e40020012e0700025012d120012c007601e012b00860d1000f012a061002201290750128005b13801270072124012600730220015012502700180124037001a0123,
  unpack 15 0x10c0140006005b013f009e0a30038013e0a5013d0057066001d013c10e0039009c08e0119013a0230139004402801380045029013700460710136004705e01350048063013400490b7002801330a40132006b,
  unpack 15 0x7c014f00530b20027014e0e5002b014d09f014c006a135014b006c0c7014a008105d001e0149062002301480b30147005e0ba003e01460910145006701b000c0144019014300830670003014206800040141,
  unpack 15 0xb20027015e0e3002a015d0e5002b015c135015b006c0620023015a0b30159005e07d015800630f6015700960bc002901560b7003d00ab02801540045029015300460710152004705e0151004806301500049,
  unpack 15 0x10f016d006e0bc016c006f0210014016b07d0029016a0200169004b0f901680063027001101670fa0012016613601650077025001600a00f901550163071016200470630161004907c0160005307a015f0088,
  unpack 15 0xb70028017c0a4017b006b0670021017a01b000c0179019017800830620001010001a00b50176078013b01750730164017402301730044028017200450710171004707a01700088077016f0052137002f016e,
  unpack 15 0x210014018b0b3003e018a0200189004b0620188005e019000101870fa0012018601b0185008307c0184009508900090183075002d004f0230181004402801800045029017f0046071017e004705e017d0048,
  unpack 15 0x10c001300600e501930199071019800470b7002801971350196006c0b20195009907300270194077002e005209101820192023019100440280190004505e018f00480670021018e0ba018d006710f018c009d,
  unpack 15 0xd1001901a90f6003d01a80ba003e01a709101a6006713801a5007212401a400730e201a3007401b000c01a2022001501a1027001801a00880032019f019019e0083025019d00a0021019c00a10680004019b,
  unpack 15 0x2901b8004607101b7004705e01b6004806301b5004903e01b4007d07c01b300530b2002701b20e5002b01b113501b0006c0c701af00810b701ae009905d001e01ad062002301ac03301ab004d0b301aa005e,
  unpack 15 0x7001c7008f0a4002501c6137002f01c510f01c4006e0bc01c3006f0a301c2008c01d000e01c1021001401c0075002d01bf085003101be02001bd004b08901bc004f01b0009008502301ba004402801b90045,
  unpack 15 0x1b000901d60fa001201d513601d4007701901d30083068000401d2025001601d102601d0004c0f800100061078019a01ce07301bb01cd02801cc004502901cb004607c01ca005307a01c9008807701c80052,
  unpack 15 0xe4002001e50cc01e4005502701e30092138001801e205d001f01e103301e0004d0d10019007202301de004402801dd004502901dc004608901db004a08d01da008a0f6003401d909e003701d802001d70079,
  unpack 15 0x21001401f4075002d01f302001f2004b0890009004f03c00e201f003d017701ef0f901ee011801a00b501ed08e01cf01ec0a501df01eb02301ea004405e01e9004806301e8004903e01e7007d06601e6005c,
  unpack 15 0xb20203006a09e0202008b0a4003602010e2003c02000b701ff006b0f6003d007402301fd004402801fc004502901fb0046124001a01fa08c000a01f9091000c01f8092000d01f707c01f6007f10f01f500a9,
  unpack 15 0xd10212007301e000f021102700180210070020f0086019020e0083022020d00a60610000020c0620001020b0670003020a068000402090750208005b0b30207005e0b80206005f0f80205006109f00240204,
  unpack 15 0xcd004302210cc0220005905d001f021f10b0042021e0e3021d007505b021c009e066001d021b07a002a005d01a00b5021901b01fe0218023021700440280216004502902150046124001a021413802130071,
  unpack 15 0x7102300047063022f00490b20027022e09f022d006a0620023022c01b000a022b019022a008306700030229068000402280b80227005f10c022600600a3003802250b5003f02240a5022300570c902220064,
  unpack 15 0xb5023f0065137023e009b0260017023d0b8003f023c025023b004c067023a005f019000302391360016023801b023700830770236009408e000b023507a002f0050023023300440280232004502902310046,
  unpack 15 0x20024e009f026024d00a2068000401d01350245024b071024a00470b2002702490e50248006c0b7024700970780028024607c002b005308c0234024402302430044028024200450630241004906200230240,
  unpack 15 0x670021025d033025c004d0b8025b005f0d10019025a0e2003c02590b5003f025808c0257006513802560072124025500730f60254007401b000a0253022001502520270018025108d00340250019024f0083,
  unpack 15 0x1b000b0085023026b0044028026a0045029026900460710268004705e026700480630266004903e0265007c077026400520b700280263135002e02620e50261006c0cc026000820b2025f009705d001f025e,
  unpack 15 0x77027b0052075027a008707c027900530700278008f09f0024027710f002d02761370275006e0bc0274007009e0273008b01d000e02720260017027107a002f02700850030026f025026e004c08e026d0050,
  unpack 15 0x88028a00890e2003202890a3003a02880250287007a01b000b0286136001602850fa02840077019028300830680004028202000120281021019b004b073024c027f078026c027e023027d0044029027c0046,
  unpack 15 0x5e029900480630298004903e0297007c0610296005a120002202950c702940054022029300911240015029205d001e02910330290004d0d100190073023028e0044028028d0045029028c004608e028b004a,
  unpack 15 0x62002302a807d002602a70b302a6005e0f902a500630ba003e0067037021a02a3121029e02a202302a1004402802a00045071029f004707d0114006201a00b5029d0890280029c0a0028f029b028029a0045,
  unpack 15 0x6302b70049073002702b60b8003c02b507702b4005206702b3005f0b702b2008e019000302b101a000702b00e5002102af078002802ae13502ad006c0a702ac006d01b02ab008307002aa008f091000c02a9,
  unpack 15 0xa502c600570a402c5008c09e003602c410e003902c30a002c20056122003b006802802c0004507102bf004701d000502be07c000802bd07800ac005302302bb004402802ba004507102b9004705e02b80048,
  unpack 15 0xbc002902d513702d4006f13602d30077025001602d20260017004c01a02c102d002802cf004502902ce004609f02cd006a01b000c02cc01902cb0083068000402ca10c02c900600f802c800610a3003802c7,
  unpack 15 0x9102d102e402302e3004402802e2004507102e1004705e02e000480b302df008d0e502de0098067002102dd0ba02dc006710f02db009d021001402da0f9003e02d902002d8004b07d02d700630fa001202d6,
  unpack 15 0xfa003502f313602f2007708502f1009007c02f0009501a000802ef025001602ee073002b02ed09e003002ec02602eb004c0a302ea007a09f02e9008b02002e800a30f8001002e710c003800510b202bc02e5,
  unpack 15 0x88003303020750301004f0610300005a01d000502ff021000602fe01902fd0084022000000a102302fb004402802fa004505e02f900480f602f80074067002102f701b000c02f6088003302f508d003402f4,
  unpack 15 0x1b000c031108800330310061030f005a019030e00830220000030d0680004030c10c030b0060021030a00a10250013030910f001403080260307004c1370017006e028030500450710304004701b000c0303,
  unpack 15 0xfa00120320136031f007707c031e009501a0008031d0250016031c073002b031b077031a0052078031900a40b700280318135002e009a08902fc031601a03060315023031400440280313004502903120046,
  unpack 15 0xa4032f006b070032e008f07a0025032d07d0026032c066032b005d0e4002000a80910317032902303280044028032700450710326004705e032500480670021032410f0323009d021001403220200321004b,
  unpack 15 0x23033e0044071033d004705e033c0048063033b00490f6033a00741350339006c0a70338006d0b2033700980620023033607300270335077033400520b30333005e01a00070332078002e03310b7003d0330,
  unpack 4 0x3801f1034203d02a403410e202e603400e5032a033f,
].flatten, 10, 835⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,2,3}, {4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 3 20,
    .hall {1,3,7} 0x1000000,
    .hall {1,10,15,20} 0x20000000000,
    .hall {3,14,19,20} 0x800000000000000000000], [
  unpack 3 0x18000500010290004000205300000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,2,3}, {0,1,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 4 13,
    .triangle 1 4 18,
    .triangle 1 5 12,
    .triangle 1 5 17,
    .triangle 1 6 14,
    .triangle 1 8 13,
    .triangle 1 8 20,
    .triangle 1 9 12,
    .triangle 1 9 20,
    .triangle 1 12 19,
    .triangle 1 13 19,
    .triangle 1 14 17,
    .triangle 1 14 18,
    .triangle 6 7 11,
    .triangle 6 7 16,
    .hall {1,3,7,10,14} 0x800000000,
    .hall {1,3,7,15,19} 0x10000000000,
    .hall {1,10,15,20} 0x20000000000,
    .hall {2,6,7,8,9} 0x2000000000000000000000000000000000,
    .hall {3,7,10,11,14} 0x4000000000000000000000000000000000000000,
    .hall {3,7,15,16,19} 0x80000000000000000000000000000000000000000,
    .hall {1,2,3,7,8,9} 0x60000000,
    .hall {1,2,10,12,13} 0x600000000,
    .hall {1,2,15,17,18} 0xc000000000,
    .hall {4,5,6,11,12} 0x20000200000000000000000000000000000,
    .hall {4,5,6,11,13} 0x20000000002000000000000000000000000,
    .hall {4,5,6,16,17} 0x400004000000000000000000000000000000,
    .hall {4,5,6,16,18} 0x400000000040000000000000000000000000,
    .hall {6,8,9,12,14} 0x200000000000000100000000000000000000000000000000000,
    .hall {6,8,9,13,14} 0x2000000000100000000000000000000000000000000000,
    .hall {8,12,14,17,19} 0x800000000080000000000000000000000000000000000000000000000000000000000000000000,
    .hall {8,12,14,19,20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
    .hall {9,13,14,18,19} 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {9,13,14,19,20} 0x10000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {1,2,4,5,6} 0xe000000], [
  unpack 15 0x230030000f028002f0010085002e001209e002d00130a3002c0014089000d002b08e000e002a061002900190660028001b0220000002702700010026021002500160260024001710f00090023137000b001e,
  unpack 15 0x23003f000f028003e0010085003d001209e003c00130a3003b0014089000d003a08e000e00390750038001807a0037001a02100020036026000300350220034001602700330017124000a0032138000c0020,
  unpack 15 0x1e004e00150210007004d0d10008004c022004b0016124000a00210230049000f028004800100290047001101b0046002208c000400450b50044001d022000500430bc000600420210041001610f0009001f,
  unpack 9 0x190031005701a0040005601d004a00550230054000f028005300100290052001101b0051002208c000400500c9004f001c,
].flatten, 7, 88⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,2,3}, {4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {2,4,5,6} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,2,3}, {0,1,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {2,4,5,6} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer9_checked : (layer9.all Package.checked) = true := by decide +kernel

def layer10 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2,3}, {4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 3 20,
    .hall {1,3,7} 0x1000000,
    .hall {1,10,15,20} 0x20000000000,
    .hall {3,14,19,20} 0x800000000000000000000], [
  unpack 3 0x18000500010290004000205300000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2,3}, {0,1,4}, {1,2}, {1,3}, {2,3}, {0,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 4 14,
    .triangle 1 4 19,
    .triangle 1 4 20,
    .triangle 1 5 14,
    .triangle 1 5 19,
    .triangle 1 5 20,
    .triangle 1 6 11,
    .triangle 1 6 14,
    .triangle 1 6 16,
    .triangle 1 6 19,
    .triangle 1 8 11,
    .triangle 1 8 16,
    .triangle 1 9 11,
    .triangle 1 9 16,
    .triangle 1 11 17,
    .triangle 1 11 18,
    .triangle 1 11 19,
    .triangle 1 12 16,
    .triangle 1 13 16,
    .triangle 1 14 16,
    .triangle 7 11 17,
    .triangle 7 11 18,
    .triangle 7 12 16,
    .triangle 7 13 16,
    .triangle 8 10 16,
    .triangle 8 11 15,
    .triangle 8 11 18,
    .triangle 8 13 16,
    .triangle 9 10 16,
    .triangle 9 11 15,
    .triangle 9 11 17,
    .triangle 9 12 16,
    .hall {1,3,7,10,14} 0x800000000,
    .hall {1,3,7,15,19} 0x10000000000,
    .hall {1,10,15,20} 0x20000000000,
    .hall {3,7,10,11,14} 0x4000000000000000000000000000000000000000,
    .hall {3,7,15,16,19} 0x80000000000000000000000000000000000000000,
    .hall {1,2,3,7,8,9} 0x60000000,
    .hall {4,8,11,12,14} 0x800000000000000000004000000000000000000000000,
    .hall {4,8,16,17,19} 0x10000000000000000000080000000000000000000000000,
    .hall {4,11,12,16,20} 0x10000000000000000000000000000000000000000100000000000000000000000000,
    .hall {4,11,12,17,20} 0x100000000000000000000000000000000000100000000000000000000000000,
    .hall {5,9,11,13,14} 0x100000000000000000000800000000000000000000000000000,
    .hall {5,9,16,18,19} 0x2000000000000000000010000000000000000000000000000000,
    .hall {5,11,13,16,20} 0x2000000000000000000000000000000000000000020000000000000000000000000000000,
    .hall {5,11,13,18,20} 0x200000000000000000000000000000020000000000000000000000000000000,
    .hall {6,8,9,12,14} 0x200000000000000100000000000000000000000000000000000,
    .hall {6,8,9,13,14} 0x2000000000100000000000000000000000000000000000,
    .hall {6,8,9,17,19} 0x4000000000000002000000000000000000000000000000000000,
    .hall {6,8,9,18,19} 0x40000000002000000000000000000000000000000000000,
    .hall {7,8,10,12,14} 0x400008000000000000000000000000000000000000000,
    .hall {7,8,15,17,19} 0x8000100000000000000000000000000000000000000000,
    .hall {7,9,10,13,14} 0x80000000010000000000000000000000000000000000000000,
    .hall {7,9,15,18,19} 0x1000000000200000000000000000000000000000000000000000,
    .hall {10,11,15,16,20} 0x40000400000000000000000000000000000000000000000000000000000000,
    .hall {11,14,16,19,20} 0x400000000000000400000000000000000000000000000000000000000000000000000000000000,
    .hall {0,2,4,6,8,11,12,17} 0x100000000000000000800000000020000000000000000000000000000000000,
    .hall {0,2,4,6,8,12,16,17} 0x10000000000000000000010000000000400000000000000000000000000000000000,
    .hall {0,2,5,6,9,11,13,18} 0x200000000000100000000000000020000000000000000000000000000000000,
    .hall {0,2,5,6,9,13,16,18} 0x2000000000000000000002000000000000000400000000000000000000000000000000000,
    .hall {1,2,4,5,6} 0xe000000,
    .hall {1,2,10,11,12,13} 0x700000000,
    .hall {1,2,15,16,17,18} 0xe000000000,
    .hall {0,1,2,3,4,5,11,16} 0x2106000000], [
  unpack 15 0x9e004d00230a3004c00240620000004b0670001004a068000200490b3004800260b80047002710c004600280f8004500290a40014004409f001600430b2004200320b7004100330e2001800400f600190036,
  unpack 15 0x7c0004005c07d0005005b0c8005a002a0cd0059002b1210058002c0f90057002d0a5001500560a0001700550c7005400340cc005300350e2001c00520f6001d003602300500020028004f0021029004e0022,
  unpack 15 0xce006b00300890006006a0fa001000691360068003702500130067026000e00660c8001e00650f9005f003a02300630020028006200210290061002209e006000230a3005e0024027000f003e0770003005d,
  unpack 15 0xf80070007a0280079002101b0078003c091000900770ba00760031089000600750b30074003801d000a00730f9001a007201e007100250c8000c003a023006f0020028006e002101b006d003c0910009006c,
  unpack 15 0xb80089003901d000b0088121001b008701e008600250cd000d003b0230084002001b0083003c08c000700820c90081002e0250080003f08e0008007f0210011007e0cd001f007d121007c003b0220012003d,
  unpack 10 0x190051009301a00640092020007b009110c00850090023008f002001b008e003c08c0007008d0b5008c002f025008b003f08e0008008a,
].flatten, 8, 148⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2,3}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {4}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer10_checked : (layer10.all Package.checked) = true := by decide +kernel

def layer11 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,4}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,4}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2,4}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer11_checked : (layer11.all Package.checked) = true := by decide +kernel

def layer12 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2,3,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {0,3,15,16,17,18,19,20} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 3 10,
    .hall {2,3,4} 0x200000000000,
    .hall {2,5,8,10} 0x10000000000000,
    .hall {3,6,9,10} 0x2000000000000000000], [
  unpack 3 0x2d000500010340004000204900000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 9 14,
    .triangle 2 10 13,
    .hall {2,4,8,9} 0x8000000000000,
    .hall {2,4,12,13} 0x80000000000000,
    .hall {2,5,8,10} 0x10000000000000,
    .hall {2,5,12,14} 0x100000000000000,
    .hall {3,6,9,10,13,14} 0x80000800000000000000000000000000000000000000000000000000], [
  unpack 6 0x33000b0002037000a000303400090004038000800050cb000000070df00010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {4}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 3 6,
    .hall {2,3,8} 0x200000000000,
    .hall {2,4,5,6} 0x1000000000000,
    .hall {3,6,9,10} 0x200000000000000000], [
  unpack 3 0x2d000500010300004000204500000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,4}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 6 19,
    .triangle 2 10 17,
    .hall {2,4,5,6} 0x1000000000000,
    .hall {2,4,16,17} 0x800000000000000,
    .hall {2,5,8,10} 0x10000000000000,
    .hall {2,8,16,19} 0x2000000000000000,
    .hall {3,6,9,10,17,19} 0x800000000000000000002000000000000000000000000000000000000], [
  unpack 6 0x30000b000203b000a00030340009000403d00080005091000000070e300010006,
].flatten, 4, 12⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer12_checked : (layer12.all Package.checked) = true := by decide +kernel

def layer13 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {3,6,9,10} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 9 14,
    .triangle 2 10 13,
    .hall {2,4,8,9} 0x8000000000000,
    .hall {2,4,12,13} 0x80000000000000,
    .hall {2,5,8,10} 0x10000000000000,
    .hall {2,5,12,14} 0x100000000000000,
    .hall {3,6,9,10,13,14} 0x80000800000000000000000000000000000000000000000000000000], [
  unpack 6 0x33000b0002037000a000303400090004038000800050cb000000070df00010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,3,7,11} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 9 14,
    .hall {2,4,8,9} 0x8000000000000,
    .hall {2,5,12,14} 0x100000000000000,
    .hall {3,6,9,10,14} 0x800000000000000000000000000000000000000000000000000], [
  unpack 3 0x3300050001038000400020cb00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 9 14,
    .triangle 2 10 13,
    .hall {2,4,8,9} 0x8000000000000,
    .hall {2,4,12,13} 0x80000000000000,
    .hall {2,5,8,10} 0x10000000000000,
    .hall {2,5,12,14} 0x100000000000000,
    .hall {3,6,9,10,13,14} 0x80000800000000000000000000000000000000000000000000000000], [
  unpack 6 0x33000b0002037000a000303400090004038000800050cb000000070df00010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2,3,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 9 14,
    .hall {2,4,8,9} 0x8000000000000,
    .hall {2,5,12,14} 0x100000000000000,
    .hall {3,6,9,10,14} 0x800000000000000000000000000000000000000000000000000], [
  unpack 3 0x3300050001038000400020cb00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 9 14,
    .triangle 2 10 13,
    .hall {2,4,8,9} 0x8000000000000,
    .hall {2,4,12,13} 0x80000000000000,
    .hall {2,5,8,10} 0x10000000000000,
    .hall {2,5,12,14} 0x100000000000000,
    .hall {3,6,9,10,13,14} 0x80000800000000000000000000000000000000000000000000000000], [
  unpack 6 0x33000b0002037000a000303400090004038000800050cb000000070df00010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {4}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 3 4 15,
    .hall {2,4,15,16,17} 0x8000000000000000000000000,
    .hall {3,4,8,9} 0x80000000000000000,
    .hall {3,7,15,19} 0x40000000000000000000], [
  unpack 3 0x63000500010430004000204e00000003,
].flatten, 3, 6⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer13_checked : (layer13.all Package.checked) = true := by decide +kernel

def layer14 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {0,3,4}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 4 19,
    .triangle 1 5 9,
    .triangle 1 5 13,
    .triangle 1 6 8,
    .triangle 1 6 12,
    .triangle 1 8 20,
    .triangle 1 9 20,
    .triangle 1 10 12,
    .triangle 1 10 13,
    .triangle 1 10 20,
    .triangle 1 12 19,
    .triangle 1 13 19,
    .triangle 1 14 19,
    .triangle 4 7 14,
    .triangle 4 10 15,
    .triangle 5 9 20,
    .triangle 6 8 20,
    .triangle 8 14 17,
    .triangle 9 14 16,
    .hall {1,3,7,10} 0x80000000,
    .hall {1,3,7,15,19} 0x10000000000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {2,4,7,8,9} 0x80000000000000000000000,
    .hall {2,4,15,16,17} 0x8000000000000000000000000,
    .hall {3,7,10,15,19} 0x200000000000000000000000000000000000000000000000000000000,
    .hall {1,2,3,7,8,9} 0x60000000,
    .hall {1,2,11,12,13} 0x600000000,
    .hall {1,3,7,11,14} 0x20000000000000000000000000000000800000000,
    .hall {4,5,6,8,10} 0x4000000000400000000000000000000000,
    .hall {4,5,6,9,10} 0x40000400000000000000000000000,
    .hall {4,5,6,12,14} 0x40000000004000000000000000000000000,
    .hall {4,5,6,13,14} 0x400004000000000000000000000000,
    .hall {4,8,9,16,19} 0x2000000000000000000000000080000000000000000000000000,
    .hall {4,8,9,17,19} 0x20000000000000000000080000000000000000000000000,
    .hall {5,8,10,12,14} 0x40000000004000000000000000000000000000000000000000000000,
    .hall {5,12,14,16,20} 0x400000000000000000000000000000000000000000000020000000000000000000000000000000,
    .hall {6,9,10,13,14} 0x80000800000000000000000000000000000000000000000000000000,
    .hall {6,13,14,17,20} 0x800000000000000000000000000000000000000004000000000000000000000000000000000000,
    .hall {8,12,16,19,20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
    .hall {9,13,17,19,20} 0x10000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {10,14,18,19,20} 0x2000000000000000000004000000000000000000000000000000000000000000000000000000000,
    .hall {1,2,4,5,6} 0xe000000], [
  unpack 15 0x62000d003708a0036001e01b000400350de0007003410f000a00330b6003200220bc0031002601d000500300920010002f01e002e0019137002d002501a0001002c0b90011002b067002a002101900000029,
  unpack 15 0xcd00120046067002a002001f00440013028004300140290042001505b00410016063004000170e1003f00180e60009003e05e000e003d086003c001c072003b001d139003a0028023000c00390a10038001b,
  unpack 15 0x23000c00550a10054001b062000d00530760052001f0220051001a01a000200500df0008004f124000b004e0cb004d00240d1004c002701e0006004b07d000f004a01d004900191360048002301b00030047,
  unpack 12 0x210045006101f00600013028005f0014029005e001505b005d0016063005c00170e1005b00180e60009005a05e000e00590860058001c0720057001d13900560028,
].flatten, 7, 98⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {0,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,3,7,11} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {3,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 4 19,
    .triangle 1 4 20,
    .triangle 1 5 9,
    .triangle 1 5 20,
    .triangle 1 6 12,
    .triangle 1 6 20,
    .triangle 1 8 20,
    .triangle 1 9 16,
    .triangle 1 9 20,
    .triangle 1 10 20,
    .triangle 1 12 17,
    .triangle 1 12 19,
    .triangle 1 13 19,
    .triangle 4 7 14,
    .triangle 4 10 11,
    .triangle 4 10 20,
    .triangle 4 11 19,
    .triangle 4 14 19,
    .triangle 5 9 20,
    .triangle 5 13 19,
    .triangle 6 7 20,
    .triangle 6 8 20,
    .triangle 6 12 19,
    .triangle 8 14 17,
    .triangle 9 14 16,
    .triangle 10 12 17,
    .triangle 10 13 16,
    .hall {1,7,15,19} 0x10000000000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {2,4,7,8,9} 0x80000000000000000000000,
    .hall {2,4,11,12,13} 0x800000000000000000000000,
    .hall {3,5,8,10,12} 0x40000000000000000000000000000000000000000000000000000000,
    .hall {3,5,8,10,14} 0x4000000000000000000000000000000000000000000000,
    .hall {3,6,9,10,13} 0x80000000000000000000000000000000000000000000000000000000,
    .hall {3,6,9,10,14} 0x800000000000000000000000000000000000000000000000000,
    .hall {3,10,14,18,19} 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {3,10,14,18,20} 0x4000000000000000000000000000000000000000000000000000000000,
    .hall {1,2,7,8,9} 0x60000000,
    .hall {1,2,11,12,13} 0x600000000,
    .hall {1,2,15,16,17} 0x6000000000,
    .hall {2,4,8,9,16,17} 0x2000020000000000000000000000000000000000000000000000,
    .hall {3,7,10,11,14} 0x20000000000000020000000000000000000000000000000000000000,
    .hall {4,5,6,8,10} 0x4000000000400000000000000000000000,
    .hall {4,5,6,9,10} 0x40000400000000000000000000000,
    .hall {4,5,6,12,14} 0x40000000004000000000000000000000000,
    .hall {4,5,6,13,14} 0x400004000000000000000000000000,
    .hall {4,8,9,16,19} 0x2000000000000000000000000080000000000000000000000000,
    .hall {4,8,9,17,19} 0x20000000000000000000080000000000000000000000000,
    .hall {4,12,13,16,20} 0x2000000000000000000000000000000000000000000000100000000000000000000000000,
    .hall {4,12,13,17,20} 0x20000000000000000000000000000000000000000100000000000000000000000000,
    .hall {5,8,10,16,19} 0x400000000000000000000000010000000000000000000000000000000,
    .hall {5,12,14,16,20} 0x400000000000000000000000000000000000000000000020000000000000000000000000000000,
    .hall {6,9,10,17,19} 0x800000000000000000002000000000000000000000000000000000000,
    .hall {6,13,14,17,20} 0x800000000000000000000000000000000000000004000000000000000000000000000000000000,
    .hall {7,11,15,19,20} 0x400000000000000000000800000000000000000000000000000000000000000,
    .hall {8,12,16,19,20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
    .hall {9,13,17,19,20} 0x10000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {1,2,4,5,6} 0xe000000,
    .hall {1,6,7,9,10} 0x20000000000000000000000000c8000000], [
  unpack 15 0x12400480038022000c00470210046002601b0004004510f000b00440bc0043003701900420039067000000410680001004001d0006003f01e003e00250cd003d002e10d003c00310250007003b026000a0027,
  unpack 15 0xb9005700280670056002e019000000550fa0010005413700170053092005200350a70051003601b000500500850014004f01a004e003901e0002003a028004c001b029004b001c01a0003004a0d100120049,
  unpack 15 0xbc0015006610f0065003712400640038021000b0063022000c002607d004d00610280060001b029005f001c05f005e001e0b6005d00200cb005c00220e6005b002401f0009005a136005900330cd00180058,
  unpack 15 0xcb00750022139007400230620073002c0a1000d0072067001100710dd007000290cd006f002e0b9006e002f05e000e006d1370017006c1360018006b086006a002a07d00690033092006800350d100120067,
  unpack 15 0x8a0084002c0760083002d07c00820032091008100341240013008010f0016007f0bc007e00370d1007d003801d0006007c01e0008002508a0062007a0280079001b05b0078001d05f0077001e0b600760020,
  unpack 15 0x290093001c05b0092001d05f0091001e0de0090001f0df008f00210e6008e002405e008d002b0dd000e008c068000f008b0a1008a00291210089003010d00880031062000d00870e3001900860e2001a0085,
  unpack 1 0x72007b0094,
].flatten, 8, 149⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {0,3,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 4 19,
    .triangle 1 4 20,
    .triangle 1 5 13,
    .triangle 1 6 8,
    .triangle 1 8 13,
    .triangle 1 8 17,
    .triangle 1 8 20,
    .triangle 1 9 12,
    .triangle 1 9 20,
    .triangle 1 10 20,
    .triangle 1 12 19,
    .triangle 1 13 16,
    .triangle 1 13 19,
    .triangle 1 14 19,
    .triangle 4 7 14,
    .triangle 4 10 11,
    .triangle 4 10 15,
    .triangle 4 14 15,
    .triangle 5 13 19,
    .triangle 6 8 20,
    .triangle 8 13 18,
    .hall {1,7,15,19} 0x10000000000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {2,4,7,8,9} 0x80000000000000000000000,
    .hall {2,4,11,12,13} 0x800000000000000000000000,
    .hall {2,4,15,16,17} 0x8000000000000000000000000,
    .hall {1,2,7,8,9} 0x60000000,
    .hall {1,2,11,12,13} 0x600000000,
    .hall {1,2,15,16,17} 0x6000000000,
    .hall {1,3,7,10,11} 0x20000000000000000000000000000000000000000000000080000000,
    .hall {1,3,7,11,14} 0x20000000000000000000000000000000800000000,
    .hall {2,4,8,9,12,13} 0x200002000000000000000000000000000000000000000000000,
    .hall {3,10,15,18,19,20} 0x4200000000000000000000000000000000000000000000000000000000,
    .hall {3,14,15,18,19,20} 0x2200000000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {4,5,6,8,10} 0x4000000000400000000000000000000000,
    .hall {4,5,6,13,14} 0x400004000000000000000000000000,
    .hall {4,8,9,17,19} 0x20000000000000000000080000000000000000000000000,
    .hall {4,12,13,16,20} 0x2000000000000000000000000000000000000000000000100000000000000000000000000,
    .hall {5,8,10,18,19} 0x40000000000000010000000000000000000000000000000,
    .hall {6,13,14,18,20} 0x8000000000000000000000000000000000004000000000000000000000000000000000000,
    .hall {8,12,16,19,20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
    .hall {9,13,17,19,20} 0x10000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {1,2,4,5,6} 0xe000000], [
  unpack 15 0x1d0038001a01b000300370190036002a06700000035068000100340b9003300241210032002502600050031025000b001c028002f0015029002e001601e0007002d10f000a002c01d002b001a0bc00060028,
  unpack 15 0x2800470015029004600160b50045001f01d00040044124000c004301e0042001a0d10008002902100300040028003f0015029003e0016022003d001b01a0002003c124000c003b0d1003a002901e00080039,
  unpack 15 0x220048005602800550015029005400160b50053001f0210052001b10f000a00510bc0050002801d0006004f0920013004e01e004d001a123004c00270d10008004b0ba0014004a07c0049002612400120029,
  unpack 15 0x62006500230a1000e0064135001100630230062001e139000d002108600580060029005f001605f005e0018063005d001905e005c00220dd000f005b0e10010005a01f0059001d0e6000900200c900410057,
  unpack 4 0x76006100690280068001505b0067001706300660019,
].flatten, 7, 106⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,2,3}, {4}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {2,4,5,6} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,2,3}, {0,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,3,7,11} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2,3}, {4}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 3 5 17,
    .triangle 3 6 16,
    .hall {3,5,8,10} 0x100000000000000000,
    .hall {3,6,9,10} 0x200000000000000000,
    .hall {3,8,16,19} 0x80000000000000000000,
    .hall {3,9,17,19} 0x100000000000000000000,
    .hall {2,4,5,6,16,17} 0x400004000000000000000000000000000000], [
  unpack 6 0x44000b0002045000a000304f000900040500008000507a0000000708e00010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2,3}, {0,4,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,3,7,11} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer14_checked : (layer14.all Package.checked) = true := by decide +kernel

def layer15 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {4}, {5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 5 17,
    .triangle 2 6 16,
    .hall {2,5,8,10} 0x800000000000,
    .hall {2,6,9,10} 0x1000000000000,
    .hall {2,8,16,19} 0x400000000000000,
    .hall {2,9,17,19} 0x800000000000000,
    .hall {4,5,6,16,17} 0x400004000000000000000000000000000000], [
  unpack 6 0x2f000b0002030000a000303a0009000403b0008000507a0000000708e00010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {4}, {0,1,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 5 17,
    .triangle 2 6 16,
    .hall {2,5,8,10} 0x800000000000,
    .hall {2,6,9,10} 0x1000000000000,
    .hall {2,8,16,19} 0x400000000000000,
    .hall {2,9,17,19} 0x800000000000000,
    .hall {4,5,6,16,17} 0x400004000000000000000000000000000000], [
  unpack 6 0x2f000b0002030000a000303a0009000403b0008000507a0000000708e00010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {4}, {1,2,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {3,4,12,13} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {4}, {0,1,2,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 5 17,
    .triangle 2 6 16,
    .hall {2,5,8,10} 0x800000000000,
    .hall {2,6,9,10} 0x1000000000000,
    .hall {2,8,16,19} 0x400000000000000,
    .hall {2,9,17,19} 0x800000000000000,
    .hall {4,5,6,16,17} 0x400004000000000000000000000000000000], [
  unpack 6 0x2f000b0002030000a000303a0009000403b0008000507a0000000708e00010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {4}, {1,2,3,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 5 17,
    .triangle 2 6 16,
    .hall {2,5,8,10} 0x800000000000,
    .hall {2,6,9,10} 0x1000000000000,
    .hall {2,8,16,19} 0x400000000000000,
    .hall {2,9,17,19} 0x800000000000000,
    .hall {3,4,5,6,16,17} 0x400004000000000000000000000000000000], [
  unpack 6 0x2f000b0002030000a000303a0009000403b0008000507a0000000708e00010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {4}, {0,1,2,3,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 5 17,
    .triangle 2 6 16,
    .hall {2,5,8,10} 0x800000000000,
    .hall {2,6,9,10} 0x1000000000000,
    .hall {2,8,16,19} 0x400000000000000,
    .hall {2,9,17,19} 0x800000000000000,
    .hall {4,5,6,16,17} 0x400004000000000000000000000000000000], [
  unpack 6 0x2f000b0002030000a000303a0009000403b0008000507a0000000708e00010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,4}, {0,2,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 5 13,
    .triangle 1 6 8,
    .triangle 1 8 13,
    .triangle 1 8 17,
    .triangle 1 8 18,
    .triangle 1 8 20,
    .triangle 1 9 20,
    .triangle 1 10 13,
    .triangle 1 12 19,
    .triangle 1 13 16,
    .triangle 1 13 18,
    .triangle 1 13 19,
    .triangle 4 7 20,
    .triangle 4 11 19,
    .triangle 5 7 20,
    .triangle 5 9 20,
    .triangle 5 13 15,
    .triangle 6 7 12,
    .triangle 6 8 15,
    .triangle 6 11 19,
    .triangle 6 12 19,
    .triangle 7 12 17,
    .triangle 8 14 15,
    .triangle 8 14 17,
    .triangle 9 11 16,
    .triangle 9 11 18,
    .triangle 9 12 15,
    .triangle 9 12 18,
    .triangle 9 14 16,
    .triangle 10 12 17,
    .triangle 10 13 16,
    .hall {1,2,7,8} 0x20000000,
    .hall {1,2,7,15,19} 0x10000000000,
    .hall {1,3,11,13} 0x400000000,
    .hall {1,3,11,15,20} 0x20000000000,
    .hall {2,4,7,8,9} 0x80000000000000000000000,
    .hall {2,5,7,8,10} 0x10000000000000000000000000000,
    .hall {2,7,8,15,19} 0x8000000000000000000000000000000000000000000000,
    .hall {3,4,11,12,13} 0x800000000000000000000000,
    .hall {3,6,11,13,14} 0x20000000000000000000000000000000000,
    .hall {3,11,13,15,20} 0x1000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {1,2,3,7,9,11} 0x100000000000000000000000000000000000000000040000000,
    .hall {1,2,3,7,11,12} 0x8000000000000000000000000000000200000000,
    .hall {2,4,8,9,16,19} 0x2000000000000000000000000080000000000000000000000000,
    .hall {3,4,12,13,17,20} 0x20000000000000000000000000000000000000000100000000000000000000000000,
    .hall {4,5,6,8,9} 0x4000040000000000000000000000000000,
    .hall {4,5,6,12,13} 0x40000400000000000000000000000000000,
    .hall {4,8,9,12,13} 0x200002000000000000000000000000000000000000000000000,
    .hall {4,8,9,16,17} 0x2000020000000000000000000000000000000000000000000000,
    .hall {4,8,9,17,19} 0x20000000000000000000080000000000000000000000000,
    .hall {4,12,13,16,17} 0x2000020000000000000000000000000000000000000000000000000000000000000000000,
    .hall {4,12,13,16,20} 0x2000000000000000000000000000000000000000000000100000000000000000000000000,
    .hall {5,8,10,12,14} 0x40000000004000000000000000000000000000000000000000000000,
    .hall {5,8,10,16,18} 0x400000000040000000000000000000000000000000000000000000000,
    .hall {5,12,14,16,18} 0x400000000040000000000000000000000000000000000000000000000000000000000000000000,
    .hall {5,12,14,18,20} 0x40000000000000000000000000000000000020000000000000000000000000000000,
    .hall {6,9,10,13,14} 0x80000800000000000000000000000000000000000000000000000000,
    .hall {6,9,10,17,18} 0x800008000000000000000000000000000000000000000000000000000,
    .hall {6,9,10,17,19} 0x800000000000000000002000000000000000000000000000000000000,
    .hall {6,9,10,18,19} 0x8000000000000002000000000000000000000000000000000000,
    .hall {6,13,14,17,18} 0x800008000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {7,9,15,17,19} 0x1000000000100000000000000000000000000000000000000000,
    .hall {7,11,15,19,20} 0x400000000000000000000800000000000000000000000000000000000000000,
    .hall {8,12,16,19,20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
    .hall {9,13,17,19,20} 0x10000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {11,12,15,16,20} 0x8000080000000000000000000000000000000000000000000000000000000000000,
    .hall {11,14,15,18,20} 0x200000000000000200000000000000000000000000000000000000000000000000000000000000,
    .hall {1,5,15,16,18} 0x100000000000000000000a004000000,
    .hall {1,6,7,9,10} 0x20000000000000000000000000c8000000,
    .hall {1,6,15,17,18} 0x20000000000000000000000000c008000000], [
  unpack 15 0xfa001300530a70052003e068000c005107d000e005010d004f002c121004e003310e004d00370250009004c0cf001b004b0e3004a003902700490043123000a00480de001d00470b6004600341370017003c,
  unpack 15 0x27006200450ba000400610cb001c00600e2005f00350df001e003801d005d001f022005c002105b005b0023070005a002408900590027120005800280b5000200570c90056002f01a0000005507800100054,
  unpack 15 0x1360071003607d00700037135006f00420a7000e006e072000f006d0b60016006c086006b002d0de006a00340fa0069003e01b00010068067000d006708d0012006610d001d00650cd0064002b12100630032,
  unpack 15 0x2900800022070007f00240b7007e002505f007d00260b50002007c124000b007b0c9007a002f0d10079004001e000600780c800770029026000300760e30075003a0cf0074003b0f90019007310e001b0072,
  unpack 15 0x9f008f002a0cd008e0030067008d00310fa000d008c0f70018008b0a7008a003e10b00890041068000c00880cc001a008710d0086002c0a40015003d091005e008401d0083001f0280082002002200810021,
  unpack 15 0x1d009e001f028009d0020022009c0021029009b002205b009a002305f009900260b5000200980bc00050097124000b00960c90095002f10f0094003f0d10093004001e00060092021000800910c800900029,
  unpack 15 0xcf00ad003b10e001b00ac13600ab003607d00aa00370a7000e00a9072000f00a808600a7002d0fa00a6003e01b000100a5067000d00a40cd00a3002b01f00a200440df000700a10cb001c00380b90085009f,
  unpack 15 0x2900bc002207000bb002405f00ba00260b5000200b90bc000500b8124000b00b70c900b6002f10f00b5003f0d100b4004001e000600b3021000800b209f00b1002a08a00b0002e085001100af091001400ae,
  unpack 4 0x7600a000c001d00bf001f02800be002002200bd0021,
].flatten, 8, 193⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,4}, {2,3,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {3,6,13,14} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer15_checked : (layer15.all Package.checked) = true := by decide +kernel

def layer16 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0,1,4}, {0,2,3,5}, {1,2}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 4 14,
    .triangle 1 4 20,
    .triangle 1 5 13,
    .triangle 1 5 19,
    .triangle 1 5 20,
    .triangle 1 6 8,
    .triangle 1 6 20,
    .triangle 1 8 13,
    .triangle 1 8 18,
    .triangle 1 8 20,
    .triangle 1 9 14,
    .triangle 1 9 18,
    .triangle 1 9 20,
    .triangle 1 10 13,
    .triangle 1 10 17,
    .triangle 1 10 20,
    .triangle 1 12 19,
    .triangle 1 13 16,
    .triangle 1 13 18,
    .triangle 1 13 19,
    .triangle 1 14 16,
    .triangle 1 14 17,
    .triangle 1 14 19,
    .triangle 2 6 20,
    .triangle 2 13 18,
    .triangle 2 14 17,
    .triangle 4 7 14,
    .triangle 4 7 18,
    .triangle 4 7 20,
    .triangle 4 10 20,
    .triangle 4 11 19,
    .triangle 5 7 13,
    .triangle 5 7 17,
    .triangle 5 7 20,
    .triangle 5 9 15,
    .triangle 5 9 20,
    .triangle 5 11 17,
    .triangle 5 11 19,
    .triangle 5 13 15,
    .triangle 6 7 12,
    .triangle 6 7 16,
    .triangle 6 8 11,
    .triangle 6 8 15,
    .triangle 6 11 16,
    .triangle 6 11 19,
    .triangle 6 12 19,
    .triangle 7 12 17,
    .triangle 7 12 18,
    .triangle 7 13 16,
    .triangle 7 14 16,
    .triangle 7 14 17,
    .triangle 8 13 15,
    .triangle 8 13 18,
    .triangle 8 14 15,
    .triangle 8 14 17,
    .triangle 9 11 16,
    .triangle 9 11 18,
    .triangle 9 12 15,
    .triangle 9 12 18,
    .triangle 9 14 15,
    .triangle 10 11 17,
    .triangle 10 12 17,
    .triangle 10 13 15,
    .triangle 10 13 16,
    .hall {1,2,7,8} 0x20000000,
    .hall {1,2,7,15,19} 0x10000000000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {2,4,7,8,9} 0x80000000000000000000000,
    .hall {2,5,7,8,10} 0x10000000000000000000000000000,
    .hall {2,7,8,15,19} 0x8000000000000000000000000000000000000000000000,
    .hall {2,7,8,16,19} 0x80000000000000000000000000000000000000000,
    .hall {3,6,11,13,14} 0x20000000000000000000000000000000000,
    .hall {1,2,7,11,12} 0x8000000000000000000000000000000200000000,
    .hall {1,3,11,13,14} 0xc00000000,
    .hall {2,4,8,9,16,19} 0x2000000000000000000000000080000000000000000000000000,
    .hall {2,5,8,10,16,19} 0x400000000000000000000000010000000000000000000000000000000,
    .hall {3,4,5,6,12,13} 0x40000400000000000000000000000000000,
    .hall {3,4,5,6,12,14} 0x40000000004000000000000000000000000,
    .hall {3,4,5,6,13,14} 0x400004000000000000000000000000,
    .hall {3,5,11,12,13,14} 0x500000000000000000000000000000,
    .hall {3,6,13,14,17,18} 0x800008000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {3,6,13,14,17,20} 0x800000000000000000000000000000000000000004000000000000000000000000000000000000,
    .hall {3,6,13,14,18,20} 0x8000000000000000000000000000000000004000000000000000000000000000000000000,
    .hall {3,6,15,17,18,20} 0x4200000000000000000000000000000000000,
    .hall {3,11,13,14,17,20} 0x800000000000000100000000000000000000000000000000000000000000000000000000000000,
    .hall {3,11,13,14,18,20} 0x8000000000200000000000000000000000000000000000000000000000000000000000000,
    .hall {3,13,15,17,18,20} 0x9000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {3,14,15,17,18,20} 0xa00000000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {4,5,6,8,9} 0x4000040000000000000000000000000000,
    .hall {4,5,6,8,10} 0x4000000000400000000000000000000000,
    .hall {4,5,6,16,17} 0x400004000000000000000000000000000000,
    .hall {4,5,6,17,18} 0x4000040000000000000000000000000,
    .hall {4,8,9,12,13} 0x200002000000000000000000000000000000000000000000000,
    .hall {4,12,13,16,17} 0x2000020000000000000000000000000000000000000000000000000000000000000000000,
    .hall {4,12,13,16,20} 0x2000000000000000000000000000000000000000000000100000000000000000000000000,
    .hall {4,12,13,17,20} 0x20000000000000000000000000000000000000000100000000000000000000000000,
    .hall {5,8,10,12,14} 0x40000000004000000000000000000000000000000000000000000000,
    .hall {5,8,10,16,18} 0x400000000040000000000000000000000000000000000000000000000,
    .hall {5,8,10,18,19} 0x40000000000000010000000000000000000000000000000,
    .hall {5,12,14,16,18} 0x400000000040000000000000000000000000000000000000000000000000000000000000000000,
    .hall {5,12,14,16,20} 0x400000000000000000000000000000000000000000000020000000000000000000000000000000,
    .hall {5,12,14,18,20} 0x40000000000000000000000000000000000020000000000000000000000000000000,
    .hall {6,9,10,17,19} 0x800000000000000000002000000000000000000000000000000000000,
    .hall {6,9,10,18,19} 0x8000000000000002000000000000000000000000000000000000,
    .hall {7,9,15,17,19} 0x1000000000100000000000000000000000000000000000000000,
    .hall {7,10,15,18,19} 0x200000000000000200000000000000000000000000000000000000000,
    .hall {7,11,15,19,20} 0x400000000000000000000800000000000000000000000000000000000000000,
    .hall {8,12,16,19,20} 0x80000000000000000000100000000000000000000000000000000000000000000000,
    .hall {9,13,17,19,20} 0x10000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {10,14,18,19,20} 0x2000000000000000000004000000000000000000000000000000000000000000000000000000000,
    .hall {11,12,15,16,20} 0x8000080000000000000000000000000000000000000000000000000000000000000,
    .hall {0,1,2,3,7,9,11,15} 0x1100000000000000000000000000000000000000000040000000,
    .hall {0,1,2,3,7,10,11,15} 0x220000000000000000000000000000000000000000000000080000000,
    .hall {0,2,3,11,12,13,14,20} 0x4180000000000000,
    .hall {0,2,15,16,17,18,19,20} 0x5800000000000000,
    .hall {0,3,4,6,9,13,14,17} 0x800000000000000000000000000800000000000000000000000004000000000000000000000000,
    .hall {0,3,4,6,9,13,17,20} 0x20000000000000004000000000100000000000000000000000000,
    .hall {0,3,5,6,10,13,14,18} 0x8000000000000000080000000000000000000000000400000000000000000000000000000,
    .hall {0,3,5,6,10,14,18,20} 0x4000000000000000000004000020000000000000000000000000000000,
    .hall {2,6,7,8,9,10} 0x6000000000000000000001000000000000,
    .hall {2,7,8,9,17,19} 0x20000100000000000000000000000000800000000000000,
    .hall {2,7,8,10,18,19} 0x40000200000000000000000000000001000000000000000,
    .hall {3,6,7,9,10,13} 0x80000000000000010000002000000000000000000000000000000000,
    .hall {3,6,7,9,10,14} 0x800000000020000002000000000000000000000000000000000,
    .hall {0,1,2,3,7,11,15,17} 0x100000000000000000000100000000000000000000000000800004000000000,
    .hall {0,2,3,4,9,12,13,17} 0x20000000000000000200000000000000000000000000000000000880000000000000,
    .hall {0,2,3,4,11,12,13,20} 0x100800000004080000000000000,
    .hall {0,2,3,5,10,12,14,18} 0x40000000000040000000000000000000000000000000000000001100000000000000,
    .hall {0,2,3,5,11,12,14,20} 0x20100000000000004100000000000000,
    .hall {0,2,4,5,6,8,12,16} 0x444000000000000000000001000000000000,
    .hall {0,2,4,5,8,12,16,20} 0x100000000000000020000100000000004000000000000000,
    .hall {1,3,6,7,9,10} 0x20000000000000000000000000c8000000,
    .hall {1,3,6,15,17,18} 0x20000000000000000000000000c008000000,
    .hall {1,5,15,16,18} 0x100000000000000000000a004000000,
    .hall {2,8,11,12,16,20} 0x80000000000000100800000000000000000000000000004000000000000000,
    .hall {3,7,9,11,13,14} 0x900000000030000000000000000000000000000000000000000,
    .hall {3,7,10,11,13,14} 0xa0000000000000030000000000000000000000000000000000000000,
    .hall {0,1,2,3,5,11,12,15} 0x8000000000000000000000000000000000001100000000000000000000204000000,
    .hall {0,2,3,4,9,13,17,20} 0x20000000000000000000000000100000000004880000000000000,
    .hall {0,2,3,5,11,12,15,20} 0x8000000000000000000000000000000000021100000000000004000000000000000,
    .hall {0,2,3,7,9,11,15,20} 0x21100000000800000000000000000000000004000000000000000,
    .hall {0,2,3,7,10,11,15,20} 0x4220000000000000800000000000000000000000004000000000000000,
    .hall {0,2,3,7,11,13,15,20} 0x1000000000000000000000000000000810000000000000000000000004080000000000000,
    .hall {0,2,3,7,11,14,15,20} 0x200000000000000000000000000000000000820000000000000000000000004100000000000000,
    .hall {0,2,3,7,11,15,17,20} 0x100000000000000000000900000000000000000000000004800000000000000,
    .hall {0,2,3,11,12,13,17,20} 0x20000100000000000000000000000000000000000000000000004880000000000000,
    .hall {0,2,3,11,12,14,18,20} 0x40000200000000000000000000000000000000000000000000005100000000000000,
    .hall {1,3,4,5,6,12} 0x4000000000000000000000000020e000000,
    .hall {1,3,4,6,12,13} 0x4000000000000000000000000060a000000,
    .hall {1,3,5,6,12,14} 0x40000000000000000000000000a0c000000,
    .hall {1,3,6,7,9,13} 0x10000002000000000000000000000000448000000,
    .hall {1,3,6,7,10,14} 0x20000002000000000000000000000000888000000,
    .hall {1,3,7,9,10,13} 0x800000000000000100000000000000000000000000000004c0000000,
    .hall {2,7,8,9,11,13} 0x100002800010000000000000000000000000080000000000000], [
  unpack 15 0x91002d006702800a600410b700a50045092001700a408d00a30053086002a00a207200a1005805e00a000590e6001d009f139009e006d07d009d00760230016009c0d10023009b022009a00491240013006c,
  unpack 15 0x10d00b6005f0d100b5007407d002300b40a4002e00b310e00b200650cc00b10068078002200b00b5000700af025001100ae027001200ad0c900ac005c01a00ab0085076000200aa0cf003a00a908a00a8004c,
  unpack 15 0x270008008501d00c4004002800c3004102900c200420b700c100450bc000900c010f00bf006b021001000be09f00bd0048092001700bc12300bb005208d00ba0053086002a00b907200b8005812100b7005e,
  unpack 15 0x7d002300d40a4002e00d30a0003000d213600d100640cc00d000680e600cf007601f000f00ce078002200cd02300cc00490df00cb0098025001400ca0e2003f00c907c00c8004b0ba00c7006101a000300c6,
  unpack 15 0x2900e300420b700e200450a300e100460bc000900e010f00df006b021001000de09f00dd0048092001700dc08d00db0053086002a00da07200d9005812100d8005e10d00d7005f0d100d6007401e000c00d5,
  unpack 15 0x21001000f209f00f10048085002700f008600ef007701b000500ee0a1001a00ed0cb00ec007b01e000a00eb139001600ea0e600e9006d01f000f008306800a700e702200c500e601d00e5004002800e40041,
  unpack 15 0xa1001a01010220100004901f00ff00970df000d00fe026000e00fd0a000fc007a02700fb0084123001200fa076001f007501d00f8004002800f7004102900f6004205b00f500430bc000900f410f00f3006b,
  unpack 15 0x2801100041029010f004205b010e0043070010d00440b7010c00450bc0009010b10f010a006b0210010010909f0108004808500270107091002d01060e3010500660860104007701b0005010308d002a0102,
  unpack 15 0x10f011f006b0210010011e09f011d00480850027011c086011b007701b0005011a0760119004e0a0001f01180df0117007a01f000d0116124001301150d10114006c01e000c008302300f9011201d01110040,
  unpack 15 0x1b0005012e08d002a012d076012c004e0a0001f012b023012a004901e012900960cb000a0128027000b0127137012600730260015008401d012400400280123004102901220042070012100440bc00090120,
  unpack 15 0x620113013d0220125013c01d013b0040028013a004102901390042070013800440b7013700450bc0009013610f0135006b0210010013409f0133004808500270132091002d01310cf01300067086012f0077,
  unpack 15 0x1b0005014c023014b00490190000009401d0149004002801480041029014700420bc0009014610f0145006b021001001440760143004c0620142004d01b0005014101a00020140019013f009302300000095,
  unpack 15 0x850027008303000e8015a08a013e0159086015501580a3015700460850156007708e00280081022014a015401d0153004002801520041029015100420bc0009015010f014f006b0210010014e062014d004d,
  unpack 15 0x121016a005d0a0003001690b500070168124001301670c90166005c0d10165006c01e000c016410e003a01631360162006307d0161006501a000401600a10031015f0df015e008808a015d009301f000d015c,
  unpack 15 0x13700190179092017800510f8017700541350176005701b000601750b6003501740de01730060019000101720a7001c01710fa0170006a091002c016f0e3016e00660cf016d00670dd003c016c10d003d016b,
  unpack 15 0x1e018800960cb000a0187062018600730a1001a007b01d01840040028018300410290182004205b018100430b7018000450a3017f0046089017e00470bc0009017d10f017c006b0210010017b09f017a0048,
  unpack 15 0x1350197005701b000601960b6003501950de01940060019000101930a7001c01920fa0191006a091002c01900e3018f006610d003d018e121018d005d0a00030018c023018b004908a018a009408500270189,
  unpack 15 0xfa002c006a022018501a501d01a4004002801a3004102901a2004205b01a100430b701a000450a3019f0046089019e00470bc0009019d10f019c006b0210010019b09f019a00481370019019909201980051,
  unpack 15 0x1d01b5004002901b4004207001b300440b701b2004508901b100470bc000901b0137001901af13501ae00570b6003501ad0de01ac006010d01ab005f07d01aa00820a7002101a90e3003d01a809101a70066,
  unpack 15 0xc901c4005c10e003a01c313601c200630a1003101c113501c0008f0b6003501bf0de01be006010d003d01bd12101bc005d0a0003001bb0cb01ba00870cc003b01b901e01b8006f0d1000c008c06801a601b6,
  unpack 15 0x7001d300440b701d200450a301d1004608901d0004703701cf00710a7002101ce0fa01cd006a091002c01cc0e301cb00660cf01ca0067123001801c90f901c8005512001c700560b5003301c60c8003801c5,
  unpack 15 0xbc000901e210f01e1006b021001001e009f01df00480a7002101de0fa01dd006a091002c01dc0cf01db00670a5002f01da0c9003a01d90b501d8005c0ba01d70079120003301d61230034005602901d40042,
  unpack 15 0xcf01f1006713601f000630de01ef007f0f901ee00920a1003101ed0c8003801ec10d003d01eb12101ea005d13501bc008f01d01e8004002801e7004102901e6004207001e500440b701e4004508901e30047,
  unpack 15 0x91002c02000ba01ff00620cf01fe00670c9003a01fd0b501d7005c03c01d501fb10e01e901fa02901f9004207001f800440a301f7004608901f600470a7002101f50fa01f4006a091002c01f30e301f20066,
  unpack 15 0x1e000a008303801b7020e07d01fc020d01d020c0040029020b004205b020a00430b702090045089020800470bc0009020710e0206006507402050080068020400820a7001c02030fa0202006a07c00250201,
  unpack 15 0x70021e00440a3021d004603c021c00721230018021b137021a00500920219005201b00060218139001602170e60216006d01f000f021507a002002140a10032021308e0212005a085002802110cb0210007b,
  unpack 15 0xb50033022d0c9022c005c0780026022b0260015022a0cc022900680f80228007c10b003902270f70226006e08e002b022507a0224005a0740024022301a0222008907d0004008b02802200041029021f0042,
  unpack 15 0xdf023c007a01f000d00830a40221023a01d0239004002802380041029023700420b702360045089023500470bc0009023410f0233006b0210010023203c0231007212300180230137022f0050120022e0056,
  unpack 15 0x10f024b006b0210010024a09f0249004803c02480072123001802470920246005201b000602450a0001f02440220243004901a00020242124001302410d10240006c08a023f009501e000c023e0850027023d,
  unpack 15 0xe1003e025a0a502590069066001b025810e002f025707a0256005b07d025500650a4002002540a7002102530f800240090023023b025101d02500040028024f0041029024e0042070024d00440bc0009024c,
  unpack 15 0x760252026901d02680040028026700410290266004205b02650043070026400440bc0009026310f0262006b0210010026109f0260004803c025f00721230018025e120025d0056074025c004f0df025b0075,
  unpack 15 0x89027800470bc0009027710f0276006b0210010027509f027400480a7001c02730fa0272006a091002c02710e3027000660a4002e026f0de003d026e0b6026d00600b9026c00781350035026b13700360057,
  unpack 15 0xa00030028710e003a02860dd003c0285136028400631200283008e0a1003102820df028100880e1003e028001f027f00700e6000f008d01d027d0040028027c0041029027b004205b027a00430b702790045,
  unpack 15 0xf7029600860c80037009910d027e02940290293004205b029200430a302910046089029000470a7001c028f0fa028e006a091002c028d0e3028c00660cf028b0067121028a005d0c90289007d0f802880091,
  unpack 15 0xbc000902a512102a4005e05f02a3007e07d02a200820d102a1008a0a7002102a00720023029f0a00030029e086029d00580fa029c006a120029b008e067001e029a0b3002902990b5003302980cd0297004a,
  unpack 10 0x3e015b02af03b020f02ae037026a02ad068029502ac01d02ab004002902aa004207002a900440b702a800450a302a7004608902a60047,
].flatten, 10, 688⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {3}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer16_checked : (layer16.all Package.checked) = true := by decide +kernel

def layer17 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 3 14,
    .hall {2,3,4} 0x200000000000,
    .hall {2,9,12,14} 0x100000000000000,
    .hall {3,10,13,14} 0x20000000000000000000], [
  unpack 3 0x2d000500010380004000204d00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {3}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 3 17,
    .hall {2,3,6} 0x200000000000,
    .hall {2,4,16,17} 0x800000000000000,
    .hall {3,7,17,18} 0x100000000000000000000], [
  unpack 3 0x2d0005000103b0004000205000000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 7 19,
    .triangle 2 10 18,
    .hall {1,3,5,7} 0x10000000,
    .hall {1,8,15,19} 0x10000000000,
    .hall {2,4,9,10} 0x10000000000000,
    .hall {2,6,16,18} 0x1000000000000000,
    .hall {7,10,17,18,19} 0x1000000000000000400000000000000000000000000000000000000000], [
  unpack 6 0x1c000b0002028000a00030340009000403c000800050a6000000070e400010006,
].flatten, 4, 12⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer17_checked : (layer17.all Package.checked) = true := by decide +kernel

def layer18 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {1}, {4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 3 20,
    .hall {1,3,8} 0x1000000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {3,14,19,20} 0x800000000000000000000], [
  unpack 3 0x18000500010290004000205300000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 13 19,
    .triangle 2 14 17,
    .hall {2,4,12,13} 0x80000000000000,
    .hall {2,4,16,17} 0x800000000000000,
    .hall {2,9,12,14} 0x100000000000000,
    .hall {2,9,16,19} 0x2000000000000000,
    .hall {3,10,13,14,17,19} 0x800010000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x37000b000203b000a00030380009000403d000800051240000000713700010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,3,5,8} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 7 14,
    .hall {2,4,6,7} 0x2000000000000,
    .hall {2,9,12,14} 0x100000000000000,
    .hall {3,7,10,13,14} 0x20000000000000000000000000000000000000000], [
  unpack 3 0x3100050001038000400020a100000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 7 19,
    .triangle 2 10 18,
    .hall {2,4,6,7} 0x2000000000000,
    .hall {2,4,9,10} 0x10000000000000,
    .hall {2,6,16,18} 0x1000000000000000,
    .hall {2,9,16,19} 0x2000000000000000,
    .hall {3,7,10,17,18,19} 0x1000000000000000400000000000000000000000000000000000000000], [
  unpack 6 0x31000b0002034000a000303c0009000403d000800050a6000000070e400010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,3,5,8,11} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {3,10,13,14} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 13 19,
    .triangle 2 14 17,
    .hall {2,4,12,13} 0x80000000000000,
    .hall {2,4,16,17} 0x800000000000000,
    .hall {2,9,12,14} 0x100000000000000,
    .hall {2,9,16,19} 0x2000000000000000,
    .hall {3,10,13,14,17,19} 0x800010000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x37000b000203b000a00030380009000403d000800051240000000713700010006,
].flatten, 4, 12⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer18_checked : (layer18.all Package.checked) = true := by decide +kernel

def layer19 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {1}, {3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 14 18,
    .hall {1,5,15,18} 0x8000000000,
    .hall {1,8,11,14} 0x800000000,
    .hall {3,14,18,19,20} 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 3 0x27000500010230004000213800000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,3,5,8,11} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 7 14,
    .hall {2,4,6,7} 0x2000000000000,
    .hall {2,9,12,14} 0x100000000000000,
    .hall {3,7,10,13,14} 0x20000000000000000000000000000000000000000], [
  unpack 3 0x3100050001038000400020a100000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 7 19,
    .triangle 2 10 18,
    .hall {2,4,6,7} 0x2000000000000,
    .hall {2,4,9,10} 0x10000000000000,
    .hall {2,6,16,18} 0x1000000000000000,
    .hall {2,9,16,19} 0x2000000000000000,
    .hall {7,10,17,18,19} 0x1000000000000000400000000000000000000000000000000000000000], [
  unpack 6 0x31000b0002034000a000303c0009000403d000800050a6000000070e400010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {3}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 3 4 15,
    .hall {2,4,15,16,17} 0x8000000000000000000000000,
    .hall {3,4,6,7} 0x80000000000000000,
    .hall {3,5,15,18} 0x40000000000000000000], [
  unpack 3 0x63000500010430004000204e00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 3 20,
    .hall {1,3,8} 0x1000000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {3,14,19,20} 0x800000000000000000000], [
  unpack 3 0x18000500010290004000205300000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 14 18,
    .hall {1,5,15,18} 0x8000000000,
    .hall {1,8,11,14} 0x800000000,
    .hall {3,14,18,19,20} 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 3 0x27000500010230004000213800000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {3}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {2,3} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer19_checked : (layer19.all Package.checked) = true := by decide +kernel

def layer20 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,3}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {2,3,5,6} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,2,3}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {2,3,5,6,7} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,2,3}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {2,3,5,6,7} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 3 20,
    .hall {1,3,8} 0x1000000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {3,14,19,20} 0x800000000000000000000], [
  unpack 3 0x18000500010290004000205300000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 4,
    .triangle 1 2 16,
    .triangle 1 2 17,
    .triangle 2 4 15,
    .hall {1,2,5} 0x800000,
    .hall {2,4,6,7} 0x400000000000,
    .hall {2,5,15,18} 0x200000000000000,
    .hall {2,6,16,18} 0x400000000000000,
    .hall {2,7,17,18} 0x800000000000000,
    .hall {1,4,15,16,17} 0x8000000000000006002000000], [
  unpack 9 0x170011000402e00100005039000f000603a000e000703b000d00080190000000c0250001000b0260002000a06300030009,
].flatten, 5, 18⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,2,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {3,4,9,10} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,2,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 4,
    .triangle 1 2 16,
    .triangle 1 2 17,
    .triangle 2 4 15,
    .hall {1,2,5} 0x800000,
    .hall {2,4,6,7} 0x400000000000,
    .hall {2,5,15,18} 0x200000000000000,
    .hall {2,6,16,18} 0x400000000000000,
    .hall {2,7,17,18} 0x800000000000000,
    .hall {1,3,4,15,16,17} 0x8000000000000006002000000], [
  unpack 9 0x170011000402e00100005039000f000603a000e000703b000d00080190000000c0250001000b0260002000a06300030009,
].flatten, 5, 18⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,3,5,8} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer20_checked : (layer20.all Package.checked) = true := by decide +kernel

def layer21 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 4,
    .triangle 1 2 16,
    .triangle 1 2 17,
    .triangle 2 4 15,
    .hall {1,2,5} 0x800000,
    .hall {2,3,4,6,7} 0x400000000000,
    .hall {2,3,6,16,18} 0x400000000000000,
    .hall {2,5,15,18} 0x200000000000000,
    .hall {2,7,17,18} 0x800000000000000,
    .hall {1,4,15,16,17} 0x8000000000000006002000000], [
  unpack 9 0x170011000402e0010000503a000f0006039000e000703b000d00080190000000c0250001000b0260002000a06300030009,
].flatten, 5, 18⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 4,
    .triangle 1 2 16,
    .triangle 1 2 17,
    .triangle 2 4 15,
    .hall {1,2,5} 0x800000,
    .hall {2,4,6,7} 0x400000000000,
    .hall {2,5,15,18} 0x200000000000000,
    .hall {2,6,16,18} 0x400000000000000,
    .hall {2,7,17,18} 0x800000000000000,
    .hall {1,4,15,16,17} 0x8000000000000006002000000], [
  unpack 9 0x170011000402e00100005039000f000603a000e000703b000d00080190000000c0250001000b0260002000a06300030009,
].flatten, 5, 18⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,2,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 4,
    .triangle 1 2 16,
    .triangle 1 2 17,
    .triangle 2 4 15,
    .hall {1,2,5} 0x800000,
    .hall {2,3,4,6,7} 0x400000000000,
    .hall {2,5,15,18} 0x200000000000000,
    .hall {2,6,16,18} 0x400000000000000,
    .hall {2,7,17,18} 0x800000000000000,
    .hall {1,4,15,16,17} 0x8000000000000006002000000], [
  unpack 9 0x170011000402e00100005039000f000603a000e000703b000d00080190000000c0250001000b0260002000a06300030009,
].flatten, 5, 18⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,2,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 4,
    .triangle 1 2 16,
    .triangle 1 2 17,
    .triangle 2 4 15,
    .hall {1,2,5} 0x800000,
    .hall {2,4,6,7} 0x400000000000,
    .hall {2,5,15,18} 0x200000000000000,
    .hall {2,6,16,18} 0x400000000000000,
    .hall {2,7,17,18} 0x800000000000000,
    .hall {1,4,15,16,17} 0x8000000000000006002000000], [
  unpack 9 0x170011000402e00100005039000f000603a000e000703b000d00080190000000c0250001000b0260002000a06300030009,
].flatten, 5, 18⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,3,5,8,11} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {3,9,12,14} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 4,
    .triangle 1 2 16,
    .triangle 1 2 17,
    .triangle 2 4 15,
    .hall {1,2,5} 0x800000,
    .hall {2,4,6,7} 0x400000000000,
    .hall {2,5,15,18} 0x200000000000000,
    .hall {2,6,16,18} 0x400000000000000,
    .hall {2,7,17,18} 0x800000000000000,
    .hall {1,4,15,16,17} 0x8000000000000006002000000], [
  unpack 9 0x170011000402e00100005039000f000603a000e000703b000d00080190000000c0250001000b0260002000a06300030009,
].flatten, 5, 18⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,2,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 4,
    .triangle 1 2 16,
    .triangle 1 2 17,
    .triangle 2 4 15,
    .hall {1,2,5} 0x800000,
    .hall {2,4,6,7} 0x400000000000,
    .hall {2,5,15,18} 0x200000000000000,
    .hall {2,6,16,18} 0x400000000000000,
    .hall {2,7,17,18} 0x800000000000000,
    .hall {1,4,15,16,17} 0x8000000000000006002000000], [
  unpack 9 0x170011000402e00100005039000f000603a000e000703b000d00080190000000c0250001000b0260002000a06300030009,
].flatten, 5, 18⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer21_checked : (layer21.all Package.checked) = true := by decide +kernel

def layer22 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,2,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 4,
    .triangle 1 2 16,
    .triangle 1 2 17,
    .triangle 2 4 15,
    .hall {1,2,5} 0x800000,
    .hall {2,4,6,7} 0x400000000000,
    .hall {2,5,15,18} 0x200000000000000,
    .hall {2,6,16,18} 0x400000000000000,
    .hall {2,7,17,18} 0x800000000000000,
    .hall {1,4,15,16,17} 0x8000000000000006002000000], [
  unpack 9 0x170011000402e00100005039000f000603a000e000703b000d00080190000000c0250001000b0260002000a06300030009,
].flatten, 5, 18⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 14 18,
    .hall {1,5,15,18} 0x8000000000,
    .hall {1,8,11,14} 0x800000000,
    .hall {3,14,18,19,20} 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 3 0x27000500010230004000213800000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,3,5,8,11} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 4,
    .triangle 1 2 16,
    .triangle 1 2 17,
    .triangle 2 4 15,
    .hall {1,2,5} 0x800000,
    .hall {2,4,6,7} 0x400000000000,
    .hall {2,5,15,18} 0x200000000000000,
    .hall {2,6,16,18} 0x400000000000000,
    .hall {2,7,17,18} 0x800000000000000,
    .hall {1,4,15,16,17} 0x8000000000000006002000000], [
  unpack 9 0x170011000402e00100005039000f000603a000e000703b000d00080190000000c0250001000b0260002000a06300030009,
].flatten, 5, 18⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 4,
    .triangle 1 2 16,
    .triangle 1 2 17,
    .triangle 2 4 15,
    .hall {1,2,5} 0x800000,
    .hall {2,4,6,7} 0x400000000000,
    .hall {2,5,15,18} 0x200000000000000,
    .hall {2,6,16,18} 0x400000000000000,
    .hall {2,7,17,18} 0x800000000000000,
    .hall {1,4,15,16,17} 0x8000000000000006002000000], [
  unpack 9 0x170011000402e00100005039000f000603a000e000703b000d00080190000000c0250001000b0260002000a06300030009,
].flatten, 5, 18⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,2,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 4,
    .triangle 1 2 16,
    .triangle 1 2 17,
    .triangle 2 4 15,
    .hall {1,2,5} 0x800000,
    .hall {2,4,6,7} 0x400000000000,
    .hall {2,5,15,18} 0x200000000000000,
    .hall {2,6,16,18} 0x400000000000000,
    .hall {2,7,17,18} 0x800000000000000,
    .hall {1,4,15,16,17} 0x8000000000000006002000000], [
  unpack 9 0x170011000402e00100005039000f000603a000e000703b000d00080190000000c0250001000b0260002000a06300030009,
].flatten, 5, 18⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,2,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {0,3,15,16,17,18,19,20} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,3}, {4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 3 20,
    .hall {1,3,8} 0x1000000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {3,14,19,20} 0x800000000000000000000], [
  unpack 3 0x18000500010290004000205300000003,
].flatten, 3, 6⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer22_checked : (layer22.all Package.checked) = true := by decide +kernel

def layer23 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0,1,3}, {2,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 4 14,
    .triangle 1 6 14,
    .triangle 1 6 17,
    .triangle 1 6 19,
    .triangle 1 6 20,
    .triangle 1 14 16,
    .triangle 1 14 18,
    .triangle 4 14 15,
    .triangle 6 8 17,
    .triangle 6 10 15,
    .triangle 7 8 20,
    .triangle 7 14 16,
    .triangle 9 13 18,
    .triangle 10 12 18,
    .hall {1,2,5,6} 0x8000000,
    .hall {1,2,5,15,18} 0x8000000000,
    .hall {1,8,11,14} 0x800000000,
    .hall {1,8,15,19} 0x10000000000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {2,5,6,15,18} 0x200000000000000000000000000000000000,
    .hall {3,4,6,7,10} 0x10000000000000000000000000000000000,
    .hall {3,7,10,13,14} 0x20000000000000000000000000000000000000000,
    .hall {3,7,10,17,18} 0x1000000000000000000000000000000000000000000000000000000000,
    .hall {2,3,5,6,7,8} 0x800004000000000000000000000000000000000,
    .hall {4,6,7,16,17} 0x80000800000000000000000000000000000000000,
    .hall {4,9,10,12,13} 0x40000400000000000000000000000000000000000000000000000000,
    .hall {4,9,10,12,14} 0x40000000000000000000000000000004000000000000000000000000,
    .hall {6,9,16,18,19} 0x8000000000000002000000000000000000000000000000000000,
    .hall {6,12,16,18,20} 0x40000000000000000000000000000004000000000000000000000000000000000000,
    .hall {7,13,17,18,20} 0x8000000000000000000000000000000800000000000000000000000000000000000000000,
    .hall {8,10,15,17,19} 0x200000000020000000000000000000000000000000000000000000000,
    .hall {8,11,14,15,20} 0x200000000000000000000000000000100000000000000000000000000000000000000000000000,
    .hall {1,4,15,16,17} 0x8000000000000006002000000,
    .hall {6,14,16,18,19,20} 0x1400000000000000000000000000000000000000006100000000000000000000000000000000000], [
  unpack 15 0x250005002f0a3000b002e0de000d002d08f002c00180ca002b0019062002a001a019000000290260002002808600080027123000c002609b002500170a70024001d06300230020135000700220bc000a001f,
  unpack 15 0x28003e0011029003d001208d003c0013088003b00140a1003a00150e40039001608c000100380910003003709200040036138000600350e1000900340cf0033001b10e0032001c0b90031001e13600300021,
  unpack 3 0x1b0041000e0270040000f023003f0010,
].flatten, 7, 66⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,3}, {2,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {3,10,13,14} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,3}, {3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 6 14,
    .hall {1,2,5,6} 0x8000000,
    .hall {1,8,11,14} 0x800000000,
    .hall {3,6,9,12,14} 0x100000000000000000000000000000000000], [
  unpack 3 0x1b000500010230004000208c00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,3}, {2,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 4 14,
    .triangle 1 6 13,
    .triangle 1 6 14,
    .triangle 1 6 19,
    .triangle 1 6 20,
    .triangle 1 7 14,
    .triangle 1 10 18,
    .triangle 1 12 18,
    .triangle 1 13 19,
    .triangle 1 14 16,
    .triangle 1 14 17,
    .triangle 1 14 18,
    .triangle 4 11 18,
    .triangle 4 11 19,
    .triangle 4 14 15,
    .triangle 5 10 16,
    .triangle 6 11 17,
    .triangle 6 13 15,
    .triangle 7 8 20,
    .triangle 7 11 19,
    .triangle 7 14 16,
    .triangle 9 13 18,
    .triangle 10 12 18,
    .hall {1,2,5,6} 0x8000000,
    .hall {1,2,5,15,18} 0x8000000000,
    .hall {1,8,11,14} 0x800000000,
    .hall {1,8,15,19} 0x10000000000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {2,5,6,15,18} 0x200000000000000000000000000000000000,
    .hall {2,5,6,16,18} 0x2000000000000000000000000000000,
    .hall {3,7,10,13,14} 0x20000000000000000000000000000000000000000,
    .hall {2,4,6,7,16,18} 0x80000000000000040000000000000000000000000,
    .hall {3,4,6,9,12,13} 0x400000000000000080000000000000000000000000000000000,
    .hall {3,4,6,9,12,14} 0x100000000004000000000000000000000000,
    .hall {3,4,9,10,12,13} 0x40000400000000000000000000000000000000000000000000000000,
    .hall {3,7,10,13,17,18} 0x8000000000000001000000000000000000000000000000000000000000000000000000000,
    .hall {3,7,10,17,18,19} 0x1000000000000000400000000000000000000000000000000000000000,
    .hall {3,7,13,17,18,20} 0x8000000000000000000000000000000800000000000000000000000000000000000000000,
    .hall {3,13,17,18,19,20} 0x18000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {3,14,17,18,19,20} 0x1800000000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {4,6,7,16,17} 0x80000800000000000000000000000000000000000,
    .hall {4,9,10,16,19} 0x400000000000000000000000000000080000000000000000000000000,
    .hall {6,9,16,18,19} 0x8000000000000002000000000000000000000000000000000000,
    .hall {6,12,16,18,20} 0x40000000000000000000000000000004000000000000000000000000000000000000,
    .hall {8,11,14,15,19} 0x200000000000000400000000000000000000000000000000000000000000000000000000000000,
    .hall {8,11,14,15,20} 0x200000000000000000000000000000100000000000000000000000000000000000000000000000,
    .hall {11,13,15,17,20} 0x1000000000100000000000000000000000000000000000000000000000000000000000000,
    .hall {0,2,3,5,6,7,11,18} 0x200000000000000000000004000020000000000000000000000000000000000,
    .hall {1,4,11,12,13} 0x800000000000000602000000,
    .hall {1,4,15,16,17} 0x8000000000000006002000000,
    .hall {1,5,7,8,10} 0x800000000080000000000000000000090000000,
    .hall {6,14,16,18,19,20} 0x1400000000000000000000000000000000000000006100000000000000000000000000000000000], [
  unpack 15 0x6300410031135000e00400fa003f002c0bc003e002d1230015003d0e4003c00230a7003b0025124003a002601f000600390220008003809b0012003705f0036003007300350032067000d00340e2000f0029,
  unpack 15 0xa10050001e08c0002004f0910003004e0920004004d01c0005004c138000b004b062004a0021137004900270cf0048002a10e0047002b13600460033019000000450210007004402500090043026000a0042,
  unpack 15 0x220001005f1200011005e0e40016005d0a6005c00240f8005b002e05f005a00300f9000c00590890010005809e0013002f01b0056001702700550018023005400190280053001a0290052001b0790051001d,
  unpack 15 0x137006e002710e006d002b136006c00330190000006b0210007006a02500090069026000a00680a3001400670660066001f08f0065002806300640031135000e00630fa0062002c08b006100200de00600022,
  unpack 13 0xca0057007b01b007a001702700790018023007800190280077001a0290076001b08d0075001c0a10074001e08c000200730910003007209200040071138000b0070062006f0021,
].flatten, 7, 124⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,2,3}, {4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {2,4,6,7} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,2,3}, {0,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,3,5,8} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,2,3}, {0,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,3,5,8,11} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,2,3}, {3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {2,4,6,7} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer23_checked : (layer23.all Package.checked) = true := by decide +kernel

def layer24 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {1,2,3}, {0,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,3,5,8,11} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2,3}, {4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 3 20,
    .hall {1,3,8} 0x1000000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {3,14,19,20} 0x800000000000000000000], [
  unpack 3 0x18000500010290004000205300000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2,3}, {3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 14 18,
    .hall {1,5,15,18} 0x8000000000,
    .hall {1,8,11,14} 0x800000000,
    .hall {3,14,18,19,20} 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 3 0x27000500010230004000213800000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {4}, {5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 3,
    .hall {1,2,8} 0x800000,
    .hall {1,3,11} 0x1000000,
    .hall {2,3,14} 0x200000000000], [
  unpack 3 0x17000500010180004000202d00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {4}, {0,1,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 12,
    .hall {1,2,8} 0x800000,
    .hall {1,3,11,12} 0x200000000,
    .hall {2,9,12,14} 0x40000000000000], [
  unpack 3 0x17000500010210004000203600000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {4}, {1,2,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {3,4,12,13} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {4}, {0,1,2,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 20,
    .hall {1,2,8} 0x800000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {2,14,19,20} 0x4000000000000000], [
  unpack 3 0x17000500010290004000203e00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {4}, {0,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,3,5,8,11} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer24_checked : (layer24.all Package.checked) = true := by decide +kernel

def layer25 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {4}, {1,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 20,
    .hall {1,2,8} 0x800000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {2,14,19,20} 0x4000000000000000], [
  unpack 3 0x17000500010290004000203e00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {4}, {0,1,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 20,
    .hall {1,2,8} 0x800000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {2,14,19,20} 0x4000000000000000], [
  unpack 3 0x17000500010290004000203e00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {4}, {1,2,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 20,
    .hall {1,2,8} 0x800000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {2,14,19,20} 0x4000000000000000], [
  unpack 3 0x17000500010290004000203e00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {4}, {0,1,2,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 20,
    .hall {1,2,8} 0x800000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {2,14,19,20} 0x4000000000000000], [
  unpack 3 0x17000500010290004000203e00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,4}, {2,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 4 18,
    .triangle 1 7 14,
    .triangle 1 9 18,
    .triangle 1 9 20,
    .triangle 1 10 18,
    .triangle 1 12 19,
    .triangle 1 13 18,
    .triangle 4 11 18,
    .triangle 5 10 20,
    .triangle 6 13 19,
    .triangle 7 8 12,
    .triangle 7 12 19,
    .triangle 7 14 16,
    .hall {1,2,8,9} 0x40000000,
    .hall {1,2,8,11,14} 0x800000000,
    .hall {1,2,8,15,19} 0x10000000000,
    .hall {1,5,15,18} 0x8000000000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {2,8,9,12,14} 0x1000000000000000000000000000000000000000000000,
    .hall {3,4,6,7,12} 0x8000000000000000000000000000000000000000,
    .hall {3,4,6,7,13} 0x80000000000000000000000000000000000,
    .hall {3,7,10,13,14} 0x20000000000000000000000000000000000000000,
    .hall {3,7,13,17,18} 0x8000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {4,6,7,16,18} 0x80000000000000040000000000000000000000000,
    .hall {5,11,15,18,20} 0x200000000000000000000000000000020000000000000000000000000000000,
    .hall {6,9,16,18,19} 0x8000000000000002000000000000000000000000000000000000,
    .hall {7,10,17,18,19} 0x1000000000000000400000000000000000000000000000000000000000,
    .hall {9,12,14,16,20} 0x400000000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {9,12,14,19,20} 0x80000000000000020000000000000000000000000000000000000000000000000000,
    .hall {10,13,14,19,20} 0x10000000000000004000000000000000000000000000000000000000000000000000000000,
    .hall {1,4,11,12,13} 0x800000000000000602000000,
    .hall {1,5,7,8,10} 0x800000000080000000000000000000090000000], [
  unpack 15 0x136002d001b10f002c001c0210005002b1240009002a0a6000b00290a3000c0028066002700170e40026001a0e60025001d0190000002401f0004002305f0022001e0730021001f0f90007002007d00080018,
  unpack 15 0x23003c000e028003b000f027003a0010029003900110b40038001209f0037001308b003600140a1003500151230034001601c000100330cf000200320d1000300310220006003009b000a002f091002e0019,
  unpack 1 0x1e003d000d,
].flatten, 6, 62⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,2,4}, {0,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,3,5,8,11} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,3,4}, {1,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2,5,8} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,3,4}, {1,2,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2,5,8} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer25_checked : (layer25.all Package.checked) = true := by decide +kernel

def layer26 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {1,3,4}, {2,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 6 13 19,
    .triangle 6 14 17,
    .triangle 7 9 20,
    .triangle 7 14 16,
    .hall {2,4,6,7,9} 0x1000000000000000000000000000000000000000,
    .hall {2,6,9,12,14} 0x100000000000000000000000000000000000,
    .hall {2,6,9,16,19} 0x2000000000000000000000000000000000000,
    .hall {3,4,6,7,13} 0x80000000000000000000000000000000000,
    .hall {3,7,10,13,14} 0x20000000000000000000000000000000000000000,
    .hall {3,7,13,17,20} 0x800000000000000000000000000000000000000000,
    .hall {4,6,7,16,17} 0x80000800000000000000000000000000000000000,
    .hall {9,12,14,16,20} 0x400000000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {10,13,14,17,19} 0x800010000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 12 0x9c0017000408c001600050910015000608b001400070a1001300080a700120009124000000110d100020010136000f000b137000e000c08f0001000d0a30003000a,
].flatten, 5, 24⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,3,4}, {0,2,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 1 2 13,
    .triangle 1 2 17,
    .triangle 1 2 20,
    .triangle 1 4 14,
    .triangle 1 4 18,
    .triangle 1 4 19,
    .triangle 1 4 20,
    .triangle 1 6 14,
    .triangle 1 7 12,
    .triangle 1 7 14,
    .triangle 1 7 16,
    .triangle 1 7 19,
    .triangle 1 7 20,
    .triangle 1 9 18,
    .triangle 1 10 18,
    .triangle 1 10 20,
    .triangle 1 12 17,
    .triangle 1 12 18,
    .triangle 1 12 19,
    .triangle 1 13 18,
    .triangle 1 13 19,
    .triangle 1 14 16,
    .triangle 1 14 17,
    .triangle 1 14 18,
    .triangle 2 11 17,
    .triangle 2 13 15,
    .triangle 4 5 14,
    .triangle 4 5 19,
    .triangle 4 5 20,
    .triangle 4 8 18,
    .triangle 4 11 18,
    .triangle 4 11 19,
    .triangle 4 14 15,
    .triangle 5 9 13,
    .triangle 5 9 17,
    .triangle 5 9 20,
    .triangle 5 10 16,
    .triangle 5 10 20,
    .triangle 5 12 17,
    .triangle 5 12 19,
    .triangle 5 13 16,
    .triangle 5 13 19,
    .triangle 5 14 16,
    .triangle 5 14 17,
    .triangle 6 8 20,
    .triangle 6 10 11,
    .triangle 6 10 15,
    .triangle 6 10 20,
    .triangle 6 11 19,
    .triangle 6 13 19,
    .triangle 6 14 15,
    .triangle 6 14 17,
    .triangle 7 9 11,
    .triangle 7 9 15,
    .triangle 7 9 20,
    .triangle 7 11 19,
    .triangle 7 14 15,
    .triangle 8 12 18,
    .triangle 9 11 17,
    .triangle 9 11 18,
    .triangle 9 13 18,
    .triangle 10 11 18,
    .triangle 10 12 18,
    .hall {1,5,15,18} 0x8000000000,
    .hall {1,8,11,14} 0x800000000,
    .hall {1,8,15,19} 0x10000000000,
    .hall {1,11,15,20} 0x20000000000,
    .hall {2,4,6,7,9} 0x1000000000000000000000000000000000000000,
    .hall {2,4,6,7,10} 0x10000000000000000000000000000000000,
    .hall {2,6,9,12,14} 0x100000000000000000000000000000000000,
    .hall {2,6,9,16,18} 0x8000000000000000000000000000000000000000000000000000,
    .hall {2,6,9,16,19} 0x2000000000000000000000000000000000000,
    .hall {0,2,3,4,7,10,13,17} 0x880000000000000,
    .hall {1,3,5,7,11} 0x4000000000000000000000000000000010000000,
    .hall {1,3,5,11,13} 0x400000000000000000000400000000,
    .hall {2,9,12,14,16,19} 0x400000000080000000000000000000000000000000000000000000000000000000000000000000,
    .hall {3,4,6,7,12,13} 0x8000080000000000000000000000000000000000,
    .hall {3,5,7,15,17,18} 0x40000000004000000000000000000000000000000,
    .hall {3,5,15,17,18,20} 0x24000000000000000000000000000000,
    .hall {3,7,13,17,18,20} 0x8000000000000000000000000000000800000000000000000000000000000000000000000,
    .hall {3,11,15,17,18,20} 0x300000000000000000000000000000000000000000000000000000000000000,
    .hall {3,13,15,17,18,20} 0x9000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {4,6,7,16,17} 0x80000800000000000000000000000000000000000,
    .hall {4,6,7,17,18} 0x800000000040000000000000000000000000,
    .hall {4,9,10,12,13} 0x40000400000000000000000000000000000000000000000000000000,
    .hall {4,9,10,13,14} 0x400000000000000000000000004000000000000000000000000,
    .hall {4,9,10,16,17} 0x400004000000000000000000000000000000000000000000000000000,
    .hall {4,9,10,17,19} 0x4000000000000000000000000080000000000000000000000000,
    .hall {4,12,13,16,17} 0x2000020000000000000000000000000000000000000000000000000000000000000000000,
    .hall {4,12,13,16,20} 0x2000000000000000000000000000000000000000000000100000000000000000000000000,
    .hall {5,6,15,16,18} 0x200002000000000000000000000000000000,
    .hall {5,8,15,18,19} 0x40000000000000010000000000000000000000000000000,
    .hall {6,12,16,18,20} 0x40000000000000000000000000000004000000000000000000000000000000000000,
    .hall {7,10,17,18,19} 0x1000000000000000400000000000000000000000000000000000000000,
    .hall {8,9,11,12,14} 0x100001000000000000000000000000000000000000000000000,
    .hall {8,11,14,15,19} 0x200000000000000400000000000000000000000000000000000000000000000000000000000000,
    .hall {8,11,14,15,20} 0x200000000000000000000000000000100000000000000000000000000000000000000000000000,
    .hall {9,12,14,16,20} 0x400000000000000000000000020000000000000000000000000000000000000000000000000000,
    .hall {9,12,14,19,20} 0x80000000000000020000000000000000000000000000000000000000000000000000,
    .hall {10,13,14,17,19} 0x800010000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {10,13,14,17,20} 0x800000000000000000004000000000000000000000000000000000000000000000000000000000,
    .hall {10,13,14,19,20} 0x10000000000000004000000000000000000000000000000000000000000000000000000000,
    .hall {0,1,2,3,5,8,11,15} 0x220000000800000,
    .hall {0,2,3,5,6,7,15,18} 0x40000200000000000000000000200000000000000,
    .hall {0,2,3,5,6,7,17,18} 0x800004000000000000000800000000000000,
    .hall {0,2,3,11,12,13,14,20} 0x40a0000000000000,
    .hall {0,2,15,16,17,18,19,20} 0x4a00000000000000,
    .hall {1,2,5,6,8} 0x4000000000000000000000000008800000,
    .hall {1,2,5,8,9} 0x40000000000000000000040800000,
    .hall {1,3,5,8,10,11} 0x20000000000000000000000000080000000000000000000080000000,
    .hall {2,4,6,9,16,17} 0x4000000000000000800000000000000000000800000000000000,
    .hall {2,5,15,16,18,19} 0x12000000000000000200000000000000,
    .hall {2,6,9,12,16,20} 0x20000000000000004000000000000000000004000000000000000,
    .hall {2,10,16,17,18,19} 0x1400000000000000000000000000000000000000000800000000000000,
    .hall {2,12,16,18,19,20} 0xc0000000000000000000000000000000000000000000000000004000000000000000,
    .hall {2,14,16,18,19,20} 0x1400000000000000000000000000000000000000000000000000000000000004000000000000000,
    .hall {3,5,7,13,17,18} 0x8000000000000000000000000000000000000000004400000000000000000000000000000,
    .hall {3,5,8,10,11,14} 0x20000000000000000000000000880000000000000000000000000000,
    .hall {0,2,3,5,6,7,18,20} 0x800004000020000000000000004000000000000000,
    .hall {0,2,3,5,7,10,17,18} 0x1000000000000000000000000004080000000000000800000000000000,
    .hall {0,2,3,5,8,11,14,15} 0x200000000000000000000000000000000000000000000000800000000000000220000000000000,
    .hall {0,2,8,9,10,14,15,19} 0x200000000000000000000200001000000000000000000000000000000000000200000000000000,
    .hall {1,3,4,5,6,7} 0x2000000000000001a000000,
    .hall {1,3,4,11,12,13} 0x800000000000000602000000,
    .hall {1,3,5,6,11,12} 0x20000200000000000000000000208000000,
    .hall {1,4,8,9,10} 0x1000000000000000c2000000,
    .hall {1,4,15,16,17} 0x8000000000000006002000000,
    .hall {2,5,8,9,11,14} 0x100000000000000000000840000000000000020000000000000,
    .hall {0,1,3,4,7,10,13,17} 0x4492000000,
    .hall {0,2,3,5,7,10,14,18} 0x1000000000000000000001000000000000000020000000000880000000000000000000000000000,
    .hall {0,2,3,7,10,14,17,18} 0x1800000000000000000001000000000000000020000000000000000000000000800000000000000,
    .hall {1,3,4,6,7,13} 0x8000000000000000000000000041a000000,
    .hall {1,3,4,6,11,12} 0x2000000000080000000000000020a000000,
    .hall {1,3,4,6,12,13} 0x8000000000000000000000000060a000000,
    .hall {7,14,17,18,19,20} 0x1800000000000000000000000000000000000c20000000000000000000000000000000000000000], [
  unpack 15 0xa300940052025000a007e023009200400280091004108c009000450190003008f0630020008e08d0032008d079008c005a1210028008b10d008a00580260010008910f001200881360087004b0250015007e,
  unpack 15 0xdd002d007502700a2003f02300a1004002800a00041029009f004208c009e00451380017009d0190003009c0630020009b0a10009009a0a6000b00990a7000c0098137009700860260016009608f00330095,
  unpack 15 0x19000300b208d003200b107900b0005a121002800af10d00ae005806800ad005905900ac007a077001a00ab07d001c00aa07a00a9004e0ce002200a8075002600a70e200a6005608900a5007c073002400a4,
  unpack 15 0x26001600c10d1003600c013600870061021009300be01c00a300bd02700bc003f02300bb004002900ba004208800b9004408c00b800450cf00b7004601b000700b601e000d00b5017000200b407200b3006c,
  unpack 15 0xc800d0005e0f8003a00cf0f9003b005007600bf00cd02700cc003f02300cb004002800ca004109c00c90043019000300c8063002000c702200c6004a123001300c5124001400c40a700c3004f13700c20063,
  unpack 15 0x92002c00df089003000de10e00dd005c021001100dc07500db007c05f00da0084067001f00d90ce00d8005707a002200d707d00d6004e0d1002300d510f00d4006207c002700d30ba00d2005b0b4003900d1,
  unpack 15 0x13500ce00ee02700ed003f02300ec004002900eb004208c00ea00450cf00e9004609100e8004701b000700e701e000d00e6017000200e508600e4006b07200e3006c019000300e20fa00e1005f0bc00e00060,
  unpack 15 0x7a00fd007401c000c00fc124001400fb0ce002200fa06700f9005713700f800630e600f70065019000500f601f000f00f508f003300f406600f3005305900f2007a05c00f1007d07c001b00f00ba001d005b,
  unpack 15 0x27010c003f023010b0040028010a00410290109004208c010800450cf0107004601b0007010601e000d0105017000201040720103006c0ca0102005507600210101123003c010002200ff004a0a700fe004f,
  unpack 15 0x123011b004f07d011a00760220013011907200230118073002501170ca003c0116062011500550170114006c0dd0113006d02600010112019000301110e4003d01100a6010f005d01c000b008006200ef010d,
  unpack 15 0x1c000800830270129003f02301280040028012700410290126004209c01250043088012400440cf0123004601e000d01220f8001801210f90120005001f000f011f092002f011e0d1011d00700a70036011c,
  unpack 15 0x8c013900450910138004701b000701370f8001801360f90135005013701340064124013300650220014013208b0031013108f0033013009f012f004c066012e00530190004012d05f001e012c021012b007b,
  unpack 15 0x1f000f014802600160147092002f014610e0145005c01c014400800a6000b01430e4003e005d0270141003f0280140004110e0011013f10f001200720e6012a013d027013c003f023013b0040028013a0041,
  unpack 15 0xcf015700460910156004701b00070155037015400691200019015312301520051022001301510ca003c01500de014f0054062014e00550190003014d08b014c00851240031014b137014a00630e601490065,
  unpack 15 0x62002001660ca0165005507200210164123003c01630a70162004f0c80161007f01c000c016009e003400490210142015e027015d003f023015c0040028015b0041029015a00420880159004408c01580045,
  unpack 15 0x1380017017513601740073025001501730370172006901701710066022000001700260001016f076016e004a08d0032016d079016c005a1210028016b077002a016a06801690059019000601680630167007e,
  unpack 15 0x79002a018408d0183005a07c0182006f124002901810e1002e0180137017f00630cc017e007907a002b017d0a20035004d027017b003f023017a00400290179004209c0178004308c017700450cf01760046,
  unpack 15 0x3e010e0193035013e0192039015f0191135017c0190027018f003f023018e004009c018d0043088018c00441380017018b136018a00730370189006901701880066022000001870760186004a07701850078,
  unpack 15 0xca003c01a20de01a1005406201a000550190003019f01f000e019e10e003e019d092019c005c0e6002f019b137019a0064124019900650260016019808b0031019709f0196004c01c0195008002100080085,
  unpack 15 0x13701b100630e601b0006501f000f01af0260016008002701ad003f02301ac004008801ab004408c01aa00450cf01a9004609101a8004701b000701a703701a60048120001901a512301a40051022001301a3,
  unpack 15 0x8c01c000450cf01bf004609101be004701b000701bd03701bc0048120001901bb12301ba0051022001301b90ca003c01b806201b70055019000301b60a601b5005d01c000b01b408b01b30083124003101b2,
  unpack 15 0x2901cf004208c01ce00450cf01cd004601e000d01cc03e01cb006a017000201ca07201c9006c08f003301c807a01c700680ce0022006e0e401ae01c502701c4003f02301c3004002801c2004102901c10042,
  unpack 15 0x8801de00440cf01dd004601e000d01dc03e01db006a017000201da07201d9006c12401d800630e601d70064022001401d6092002f01d507601d4004a10e01d3005c0ca002101d20de003e005402701d0003f,
  unpack 15 0x9e01ed00490fa003701ec13501eb005f08d003201ea07901e9005a0a201e80067073002401e70a1003801e607a01e5007707701e40081137002b008213701d101e202701e1003f02801e0004102901df0042,
  unpack 11 0x3b019401f803901c601f70e401e301f602701f5003f02301f4004002801f3004108c01f20045138001701f10a601f0005d0e201ef007101c000b01ee,
].flatten, 9, 505⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {3}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer26_checked : (layer26.all Package.checked) = true := by decide +kernel

def layer27 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {3,4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,3,4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3,4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 3 14,
    .hall {2,3,4} 0x200000000000,
    .hall {2,6,12,14} 0x100000000000000,
    .hall {3,7,13,14} 0x20000000000000000000], [
  unpack 3 0x2d000500010380004000204d00000003,
].flatten, 3, 6⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer27_checked : (layer27.all Package.checked) = true := by decide +kernel

def layer28 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {1}, {3}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 3 13,
    .hall {2,3,6} 0x200000000000,
    .hall {2,4,12,13} 0x80000000000000,
    .hall {3,7,13,14} 0x10000000000000000000], [
  unpack 3 0x2d000500010370004000204c00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 13 19,
    .triangle 2 14 18,
    .hall {2,4,12,13} 0x80000000000000,
    .hall {2,4,17,18} 0x1000000000000000,
    .hall {2,6,12,14} 0x100000000000000,
    .hall {2,6,17,19} 0x2000000000000000,
    .hall {3,7,13,14,18,19} 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x37000b000203c000a00030380009000403d000800051240000000713800010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,3,5,8} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 7 15,
    .hall {2,4,6,7} 0x2000000000000,
    .hall {2,9,12,15} 0x200000000000000,
    .hall {3,7,10,13,15} 0x40000000000000000000000000000000000000000], [
  unpack 3 0x3100050001039000400020a200000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 7 15,
    .triangle 2 10 14,
    .hall {2,4,6,7} 0x2000000000000,
    .hall {2,4,9,10} 0x10000000000000,
    .hall {2,6,12,14} 0x100000000000000,
    .hall {2,9,12,15} 0x200000000000000,
    .hall {3,7,10,13,14,15} 0x100000000000000040000000000000000000000000000000000000000], [
  unpack 6 0x31000b0002034000a000303800090004039000800050a2000000070e000010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,3,5,8,11} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {3,7,13,14} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 7 15,
    .triangle 2 10 14,
    .hall {2,4,6,7} 0x2000000000000,
    .hall {2,4,9,10} 0x10000000000000,
    .hall {2,6,12,14} 0x100000000000000,
    .hall {2,9,12,15} 0x200000000000000,
    .hall {3,7,10,13,14,15} 0x100000000000000040000000000000000000000000000000000000000], [
  unpack 6 0x31000b0002034000a000303800090004039000800050a2000000070e000010006,
].flatten, 4, 12⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer28_checked : (layer28.all Package.checked) = true := by decide +kernel

def layer29 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {1}, {3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 7 15,
    .hall {2,4,6,7} 0x2000000000000,
    .hall {2,9,12,15} 0x200000000000000,
    .hall {3,7,10,13,15} 0x40000000000000000000000000000000000000000], [
  unpack 3 0x3100050001039000400020a200000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,3,5,8,11} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 7 15,
    .hall {2,4,6,7} 0x2000000000000,
    .hall {2,9,12,15} 0x200000000000000,
    .hall {3,7,10,13,15} 0x40000000000000000000000000000000000000000], [
  unpack 3 0x3100050001039000400020a200000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 7 15,
    .triangle 2 10 14,
    .hall {2,4,6,7} 0x2000000000000,
    .hall {2,4,9,10} 0x10000000000000,
    .hall {2,6,12,14} 0x100000000000000,
    .hall {2,9,12,15} 0x200000000000000,
    .hall {3,7,10,13,14,15} 0x100000000000000040000000000000000000000000000000000000000], [
  unpack 6 0x31000b0002034000a000303800090004039000800050a2000000070e000010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {3,4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 7 15,
    .triangle 2 10 14,
    .hall {2,4,6,7} 0x2000000000000,
    .hall {2,4,9,10} 0x10000000000000,
    .hall {2,6,12,14} 0x100000000000000,
    .hall {2,9,12,15} 0x200000000000000,
    .hall {3,7,10,13,14,15} 0x100000000000000040000000000000000000000000000000000000000], [
  unpack 6 0x31000b0002034000a000303800090004039000800050a2000000070e000010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,3,4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,3,5,8,11,16} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2,3,4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 7 15,
    .triangle 2 10 14,
    .hall {2,4,6,7} 0x2000000000000,
    .hall {2,4,9,10} 0x10000000000000,
    .hall {2,6,12,14} 0x100000000000000,
    .hall {2,9,12,15} 0x200000000000000,
    .hall {3,7,10,13,14,15} 0x100000000000000040000000000000000000000000000000000000000], [
  unpack 6 0x31000b0002034000a000303800090004039000800050a2000000070e000010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3,4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 7 15,
    .triangle 2 10 14,
    .hall {2,4,6,7} 0x2000000000000,
    .hall {2,4,9,10} 0x10000000000000,
    .hall {2,6,12,14} 0x100000000000000,
    .hall {2,9,12,15} 0x200000000000000,
    .hall {7,10,13,14,15} 0x100000000000000040000000000000000000000000000000000000000], [
  unpack 6 0x31000b0002034000a000303800090004039000800050a2000000070e000010006,
].flatten, 4, 12⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer29_checked : (layer29.all Package.checked) = true := by decide +kernel

def layer30 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {3}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 3 4 11,
    .hall {2,4,11,12,13} 0x800000000000000000000000,
    .hall {3,4,6,7} 0x80000000000000000,
    .hall {3,5,11,14} 0x4000000000000000000], [
  unpack 3 0x5f000500010430004000204a00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {3,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 1 6 15,
    .triangle 1 7 15,
    .hall {1,8,11,15} 0x1000000000,
    .hall {3,6,9,12,15} 0x200000000000000000000000000000000000,
    .hall {3,7,10,13,15} 0x40000000000000000000000000000000000000000,
    .hall {1,2,5,6,7} 0x18000000], [
  unpack 5 0x240009000208d000800030a20007000401b0000000601c00010005,
].flatten, 4, 10⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2}, {3,4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 1 14 20,
    .triangle 1 15 19,
    .hall {1,5,11,14} 0x800000000,
    .hall {1,5,16,19} 0x10000000000,
    .hall {1,8,11,15} 0x1000000000,
    .hall {1,8,16,20} 0x20000000000,
    .hall {3,14,15,19,20} 0x400004000000000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x23000b0002028000a0003024000900040290008000513a0000000714e00010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,6,12,14} 0x40000000000000,
    .hall {2,6,17,19} 0x800000000000000,
    .hall {2,7,13,14} 0x80000000000000,
    .hall {2,7,18,19} 0x1000000000000000,
    .hall {4,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,6,12,14} 0x40000000000000,
    .hall {2,6,17,19} 0x800000000000000,
    .hall {2,7,13,14} 0x80000000000000,
    .hall {2,7,18,19} 0x1000000000000000,
    .hall {4,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,2,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {3,4,9,10} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,2,4}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,6,12,14} 0x40000000000000,
    .hall {2,6,17,19} 0x800000000000000,
    .hall {2,7,13,14} 0x80000000000000,
    .hall {2,7,18,19} 0x1000000000000000,
    .hall {4,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 1 2 3,
    .hall {1,2,5} 0x800000,
    .hall {1,3,11} 0x1000000,
    .hall {2,3,14} 0x200000000000], [
  unpack 3 0x17000500010180004000202d00000003,
].flatten, 3, 6⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer30_checked : (layer30.all Package.checked) = true := by decide +kernel

def layer31 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 1 2 12,
    .hall {1,2,5} 0x800000,
    .hall {1,3,11,12} 0x200000000,
    .hall {2,6,12,14} 0x40000000000000], [
  unpack 3 0x17000500010210004000203600000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,2,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {3,4,12,13} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,2,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 4 11,
    .hall {2,4,6,7} 0x400000000000,
    .hall {2,5,11,14} 0x20000000000000,
    .hall {3,4,11,12,13} 0x800000000000000000000000], [
  unpack 3 0x2e000500010350004000205f00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,3,5,8,11} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {3,9,12,15} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,6,12,14} 0x40000000000000,
    .hall {2,6,17,19} 0x800000000000000,
    .hall {2,7,13,14} 0x80000000000000,
    .hall {2,7,18,19} 0x1000000000000000,
    .hall {4,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,2,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,6,12,14} 0x40000000000000,
    .hall {2,6,17,19} 0x800000000000000,
    .hall {2,7,13,14} 0x80000000000000,
    .hall {2,7,18,19} 0x1000000000000000,
    .hall {3,4,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,2,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,6,12,14} 0x40000000000000,
    .hall {2,6,17,19} 0x800000000000000,
    .hall {2,7,13,14} 0x80000000000000,
    .hall {2,7,18,19} 0x1000000000000000,
    .hall {4,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer31_checked : (layer31.all Package.checked) = true := by decide +kernel

def layer32 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,3,5,8,11,16} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 12 18,
    .hall {2,6,12,14} 0x40000000000000,
    .hall {2,7,18,19} 0x1000000000000000,
    .hall {3,4,12,13,18} 0x40000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 3 0x360005000103c0004000210e00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 1 2 12,
    .triangle 2 12 16,
    .hall {1,2,5} 0x800000,
    .hall {2,5,16,19} 0x400000000000000,
    .hall {2,6,12,14} 0x40000000000000,
    .hall {1,3,11,12,16} 0x10000000000000000000000000000000000000000000000000000000000200000000], [
  unpack 5 0x170009000203a00080003036000700040210000000610c00010005,
].flatten, 4, 10⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,2,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 12 18,
    .hall {2,6,12,14} 0x40000000000000,
    .hall {2,7,18,19} 0x1000000000000000,
    .hall {3,4,12,13,18} 0x40000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 3 0x360005000103c0004000210e00000003,
].flatten, 3, 6⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,2,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,6,12,14} 0x40000000000000,
    .hall {2,6,17,19} 0x800000000000000,
    .hall {2,7,13,14} 0x80000000000000,
    .hall {2,7,18,19} 0x1000000000000000,
    .hall {3,4,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 1 14 20,
    .triangle 1 15 19,
    .hall {1,5,11,14} 0x800000000,
    .hall {1,5,16,19} 0x10000000000,
    .hall {1,8,11,15} 0x1000000000,
    .hall {1,8,16,20} 0x20000000000,
    .hall {3,14,15,19,20} 0x400004000000000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x23000b0002028000a0003024000900040290008000513a0000000714e00010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,3,5,8,11,16} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,6,12,14} 0x40000000000000,
    .hall {2,6,17,19} 0x800000000000000,
    .hall {2,7,13,14} 0x80000000000000,
    .hall {2,7,18,19} 0x1000000000000000,
    .hall {3,4,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer32_checked : (layer32.all Package.checked) = true := by decide +kernel

def layer33 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,6,12,14} 0x40000000000000,
    .hall {2,6,17,19} 0x800000000000000,
    .hall {2,7,13,14} 0x80000000000000,
    .hall {2,7,18,19} 0x1000000000000000,
    .hall {4,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {1,2,4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,6,12,14} 0x40000000000000,
    .hall {2,6,17,19} 0x800000000000000,
    .hall {2,7,13,14} 0x80000000000000,
    .hall {2,7,18,19} 0x1000000000000000,
    .hall {3,4,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {3}, {0,1,2,4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 2 12 18,
    .triangle 2 13 17,
    .hall {2,6,12,14} 0x40000000000000,
    .hall {2,6,17,19} 0x800000000000000,
    .hall {2,7,13,14} 0x80000000000000,
    .hall {2,7,18,19} 0x1000000000000000,
    .hall {4,12,13,17,18} 0x4000040000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x36000b000203b000a00030370009000403c0008000510e0000000712200010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,3}, {2,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {3,10,13,15} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,3}, {2,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 1 6 15,
    .triangle 1 6 20,
    .triangle 4 5 15,
    .triangle 4 5 20,
    .triangle 5 12 18,
    .triangle 5 13 17,
    .triangle 6 10 11,
    .triangle 7 9 11,
    .triangle 7 9 16,
    .triangle 8 12 19,
    .triangle 8 13 19,
    .triangle 8 14 17,
    .triangle 9 13 19,
    .triangle 9 14 18,
    .hall {1,2,5,6} 0x8000000,
    .hall {1,8,11,15} 0x1000000000,
    .hall {1,8,16,20} 0x20000000000,
    .hall {2,4,5,6,7} 0x20000000000000000000000,
    .hall {2,5,6,11,14} 0x20000000000000000000000000000000000,
    .hall {2,5,6,12,14} 0x200000000000000000000000000000,
    .hall {2,5,6,17,19} 0x4000000000000000000000000000000,
    .hall {3,4,12,13,17} 0x4000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {3,4,12,13,18} 0x40000000000000000000000000000000000000000000000000000000000000000000,
    .hall {3,7,13,14,18} 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {3,7,13,14,19} 0x10000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {2,6,12,14,17,19} 0x800000000080000000000000000000000000000000000000000000000000000000000000000000,
    .hall {4,6,7,9,10} 0x1000010000000000000000000000000000000000,
    .hall {4,9,10,13,15} 0x400000000000000000000000008000000000000000000000000,
    .hall {4,9,10,18,20} 0x8000000000000000000000000100000000000000000000000000,
    .hall {5,7,11,13,14} 0x4000000000400000000000000000000000000000,
    .hall {5,7,16,18,19} 0x80000000008000000000000000000000000000000,
    .hall {5,8,11,14,15} 0x4000000000000001000000000000000000000000000000,
    .hall {5,8,16,19,20} 0x80000000000000020000000000000000000000000000000,
    .hall {6,9,12,14,15} 0x800000000000000200000000000000000000000000000000000,
    .hall {6,9,17,19,20} 0x10000000000000004000000000000000000000000000000000000,
    .hall {8,9,11,12,15} 0x100001000000000000000000000000000000000000000000000,
    .hall {8,9,16,17,20} 0x2000020000000000000000000000000000000000000000000000,
    .hall {8,10,11,13,15} 0x20000000002000000000000000000000000000000000000000000000], [
  unpack 15 0x680033001c0780002003207d000300310b60030001f0bb002f00200b5000a002e0dd002d00250880006002c09c002b001a0c80007002a0cd000800290b4002800230b90027002410f00090026137000b0019,
  unpack 15 0x1220042001510e0041001613800400017124003f001808d0000003e0920001003d07b0004003c0760005003b09e003a001d0a30039001e0cb003800210d0003700220ca000c00360cf000d00350630034001b,
  unpack 7 0x1b0049000e0240048000f0290047001005900460011089004500120750044001307a00430014,
].flatten, 7, 74⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,3}, {4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 1 14 20,
    .triangle 1 15 19,
    .hall {1,2,5,11,14} 0x800000000,
    .hall {1,2,5,16,19} 0x10000000000,
    .hall {1,8,11,15} 0x1000000000,
    .hall {1,8,16,20} 0x20000000000,
    .hall {3,14,15,19,20} 0x400004000000000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x23000b0002028000a0003024000900040290008000513a0000000714e00010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,3}, {2,4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 1 4 15,
    .triangle 1 4 20,
    .triangle 1 6 15,
    .triangle 1 6 20,
    .triangle 1 7 15,
    .triangle 1 9 14,
    .triangle 1 10 14,
    .triangle 1 10 19,
    .triangle 1 13 20,
    .triangle 1 14 20,
    .triangle 1 15 17,
    .triangle 1 15 18,
    .triangle 1 15 19,
    .triangle 4 5 15,
    .triangle 4 5 20,
    .triangle 4 8 14,
    .triangle 4 8 19,
    .triangle 4 15 16,
    .triangle 5 9 13,
    .triangle 5 10 17,
    .triangle 5 12 18,
    .triangle 5 13 17,
    .triangle 6 10 16,
    .triangle 6 11 18,
    .triangle 6 13 16,
    .triangle 7 8 12,
    .triangle 7 9 11,
    .triangle 7 11 20,
    .triangle 7 12 20,
    .triangle 7 15 16,
    .triangle 7 15 17,
    .triangle 8 14 18,
    .triangle 9 13 19,
    .triangle 9 14 18,
    .hall {1,2,5,6} 0x8000000,
    .hall {1,2,5,11,14} 0x800000000,
    .hall {1,2,5,16,19} 0x10000000000,
    .hall {1,8,11,15} 0x1000000000,
    .hall {1,8,16,20} 0x20000000000,
    .hall {2,4,5,6,7} 0x20000000000000000000000,
    .hall {2,5,6,11,14} 0x20000000000000000000000000000000000,
    .hall {2,5,6,12,14} 0x200000000000000000000000000000,
    .hall {2,5,6,16,19} 0x400000000000000000000000000000000000,
    .hall {2,5,6,17,19} 0x4000000000000000000000000000000,
    .hall {3,10,13,15,18} 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {3,10,13,15,20} 0x20000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {1,2,5,8,9} 0x40000000000000000000040000000,
    .hall {2,4,6,7,12,14} 0x8000000000000004000000000000000000000000,
    .hall {2,4,6,7,17,19} 0x100000000000000080000000000000000000000000,
    .hall {3,4,9,10,13,15} 0x400000000000000000000000008000000000000000000000000,
    .hall {3,4,9,10,13,18} 0x8400000000000000000000000000000000000000000000000000,
    .hall {3,4,9,10,15,20} 0x108000000000000000000000000,
    .hall {3,4,9,10,17,18} 0x800008000000000000000000000000000000000000000000000000000,
    .hall {3,4,9,12,15,17} 0x100000000000000000000000000000000000000000000000000000000008000000000000000000000000,
    .hall {3,4,9,12,17,18} 0x40000000000000008000000000000000000000000000000000000000000000000000,
    .hall {3,4,9,12,17,20} 0x100000000000000000000000000000000000000000100000000000000000000000000,
    .hall {3,4,10,13,17,18} 0x4000000000000000800000000000000000000000000000000000000000000000000000000,
    .hall {3,7,10,13,14,15} 0x100000000000000040000000000000000000000000000000000000000,
    .hall {3,7,10,13,14,18} 0x1000000000000000000000100000000000000000000000000000000000000000000000000000000,
    .hall {3,7,10,13,18,19} 0x10000000000000002000000000000000000000000000000000000000000000000000000000,
    .hall {3,7,10,18,19,20} 0x2000000000000000800000000000000000000000000000000000000000,
    .hall {3,8,10,16,18,20} 0x400000000040000000000000000000000000000000000000000000000,
    .hall {3,8,11,15,16,20} 0x80000000000000000000800000000000000000000000000000000000000000000000000000000000000,
    .hall {3,9,10,15,17,20} 0x100000000000000000000000000800000000000000000000000000000000000000000000000000000000,
    .hall {4,6,7,9,10} 0x1000010000000000000000000000000000000000,
    .hall {4,6,7,13,14} 0x80000000004000000000000000000000000,
    .hall {4,6,7,18,19} 0x1000000000080000000000000000000000000,
    .hall {5,7,11,13,14} 0x4000000000400000000000000000000000000000,
    .hall {5,7,16,18,19} 0x80000000008000000000000000000000000000000,
    .hall {5,8,11,14,15} 0x4000000000000001000000000000000000000000000000,
    .hall {5,8,16,19,20} 0x80000000000000020000000000000000000000000000000,
    .hall {6,9,12,14,15} 0x800000000000000200000000000000000000000000000000000,
    .hall {6,9,17,19,20} 0x10000000000000004000000000000000000000000000000000000,
    .hall {8,9,11,12,15} 0x100001000000000000000000000000000000000000000000000,
    .hall {3,7,13,14,15,19} 0x400000000010000000000000000000000000000000040000000000000000000000000000000000000000,
    .hall {3,7,14,18,19,20} 0x5000000000000000000000000000000000000800000000000000000000000000000000000000000,
    .hall {1,4,8,9,10} 0x1000000000000000c2000000,
    .hall {1,4,16,17,18} 0x1000000000000000c002000000,
    .hall {1,5,7,8,10} 0x800000000080000000000000000000090000000,
    .hall {1,11,13,16,18} 0x2000000000200000000000000000000000000000000000000000000000000008400000000,
    .hall {3,7,14,15,19,20} 0x400004000000000000000000000000000000000000840000000000000000000000000000000000000000], [
  unpack 15 0x78000d005e0b6005d004501f0006005c05c005b004c062000f005a09f0059002f08b0058004112100180057110001c0056068005500370f90054004f07d000e005309000170052067005100420bb00100046,
  unpack 15 0x1b006d0022023006c0023024006b0025029006a0026059006900270890068002808e0067002a14d0066002c1250065002d08d0002006402200080063027000b00620cb0061004701e000500600190000005f,
  unpack 15 0x8d0002007c0cb007b004701e0005007a0720079002e0a2007800391380077003a0cf002100760ca0075003210e007400360760012007307b0014007209e007100430a3007000440fb001b006f14b001d003e,
  unpack 15 0x5c008b004c09b008a004e062000f0089076001200880880016008709f0086002f09c0085004009e008400430b4001900830c8001a00490e0006e008101b00800022023007f0023024007e0025075007d0029,
  unpack 15 0x1e0005009a0720099002e01900000098078000d00970b600960045073001300950e50094003c1380093004b0a20092005001c0004009101f000700900ba001f008f0cf0021008e0ca008d00320e2008c003d,
  unpack 15 0x14b001100a90fb001b003e0a7008200a701b00a6002202300a5002302800a4002402400a3002502900a2002605900a1002708e00a0002a07a009f002b08d0002009e13a0009009d14e000c009c0cb009b0047,
  unpack 15 0x14d00b8002c08d000200b713a000900b6027000b00b50cb00b40047019000000b30cf00b2003412200b1003814c00b0003f026000a00af076001500ae138002100ad09e00ac00430a700ab004b06400aa004d,
  unpack 15 0x7d000e00c7124002000c60e500c5003b0bb00c400460a200c3004a01f000700c20a4001e00c106700c0003005c0010004c0e300a800be01b00bd002202300bc002302400bb002502900ba002607a00b9002b,
  unpack 15 0x2300d6002302800d5002402400d4002502900d3002605900d2002708d000200d1092000300d014e000c00cf0cb00ce00470d000cd004801e000500cc0ca00cb003106800ca003314c00c90035019000100c8,
  unpack 2 0x6300bf00d801b00d70022,
].flatten, 8, 217⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,2,3}, {0,4,5}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,3,5,8,11} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer33_checked : (layer33.all Package.checked) = true := by decide +kernel

def layer34 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {1,2,3}, {0,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,3,5,8,11,16} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,2,3}, {4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {2,4,6,7} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,2,3}, {0,4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,3,5,8,11,16} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,1,2,3}, {4,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 1 14 20,
    .triangle 1 15 19,
    .hall {1,5,11,14} 0x800000000,
    .hall {1,5,16,19} 0x10000000000,
    .hall {1,8,11,15} 0x1000000000,
    .hall {1,8,16,20} 0x20000000000,
    .hall {3,14,15,19,20} 0x400004000000000000000000000000000000000000000000000000000000000000000000000000000000], [
  unpack 6 0x23000b0002028000a0003024000900040290008000513a0000000714e00010006,
].flatten, 4, 12⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,3,4}, {1,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2,5,8} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,3,4}, {1,2,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2,5,8} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,3,4}, {2,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 1 4 14,
    .triangle 1 6 15,
    .triangle 1 7 15,
    .triangle 1 7 20,
    .triangle 1 9 14,
    .triangle 1 10 14,
    .triangle 1 10 19,
    .triangle 1 14 20,
    .triangle 1 15 19,
    .triangle 4 5 15,
    .triangle 4 8 14,
    .triangle 6 13 20,
    .triangle 9 13 19,
    .hall {1,5,11,14} 0x800000000,
    .hall {1,5,16,19} 0x10000000000,
    .hall {1,8,11,15} 0x1000000000,
    .hall {1,8,16,20} 0x20000000000,
    .hall {2,6,9,12,14} 0x800000000000000000000000000000000000000000000000000,
    .hall {2,6,9,12,15} 0x200000000000000000000000000000000000,
    .hall {2,6,9,17,19} 0x10000000000000000000000000000000000000000000000000000,
    .hall {2,6,9,17,20} 0x4000000000000000000000000000000000000,
    .hall {3,7,13,14,19} 0x10000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {3,10,13,15,20} 0x20000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {4,6,7,13,14} 0x80000000004000000000000000000000000,
    .hall {4,9,10,13,15} 0x400000000000000000000000008000000000000000000000000,
    .hall {5,8,11,14,15} 0x4000000000000001000000000000000000000000000000,
    .hall {1,4,5,6,7} 0x2000000000000001a000000,
    .hall {1,4,8,9,10} 0x1000000000000000c2000000,
    .hall {3,7,14,15,19,20} 0x400004000000000000000000000000000000000000840000000000000000000000000000000000000000,
    .hall {3,10,14,15,19,20} 0x400004000000000000000000002100000000000000000000000000000000000000000000000000000000], [
  unpack 15 0x92002b0014124002a00151250029001601b0001002813a0007002714e0008002608b000b00250ca000c00240620023001706300220018019000000210590009002001c001f001a0a20002001e0a70003001c,
  unpack 15 0x14e0008003a08b000b003906200380017019000000370b60036001905c000a003501f0034001b0e0000500330e50006001d0230031000d0280030000e024002f000f029002e001008d002d00120d0002c0013,
  unpack 10 0x78003200440230043000d0280042000e0240041000f029004000100cb003f0011092003e0014125003d001601e0004003c13a0007003b,
].flatten, 7, 69⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,3,4}, {0,2,5,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.triangle 1 2 13,
    .triangle 1 2 18,
    .triangle 1 4 14,
    .triangle 1 4 19,
    .triangle 1 6 15,
    .triangle 1 7 15,
    .triangle 1 7 20,
    .triangle 1 9 14,
    .triangle 1 10 14,
    .triangle 1 10 19,
    .triangle 1 12 19,
    .triangle 1 12 20,
    .triangle 1 13 19,
    .triangle 1 14 17,
    .triangle 1 14 18,
    .triangle 1 14 20,
    .triangle 1 15 17,
    .triangle 1 15 18,
    .triangle 1 15 19,
    .triangle 2 11 18,
    .triangle 2 13 16,
    .triangle 4 5 15,
    .triangle 4 5 20,
    .triangle 4 8 14,
    .triangle 4 8 19,
    .triangle 4 11 19,
    .triangle 4 11 20,
    .triangle 4 14 16,
    .triangle 4 15 16,
    .triangle 5 9 13,
    .triangle 5 9 18,
    .triangle 5 12 18,
    .triangle 5 12 20,
    .triangle 5 13 17,
    .triangle 5 15 17,
    .triangle 6 8 13,
    .triangle 6 8 18,
    .triangle 6 10 11,
    .triangle 6 10 16,
    .triangle 6 11 20,
    .triangle 6 13 20,
    .triangle 6 15 16,
    .triangle 6 15 18,
    .triangle 7 9 11,
    .triangle 7 9 16,
    .triangle 7 11 17,
    .triangle 7 11 20,
    .triangle 7 12 16,
    .triangle 7 12 20,
    .triangle 7 15 17,
    .triangle 8 12 18,
    .triangle 8 12 19,
    .triangle 8 13 17,
    .triangle 8 14 17,
    .triangle 9 11 19,
    .triangle 9 13 19,
    .triangle 9 14 18,
    .triangle 10 11 17,
    .triangle 10 12 16,
    .triangle 10 12 19,
    .triangle 10 14 17,
    .hall {1,5,11,14} 0x800000000,
    .hall {1,5,16,19} 0x10000000000,
    .hall {1,8,11,15} 0x1000000000,
    .hall {1,8,16,20} 0x20000000000,
    .hall {2,4,6,7,9} 0x1000000000000000000000000000000000000000,
    .hall {2,4,6,7,10} 0x10000000000000000000000000000000000,
    .hall {2,6,9,12,14} 0x800000000000000000000000000000000000000000000000000,
    .hall {2,6,9,12,15} 0x200000000000000000000000000000000000,
    .hall {2,6,9,17,19} 0x10000000000000000000000000000000000000000000000000000,
    .hall {2,6,9,17,20} 0x4000000000000000000000000000000000000,
    .hall {1,3,11,13,16} 0x2000000000000000000000000000000000000000000000000000000000000000400000000,
    .hall {1,3,11,16,18} 0x200000000000000000000000000000000000000000000000000008000000000,
    .hall {2,4,6,7,12,14} 0x8000000000000004000000000000000000000000,
    .hall {2,4,6,7,17,19} 0x100000000000000080000000000000000000000000,
    .hall {2,4,9,10,17,20} 0x800000000000000000000000000000100000000000000000000000000,
    .hall {2,5,6,8,9} 0x4000040000000000000000000000000000,
    .hall {2,6,12,14,17,19} 0x800000000080000000000000000000000000000000000000000000000000000000000000000000,
    .hall {2,9,12,15,17,20} 0x100000000000000100000000000000000000000000000000000000000000000000000000000000000000,
    .hall {3,5,7,11,13,14} 0x4000000000400000000000000000000000000000,
    .hall {3,5,7,13,14,19} 0x10000000000000000000000000000000000000000000400000000000000000000000000000,
    .hall {3,5,7,14,16,19} 0x400000000000000000000000000000000000080000000000000000000000000000000000000000,
    .hall {3,5,7,14,18,19} 0x1000000000000000000000000000000000000000000000008000000000000000000000000000000,
    .hall {3,5,7,16,18,19} 0x80000000008000000000000000000000000000000,
    .hall {3,5,11,14,16,19} 0x400000000000000400000000000000000000000000000000000000000000000000000000000000,
    .hall {3,7,13,14,18,19} 0x1000010000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {3,8,10,11,15,20} 0x800000020000000000000000000000000000000000000000000000000000000,
    .hall {3,8,10,13,15,20} 0x20000000000000000000000000002000000000000000000000000000000000000000000000,
    .hall {3,8,10,15,16,20} 0x80000000000000000000000000400000000000000000000000000000000000000000000000000000000,
    .hall {3,8,10,15,18,20} 0x200000000000000000000000000000000000040000000000000000000000000000000000000000000000,
    .hall {3,8,10,16,18,20} 0x400000000040000000000000000000000000000000000000000000000,
    .hall {3,8,11,15,16,20} 0x80000000000000000000800000000000000000000000000000000000000000000000000000000000000,
    .hall {3,10,13,15,18,20} 0x200000000020000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {4,6,7,12,13} 0x8000080000000000000000000000000000000000,
    .hall {4,6,7,13,14} 0x80000000004000000000000000000000000,
    .hall {4,6,7,17,18} 0x100001000000000000000000000000000000000000,
    .hall {4,6,7,18,19} 0x1000000000080000000000000000000000000,
    .hall {4,9,10,12,13} 0x40000400000000000000000000000000000000000000000000000000,
    .hall {4,9,10,13,15} 0x400000000000000000000000008000000000000000000000000,
    .hall {4,9,10,17,18} 0x800008000000000000000000000000000000000000000000000000000,
    .hall {4,9,10,18,20} 0x8000000000000000000000000100000000000000000000000000,
    .hall {5,6,11,12,14} 0x20000200000000000000000000000000000,
    .hall {5,6,16,17,19} 0x400004000000000000000000000000000000,
    .hall {5,8,11,14,15} 0x4000000000000001000000000000000000000000000000,
    .hall {5,8,16,19,20} 0x80000000000000020000000000000000000000000000000,
    .hall {7,10,13,14,15} 0x100000000000000040000000000000000000000000000000000000000,
    .hall {7,10,18,19,20} 0x2000000000000000800000000000000000000000000000000000000000,
    .hall {8,9,11,12,15} 0x100001000000000000000000000000000000000000000000000,
    .hall {8,9,16,17,20} 0x2000020000000000000000000000000000000000000000000000,
    .hall {1,2,5,6,8} 0x4000000000000000000000000008800000,
    .hall {1,2,5,8,9} 0x40000000000000000000040800000,
    .hall {2,4,6,9,12,13} 0x400000000000000080000000000000000000080000000000000,
    .hall {2,4,6,9,17,18} 0x8000000000000001000000000000000000001000000000000000,
    .hall {2,7,12,13,14,15} 0x48000000000000000000000000080000000000000,
    .hall {2,10,17,18,19,20} 0x2800000000000000000000000000000000000000001000000000000000,
    .hall {0,3,11,12,13,14,15,20} 0x4000020000100000800000000000000000000000000000000000000000000000000000000000000,
    .hall {1,3,4,11,12,13} 0x800000000000000602000000,
    .hall {1,3,4,16,17,18} 0x1000000000000000c002000000,
    .hall {1,3,11,12,16,17} 0x10000100000000000000000000000000000000000000000000000000004200000000,
    .hall {1,4,5,6,7} 0x2000000000000001a000000,
    .hall {1,4,8,9,10} 0x1000000000000000c2000000,
    .hall {2,5,6,8,16,19} 0x80000000000404000000000000000000400000000000000,
    .hall {2,5,8,9,11,15} 0x100000000000000000001040000000000000020000000000000,
    .hall {2,12,14,15,19,20} 0x400004000000000180000000000000000000000000000000000000000000000000000000000000000000,
    .hall {2,14,15,17,19,20} 0x500004800000000000000000000000000000000000000000000000000000000000000000000000000000,
    .hall {1,3,4,12,13,17} 0x4000000000000000000000000000000000000000000000000000000000000004602000000,
    .hall {1,3,4,12,17,18} 0x4000000000000000000000000000000000000000000000000000000000c202000000,
    .hall {1,3,4,13,17,18} 0x400000000000000000000000000000000000000000000000000000000000000c402000000,
    .hall {4,5,6,7,11,14} 0x4000020000000004820000000000000000000000], [
  unpack 15 0x28008e003e024008d003f029008c004013a000f008b14e0012008a137000d008914c0010007c0230087003d0280086003e0240085003f0290084004013a000f008314e0012008210f000a0081110000b007b,
  unpack 15 0x8d009d00440d0009c004501b0004009b13a000f009a14e00120099019000200980ca00370097063009600620590015009514c0022009401c009300771370092007c0a2000500910e0003c0069023008f003d,
  unpack 15 0xa700ac006a0fb002e00ab110003000aa14c00a9004e14b00a8005b10f00a7007b08e002900a60a4003100a50bb003300a409000a3005f0860024007902300a1003d02800a0003e024009f003f029009e0040,
  unpack 15 0x12500bb005c08b002800ba09f00b9005d03700b8006f03a001400b7076002100b609e00b5004f0c8002b00b40b400b3006b0b600b2006705c001700b101f00b000780e0000800af0e5000900ae0a200ad0069,
  unpack 15 0x9c00ca00410cb00c9004308d00c800440d000c7004509200c6004601e000700c513a000f00c414e001200c3019000200c2022000c00c10ca003700c012100bf004712200be007d14d001100bd0ba00bc0059,
  unpack 15 0x89002500d906700d8006007500d700650e500d6007201f000900d510f003b00d405c00d3007811000d2007b0bb001800d107d0020006807800a200cf02300ce003d02800cd003e02400cc003f02900cb0040,
  unpack 15 0xde00e8006105f00e70074138000e00e614d001100e507b00e400520ba00e3005906800e2004b0cf00e100630fb001a00e0072001e00df08600de004c0dd00dd005601700dc006e03c000100db090002400da,
  unpack 15 0x14b002900580e300d000f602300f5003d02800f4003e02400f3003f02900f2004008800f100420cb00f000430d000ef004501e000700ee13a000f00ed14e001200ec019000200eb022000c00ea0ca003700e9,
  unpack 15 0xfa010600540e2010500580670019010408e0026010310c003a01020a40101004a07a010000660f800ff0076076002100fe09e002d004f07a00f700fc08800fb004208d00fa004408e00f900660e2002600f8,
  unpack 15 0x2700fd01150230114003d0280113003e088011200420d00111004501900020110022000c010f0ca0037010e0de010d0061063010c006205f010b0074122010a007d06401090075136001b010814b001c0107,
  unpack 15 0xcb0124004307601230050138012200550cf003801210e3012000630ca001d011f0de011e00610a20005011d0a70006011c0e0011b00690e5011a006a10f003b0119137003c004d0210088011702600900116,
  unpack 15 0xcd002c01330c8003601320b40131006b0b90130006c0ca001d012f063012e0062059012d00770780015012c07d0016012b0b6012a00670bb0129006810f003301281370035004d0240126003f02901250040,
  unpack 15 0x9c014200410cb0141004308d014000440d0013f004501b0004013e0190002013d076013c0050138013b0055027000e013a0cf003801390680138006406401370075136001b01360a3013500510fa01340054,
  unpack 15 0x7a0151006603c015000700350013014f078014e007a14c0022014d110014c004e07d0020014b0a70030014a0bb014900680e50148006a01f0009014705c0018007801c012701450230144003d0240143003f,
  unpack 15 0xc8003601600b4015f006b10c002f015e0f8015d007610e015c007e0ba0032015b0dd0039015a0fb0159005614d015800590e20157005a08e0026015608900270155090002a01540670153006007501520065,
  unpack 15 0xcb016f004308d016e00440d0016d0045092016c004601e0007016b0190002016a13801690055027000e01680cf003801670f9016600480e30165006306401640075136001b01630a3016200510fa01610054,
  unpack 15 0x370000017e0ca001d017d063017c00620a2017b007101c0005017a14c00310179059017800771370177007c078001501760b60035006702100880174072014601730230172003d0280171003e08801700042,
  unpack 15 0x136001b018d0a3018c00510cd002c018b0b9018a006c08b0189005d125002801880b50187005714d0186005c08600230185090002a0184122003401830720182004c0a40181005f0170180006d022017f007f,
  unpack 15 0x23019c003d028019b003e024019a003f0290199004009c0198004108d019700440920196004601b0004019513a000f019414e00120193019000201920760191005013801900055027000e018f064018e0075,
  unpack 15 0x6701ab0060019000301aa0a7003001a90e501a8006a01f000901a705c01a600780bb001801a507d01a40068075002001a308901a200650dd002501a10fb002700561240118019f0260090019e09f0175019d,
  unpack 15 0x59001601ba05f001a01b909e002d008002301b7003d02801b6003e08801b500420cb01b4004308d01b3004409201b2004601e000701b109f01b0004908b01af005e125002801ae14d01ad005c090002a01ac,
  unpack 15 0xa2003101c907501c800650e001c7006910e01c6007e01f000801c507b001f01c413801c300520a301c2005305c01c100780bb001801c010c002f01bf0cf003801be06801bd006407d01bc00680f801bb0076,
  unpack 15 0x14e001201d809f01d7004908b01d6005e125002801d514d01d4005c027001101d3090002a01d20a401d1005f06701d00060019000301cf14c01ce004e0fb01cd007310f01cc007b021000a01cb089002701ca,
  unpack 12 0x6201a001e4026009001e311001b801e202301e1003d02801e0003e02401df003f02901de00400cb01dd004308d01dc004409201db004601e000701da13a000f01d9,
].flatten, 9, 485⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer34_checked : (layer34.all Package.checked) = true := by decide +kernel

def layer35 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0,3,5}, {1,4,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2,5,8,11} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0,3,5}, {1,2,4,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {1,2,5,8,11} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,3,5}, {2,4,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {2,6,12,14} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1,3,5}, {0,2,4,6}, {1,2}, {0,3}, {1,3}, {2,3}, {0,4}, {1,4}, {2,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}], [.hall {2,6,12,14} 0x0], [], 0, 0⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer35_checked : (layer35.all Package.checked) = true := by decide +kernel
def layers : Fin 36 → List Package := ![layer0, layer1, layer2, layer3, layer4, layer5, layer6, layer7, layer8, layer9, layer10, layer11, layer12, layer13, layer14, layer15, layer16, layer17, layer18, layer19, layer20, layer21, layer22, layer23, layer24, layer25, layer26, layer27, layer28, layer29, layer30, layer31, layer32, layer33, layer34, layer35]

private theorem layers_checked (k : Fin 36) :
    ((layers k).all Package.checked) = true := by
  fin_cases k
  · exact layer0_checked
  · exact layer1_checked
  · exact layer2_checked
  · exact layer3_checked
  · exact layer4_checked
  · exact layer5_checked
  · exact layer6_checked
  · exact layer7_checked
  · exact layer8_checked
  · exact layer9_checked
  · exact layer10_checked
  · exact layer11_checked
  · exact layer12_checked
  · exact layer13_checked
  · exact layer14_checked
  · exact layer15_checked
  · exact layer16_checked
  · exact layer17_checked
  · exact layer18_checked
  · exact layer19_checked
  · exact layer20_checked
  · exact layer21_checked
  · exact layer22_checked
  · exact layer23_checked
  · exact layer24_checked
  · exact layer25_checked
  · exact layer26_checked
  · exact layer27_checked
  · exact layer28_checked
  · exact layer29_checked
  · exact layer30_checked
  · exact layer31_checked
  · exact layer32_checked
  · exact layer33_checked
  · exact layer34_checked
  · exact layer35_checked

private def layerIndex (p : Fin 284) : Fin 36 :=
  ⟨p.val / 8, by omega⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem in_range : ∀ p : Fin 284, p.val % 8 < (layers (layerIndex p)).length := by
  decide +kernel

def package (p : Fin 284) : Package :=
  (layers (layerIndex p)).get ⟨p.val % 8, in_range p⟩

theorem package_checked (p : Fin 284) : (package p).checked = true := by
  apply List.all_eq_true.mp (layers_checked (layerIndex p))
  exact List.get_mem _ _

end OMA.Ramsey38.Singleton17Reps

namespace OMA.Ramsey38.Singleton17
open Finset SimpleGraph OMA.Ramsey38.Profile OMA.Ramsey38.Singleton17Reps
open scoped BigOperators

def missing : Fin 6 → Finset (Finset (Fin 7)) :=
  ![{{0, 1}, {0, 2}, {1, 2}, {0, 3}}, {{0, 1}, {0, 2}, {0, 3}, {0, 4}}, {{0, 1}, {0, 2}, {0, 3}, {1, 4}}, {{0, 1}, {0, 2}, {0, 3}, {4, 5}}, {{0, 1}, {0, 2}, {3, 4}, {3, 5}}, {{0, 1}, {0, 2}, {3, 4}, {5, 6}}]

def declaredPairs : Fin 6 → Fin 17 → Finset (Fin 7) :=
  ![![{1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}], ![{1, 2}, {1, 3}, {2, 3}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}], ![{1, 2}, {1, 3}, {2, 3}, {0, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}], ![{1, 2}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}], ![{1, 2}, {0, 3}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {0, 5}, {1, 5}, {2, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}], ![{1, 2}, {0, 3}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}]]

def available : Fin 6 → Finset (Fin 7) :=
  ![{0, 1, 2, 3}, {0, 1, 2, 3, 4}, {0, 1, 2, 3, 4}, {0, 1, 2, 3, 4, 5}, {0, 1, 2, 3, 4, 5}, {0, 1, 2, 3, 4, 5, 6}]

def capacity : Fin 6 → Fin 7 → Nat :=
  ![![2, 2, 2, 1, 0, 0, 0], ![3, 1, 1, 1, 1, 0, 0], ![2, 2, 1, 1, 1, 0, 0], ![2, 1, 1, 1, 1, 1, 0], ![1, 1, 1, 2, 1, 1, 0], ![1, 1, 1, 1, 1, 1, 1]]

def profile (k : Fin 6) (T U : Finset (Fin 7)) : Fin 21 → Finset (Fin 7) :=
  Fin.cases Finset.univ (Fin.cases {0} (Fin.cases T (Fin.cases U (declaredPairs k))))

def labelsMask (S : Finset (Fin 7)) : Nat :=
  ∑ a ∈ S, 1 <<< a.val

def pairTable : Fin 21 → Finset (Fin 7) :=
  ![{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {0, 5}, {1, 5}, {2, 5}, {3, 5}, {4, 5}, {0, 6}, {1, 6}, {2, 6}, {3, 6}, {4, 6}, {5, 6}]

def unpackLabels (value : Nat) (a : Fin 7) : Fin 7 :=
  ⟨((value >>> (3 * a.val)) &&& 7) % 7, Nat.mod_lt _ (by decide)⟩

private def unpackMoves (value : Nat) : Fin 284 × (Fin 7 → Fin 7) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21) :=
  (⟨(value &&& 511) % 284, Nat.mod_lt _ (by decide)⟩,
   fun a => ⟨((value >>> (9 + 3 * a.val)) &&& 7) % 7, Nat.mod_lt _ (by decide)⟩,
   fun i => ⟨((value >>> (30 + 5 * i.val)) &&& 31) % 21, Nat.mod_lt _ (by decide)⟩,
   fun i => ⟨((value >>> (135 + 5 * i.val)) &&& 31) % 21, Nat.mod_lt _ (by decide)⟩)

set_option maxHeartbeats 3000000 in
private def lookup0 (key : Nat) : Nat :=
  if key<898 then if key<267 then if key<142 then if key<135 then if key<130 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1000 else if key<132 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1001 else 0xa4e508bdcd5b1493a0c428c4105272845ee6ad8a49d062146208358ca001 else if key<139 then if key<136 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1002 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1003 else if key<141 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1004 else 0xa4e508bdcd5b1493a0c428c4105272845ee6ad8a49d062146208358ca004 else if key<258 then if key<143 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1005 else if key<257 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1006 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1001 else if key<263 then if key<260 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1007 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1008 else if key<264 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1009 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d100a else if key<519 then if key<271 then if key<269 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d100b else if key<270 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d100c else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d100d else if key<514 then if key<513 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d100e else 0xa4e508bdcd5b1493a0c42886105272845ee6ad8a49d062144308358ca001 else if key<516 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1008 else 0xa4e508bdcd5b1493a0c428c4105272845ee6ad8a49d062146208358ca007 else if key<525 then if key<520 then 0xa4e508bdcd5b1493a0c428c4105272845ee6ad8a49d062146208358ca009 else if key<523 then 0xa4e508bdcd5b1493a0c428c4105272845ee6ad8a49d062146208358ca00a else 0xa4e508bdcd5b1493a0c428c4105272845ee6ad8a49d062146208358ca00c else if key<527 then if key<526 then 0xa4e508bdcd5b1493a0c428c4105272845ee6ad8a49d062146208358ca00b else 0xa4e508bdcd5b1493a0c428c4105272845ee6ad8a49d062146208358ca00d else if key<897 then 0xa4e508bdcd5b1493a0c428c4105272845ee6ad8a49d062146208358ca00e else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1002 else if key<1412 then if key<911 then if key<904 then if key<900 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1009 else if key<903 then 0xa4e508bdcd5b1493a0c42886105272845ee6ad8a49d062144308358ca009 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d100f else if key<909 then if key<907 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1010 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1011 else if key<910 then 0xa4e508bdcd5b1493a0c428c4105272845ee6ad8a49d062146208358ca011 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1012 else if key<1028 then if key<1025 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1013 else if key<1026 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1003 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d100a else if key<1409 then if key<1031 then 0xa4e508bdcd5b1493a0c42886105272845ee6ad8a49d062144308358ca00a else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1010 else if key<1410 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1004 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d100b else if key<1794 then if key<1666 then if key<1415 then 0xa4e508bdcd5b1493a0c42886105272845ee6ad8a49d062144308358ca00c else if key<1665 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1011 else 0xa4e508bdcd5b1493a0c42886105272845ee6ad8a49d062144308358ca004 else if key<1671 then if key<1668 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d100c else 0xa4e508bdcd5b1493a0c42886105272845ee6ad8a49d062144308358ca00b else if key<1793 then 0xa4e508bdcd5b1493a0c42886105272845ee6ad8a49d062144308358ca011 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1005 else if key<1921 then if key<1796 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d100d else if key<1799 then 0xa4e508bdcd5b1493a0c42886105272845ee6ad8a49d062144308358ca00d else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1012 else if key<1924 then if key<1922 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1006 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d100e else if key<1927 then 0xa4e508bdcd5b1493a0c42886105272845ee6ad8a49d062144308358ca00e else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1013

set_option maxHeartbeats 3000000 in
private def lookup1 (key : Nat) : Nat :=
  if key<1045 then if key<269 then if key<150 then if key<141 then if key<135 then if key<130 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1014 else if key<132 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1015 else 0xa4e508bdcd5b1493a0a620c4105272845ee6ad8a49d053106208358ca015 else if key<136 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1016 else if key<139 then 0xa4e128bdcb6b1474a0a430c4105271849ee62daa41d2431462083585a015 else 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899016 else if key<144 then if key<142 then 0xa4e3093dcc5b5483a48628c4105270945ee5b58a3a50521862083588b016 else if key<143 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1017 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1018 else if key<147 then 0xa42728bd6e6b1472912830c410525184ded62dca3152441c62083531a015 else if key<149 then 0xa467283d8e6ad483112728c41052519c1ed6396a324a821c620835519016 else 0xa467093d8e5b548218e928c41052509c5ed5b98a2a4c722062083550b016 else if key<157 then if key<154 then if key<151 then 0xa4a7183dae62d493150720c41052538c1ed7316a498a8390620835711017 else if key<153 then 0xa4a7183dae62d493150720c41052538c1ed7316a498a8390620835711018 else 0xa461393d8b73544418e548c41052309c9ec5b9aa220c72a4620835463016 else if key<155 then 0xa4a3383dac72d464950438c4105233941ec7356a418893946208356a1017 else if key<156 then 0xa4a3383dac72d464950438c4105233941ec7356a418893946208356a1018 else 0xa4a309bdac5b9462a48838c4105213945eb7358a3948941862083568c017 else if key<257 then if key<158 then 0xa4a309bdac5b9462a48838c4105213945eb7358a3948941862083568c018 else if key<159 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1019 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d101a else if key<260 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1015 else if key<264 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d101b else 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e621462083589901b else if key<537 then if key<513 then if key<281 then if key<272 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d101c else if key<277 then 0xa467283d8e6ad483112728c41052519c1ed6396a324a821c62083551901b else 0xa4a7183dae62d493150720c41052538c1ed7316a498a839062083571101c else if key<284 then 0xa4a3383dac72d464950438c4105233941ec7356a418893946208356a101c else if key<285 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d101d else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d101e else if key<523 then if key<514 then 0xa4e508bdcd5b1493a0a62086105272845ee6ad8a49d053104308358ca015 else if key<520 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d101b else 0xa4e3093dcc5b5483a48628c4105270945ee5b58a3a50521862083588b01b else if key<528 then 0xa4e508bdcd5b1493a0a620c4105272845ee6ad8a49d053106208358ca01c else if key<531 then 0xa467093d8e5b548218e928c41052509c5ed5b98a2a4c722062083550b01b else 0xa4a708bdae5b149298e820c4105253845ed72d8a494c741062083570a01c else if key<921 then if key<897 then if key<538 then 0xa4a309bdac5b9462a48838c4105213945eb7358a3948941862083568c01c else if key<539 then 0xa4e508bdcd5b1493a0a620c4105272845ee6ad8a49d053106208358ca01d else 0xa4e508bdcd5b1493a0a620c4105272845ee6ad8a49d053106208358ca01e else if key<904 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1016 else if key<912 then 0xa4e128bdcb6b1474a0a43086105271849ee62daa41d2431443083585a01c else 0xa42728bd6e6b14729128308610525184ded62dca3152441c43083531a01c else if key<1028 then if key<1025 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d101f else if key<1026 then 0xa4e128bdcb6b1474a0a43086105271849ee62daa41d2431443083585a015 else 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e621443083589901b else if key<1040 then if key<1031 then 0xa4e3093dcc5b5483a4862886105270945ee5b58a3a50521843083588b01b else 0xa4e128bdcb6b1474a0a430c4105271849ee62daa41d2431462083585a01c else if key<1043 then 0xa461393d8b73544418e548c41052309c9ec5b9aa220c72a462083546301b else 0xa4a138bdab73145498e440c4105233849ec72daa410c749462083566201c else if key<2436 then if key<1808 then if key<1429 then if key<1409 then if key<1046 then 0xa4a119bdab639453248740c41052138c9eb731aa390a849862083565401c else if key<1047 then 0xa4e128bdcb6b1474a0a430c4105271849ee62daa41d2431462083585a01d else 0xa4e128bdcb6b1474a0a430c4105271849ee62daa41d2431462083585a01e else if key<1412 then 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899016 else if key<1424 then 0xa4e508bdcd5b1493a0a62086105272845ee6ad8a49d053104308358ca01c else 0xa42538bd6d7314539126408610523284dec6adca3110549c4308352e201c else if key<1680 then if key<1665 then 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e621462083589901f else if key<1666 then 0xa4e3093dcc5b5483a4862886105270945ee5b58a3a50521843083588b016 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d101c else if key<1683 then 0xa42519bd6d6394521cc940861052128cdeb6b1ca290e64a04308352d401c else if key<1793 then 0xa467283d8e6ad483112728861052519c1ed6396a324a821c43083551901f else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1017 else if key<2055 then if key<2049 then if key<1921 then 0xa42728bd6e6b14729128308610525184ded62dca3152441c43083531a01d else if key<1936 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1018 else 0xa42728bd6e6b14729128308610525184ded62dca3152441c43083531a01e else if key<2050 then 0xa42728bd6e6b14729128308610525184ded62dca3152441c43083531a015 else if key<2052 then 0xa467283d8e6ad483112728861052519c1ed6396a324a821c43083551901b else 0xa467093d8e5b548218e928861052509c5ed5b98a2a4c722043083550b01b else if key<2061 then if key<2056 then 0xa42728bd6e6b1472912830c410525184ded62dca3152441c62083531a01c else if key<2059 then 0xa461393d8b73544418e548861052309c9ec5b9aa220c72a443083546301b else 0xa42538bd6d731453912640c410523284dec6adca3110549c6208352e201c else if key<2063 then if key<2062 then 0xa42519bd6d6394521cc940c41052128cdeb6b1ca290e64a06208352d401c else 0xa42728bd6e6b1472912830c410525184ded62dca3152441c62083531a01d else if key<2433 then 0xa42728bd6e6b1472912830c410525184ded62dca3152441c62083531a01e else 0xa467283d8e6ad483112728861052519c1ed6396a324a821c430835519016 else if key<3202 then if key<2699 then if key<2689 then if key<2440 then 0xa4a708bdae5b149298e82086105253845ed72d8a494c741043083570a01c else if key<2445 then 0xa4a138bdab73145498e44086105233849ec72daa410c749443083566201c else 0xa467283d8e6ad483112728c41052519c1ed6396a324a821c62083551901f else if key<2690 then 0xa467093d8e5b548218e928861052509c5ed5b98a2a4c722043083550b016 else if key<2696 then 0xa4a7183dae62d493150720861052538c1ed7316a498a839043083571101c else 0xa4a119bdab639453248740861052138c9eb731aa390a849843083565401c else if key<2945 then if key<2817 then 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e621443083589901f else if key<2824 then 0xa4a7183dae62d493150720861052538c1ed7316a498a8390430835711017 else 0xa4e128bdcb6b1474a0a43086105271849ee62daa41d2431443083585a01d else if key<2952 then 0xa4a7183dae62d493150720861052538c1ed7316a498a8390430835711018 else if key<3201 then 0xa4e128bdcb6b1474a0a43086105271849ee62daa41d2431443083585a01e else 0xa461393d8b73544418e548861052309c9ec5b9aa220c72a4430835463016 else if key<3460 then if key<3329 then if key<3204 then 0xa4a3383dac72d46495043886105233941ec7356a418893944308356a101c else if key<3207 then 0xa4a309bdac5b9462a4883886105213945eb7358a3948941843083568c01c else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d101f else if key<3332 then 0xa4a3383dac72d46495043886105233941ec7356a418893944308356a1017 else if key<3457 then 0xa4e508bdcd5b1493a0a62086105272845ee6ad8a49d053104308358ca01d else 0xa4a3383dac72d46495043886105233941ec7356a418893944308356a1018 else if key<3713 then if key<3585 then 0xa4e508bdcd5b1493a0a62086105272845ee6ad8a49d053104308358ca01e else if key<3586 then 0xa4a309bdac5b9462a4883886105213945eb7358a3948941843083568c017 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d101d else if key<3841 then if key<3714 then 0xa4a309bdac5b9462a4883886105213945eb7358a3948941843083568c018 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d101e else if key<3969 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1019 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d101a

set_option maxHeartbeats 3000000 in
private def lookup2 (key : Nat) : Nat :=
  if key<1410 then if key<281 then if key<156 then if key<143 then if key<136 then if key<132 then if key<130 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1020 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1021 else if key<135 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1022 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1023 else if key<141 then if key<139 then 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899022 else 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899023 else if key<142 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1024 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1025 else if key<150 then if key<147 then if key<144 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1026 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1027 else if key<149 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1028 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1029 else if key<153 then if key<151 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d102a else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d102b else if key<154 then 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899029 else if key<155 then 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e621462083589902a else 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e621462083589902b else if key<267 then if key<257 then if key<158 then if key<157 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d102c else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d102d else if key<159 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d102e else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d102f else if key<260 then if key<258 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1021 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1030 else if key<263 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1031 else if key<264 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1032 else 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899031 else if key<272 then if key<270 then if key<269 then 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899032 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1033 else if key<271 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1034 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1035 else if key<277 then if key<275 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1036 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1037 else if key<278 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1038 else if key<279 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1039 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d103a else if key<898 then if key<514 then if key<285 then if key<283 then if key<282 then 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899038 else 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899039 else if key<284 then 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e621462083589903a else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d103b else if key<287 then if key<286 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d103c else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d103d else if key<513 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d103e else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1022 else if key<531 then if key<523 then if key<520 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1031 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d103f else if key<528 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1040 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1041 else if key<538 then if key<537 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1042 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1043 else if key<539 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1044 else if key<897 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1045 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1023 else if key<1026 then if key<915 then if key<907 then if key<904 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1032 else 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899040 else if key<912 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1046 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1047 else if key<922 then if key<921 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1048 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1049 else if key<923 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d104a else if key<1025 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d104b else 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899022 else if key<1043 then if key<1031 then if key<1028 then 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899031 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d103f else if key<1040 then 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899040 else 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899041 else if key<1046 then if key<1045 then 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899042 else 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899043 else if key<1047 then 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899044 else if key<1409 then 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899045 else 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899023 else if key<2445 then if key<1922 then if key<1665 then if key<1427 then if key<1415 then if key<1412 then 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899032 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1040 else if key<1424 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1046 else 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899047 else if key<1430 then if key<1429 then 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899048 else 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899049 else if key<1431 then 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e621462083589904a else 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e621462083589904b else if key<1793 then if key<1680 then if key<1666 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1024 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1033 else if key<1683 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d104c else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d104d else if key<1808 then if key<1794 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1025 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1034 else if key<1811 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d104e else if key<1921 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d104f else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1026 else if key<2061 then if key<2050 then if key<1939 then if key<1936 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1035 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1050 else if key<2049 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1051 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1027 else if key<2055 then if key<2052 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1036 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1041 else if key<2056 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1047 else if key<2059 then 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899041 else 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899047 else if key<2434 then if key<2063 then if key<2062 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d104c else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d104e else if key<2433 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1050 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1028 else if key<2439 then if key<2436 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1037 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1042 else if key<2440 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1048 else if key<2443 then 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899042 else 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899048 else if key<3204 then if key<2818 then if key<2690 then if key<2447 then if key<2446 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d104d else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d104f else if key<2689 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1051 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1029 else if key<2699 then if key<2696 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1038 else 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899043 else if key<2817 then 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899049 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d102a else if key<2946 then if key<2827 then if key<2824 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1039 else 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899044 else if key<2945 then 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e621443083589904a else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d102b else if key<2955 then if key<2952 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d103a else 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899045 else if key<3201 then 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e621443083589904b else if key<3202 then 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899029 else 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899038 else if key<3463 then if key<3332 then if key<3329 then if key<3207 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1043 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1049 else if key<3330 then 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e621443083589902a else 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899039 else if key<3457 then if key<3335 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1044 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d104a else if key<3458 then 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e621443083589902b else if key<3460 then 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e621443083589903a else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1045 else if key<3714 then if key<3586 then if key<3585 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d104b else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d102c else if key<3713 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d103b else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d102d else if key<3842 then if key<3841 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d103c else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d102e else if key<3969 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d103d else if key<3970 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d102f else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d103e

set_option maxHeartbeats 3000000 in
private def lookup3 (key : Nat) : Nat :=
  if key<2469 then if key<568 then if key<187 then if key<160 then if key<147 then if key<139 then if key<132 then if key<130 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1052 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1053 else if key<135 then 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca053 else if key<136 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1054 else 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a053 else if key<142 then if key<141 then 0xa4e3283dae62d2a41cc428c4105271941ed73169520e6214620835899054 else 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b054 else if key<143 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1055 else if key<144 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1056 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1057 else if key<154 then if key<150 then if key<149 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1058 else 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca058 else if key<151 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1059 else if key<153 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d105a else 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a058 else if key<157 then if key<155 then 0xa4e3283dae62d2a41cc428c4105271941ed73169520e6214620835899059 else if key<156 then 0xa4e3283dae62d2a41cc428c4105271941ed73169520e621462083589905a else 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b059 else if key<158 then 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b05a else if key<159 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d105b else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d105c else if key<175 then if key<169 then if key<165 then if key<163 then 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad1057 else 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad1058 else if key<166 then 0x9d2508bd4849dcc6aca620c4104e92845ea424ee63565310620834aca058 else if key<167 then 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad1059 else 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad105a else if key<172 then if key<170 then 0x9d2128bd0a49d8e6aca430c4104e91849e9428ed63964314620834a5a058 else if key<171 then 0x9d23283d2a41dae62cc428c4104e91941e9520ed73166214620834a99059 else 0x9d23283d2a41dae62cc428c4104e91941e9520ed73166214620834a9905a else if key<173 then 0x9d23093d2851dac72c8628c4104e90945e8524ec73565218620834a8b059 else if key<174 then 0x9d23093d2851dac72c8628c4104e90945e8524ec73565218620834a8b05a else 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad105b else if key<181 then if key<178 then if key<177 then 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad105c else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d105d else if key<179 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d105e else if key<180 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d105f else 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca05e else if key<184 then if key<182 then 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca05f else if key<183 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1060 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1061 else if key<185 then 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a05e else if key<186 then 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a05f else 0xa4e3283dae62d2a41cc428c4105271941ed73169520e6214620835899060 else if key<309 then if key<277 then if key<257 then if key<189 then if key<188 then 0xa4e3283dae62d2a41cc428c4105271941ed73169520e6214620835899061 else 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b060 else if key<190 then 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b061 else if key<191 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1062 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1063 else if key<264 then if key<260 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1053 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1064 else if key<269 then 0xa4e3283dae62d2a41cc428c4105271941ed73169520e6214620835899064 else if key<272 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1065 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1066 else if key<293 then if key<284 then if key<281 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1067 else 0xa4e3283dae62d2a41cc428c4105271941ed73169520e6214620835899067 else if key<285 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1068 else if key<288 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1069 else 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad1066 else if key<301 then if key<297 then 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad1067 else if key<300 then 0x9d23283d2a41dae62cc428c4104e91941e9520ed73166214620834a99067 else 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad1068 else if key<305 then 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad1069 else if key<308 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d106a else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d106b else if key<537 then if key<513 then if key<313 then if key<312 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d106c else 0xa4e3283dae62d2a41cc428c4105271941ed73169520e621462083589906b else if key<316 then 0xa4e3283dae62d2a41cc428c4105271941ed73169520e621462083589906c else if key<317 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d106d else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d106e else if key<523 then if key<514 then 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca053 else if key<520 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1064 else 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b064 else if key<528 then 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca065 else if key<531 then 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca066 else 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca067 else if key<553 then if key<539 then if key<538 then 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b067 else 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca068 else if key<544 then 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca069 else if key<547 then 0x9d2508bd4849dcc6aca620c4104e92845ea424ee63565310620834aca066 else 0x9d2508bd4849dcc6aca620c4104e92845ea424ee63565310620834aca067 else if key<561 then if key<554 then 0x9d23093d2851dac72c8628c4104e90945e8524ec73565218620834a8b067 else if key<555 then 0x9d2508bd4849dcc6aca620c4104e92845ea424ee63565310620834aca068 else 0x9d2508bd4849dcc6aca620c4104e92845ea424ee63565310620834aca069 else if key<562 then 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca06a else if key<563 then 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca06b else 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca06c else if key<1665 then if key<1047 then if key<945 then if key<904 then if key<570 then if key<569 then 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b06b else 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b06c else if key<571 then 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca06d else if key<897 then 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca06e else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1054 else if key<921 then if key<912 then 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a065 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d106f else if key<928 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1070 else if key<937 then 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad106f else 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad1070 else if key<1028 then if key<953 then if key<952 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1071 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1072 else if key<1025 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1073 else if key<1026 then 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a053 else 0xa4e3283dae62d2a41cc42886105271941ed73169520e6214430835899064 else if key<1043 then if key<1031 then 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b064 else if key<1040 then 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a065 else 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a066 else if key<1045 then 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a067 else if key<1046 then 0xa4e1193d8d72d0951c8530c41052708c9ec6b9684a8e4298620835853067 else 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a068 else if key<1078 then if key<1063 then if key<1059 then if key<1056 then 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a069 else 0x9d2128bd0a49d8e6aca430c4104e91849e9428ed63964314620834a5a066 else if key<1061 then 0x9d2128bd0a49d8e6aca430c4104e91849e9428ed63964314620834a5a067 else if key<1062 then 0x9d21193d0951d8d72c8530c4104e908c9e84a8ec6b964298620834a53067 else 0x9d2128bd0a49d8e6aca430c4104e91849e9428ed63964314620834a5a068 else if key<1075 then if key<1073 then 0x9d2128bd0a49d8e6aca430c4104e91849e9428ed63964314620834a5a069 else if key<1074 then 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a06a else 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a06b else if key<1076 then 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a06c else if key<1077 then 0xa4e1193d8d72d0951c8530c41052708c9ec6b9684a8e429862083585306b else 0xa4e1193d8d72d0951c8530c41052708c9ec6b9684a8e429862083585306c else if key<1429 then if key<1409 then if key<1079 then 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a06d else 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a06e else if key<1412 then 0xa4e3283dae62d2a41cc42886105271941ed73169520e6214430835899054 else if key<1424 then 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca065 else 0xa4e3283dae62d2a41cc428c4105271941ed73169520e621462083589906f else if key<1457 then if key<1440 then 0xa4e3283dae62d2a41cc428c4105271941ed73169520e6214620835899070 else if key<1445 then 0x9d23283d2a41dae62cc428c4104e91941e9520ed73166214620834a9906f else 0x9d23283d2a41dae62cc428c4104e91941e9520ed73166214620834a99070 else if key<1460 then 0xa4e3283dae62d2a41cc428c4105271941ed73169520e6214620835899071 else if key<1461 then 0xa4e3283dae62d2a41cc428c4105271941ed73169520e6214620835899072 else 0xa4e3283dae62d2a41cc428c4105271941ed73169520e6214620835899073 else if key<2056 then if key<1808 then if key<1699 then if key<1680 then if key<1666 then 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b054 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1065 else if key<1683 then 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b06f else if key<1696 then 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b070 else 0x9d23093d2851dac72c8628c4104e90945e8524ec73565218620834a8b06f else if key<1714 then if key<1713 then 0x9d23093d2851dac72c8628c4104e90945e8524ec73565218620834a8b070 else 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b071 else if key<1715 then 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b072 else if key<1793 then 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b073 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1055 else if key<1952 then if key<1841 then if key<1824 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1074 else 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad1074 else if key<1921 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1075 else if key<1936 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1056 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1076 else if key<2050 then if key<1969 then 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad1076 else if key<2049 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1077 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1057 else if key<2052 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1066 else if key<2055 then 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca066 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d106f else if key<2090 then if key<2080 then if key<2061 then if key<2059 then 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a066 else 0xa4e3283dae62d2a41cc42886105271941ed73169520e621443083589906f else if key<2062 then 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b06f else if key<2063 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1074 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1076 else if key<2086 then if key<2083 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1078 else if key<2085 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1079 else 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca079 else if key<2087 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d107a else if key<2089 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d107b else 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a079 else if key<2095 then if key<2092 then if key<2091 then 0xa4e3283dae62d2a41cc428c4105271941ed73169520e621462083589907a else 0xa4e3283dae62d2a41cc428c4105271941ed73169520e621462083589907b else if key<2093 then 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b07a else if key<2094 then 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b07b else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d107c else if key<2440 then if key<2433 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d107d else if key<2436 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1058 else 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca067 else if key<2445 then 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a067 else if key<2464 then 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b070 else 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad1079 else if key<4761 then if key<3714 then if key<3201 then if key<2729 then if key<2690 then if key<2476 then if key<2473 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d107e else 0xa4e3283dae62d2a41cc428c4105271941ed73169520e621462083589907e else if key<2477 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d107f else if key<2689 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1080 else 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca058 else if key<2699 then if key<2696 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1067 else 0xa4e1193d8d72d0951c8530861052708c9ec6b9684a8e4298430835853067 else if key<2720 then 0xa4e3283dae62d2a41cc42886105271941ed73169520e6214430835899070 else if key<2723 then 0x9d2508bd4849dcc6aca62086104e92845ea424ee63565310430834aca079 else 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad107e else if key<2848 then if key<2731 then if key<2730 then 0xa4e3093dac72d2851c8628c4105270945ec73568524e521862083588b07e else 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca07f else if key<2817 then 0xa4e508bdcc6ad4849ca620c4105272845ee6356a424e53106208358ca080 else if key<2824 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1059 else 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a068 else if key<2952 then if key<2857 then 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad107a else if key<2945 then 0x9d2128bd0a49d8e6aca43086104e91849e9428ed63964314430834a5a07f else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d105a else if key<2976 then 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a069 else if key<2985 then 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad107b else 0x9d2128bd0a49d8e6aca43086104e91849e9428ed63964314430834a5a080 else if key<3360 then if key<3235 then if key<3204 then if key<3202 then 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a058 else 0xa4e3283dae62d2a41cc42886105271941ed73169520e6214430835899067 else if key<3207 then 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b067 else if key<3232 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1070 else 0x9d2128bd0a49d8e6aca43086104e91849e9428ed63964314430834a5a079 else if key<3239 then if key<3237 then 0x9d23283d2a41dae62cc42886104e91941e9520ed73166214430834a9907e else if key<3238 then 0x9d23093d2851dac72c862886104e90945e8524ec73565218430834a8b07e else 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a07f else if key<3329 then 0xa4e128bd8e6ad0a49ca430c4105271849ed63969428e431462083585a080 else if key<3332 then 0xa4e3283dae62d2a41cc42886105271941ed73169520e6214430835899059 else 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca068 else if key<3493 then if key<3457 then if key<3365 then 0x9d23283d2a41dae62cc42886104e91941e9520ed73166214430834a9907a else 0x9d2508bd4849dcc6aca62086104e92845ea424ee63565310430834aca07f else if key<3460 then 0xa4e3283dae62d2a41cc42886105271941ed73169520e621443083589905a else if key<3488 then 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca069 else 0x9d23283d2a41dae62cc42886104e91941e9520ed73166214430834a9907b else if key<3616 then if key<3585 then 0x9d2508bd4849dcc6aca62086104e92845ea424ee63565310430834aca080 else if key<3586 then 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b059 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1068 else if key<3619 then 0x9d23093d2851dac72c862886104e90945e8524ec73565218430834a8b07a else if key<3713 then 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad107f else 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b05a else if key<4121 then if key<4103 then if key<3969 then if key<3747 then if key<3744 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1069 else 0x9d23093d2851dac72c862886104e90945e8524ec73565218430834a8b07b else if key<3841 then 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad1080 else if key<3872 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d105b else 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad107c else if key<4097 then if key<4000 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d105c else 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad107d else if key<4098 then 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad1057 else if key<4100 then 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad1066 else 0x9d2508bd4849dcc6aca62086104e92845ea424ee63565310430834aca066 else if key<4111 then if key<4107 then if key<4104 then 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad106f else 0x9d2128bd0a49d8e6aca43086104e91849e9428ed63964314430834a5a066 else if key<4109 then 0x9d23283d2a41dae62cc42886104e91941e9520ed73166214430834a9906f else if key<4110 then 0x9d23093d2851dac72c862886104e90945e8524ec73565218430834a8b06f else 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad1074 else if key<4117 then if key<4112 then 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad1076 else if key<4115 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1078 else 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad1079 else if key<4118 then 0x9d2508bd4849dcc6aca620c4104e92845ea424ee63565310620834aca079 else if key<4119 then 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad107a else 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad107b else if key<4496 then if key<4126 then if key<4123 then if key<4122 then 0x9d2128bd0a49d8e6aca430c4104e91849e9428ed63964314620834a5a079 else 0x9d23283d2a41dae62cc428c4104e91941e9520ed73166214620834a9907a else if key<4124 then 0x9d23283d2a41dae62cc428c4104e91941e9520ed73166214620834a9907b else if key<4125 then 0x9d23093d2851dac72c8628c4104e90945e8524ec73565218620834a8b07a else 0x9d23093d2851dac72c8628c4104e90945e8524ec73565218620834a8b07b else if key<4484 then if key<4127 then 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad107c else if key<4481 then 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad107d else 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad1058 else if key<4488 then 0x9d2508bd4849dcc6aca62086104e92845ea424ee63565310430834aca067 else if key<4493 then 0x9d2128bd0a49d8e6aca43086104e91849e9428ed63964314430834a5a067 else 0x9d23093d2851dac72c862886104e90945e8524ec73565218430834a8b070 else if key<4737 then if key<4505 then if key<4501 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1079 else 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad107e else if key<4508 then 0x9d23283d2a41dae62cc428c4104e91941e9520ed73166214620834a9907e else if key<4509 then 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad107f else 0x9d25183d4941dcd62cc520c4104e928c1ea4a0ee6b166290620834ad1080 else if key<4747 then if key<4738 then 0x9d2508bd4849dcc6aca62086104e92845ea424ee63565310430834aca058 else if key<4744 then 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad1067 else 0x9d21193d0951d8d72c853086104e908c9e84a8ec6b964298430834a53067 else if key<4752 then 0x9d23283d2a41dae62cc42886104e91941e9520ed73166214430834a99070 else if key<4755 then 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca079 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d107e else if key<6279 then if key<5380 then if key<5017 then if key<4880 then if key<4763 then if key<4762 then 0x9d23093d2851dac72c8628c4104e90945e8524ec73565218620834a8b07e else 0x9d2508bd4849dcc6aca620c4104e92845ea424ee63565310620834aca07f else if key<4865 then 0x9d2508bd4849dcc6aca620c4104e92845ea424ee63565310620834aca080 else if key<4872 then 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad1059 else 0x9d2128bd0a49d8e6aca43086104e91849e9428ed63964314430834a5a068 else if key<4993 then if key<4889 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d107a else 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a07f else if key<5000 then 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad105a else if key<5008 then 0x9d2128bd0a49d8e6aca43086104e91849e9428ed63964314430834a5a069 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d107b else if key<5264 then if key<5250 then if key<5249 then 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a080 else 0x9d2128bd0a49d8e6aca43086104e91849e9428ed63964314430834a5a058 else if key<5252 then 0x9d23283d2a41dae62cc42886104e91941e9520ed73166214430834a99067 else if key<5255 then 0x9d23093d2851dac72c862886104e90945e8524ec73565218430834a8b067 else 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad1070 else if key<5270 then if key<5267 then 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a079 else if key<5269 then 0xa4e3283dae62d2a41cc42886105271941ed73169520e621443083589907e else 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b07e else if key<5271 then 0x9d2128bd0a49d8e6aca430c4104e91849e9428ed63964314620834a5a07f else if key<5377 then 0x9d2128bd0a49d8e6aca430c4104e91849e9428ed63964314620834a5a080 else 0x9d23283d2a41dae62cc42886104e91941e9520ed73166214430834a99059 else if key<5761 then if key<5520 then if key<5397 then if key<5392 then 0x9d2508bd4849dcc6aca62086104e92845ea424ee63565310430834aca068 else 0xa4e3283dae62d2a41cc42886105271941ed73169520e621443083589907a else if key<5505 then 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca07f else if key<5508 then 0x9d23283d2a41dae62cc42886104e91941e9520ed73166214430834a9905a else 0x9d2508bd4849dcc6aca62086104e92845ea424ee63565310430834aca069 else if key<5634 then if key<5525 then 0xa4e3283dae62d2a41cc42886105271941ed73169520e621443083589907b else if key<5633 then 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca080 else 0x9d23093d2851dac72c862886104e90945e8524ec73565218430834a8b059 else if key<5648 then 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad1068 else if key<5651 then 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b07a else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d107f else if key<5904 then if key<5776 then if key<5762 then 0x9d23093d2851dac72c862886104e90945e8524ec73565218430834a8b05a else 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad1069 else if key<5779 then 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b07b else if key<5889 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1080 else 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad105b else if key<6273 then if key<6017 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d107c else if key<6032 then 0x9d25183d4941dcd62cc52086104e928c1ea4a0ee6b166290430834ad105c else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d107d else if key<6274 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d105d else if key<6276 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d106a else 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca06a else if key<6913 then if key<6532 then if key<6287 then if key<6283 then if key<6280 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1071 else 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a06a else if key<6285 then 0xa4e3283dae62d2a41cc42886105271941ed73169520e6214430835899071 else if key<6286 then 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b071 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1075 else if key<6408 then if key<6401 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1077 else if key<6404 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d105e else 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca06b else if key<6413 then 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a06b else if key<6529 then 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b072 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d105f else if key<6664 then if key<6541 then if key<6536 then 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca06c else 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a06c else if key<6657 then 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b073 else if key<6658 then 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca05e else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d106b else if key<6786 then if key<6667 then 0xa4e1193d8d72d0951c8530861052708c9ec6b9684a8e429843083585306b else if key<6785 then 0xa4e3283dae62d2a41cc42886105271941ed73169520e6214430835899072 else 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca05f else if key<6792 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d106c else if key<6795 then 0xa4e1193d8d72d0951c8530861052708c9ec6b9684a8e429843083585306c else 0xa4e3283dae62d2a41cc42886105271941ed73169520e6214430835899073 else if key<7303 then if key<7170 then if key<7041 then if key<6920 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1060 else 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a06d else if key<7048 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1061 else if key<7169 then 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a06e else 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a05e else if key<7297 then if key<7172 then 0xa4e3283dae62d2a41cc42886105271941ed73169520e621443083589906b else if key<7175 then 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b06b else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1072 else if key<7298 then 0xa4e128bd8e6ad0a49ca43086105271849ed63969428e431443083585a05f else if key<7300 then 0xa4e3283dae62d2a41cc42886105271941ed73169520e621443083589906c else 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b06c else if key<7681 then if key<7428 then if key<7425 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1073 else 0xa4e3283dae62d2a41cc42886105271941ed73169520e6214430835899060 else if key<7553 then 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca06d else if key<7556 then 0xa4e3283dae62d2a41cc42886105271941ed73169520e6214430835899061 else 0xa4e508bdcc6ad4849ca62086105272845ee6356a424e53104308358ca06e else if key<7810 then if key<7682 then 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b060 else if key<7809 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d106d else 0xa4e3093dac72d2851c862886105270945ec73568524e521843083588b061 else if key<7937 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d106e else if key<8065 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1062 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1063

set_option maxHeartbeats 3000000 in
private def lookup4 (key : Nat) : Nat :=
  if key<2696 then if key<1054 then if key<514 then if key<257 then if key<166 then if key<150 then if key<136 then if key<132 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1081 else 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca081 else if key<142 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1082 else if key<144 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1083 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1084 else if key<156 then if key<154 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1085 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1086 else if key<158 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca086 else if key<160 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1087 else 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad1084 else if key<180 then if key<172 then if key<170 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad1085 else 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad1086 else if key<174 then 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca086 else if key<178 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad1087 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1088 else if key<186 then if key<182 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca088 else if key<184 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1089 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d108a else if key<188 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d108b else if key<190 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca08b else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d108c else if key<297 then if key<277 then if key<264 then if key<260 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1081 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d108d else if key<269 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d108e else if key<272 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d108f else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1090 else if key<285 then if key<281 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1091 else if key<284 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1092 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1093 else if key<288 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1094 else if key<293 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad1090 else 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad1091 else if key<309 then if key<301 then if key<300 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad1092 else 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad1093 else if key<305 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad1094 else if key<308 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1095 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1096 else if key<316 then if key<312 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1097 else if key<313 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1098 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1099 else if key<317 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d109a else if key<513 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d109b else 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca081 else if key<912 then if key<553 then if key<537 then if key<523 then if key<520 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d108d else 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca08e else if key<528 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca08f else if key<531 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca090 else 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca091 else if key<539 then if key<538 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca092 else 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca093 else if key<544 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca094 else if key<547 then 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca090 else 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca091 else if key<563 then if key<555 then if key<554 then 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca092 else 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca093 else if key<561 then 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca094 else if key<562 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca095 else 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca096 else if key<570 then if key<568 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca097 else if key<569 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca098 else 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca099 else if key<571 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca09a else if key<904 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca09b else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d109c else if key<1039 then if key<1028 then if key<952 then if key<928 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d109d else 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad109d else if key<1025 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d109e else if key<1026 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1082 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d108e else if key<1035 then if key<1031 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca08e else if key<1032 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d109c else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d109f else if key<1037 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10a0 else if key<1038 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0a0 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10a1 else if key<1047 then if key<1043 then if key<1040 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10a2 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10a3 else if key<1045 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10a4 else if key<1046 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0a4 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10a5 else if key<1051 then if key<1049 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10a6 else if key<1050 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10a7 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10a8 else if key<1052 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10a9 else if key<1053 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0a8 else 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0a9 else if key<1706 then if key<1080 then if key<1068 then if key<1062 then if key<1056 then if key<1055 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10aa else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10ab else if key<1059 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10a3 else if key<1061 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10a4 else 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca0a4 else if key<1065 then if key<1063 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10a5 else 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10a6 else if key<1066 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10a7 else if key<1067 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10a8 else 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10a9 else if key<1074 then if key<1070 then if key<1069 then 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca0a8 else 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca0a9 else if key<1071 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10aa else if key<1073 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10ab else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10ac else if key<1077 then if key<1075 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10ad else if key<1076 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10ae else 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0ad else if key<1078 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0ae else if key<1079 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10af else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10b0 else if key<1436 then if key<1085 then if key<1082 then if key<1081 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10b1 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10b2 else if key<1083 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10b3 else if key<1084 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10b4 else 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0b3 else if key<1412 then if key<1086 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0b4 else if key<1087 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10b5 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10b6 else if key<1416 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca08f else if key<1424 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10a0 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10b7 else if key<1468 then if key<1452 then if key<1440 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10b8 else 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10b7 else if key<1460 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10b8 else if key<1464 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10b9 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10ba else if key<1680 then if key<1666 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10bb else if key<1672 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d108f else 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0a0 else if key<1690 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0b7 else if key<1696 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0b8 else 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca0b7 else if key<2056 then if key<1841 then if key<1800 then if key<1720 then if key<1714 then 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca0b8 else 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0b9 else if key<1722 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0ba else if key<1793 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0bb else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1083 else if key<1817 then if key<1808 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10a1 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10bc else if key<1824 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10bd else if key<1833 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10bc else 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10bd else if key<1952 then if key<1849 then if key<1848 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10be else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10bf else if key<1928 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10c0 else if key<1936 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10a2 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10c1 else if key<2050 then if key<1976 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10c1 else if key<2049 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10c2 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1084 else if key<2052 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1090 else if key<2055 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca090 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d109d else if key<2090 then if key<2080 then if key<2061 then if key<2059 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10a3 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10b7 else if key<2062 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0b7 else if key<2063 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10bc else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10c1 else if key<2086 then if key<2083 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10c3 else if key<2085 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10c4 else 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0c4 else if key<2087 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10c5 else if key<2089 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10c6 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10c7 else if key<2095 then if key<2092 then if key<2091 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10c8 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10c9 else if key<2093 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0c8 else if key<2094 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0c9 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10ca else if key<2464 then if key<2436 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10cb else if key<2440 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca091 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10a4 else if key<2476 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10c4 else if key<2690 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10cc else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1091 else if key<5252 then if key<3754 then if key<3341 then if key<3204 then if key<2848 then if key<2730 then if key<2720 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0a4 else 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca0c4 else if key<2817 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0cc else if key<2824 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1085 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10a5 else if key<2952 then if key<2857 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10c5 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10cd else if key<2976 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10a6 else if key<3202 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10c6 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1092 else if key<3242 then if key<3214 then if key<3208 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca092 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10a7 else if key<3232 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10bd else if key<3238 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10c7 else 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10cd else if key<3329 then if key<3244 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10ce else if key<3246 then 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0ce else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10cf else if key<3332 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1086 else if key<3336 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca093 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10a8 else if key<3586 then if key<3373 then if key<3365 then if key<3360 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0b8 else 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10c8 else if key<3369 then 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca0cc else if key<3372 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10ce else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10d0 else if key<3488 then if key<3460 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10d1 else if key<3464 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca094 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10a9 else if key<3500 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10c9 else if key<3585 then 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca0d1 else 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca086 else if key<3625 then if key<3595 then if key<3592 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1093 else 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0a8 else if key<3616 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10b8 else if key<3619 then 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca0c8 else 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10cc else if key<3714 then if key<3626 then 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca0ce else if key<3627 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10d0 else 0xa4e508bdcc6ad2a418e520c4105272845ee63569520c72906208358ca0d1 else if key<3720 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1094 else if key<3744 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0a9 else 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca0c9 else if key<4121 then if key<4103 then if key<3976 then if key<3848 then if key<3841 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10d1 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1087 else if key<3872 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10aa else if key<3881 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10ca else 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10cf else if key<4097 then if key<4000 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10ab else 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10cb else if key<4098 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad1084 else if key<4100 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad1090 else 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca090 else if key<4111 then if key<4107 then if key<4104 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad109d else 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10a3 else if key<4109 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10b7 else if key<4110 then 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca0b7 else 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10bc else if key<4117 then if key<4112 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10c1 else if key<4115 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10c3 else 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10c4 else if key<4118 then 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca0c4 else if key<4119 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10c5 else 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10c6 else if key<4738 then if key<4126 then if key<4123 then if key<4122 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10c7 else 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10c8 else if key<4124 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10c9 else if key<4125 then 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca0c8 else 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca0c9 else if key<4488 then if key<4127 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10ca else if key<4484 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10cb else 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca091 else if key<4496 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10a4 else if key<4508 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10c4 else 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10cc else if key<4872 then if key<4752 then if key<4744 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad1091 else 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca0a4 else if key<4762 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0c4 else if key<4865 then 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca0cc else 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad1085 else if key<5000 then if key<4880 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10a5 else if key<4889 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10c5 else 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10cd else if key<5008 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10a6 else if key<5250 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10c6 else 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad1092 else if key<6286 then if key<5633 then if key<5384 then if key<5274 then if key<5262 then if key<5256 then 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca092 else 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10a7 else if key<5264 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10bd else if key<5270 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10c7 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10cd else if key<5278 then if key<5276 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10ce else 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca0ce else if key<5377 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10cf else if key<5380 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad1086 else 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca093 else if key<5404 then if key<5392 then if key<5389 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10a8 else 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca0b8 else if key<5397 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10c8 else if key<5401 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0cc else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10ce else if key<5512 then if key<5405 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10d0 else if key<5508 then 0x9d25183dca4a1ac59cc520c4104e928c1ee5250d62ce6290620834ad10d1 else 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca094 else if key<5520 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10a9 else if key<5532 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10c9 else 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0d1 else if key<5776 then if key<5651 then if key<5640 then if key<5634 then 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca086 else 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad1093 else if key<5643 then 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca0a8 else if key<5648 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10b8 else 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0c8 else if key<5659 then if key<5657 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10cc else if key<5658 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0ce else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10d0 else if key<5762 then 0x9d2508bdc95218d598e520c4104e92845ee4a90c6acc7290620834aca0d1 else if key<5768 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad1094 else 0x9d2508bdc95218d598e52086104e92845ee4a90c6acc7290430834aca0a9 else if key<5913 then if key<5889 then if key<5786 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0c9 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10d1 else if key<5896 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad1087 else if key<5904 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10aa else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10ca else if key<6274 then if key<6024 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10cf else if key<6032 then 0x9d25183dca4a1ac59cc52086104e928c1ee5250d62ce6290430834ad10ab else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10cb else if key<6276 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1095 else if key<6280 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca095 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10ac else if key<7181 then if key<6786 then if key<6532 then if key<6404 then if key<6401 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10be else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1088 else if key<6408 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca096 else if key<6413 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10ad else 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0b9 else if key<6658 then if key<6536 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca097 else if key<6657 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10ae else 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca088 else if key<6664 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1096 else if key<6667 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0ad else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10b9 else if key<7169 then if key<6913 then if key<6792 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1097 else 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0ae else if key<6920 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1089 else if key<7048 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10af else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10b0 else if key<7175 then if key<7170 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d108a else if key<7172 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1098 else 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca098 else if key<7176 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d109e else if key<7179 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10b1 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10ba else if key<7556 then if key<7304 then if key<7183 then if key<7182 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0ba else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10bf else if key<7298 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10c2 else if key<7300 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1099 else 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca099 else if key<7428 then if key<7310 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10b2 else if key<7425 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10c0 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d108b else if key<7432 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca09a else if key<7437 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10b3 else 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0bb else if key<7691 then if key<7681 then if key<7560 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca09b else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10b4 else if key<7682 then 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca08b else if key<7688 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d109a else 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0b3 else if key<7937 then if key<7810 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10bb else if key<7816 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d109b else 0xa4e508bdcc6ad2a418e52086105272845ee63569520c72904308358ca0b4 else if key<7944 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d108c else if key<8072 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10b5 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10b6

set_option maxHeartbeats 3000000 in
private def lookup5 (key : Nat) : Nat :=
  if key<4880 then if key<1666 then if key<544 then if key<272 then if key<210 then if key<174 then if key<154 then if key<142 then if key<132 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10d2 else if key<136 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0d2 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10d3 else if key<144 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10d4 else if key<150 then 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110d3 else 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110d4 else if key<160 then if key<156 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10d5 else if key<158 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0d5 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10d6 else if key<170 then if key<166 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510d3 else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510d4 else if key<172 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10d7 else 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0d7 else if key<188 then if key<182 then if key<178 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10d8 else if key<180 then 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110d7 else 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a0d7 else if key<184 then 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110d8 else if key<186 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10d9 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10da else if key<198 then if key<190 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0da else if key<192 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10db else 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510d3 else if key<204 then if key<202 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510d4 else 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10d7 else if key<206 then 0x7b98d5d2719412a418e520c4103dcc6ae938ca09520c729062082e8ca0d7 else 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10d8 else if key<238 then if key<222 then if key<216 then if key<212 then 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e7110d7 else if key<214 then 0x73d8d5ce91940c72a54820c41039ec6ae748ca063952a41062082e70a0d7 else 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e7110d8 else if key<218 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10d9 else if key<220 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10da else 0x7b98d5d2719412a418e520c4103dcc6ae938ca09520c729062082e8ca0da else if key<230 then if key<226 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10db else if key<228 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510d5 else 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a0d5 else if key<234 then if key<232 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510d6 else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510d9 else if key<236 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510da else 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a0da else if key<250 then if key<244 then if key<240 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510db else if key<242 then 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910d9 else 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910da else if key<246 then 0x7d12a43a663958d5c65020c4104dc63968f4a9119418d590620823b8a0da else if key<248 then 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910db else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10dc else if key<257 then if key<252 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10dd else if key<254 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0dd else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10de else if key<264 then if key<260 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10d2 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10df else if key<269 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10e0 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10e1 else if key<345 then if key<312 then if key<293 then if key<284 then if key<277 then 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110e0 else if key<281 then 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110e1 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10e2 else if key<285 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10e3 else if key<288 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10e4 else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510e0 else if key<301 then if key<297 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510e1 else if key<300 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10e5 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10e6 else if key<308 then if key<305 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10e7 else 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110e5 else if key<309 then 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110e6 else 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110e7 else if key<329 then if key<317 then if key<313 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10e8 else if key<316 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10e9 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10ea else if key<320 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10eb else if key<325 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510e0 else 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510e1 else if key<337 then if key<332 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10e5 else if key<333 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10e6 else 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10e7 else if key<341 then if key<340 then 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e7110e5 else 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e7110e6 else if key<344 then 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e7110e7 else 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10e8 else if key<373 then if key<360 then if key<353 then if key<348 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10e9 else if key<349 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10ea else 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10eb else if key<356 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510e2 else if key<357 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510e3 else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510e4 else if key<365 then if key<361 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510e8 else if key<364 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510e9 else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510ea else if key<369 then if key<368 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510eb else 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910e8 else if key<372 then 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910e9 else 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910ea else if key<520 then if key<380 then if key<376 then 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910eb else if key<377 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10ec else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10ed else if key<513 then if key<381 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10ee else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10ef else if key<514 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0d2 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10df else if key<531 then if key<523 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0e0 else if key<528 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0e1 else 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a0e0 else if key<538 then if key<537 then 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a0e1 else 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0e2 else if key<539 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0e3 else 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0e4 else if key<1040 then if key<611 then if key<579 then if key<562 then if key<554 then if key<547 then 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a0e0 else if key<553 then 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a0e1 else 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0e5 else if key<555 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0e6 else if key<561 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0e7 else 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a0e5 else if key<569 then if key<563 then 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a0e6 else if key<568 then 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a0e7 else 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0e8 else if key<571 then if key<570 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0e9 else 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0ea else if key<576 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0eb else 0x9b8c72d1e952232831ab20c4103e89521d331cac6ae3281062081cd4a0e0 else if key<595 then if key<587 then if key<585 then 0x9b8c72d1e952232831ab20c4103e89521d331cac6ae3281062081cd4a0e1 else if key<586 then 0x7b98d5d2719412a418e520c4103dcc6ae938ca09520c729062082e8ca0e5 else 0x7b98d5d2719412a418e520c4103dcc6ae938ca09520c729062082e8ca0e6 else if key<593 then 0x7b98d5d2719412a418e520c4103dcc6ae938ca09520c729062082e8ca0e7 else if key<594 then 0x73d8d5ce91940c72a54820c41039ec6ae748ca063952a41062082e70a0e5 else 0x73d8d5ce91940c72a54820c41039ec6ae748ca063952a41062082e70a0e6 else if key<602 then if key<600 then 0x73d8d5ce91940c72a54820c41039ec6ae748ca063952a41062082e70a0e7 else if key<601 then 0x7b98d5d2719412a418e520c4103dcc6ae938ca09520c729062082e8ca0e8 else 0x7b98d5d2719412a418e520c4103dcc6ae938ca09520c729062082e8ca0e9 else if key<609 then if key<603 then 0x7b98d5d2719412a418e520c4103dcc6ae938ca09520c729062082e8ca0ea else 0x7b98d5d2719412a418e520c4103dcc6ae938ca09520c729062082e8ca0eb else if key<610 then 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a0e2 else 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a0e3 else if key<904 then if key<625 then if key<618 then if key<616 then 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a0e4 else if key<617 then 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a0e8 else 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a0e9 else if key<619 then 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a0ea else if key<624 then 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a0eb else 0x7d12a43a663958d5c65020c4104dc63968f4a9119418d590620823b8a0e8 else if key<632 then if key<626 then 0x7d12a43a663958d5c65020c4104dc63968f4a9119418d590620823b8a0e9 else if key<627 then 0x7d12a43a663958d5c65020c4104dc63968f4a9119418d590620823b8a0ea else 0x7d12a43a663958d5c65020c4104dc63968f4a9119418d590620823b8a0eb else if key<634 then if key<633 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0ec else 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0ed else if key<635 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0ee else 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0ef else if key<1000 then if key<952 then if key<912 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10f0 else if key<928 then 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110f0 else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510f0 else if key<960 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10f1 else if key<984 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510f0 else 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10f1 else if key<1025 then if key<1008 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510f1 else if key<1016 then 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910f1 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10f2 else if key<1028 then if key<1026 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10d3 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10e0 else if key<1031 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0e0 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10f0 else if key<1109 then if key<1076 then if key<1059 then if key<1046 then if key<1043 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10f3 else if key<1045 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10f4 else 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0f4 else if key<1047 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10f5 else if key<1056 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10f6 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10f7 else if key<1063 then if key<1061 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10f8 else if key<1062 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0f8 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10f9 else if key<1074 then if key<1073 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10fa else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10fb else if key<1075 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10fc else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10fd else if key<1093 then if key<1079 then if key<1077 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0fc else if key<1078 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca0fd else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10fe else if key<1088 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d10ff else if key<1091 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10f7 else 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10f8 else if key<1105 then if key<1094 then 0x7b98d5d2719412a418e520c4103dcc6ae938ca09520c729062082e8ca0f8 else if key<1095 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10f9 else 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10fa else if key<1107 then if key<1106 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10fb else 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10fc else if key<1108 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10fd else 0x7b98d5d2719412a418e520c4103dcc6ae938ca09520c729062082e8ca0fc else if key<1139 then if key<1124 then if key<1121 then if key<1110 then 0x7b98d5d2719412a418e520c4103dcc6ae938ca09520c729062082e8ca0fd else if key<1111 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10fe else 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d10ff else if key<1122 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1100 else if key<1123 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1101 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1102 else if key<1127 then if key<1125 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca101 else if key<1126 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca102 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1103 else if key<1137 then if key<1136 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1104 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1105 else if key<1138 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1106 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1107 else if key<1440 then if key<1142 then if key<1140 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1108 else if key<1141 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca107 else 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca108 else if key<1412 then if key<1143 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1109 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d110a else if key<1424 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0e1 else 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110f4 else if key<1492 then if key<1460 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510f8 else if key<1472 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d110b else 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510f8 else if key<1520 then if key<1508 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d110b else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d110c else if key<1524 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d110d else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d110e else if key<3264 then if key<2125 then if key<2056 then if key<1856 then if key<1762 then if key<1714 then if key<1680 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10e1 else if key<1696 then 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a0f4 else 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a0f8 else if key<1728 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca10b else if key<1746 then 0x9b8c72d1e952232831ab2086103e89521d331cac6ae3281043081cd4a0f8 else 0x7b98d5d2719412a418e520c4103dcc6ae938ca09520c729062082e8ca10b else if key<1793 then if key<1776 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca10c else if key<1778 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca10d else 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca10e else if key<1824 then if key<1808 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10d4 else 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110f5 else if key<1841 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510f9 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d110f else if key<1952 then if key<1904 then if key<1873 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510f9 else if key<1889 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d110f else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1110 else if key<1905 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1111 else if key<1936 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1112 else 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110f6 else if key<2049 then if key<1984 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510fa else if key<2032 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510fa else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1113 else if key<2052 then if key<2050 then 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110d3 else 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110e0 else if key<2055 then 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a0e0 else 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110f0 else if key<2092 then if key<2083 then if key<2062 then if key<2059 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10f3 else if key<2061 then 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110f4 else 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a0f4 else if key<2063 then 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110f5 else if key<2080 then 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110f6 else 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110f7 else if key<2087 then if key<2085 then 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110f8 else if key<2086 then 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a0f8 else 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110f9 else if key<2090 then if key<2089 then 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110fa else 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110fb else if key<2091 then 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110fc else 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110fd else if key<2117 then if key<2095 then if key<2093 then 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a0fc else if key<2094 then 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a0fd else 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110fe else if key<2112 then 0x9d251839ed62ce62a92820c4104e928c1cf6b167315494106208357110ff else if key<2115 then 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e7110f7 else 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e7110f8 else if key<2121 then if key<2118 then 0x73d8d5ce91940c72a54820c41039ec6ae748ca063952a41062082e70a0f8 else if key<2119 then 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e7110f9 else 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e7110fa else if key<2123 then if key<2122 then 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e7110fb else 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e7110fc else if key<2124 then 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e7110fd else 0x73d8d5ce91940c72a54820c41039ec6ae748ca063952a41062082e70a0fc else if key<2540 then if key<2155 then if key<2148 then if key<2145 then if key<2126 then 0x73d8d5ce91940c72a54820c41039ec6ae748ca063952a41062082e70a0fd else if key<2127 then 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e7110fe else 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e7110ff else if key<2146 then 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711100 else if key<2147 then 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711101 else 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711102 else if key<2151 then if key<2149 then 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a101 else if key<2150 then 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a102 else 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711103 else if key<2153 then if key<2152 then 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711104 else 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711105 else if key<2154 then 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711106 else 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711107 else if key<2440 then if key<2158 then if key<2156 then 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711108 else if key<2157 then 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a107 else 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a108 else if key<2159 then 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711109 else if key<2436 then 0x9d251839ed62ce62a92820c4104e928c1cf6b1673154941062083571110a else 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a0e1 else if key<2496 then if key<2464 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10f4 else if key<2476 then 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910f8 else 0x9d251839ed62ce62a92820c4104e928c1cf6b1673154941062083571110b else if key<2532 then if key<2508 then 0x74ce62be8a4a1ac5ca302086103a67315f45250d62e5181043081cb910f8 else 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e71110b else if key<2536 then 0x9d251839ed62ce62a92820c4104e928c1cf6b1673154941062083571110c else 0x9d251839ed62ce62a92820c4104e928c1cf6b1673154941062083571110d else if key<2857 then if key<2762 then if key<2720 then if key<2690 then 0x9d251839ed62ce62a92820c4104e928c1cf6b1673154941062083571110e else if key<2696 then 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110e1 else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0f4 else if key<2730 then 0x7d12a43a663958d5c6502086104dc63968f4a9119418d590430823b8a0f8 else if key<2752 then 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a10b else 0x74cc72be895218d5c6502086103a66395f44a90c6ae3281043081cb8a0f8 else if key<2794 then if key<2786 then 0x73d8d5ce91940c72a54820c41039ec6ae748ca063952a41062082e70a10b else if key<2792 then 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a10c else 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a10d else if key<2824 then if key<2817 then 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a10e else 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110d4 else if key<2848 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10f5 else 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910f9 else if key<2976 then if key<2913 then if key<2880 then 0x9d251839ed62ce62a92820c4104e928c1cf6b1673154941062083571110f else if key<2889 then 0x74ce62be8a4a1ac5ca302086103a67315f45250d62e5181043081cb910f9 else 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e71110f else if key<2921 then if key<2920 then 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711110 else 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711111 else if key<2952 then 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711112 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10f6 else if key<3202 then if key<3008 then 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910fa else if key<3048 then 0x74ce62be8a4a1ac5ca302086103a67315f45250d62e5181043081cb910fa else 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711113 else if key<3232 then if key<3204 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10e2 else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0e2 else if key<3238 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51100 else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51110 else if key<4122 then if key<3683 then if key<3429 then if key<3332 then if key<3300 then if key<3270 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd51100 else if key<3298 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd51110 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1114 else if key<3302 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca114 else if key<3329 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1115 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10d5 else if key<3392 then if key<3360 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0e3 else if key<3365 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51101 else 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a10c else if key<3425 then if key<3397 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd51101 else 0x9b8c72d1e952232831ab2086103e89521d331cac6ae3281043081cd4a10c else if key<3428 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51114 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1116 else if key<3586 then if key<3520 then if key<3460 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1117 else if key<3488 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0e4 else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51102 else if key<3556 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd51102 else if key<3585 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a117 else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0d5 else if key<3648 then if key<3616 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10e3 else if key<3619 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a101 else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d5110c else if key<3681 then if key<3651 then 0x9b8c72d1e952232831ab2086103e89521d331cac6ae3281043081cd4a101 else 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd5110c else if key<3682 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a114 else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51116 else if key<4100 then if key<3872 then if key<3776 then if key<3714 then 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca117 else if key<3744 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10e4 else 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a102 else if key<3810 then 0x9b8c72d1e952232831ab2086103e89521d331cac6ae3281043081cd4a102 else if key<3841 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51117 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10d6 else if key<4000 then if key<3904 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51103 else if key<3937 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd51103 else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51115 else if key<4097 then if key<4032 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51104 else 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd51104 else if key<4098 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510d3 else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510e0 else if key<4111 then if key<4107 then if key<4103 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a0e0 else if key<4104 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510f0 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10f7 else if key<4109 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510f8 else if key<4110 then 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a0f8 else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510f9 else if key<4117 then if key<4112 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510fa else if key<4115 then 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110f7 else 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910f8 else if key<4119 then if key<4118 then 0x7d12a43a663958d5c65020c4104dc63968f4a9119418d590620823b8a0f8 else 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910f9 else if key<4121 then 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910fa else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51100 else if key<4185 then if key<4171 then if key<4160 then if key<4125 then if key<4123 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51101 else if key<4124 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51102 else 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a101 else if key<4126 then 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a102 else if key<4127 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51103 else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51104 else if key<4166 then if key<4163 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510f3 else if key<4165 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510f4 else 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a0f4 else if key<4169 then if key<4167 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510f5 else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510f6 else if key<4170 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510fb else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510fc else if key<4178 then if key<4174 then if key<4172 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510fd else if key<4173 then 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a0fc else 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a0fd else if key<4175 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510fe else if key<4177 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d510ff else 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910fb else if key<4181 then if key<4179 then 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910fc else if key<4180 then 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910fd else 0x7d12a43a663958d5c65020c4104dc63968f4a9119418d590620823b8a0fc else if key<4183 then if key<4182 then 0x7d12a43a663958d5c65020c4104dc63968f4a9119418d590620823b8a0fd else 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910fe else if key<4184 then 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b910ff else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51105 else if key<4564 then if key<4191 then if key<4188 then if key<4186 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51106 else if key<4187 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51107 else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51108 else if key<4189 then 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a107 else if key<4190 then 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a108 else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51109 else if key<4496 then if key<4484 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d5110a else if key<4488 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a0e1 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10f8 else if key<4544 then if key<4508 then 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110f8 else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d5110c else if key<4556 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510f4 else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d5110b else if key<4800 then if key<4738 then if key<4568 then 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b9110b else if key<4572 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d5110d else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d5110e else if key<4752 then if key<4744 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510e1 else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0f8 else if key<4762 then 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a0f8 else 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a10c else if key<4824 then if key<4810 then 0x9b8c72d1e952232831ab2086103e89521d331cac6ae3281043081cd4a0f4 else if key<4818 then 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a10b else 0x7d12a43a663958d5c65020c4104dc63968f4a9119418d590620823b8a10b else if key<4865 then if key<4826 then 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a10d else 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a10e else if key<4872 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510d4 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10f9 else if key<9476 then if key<7366 then if key<6274 then if key<5457 then if key<5264 then if key<4953 then if key<4937 then if key<4889 then 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110f9 else if key<4928 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51110 else 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510f5 else if key<4945 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d5110f else if key<4952 then 0x7d14943a67315ac5ca3020c4104dc73168f525128c1ac590620823b9110f else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51111 else if key<5056 then if key<5000 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51112 else if key<5008 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10fa else 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110fa else if key<5250 then if key<5080 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510f6 else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51113 else if key<5252 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10e5 else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0e5 else if key<5334 then if key<5318 then if key<5270 then 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110fb else if key<5312 then 0x9d251839ed62ce62a9282086104e928c1cf6b1673154941043083571110f else 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510fb else if key<5330 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd5110f else if key<5332 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1118 else 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca118 else if key<5392 then if key<5377 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1119 else if key<5380 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10d7 else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0e6 else if key<5440 then if key<5397 then 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110fc else 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a10b else if key<5445 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510fc else 0x9b8c72d1e952232831ab2086103e89521d331cac6ae3281043081cd4a10b else if key<5713 then if key<5588 then if key<5508 then if key<5460 then 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e711118 else if key<5461 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d111a else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d111b else if key<5520 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0e7 else if key<5568 then 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110fd else 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510fd else if key<5648 then if key<5633 then 0x73d8d5ce91940c72a54820861039ec6ae748ca063952a41043082e70a11b else if key<5634 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0d7 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10e6 else if key<5696 then if key<5651 then 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a0fc else 0x9d251839ed62ce62a9282086104e928c1cf6b1673154941043083571110b else if key<5699 then 0x9b8c72d1e952232831ab2086103e89521d331cac6ae3281043081cd4a0fc else 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd5110b else if key<5842 then if key<5762 then if key<5714 then 0x73d8d5ce91940c72a54820861039ec6ae748ca063952a41043082e70a118 else if key<5715 then 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e71111a else 0xa4e3283dcc6ad2a418e520c4105271941ee63569520c72906208358ca11b else if key<5776 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10e7 else if key<5824 then 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a0fd else 0x9b8c72d1e952232831ab2086103e89521d331cac6ae3281043081cd4a0fd else if key<5952 then if key<5889 then 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e71111b else if key<5904 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10d8 else 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110fe else if key<6032 then if key<5969 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510fe else 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e711119 else if key<6080 then 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110ff else 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510ff else if key<6720 then if key<6464 then if key<6346 then if key<6286 then if key<6276 then 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110e5 else if key<6280 then 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a0e5 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10fb else if key<6336 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d110f else if key<6342 then 0x74ce62be8a4a1ac5ca302086103a67315f45250d62e5181043081cb910fb else 0x74ce62be8a4a1ac5ca302086103a67315f45250d62e5181043081cb9110f else if key<6401 then if key<6348 then 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711118 else if key<6350 then 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a118 else 0x9d251839ed62ce62a92820c4104e928c1cf6b16731549410620835711119 else if key<6408 then if key<6404 then 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110d7 else 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a0e6 else if key<6413 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10fc else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca10b else if key<6536 then if key<6476 then if key<6469 then 0x74ce62be8a4a1ac5ca302086103a67315f45250d62e5181043081cb910fc else if key<6473 then 0x74cc72be895218d5c6502086103a66395f44a90c6ae3281043081cb8a10b else 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d1118 else if key<6477 then 0x9d251839ed62ce62a92820c4104e928c1cf6b1673154941062083571111a else if key<6532 then 0x9d251839ed62ce62a92820c4104e928c1cf6b1673154941062083571111b else 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a0e7 else if key<6657 then if key<6592 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10fd else if key<6604 then 0x74ce62be8a4a1ac5ca302086103a67315f45250d62e5181043081cb910fd else 0x7b98d5d2719412a418e52086103dcc6ae938ca09520c729043082e8ca11b else if key<6664 then if key<6658 then 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a0d7 else 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110e6 else if key<6667 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0fc else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d110b else if key<7048 then if key<6792 then if key<6730 then if key<6723 then 0x74cc72be895218d5c6502086103a66395f44a90c6ae3281043081cb8a0fc else if key<6729 then 0x74ce62be8a4a1ac5ca302086103a67315f45250d62e5181043081cb9110b else 0x7b98d5d2719412a418e52086103dcc6ae938ca09520c729043082e8ca118 else if key<6731 then 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d111a else if key<6786 then 0x9d232839ec6acc72a54820c4104e91941cf635663952a41062083570a11b else 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110e7 else if key<6913 then if key<6848 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0fd else if key<6858 then 0x74cc72be895218d5c6502086103a66395f44a90c6ae3281043081cb8a0fd else 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d111b else if key<6976 then if key<6920 then 0x9d251839ed62ce62a9282086104e928c1cf6b167315494104308357110d8 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10fe else if key<6985 then 0x74ce62be8a4a1ac5ca302086103a67315f45250d62e5181043081cb910fe else 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d1119 else if key<7235 then if key<7170 then if key<7104 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10ff else if key<7169 then 0x74ce62be8a4a1ac5ca302086103a67315f45250d62e5181043081cb910ff else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10d9 else if key<7175 then if key<7172 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10e8 else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0e8 else if key<7232 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10f1 else 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd51105 else if key<7239 then if key<7237 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd5110d else if key<7238 then 0x9b8c72d1e952232831ab2086103e89521d331cac6ae3281043081cd4a10d else 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd51111 else if key<7300 then if key<7298 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd51113 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10e9 else if key<7360 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0e9 else 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd51106 else if key<8244 then if key<8211 then if key<7937 then if key<7616 then if key<7488 then if key<7425 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd51112 else if key<7428 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10da else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0ea else if key<7493 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd51107 else if key<7556 then 0x9b8c72d1e952232831ab2086103e89521d331cac6ae3281043081cd4a10e else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0eb else if key<7744 then if key<7681 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd51108 else if key<7682 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0da else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10ea else if key<7810 then if key<7747 then 0x9b8c72d1e952232831ab2086103e89521d331cac6ae3281043081cd4a107 else 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd5110e else if key<7872 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10eb else 0x9b8c72d1e952232831ab2086103e89521d331cac6ae3281043081cd4a108 else if key<8199 then if key<8193 then if key<8000 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10db else if key<8128 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd51109 else 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd5110a else if key<8194 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510d3 else if key<8196 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510e0 else 0x9b8c72d1e952232831ab2086103e89521d331cac6ae3281043081cd4a0e0 else if key<8205 then if key<8200 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510f0 else if key<8203 then 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10f7 else 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510f8 else if key<8207 then if key<8206 then 0x9b8c72d1e952232831ab20c4103e89521d331cac6ae3281062081cd4a0f8 else 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510f9 else if key<8208 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510fa else 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e7110f7 else if key<8229 then if key<8219 then if key<8215 then if key<8213 then 0x74ce62be8a4a1ac5ca3020c4103a67315f45250d62e5181062081cb910f8 else if key<8214 then 0x74cc72be895218d5c65020c4103a66395f44a90c6ae3281062081cb8a0f8 else 0x74ce62be8a4a1ac5ca3020c4103a67315f45250d62e5181062081cb910f9 else if key<8217 then 0x74ce62be8a4a1ac5ca3020c4103a67315f45250d62e5181062081cb910fa else if key<8218 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd51100 else 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd51101 else if key<8222 then if key<8220 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd51102 else if key<8221 then 0x9b8c72d1e952232831ab20c4103e89521d331cac6ae3281062081cd4a101 else 0x9b8c72d1e952232831ab20c4103e89521d331cac6ae3281062081cd4a102 else if key<8224 then if key<8223 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd51103 else 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd51104 else if key<8227 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510f3 else 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510f4 else if key<8236 then if key<8233 then if key<8230 then 0x9b8c72d1e952232831ab20c4103e89521d331cac6ae3281062081cd4a0f4 else if key<8231 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510f5 else 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510f6 else if key<8234 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510fb else if key<8235 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510fc else 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510fd else if key<8239 then if key<8237 then 0x9b8c72d1e952232831ab20c4103e89521d331cac6ae3281062081cd4a0fc else if key<8238 then 0x9b8c72d1e952232831ab20c4103e89521d331cac6ae3281062081cd4a0fd else 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510fe else if key<8242 then if key<8241 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd510ff else 0x74ce62be8a4a1ac5ca3020c4103a67315f45250d62e5181062081cb910fb else if key<8243 then 0x74ce62be8a4a1ac5ca3020c4103a67315f45250d62e5181062081cb910fc else 0x74ce62be8a4a1ac5ca3020c4103a67315f45250d62e5181062081cb910fd else if key<8874 then if key<8584 then if key<8250 then if key<8247 then if key<8245 then 0x74cc72be895218d5c65020c4103a66395f44a90c6ae3281062081cb8a0fc else if key<8246 then 0x74cc72be895218d5c65020c4103a66395f44a90c6ae3281062081cb8a0fd else 0x74ce62be8a4a1ac5ca3020c4103a67315f45250d62e5181062081cb910fe else if key<8248 then 0x74ce62be8a4a1ac5ca3020c4103a67315f45250d62e5181062081cb910ff else if key<8249 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd51105 else 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd51106 else if key<8253 then if key<8251 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd51107 else if key<8252 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd51108 else 0x9b8c72d1e952232831ab20c4103e89521d331cac6ae3281062081cd4a107 else if key<8255 then if key<8254 then 0x9b8c72d1e952232831ab20c4103e89521d331cac6ae3281062081cd4a108 else 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd51109 else if key<8580 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd5110a else 0x9b8c72d1e952232831ab2086103e89521d331cac6ae3281043081cd4a0e1 else if key<8632 then if key<8608 then if key<8592 then 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10f8 else if key<8604 then 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e7110f8 else 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd5110c else if key<8620 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510f4 else if key<8628 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd5110b else 0x74ce62be8a4a1ac5ca3020c4103a67315f45250d62e5181062081cb9110b else if key<8840 then if key<8636 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd5110d else if key<8834 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd5110e else 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510e1 else if key<8858 then if key<8848 then 0x7b98d5d2719412a418e52086103dcc6ae938ca09520c729043082e8ca0f8 else 0x73d8d5ce91940c72a54820861039ec6ae748ca063952a41043082e70a0f8 else if key<8864 then 0x9b8c72d1e952232831ab20c4103e89521d331cac6ae3281062081cd4a10c else 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a0f4 else if key<9096 then if key<8976 then if key<8890 then if key<8882 then 0x9b8c72d1e952232831ab20c4103e89521d331cac6ae3281062081cd4a10b else if key<8888 then 0x74cc72be895218d5c65020c4103a66395f44a90c6ae3281062081cb8a10b else 0x9b8c72d1e952232831ab20c4103e89521d331cac6ae3281062081cd4a10d else if key<8961 then 0x9b8c72d1e952232831ab20c4103e89521d331cac6ae3281062081cd4a10e else if key<8968 then 0x9b8e62d1ea4a2518358b2086103e8a4a1d3398ad62e5181043081cd510d4 else 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10f9 else if key<9001 then if key<8985 then 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e7110f9 else if key<8992 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd51110 else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510f5 else if key<9016 then if key<9009 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd5110f else 0x74ce62be8a4a1ac5ca3020c4103a67315f45250d62e5181062081cb9110f else if key<9017 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd51111 else 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd51112 else if key<9366 then if key<9144 then if key<9104 then 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10fa else if key<9120 then 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e7110fa else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510f6 else if key<9348 then if key<9346 then 0x9b8e62d1ea4a2518358b20c4103e8a4a1d3398ad62e5181062081cd51113 else 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10e5 else if key<9360 then 0x7b98d5d2719412a418e52086103dcc6ae938ca09520c729043082e8ca0e5 else 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e7110fb else if key<9394 then if key<9376 then 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e71110f else if key<9382 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510fb else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d5110f else if key<9398 then if key<9396 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d1118 else 0x7b98d5d2719412a418e520c4103dcc6ae938ca09520c729062082e8ca118 else if key<9473 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d1119 else 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10d7 else if key<12438 then if key<10668 then if key<10000 then if key<9730 then if key<9524 then if key<9504 then if key<9488 then 0x7b98d5d2719412a418e52086103dcc6ae938ca09520c729043082e8ca0e6 else if key<9493 then 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e7110fc else 0x73d8d5ce91940c72a54820861039ec6ae748ca063952a41043082e70a10b else if key<9509 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510fc else if key<9521 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a10b else 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711118 else if key<9616 then if key<9525 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d111a else if key<9604 then 0x7b9ac5d2728c14941cc520c4103dcd62e939460a4a0e629062082e8d111b else 0x7b98d5d2719412a418e52086103dcc6ae938ca09520c729043082e8ca0e7 else if key<9652 then if key<9632 then 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e7110fd else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510fd else if key<9729 then 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a11b else 0x7b98d5d2719412a418e52086103dcc6ae938ca09520c729043082e8ca0d7 else if key<9778 then if key<9760 then if key<9744 then 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10e6 else if key<9747 then 0x73d8d5ce91940c72a54820861039ec6ae748ca063952a41043082e70a0fc else 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e71110b else if key<9763 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a0fc else if key<9777 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d5110b else 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a118 else if key<9872 then if key<9779 then 0x9d251839ed62ce62a9282086104e928c1cf6b1673154941043083571111a else if key<9858 then 0x7b98d5d2719412a418e520c4103dcc6ae938ca09520c729062082e8ca11b else 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10e7 else if key<9906 then if key<9888 then 0x73d8d5ce91940c72a54820861039ec6ae748ca063952a41043082e70a0fd else 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a0fd else if key<9985 then 0x9d251839ed62ce62a9282086104e928c1cf6b1673154941043083571111b else 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10d8 else if key<10414 then if key<10372 then if key<10128 then if key<10016 then 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e7110fe else if key<10033 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510fe else 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711119 else if key<10144 then 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e7110ff else if key<10370 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510ff else 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e7110e5 else if key<10400 then if key<10376 then 0x73d8d5ce91940c72a54820861039ec6ae748ca063952a41043082e70a0e5 else if key<10382 then 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10fb else 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d110f else if key<10410 then if key<10406 then 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910fb else 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b9110f else if key<10412 then 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e711118 else 0x73d8d5ce91940c72a54820c41039ec6ae748ca063952a41062082e70a118 else if key<10533 then if key<10504 then if key<10497 then 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e711119 else if key<10500 then 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e7110d7 else 0x73d8d5ce91940c72a54820861039ec6ae748ca063952a41043082e70a0e6 else if key<10509 then 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10fc else if key<10528 then 0x7b98d5d2719412a418e52086103dcc6ae938ca09520c729043082e8ca10b else 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910fc else if key<10541 then if key<10537 then 0x7d12a43a663958d5c6502086104dc63968f4a9119418d590430823b8a10b else if key<10540 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1118 else 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e71111a else if key<10632 then if key<10628 then 0x73dac5ce928c0e62a92820c41039ed62e74946073154941062082e71111b else 0x73d8d5ce91940c72a54820861039ec6ae748ca063952a41043082e70a0e7 else if key<10656 then 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10fd else 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910fd else if key<11301 then if key<10922 then if key<10787 then if key<10760 then if key<10753 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca11b else if key<10754 then 0x73d8d5ce91940c72a54820861039ec6ae748ca063952a41043082e70a0d7 else 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e7110e6 else if key<10763 then 0x7b98d5d2719412a418e52086103dcc6ae938ca09520c729043082e8ca0fc else if key<10784 then 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d110b else 0x7d12a43a663958d5c6502086104dc63968f4a9119418d590430823b8a0fc else if key<10795 then if key<10793 then 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b9110b else if key<10794 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca118 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d111a else if key<10888 then if key<10882 then 0x73d8d5ce91940c72a54820c41039ec6ae748ca063952a41062082e70a11b else 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e7110e7 else if key<10912 then 0x7b98d5d2719412a418e52086103dcc6ae938ca09520c729043082e8ca0fd else 0x7d12a43a663958d5c6502086104dc63968f4a9119418d590430823b8a0fd else if key<11168 then if key<11040 then if key<11009 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d111b else if key<11016 then 0x73dac5ce928c0e62a92820861039ed62e74946073154941043082e7110d8 else 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10fe else if key<11049 then 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910fe else if key<11144 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1119 else 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10ff else if key<11268 then if key<11265 then 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910ff else if key<11266 then 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10d9 else 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10e8 else if key<11296 then if key<11271 then 0x7b98d5d2719412a418e52086103dcc6ae938ca09520c729043082e8ca0e8 else 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10f1 else if key<11299 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51105 else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d5110d else if key<11777 then if key<11430 then if key<11394 then if key<11302 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a10d else if key<11303 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51111 else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51113 else if key<11396 then 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10e9 else if key<11424 then 0x7b98d5d2719412a418e52086103dcc6ae938ca09520c729043082e8ca0e9 else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51106 else if key<11552 then if key<11521 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51112 else if key<11524 then 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10da else 0x7b98d5d2719412a418e52086103dcc6ae938ca09520c729043082e8ca0ea else if key<11652 then if key<11557 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51107 else 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a10e else if key<11680 then 0x7b98d5d2719412a418e52086103dcc6ae938ca09520c729043082e8ca0eb else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51108 else if key<12064 then if key<11811 then if key<11778 then 0x7b98d5d2719412a418e52086103dcc6ae938ca09520c729043082e8ca0da else if key<11808 then 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10ea else 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a107 else if key<11936 then if key<11906 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d5110e else 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10eb else if key<12033 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a108 else 0x7b9ac5d2728c14941cc52086103dcd62e939460a4a0e629043082e8d10db else if key<12420 then if key<12192 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d51109 else if key<12418 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d5110a else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510e2 else if key<12430 then if key<12424 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a0e2 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1100 else if key<12432 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1110 else 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711100 else if key<13589 then if key<12930 then if key<12676 then if key<12552 then if key<12446 then if key<12442 then 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711110 else if key<12444 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51114 else 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a114 else if key<12545 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51115 else if key<12548 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510d5 else 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a0e3 else if key<12565 then if key<12557 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1101 else if key<12560 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca10c else 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711101 else if key<12572 then if key<12569 then 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a10c else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1114 else if key<12573 then 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51116 else 0xa3d4944dc7316518358b20c41051ea4a26e398b28c1ac590620823d51117 else if key<12808 then if key<12700 then if key<12680 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a0e4 else if key<12688 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1102 else 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711102 else if key<12801 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca117 else if key<12802 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a0d5 else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510e3 else if key<12819 then if key<12811 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca101 else if key<12816 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d110c else 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a101 else if key<12826 then if key<12825 then 0x9d251839ed62ce62a9282086104e928c1cf6b1673154941043083571110c else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca114 else if key<12827 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1116 else 0xa3d2a44dc639632831ab20c41051e95226e31cb19418d590620823d4a117 else if key<13319 then if key<13072 then if key<12954 then if key<12936 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510e4 else if key<12944 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca102 else 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a102 else if key<13057 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1117 else if key<13064 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510d6 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1103 else if key<13200 then if key<13081 then 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711103 else if key<13192 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1115 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1104 else if key<13314 then if key<13313 then 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711104 else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510d9 else if key<13316 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510e8 else 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a0e8 else if key<13442 then if key<13333 then if key<13328 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510f1 else if key<13331 then 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711105 else 0x9d251839ed62ce62a9282086104e928c1cf6b1673154941043083571110d else if key<13334 then 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a10d else if key<13335 then 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711111 else 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711113 else if key<13462 then if key<13444 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510e9 else if key<13456 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a0e9 else 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711106 else if key<13572 then if key<13569 then 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711112 else 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510da else if key<13584 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a0ea else 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711107 else if key<14596 then if key<14338 then if key<13843 then if key<13825 then if key<13700 then 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a10e else if key<13712 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a0eb else 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711108 else if key<13826 then 0xa3d2a44dc639632831ab20861051e95226e31cb19418d590430823d4a0da else if key<13840 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510ea else 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a107 else if key<14081 then if key<13954 then 0x9d251839ed62ce62a9282086104e928c1cf6b1673154941043083571110e else if key<13968 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510eb else 0x9d232839ec6acc72a5482086104e91941cf635663952a41043083570a108 else if key<14224 then if key<14096 then 0xa3d4944dc7316518358b20861051ea4a26e398b28c1ac590430823d510db else 0x9d251839ed62ce62a9282086104e928c1cf6b16731549410430835711109 else if key<14337 then 0x9d251839ed62ce62a9282086104e928c1cf6b1673154941043083571110a else 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910d9 else if key<14350 then if key<14344 then if key<14340 then 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910e8 else if key<14343 then 0x7d12a43a663958d5c6502086104dc63968f4a9119418d590430823b8a0e8 else 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910f1 else if key<14347 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1105 else if key<14349 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d110d else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca10d else if key<14468 then if key<14351 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1111 else if key<14466 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1113 else 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910e9 else if key<14478 then if key<14472 then 0x7d12a43a663958d5c6502086104dc63968f4a9119418d590430823b8a0e9 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1106 else if key<14593 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1112 else 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910da else if key<15240 then if key<14850 then if key<14724 then if key<14600 then 0x7d12a43a663958d5c6502086104dc63968f4a9119418d590430823b8a0ea else if key<14605 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1107 else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca10e else if key<14728 then 0x7d12a43a663958d5c6502086104dc63968f4a9119418d590430823b8a0eb else if key<14849 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1108 else 0x7d12a43a663958d5c6502086104dc63968f4a9119418d590430823b8a0da else if key<14978 then if key<14856 then 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910ea else if key<14859 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca107 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d110e else if key<15105 then if key<14984 then 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910eb else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca108 else if key<15112 then 0x7d14943a67315ac5ca302086104dc73168f525128c1ac590430823b910db else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1109 else if key<15617 then if key<15364 then if key<15361 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d110a else if key<15362 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10dc else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10ec else if key<15490 then if key<15367 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0ec else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10f2 else if key<15492 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10ed else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0ed else if key<15873 then if key<15620 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10dd else if key<15748 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0ee else 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0ef else if key<16002 then if key<15874 then 0xa4e3283dcc6ad2a418e52086105271941ee63569520c72904308358ca0dd else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10ee else if key<16129 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10ef else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d10de

def lookups (k : Fin 6) (key : Nat) : Fin 284 × (Fin 7 → Fin 7) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21) :=
  unpackMoves (![lookup0, lookup1, lookup2, lookup3, lookup4, lookup5] k key)

private def missingBlock0 (key : Nat) : Fin 6 × Nat :=
  if key<105 then if key<77 then if key<43 then if key<27 then (0, 0x1ac688) else (0, 0x1ac4c8) else if key<71 then (0, 0x1ac458) else if key<75 then (0, 0x1ab888) else (1, 0x1ac688) else if key<89 then if key<78 then (2, 0x1ab508) else if key<83 then (2, 0x1ab460) else (2, 0x1ab888) else if key<90 then (0, 0x1ab508) else if key<99 then (2, 0x1ab2a0) else (2, 0x1ab850) else if key<202 then if key<139 then if key<106 then (2, 0x1ab310) else (0, 0x1ab460) else if key<195 then (2, 0x1ac688) else if key<201 then (0, 0x1aa8c8) else (0, 0x1aa708) else if key<329 then if key<267 then (2, 0x1a96a0) else if key<323 then (2, 0x1ac650) else (0, 0x1aa858) else if key<330 then (2, 0x1a9710) else if key<523 then (0, 0x1aa660) else (2, 0x1ac2d0)

private def missingBlock1 (key : Nat) : Fin 6 × Nat :=
  if key<1065 then if key<1037 then if key<586 then if key<585 then (2, 0x1a98d0) else (0, 0x1aa318) else if key<1031 then (0, 0x1aa2e0) else if key<1035 then (0, 0x19d888) else (1, 0x1a5688) else if key<1049 then if key<1038 then (2, 0x19d508) else if key<1043 then (2, 0x19d460) else (2, 0x19d888) else if key<1050 then (0, 0x19d508) else if key<1059 then (2, 0x19d2a0) else (2, 0x19d850) else if key<1097 then if key<1091 then if key<1066 then (2, 0x19d310) else (0, 0x19d460) else if key<1093 then (1, 0x1a3a88) else if key<1094 then (2, 0x19ab08) else (2, 0x19aa60) else if key<1105 then if key<1098 then (1, 0x1a3548) else if key<1100 then (1, 0x1a3468) else (3, 0x19a360) else if key<1106 then (2, 0x19a948) else if key<1108 then (3, 0x19aa60) else (4, 0x191b18)

private def missingBlock2 (key : Nat) : Fin 6 × Nat :=
  if key<1217 then if key<1136 then if key<1122 then if key<1121 then (2, 0x19a360) else (3, 0x19ab08) else if key<1124 then (2, 0x19a868) else if key<1128 then (4, 0x191ae0) else (2, 0x19a328) else if key<1162 then if key<1155 then (4, 0x191760) else if key<1161 then (2, 0x19ca88) else (2, 0x19c548) else if key<1164 then (3, 0x19d460) else if key<1170 then (4, 0x195318) else (4, 0x195858) else if key<1290 then if key<1224 then if key<1218 then (0, 0x19ab08) else (2, 0x199aa0) else if key<1283 then (2, 0x199560) else if key<1289 then (2, 0x19ca50) else (3, 0x19d508) else if key<1345 then if key<1292 then (2, 0x19c468) else if key<1313 then (4, 0x1952e0) else (4, 0x1958c8) else if key<1346 then (2, 0x199b10) else if key<1352 then (0, 0x19aa60) else (2, 0x199528)

private def missingBlock3 (key : Nat) : Fin 6 × Nat :=
  if key<2059 then if key<1569 then if key<1545 then if key<1539 then (4, 0x193360) else (3, 0x19d888) else if key<1546 then (2, 0x19c350) else if key<1554 then (2, 0x19c2a8) else (4, 0x195660) else if key<1608 then if key<1601 then (4, 0x195708) else if key<1602 then (2, 0x199950) else (2, 0x1998a8) else if key<1666 then (0, 0x19a360) else if key<1793 then (4, 0x193a60) else (4, 0x193b08) else if key<2130 then if key<2121 then if key<2115 then (2, 0x1a5688) else (2, 0x1a3a88) else if key<2122 then (2, 0x1a3548) else if key<2124 then (3, 0x1ab460) else (4, 0x1aa318) else if key<3081 then if key<2186 then (4, 0x1aa858) else if key<3075 then (4, 0x1ac458) else (0, 0x1958c8) else if key<3082 then (0, 0x195708) else if key<3137 then (2, 0x18d6a0) else (0, 0x193b08)

private def missingBlock4 (key : Nat) : Fin 6 × Nat :=
  if key<5130 then if key<4170 then if key<4107 then if key<3144 then (2, 0x18baa0) else (2, 0x18b560) else if key<4163 then (2, 0x1a5650) else if key<4169 then (2, 0x1a3a50) else (3, 0x1ab508) else if key<4361 then if key<4172 then (2, 0x1a3468) else if key<4193 then (4, 0x1aa2e0) else (4, 0x1aa8c8) else if key<5123 then (4, 0x1ac4c8) else if key<5129 then (0, 0x195858) else (2, 0x18d710) else if key<8203 then if key<5186 then if key<5185 then (0, 0x195660) else (2, 0x18bb10) else if key<5192 then (0, 0x193a60) else if key<6216 then (2, 0x18b528) else (4, 0x19a360) else if key<8266 then if key<8259 then (2, 0x1a52d0) else if key<8265 then (3, 0x1ab888) else (2, 0x1a3350) else if key<8274 then (2, 0x1a32a8) else if key<8289 then (4, 0x1aa660) else (4, 0x1aa708)

private def missingBlock5 (key : Nat) : Fin 6 × Nat :=
  if key<16457 then if key<9282 then if key<9225 then if key<9219 then (4, 0x1ac688) else (2, 0x18d8d0) else if key<9226 then (0, 0x195318) else if key<9281 then (0, 0x1952e0) else (2, 0x18b950) else if key<12353 then if key<9288 then (2, 0x18b8a8) else if key<10306 then (0, 0x193360) else (4, 0x19aa60) else if key<16395 then (4, 0x19ab08) else if key<16451 then (3, 0x1ac688) else (2, 0x1a1ad0) else if key<17411 then if key<16522 then if key<16458 then (2, 0x1a1750) else (2, 0x1a16a8) else if key<16649 then (4, 0x1ab460) else if key<16899 then (4, 0x1ab508) else (4, 0x1ab888) else if key<17473 then if key<17417 then (2, 0x18cad0) else if key<17418 then (2, 0x18c750) else (2, 0x18c6a8) else if key<17474 then (0, 0x191b18) else if key<17480 then (0, 0x191ae0) else (0, 0x191760)

private def missingBlock6 (key : Nat) : Fin 6 × Nat :=
  if key<32809 then if key<32781 then if key<24579 then if key<20489 then (4, 0x19d460) else (4, 0x19d508) else if key<32775 then (4, 0x19d888) else if key<32779 then (0, 0xf5888) else (1, 0x135688) else if key<32793 then if key<32782 then (2, 0xf5508) else if key<32787 then (2, 0xf5460) else (2, 0xf5888) else if key<32794 then (0, 0xf5508) else if key<32803 then (2, 0xf52a0) else (2, 0xf5850) else if key<32841 then if key<32835 then if key<32810 then (2, 0xf5310) else (0, 0xf5460) else if key<32837 then (1, 0x133a88) else if key<32838 then (2, 0xf2b08) else (2, 0xf2a60) else if key<32849 then if key<32842 then (1, 0x133548) else if key<32844 then (1, 0x133468) else (3, 0xf2360) else if key<32850 then (2, 0xf2948) else if key<32852 then (3, 0xf2a60) else (4, 0xb1b18)

private def missingBlock7 (key : Nat) : Fin 6 × Nat :=
  if key<32961 then if key<32880 then if key<32866 then if key<32865 then (2, 0xf2360) else (3, 0xf2b08) else if key<32868 then (2, 0xf2868) else if key<32872 then (4, 0xb1ae0) else (2, 0xf2328) else if key<32906 then if key<32899 then (4, 0xb1760) else if key<32905 then (2, 0xf4a88) else (2, 0xf4548) else if key<32908 then (3, 0xf5460) else if key<32914 then (4, 0xb5318) else (4, 0xb5858) else if key<33034 then if key<32968 then if key<32962 then (0, 0xf2b08) else (2, 0xf1aa0) else if key<33027 then (2, 0xf1560) else if key<33033 then (2, 0xf4a50) else (3, 0xf5508) else if key<33089 then if key<33036 then (2, 0xf4468) else if key<33057 then (4, 0xb52e0) else (4, 0xb58c8) else if key<33090 then (2, 0xf1b10) else if key<33096 then (0, 0xf2a60) else (2, 0xf1528)

private def missingBlock8 (key : Nat) : Fin 6 × Nat :=
  if key<33795 then if key<33313 then if key<33289 then if key<33283 then (4, 0xb3360) else (3, 0xf5888) else if key<33290 then (2, 0xf4350) else if key<33298 then (2, 0xf42a8) else (4, 0xb5660) else if key<33352 then if key<33345 then (4, 0xb5708) else if key<33346 then (2, 0xf1950) else (2, 0xf18a8) else if key<33410 then (0, 0xf2360) else if key<33537 then (4, 0xb3a60) else (4, 0xb3b08) else if key<33804 then if key<33798 then if key<33797 then (1, 0x11ea88) else (2, 0xd6b08) else if key<33801 then (2, 0xd6a60) else if key<33802 then (1, 0x11e548) else (1, 0x11e468) else if key<33812 then if key<33809 then (3, 0xd6360) else if key<33810 then (2, 0xd6948) else (3, 0xd6a60) else if key<33816 then (4, 0x8eb18) else if key<33825 then (2, 0xd6360) else (3, 0xd6b08)

private def missingBlock9 (key : Nat) : Fin 6 × Nat :=
  if key<33922 then if key<33858 then if key<33832 then if key<33828 then (2, 0xd6868) else (4, 0x8eae0) else if key<33840 then (2, 0xd6328) else if key<33857 then (4, 0x8e760) else (1, 0x11ad48) else if key<33872 then if key<33860 then (1, 0x11ac68) else if key<33864 then (3, 0xd1d60) else (1, 0x11a3a8) else if key<33888 then (3, 0xd1ba0) else if key<33921 then (3, 0xd1b30) else (2, 0xd4d48) else if key<33984 then if key<33928 then if key<33924 then (3, 0xd5c60) else (4, 0x8dd18) else if key<33936 then (3, 0xd53a0) else if key<33952 then (4, 0x8d998) else (5, 0x8cd58) else if key<34052 then if key<34049 then (2, 0xd1d60) else if key<34050 then (3, 0xd5d08) else (2, 0xd4c68) else if key<34056 then (4, 0x8dce0) else if key<34064 then (3, 0xd5330) else (5, 0x8e958)

private def missingBlock10 (key : Nat) : Fin 6 × Nat :=
  if key<34560 then if key<34308 then if key<34176 then if key<34112 then (4, 0x8d8f0) else (2, 0xd1d28) else if key<34305 then (4, 0x8bd60) else if key<34306 then (3, 0xd5988) else (3, 0xd5870) else if key<34336 then if key<34312 then (5, 0x8eb18) else if key<34320 then (2, 0xd43a8) else (4, 0x8d7a0) else if key<34368 then (4, 0x8d730) else if key<34432 then (2, 0xd19a8) else (4, 0x8bba0) else if key<34834 then if key<34825 then if key<34819 then (4, 0x8bb30) else (2, 0xe6a88) else if key<34826 then (2, 0xe6548) else if key<34828 then (3, 0xee460) else (4, 0xae318) else if key<34884 then if key<34881 then (4, 0xae858) else if key<34882 then (2, 0xe2d48) else (3, 0xeac60) else if key<34888 then (4, 0xa9d18) else if key<34896 then (3, 0xea3a0) else (4, 0xa9998)

private def missingBlock11 (key : Nat) : Fin 6 × Nat :=
  if key<36874 then if key<35841 then if key<34952 then if key<34946 then (5, 0xa1d58) else (4, 0xacc58) else if key<35080 then (4, 0xac398) else if key<35330 then (5, 0xa6358) else (5, 0xa6a58) else if key<35904 then if key<35842 then (0, 0xd6b08) else if key<35848 then (2, 0xceaa0) else (2, 0xce560) else if key<36867 then (2, 0xcad60) else if key<36873 then (2, 0xe6a50) else (3, 0xee508) else if key<36932 then if key<36897 then if key<36876 then (2, 0xe6468) else (4, 0xae2e0) else if key<36929 then (4, 0xae8c8) else if key<36930 then (3, 0xead08) else (2, 0xe2c68) else if key<36960 then if key<36936 then (4, 0xa9ce0) else if key<36944 then (3, 0xea330) else (5, 0xb1958) else if key<37000 then (4, 0xa98f0) else if key<37121 then (5, 0xb4358) else (4, 0xaccc8)

private def missingBlock12 (key : Nat) : Fin 6 × Nat :=
  if key<40978 then if key<37952 then if key<37889 then if key<37377 then (4, 0xac2f0) else (5, 0xa6ac8) else if key<37890 then (2, 0xceb10) else if key<37896 then (0, 0xd6a60) else (2, 0xce528) else if key<40963 then if key<38920 then (2, 0xcad28) else if key<38976 then (4, 0x9e360) else (4, 0x99d60) else if key<40969 then (3, 0xee888) else if key<40970 then (2, 0xe6350) else (2, 0xe62a8) else if key<41032 then if key<41025 then if key<40993 then (4, 0xae660) else (4, 0xae708) else if key<41026 then (3, 0xea988) else if key<41028 then (3, 0xea870) else (5, 0xb1b18) else if key<41090 then if key<41040 then (2, 0xe23a8) else if key<41056 then (4, 0xa97a0) else (4, 0xa9730) else if key<41217 then (5, 0xb4a58) else if key<41473 then (5, 0xb4ac8) else (4, 0xac788)

private def missingBlock13 (key : Nat) : Fin 6 × Nat :=
  if key<49162 then if key<43010 then if key<41986 then if key<41985 then (4, 0xac670) else (2, 0xce950) else if key<41992 then (2, 0xce8a8) else if key<42048 then (0, 0xd6360) else (2, 0xca9a8) else if key<45120 then if key<43072 then (4, 0x9ea60) else if key<45057 then (4, 0x99ba0) else (4, 0x9eb08) else if key<49155 then (4, 0x99b30) else if key<49161 then (3, 0xecc88) else (3, 0xec588) else if key<49218 then if key<49170 then if key<49164 then (3, 0xec470) else (5, 0xb5318) else if key<49185 then (5, 0xb5858) else if key<49217 then (5, 0xb58c8) else (2, 0xe1d50) else if key<49288 then if key<49224 then (2, 0xe1ca8) else if key<49282 then (2, 0xe15a8) else (4, 0xabc60) else if key<49409 then (4, 0xab3a0) else if key<49416 then (4, 0xabd08) else (4, 0xab330)

private def missingBlock14 (key : Nat) : Fin 6 × Nat :=
  if key<57346 then if key<50240 then if key<50177 then if key<49666 then (4, 0xab988) else (4, 0xab870) else if key<50178 then (2, 0xccd50) else if key<50184 then (2, 0xccca8) else (2, 0xcc5a8) else if key<53249 then if key<51202 then (0, 0xd1d60) else if key<51208 then (4, 0x9dc60) else (4, 0x9d3a0) else if key<53256 then (4, 0x9dd08) else if key<57345 then (4, 0x9d330) else (4, 0x9d988) else if key<65612 then if key<65603 then if key<65547 then (4, 0x9d870) else (2, 0x135688) else if key<65609 then (2, 0x133a88) else if key<65610 then (2, 0x133548) else (3, 0x173460) else if key<66563 then if key<65618 then (4, 0x172318) else if key<65674 then (4, 0x172858) else (4, 0x174458) else if key<66569 then (2, 0x11ea88) else if key<66570 then (2, 0x11e548) else (3, 0x15e460)

private def missingBlock15 (key : Nat) : Fin 6 × Nat :=
  if key<67074 then if key<66632 then if key<66625 then if key<66578 then (4, 0x156318) else (4, 0x156858) else if key<66626 then (2, 0x11ad48) else if key<66628 then (3, 0x15ac60) else (4, 0x151d18) else if key<66690 then if key<66640 then (3, 0x15a3a0) else if key<66656 then (4, 0x151998) else (5, 0x111d58) else if key<66696 then (4, 0x154c58) else if key<66824 then (4, 0x154398) else (5, 0x116358) else if key<73794 then if key<67650 then if key<67594 then (5, 0x116a58) else (4, 0x166458) else if key<67656 then (4, 0x162c58) else if key<69704 then (4, 0x162398) else (5, 0x132358) else if key<98313 then if key<81930 then (5, 0x132a58) else if key<98307 then (5, 0x135458) else (0, 0xb58c8) else if key<98314 then (0, 0xb5708) else if key<98369 then (2, 0x756a0) else (0, 0xb3b08)

private def missingBlock16 (key : Nat) : Fin 6 × Nat :=
  if key<131169 then if key<99392 then if key<99329 then if key<98376 then (2, 0x73aa0) else (2, 0x73560) else if key<99330 then (0, 0x9eb08) else if key<99336 then (2, 0x5eaa0) else (2, 0x5e560) else if key<131145 then if key<131083 then (2, 0x5ad60) else if key<131139 then (2, 0x135650) else (2, 0x133a50) else if key<131146 then (3, 0x173508) else if key<131148 then (2, 0x133468) else (4, 0x1722e0) else if key<132108 then if key<132099 then if key<131337 then (4, 0x1728c8) else (4, 0x1744c8) else if key<132105 then (2, 0x11ea50) else if key<132106 then (3, 0x15e508) else (2, 0x11e468) else if key<132162 then if key<132129 then (4, 0x1562e0) else if key<132161 then (4, 0x1568c8) else (3, 0x15ad08) else if key<132164 then (2, 0x11ac68) else if key<132168 then (4, 0x151ce0) else (3, 0x15a330)

private def missingBlock17 (key : Nat) : Fin 6 × Nat :=
  if key<147465 then if key<132609 then if key<132232 then if key<132192 then (5, 0x191958) else (4, 0x1518f0) else if key<132353 then (5, 0x194358) else if key<132360 then (4, 0x154cc8) else (4, 0x1542f0) else if key<135233 then if key<133192 then (5, 0x116ac8) else if key<135177 then (5, 0x1a2358) else (4, 0x1664c8) else if key<135240 then (4, 0x162cc8) else if key<139329 then (4, 0x1622f0) else (5, 0x132ac8) else if key<163906 then if key<163849 then if key<163843 then (5, 0x1354c8) else (0, 0xb5858) else if key<163850 then (2, 0x75710) else if key<163905 then (0, 0xb5660) else (2, 0x73b10) else if key<164866 then if key<163912 then (0, 0xb3a60) else if key<164865 then (2, 0x73528) else (2, 0x5eb10) else if key<164872 then (0, 0x9ea60) else if key<164928 then (2, 0x5e528) else (2, 0x5ad28)

private def missingBlock18 (key : Nat) : Fin 6 × Nat :=
  if key<263177 then if key<262217 then if key<197696 then if key<197640 then (4, 0xf2360) else (4, 0xd6360) else if key<262155 then (4, 0xd1d60) else if key<262211 then (2, 0x1352d0) else (3, 0x173888) else if key<262241 then if key<262218 then (2, 0x133350) else if key<262226 then (2, 0x1332a8) else (4, 0x172660) else if key<262659 then (4, 0x172708) else if key<263171 then (4, 0x174688) else (3, 0x15e888) else if key<263234 then if key<263186 then if key<263178 then (2, 0x11e350) else (2, 0x11e2a8) else if key<263201 then (4, 0x156660) else if key<263233 then (4, 0x156708) else (3, 0x15a988) else if key<263248 then if key<263236 then (3, 0x15a870) else if key<263240 then (5, 0x191b18) else (2, 0x11a3a8) else if key<263264 then (4, 0x1517a0) else if key<263298 then (4, 0x151730) else (5, 0x194a58)

private def missingBlock19 (key : Nat) : Fin 6 × Nat :=
  if key<294922 then if key<270339 then if key<263682 then if key<263681 then (5, 0x194ac8) else (4, 0x154788) else if key<264258 then (4, 0x154670) else if key<266305 then (5, 0x1a2a58) else (5, 0x1a2ac8) else if key<278531 then if key<270401 then (4, 0x166688) else if key<270402 then (4, 0x162788) else (4, 0x162670) else if key<294915 then (5, 0x135688) else if key<294921 then (2, 0x758d0) else (0, 0xb5318) else if key<295938 then if key<294978 then if key<294977 then (0, 0xb52e0) else (2, 0x73950) else if key<294984 then (2, 0x738a8) else if key<295937 then (0, 0xb3360) else (2, 0x5e950) else if key<327746 then if key<295944 then (2, 0x5e8a8) else if key<296000 then (0, 0x9e360) else (2, 0x5a9a8) else if key<328706 then (4, 0xf2a60) else if key<328768 then (4, 0xd6a60) else (4, 0xd1ba0)

private def missingBlock20 (key : Nat) : Fin 6 × Nat :=
  if key<525321 then if key<524361 then if key<394304 then if key<394241 then (4, 0xf2b08) else (4, 0xd6b08) else if key<524299 then (4, 0xd1b30) else if key<524355 then (3, 0x174688) else (2, 0x131ad0) else if key<524553 then if key<524362 then (2, 0x131750) else if key<524426 then (2, 0x1316a8) else (4, 0x173460) else if key<524803 then (4, 0x173508) else if key<525315 then (4, 0x173888) else (3, 0x15cc88) else if key<525377 then if key<525324 then if key<525322 then (3, 0x15c588) else (3, 0x15c470) else if key<525330 then (5, 0x195318) else if key<525345 then (5, 0x195858) else (5, 0x1958c8) else if key<525442 then if key<525378 then (2, 0x119d50) else if key<525384 then (2, 0x119ca8) else (2, 0x1195a8) else if key<525448 then (4, 0x153c60) else if key<525569 then (4, 0x1533a0) else (4, 0x153d08)

private def missingBlock21 (key : Nat) : Fin 6 × Nat :=
  if key<557066 then if key<532483 then if key<525826 then if key<525825 then (4, 0x153330) else (4, 0x153988) else if key<526346 then (4, 0x153870) else if key<528393 then (5, 0x1a5458) else (5, 0x1a54c8) else if key<540682 then if key<540675 then (5, 0x1a5688) else if key<540681 then (4, 0x163c88) else (4, 0x163588) else if key<557059 then (4, 0x163470) else if key<557065 then (2, 0x74ad0) else (2, 0x74750) else if key<558082 then if key<557122 then if key<557121 then (2, 0x746a8) else (0, 0xb1b18) else if key<557128 then (0, 0xb1ae0) else if key<558081 then (0, 0xb1760) else (2, 0x5cd50) else if key<589834 then if key<558088 then (2, 0x5cca8) else if key<558144 then (2, 0x5c5a8) else (0, 0x99d60) else if key<590850 then (4, 0xf5460) else if key<590856 then (4, 0xd5c60) else (4, 0xd53a0)

private def missingBlock22 (key : Nat) : Fin 6 × Nat :=
  if key<1048658 then if key<787458 then if key<656392 then if key<656385 then (4, 0xf5508) else (4, 0xd5d08) else if key<786435 then (4, 0xd5330) else if key<787457 then (4, 0xf5888) else (4, 0xd5988) else if key<1048649 then if key<1048587 then (4, 0xd5870) else if key<1048643 then (3, 0x166688) else (3, 0x163c88) else if key<1048650 then (3, 0x163588) else if key<1048652 then (3, 0x163470) else (5, 0x1aa318) else if key<1049603 then if key<1048714 then if key<1048673 then (5, 0x1aa858) else (5, 0x1aa8c8) else if key<1048841 then (5, 0x1ac458) else if key<1049091 then (5, 0x1ac4c8) else (5, 0x1ac688) else if key<1049665 then if key<1049609 then (2, 0x10ead0) else if key<1049610 then (2, 0x10e750) else (2, 0x10e6a8) else if key<1049666 then (2, 0x10bd50) else if key<1049672 then (2, 0x10bca8) else (2, 0x10b5a8)

private def missingBlock23 (key : Nat) : Fin 6 × Nat :=
  if key<1064970 then if key<1052744 then if key<1050696 then if key<1050690 then (4, 0x15e460) else (4, 0x15ac60) else if key<1052681 then (4, 0x15a3a0) else if key<1052737 then (4, 0x15e508) else (4, 0x15ad08) else if key<1056834 then if key<1056771 then (4, 0x15a330) else if key<1056833 then (4, 0x15e888) else (4, 0x15a988) else if key<1064963 then (4, 0x15a870) else if key<1064969 then (4, 0x15cc88) else (4, 0x15c588) else if key<1081410 then if key<1081353 then if key<1081347 then (4, 0x15c470) else (2, 0x66ad0) else if key<1081354 then (2, 0x66750) else if key<1081409 then (2, 0x666a8) else (2, 0x63d50) else if key<1082370 then if key<1081416 then (2, 0x63ca8) else if key<1082369 then (2, 0x635a8) else (0, 0x8eb18) else if key<1082376 then (0, 0x8eae0) else if key<1082432 then (0, 0x8e760) else (0, 0x8bd60)

private def missingBlock24 (key : Nat) : Fin 6 × Nat :=
  if key<1310723 then if key<1179657 then if key<1114178 then (4, 0xee460) else if key<1114184 then (4, 0xeac60) else (4, 0xea3a0) else if key<1179713 then (4, 0xee508) else if key<1179720 then (4, 0xead08) else (4, 0xea330) else if key<1572867 then if key<1310785 then (4, 0xee888) else if key<1310786 then (4, 0xea988) else (4, 0xea870) else if key<1572873 then (4, 0xecc88) else if key<1572874 then (4, 0xec588) else (4, 0xec470)

def missingMove (key : Nat) : Fin 6 × Nat :=
  if key<37128 then if key<18442 then if key<1416 then if key<579 then missingBlock0 key else if key<1112 then missingBlock1 key else missingBlock2 key else if key<3138 then missingBlock3 key else if key<8707 then missingBlock4 key else missingBlock5 key else if key<33826 then if key<32856 then missingBlock6 key else if key<33160 then missingBlock7 key else missingBlock8 key else if key<34080 then missingBlock9 key else if key<34912 then missingBlock10 key else missingBlock11 key else if key<196680 then if key<66572 then if key<41474 then missingBlock12 key else if key<49665 then missingBlock13 key else missingBlock14 key else if key<98370 then missingBlock15 key else if key<132176 then missingBlock16 key else missingBlock17 key else if key<525576 then if key<263425 then missingBlock18 key else if key<393281 then missingBlock19 key else missingBlock20 key else if key<1050634 then if key<655369 then missingBlock21 key else missingBlock22 key else if key<1114122 then missingBlock23 key else missingBlock24 key

def countLabel (A : Fin 21 → Finset (Fin 7)) (a : Fin 7) : Nat :=
  (univ.filter (fun i => a ∈ A i)).card

def admissible (k : Fin 6) (T U : Finset (Fin 7)) : Prop :=
  T.card ≠ 0 ∧ T.card ≠ 2 ∧ U.card ≠ 0 ∧ U.card ≠ 2 ∧
    T.card + U.card ≤ 7 ∧ ∀ a : Fin 7,
      ((if a ∈ T then 1 else 0) + (if a ∈ U then 1 else 0) : Nat) ≤ capacity k a

private instance (k : Fin 6) (T U : Finset (Fin 7)) : Decidable (admissible k T U) := by
  unfold admissible
  infer_instance

def extrasOK (k : Fin 6) (T U : Finset (Fin 7)) : Prop :=
  let m := lookups k (labelsMask T * 128 + labelsMask U)
  Function.Injective m.2.1 ∧ Function.LeftInverse m.2.2.2 m.2.2.1 ∧
    ∀ i : Fin 21, (profile k T U (m.2.2.1 i)).image m.2.1 = (package m.1).support i

private instance (k : Fin 6) (T U : Finset (Fin 7)) : Decidable (extrasOK k T U) := by
  unfold extrasOK Function.Injective Function.LeftInverse
  infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 25000000 in
theorem extraEntries (k : Fin 6) :
    ∀ T U : ↥((available k).powerset), admissible k T U → extrasOK k T U := by
  fin_cases k <;> decide +kernel

def link (miss : Finset (Finset (Fin 7))) : Finset (Fin 7) :=
  univ.filter (fun b => b ≠ 0 ∧ ({0,b} : Finset (Fin 7)) ∉ miss)

def fit (miss : Finset (Finset (Fin 7))) : Prop :=
  ((pairUniverse \ miss).filter (fun q => q ⊆ link miss)).card ≤ (link miss).card

private instance (miss : Finset (Finset (Fin 7))) : Decidable (fit miss) := by
  unfold fit
  infer_instance

def orient (m : Finset (Fin 21)) : Prop :=
  let c := m.image pairTable
  let info := missingMove (∑ j ∈ m, 1 <<< j.val)
  Function.Injective (unpackLabels info.2) ∧ (unpackLabels info.2) 0 = 0 ∧
    c.image (fun S => S.image (unpackLabels info.2)) = missing info.1

private instance (m : Finset (Fin 21)) : Decidable (orient m) := by
  unfold orient Function.Injective
  infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 38000000 in
theorem orient_all (i : Fin 21) :
    ∀ j k l : Fin 21, i.val < j.val → j.val < k.val → k.val < l.val →
      fit (({i,j,k,l} : Finset (Fin 21)).image pairTable) → orient {i,j,k,l} := by
  fin_cases i <;> decide +kernel

end OMA.Ramsey38.Singleton17

namespace OMA.Ramsey38.Singleton17
open Finset SimpleGraph OMA.Ramsey38.Profile OMA.Ramsey38.Singleton17Reps
open scoped BigOperators

private theorem baseCapacity (k : Fin 6) :
    ∀ a : Fin 7, countLabel (profile k ∅ ∅) a + capacity k a = 7 := by
  fin_cases k <;> decide +kernel

private theorem countProfile (k : Fin 6) (T U : Finset (Fin 7)) (a : Fin 7) :
    countLabel (profile k T U) a = countLabel (profile k ∅ ∅) a +
      (if a ∈ T then 1 else 0) + (if a ∈ U then 1 else 0) := by
  have count (n : Nat) (S : Fin n → Finset (Fin 7)) :
      (univ.filter (fun i => a ∈ S i)).card = ∑ i, (if a ∈ S i then 1 else 0 : Nat) := by
    simpa only [Nat.cast_id] using (Finset.sum_boole (R := Nat) (fun i : Fin n => a ∈ S i) univ).symm
  have add {n : Nat} (s : Finset (Fin 7)) (S : Fin n → Finset (Fin 7)) :
      (univ.filter (fun i : Fin (n+1) =>
        a ∈ Fin.cases (motive := fun _ => Finset (Fin 7)) s S i)).card =
        (if a ∈ s then 1 else 0) + (univ.filter (fun i => a ∈ S i)).card := by
    rw [count, count, Fin.sum_univ_succ]
    rfl
  unfold countLabel profile
  simp only [add, notMem_empty, if_false]
  omega

private theorem outsideFull (k : Fin 6) :
    ∀ a : Fin 7, a ∉ available k → countLabel (profile k ∅ ∅) a = 7 := by
  fin_cases k <;> decide +kernel

private theorem eq_base (k : Fin 6) (T U : Finset (Fin 7)) (i : Fin 21)
    (ni : i ≠ 2) (nj : i ≠ 3) : profile k ∅ ∅ i = profile k T U i := by
  fin_cases i <;> first | rfl | exact (ni rfl).elim | exact (nj rfl).elim

private theorem restrict_extras (k : Fin 6) (T U : Finset (Fin 7))
    (cap : ∀ a : Fin 7, countLabel (profile k T U) a ≤ 7) : T ⊆ available k ∧ U ⊆ available k := by
  classical
  have widen (i : Fin 21) (r : i = 2 ∨ i = 3) (a : Fin 7) (hi : a ∈ profile k T U i) :
      a ∈ available k := by
    by_contra ha
    let B := univ.filter (fun j : Fin 21 => a ∈ profile k ∅ ∅ j)
    have n2 : (2 : Fin 21) ∉ B := by
      intro h
      exact (notMem_empty a) (mem_filter.mp h).2
    have n3 : (3 : Fin 21) ∉ B := by
      intro h
      exact (notMem_empty a) (mem_filter.mp h).2
    have ni : i ∉ B := r.elim (fun e => e.symm ▸ n2) (fun e => e.symm ▸ n3)
    have hB : B.card = 7 := outsideFull k a ha
    have inc : insert i B ⊆ univ.filter (fun j : Fin 21 => a ∈ profile k T U j) := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact hi
      · have nx : j ≠ 2 := fun e => n2 (e ▸ hj)
        have ny : j ≠ 3 := fun e => n3 (e ▸ hj)
        rw [← eq_base k T U j nx ny]
        exact (mem_filter.mp hj).2
    have lo := card_le_card inc
    have bound := cap a
    change (univ.filter (fun j : Fin 21 => a ∈ profile k T U j)).card ≤ 7 at bound
    rw [card_insert_of_notMem ni,hB] at lo
    omega
  exact ⟨fun a ha => widen 2 (Or.inl rfl) a ha,fun a ha => widen 3 (Or.inr rfl) a ha⟩

theorem normalized_impossible (k : Fin 6) (T U : Finset (Fin 7))
    (noneT : T.card ≠ 0) (notPairT : T.card ≠ 2)
    (noneU : U.card ≠ 0) (notPairU : U.card ≠ 2) (sum : T.card + U.card ≤ 7)
    (G : SimpleGraph (Fin 21)) (tri : G.CliqueFree 3)
    (dis : ∀ i j, G.Adj i j → Disjoint (profile k T U i) (profile k T U j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion (profile k T U)).card) : False := by
  classical
  have cap (a : Fin 7) : countLabel (profile k T U) a ≤ 7 := by
    let B := univ.filter (fun i : Fin 21 => a ∈ profile k T U i)
    have independent : Gᶜ.IsClique B := by
      intro i hi j hj ne
      exact ⟨ne,fun e => disjoint_left.mp (dis i j e) (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩
    exact (hall _ independent).trans (by simpa using card_le_univ (B.biUnion (profile k T U)))
  obtain ⟨ts,us⟩ := restrict_extras k T U cap
  let t : ↥((available k).powerset) := ⟨T,mem_powerset.mpr ts⟩
  let u : ↥((available k).powerset) := ⟨U,mem_powerset.mpr us⟩
  let m := lookups k (labelsMask T * 128 + labelsMask U)
  have room (a : Fin 7) : ((if a ∈ T then 1 else 0) + (if a ∈ U then 1 else 0) : Nat) ≤ capacity k a := by
    have h := cap a
    rw [countProfile] at h
    have b := baseCapacity k a
    omega
  have data := extraEntries k t u ⟨noneT,notPairT,noneU,notPairU,sum,room⟩
  obtain ⟨hf,hg,eq⟩ := (show Function.Injective m.2.1 ∧ Function.LeftInverse m.2.2.2 m.2.2.1 ∧
    ∀ i : Fin 21, (profile k T U (m.2.2.1 i)).image m.2.1 = (package m.1).support i from data)
  let f : Fin 7 ↪ Fin 7 := ⟨_,hf⟩
  let g : Fin 21 ↪ Fin 21 := ⟨_,hg.injective⟩
  apply OMA.Ramsey38.RootedH2.relabel G (profile k T U) (package m.1).support tri dis hall f g
  · intro i
    rw [Finset.map_eq_image]
    exact eq i
  · exact (package m.1).sound (package_checked _)

private theorem index_pairs_ok : Function.Injective pairTable ∧
    (∀ q : Finset (Fin 7), q.card = 2 → ∃ i, pairTable i = q) := by decide +kernel

private theorem exists_index (M : Finset (Finset (Fin 7))) (container : M ⊆ pairUniverse)
    (m4 : M.card = 4) :
    ∃ I : Finset (Fin 21), I.card = 4 ∧ I.image pairTable = M := by
  classical
  let I := univ.filter (fun i => pairTable i ∈ M)
  have eq : I.image pairTable = M := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp hi).2
    · intro hp
      obtain ⟨i,rfl⟩ := index_pairs_ok.2 p ((pairUniverse_mem _).mp (container hp))
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
  refine ⟨I, ?_,eq⟩
  rw [← card_image_of_injective I index_pairs_ok.1,eq,m4]

theorem orient_missing (M : Finset (Finset (Fin 7))) (container : M ⊆ pairUniverse)
    (m4 : M.card = 4) (h : fit M) :
    ∃ k : Fin 6, ∃ σ : Equiv.Perm (Fin 7), σ 0 = 0 ∧
      M.image (fun S => S.map σ.toEmbedding) = missing k := by
  classical
  obtain ⟨I,is,eq⟩ := exists_index M container m4
  let i := I.orderEmbOfFin is 0
  let j := I.orderEmbOfFin is 1
  let k := I.orderEmbOfFin is 2
  let l := I.orderEmbOfFin is 3
  have ij : i.val < j.val := (I.orderEmbOfFin is).strictMono (by decide : (0 : Fin 4) < 1)
  have jk : j.val < k.val := (I.orderEmbOfFin is).strictMono (by decide : (1 : Fin 4) < 2)
  have kl : k.val < l.val := (I.orderEmbOfFin is).strictMono (by decide : (2 : Fin 4) < 3)
  have iEq : ({i,j,k,l} : Finset (Fin 21)) = I := by
    apply eq_of_subset_of_card_le
    · intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      all_goals apply I.orderEmbOfFin_mem is
    · have a : i ≠ j := fun e => by have := congrArg Fin.val e; omega
      have b : i ≠ k := fun e => by have := congrArg Fin.val e; omega
      have c : i ≠ l := fun e => by have := congrArg Fin.val e; omega
      have d : j ≠ k := fun e => by have := congrArg Fin.val e; omega
      have f : j ≠ l := fun e => by have := congrArg Fin.val e; omega
      have g : k ≠ l := fun e => by have := congrArg Fin.val e; omega
      simp [a,b,c,d,f,g,is]
  have fit' : fit (({i,j,k,l} : Finset (Fin 21)).image pairTable) := by rwa [iEq,eq]
  have data := orient_all i j k l ij jk kl fit'
  rw [iEq] at data
  let info := missingMove (∑ j ∈ I, 1 <<< j.val)
  obtain ⟨hinj,h0,he⟩ := (show Function.Injective (unpackLabels info.2) ∧ (unpackLabels info.2) 0 = 0 ∧
    (I.image pairTable).image (fun S => S.image (unpackLabels info.2)) = missing info.1 from data)
  refine ⟨info.1, Equiv.ofBijective (unpackLabels info.2) ⟨hinj, Finite.surjective_of_injective hinj⟩, h0, ?_⟩
  simp_rw [Finset.map_eq_image]
  rw [← eq]
  exact he

end OMA.Ramsey38.Singleton17

namespace OMA.Ramsey38.Singleton17
open Finset SimpleGraph
open OMA.Ramsey38.Profile OMA.Ramsey38.Singleton
open scoped BigOperators

private theorem pair_missing (P : Fin 21 → Finset (Fin 7)) (cnt : (pairRows P).card = 17)
    (inj : Set.InjOn P ↑(pairRows P)) :
    ∃ M : Finset (Finset (Fin 7)), M.card = 4 ∧ M ⊆ pairUniverse ∧
      (pairRows P).image P = pairUniverse \ M := by
  let C := (pairRows P).image P
  have sub : C ⊆ pairUniverse := pair_image_subset P
  refine ⟨pairUniverse \ C, ?_, sdiff_subset, (Finset.sdiff_sdiff_eq_self sub).symm⟩
  rw [card_sdiff_of_subset sub,pairUniverse_card,
    show C.card = (pairRows P).card from card_image_of_injOn inj,cnt]

private theorem link_eq (P : Fin 21 → Finset (Fin 7)) (M : Finset (Finset (Fin 7)))
    (im : (pairRows P).image P = pairUniverse \ M) : link M = pairLinks P 0 := by
  classical
  ext b
  simp only [link,pairLinks,mem_filter,mem_univ,true_and]
  exact and_congr_right (fun nz => by
    constructor
    · intro miss
      have card : ({0,b} : Finset (Fin 7)).card = 2 := by simp [nz.symm]
      have mem : ({0,b} : Finset (Fin 7)) ∈ (pairRows P).image P := by
        rw [im]
        exact mem_sdiff.mpr ⟨(pairUniverse_mem _).mpr card,miss⟩
      obtain ⟨i,_,e⟩ := mem_image.mp mem
      exact ⟨i,e⟩
    · rintro ⟨i,e⟩ h
      have p : (P i).card = 2 := by simp [e,nz.symm]
      have c : ({0,b} : Finset (Fin 7)) ∈ (pairRows P).image P :=
        mem_image.mpr ⟨i,(pairRows_mem _ _).mpr p,e⟩
      rw [im] at c
      exact (mem_sdiff.mp c).2 h)

private theorem fit_of_link_bound (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (M : Finset (Finset (Fin 7))) (h : (pairRows P).image P = pairUniverse \ M)
    (z : Fin 21) (hz : P z = {0})
    (tri : G.CliqueFree 3) (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) : fit M := by
  classical
  let L := pairLinks P 0
  let S := univ.filter (fun i : Fin 21 => (P i).card = 2 ∧ P i ⊆ L)
  have covered : ((pairUniverse \ M).filter (fun q => q ⊆ L)) ⊆ S.image P := by
    intro q hq
    obtain ⟨qM,qL⟩ := mem_filter.mp hq
    have has : q ∈ (pairRows P).image P := h.symm ▸ qM
    obtain ⟨i,hi,rfl⟩ := mem_image.mp has
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(pairRows_mem _ _).mp hi,qL⟩,rfl⟩
  have bound := link_bound G P tri dis hall 0 z hz
  have hL : link M = L := link_eq P M h
  unfold fit
  rw [hL]
  exact ((card_le_card covered).trans card_image_le).trans bound

private def cRows (T : Finset (Fin 7)) {n : ℕ}
    (P : Fin n → Finset (Fin 7)) (i : Fin (n+1)) : Finset (Fin 7) := Fin.cases T P i

private theorem consPreserve {n : ℕ} (T : Finset (Fin 7)) (P : Fin n → Finset (Fin 7))
    (hT : T.card ≠ 2) (S : Finset (Finset (Fin 7)))
    (hp : ∀ i, (P i).card = 2 → P i ∈ S)
    (hi : ∀ i j, (P i).card = 2 → (P j).card = 2 → P i = P j → i = j) :
    (∀ i, (cRows T P i).card = 2 → cRows T P i ∈ S) ∧
    (∀ i j, (cRows T P i).card = 2 → (cRows T P j).card = 2 → cRows T P i = cRows T P j → i = j) := by
  constructor
  · intro i h
    cases i using Fin.cases with
    | zero => exact (hT h).elim
    | succ i => exact hp i h
  · intro i j h h' eq
    cases i using Fin.cases with
    | zero => exact (hT h).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (hT h').elim
      | succ j => exact congrArg Fin.succ (hi i j h h' eq)

private theorem declared_ok (k : Fin 6) :
    Function.Injective (declaredPairs k) ∧
    ∀ i, declaredPairs k i ∈ pairUniverse \ missing k := by
  fin_cases k <;> decide +kernel

private theorem profile_data (k : Fin 6) (T U : Finset (Fin 7))
    (ht : T.card ≠ 2) (hu : U.card ≠ 2) :
    (∀ i ∈ pairRows (profile k T U), profile k T U i ∈ pairUniverse \ missing k) ∧
    Set.InjOn (profile k T U) ↑(pairRows (profile k T U)) ∧
    ∀ i : Fin 21, (profile k T U i).card ≠ 2 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  obtain ⟨inj,mem⟩ := declared_ok k
  have a := consPreserve U (declaredPairs k) hu _ (fun i _ => mem i) (fun _ _ _ _ e => inj e)
  have b := consPreserve T _ ht _ a.1 a.2
  have c := consPreserve ({0} : Finset (Fin 7)) _ (by decide) _ b.1 b.2
  have d := consPreserve (univ : Finset (Fin 7)) _ (by decide) _ c.1 c.2
  refine ⟨fun i h => d.1 i ((pairRows_mem _ _).mp h),
    fun i hi j hj eq => d.2 i j ((pairRows_mem _ _).mp hi) ((pairRows_mem _ _).mp hj) eq,?_⟩
  intro i
  refine Fin.cases (fun _ => Or.inl rfl) (fun i => ?_) i
  refine Fin.cases (fun _ => Or.inr (Or.inl rfl)) (fun j => ?_) i
  refine Fin.cases (fun _ => Or.inr (Or.inr (Or.inl rfl))) (fun k => ?_) j
  refine Fin.cases (fun _ => Or.inr (Or.inr (Or.inr rfl))) (fun r hn => ?_) k
  exact (hn ((pairUniverse_mem _).mp (mem_sdiff.mp (mem r)).1)).elim

set_option maxHeartbeats 3000000 in
private theorem centered (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (tri : G.CliqueFree 3) (hmin : ∀ i, 1 ≤ (P i).card) (sum : (∑ i, (P i).card) ≤ 49)
    (v z : Fin 21) (hv : P v = univ) (hz : P z = {0}) (cnt : (pairRows P).card = 17)
    (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) : False := by
  classical
  have inj := pair_injective17 G P tri dis hall 0 z hz (by omega)
  obtain ⟨M,m4,msub,im⟩ := pair_missing P cnt inj
  have compatible := fit_of_link_bound G P M im z hz tri dis hall
  obtain ⟨k,σ,e0,mapped⟩ := orient_missing M msub m4 compatible
  have vsz : (P v).card = 7 := by simp [hv]
  have zsz : (P z).card = 1 := by simp [hz]
  have vz : v ≠ z := fun e => by rw [e,zsz] at vsz; omega
  let ext := (((univ : Finset (Fin 21)) \ pairRows P).erase v).erase z
  have memE (i : Fin 21) : i ∈ ext ↔ i ≠ z ∧ i ≠ v ∧ (P i).card ≠ 2 := by simp [ext,pairRows_mem]
  have Esize : ext.card = 2 := by
    have nV : v ∈ (univ : Finset (Fin 21)) \ pairRows P := by simp [pairRows_mem,vsz]
    have nZ : z ∈ ((univ : Finset (Fin 21)) \ pairRows P).erase v := by simp [pairRows_mem,zsz,vz.symm]
    dsimp [ext]
    rw [card_erase_of_mem nZ, card_erase_of_mem nV, card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,cnt]
  obtain ⟨x,y,xy,eE⟩ := card_eq_two.mp Esize
  obtain ⟨xz,xv,xs⟩ := (memE x).mp (by simp [eE])
  obtain ⟨yz,yv,ys⟩ := (memE y).mp (by simp [eE])
  have allRows : (univ : Finset (Fin 21)) = insert v (insert z (insert x (insert y (pairRows P)))) := by
    ext i
    by_cases iv : i = v
    · simp [iv]
    · by_cases iz : i = z
      · simp [iz]
      · by_cases ix : i = x
        · simp [ix]
        · by_cases iy : i = y
          · simp [iy]
          · have s : (P i).card = 2 := by
              by_contra h
              have ei := (memE i).mpr ⟨iz,iv,h⟩
              simp [eE,ix,iy] at ei
            simp [pairRows_mem,s]
  have add : (∑ i, (P i).card) =
      7 + 1 + (P x).card + (P y).card + (∑ i ∈ pairRows P, (P i).card) := by
    rw [allRows, sum_insert, sum_insert, sum_insert, sum_insert, vsz,zsz]
    · ac_rfl
    · simp [pairRows_mem,ys]
    · simp [pairRows_mem,xs,xy]
    · simp [pairRows_mem,zsz,xz.symm,yz.symm]
    · simp [pairRows_mem,vsz,vz,xv.symm,yv.symm]
  have card34 : (∑ i ∈ pairRows P, (P i).card) = 34 := by
    rw [sum_const_nat (fun i hi => (pairRows_mem _ _).mp hi),cnt]
  have xys : (P x).card + (P y).card ≤ 7 := by rw [add,card34] at sum; omega
  let V (i : Fin 21) := (P i).map σ.toEmbedding
  let T := V x
  let U := V y
  have b0 : V v = univ := by simp [V,hv]
  have b1 : V z = {0} := by simp [V,hz,e0]
  have tx : T.card ≠ 2 := by simpa [T,V] using xs
  have uy : U.card ≠ 2 := by simpa [U,V] using ys
  have tx0 : T.card ≠ 0 := by simpa [T,V] using (show (P x).card ≠ 0 from by have := hmin x; omega)
  have uy0 : U.card ≠ 0 := by simpa [U,V] using (show (P y).card ≠ 0 from by have := hmin y; omega)
  have tc : T.card + U.card ≤ 7 := by simpa [T,U,V] using xys
  have vp : (pairRows V).image V = pairUniverse \ missing k := by
    simpa only [mapped] using remap_pairs P σ M im
  let Q := profile k T U
  obtain ⟨qp,qi,qe⟩ := profile_data k T U tx uy
  have special (i : Fin 21) (hi : i ∉ pairRows Q) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
    qe i (fun eq => hi ((pairRows_mem _ _).mpr eq))
  let g0 (i : Fin 21) := if i = 0 then v else if i = 1 then z else if i = 2 then x else y
  have e0 : g0 0 = v := by simp [g0]
  have e1 : g0 1 = z := by simp [g0]
  have e2 : g0 2 = x := by simp [g0]
  have e3 : g0 3 = y := by simp [g0]
  have agrees (i : Fin 21) (hi : i ∉ pairRows Q) : V (g0 i) = Q i := by
    rcases special i hi with rfl | rfl | rfl | rfl
    · rw [e0]; exact b0
    · rw [e1]; exact b1
    · rw [e2]; exact rfl
    · rw [e3]; exact rfl
  have hgi (i j : Fin 21) (hi : i ∉ pairRows Q) (hj : j ∉ pairRows Q) (e : g0 i = g0 j) : i = j := by
    rcases special i hi with rfl | rfl | rfl | rfl <;> rcases special j hj with rfl | rfl | rfl | rfl
    all_goals simp_all [g0]
  obtain ⟨g,hg⟩ := match_rows V Q _ vp qp qi g0 agrees hgi
  exact OMA.Ramsey38.RootedH2.relabel G P Q tri dis hall σ.toEmbedding g hg
    (normalized_impossible k T U tx0 tx uy0 uy tc)

theorem root_exactly17 (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (tri : G.CliqueFree 3) (hmin : ∀ i, 1 ≤ (P i).card) (sum : (∑ i, (P i).card) ≤ 49)
    (v z : Fin 21) (hv : P v = univ) (hz : (P z).card = 1) (cnt : (pairRows P).card = 17)
    (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) : False := by
  classical
  obtain ⟨a,ha⟩ := card_eq_one.mp hz
  let σ : Equiv.Perm (Fin 7) := Equiv.swap a 0
  let Q (i : Fin 21) := (P i).map σ.toEmbedding
  have q0 : Q v = univ := by simp [Q,hv]
  have qz : Q z = {0} := by simp [Q,ha,σ]
  have countQ : pairRows Q = pairRows P := by ext i; simp [pairRows_mem,Q]
  apply OMA.Ramsey38.RootedH2.relabel G P Q tri dis hall σ.toEmbedding (Function.Embedding.refl _) (fun _ => rfl)
  intro H ht hd hh
  exact centered H Q ht (fun i => by simpa [Q] using hmin i) (by simpa [Q] using sum)
    v z q0 qz (countQ.symm ▸ cnt) hd hh

end OMA.Ramsey38.Singleton17

namespace OMA.Ramsey38.Singleton

open Finset SimpleGraph OMA.Ramsey38.Profile
open scoped BigOperators Classical

private def rootAdj (F : SimpleGraph (Fin 20)) (i j : Fin 21) : Prop :=
  Fin.cases (fun _ => False) (fun x => Fin.cases False (F.Adj x)) i j

private def withRoot (F : SimpleGraph (Fin 20)) : SimpleGraph (Fin 21) where
  Adj := rootAdj F
  symm := ⟨by
    intro i j h
    refine Fin.cases (motive := fun i => ∀ j, rootAdj F i j → rootAdj F j i)
      (fun _ h => h.elim) (fun _ => Fin.cases False.elim (fun _ e => e.symm)) i j h⟩
  loopless := ⟨by
    intro i
    cases i using Fin.cases with
    | zero => exact fun h => h
    | succ i => exact F.loopless.irrefl i⟩

private theorem withRoot_triangle (F : SimpleGraph (Fin 20)) (tri : F.CliqueFree 3) :
    (withRoot F).CliqueFree 3 := by
  intro I hI
  obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp hI
  revert xy xz yz
  refine Fin.cases ?_ (fun x => ?_) x
  · exact fun e => e.elim
  · refine Fin.cases ?_ (fun y => ?_) y
    · exact fun e => e.elim
    · refine Fin.cases ?_ (fun z => ?_) z
      · exact fun _ e => e.elim
      · exact fun xy xz yz => tri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)

private theorem sum_supports (A : Fin 20 → Finset (Fin 7))
    (capacity : ∀ y, (Finset.univ.filter (fun i => y ∈ A i)).card ≤ 6) :
    (∑ i, (A i).card) ≤ 42 := by
  classical
  let r := fun (i : Fin 20) (y : Fin 7) => y ∈ A i
  have top (i : Fin 20) : (Finset.univ.bipartiteAbove r i) = A i := by
    ext y
    simp [r, Finset.bipartiteAbove]
  have counts := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset (Fin 20))) (t := (Finset.univ : Finset (Fin 7))) r
  simp_rw [top] at counts
  rw [counts]
  calc
    _ ≤ ∑ _ : Fin 7, (6 : Nat) := Finset.sum_le_sum (fun y _ => capacity y)
    _ = 42 := by simp

/-- The rooted singleton case with seventeen two-point supports. -/
theorem singleton_exactly_seventeen (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (tri : F.CliqueFree 3) (noSeven : Fᶜ.CliqueFree 7)
    (hmin : ∀ i, 1 ≤ (A i).card)
    (one : ∃ i, (A i).card = 1)
    (many : (univ.filter (fun i => (A i).card = 2)).card = 17)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (capacity : ∀ y, (Finset.univ.filter (fun i => y ∈ A i)).card ≤ 6)
    (_degreeCap : ∀ i, F.degree i + (A i).card ≤ 7) (_edgeCap : F.edgeFinset.card ≤ 49) :
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card := by
  classical
  let P : Fin 21 → Finset (Fin 7) := Fin.cases Finset.univ A
  have sizes : ∀ i, 1 ≤ (P i).card := Fin.cases (by simp [P]) hmin
  have total : (∑ i, (P i).card) ≤ 49 := by
    rw [Fin.sum_univ_succ]
    have p0 : (P 0).card = 7 := by simp [P]
    have ps (i : Fin 20) : P i.succ = A i := rfl
    have cap := sum_supports A capacity
    simp only [p0, ps]
    omega
  have dis : ∀ i j, (withRoot F).Adj i j → Disjoint (P i) (P j) :=
    Fin.cases (fun _ e => e.elim) (fun i => Fin.cases False.elim (apart i))
  by_contra noWitness
  exfalso
  obtain ⟨z,hz⟩ := one
  have cardEq : (pairRows P).card = (univ.filter (fun i => (A i).card = 2)).card := by
    let f : Fin 20 ↪ Fin 21 := ⟨Fin.succ, fun _ _ e => Fin.succ_inj.mp e⟩
    have e : pairRows P = (univ.filter (fun i => (A i).card = 2)).map f := by
      ext i
      cases i using Fin.cases with
      | zero =>
        have n : (0 : Fin 21) ∉ (univ.filter (fun i => (A i).card = 2)).map f := by
          intro h
          obtain ⟨j,_,e⟩ := mem_map.mp h
          exact Fin.succ_ne_zero j e
        have s : (P 0).card = 7 := by simp [P]
        simp [pairRows_mem, n, s]
      | succ j =>
        change j.succ ∈ pairRows P ↔ f j ∈ _
        rw [pairRows_mem, mem_map']
        exact by simp [P]
    rw [e,card_map]
  apply Singleton17.root_exactly17 (withRoot F) P (withRoot_triangle F tri) sizes total
    0 z.succ rfl hz (cardEq.symm ▸ many) dis
  intro I free
  let J := Finset.univ.filter (fun i : Fin 20 => i.succ ∈ I)
  have memJ (i : Fin 20) : i ∈ J ↔ i.succ ∈ I := by simp [J]
  have jFree : Fᶜ.IsClique J := by
    intro i hi j hj ne
    exact ⟨ne, (free ((memJ i).mp hi) ((memJ j).mp hj)
      (fun e => ne (Fin.succ_inj.mp e))).2⟩
  let s : Fin 20 ↪ Fin 21 := ⟨Fin.succ, fun _ _ e => Fin.succ_inj.mp e⟩
  have ms (i : Fin 20) : i.succ ∈ J.map s ↔ i.succ ∈ I := by
    change s i ∈ J.map s ↔ _
    rw [Finset.mem_map']
    exact memJ i
  have zeroNotMem : (0 : Fin 21) ∉ J.map s := by
    intro h
    obtain ⟨i, _, eq⟩ := mem_map.mp h
    exact Fin.succ_ne_zero i eq
  have unionEq : (J.map s).biUnion P = J.biUnion A := by
    ext q
    simp only [mem_biUnion, mem_map]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hq⟩
      exact ⟨i, hi, hq⟩
    · rintro ⟨i, hi, hq⟩
      exact ⟨s i, ⟨i, hi, rfl⟩, hq⟩
  by_cases hz : (0 : Fin 21) ∈ I
  · have eq : I = insert 0 (J.map s) := by
      ext i
      refine Fin.cases (by simp [hz]) (fun j => ?_) i
      simpa only [mem_insert, Fin.succ_ne_zero, false_or] using (ms j).symm
    have jSmall : J.card ≤ 6 := by
      by_contra! tooMany
      exact (noSeven.mono (show 7 ≤ J.card by omega)) J ⟨jFree, rfl⟩
    rw [eq, card_insert_of_notMem zeroNotMem, card_map, biUnion_insert]
    have p0 : P 0 = Finset.univ := rfl
    have full : (Finset.univ : Finset (Fin 7)) ∪ (J.map s).biUnion P = Finset.univ := by
      ext a
      simp
    rw [p0, full, Finset.card_univ, Fintype.card_fin]
    omega
  · have eq : I = J.map s := by
      ext i
      exact Fin.cases (iff_of_false hz zeroNotMem) (fun j => (ms j).symm) i
    rw [eq, card_map, unionEq]
    exact Nat.le_of_not_gt (fun h => noWitness ⟨J, jFree, by simpa [eq, card_map, unionEq] using h⟩)

end OMA.Ramsey38.Singleton

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2.H2 := OMA.Ramsey38.Singleton.singleton_exactly_seventeen
