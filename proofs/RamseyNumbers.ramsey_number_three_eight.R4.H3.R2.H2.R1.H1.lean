import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H2_R1
import Mathlib

/-! The rooted seventeen-pair branch with link size ≤ 2. The weighted
pair counts and relabeling are reused from the R(3,8) rooted support work.
The stored relabelings and resolution steps were generated for this range
and are replayed by the Lean kernel. -/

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

def layer0 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2,3}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {1,2,3,4}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {0}, {0,1,2,3,4}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.hall {1,2} 0x0], [], 0, 0⟩,
 ⟨![{0,1,2,3,4,5,6}, {0}, {1}, {2}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 3 9,
    .hall {2,3,4} 0x200000000000,
    .hall {2,5,7,9} 0x8000000000000,
    .hall {3,6,8,9} 0x1000000000000000000], [
  unpack 3 0x2d000500010330004000204800000003,
].flatten, 3, 6⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem layer0_checked : (layer0.all Package.checked) = true := by decide +kernel

def layer1 : List Package := [⟨![{0,1,2,3,4,5,6}, {0}, {1}, {0,2,3}, {1,2}, {1,3}, {2,3}, {1,4}, {2,4}, {3,4}, {0,5}, {1,5}, {2,5}, {3,5}, {4,5}, {0,6}, {1,6}, {2,6}, {3,6}, {4,6}, {5,6}], [.triangle 2 8 13,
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
private theorem layer1_checked : (layer1.all Package.checked) = true := by decide +kernel
def layers : Fin 2 → List Package := ![layer0, layer1]

private theorem layers_checked (k : Fin 2) :
    ((layers k).all Package.checked) = true := by
  fin_cases k
  · exact layer0_checked
  · exact layer1_checked

private def layerIndex (p : Fin 12) : Fin 2 :=
  ⟨p.val / 8, by omega⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem in_range : ∀ p : Fin 12, p.val % 8 < (layers (layerIndex p)).length := by
  decide +kernel

def package (p : Fin 12) : Package :=
  (layers (layerIndex p)).get ⟨p.val % 8, in_range p⟩

theorem package_checked (p : Fin 12) : (package p).checked = true := by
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

def keep : Fin 6 → Bool := ![false, true, false, false, false, false]

def unpackLabels (value : Nat) (a : Fin 7) : Fin 7 :=
  ⟨((value >>> (3 * a.val)) &&& 7) % 7, Nat.mod_lt _ (by decide)⟩

private def unpackMoves (value : Nat) : Fin 12 × (Fin 7 → Fin 7) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21) :=
  (⟨(value &&& 511) % 12, Nat.mod_lt _ (by decide)⟩,
   fun a => ⟨((value >>> (9 + 3 * a.val)) &&& 7) % 7, Nat.mod_lt _ (by decide)⟩,
   fun i => ⟨((value >>> (30 + 5 * i.val)) &&& 31) % 21, Nat.mod_lt _ (by decide)⟩,
   fun i => ⟨((value >>> (135 + 5 * i.val)) &&& 31) % 21, Nat.mod_lt _ (by decide)⟩)

set_option maxHeartbeats 3000000 in
private def lookup0 (key : Nat) : Nat :=
  0

set_option maxHeartbeats 3000000 in
private def lookup1 (key : Nat) : Nat :=
  if key<1045 then if key<269 then if key<150 then if key<141 then if key<135 then if key<130 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1000 else if key<132 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1001 else 0xa4e508bdcd5b1493a0a620c4105272845ee6ad8a49d053106208358ca001 else if key<136 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1002 else if key<139 then 0xa4e128bdcb6b1474a0a430c4105271849ee62daa41d2431462083585a001 else 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899002 else if key<144 then if key<142 then 0xa4e3093dcc5b5483a48628c4105270945ee5b58a3a50521862083588b002 else if key<143 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1003 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1004 else if key<147 then 0xa42728bd6e6b1472912830c410525184ded62dca3152441c62083531a001 else if key<149 then 0xa467283d8e6ad483112728c41052519c1ed6396a324a821c620835519002 else 0xa467093d8e5b548218e928c41052509c5ed5b98a2a4c722062083550b002 else if key<157 then if key<154 then if key<151 then 0xa4a7183dae62d493150720c41052538c1ed7316a498a8390620835711003 else if key<153 then 0xa4a7183dae62d493150720c41052538c1ed7316a498a8390620835711004 else 0xa461393d8b73544418e548c41052309c9ec5b9aa220c72a4620835463002 else if key<155 then 0xa4a3383dac72d464950438c4105233941ec7356a418893946208356a1003 else if key<156 then 0xa4a3383dac72d464950438c4105233941ec7356a418893946208356a1004 else 0xa4a309bdac5b9462a48838c4105213945eb7358a3948941862083568c003 else if key<257 then if key<158 then 0xa4a309bdac5b9462a48838c4105213945eb7358a3948941862083568c004 else if key<159 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1005 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1006 else if key<260 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1001 else if key<264 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1007 else 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e6214620835899007 else if key<537 then if key<513 then if key<281 then if key<272 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1008 else if key<277 then 0xa467283d8e6ad483112728c41052519c1ed6396a324a821c620835519007 else 0xa4a7183dae62d493150720c41052538c1ed7316a498a8390620835711008 else if key<284 then 0xa4a3383dac72d464950438c4105233941ec7356a418893946208356a1008 else if key<285 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d1009 else 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d100a else if key<523 then if key<514 then 0xa4e508bdcd5b1493a0a62086105272845ee6ad8a49d053104308358ca001 else if key<520 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1007 else 0xa4e3093dcc5b5483a48628c4105270945ee5b58a3a50521862083588b007 else if key<528 then 0xa4e508bdcd5b1493a0a620c4105272845ee6ad8a49d053106208358ca008 else if key<531 then 0xa467093d8e5b548218e928c41052509c5ed5b98a2a4c722062083550b007 else 0xa4a708bdae5b149298e820c4105253845ed72d8a494c741062083570a008 else if key<921 then if key<897 then if key<538 then 0xa4a309bdac5b9462a48838c4105213945eb7358a3948941862083568c008 else if key<539 then 0xa4e508bdcd5b1493a0a620c4105272845ee6ad8a49d053106208358ca009 else 0xa4e508bdcd5b1493a0a620c4105272845ee6ad8a49d053106208358ca00a else if key<904 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1002 else if key<912 then 0xa4e128bdcb6b1474a0a43086105271849ee62daa41d2431443083585a008 else 0xa42728bd6e6b14729128308610525184ded62dca3152441c43083531a008 else if key<1028 then if key<1025 then 0xa4e5183dcd62d4941cc520c41052728c1ee6b16a4a0e62906208358d100b else if key<1026 then 0xa4e128bdcb6b1474a0a43086105271849ee62daa41d2431443083585a001 else 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899007 else if key<1040 then if key<1031 then 0xa4e3093dcc5b5483a4862886105270945ee5b58a3a50521843083588b007 else 0xa4e128bdcb6b1474a0a430c4105271849ee62daa41d2431462083585a008 else if key<1043 then 0xa461393d8b73544418e548c41052309c9ec5b9aa220c72a4620835463007 else 0xa4a138bdab73145498e440c4105233849ec72daa410c7494620835662008 else if key<2436 then if key<1808 then if key<1429 then if key<1409 then if key<1046 then 0xa4a119bdab639453248740c41052138c9eb731aa390a8498620835654008 else if key<1047 then 0xa4e128bdcb6b1474a0a430c4105271849ee62daa41d2431462083585a009 else 0xa4e128bdcb6b1474a0a430c4105271849ee62daa41d2431462083585a00a else if key<1412 then 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e6214430835899002 else if key<1424 then 0xa4e508bdcd5b1493a0a62086105272845ee6ad8a49d053104308358ca008 else 0xa42538bd6d7314539126408610523284dec6adca3110549c4308352e2008 else if key<1680 then if key<1665 then 0xa4e3283dcc6ad4849cc428c4105271941ee6356a424e621462083589900b else if key<1666 then 0xa4e3093dcc5b5483a4862886105270945ee5b58a3a50521843083588b002 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1008 else if key<1683 then 0xa42519bd6d6394521cc940861052128cdeb6b1ca290e64a04308352d4008 else if key<1793 then 0xa467283d8e6ad483112728861052519c1ed6396a324a821c43083551900b else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1003 else if key<2055 then if key<2049 then if key<1921 then 0xa42728bd6e6b14729128308610525184ded62dca3152441c43083531a009 else if key<1936 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1004 else 0xa42728bd6e6b14729128308610525184ded62dca3152441c43083531a00a else if key<2050 then 0xa42728bd6e6b14729128308610525184ded62dca3152441c43083531a001 else if key<2052 then 0xa467283d8e6ad483112728861052519c1ed6396a324a821c430835519007 else 0xa467093d8e5b548218e928861052509c5ed5b98a2a4c722043083550b007 else if key<2061 then if key<2056 then 0xa42728bd6e6b1472912830c410525184ded62dca3152441c62083531a008 else if key<2059 then 0xa461393d8b73544418e548861052309c9ec5b9aa220c72a4430835463007 else 0xa42538bd6d731453912640c410523284dec6adca3110549c6208352e2008 else if key<2063 then if key<2062 then 0xa42519bd6d6394521cc940c41052128cdeb6b1ca290e64a06208352d4008 else 0xa42728bd6e6b1472912830c410525184ded62dca3152441c62083531a009 else if key<2433 then 0xa42728bd6e6b1472912830c410525184ded62dca3152441c62083531a00a else 0xa467283d8e6ad483112728861052519c1ed6396a324a821c430835519002 else if key<3202 then if key<2699 then if key<2689 then if key<2440 then 0xa4a708bdae5b149298e82086105253845ed72d8a494c741043083570a008 else if key<2445 then 0xa4a138bdab73145498e44086105233849ec72daa410c7494430835662008 else 0xa467283d8e6ad483112728c41052519c1ed6396a324a821c62083551900b else if key<2690 then 0xa467093d8e5b548218e928861052509c5ed5b98a2a4c722043083550b002 else if key<2696 then 0xa4a7183dae62d493150720861052538c1ed7316a498a8390430835711008 else 0xa4a119bdab639453248740861052138c9eb731aa390a8498430835654008 else if key<2945 then if key<2817 then 0xa4e3283dcc6ad4849cc42886105271941ee6356a424e621443083589900b else if key<2824 then 0xa4a7183dae62d493150720861052538c1ed7316a498a8390430835711003 else 0xa4e128bdcb6b1474a0a43086105271849ee62daa41d2431443083585a009 else if key<2952 then 0xa4a7183dae62d493150720861052538c1ed7316a498a8390430835711004 else if key<3201 then 0xa4e128bdcb6b1474a0a43086105271849ee62daa41d2431443083585a00a else 0xa461393d8b73544418e548861052309c9ec5b9aa220c72a4430835463002 else if key<3460 then if key<3329 then if key<3204 then 0xa4a3383dac72d46495043886105233941ec7356a418893944308356a1008 else if key<3207 then 0xa4a309bdac5b9462a4883886105213945eb7358a3948941843083568c008 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d100b else if key<3332 then 0xa4a3383dac72d46495043886105233941ec7356a418893944308356a1003 else if key<3457 then 0xa4e508bdcd5b1493a0a62086105272845ee6ad8a49d053104308358ca009 else 0xa4a3383dac72d46495043886105233941ec7356a418893944308356a1004 else if key<3713 then if key<3585 then 0xa4e508bdcd5b1493a0a62086105272845ee6ad8a49d053104308358ca00a else if key<3586 then 0xa4a309bdac5b9462a4883886105213945eb7358a3948941843083568c003 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1009 else if key<3841 then if key<3714 then 0xa4a309bdac5b9462a4883886105213945eb7358a3948941843083568c004 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d100a else if key<3969 then 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1005 else 0xa4e5183dcd62d4941cc520861052728c1ee6b16a4a0e62904308358d1006

set_option maxHeartbeats 3000000 in
private def lookup2 (key : Nat) : Nat :=
  0

set_option maxHeartbeats 3000000 in
private def lookup3 (key : Nat) : Nat :=
  0

set_option maxHeartbeats 3000000 in
private def lookup4 (key : Nat) : Nat :=
  0

set_option maxHeartbeats 3000000 in
private def lookup5 (key : Nat) : Nat :=
  0

def lookups (k : Fin 6) (key : Nat) : Fin 12 × (Fin 7 → Fin 7) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21) :=
  unpackMoves (![lookup0, lookup1, lookup2, lookup3, lookup4, lookup5] k key)

private def missingBlock0 (key : Nat) : Fin 6 × Nat :=
  if key<32841 then if key<1097 then if key<1035 then (1, 0x1ac688) else if key<1091 then (1, 0x1a5688) else (1, 0x1a3a88) else if key<32779 then if key<1098 then (1, 0x1a3548) else (1, 0x1a3468) else if key<32835 then (1, 0x135688) else (1, 0x133a88) else if key<33802 then if key<33795 then if key<32842 then (1, 0x133548) else (1, 0x133468) else if key<33801 then (1, 0x11ea88) else (1, 0x11e548) else if key<33858 then if key<33857 then (1, 0x11e468) else (1, 0x11ad48) else if key<33864 then (1, 0x11ac68) else (1, 0x11a3a8)

def missingMove (key : Nat) : Fin 6 × Nat :=
  missingBlock0 key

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
    ∀ T U : ↥((available k).powerset), keep k = true → admissible k T U → extrasOK k T U := by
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
  keep info.1 = true ∧ Function.Injective (unpackLabels info.2) ∧ (unpackLabels info.2) 0 = 0 ∧
    c.image (fun S => S.image (unpackLabels info.2)) = missing info.1

private instance (m : Finset (Fin 21)) : Decidable (orient m) := by
  unfold orient Function.Injective
  infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 38000000 in
theorem orient_all (i : Fin 21) :
    ∀ j k l : Fin 21, i.val < j.val → j.val < k.val → k.val < l.val →
      
      (link (({i,j,k,l} : Finset (Fin 21)).image pairTable)).card ≤ 2 →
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
    (kept : keep k = true)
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
  have data := extraEntries k t u kept ⟨noneT,notPairT,noneU,notPairU,sum,room⟩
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
    (m4 : M.card = 4) (h : fit M) (hs : (link M).card ≤ 2) :
    ∃ k : Fin 6, ∃ σ : Equiv.Perm (Fin 7), keep k = true ∧ σ 0 = 0 ∧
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
  have hs' : (link (({i,j,k,l} : Finset (Fin 21)).image pairTable)).card ≤ 2 := by rwa [iEq,eq]
  have data := orient_all i j k l ij jk kl hs' fit'
  rw [iEq] at data
  let info := missingMove (∑ j ∈ I, 1 <<< j.val)
  obtain ⟨hkeep,hinj,h0,he⟩ := (show keep info.1 = true ∧ Function.Injective (unpackLabels info.2) ∧ (unpackLabels info.2) 0 = 0 ∧
    (I.image pairTable).image (fun S => S.image (unpackLabels info.2)) = missing info.1 from data)
  refine ⟨info.1, Equiv.ofBijective (unpackLabels info.2) ⟨hinj, Finite.surjective_of_injective hinj⟩, hkeep, h0, ?_⟩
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

private theorem map_link (P : Fin 21 → Finset (Fin 7)) (σ : Equiv.Perm (Fin 7)) (a : Fin 7) :
    pairLinks (fun i => (P i).map σ.toEmbedding) (σ a) = (pairLinks P a).map σ.toEmbedding := by
  classical
  ext b
  let x := σ.symm b
  have xb : σ x = b := σ.apply_symm_apply b
  rw [← xb]
  change _ ↔ σ.toEmbedding x ∈ _
  rw [Finset.mem_map']
  simp only [pairLinks, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨nx,i,e⟩
    refine ⟨fun h => nx (congrArg σ h),i,Finset.map_injective σ.toEmbedding ?_⟩
    simpa only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding] using e
  · rintro ⟨nx,i,e⟩
    refine ⟨fun h => nx (σ.injective h),i,?_⟩
    simp only [e, Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding]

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
    (range : (pairLinks P 0).card ≤ 2)
    (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) : False := by
  classical
  have inj := pair_injective17 G P tri dis hall 0 z hz (by omega)
  obtain ⟨M,m4,msub,im⟩ := pair_missing P cnt inj
  have compatible := fit_of_link_bound G P M im z hz tri dis hall
  have mr : (link M).card ≤ 2 := by rwa [link_eq P M im]
  obtain ⟨k,σ,kept,e0,mapped⟩ := orient_missing M msub m4 compatible mr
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
    (normalized_impossible k T U kept tx0 tx uy0 uy tc)

theorem root_exactly17_le_two (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (tri : G.CliqueFree 3) (hmin : ∀ i, 1 ≤ (P i).card) (sum : (∑ i, (P i).card) ≤ 49)
    (v z : Fin 21) (hv : P v = univ) (a : Fin 7) (ha : P z = {a}) (range : (pairLinks P a).card ≤ 2) (cnt : (pairRows P).card = 17)
    (dis : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) : False := by
  classical
  let σ : Equiv.Perm (Fin 7) := Equiv.swap a 0
  let Q (i : Fin 21) := (P i).map σ.toEmbedding
  have q0 : Q v = univ := by simp [Q,hv]
  have qz : Q z = {0} := by simp [Q,ha,σ]
  have moved := map_link P σ a
  rw [show σ a = 0 by simp [σ]] at moved
  have qr : (pairLinks Q 0).card ≤ 2 := by rwa [moved,card_map]
  have countQ : pairRows Q = pairRows P := by ext i; simp [pairRows_mem,Q]
  apply OMA.Ramsey38.RootedH2.relabel G P Q tri dis hall σ.toEmbedding (Function.Embedding.refl _) (fun _ => rfl)
  intro H ht hd hh
  exact centered H Q ht (fun i => by simpa [Q] using hmin i) (by simpa [Q] using sum)
    v z q0 qz (countQ.symm ▸ cnt) qr hd hh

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
theorem singleton_exactly_seventeen_le_two (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (tri : F.CliqueFree 3) (noSeven : Fᶜ.CliqueFree 7)
    (hmin : ∀ i, 1 ≤ (A i).card)
    (linked : ∃ (z : Fin 20) (a : Fin 7), A z = {a} ∧
      (univ.filter (fun b : Fin 7 => b ≠ a ∧ ∃ i : Fin 20, A i = {a,b})).card ≤ 2)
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
  obtain ⟨z,a,ha,range⟩ := linked
  have hEq : pairLinks P a = univ.filter (fun b : Fin 7 => b ≠ a ∧ ∃ i : Fin 20, A i = {a,b}) := by
    ext b
    simp only [pairLinks, mem_filter, mem_univ, true_and]
    refine and_congr_right (fun nb => ?_)
    constructor
    · rintro ⟨i,eq⟩
      cases i using Fin.cases with
      | zero =>
        have cs : (univ : Finset (Fin 7)).card = ({a,b} : Finset (Fin 7)).card := congrArg Finset.card eq
        rw [card_univ,Fintype.card_fin,card_pair nb.symm] at cs
        omega
      | succ i => exact ⟨i,eq⟩
    · rintro ⟨i,eq⟩
      exact ⟨i.succ,eq⟩
  have qr : (pairLinks P a).card ≤ 2 := hEq.symm ▸ range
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
  apply Singleton17.root_exactly17_le_two (withRoot F) P (withRoot_triangle F tri) sizes total
    0 z.succ rfl a ha qr (cardEq.symm ▸ many) dis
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

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R2_H2_R1.H1 := OMA.Ramsey38.Singleton.singleton_exactly_seventeen_le_two
