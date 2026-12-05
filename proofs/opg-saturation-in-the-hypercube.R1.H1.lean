import OMAReductions.R_opg_saturation_in_the_hypercube_R1
import Mathlib

namespace HypSatProof

open SimpleGraph OMA.S_opg_saturation_in_the_hypercube

abbrev V2 := Fin 2 → Bool
abbrev V3 := Fin 3 → Bool

lemma q4 {P : V2 → Prop} (h : ∀ a b : Bool, P ![a, b]) (x : V2) : P x := by
  have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  rw [hx]; exact h _ _

lemma q5 {P : V3 → Prop} (h : ∀ a b c : Bool, P ![a, b, c]) (x : V3) : P x := by
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  rw [hx]; exact h _ _ _

lemma forall_m12 {P : (Fin 12 → Bool) → Prop}
    (h : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool,
      P ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]) (m : Fin 12 → Bool) : P m := by
  have hm : m = ![m 0, m 1, m 2, m 3, m 4, m 5, m 6, m 7, m 8, m 9, m 10, m 11] := by
    funext i; fin_cases i <;> rfl
  rw [hm]; exact h _ _ _ _ _ _ _ _ _ _ _ _

lemma q6 {α β : Type} [Finite β] {A : SimpleGraph α} {B : SimpleGraph β}
    (h : A.IsContained B) : A.edgeSet.ncard ≤ B.edgeSet.ncard := by
  obtain ⟨f⟩ := h
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective _ f.mapEdgeSet.injective

lemma q7 {V : Type} [Finite V] (F : SimpleGraph V) (u v : V) :
    (F ⊔ edge u v).edgeSet.ncard ≤ F.edgeSet.ncard + 1 := by
  rw [edgeSet_sup]
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  have hsub : (edge u v).edgeSet ⊆ {s(u, v)} := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_edgeSet, edge_adj] at he
      rcases he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Set.mem_singleton _
      · exact Sym2.eq_swap
  calc (edge u v).edgeSet.ncard ≤ ({s(u, v)} : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = 1 := Set.ncard_singleton _

lemma q8 {V : Type} [Fintype V] (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    sat G G = G.edgeSet.ncard - 1 := by
  have hcard : (G.deleteEdges {s(u, v)}).edgeSet.ncard = G.edgeSet.ncard - 1 := by
    rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem (by exact huv)]
  have hpos : 1 ≤ G.edgeSet.ncard := by
    have : ({s(u, v)} : Set (Sym2 V)).ncard ≤ G.edgeSet.ncard :=
      Set.ncard_le_ncard (by intro e he; rw [Set.mem_singleton_iff] at he; subst he; exact huv)
        (Set.toFinite _)
    rwa [Set.ncard_singleton] at this
  have hmem : G.edgeSet.ncard - 1 ∈
      {k | ∃ F : SimpleGraph V, IsSaturated G G F ∧ F.edgeSet.ncard = k} := by
    refine ⟨G.deleteEdges {s(u, v)}, ⟨deleteEdges_le _, ?_, ?_⟩, hcard⟩
    · intro h
      have := q6 h
      omega
    · intro x y hxy hn
      apply IsContained.of_le
      intro a b hab
      rw [sup_adj]
      by_cases hF : (G.deleteEdges {s(u, v)}).Adj a b
      · exact Or.inl hF
      · right
        simp only [deleteEdges_adj, Set.mem_singleton_iff, not_and, not_not] at hn hF
        have h1 := hn hxy
        have h2 := hF hab
        rw [edge_adj]
        refine ⟨?_, hab.ne⟩
        rw [← h1, Sym2.eq_iff] at h2
        exact h2
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro k ⟨F, ⟨_, hnot, hsat⟩, rfl⟩
  obtain ⟨a, b, hab, hn⟩ : ∃ a b, G.Adj a b ∧ ¬F.Adj a b := by
    by_contra hc
    push Not at hc
    exact hnot (IsContained.of_le fun a b h => hc a b h)
  have h1 := q6 (hsat a b hab hn)
  have h2 := q7 F a b
  omega

lemma q9 {V : Type} {k : ℕ} (G : SimpleGraph V) (a b : Fin k → V)
    (p : Fin k → Prop)
    (h : ∀ x y, G.Adj x y ↔ ∃ i, p i ∧ (x = a i ∧ y = b i ∨ x = b i ∧ y = a i)) :
    G.edgeSet = (fun i => s(a i, b i)) '' {i | p i} := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    rw [mem_edgeSet, h]
    simp only [Set.mem_image, Set.mem_ofPred_eq, Sym2.eq_iff]
    constructor
    · rintro ⟨i, hp, hi⟩
      exact ⟨i, hp, by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    · rintro ⟨i, hp, hi⟩
      exact ⟨i, hp, by rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩

def vt : Fin 8 → V3 := ![![false, false, false], ![true, false, false], ![false, true, false],
  ![true, true, false], ![false, false, true], ![true, false, true], ![false, true, true],
  ![true, true, true]]
def ia : Fin 12 → Fin 8 := ![0, 2, 4, 6, 0, 1, 4, 5, 0, 1, 2, 3]
def ib : Fin 12 → Fin 8 := ![1, 3, 5, 7, 2, 3, 6, 7, 4, 5, 6, 7]
def ea (i : Fin 12) : V3 := vt (ia i)
def eb (i : Fin 12) : V3 := vt (ib i)

lemma q10 : ∀ a b c a' b' c' : Bool,
    (![a, b, c] ≠ ![a', b', c'] ∧ (hammingDist ![a, b, c] ![a', b', c'] = 1 ∨
      hammingDist ![a', b', c'] ![a, b, c] = 1)) ↔
    ∃ i, (![a, b, c] = ea i ∧ ![a', b', c'] = eb i ∨ ![a, b, c] = eb i ∧ ![a', b', c'] = ea i) := by
  decide

lemma q11 (x y : V3) :
    (hypercube 3).Adj x y ↔ ∃ i, (x = ea i ∧ y = eb i ∨ x = eb i ∧ y = ea i) := by
  simp only [hypercube, fromRel_adj]
  revert x y
  exact q5 fun a b c => q5 fun a' b' c' => q10 a b c a' b' c'

def c2 : Fin 4 → V2 := ![![false, false], ![true, false], ![true, true], ![false, true]]

lemma q12 : ∀ a b a' b' : Bool,
    (![a, b] ≠ ![a', b'] ∧
      (hammingDist ![a, b] ![a', b'] = 1 ∨ hammingDist ![a', b'] ![a, b] = 1)) ↔
    ∃ i : Fin 4, True ∧
      (![a, b] = c2 i ∧ ![a', b'] = c2 (i + 1) ∨ ![a, b] = c2 (i + 1) ∧ ![a', b'] = c2 i) := by
  decide

lemma q13 (x y : V2) : (hypercube 2).Adj x y ↔
    ∃ i : Fin 4, True ∧ (x = c2 i ∧ y = c2 (i + 1) ∨ x = c2 (i + 1) ∧ y = c2 i) := by
  simp only [hypercube, fromRel_adj]
  revert x y
  exact q4 fun a b => q4 fun a' b' => q12 a b a' b'

lemma q14 : ∀ i j : Fin 4,
    (c2 i = c2 j ∧ c2 (i + 1) = c2 (j + 1) ∨ c2 i = c2 (j + 1) ∧ c2 (i + 1) = c2 j) → i = j := by
  decide

lemma q15 : Function.Injective fun i : Fin 4 => s(c2 i, c2 (i + 1)) :=
  fun i j h => q14 i j (Sym2.eq_iff.1 h)

lemma q16 : (hypercube 2).edgeSet.ncard = 4 := by
  rw [q9 _ c2 (fun i => c2 (i + 1)) (fun _ => True) q13,
    Set.ncard_image_of_injective _ q15]
  simp

lemma q17 : ∀ i j : Fin 12,
    (ea i = ea j ∧ eb i = eb j ∨ ea i = eb j ∧ eb i = ea j) → i = j := by
  decide

lemma q18 : Function.Injective fun i : Fin 12 => s(ea i, eb i) :=
  fun i j h => q17 i j (Sym2.eq_iff.1 h)

lemma q19 : (hypercube 3).edgeSet.ncard = 12 := by
  rw [q9 _ ea eb (fun _ => True) (fun x y => by rw [q11]; simp only [true_and]),
    Set.ncard_image_of_injective _ q18]
  simp

lemma satQ2Q2 : sat (hypercube 2) (hypercube 2) = 3 := by
  rw [q8 (hypercube 2) ((q13 (c2 0) (c2 1)).2 ⟨0, trivial, Or.inl ⟨rfl, rfl⟩⟩), q16]

lemma q20 (i : Fin 12) : (hypercube 3).Adj (ea i) (eb i) :=
  (q11 _ _).2 ⟨i, Or.inl ⟨rfl, rfl⟩⟩

lemma satQ3Q3 : sat (hypercube 3) (hypercube 3) = 11 := by
  rw [q8 (hypercube 3) (q20 0), q19]

lemma q21 {F : SimpleGraph V3} (hF : F ≤ hypercube 3) (x y : V3) :
    F.Adj x y ↔ ∃ i, F.Adj (ea i) (eb i) ∧ (x = ea i ∧ y = eb i ∨ x = eb i ∧ y = ea i) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (q11 x y).1 (hF h)
    refine ⟨i, ?_, hi⟩
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm
  · rintro ⟨i, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact h
    · exact h.symm

noncomputable def mk (F : SimpleGraph V3) (i : Fin 12) : Bool :=
  @decide (F.Adj (ea i) (eb i)) (Classical.propDecidable _)

lemma q22 (F : SimpleGraph V3) (i : Fin 12) : mk F i = true ↔ F.Adj (ea i) (eb i) := by
  unfold mk; exact @decide_eq_true_iff _ (Classical.propDecidable _)

def q23 (m : Fin 12 → Bool) : ℕ := (Finset.univ.filter fun i => m i = true).card

lemma q24 {F : SimpleGraph V3} (hF : F ≤ hypercube 3) : F.edgeSet.ncard = q23 (mk F) := by
  rw [q9 F ea eb (fun i => F.Adj (ea i) (eb i)) (q21 hF),
    Set.ncard_image_of_injective _ q18, q23, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [q22]

def q25 : Fin 6 → Fin 4 → Fin 12 := ![![4, 6, 8, 10], ![5, 7, 9, 11], ![0, 2, 8, 9],
  ![1, 3, 10, 11], ![0, 1, 4, 5], ![2, 3, 6, 7]]

def q26 (m : Fin 12 → Bool) : Bool := decide (∃ j : Fin 6, ∀ t : Fin 4, m (q25 j t) = true)

def q27 : Fin 6 → V2 → V3 := ![fun x => ![false, x 0, x 1], fun x => ![true, x 0, x 1],
  fun x => ![x 0, false, x 1], fun x => ![x 0, true, x 1], fun x => ![x 0, x 1, false],
  fun x => ![x 0, x 1, true]]

lemma q28 : ∀ j : Fin 6, ∀ a b a' b' : Bool,
    q27 j ![a, b] = q27 j ![a', b'] → ![a, b] = ![a', b'] := by
  decide

lemma q29 (j : Fin 6) : Function.Injective (q27 j) := by
  intro x y h
  exact q4 (P := fun x => ∀ y, q27 j x = q27 j y → x = y)
    (fun a b => q4 (P := fun y => q27 j ![a, b] = q27 j y → ![a, b] = y)
      (fun a' b' => q28 j a b a' b')) x y h

lemma q30 : ∀ j : Fin 6, ∀ i : Fin 4, ∃ t : Fin 4,
    (q27 j (c2 i) = ea (q25 j t) ∧ q27 j (c2 (i + 1)) = eb (q25 j t)) ∨
    (q27 j (c2 i) = eb (q25 j t) ∧ q27 j (c2 (i + 1)) = ea (q25 j t)) := by
  decide

abbrev onEdge (e : Fin 12) (q q' : Fin 8) : Prop := ia e = q ∧ ib e = q' ∨ ia e = q' ∧ ib e = q

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
lemma q31 : ∀ q0 q1 q2 q3 : Fin 8, (∃ i, onEdge i q0 q1) → (∃ i, onEdge i q1 q2) →
    (∃ i, onEdge i q2 q3) → (∃ i, onEdge i q3 q0) → q0 ≠ q2 → q1 ≠ q3 →
    ∃ j : Fin 6, ∀ t : Fin 4, onEdge (q25 j t) q0 q1 ∨ onEdge (q25 j t) q1 q2 ∨
      onEdge (q25 j t) q2 q3 ∨ onEdge (q25 j t) q3 q0 := by
  decide +kernel

lemma q32 : ∀ q q' : Fin 8, vt q = vt q' → q = q' := by decide

lemma q33 : ∀ a b c : Bool, ∃ q, vt q = ![a, b, c] := by decide

lemma q34 (x : V3) : ∃ q, vt q = x := q5 (P := fun x => ∃ q, vt q = x) q33 x

lemma q35 {q q' : Fin 8} (h : (hypercube 3).Adj (vt q) (vt q')) : ∃ i, onEdge i q q' := by
  obtain ⟨i, hi⟩ := (q11 _ _).1 h
  refine ⟨i, ?_⟩
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨q32 (ia i) q h1.symm, q32 (ib i) q' h2.symm⟩
  · exact Or.inr ⟨q32 (ia i) q' h2.symm, q32 (ib i) q h1.symm⟩

lemma q36 {F : SimpleGraph V3} {e : Fin 12} {q q' : Fin 8} (h : onEdge e q q')
    (hadj : F.Adj (vt q) (vt q')) : mk F e = true := by
  rw [q22]
  show F.Adj (vt (ia e)) (vt (ib e))
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hadj
  · rw [h1, h2]; exact hadj.symm

lemma q37 {F : SimpleGraph V3} (hF : F ≤ hypercube 3) :
    (hypercube 2).IsContained F ↔ q26 (mk F) = true := by
  rw [q26, decide_eq_true_iff]
  constructor
  · rintro ⟨f⟩
    have hA : ∀ k : Fin 4, F.Adj (f (c2 k)) (f (c2 (k + 1))) := fun k =>
      f.toHom.map_adj ((q13 _ _).2 ⟨k, trivial, Or.inl ⟨rfl, rfl⟩⟩)
    obtain ⟨q0, h0⟩ := q34 (f (c2 0))
    obtain ⟨q1, h1⟩ := q34 (f (c2 1))
    obtain ⟨q2, h2⟩ := q34 (f (c2 2))
    obtain ⟨q3, h3⟩ := q34 (f (c2 3))
    have e01 : F.Adj (vt q0) (vt q1) := by rw [h0, h1]; exact hA 0
    have e12 : F.Adj (vt q1) (vt q2) := by rw [h1, h2]; exact hA 1
    have e23 : F.Adj (vt q2) (vt q3) := by rw [h2, h3]; exact hA 2
    have e30 : F.Adj (vt q3) (vt q0) := by rw [h3, h0]; exact hA 3
    have n02 : q0 ≠ q2 := by
      rintro rfl
      have := f.injective (h0.symm.trans h2)
      exact absurd this (by decide)
    have n13 : q1 ≠ q3 := by
      rintro rfl
      have := f.injective (h1.symm.trans h3)
      exact absurd this (by decide)
    obtain ⟨j, hj⟩ := q31 q0 q1 q2 q3 (q35 (hF e01)) (q35 (hF e12))
      (q35 (hF e23)) (q35 (hF e30)) n02 n13
    refine ⟨j, fun t => ?_⟩
    rcases hj t with h | h | h | h
    · exact q36 h e01
    · exact q36 h e12
    · exact q36 h e23
    · exact q36 h e30
  · rintro ⟨j, hj⟩
    refine ⟨⟨⟨q27 j, fun {x y} hxy => ?_⟩, q29 j⟩⟩
    obtain ⟨i, -, hi⟩ := (q13 x y).1 hxy
    obtain ⟨t, ht⟩ := q30 j i
    have hE := (q22 F (q25 j t)).1 (hj t)
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hE
      · rw [h1, h2]; exact hE.symm
    · rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hE.symm
      · rw [h1, h2]; exact hE

def q38 (m : Fin 12 → Bool) (i0 : Fin 12) : Fin 12 → Bool := fun i => m i || decide (i = i0)

lemma q39 : ∀ i i0 : Fin 12,
    ((ea i = ea i0 ∧ eb i = eb i0 ∨ ea i = eb i0 ∧ eb i = ea i0) ∧ ea i ≠ eb i) ↔ i = i0 := by
  decide

lemma q40 : ∀ i : Fin 12, ea i ≠ eb i := by decide

lemma q41 {F : SimpleGraph V3} (hF : F ≤ hypercube 3) (i0 : Fin 12) :
    F ⊔ edge (ea i0) (eb i0) ≤ hypercube 3 := by
  intro a b h
  rw [sup_adj, edge_adj] at h
  rcases h with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
  · exact hF h
  · exact q20 i0
  · exact (q20 i0).symm

lemma q42 (F : SimpleGraph V3) (i0 : Fin 12) :
    mk (F ⊔ edge (ea i0) (eb i0)) = q38 (mk F) i0 := by
  funext i
  rw [Bool.eq_iff_iff, q22, q38, Bool.or_eq_true, q22, decide_eq_true_iff, sup_adj,
    edge_adj, q39]

def q43 (m : Fin 12 → Bool) : Bool :=
  !q26 m && decide (∀ i, m i = false → q26 (q38 m i) = true)

lemma q44 (m : Fin 12 → Bool) : q43 m = true ↔
    (q26 m = false ∧ ∀ i, m i = false → q26 (q38 m i) = true) := by
  simp [q43]

lemma q45 {F : SimpleGraph V3} (hF : F ≤ hypercube 3) :
    IsSaturated (hypercube 3) (hypercube 2) F ↔ q43 (mk F) = true := by
  unfold IsSaturated
  rw [q37 hF, q44]
  constructor
  · rintro ⟨-, hn, hs⟩
    refine ⟨by simpa using hn, fun i hi => ?_⟩
    have hna : ¬F.Adj (ea i) (eb i) := fun h => by simp [(q22 F i).2 h] at hi
    rw [← q42, ← q37 (q41 hF i)]
    exact hs _ _ (q20 i) hna
  · rintro ⟨hn, hs⟩
    refine ⟨hF, by rw [hn]; exact Bool.false_ne_true, fun u v huv hna => ?_⟩
    obtain ⟨i, hi⟩ := (q11 u v).1 huv
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [q37 (q41 hF i), q42]
      exact hs i (Bool.eq_false_iff.2 fun h => hna ((q22 F i).1 h))
    · rw [edge_comm, q37 (q41 hF i), q42]
      exact hs i (Bool.eq_false_iff.2 fun h => hna ((q22 F i).1 h).symm)

lemma q46 : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool,
    q43 ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] = true →
      8 ≤ q23 ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11] := by
  decide +kernel

lemma q47 (m : Fin 12 → Bool) (h : q43 m = true) : 8 ≤ q23 m :=
  forall_m12 (P := fun m => q43 m = true → 8 ≤ q23 m) q46 m h

def w : Fin 12 → Bool :=
  ![false, true, true, false, true, true, true, true, true, true, false, false]

def F0 : SimpleGraph V3 := SimpleGraph.fromRel fun x y => ∃ i, w i = true ∧ x = ea i ∧ y = eb i

lemma q48 : F0 ≤ hypercube 3 := by
  intro x y h
  rw [F0, fromRel_adj] at h
  rcases h.2 with ⟨i, -, rfl, rfl⟩ | ⟨i, -, rfl, rfl⟩
  · exact q20 i
  · exact (q20 i).symm

lemma q49 : mk F0 = w := by
  funext i
  rw [Bool.eq_iff_iff, q22, F0, fromRel_adj]
  constructor
  · rintro ⟨-, ⟨k, hk, h1, h2⟩ | ⟨k, hk, h1, h2⟩⟩
    · rwa [(q39 i k).1 ⟨Or.inl ⟨h1, h2⟩, q40 i⟩]
    · rwa [(q39 i k).1 ⟨Or.inr ⟨h2, h1⟩, q40 i⟩]
  · intro h
    exact ⟨q40 i, Or.inl ⟨i, h, rfl, rfl⟩⟩

lemma q50 : q43 w = true := by decide

lemma q51 : q23 w = 8 := by decide

lemma satQ3Q2 : sat (hypercube 3) (hypercube 2) = 8 := by
  have hmem : 8 ∈ {k | ∃ F : SimpleGraph V3,
      IsSaturated (hypercube 3) (hypercube 2) F ∧ F.edgeSet.ncard = k} := by
    refine ⟨F0, (q45 q48).2 ?_, ?_⟩
    · rw [q49]; exact q50
    · rw [q24 q48, q49, q51]
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro k ⟨F, hs, rfl⟩
  rw [q24 hs.1]
  exact q47 (mk F) ((q45 hs.1).1 hs)

end HypSatProof

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1.H1 :=
  ⟨HypSatProof.satQ2Q2, HypSatProof.satQ3Q2, HypSatProof.satQ3Q3⟩
