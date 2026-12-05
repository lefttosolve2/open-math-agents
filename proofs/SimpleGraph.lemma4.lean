import FormalConjectures.Paper.DegreeSequencesTriangleFree

/-!
# Extending a triangle-free graph by one bridge

The new vertices form a bipartite graph with degree multiplicity three.
A single bridge joins this graph to the selected vertex of the original graph.
-/

namespace OMA

open SimpleGraph Finset

def q1 {n : ℕ} (left right : Fin 4 × Fin n) : Prop :=
  (left.1 = right.1 ∧ left.2.rev ≤ right.2) ∨
  (left.1 = 2 ∧ right.1 ≠ 2) ∨
  (left.1 = 3 ∧ right.1 ≠ 3) ∨
  (left.1 < 2 ∧ right.1 = 3)

def q2 (n : ℕ) : SimpleGraph ((Fin 4 × Fin n) ⊕ (Fin 4 × Fin n)) where
  Adj
    | .inl u, .inr v => q1 u v
    | .inr v, .inl u => q1 u v
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
  loopless := ⟨by rintro (a | a) <;> exact id⟩

lemma q3 {n : ℕ} (i : Fin n) :
    (univ.filter fun j : Fin n ↦ i ≤ j).card = n - (i : ℕ) := by
  simpa only [filter_le_eq_Ici] using Fin.card_Ici i

def q4 (b : Fin 4) : ℕ :=
  if b < 2 then 1 else 3

def q5 (b : Fin 4) : ℕ :=
  if b < 2 then 2 else if b = 2 then 1 else 3

lemma q6 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    G.degree i = ∑ j : V, if G.Adj i j then 1 else 0 := by
  simpa using G.degree_eq_sum_if_adj (R := ℕ) i

lemma q7 {n : ℕ} [DecidableRel (q2 n).Adj]
    (b : Fin 4) (i : Fin n) :
    (q2 n).degree (.inl (b, i)) = q4 b * n + (i : ℕ) + 1 := by
  rw [q6 (q2 n), Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  fin_cases b <;>
    simp [Fin.sum_univ_four, q2, q1, q4, q3, Fin.val_rev] <;> omega

lemma q8 {n : ℕ} [DecidableRel (q2 n).Adj]
    (b : Fin 4) (i : Fin n) :
    (q2 n).degree (.inr (b, i)) = q5 b * n + (i : ℕ) + 1 := by
  have h (j : Fin n) : j.rev ≤ i ↔ i.rev ≤ j := Fin.rev_le_iff
  rw [q6 (q2 n), Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  fin_cases b <;>
    simp [Fin.sum_univ_four, q2, q1, q5, h, q3, Fin.val_rev] <;> omega

lemma q9 (n base d : ℕ) :
    (∑ i : Fin n, if base + (i : ℕ) + 1 = d then 1 else 0) =
      if base < d ∧ d ≤ base + n then 1 else 0 := by
  rw [Fintype.sum_ite_eq_ite_exists _ (by
    intro i j hi hj
    exact Fin.ext (by omega))]
  have range : (∃ i : Fin n, base + (i : ℕ) + 1 = d) ↔ base < d ∧ d ≤ base + n := by
    constructor
    · rintro ⟨i, hi⟩
      have := i.isLt
      omega
    · intro h
      exact ⟨⟨d - base - 1, by omega⟩, by dsimp; omega⟩
  simp only [range]

lemma q10 {n : ℕ} [DecidableRel (q2 n).Adj] (d : ℕ) :
    countDegreeK (q2 n) d =
      (if n < d ∧ d ≤ n + n then 3 else 0) +
      (if 2 * n < d ∧ d ≤ 2 * n + n then 2 else 0) +
      (if 3 * n < d ∧ d ≤ 3 * n + n then 3 else 0) := by
  unfold countDegreeK
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [q7, q8, q9,
    Fin.sum_univ_four, q4, q5]
  norm_num
  split_ifs <;> omega

lemma q11 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : countDegreeK G d = 3) (hBound : ∀ e, countDegreeK G e ≤ 3) :
    degreeSequenceMultiplicity G = 3 := by
  let ds := degreeSequence G
  have hCount (e : ℕ) : ds.count e = countDegreeK G e := by
    simp [ds, degreeSequence, ← Multiset.coe_count, Multiset.count_map,
      countDegreeK, ← Finset.filter_val, Finset.card_val, eq_comm]
  have hdMem : d ∈ ds := List.count_pos_iff.mp (by rw [hCount, hd]; decide)
  have hMax : (ds.map (fun e ↦ ds.count e)).max? = some 3 := by
    refine List.max?_eq_some_iff.mpr ⟨List.mem_map.mpr ⟨d, hdMem, (hCount d).trans hd⟩, ?_⟩
    intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    simpa [hCount] using hBound a
  change ((ds.map (fun e ↦ ds.count e)).max?).getD 0 = 3
  simp [hMax]


lemma q12 (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False := by
  classical
  constructor
  · intro h a b c hab hbc hca
    exact h {a,b,c} (is3Clique_triple_iff.mpr ⟨hab,hca.symm,hbc⟩)
  · intro h s hs
    obtain ⟨a,b,c,hab,hac,hbc,-⟩ := is3Clique_iff.mp hs
    exact h a b c hab hbc hac.symm

def q13 {A B : Type*} (G : SimpleGraph A) (J : SimpleGraph B)
    (v : A) (w : B) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inr a, .inr b => J.Adj a b
    | .inl a, .inr b => a = v ∧ b = w
    | .inr b, .inl a => a = v ∧ b = w
  symm := ⟨fun a b h => by cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (a|b); exact G.irrefl; exact J.irrefl⟩

lemma q14 {A B : Type*} {G : SimpleGraph A} {J : SimpleGraph B}
    (hg : G.CliqueFree 3) (hj : J.CliqueFree 3) (v : A) (w : B) :
    (q13 G J v w).CliqueFree 3 := by
  rw [q12] at hg hj ⊢
  intro a b c hab hbc hca
  cases a <;> cases b <;> cases c <;>
    simp only [q13] at hab hbc hca
  all_goals first | exact hg _ _ _ hab hbc hca | exact hj _ _ _ hab hbc hca |
    grind [G.irrefl, J.irrefl]

lemma q15 (n : ℕ) : (q2 n).CliqueFree 3 := by
  rw [q12]
  intro a b c hab hbc hca
  cases a <;> cases b <;> cases c <;> simp_all [q2]

lemma q16 {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (G : SimpleGraph A) (J : SimpleGraph B) (v : A) (w : B)
    [DecidableRel G.Adj] [DecidableRel (q13 G J v w).Adj] (a : A) :
    (q13 G J v w).degree (.inl a) = G.degree a + if a = v then 1 else 0 := by
  rw [q6 (q13 G J v w), Fintype.sum_sum_type, q6 G]
  congr 1
  · exact Finset.sum_congr rfl fun b _ => by
      by_cases h : G.Adj a b <;> simp_all [q13]
  · by_cases h : a = v <;> simp [q13, h]


end OMA

open OMA SimpleGraph Finset

theorem OMA.solution : type_of% @SimpleGraph.lemma4 := by
  intro A _ _ G _ _ hG a
  classical
  let n := 2 * Fintype.card A
  let : Nonempty A := ⟨a⟩
  have hn : 0 < n := Nat.mul_pos (by decide) Fintype.card_pos
  let A' := ULift (Fin (Fintype.card A))
  let label : A ≃ A' := (Fintype.equivFin A).trans Equiv.ulift.symm
  let G' := G.comap label.symm
  let relabel : G' ≃g G := Iso.comap label.symm G
  let hDecG' : DecidableRel G'.Adj := Classical.decRel _
  let B := (Fin 4 × Fin n) ⊕ (Fin 4 × Fin n)
  let J : SimpleGraph B := q2 n
  let w : B := .inl (0, ⟨0, hn⟩)
  let H : SimpleGraph (A' ⊕ B) := q13 G' J (label a) w
  let hDecJ : DecidableRel J.Adj := Classical.decRel _
  let hDecH : DecidableRel H.Adj := Classical.decRel _
  let i : G ↪g H := {
    toEmbedding := label.toEmbedding.trans Function.Embedding.inl
    map_rel_iff' := by
      intro x y
      change G.Adj (label.symm (label x)) (label.symm (label y)) ↔ G.Adj x y
      simp }
  have hDegree (b : A) : G'.degree (label b) = G.degree b := by
    have h := (relabel.degree_eq (label b)).symm
    change G'.degree (label b) = G.degree (label.symm (label b)) at h
    rwa [label.symm_apply_apply] at h

  refine ⟨A' ⊕ B, inferInstance, H, hDecH, i, q14 (CliqueFree.comap relabel.isContained hG)
    (q15 n) (label a) w, ?_, ?_, ?_⟩
  · change H.degree (.inl (label a)) = G.degree a + 1
    rw [q16, hDegree]
    simp
  · intro b hb
    change H.degree (.inl (label b)) = G.degree b
    rw [q16, hDegree]
    simp [hb]
  · let K := H.induce (Set.compl (Set.range i))
    have outside : Set.compl (Set.range i) = Set.range (Sum.inr : B → A' ⊕ B) := by
      change (Set.range (Sum.inl ∘ label))ᶜ = _
      rw [label.surjective.range_comp, Set.compl_range_inl]
    let e : B ≃ ↥(Set.compl (Set.range i)) := (Equiv.ofInjective (Sum.inr : B → A' ⊕ B) Sum.inr_injective).trans
      (Equiv.setCongr outside.symm)
    let iso : J ≃g K := { toEquiv := e, map_rel_iff' := Iff.rfl }
    have hDeg (a : B) : J.degree a = K.degree (e a) := (iso.degree_eq a).symm
    have hCount (d : ℕ) : countDegreeK J d = countDegreeK K d := by
      simp only [countDegreeK, Finset.card_filter]
      apply Fintype.sum_equiv e
      intro a
      rw [hDeg]
    change degreeSequenceMultiplicity K = 3 ∧ n ≤ K.minDegree
    constructor
    · refine q11 K (d := n + 1) ?_ ?_
      · rw [← hCount, q10]
        split_ifs <;> omega
      · intro d
        rw [← hCount, q10]
        split_ifs <;> omega
    · let : Nonempty ↥(Set.compl (Set.range i)) := ⟨e w⟩
      apply K.le_minDegree_of_forall_le_degree
      intro a
      by_contra! h
      have pos : 0 < countDegreeK K (K.degree a) :=
        card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      rw [← hCount, q10] at pos
      split_ifs at pos <;> omega
