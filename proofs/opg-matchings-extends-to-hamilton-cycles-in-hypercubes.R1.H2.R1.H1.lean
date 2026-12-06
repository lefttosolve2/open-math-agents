import OMAReductions.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R1

-- Step opg-matchings-extends-to-hamilton-cycles-in-hypercubes.R1.H2.R1.H1
-- Credit: @markgoho

open OMA.S_opg_matchings_extends_to_hamilton_cycles_in_hypercubes
open OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R1

namespace OMA.HypercubeMatching

section ListToWalk

variable {V : Type*} {G : SimpleGraph V}

/-- Last element of `a :: xs`, definitionally recursive. -/
def lastEl : V → List V → V
  | a, [] => a
  | _, b :: xs => lastEl b xs

lemma lastEl_append_singleton (a c : V) : ∀ (xs : List V), lastEl a (xs ++ [c]) = c
  | [] => rfl
  | b :: xs => lastEl_append_singleton b c xs

/-- Build a walk from a non-empty chain `a :: xs`. -/
def walkOfChain : ∀ (a : V) (xs : List V),
    List.IsChain G.Adj (a :: xs) → G.Walk a (lastEl a xs)
  | _, [], _ => SimpleGraph.Walk.nil
  | _, b :: xs, h =>
    SimpleGraph.Walk.cons (List.isChain_cons_cons.mp h).1
      (walkOfChain b xs (List.isChain_cons_cons.mp h).2)

lemma walkOfChain_support : ∀ (a : V) (xs : List V) (h : List.IsChain G.Adj (a :: xs)),
    (walkOfChain a xs h).support = a :: xs
  | _, [], _ => rfl
  | a, b :: xs, h => by
    change (SimpleGraph.Walk.cons (List.isChain_cons_cons.mp h).1
      (walkOfChain b xs (List.isChain_cons_cons.mp h).2)).support = a :: b :: xs
    rw [SimpleGraph.Walk.support_cons, walkOfChain_support]

lemma walkOfChain_edges_mem_of_getElem :
    ∀ (a : V) (xs : List V) (h : List.IsChain G.Adj (a :: xs)) (i : ℕ)
      (hi : i + 1 < (a :: xs).length),
      s((a :: xs)[i], (a :: xs)[i + 1]) ∈ (walkOfChain a xs h).edges
  | _, [], _, _, hi => by simp at hi
  | a, b :: xs, h, 0, _ => by
    change s(a, b) ∈ (SimpleGraph.Walk.cons (List.isChain_cons_cons.mp h).1
      (walkOfChain b xs (List.isChain_cons_cons.mp h).2)).edges
    simp
  | a, b :: xs, h, i + 1, hi => by
    change s((b :: xs)[i]'(by simp at hi ⊢; omega), (b :: xs)[i + 1]'(by simp at hi ⊢; omega)) ∈
      (SimpleGraph.Walk.cons (List.isChain_cons_cons.mp h).1
        (walkOfChain b xs (List.isChain_cons_cons.mp h).2)).edges
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
    right
    exact walkOfChain_edges_mem_of_getElem b xs (List.isChain_cons_cons.mp h).2 i (by simpa using hi)

lemma walkOfChain_edges_length :
    ∀ (a : V) (xs : List V) (h : List.IsChain G.Adj (a :: xs)),
      (walkOfChain a xs h).edges.length = xs.length
  | _, [], _ => rfl
  | a, b :: xs, h => by
    change (SimpleGraph.Walk.cons (List.isChain_cons_cons.mp h).1
      (walkOfChain b xs (List.isChain_cons_cons.mp h).2)).edges.length = (b :: xs).length
    rw [SimpleGraph.Walk.edges_cons, List.length_cons, List.length_cons, walkOfChain_edges_length]

lemma walkOfChain_edges_getElem :
    ∀ (a : V) (xs : List V) (h : List.IsChain G.Adj (a :: xs)) (i : ℕ)
      (hi : i < xs.length),
      (walkOfChain a xs h).edges[i]'(by rw [walkOfChain_edges_length]; exact hi) =
        s((a :: xs)[i]'(by simp; omega), (a :: xs)[i + 1]'(by simp; omega))
  | _, [], _, _, hi => by simp at hi
  | a, b :: xs, h, 0, _ => by
    change (SimpleGraph.Walk.cons (List.isChain_cons_cons.mp h).1
      (walkOfChain b xs (List.isChain_cons_cons.mp h).2)).edges[0] = s(a, b)
    simp
  | a, b :: xs, h, i + 1, hi => by
    have hlen_e : (SimpleGraph.Walk.cons (List.isChain_cons_cons.mp h).1
        (walkOfChain b xs (List.isChain_cons_cons.mp h).2)).edges.length = (b :: xs).length := by
      rw [SimpleGraph.Walk.edges_cons, List.length_cons, List.length_cons, walkOfChain_edges_length]
    change (SimpleGraph.Walk.cons (List.isChain_cons_cons.mp h).1
      (walkOfChain b xs (List.isChain_cons_cons.mp h).2)).edges[i + 1]'(by rw [hlen_e]; exact hi) =
        s((b :: xs)[i]'(by simp at hi ⊢; omega), (b :: xs)[i + 1]'(by simp at hi ⊢; omega))
    simp only [SimpleGraph.Walk.edges_cons, List.getElem_cons_succ]
    exact walkOfChain_edges_getElem b xs (List.isChain_cons_cons.mp h).2 i (by simpa using hi)

lemma walk_tail_support {u : V} (q : G.Walk u u) (hq : q ≠ SimpleGraph.Walk.nil) :
    q.tail.support = q.support.tail := by
  cases q with
  | nil => exact (hq rfl).elim
  | cons _ _ => simp

/-- A Nodup list `L` of all vertices of `V` (with `3 ≤ |V|`) that forms a cyclic chain
in `G` yields a `SimpleGraph.Walk.IsHamiltonianCycle` whose edge list contains every
consecutive pair of `L` (including wraparound). -/
lemma hamCycle_of_list [Fintype V] [DecidableEq V] (L : List V)
    (hnd : L.Nodup) (hlen : L.length = Fintype.card V) (h3 : 3 ≤ L.length)
    (hchain : ∀ i : ℕ, (hi : i < L.length) →
      G.Adj L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle ∧
      ∀ i : ℕ, (hi : i < L.length) →
        s(L[i], L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∈ p.edges := by
  cases L with
  | nil => simp at h3
  | cons a xs =>
    have hLlen : (a :: xs).length = xs.length + 1 := rfl
    have hxs_len : 2 ≤ xs.length := by simp at h3; omega
    have hfull_chain : List.IsChain G.Adj (a :: (xs ++ [a])) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_cons, List.length_append, List.length_nil] at hi
      have hci := hchain i (by simp; omega)
      have hl1 : (a :: (xs ++ [a]))[i]'(by simp; omega) = (a :: xs)[i]'(by simp; omega) := by
        cases i with
        | zero => rfl
        | succ k =>
          simp only [List.getElem_cons_succ]
          rw [List.getElem_append_left (by omega)]
      have hl2 : (a :: (xs ++ [a]))[i + 1]'(by simp; omega) =
          (a :: xs)[(i + 1) % (a :: xs).length]'(Nat.mod_lt _ (by simp)) := by
        by_cases hlt : i + 1 < (a :: xs).length
        · simp only [Nat.mod_eq_of_lt hlt, List.getElem_cons_succ]
          rw [List.getElem_append_left (by simp at hlt; omega)]
        · have heq : i + 1 = xs.length + 1 := by simp at hlt; omega
          have hmod : (i + 1) % (a :: xs).length = 0 := by
            rw [hLlen, heq, Nat.mod_self]
          simp only [hmod, List.getElem_cons_zero, List.getElem_cons_succ]
          rw [List.getElem_append_right (by omega)]
          have hsub : i - xs.length = 0 := by omega
          simp [hsub]
      rw [hl1, hl2]
      exact hci
    have hlast : lastEl a (xs ++ [a]) = a := lastEl_append_singleton a a xs
    let p0 : G.Walk a (lastEl a (xs ++ [a])) := walkOfChain a (xs ++ [a]) hfull_chain
    let p : G.Walk a a := p0.copy rfl hlast
    have hp_supp : p.support = a :: (xs ++ [a]) := by
      simp [p, p0, walkOfChain_support]
    have hp_edges : p.edges = p0.edges := by simp [p]
    have hp_ne : p ≠ SimpleGraph.Walk.nil := by
      intro hnil
      have hlen_s := congrArg List.length hp_supp
      rw [hnil] at hlen_s
      simp at hlen_s
    have hperm : (xs ++ [a]).Perm (a :: xs) := by
      simp [List.perm_append_singleton]
    have htail_nd : p.support.tail.Nodup := by
      rw [hp_supp, List.tail_cons]
      exact hperm.nodup_iff.mpr hnd
    have htail_ham : p.tail.IsHamiltonian := by
      intro v
      have hts : p.tail.support = xs ++ [a] := by
        rw [walk_tail_support p hp_ne, hp_supp, List.tail_cons]
      rw [hts, hperm.count_eq]
      have hmem : v ∈ a :: xs := by
        have hfin : (a :: xs).toFinset = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [List.toFinset_card_of_nodup hnd, hlen]
        have hv : v ∈ (a :: xs).toFinset := hfin ▸ Finset.mem_univ v
        exact List.mem_toFinset.mp hv
      exact List.count_eq_one_of_mem hnd hmem
    have hedges_nd : p.edges.Nodup := by
      rw [hp_edges, List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [Fin.mk.injEq]
      dsimp only at hij
      rw [walkOfChain_edges_length] at hi hj
      simp only [List.length_append, List.length_singleton] at hi hj
      change (walkOfChain a (xs ++ [a]) hfull_chain).edges[i]'(by rw [walkOfChain_edges_length]; simp; omega) =
        (walkOfChain a (xs ++ [a]) hfull_chain).edges[j]'(by rw [walkOfChain_edges_length]; simp; omega) at hij
      rw [walkOfChain_edges_getElem a (xs ++ [a]) hfull_chain i (by simp; omega),
          walkOfChain_edges_getElem a (xs ++ [a]) hfull_chain j (by simp; omega)] at hij
      have hidx : ∀ k (hk : k ≤ xs.length + 1),
          (a :: (xs ++ [a]))[k]'(by simp; omega) =
            (a :: xs)[k % (xs.length + 1)]'(Nat.mod_lt _ (by omega)) := by
        intro k hk
        by_cases hlt : k < xs.length + 1
        · simp only [Nat.mod_eq_of_lt hlt]
          cases k with
          | zero => rfl
          | succ m =>
            simp only [List.getElem_cons_succ]
            rw [List.getElem_append_left (by omega)]
        · have heq : k = xs.length + 1 := by omega
          subst heq
          simp only [Nat.mod_self, List.getElem_cons_zero, List.getElem_cons_succ]
          rw [List.getElem_append_right le_rfl]
          simp
      rw [hidx i (by omega), hidx (i + 1) (by omega),
          hidx j (by omega), hidx (j + 1) (by omega)] at hij
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hsym := Sym2.eq_iff.mp hij
      rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hm : i % (xs.length + 1) = j % (xs.length + 1) := by
          have := hinj (a₁ := ⟨i % (xs.length + 1), Nat.mod_lt _ (by omega)⟩)
            (a₂ := ⟨j % (xs.length + 1), Nat.mod_lt _ (by omega)⟩) h1
          simpa using this
        rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hm
        exact hm
      · have hm1 : i % (xs.length + 1) = (j + 1) % (xs.length + 1) := by
          have := hinj (a₁ := ⟨i % (xs.length + 1), Nat.mod_lt _ (by omega)⟩)
            (a₂ := ⟨(j + 1) % (xs.length + 1), Nat.mod_lt _ (by omega)⟩) h1
          simpa using this
        have hm2 : (i + 1) % (xs.length + 1) = j % (xs.length + 1) := by
          have := hinj (a₁ := ⟨(i + 1) % (xs.length + 1), Nat.mod_lt _ (by omega)⟩)
            (a₂ := ⟨j % (xs.length + 1), Nat.mod_lt _ (by omega)⟩) h2
          simpa using this
        rw [Nat.mod_eq_of_lt hi] at hm1
        rw [Nat.mod_eq_of_lt hj] at hm2
        by_cases hj1 : j + 1 < xs.length + 1
        · rw [Nat.mod_eq_of_lt hj1] at hm1
          rw [hm1] at hm2
          by_cases hj2 : j + 1 + 1 < xs.length + 1
          · rw [Nat.mod_eq_of_lt hj2] at hm2; omega
          · have : j + 1 + 1 = xs.length + 1 := by omega
            rw [this, Nat.mod_self] at hm2; omega
        · have hj_eq : j = xs.length := by omega
          rw [hj_eq, Nat.mod_self] at hm1
          rw [hm1, Nat.mod_eq_of_lt (by omega)] at hm2
          omega
    refine ⟨a, p, ⟨⟨⟨⟨hedges_nd⟩, hp_ne⟩, htail_nd⟩, htail_ham⟩, ?_⟩
    intro i hi
    rw [hp_edges]
    have hmem := walkOfChain_edges_mem_of_getElem a (xs ++ [a]) hfull_chain i (by simp at hi ⊢; omega)
    have hl1 : (a :: (xs ++ [a]))[i]'(by simp at hi ⊢; omega) = (a :: xs)[i]'hi := by
      cases i with
      | zero => rfl
      | succ k =>
        simp only [List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp at hi; omega)]
    have hl2 : (a :: (xs ++ [a]))[i + 1]'(by simp at hi ⊢; omega) =
        (a :: xs)[(i + 1) % (a :: xs).length]'(Nat.mod_lt _ (by simp)) := by
      by_cases hlt : i + 1 < (a :: xs).length
      · simp only [Nat.mod_eq_of_lt hlt, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp at hlt; omega)]
      · have heq : i + 1 = xs.length + 1 := by simp at hi hlt; omega
        have hmod : (i + 1) % (a :: xs).length = 0 := by rw [hLlen, heq, Nat.mod_self]
        simp only [hmod, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [List.getElem_append_right (by omega)]
        have hsub : i - xs.length = 0 := by omega
        simp [hsub]
    rwa [hl1, hl2] at hmem

end ListToWalk

section HypercubeBasics

lemma hypercube_adj_iff {d : ℕ} (x y : Fin d → Bool) :
    (hypercube d).Adj x y ↔ hammingDist x y = 1 := by
  simp only [hypercube, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [hammingDist_comm] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    subst heq
    simp at h

/-- Coordinate permutation induces a graph isomorphism of `hypercube d`. -/
def hypercubeIso {d : ℕ} (e : Fin d ≃ Fin d) :
    hypercube d ≃g hypercube d where
  toFun x := x ∘ e.symm
  invFun y := y ∘ e
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp
  map_rel_iff' := by
    intro x y
    simp only [hypercube_adj_iff, hammingDist]
    have hcard : (Finset.univ.filter fun i : Fin d => x (e.symm i) ≠ y (e.symm i)).card =
        (Finset.univ.filter fun j : Fin d => x j ≠ y j).card := by
      refine Finset.card_bij (fun i _ => e.symm i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h
        exact e.symm.injective h
      · intro j hj
        refine ⟨e j, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa using hj
    exact ⟨fun h => hcard ▸ h, fun h => hcard.symm ▸ h⟩

/-- Any subset `S` of `Fin d` with `S.card ≤ 3` (and `3 ≤ d`) can be mapped into `{0, 1, 2}`
by a permutation of `Fin d`. -/
lemma exists_coord_perm_of_card_le_three {d : ℕ} (hd : 3 ≤ d) (S : Finset (Fin d))
    (hS : S.card ≤ 3) :
    ∃ e : Fin d ≃ Fin d, ∀ i ∈ S, (e i).val < 3 := by
  let T : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => i.val < 3)
  have hTcard : T.card = 3 := by
    have hbij : T.card = (Finset.univ : Finset (Fin 3)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _
        refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, ?_⟩
        ext; rfl
    simpa using hbij
  have hsub_le : S.card ≤ T.card := by omega
  obtain ⟨U, hSU, hUcard⟩ : ∃ U : Finset (Fin d), S ⊆ U ∧ U.card = 3 := by
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq (s := Sᶜ) (n := 3 - S.card)
      (by rw [Finset.card_compl, Fintype.card_fin]; omega)
    refine ⟨S ∪ W, Finset.subset_union_left, ?_⟩
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hxw =>
      (Finset.mem_compl.mp (hWsub hxw)) hx), hWcard]
    omega
  have hUc : Uᶜ.card = Tᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hUcard, hTcard]
  have e1 : ↥U ≃ ↥T := Fintype.equivOfCardEq (by simp [hUcard, hTcard])
  have e2 : ↥(Uᶜ : Finset (Fin d)) ≃ ↥(Tᶜ : Finset (Fin d)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hUc])
  let e : Fin d ≃ Fin d :=
    { toFun := fun i => if h : i ∈ U then (e1 ⟨i, h⟩).val
        else (e2 ⟨i, Finset.mem_compl.mpr h⟩).val
      invFun := fun j => if h : j ∈ T then (e1.symm ⟨j, h⟩).val
        else (e2.symm ⟨j, Finset.mem_compl.mpr h⟩).val
      left_inv := fun i => by
        by_cases h : i ∈ U
        · simp only [dif_pos h, (e1 ⟨i, h⟩).property, dif_pos]
          exact congrArg Subtype.val (e1.symm_apply_apply ⟨i, h⟩)
        · have hnot : (e2 ⟨i, Finset.mem_compl.mpr h⟩).val ∉ T :=
            Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr h⟩).property
          simp only [dif_neg h, dif_neg hnot]
          exact congrArg Subtype.val (e2.symm_apply_apply ⟨i, Finset.mem_compl.mpr h⟩)
      right_inv := fun j => by
        by_cases h : j ∈ T
        · simp only [dif_pos h, (e1.symm ⟨j, h⟩).property, dif_pos]
          exact congrArg Subtype.val (e1.apply_symm_apply ⟨j, h⟩)
        · have hnot : (e2.symm ⟨j, Finset.mem_compl.mpr h⟩).val ∉ U :=
            Finset.mem_compl.mp (e2.symm ⟨j, Finset.mem_compl.mpr h⟩).property
          simp only [dif_neg h, dif_neg hnot]
          exact congrArg Subtype.val (e2.apply_symm_apply ⟨j, Finset.mem_compl.mpr h⟩) }
  refine ⟨e, fun i hi => ?_⟩
  have hiU : i ∈ U := hSU hi
  have hmemT : e i ∈ T := by
    change (if h : i ∈ U then (e1 ⟨i, h⟩).val else _) ∈ T
    rw [dif_pos hiU]
    exact (e1 ⟨i, hiU⟩).property
  exact (Finset.mem_filter.mp hmemT).2

/-- Helper for prepending a Bool coordinate to `Fin k → Bool`. -/
def bcons {k : ℕ} (b : Bool) (u : Fin k → Bool) : Fin (k + 1) → Bool :=
  Fin.cons (α := fun _ => Bool) b u

lemma bcons_injective {k : ℕ} (b : Bool) : Function.Injective (bcons (k := k) b) := by
  intro x y h
  funext i
  have := congrFun h i.succ
  simpa [bcons] using this

lemma hammingDist_bcons_same {k : ℕ} (b : Bool) (u v : Fin k → Bool) :
    hammingDist (bcons b u) (bcons b v) = hammingDist u v := by
  simp only [hammingDist, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp [bcons]

lemma hammingDist_bcons_diff {k : ℕ} (b₁ b₂ : Bool) (hb : b₁ ≠ b₂) (u : Fin k → Bool) :
    hammingDist (bcons b₁ u) (bcons b₂ u) = 1 := by
  simp only [hammingDist, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp [bcons, hb]

/-- Gray code on `Fin k → Bool`. -/
def gray : (k : ℕ) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k + 1 => (gray k).map (bcons false) ++ (gray k).reverse.map (bcons true)

lemma gray_length (k : ℕ) : (gray k).length = 2 ^ k := by
  induction k with
  | zero => simp [gray]
  | succ k ih =>
    simp [gray, ih, pow_succ]
    omega

lemma gray_nodup (k : ℕ) : (gray k).Nodup := by
  induction k with
  | zero => simp [gray]
  | succ k ih =>
    simp only [gray, List.nodup_append]
    refine ⟨ih.map (bcons_injective false), (List.nodup_reverse.mpr ih).map (bcons_injective true), ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_map] at hx hy
    obtain ⟨u, _, rfl⟩ := hx
    obtain ⟨v, _, rfl⟩ := hy
    have h0 := congrFun hxy 0
    simp [bcons] at h0

lemma gray_head {k : ℕ} :
    (gray k)[0]'(by rw [gray_length]; positivity) = fun _ => false := by
  induction k with
  | zero => funext i; exact i.elim0
  | succ k ih =>
    simp only [gray]
    rw [List.getElem_append_left (by simp [gray_length])]
    simp only [List.getElem_map]
    rw [ih]
    funext i
    cases i using Fin.cases <;> simp [bcons]

lemma gray_last_succ (m : ℕ) :
    (gray (m + 1))[2 ^ (m + 1) - 1]'(by rw [gray_length]; exact Nat.sub_lt (by positivity) Nat.one_pos) =
      bcons true (fun _ => false) := by
  simp only [gray]
  have hlen1 : ((gray m).map (bcons false)).length = 2 ^ m := by simp [gray_length]
  have hpos : 0 < 2 ^ m := by positivity
  rw [List.getElem_append_right (by rw [hlen1, pow_succ]; omega)]
  simp only [List.getElem_map, List.getElem_reverse]
  have hidx : (gray m).length - 1 - (2 ^ (m + 1) - 1 - ((gray m).map (bcons false)).length) = 0 := by
    rw [gray_length, hlen1, pow_succ]
    omega
  simp only [hidx, gray_head]

lemma gray_isChain (k : ℕ) :
    List.IsChain (fun u v : Fin k → Bool => hammingDist u v = 1) (gray k) := by
  induction k with
  | zero => simp [gray]
  | succ m ih =>
    simp only [gray]
    rw [List.isChain_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_map]
      exact ih.imp (fun u v h => by simpa [hammingDist_bcons_same] using h)
    · rw [List.isChain_map]
      have ih_rev : List.IsChain (fun u v : Fin m → Bool => hammingDist u v = 1) (gray m).reverse := by
        rw [List.isChain_reverse]
        exact ih.imp (fun u v h => by rwa [hammingDist_comm])
      exact ih_rev.imp (fun u v h => by simpa [hammingDist_bcons_same] using h)
    · intro x hx y hy
      rw [List.getLast?_map] at hx
      rw [List.head?_map, List.head?_reverse] at hy
      cases hgl : (gray m).getLast? with
      | none => simp [hgl] at hx
      | some w =>
        simp only [hgl, Option.map_some, Option.mem_def, Option.some.injEq] at hx hy
        subst hx; subst hy
        exact hammingDist_bcons_diff false true (by decide) w

lemma gray_cyclic {k : ℕ} (hk : 1 ≤ k) (i : ℕ) (hi : i < (gray k).length) :
    hammingDist (gray k)[i] ((gray k)[(i + 1) % (gray k).length]'(Nat.mod_lt _ (by omega))) = 1 := by
  by_cases hlt : i + 1 < (gray k).length
  · simp only [Nat.mod_eq_of_lt hlt]
    exact (List.isChain_iff_getElem.mp (gray_isChain k)) i hlt
  · have hlen := gray_length k
    have hi_eq : i = 2 ^ k - 1 := by omega
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hmod : (i + 1) % (gray k).length = 0 := by
      rw [hlen, hi_eq, Nat.sub_add_cancel hpos, Nat.mod_self]
    simp only [hmod]
    cases k with
    | zero => omega
    | succ m =>
      have h1 : (gray (m + 1))[i]'hi = bcons true (fun _ => false) := by
        simpa [hi_eq] using gray_last_succ m
      have hfalse : (fun _ : Fin (m + 1) => false) = bcons false (fun _ : Fin m => false) := by
        funext j; cases j using Fin.cases <;> rfl
      rw [h1, gray_head, hfalse]
      exact hammingDist_bcons_diff true false (by decide) (fun _ : Fin m => false)

/-- Rotated Gray code starting at an arbitrary vertex `y0 : Fin k → Bool` (`1 ≤ k`). -/
lemma exists_gray_starting_at {k : ℕ} (hk : 1 ≤ k) (y0 : Fin k → Bool) :
    ∃ Y : List (Fin k → Bool), ∃ hlen : Y.length = 2 ^ k, Y.Nodup ∧
      Y[0]'(by rw [hlen]; positivity) = y0 ∧
      ∀ i : ℕ, (hi : i < Y.length) →
        hammingDist Y[i] (Y[(i + 1) % Y.length]'(Nat.mod_lt _ (by omega))) = 1 := by
  have hlen := gray_length k
  have hnd := gray_nodup k
  have hmem : y0 ∈ gray k := by
    have hfin : (gray k).toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact List.mem_toFinset.mp (hfin ▸ Finset.mem_univ y0)
  obtain ⟨r, hr, hry⟩ := List.getElem_of_mem hmem
  let Y := (gray k).rotate r
  have hYlen : Y.length = 2 ^ k := by simp [Y, hlen]
  have hYnd : Y.Nodup := (List.rotate_perm (gray k) r).nodup_iff.mpr hnd
  have hYget : ∀ j (hj : j < Y.length),
      Y[j]'hj = (gray k)[(j + r) % (gray k).length]'(Nat.mod_lt _ (by omega)) := by
    intro j hj
    exact List.getElem_rotate (l := gray k) (n := r) (k := j) (by simpa [Y] using hj)
  refine ⟨Y, hYlen, hYnd, ?_, ?_⟩
  · rw [hYget 0 (by rw [hYlen]; positivity)]
    simp [Nat.mod_eq_of_lt hr, hry]
  · intro i hi
    rw [hYget i hi, hYget ((i + 1) % Y.length) (Nat.mod_lt _ (by omega))]
    have hmod_eq : ((i + 1) % Y.length + r) % (gray k).length =
        ((i + r) % (gray k).length + 1) % (gray k).length := by
      have hYl : Y.length = (gray k).length := by simp [Y]
      rw [hYl, Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1
      omega
    simp only [hmod_eq]
    exact gray_cyclic hk ((i + r) % (gray k).length) (Nat.mod_lt _ (by omega))

end HypercubeBasics

section BaseCasesAndQ3

/-- Base case `d = 2`: the 4-cycle of `Q_2` contains every edge of `Q_2`. -/
lemma h1_dim2 (M : (hypercube 2).Subgraph) :
    ∃ (a : Fin 2 → Bool) (p : (hypercube 2).Walk a a),
      p.IsHamiltonianCycle ∧ ∀ e ∈ M.edgeSet, e ∈ p.edges := by
  let v0 : Fin 2 → Bool := fun _ => false
  let v1 : Fin 2 → Bool := fun i => if i.val = 0 then false else true
  let v2 : Fin 2 → Bool := fun _ => true
  let v3 : Fin 2 → Bool := fun i => if i.val = 0 then true else false
  let L : List (Fin 2 → Bool) := [v0, v1, v2, v3]
  have hnd : L.Nodup := by decide
  have hlen : L.length = Fintype.card (Fin 2 → Bool) := by decide
  have h3 : 3 ≤ L.length := by decide
  have hchain : ∀ i : ℕ, (hi : i < L.length) →
      (hypercube 2).Adj L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    rw [hypercube_adj_iff]
    have hL : L.length = 4 := rfl
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · change hammingDist v0 v1 = 1; decide
    · change hammingDist v1 v2 = 1; decide
    · change hammingDist v2 v3 = 1; decide
    · simp only [hL]; change hammingDist v3 v0 = 1; decide
  obtain ⟨a, p, hham, hedges⟩ := hamCycle_of_list L hnd hlen h3 hchain
  refine ⟨a, p, hham, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : (hypercube 2).Adj x y := M.adj_sub he
    rw [hypercube_adj_iff] at hadj
    have hcases : ∀ u v : Fin 2 → Bool, hammingDist u v = 1 →
        s(u, v) = s(v0, v1) ∨ s(u, v) = s(v1, v2) ∨ s(u, v) = s(v2, v3) ∨ s(u, v) = s(v3, v0) := by
      decide
    rcases hcases x y hadj with h | h | h | h
    · rw [h]; simpa [L] using hedges 0 (by decide)
    · rw [h]; simpa [L] using hedges 1 (by decide)
    · rw [h]; simpa [L] using hedges 2 (by decide)
    · rw [h]; simpa [L] using hedges 3 (by decide)

/-- Encoding of `Fin 3 → Bool` as `Fin 8`. -/
def toFin8 (x : Fin 3 → Bool) : Fin 8 :=
  ⟨(if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0), by
    split_ifs <;> omega⟩

def ofFin8 (n : Fin 8) : Fin 3 → Bool
  | ⟨0, _⟩ => n.val % 2 == 1
  | ⟨1, _⟩ => (n.val / 2) % 2 == 1
  | ⟨2, _⟩ => n.val / 4 == 1

lemma ofFin8_toFin8 (x : Fin 3 → Bool) : ofFin8 (toFin8 x) = x := by
  revert x; decide

lemma toFin8_ofFin8 (n : Fin 8) : toFin8 (ofFin8 n) = n := by
  revert n; decide

def q3Adj (u v : Fin 8) : Bool :=
  let d := u.val ^^^ v.val
  (d == 1) || (d == 2) || (d == 4)

lemma q3Adj_iff (x y : Fin 3 → Bool) :
    (hypercube 3).Adj x y ↔ q3Adj (toFin8 x) (toFin8 y) = true := by
  rw [hypercube_adj_iff]
  revert x y; decide

lemma q3Adj_ofFin8_iff (u v : Fin 8) :
    (hypercube 3).Adj (ofFin8 u) (ofFin8 v) ↔ q3Adj u v = true := by
  rw [q3Adj_iff, toFin8_ofFin8, toFin8_ofFin8]

def q3Parity (u : Fin 8) : Bool :=
  ((u.val % 2) + ((u.val / 2) % 2) + (u.val / 4)) % 2 == 1

def fin8Xor (u v : Fin 8) : Fin 8 :=
  ⟨(u.val ^^^ v.val) % 8, Nat.mod_lt _ (by omega)⟩

lemma fin8Xor_injective (u : Fin 8) : Function.Injective (fin8Xor u) := by
  intro a b h
  revert u a b h; decide

lemma fin8Xor_zero (u : Fin 8) : fin8Xor u 0 = u := by
  revert u; decide

lemma q3Adj_fin8Xor (u a b : Fin 8) : q3Adj (fin8Xor u a) (fin8Xor u b) = q3Adj a b := by
  revert u a b; decide

lemma q3Parity_fin8Xor_true (u v : Fin 8) (hv : q3Parity v = true) :
    q3Parity (fin8Xor u v) ≠ q3Parity u := by
  revert u v hv; decide

/-- The 12 undirected edges of `Q_3` in canonical order `u < v`. -/
def q3Edges : List (Fin 8 × Fin 8) :=
  [(0, 1), (2, 3), (4, 5), (6, 7),
   (0, 2), (1, 3), (4, 6), (5, 7),
   (0, 4), (1, 5), (2, 6), (3, 7)]

lemma q3Edges_nodup : q3Edges.Nodup := by decide

lemma mem_q3Edges_or_swap {u v : Fin 8} (h : q3Adj u v = true) :
    (u, v) ∈ q3Edges ∨ (v, u) ∈ q3Edges := by
  revert u v h; decide

/-- Bitmask of the two endpoints of an edge. -/
def edgeMask (e : Fin 8 × Fin 8) : ℕ := (1 <<< e.1.val) ||| (1 <<< e.2.val)

/-- Enumerate all matchings contained in `es` disjoint from bitmask `used`. -/
def enumMatchings : List (Fin 8 × Fin 8) → ℕ → List (List (Fin 8 × Fin 8))
  | [], _ => [[]]
  | e :: rest, used =>
    let without := enumMatchings rest used
    if (used &&& edgeMask e) == 0 then
      without ++ (enumMatchings rest (used ||| edgeMask e)).map (e :: ·)
    else
      without

def allQ3Matchings : List (List (Fin 8 × Fin 8)) := enumMatchings q3Edges 0

lemma filter_mem_enumMatchings :
    ∀ (es : List (Fin 8 × Fin 8)) (used : ℕ) (P : Fin 8 × Fin 8 → Bool),
      es.Nodup →
      (∀ e ∈ es, P e = true → (used &&& edgeMask e) = 0) →
      (∀ e₁ ∈ es, ∀ e₂ ∈ es, P e₁ = true → P e₂ = true → e₁ ≠ e₂ →
        (edgeMask e₁ &&& edgeMask e₂) = 0) →
      es.filter P ∈ enumMatchings es used
  | [], _, _, _, _, _ => by simp [enumMatchings]
  | e :: rest, used, P, hnd, hdisj, hmatch => by
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
    have he_not_mem : e ∉ rest := (List.nodup_cons.mp hnd).1
    have hdisj_rest : ∀ e' ∈ rest, P e' = true → (used &&& edgeMask e') = 0 :=
      fun e' he' hp => hdisj e' (List.mem_cons_of_mem e he') hp
    have hmatch_rest : ∀ e₁ ∈ rest, ∀ e₂ ∈ rest, P e₁ = true → P e₂ = true → e₁ ≠ e₂ →
        (edgeMask e₁ &&& edgeMask e₂) = 0 :=
      fun e₁ h₁ e₂ h₂ hp₁ hp₂ hne =>
        hmatch e₁ (List.mem_cons_of_mem e h₁) e₂ (List.mem_cons_of_mem e h₂) hp₁ hp₂ hne
    cases hPe : P e with
    | false =>
      simp only [List.filter_cons, hPe, Bool.false_eq_true, ↓reduceIte, enumMatchings]
      split_ifs
      · exact List.mem_append_left _ (filter_mem_enumMatchings rest used P hnd_rest hdisj_rest hmatch_rest)
      · exact filter_mem_enumMatchings rest used P hnd_rest hdisj_rest hmatch_rest
    | true =>
      have h0 : (used &&& edgeMask e) = 0 := hdisj e (List.mem_cons_self ..) hPe
      simp only [List.filter_cons, hPe, ↓reduceIte, enumMatchings, h0, beq_self_eq_true]
      apply List.mem_append_right
      apply List.mem_map_of_mem
      apply filter_mem_enumMatchings rest (used ||| edgeMask e) P hnd_rest
      · intro e' he' hp'
        have hne : e ≠ e' := fun heq => he_not_mem (heq ▸ he')
        have h1 : (used &&& edgeMask e') = 0 := hdisj_rest e' he' hp'
        have h2 : (edgeMask e &&& edgeMask e') = 0 :=
          hmatch e (List.mem_cons_self ..) e' (List.mem_cons_of_mem e he') hPe hp' hne
        rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_comm _ used, h1,
            Nat.and_comm _ (edgeMask e), h2]
        rfl
      · exact hmatch_rest

lemma edgeMask_and_eq_zero_of_disj {e₁ e₂ : Fin 8 × Fin 8}
    (h1 : e₁.1 ≠ e₂.1) (h2 : e₁.1 ≠ e₂.2) (h3 : e₁.2 ≠ e₂.1) (h4 : e₁.2 ≠ e₂.2) :
    (edgeMask e₁ &&& edgeMask e₂) = 0 := by
  have htb : ∀ (a : Fin 8) (k : ℕ), (1 <<< a.val).testBit k = decide (a.val = k) := by
    intro a k
    rw [Nat.testBit_shiftLeft]
    by_cases h : a.val ≤ k
    · simp only [h, decide_true, Bool.true_and]
      by_cases heq : a.val = k
      · subst heq; simp
      · have hne : k - a.val ≠ 0 := by omega
        simp only [heq, decide_false]
        cases hm : k - a.val with
        | zero => omega
        | succ m => simp [Nat.testBit_succ]
    · simp only [h, decide_false, Bool.false_and]
      have : a.val ≠ k := by omega
      simp [this]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [edgeMask, Nat.testBit_and, Nat.testBit_or, htb, Nat.zero_testBit]
  have hne1 : e₁.1.val ≠ e₂.1.val := Fin.val_ne_of_ne h1
  have hne2 : e₁.1.val ≠ e₂.2.val := Fin.val_ne_of_ne h2
  have hne3 : e₁.2.val ≠ e₂.1.val := Fin.val_ne_of_ne h3
  have hne4 : e₁.2.val ≠ e₂.2.val := Fin.val_ne_of_ne h4
  by_cases h1k : e₁.1.val = k <;> by_cases h2k : e₁.2.val = k <;>
    by_cases h3k : e₂.1.val = k <;> by_cases h4k : e₂.2.val = k <;>
    simp_all

/-- Convert a matching subgraph `M` of `Q_3` to its canonical edge list in `allQ3Matchings`. -/
noncomputable def matchingToListQ3 (M : (hypercube 3).Subgraph) : List (Fin 8 × Fin 8) :=
  letI := Classical.decRel M.Adj
  q3Edges.filter fun e => decide (M.Adj (ofFin8 e.1) (ofFin8 e.2))

lemma matchingToListQ3_mem_all (M : (hypercube 3).Subgraph) (hM : M.IsMatching) :
    matchingToListQ3 M ∈ allQ3Matchings := by
  classical
  unfold matchingToListQ3 allQ3Matchings
  apply filter_mem_enumMatchings q3Edges 0 _ q3Edges_nodup
  · intro e _ _; simp
  · intro e₁ _ e₂ _ hp₁ hp₂ hne
    have ha₁ : M.Adj (ofFin8 e₁.1) (ofFin8 e₁.2) := of_decide_eq_true hp₁
    have ha₂ : M.Adj (ofFin8 e₂.1) (ofFin8 e₂.2) := of_decide_eq_true hp₂
    have huniq : ∀ x y z, M.Adj x y → M.Adj x z → y = z := by
      intro x y z hxy hxz
      obtain ⟨w, _, hw⟩ := hM (M.edge_vert hxy)
      exact (hw y hxy).trans (hw z hxz).symm
    have hne1 : e₁.1 ≠ e₂.1 := by
      intro heq
      have h2 := huniq _ _ _ ha₁ (heq ▸ ha₂)
      have h2' : e₁.2 = e₂.2 := by
        simpa [toFin8_ofFin8] using congrArg toFin8 h2
      exact hne (Prod.ext heq h2')
    have hne2 : e₁.1 ≠ e₂.2 := by
      intro heq
      have h2 := huniq _ _ _ ha₁ (heq ▸ ha₂.symm)
      have h2' : e₁.2 = e₂.1 := by
        simpa [toFin8_ofFin8] using congrArg toFin8 h2
      have hlt : ∀ e ∈ q3Edges, e.1.val < e.2.val := by decide
      have : e₁.1.val < e₁.2.val := hlt e₁ (by assumption)
      have : e₂.1.val < e₂.2.val := hlt e₂ (by assumption)
      omega
    have hne3 : e₁.2 ≠ e₂.1 := by
      intro heq
      have h2 := huniq _ _ _ ha₁.symm (heq ▸ ha₂)
      have h2' : e₁.1 = e₂.2 := by
        simpa [toFin8_ofFin8] using congrArg toFin8 h2
      have hlt : ∀ e ∈ q3Edges, e.1.val < e.2.val := by decide
      have : e₁.1.val < e₁.2.val := hlt e₁ (by assumption)
      have : e₂.1.val < e₂.2.val := hlt e₂ (by assumption)
      omega
    have hne4 : e₁.2 ≠ e₂.2 := by
      intro heq
      have h2 := huniq _ _ _ ha₁.symm (heq ▸ ha₂.symm)
      have h2' : e₁.1 = e₂.1 := by
        simpa [toFin8_ofFin8] using congrArg toFin8 h2
      exact hne (Prod.ext h2' heq)
    exact edgeMask_and_eq_zero_of_disj hne1 hne2 hne3 hne4

lemma mem_matchingToListQ3_of_adj {M : (hypercube 3).Subgraph} {x y : Fin 3 → Bool}
    (hxy : M.Adj x y) :
    (toFin8 x, toFin8 y) ∈ matchingToListQ3 M ∨ (toFin8 y, toFin8 x) ∈ matchingToListQ3 M := by
  classical
  have hadj : q3Adj (toFin8 x) (toFin8 y) = true := (q3Adj_iff x y).mp (M.adj_sub hxy)
  rcases mem_q3Edges_or_swap hadj with h | h
  · left
    simp only [matchingToListQ3, List.mem_filter, decide_eq_true_eq, ofFin8_toFin8]
    exact ⟨h, hxy⟩
  · right
    simp only [matchingToListQ3, List.mem_filter, decide_eq_true_eq, ofFin8_toFin8]
    exact ⟨h, hxy.symm⟩

/-- Check whether `u, v` appear consecutively (in either order) in `p`. -/
def hasAdjPair : List (Fin 8) → Fin 8 → Fin 8 → Bool
  | a :: b :: rest, u, v =>
    ((a == u && b == v) || (a == v && b == u)) || hasAdjPair (b :: rest) u v
  | _, _, _ => false

lemma hasAdjPair_spec : ∀ (p : List (Fin 8)) (u v : Fin 8),
    hasAdjPair p u v = true →
    ∃ i : ℕ, ∃ (hi : i + 1 < p.length), s(p[i]'(by omega), p[i + 1]'hi) = s(u, v)
  | [], _, _, h => by simp [hasAdjPair] at h
  | [_], _, _, h => by simp [hasAdjPair] at h
  | a :: b :: rest, u, v, h => by
    simp only [hasAdjPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hrest
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨0, by simp, Sym2.eq_swap⟩
    · obtain ⟨i, hi, heq⟩ := hasAdjPair_spec (b :: rest) u v hrest
      exact ⟨i + 1, by simpa using hi, heq⟩

def pathContainsEdges (p : List (Fin 8)) (m : List (Fin 8 × Fin 8)) : Bool :=
  m.all fun e => hasAdjPair p e.1 e.2

def cycleContainsEdges (c : List (Fin 8)) (m : List (Fin 8 × Fin 8)) : Bool :=
  m.all fun e => hasAdjPair (c ++ [0]) e.1 e.2

/-- The 6 undirected Hamiltonian cycles of `Q_3` (each starts at `0`). -/
def q3Cycles : List (List (Fin 8)) :=
  [[0, 1, 3, 2, 6, 7, 5, 4],
   [0, 1, 3, 7, 5, 4, 6, 2],
   [0, 1, 5, 4, 6, 7, 3, 2],
   [0, 1, 5, 7, 3, 2, 6, 4],
   [0, 2, 3, 1, 5, 7, 6, 4],
   [0, 2, 6, 7, 3, 1, 5, 4]]

/-- The 18 Hamiltonian paths of `Q_3` starting at `0`. -/
def q3PathsFrom0 : List (List (Fin 8)) :=
  [[0, 1, 3, 2, 6, 7, 5, 4],
   [0, 1, 3, 2, 6, 4, 5, 7],
   [0, 1, 3, 7, 5, 4, 6, 2],
   [0, 1, 5, 4, 6, 7, 3, 2],
   [0, 1, 5, 4, 6, 2, 3, 7],
   [0, 1, 5, 7, 3, 2, 6, 4],
   [0, 2, 3, 1, 5, 4, 6, 7],
   [0, 2, 3, 1, 5, 7, 6, 4],
   [0, 2, 3, 7, 6, 4, 5, 1],
   [0, 2, 6, 7, 3, 1, 5, 4],
   [0, 2, 6, 4, 5, 7, 3, 1],
   [0, 2, 6, 4, 5, 1, 3, 7],
   [0, 4, 5, 7, 6, 2, 3, 1],
   [0, 4, 5, 1, 3, 2, 6, 7],
   [0, 4, 5, 1, 3, 7, 6, 2],
   [0, 4, 6, 7, 5, 1, 3, 2],
   [0, 4, 6, 2, 3, 1, 5, 7],
   [0, 4, 6, 2, 3, 7, 5, 1]]

def q3PathsFrom (u : Fin 8) : List (List (Fin 8)) :=
  q3PathsFrom0.map fun p => p.map (fin8Xor u)

lemma q3Cycles_valid :
    ∀ c ∈ q3Cycles, c.length = 8 ∧ c.Nodup ∧ c.head? = some 0 ∧
      ∀ i : Fin 8, q3Adj (c.getD i.val 0) (c.getD ((i.val + 1) % 8) 0) = true := by
  decide

lemma q3PathsFrom0_valid :
    ∀ p ∈ q3PathsFrom0, p.length = 8 ∧ p.Nodup ∧ p.head? = some 0 ∧
      (∀ x, p.getLast? = some x → q3Parity x = true) ∧
      ∀ i : Fin 7, q3Adj (p.getD i.val 0) (p.getD (i.val + 1) 0) = true := by
  decide

lemma q3_cycle_decide :
    allQ3Matchings.all (fun m => q3Cycles.any (fun c => cycleContainsEdges c m)) = true := by
  decide

lemma q3_step_decide :
    allQ3Matchings.all (fun m =>
      (List.finRange 8).all (fun u =>
        (q3PathsFrom u).any (fun p => pathContainsEdges p m))) = true := by
  decide

lemma q3_close_decide :
    allQ3Matchings.all (fun m =>
      (List.finRange 8).all (fun u =>
        if m.any (fun e => e.1 == u || e.2 == u) then true
        else (List.finRange 8).all (fun v =>
          if q3Parity u == q3Parity v then true
          else (q3PathsFrom u).any (fun p => p.getLast? == some v && pathContainsEdges p m)))) = true := by
  decide

/-- Base case `d = 3`: every matching of `Q_3` extends to a Hamiltonian cycle. -/
lemma h1_dim3 (M : (hypercube 3).Subgraph) (hM : M.IsMatching) :
    ∃ (a : Fin 3 → Bool) (p : (hypercube 3).Walk a a),
      p.IsHamiltonianCycle ∧ ∀ e ∈ M.edgeSet, e ∈ p.edges := by
  have hmem := matchingToListQ3_mem_all M hM
  have hdec := List.all_eq_true.mp q3_cycle_decide (matchingToListQ3 M) hmem
  obtain ⟨cyc, hc_mem, hc_cov⟩ := List.any_eq_true.mp hdec
  obtain ⟨hclen, hcnd, hchead, hcadj⟩ := q3Cycles_valid cyc hc_mem
  let L : List (Fin 3 → Bool) := cyc.map ofFin8
  have hLlen : L.length = Fintype.card (Fin 3 → Bool) := by
    simp [L, hclen]
  have hLnd : L.Nodup :=
    hcnd.map (fun a b h => by simpa [toFin8_ofFin8] using congrArg toFin8 h)
  have hL3 : 3 ≤ L.length := by simp [L, hclen]
  have hLchain : ∀ i : ℕ, (hi : i < L.length) →
      (hypercube 3).Adj L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    have hi8 : i < 8 := by simp [L, hclen] at hi; exact hi
    have hLlen8 : L.length = 8 := by simp [L, hclen]
    simp only [L, List.getElem_map, hLlen8]
    have h1 : cyc[i]'(by omega) = cyc.getD i 0 := (List.getD_eq_getElem cyc 0 (by omega)).symm
    have h2 : cyc[(i + 1) % 8]'(by rw [hclen]; exact Nat.mod_lt _ (by omega)) =
        cyc.getD ((i + 1) % 8) 0 :=
      (List.getD_eq_getElem cyc 0 (by rw [hclen]; exact Nat.mod_lt _ (by omega))).symm
    rw [h1, h2]
    exact (q3Adj_ofFin8_iff _ _).mpr (hcadj ⟨i, hi8⟩)
  obtain ⟨a, p, hham, hedges⟩ := hamCycle_of_list L hLnd hLlen hL3 hLchain
  refine ⟨a, p, hham, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : M.Adj x y := he
    have hmem_e := mem_matchingToListQ3_of_adj hxy
    have hcov_pair : hasAdjPair (cyc ++ [0]) (toFin8 x) (toFin8 y) = true ∨
        hasAdjPair (cyc ++ [0]) (toFin8 y) (toFin8 x) = true := by
      rcases hmem_e with h | h
      · left; exact List.all_eq_true.mp hc_cov _ h
      · right; exact List.all_eq_true.mp hc_cov _ h
    have hex : ∃ i : ℕ, ∃ (hi : i + 1 < (cyc ++ [0]).length),
        s((cyc ++ [0])[i]'(by omega), (cyc ++ [0])[i + 1]'hi) = s(toFin8 x, toFin8 y) := by
      rcases hcov_pair with h | h
      · exact hasAdjPair_spec (cyc ++ [0]) (toFin8 x) (toFin8 y) h
      · obtain ⟨i, hi, heq⟩ := hasAdjPair_spec (cyc ++ [0]) (toFin8 y) (toFin8 x) h
        exact ⟨i, hi, heq.trans Sym2.eq_swap⟩
    obtain ⟨i, hi, heq⟩ := hex
    have hi8 : i < 8 := by simp [hclen] at hi; omega
    have hLlen8 : L.length = 8 := by simp [L, hclen]
    have hc0 : cyc[0]'(by omega) = 0 := by
      cases cyc with
      | nil => simp at hclen
      | cons hd tl => simpa using hchead
    have hget1 : (cyc ++ [0])[i]'(by omega) = cyc[i]'(by omega) :=
      List.getElem_append_left (by omega)
    have hget2 : (cyc ++ [0])[i + 1]'hi =
        cyc[(i + 1) % 8]'(by rw [hclen]; exact Nat.mod_lt _ (by omega)) := by
      by_cases hlt : i + 1 < 8
      · simp only [Nat.mod_eq_of_lt hlt]
        exact List.getElem_append_left (by omega)
      · have hi7 : i = 7 := by omega
        subst hi7
        rw [List.getElem_append_right (by omega)]
        simp [hclen, hc0]
    rw [hget1, hget2] at heq
    have hedges_i := hedges i (by omega)
    have hsym_map : s(L[i]'(by omega), L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) = s(x, y) := by
      simp only [L, List.getElem_map, hLlen8]
      have := congrArg (Sym2.map ofFin8) heq
      simpa [Sym2.map_mk, ofFin8_toFin8] using this
    rwa [← hsym_map]

/-- Helper: properties of any path `p ∈ q3PathsFrom u`. -/
lemma q3PathsFrom_valid {u : Fin 8} {p : List (Fin 8)} (hp : p ∈ q3PathsFrom u) :
    ∃ (hplen : p.length = 8), p.Nodup ∧
      p[0]'(by omega) = u ∧
      q3Parity (p[7]'(by omega)) ≠ q3Parity u ∧
      ∀ i : ℕ, (hi : i + 1 < 8) →
        q3Adj (p[i]'(by omega)) (p[i + 1]'(by omega)) = true := by
  obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hlen0, hnd0, hhead0, hlast0, hadj0⟩ := q3PathsFrom0_valid p0 hp0
  refine ⟨by simp [hlen0], hnd0.map (fin8Xor_injective u), ?_, ?_, ?_⟩
  · simp only [List.getElem_map]
    have hp00 : p0[0]'(by omega) = 0 := by
      cases p0 with
      | nil => simp at hlen0
      | cons hd tl => simpa using hhead0
    rw [hp00, fin8Xor_zero]
  · simp only [List.getElem_map]
    have hlast_eq : p0.getLast? = some (p0[7]'(by omega)) := by
      rw [List.getLast?_eq_getElem?]
      simp [hlen0]
    exact q3Parity_fin8Xor_true u _ (hlast0 _ hlast_eq)
  · intro i hi
    simp only [List.getElem_map, q3Adj_fin8Xor]
    have h1 : p0[i]'(by omega) = p0.getD i 0 := (List.getD_eq_getElem p0 0 (by omega)).symm
    have h2 : p0[i + 1]'(by omega) = p0.getD (i + 1) 0 := (List.getD_eq_getElem p0 0 (by omega)).symm
    rw [h1, h2]
    exact hadj0 ⟨i, by omega⟩

/-- `Q3_step`: for every matching `M` of `Q_3` and every start vertex `u`, there is a Hamiltonian
path `P` in `Q_3` starting at `u` and ending at an opposite-parity vertex `v`, containing all
edges of `M`. -/
lemma q3_step (M : (hypercube 3).Subgraph) (hM : M.IsMatching) (u : Fin 3 → Bool) :
    ∃ (P : List (Fin 3 → Bool)) (hPlen : P.length = 8),
      P.Nodup ∧
      P[0]'(by omega) = u ∧
      q3Parity (toFin8 (P[7]'(by omega))) ≠ q3Parity (toFin8 u) ∧
      (∀ i : ℕ, (hi : i + 1 < 8) →
        (hypercube 3).Adj (P[i]'(by omega)) (P[i + 1]'(by omega))) ∧
      (∀ x y, M.Adj x y → ∃ i : ℕ, ∃ (hi : i + 1 < 8),
        s(P[i]'(by omega), P[i + 1]'(by omega)) = s(x, y)) := by
  have hmem := matchingToListQ3_mem_all M hM
  have hdec1 := List.all_eq_true.mp q3_step_decide (matchingToListQ3 M) hmem
  have hdec2 := List.all_eq_true.mp hdec1 (toFin8 u) (List.mem_finRange _)
  obtain ⟨p, hp_mem, hp_cov⟩ := List.any_eq_true.mp hdec2
  obtain ⟨hplen, hpnd, hp0, hp7, hpadj⟩ := q3PathsFrom_valid hp_mem
  let P : List (Fin 3 → Bool) := p.map ofFin8
  have hPlen : P.length = 8 := by simp [P, hplen]
  refine ⟨P, hPlen, hpnd.map (fun a b h => by simpa [toFin8_ofFin8] using congrArg toFin8 h),
    ?_, ?_, ?_, ?_⟩
  · simp [P, hp0, ofFin8_toFin8]
  · simp [P, toFin8_ofFin8, hp7]
  · intro i hi
    simp only [P, List.getElem_map]
    exact (q3Adj_ofFin8_iff _ _).mpr (hpadj i hi)
  · intro x y hxy
    have hmem_e := mem_matchingToListQ3_of_adj hxy
    have hex : ∃ i : ℕ, ∃ (hi : i + 1 < p.length),
        s(p[i]'(by omega), p[i + 1]'hi) = s(toFin8 x, toFin8 y) := by
      rcases hmem_e with h | h
      · exact hasAdjPair_spec p (toFin8 x) (toFin8 y) (List.all_eq_true.mp hp_cov _ h)
      · obtain ⟨i, hi, heq⟩ := hasAdjPair_spec p (toFin8 y) (toFin8 x) (List.all_eq_true.mp hp_cov _ h)
        exact ⟨i, hi, heq.trans Sym2.eq_swap⟩
    obtain ⟨i, hi, heq⟩ := hex
    refine ⟨i, by omega, ?_⟩
    simp only [P, List.getElem_map]
    have := congrArg (Sym2.map ofFin8) heq
    simpa [Sym2.map_mk, ofFin8_toFin8] using this

/-- `Q3_close`: for every matching `M` of `Q_3` missing `u*` and every opposite-parity vertex `v`,
there is a Hamiltonian path `P` in `Q_3` from `u*` to `v` containing all edges of `M`. -/
lemma q3_close (M : (hypercube 3).Subgraph) (hM : M.IsMatching)
    (u v : Fin 3 → Bool) (hmiss : ∀ w, ¬ M.Adj u w)
    (hpar : q3Parity (toFin8 u) ≠ q3Parity (toFin8 v)) :
    ∃ (P : List (Fin 3 → Bool)) (hPlen : P.length = 8),
      P.Nodup ∧
      P[0]'(by omega) = u ∧
      P[7]'(by omega) = v ∧
      (∀ i : ℕ, (hi : i + 1 < 8) →
        (hypercube 3).Adj (P[i]'(by omega)) (P[i + 1]'(by omega))) ∧
      (∀ x y, M.Adj x y → ∃ i : ℕ, ∃ (hi : i + 1 < 8),
        s(P[i]'(by omega), P[i + 1]'(by omega)) = s(x, y)) := by
  have hmem := matchingToListQ3_mem_all M hM
  have hdec1 := List.all_eq_true.mp q3_close_decide (matchingToListQ3 M) hmem
  have hdec2 := List.all_eq_true.mp hdec1 (toFin8 u) (List.mem_finRange _)
  have hno_u : (matchingToListQ3 M).any (fun e => e.1 == toFin8 u || e.2 == toFin8 u) = false := by
    classical
    rw [List.any_eq_false]
    intro e he
    simp only [matchingToListQ3, List.mem_filter, decide_eq_true_eq] at he
    simp only [Bool.or_eq_true, beq_iff_eq, not_or]
    constructor
    · intro h1
      have : M.Adj u (ofFin8 e.2) := by simpa [h1, ofFin8_toFin8] using he.2
      exact hmiss _ this
    · intro h2
      have : M.Adj u (ofFin8 e.1) := by simpa [h2, ofFin8_toFin8] using he.2.symm
      exact hmiss _ this
  simp only [hno_u, Bool.false_eq_true, ↓reduceIte] at hdec2
  have hdec3 := List.all_eq_true.mp hdec2 (toFin8 v) (List.mem_finRange _)
  have hpar_b : (q3Parity (toFin8 u) == q3Parity (toFin8 v)) = false := by
    simp [hpar]
  simp only [hpar_b, Bool.false_eq_true, ↓reduceIte] at hdec3
  obtain ⟨p, hp_mem, hp_both⟩ := List.any_eq_true.mp hdec3
  simp only [Bool.and_eq_true, beq_iff_eq] at hp_both
  obtain ⟨hp_last, hp_cov⟩ := hp_both
  obtain ⟨hplen, hpnd, hp0, _, hpadj⟩ := q3PathsFrom_valid hp_mem
  let P : List (Fin 3 → Bool) := p.map ofFin8
  have hPlen : P.length = 8 := by simp [P, hplen]
  refine ⟨P, hPlen, hpnd.map (fun a b h => by simpa [toFin8_ofFin8] using congrArg toFin8 h),
    ?_, ?_, ?_, ?_⟩
  · simp [P, hp0, ofFin8_toFin8]
  · simp only [P, List.getElem_map]
    have h7 : p[7]'(by omega) = toFin8 v := by
      rw [List.getLast?_eq_getElem?] at hp_last
      simp [hplen] at hp_last
      exact hp_last
    rw [h7, ofFin8_toFin8]
  · intro i hi
    simp only [P, List.getElem_map]
    exact (q3Adj_ofFin8_iff _ _).mpr (hpadj i hi)
  · intro x y hxy
    have hmem_e := mem_matchingToListQ3_of_adj hxy
    have hex : ∃ i : ℕ, ∃ (hi : i + 1 < p.length),
        s(p[i]'(by omega), p[i + 1]'hi) = s(toFin8 x, toFin8 y) := by
      rcases hmem_e with h | h
      · exact hasAdjPair_spec p (toFin8 x) (toFin8 y) (List.all_eq_true.mp hp_cov _ h)
      · obtain ⟨i, hi, heq⟩ := hasAdjPair_spec p (toFin8 y) (toFin8 x) (List.all_eq_true.mp hp_cov _ h)
        exact ⟨i, hi, heq.trans Sym2.eq_swap⟩
    obtain ⟨i, hi, heq⟩ := hex
    refine ⟨i, by omega, ?_⟩
    simp only [P, List.getElem_map]
    have := congrArg (Sym2.map ofFin8) heq
    simpa [Sym2.map_mk, ofFin8_toFin8] using this

end BaseCasesAndQ3

section Case2Stitching

/-- Pair a `Q_3` vertex and a `Q_k` vertex into a `Q_{3+k}` vertex. -/
def pairVert {k : ℕ} (u : Fin 3 → Bool) (y : Fin k → Bool) : Fin (3 + k) → Bool :=
  Fin.append u y

/-- Split a `Q_{3+k}` vertex into its `Q_3` and `Q_k` components. -/
def splitVert {k : ℕ} (x : Fin (3 + k) → Bool) : (Fin 3 → Bool) × (Fin k → Bool) :=
  (fun i => x (Fin.castAdd k i), fun j => x (Fin.natAdd 3 j))

lemma pairVert_castAdd {k : ℕ} (u : Fin 3 → Bool) (y : Fin k → Bool) (i : Fin 3) :
    pairVert u y (Fin.castAdd k i) = u i := by
  simp [pairVert, Fin.append_left]

lemma pairVert_natAdd {k : ℕ} (u : Fin 3 → Bool) (y : Fin k → Bool) (j : Fin k) :
    pairVert u y (Fin.natAdd 3 j) = y j := by
  simp [pairVert, Fin.append_right]

lemma pairVert_splitVert {k : ℕ} (x : Fin (3 + k) → Bool) :
    pairVert (splitVert x).1 (splitVert x).2 = x := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · exact pairVert_castAdd _ _ a
  · exact pairVert_natAdd _ _ b

lemma pairVert_injective {k : ℕ} {u₁ u₂ : Fin 3 → Bool} {y₁ y₂ : Fin k → Bool}
    (h : pairVert u₁ y₁ = pairVert u₂ y₂) : u₁ = u₂ ∧ y₁ = y₂ := by
  constructor
  · funext i
    have := congrFun h (Fin.castAdd k i)
    simpa [pairVert_castAdd] using this
  · funext j
    have := congrFun h (Fin.natAdd 3 j)
    simpa [pairVert_natAdd] using this

lemma hammingDist_pairVert {k : ℕ} (u₁ u₂ : Fin 3 → Bool) (y₁ y₂ : Fin k → Bool) :
    hammingDist (pairVert u₁ y₁) (pairVert u₂ y₂) = hammingDist u₁ u₂ + hammingDist y₁ y₂ := by
  simp only [hammingDist, Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp [pairVert_castAdd, pairVert_natAdd]

/-- The matching induced by `M` on the `Q_3`-fiber at `y`. -/
def fiberM {k : ℕ} (M : (hypercube (3 + k)).Subgraph) (y : Fin k → Bool) :
    (hypercube 3).Subgraph where
  verts := {u | ∃ w, M.Adj (pairVert u y) (pairVert w y)}
  Adj u₁ u₂ := M.Adj (pairVert u₁ y) (pairVert u₂ y)
  adj_sub h := by
    have hadj := M.adj_sub h
    rw [hypercube_adj_iff, hammingDist_pairVert, hammingDist_self, add_zero] at hadj
    exact (hypercube_adj_iff _ _).mpr hadj
  edge_vert h := ⟨_, h⟩
  symm := ⟨fun _ _ h => h.symm⟩

lemma fiberM_isMatching {k : ℕ} (M : (hypercube (3 + k)).Subgraph) (hM : M.IsMatching)
    (y : Fin k → Bool) : (fiberM M y).IsMatching := by
  intro u hu
  obtain ⟨w, hw⟩ := hu
  refine ⟨w, hw, ?_⟩
  intro w' hw'
  obtain ⟨z, _, hz⟩ := hM (M.edge_vert hw)
  have h1 : pairVert w y = z := hz _ hw
  have h2 : pairVert w' y = z := hz _ hw'
  exact (pairVert_injective (h2.trans h1.symm)).1

/-- Build a greedy chain of `m` Hamiltonian `Q_3`-fiber paths along `Y[1], ..., Y[m]`,
starting at `u0`, flipping parity at every step. -/
lemma exists_fiber_chain {k : ℕ} (M : (hypercube (3 + k)).Subgraph) (hM : M.IsMatching)
    (Y : List (Fin k → Bool)) (u0 : Fin 3 → Bool) :
    ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmY : m < Y.length),
    ∃ (blocks : List (List (Fin 3 → Bool))) (hlen : blocks.length = m),
      (∀ t (ht : t < m),
        ∃ (hbl : (blocks[t]'(by omega)).length = 8),
          (blocks[t]'(by omega)).Nodup ∧
          (∀ r (hr : r + 1 < 8),
            (hypercube 3).Adj ((blocks[t]'(by omega))[r]'(by omega))
              ((blocks[t]'(by omega))[r + 1]'(by omega))) ∧
          (∀ u₁ u₂, (fiberM M (Y[t + 1]'(by omega))).Adj u₁ u₂ →
            ∃ (r : ℕ) (hr : r + 1 < 8),
              s((blocks[t]'(by omega))[r]'(by omega),
                (blocks[t]'(by omega))[r + 1]'(by omega)) = s(u₁, u₂))) ∧
      (∀ (h0 : (blocks[0]'(by omega)).length = 8),
        (blocks[0]'(by omega))[0]'(by omega) = u0) ∧
      (∀ t (ht : t + 1 < m)
        (h1 : (blocks[t]'(by omega)).length = 8)
        (h2 : (blocks[t + 1]'(by omega)).length = 8),
        (blocks[t + 1]'(by omega))[0]'(by omega) = (blocks[t]'(by omega))[7]'(by omega)) ∧
      (∀ (hlast : (blocks[m - 1]'(by omega)).length = 8),
        q3Parity (toFin8 ((blocks[m - 1]'(by omega))[7]'(by omega))) =
          if m % 2 = 1 then !q3Parity (toFin8 u0) else q3Parity (toFin8 u0))
  | 0, hm, _ => by omega
  | 1, _, hmY => by
    obtain ⟨P, hPlen, hPnd, hP0, hPpar, hPadj, hPcov⟩ :=
      q3_step (fiberM M (Y[1]'(by omega))) (fiberM_isMatching M hM _) u0
    refine ⟨[P], rfl, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      exact ⟨hPlen, hPnd, hPadj, hPcov⟩
    · intro _; exact hP0
    · intro t ht; omega
    · intro _
      simp only [Nat.sub_self, List.getElem_cons_zero, Nat.one_mod, ↓reduceIte]
      cases h1 : q3Parity (toFin8 (P[7]'(by omega))) <;> cases h2 : q3Parity (toFin8 u0) <;>
        simp_all
  | m + 2, _, hmY => by
    obtain ⟨blocks, hblen, hblocks, hb0, hbconn, hbpar⟩ :=
      exists_fiber_chain M hM Y u0 (m + 1) (by omega) (by omega)
    have hlast_len : (blocks[m]'(by omega)).length = 8 := (hblocks m (by omega)).1
    let u_prev := (blocks[m]'(by omega))[7]'(by omega)
    obtain ⟨P, hPlen, hPnd, hP0, hPpar, hPadj, hPcov⟩ :=
      q3_step (fiberM M (Y[m + 2]'(by omega))) (fiberM_isMatching M hM _) u_prev
    refine ⟨blocks ++ [P], by simp [hblen], ?_, ?_, ?_, ?_⟩
    · intro t ht
      by_cases htm : t < m + 1
      · have hget : (blocks ++ [P])[t]'(by simp [hblen]; omega) = blocks[t]'(by omega) :=
          List.getElem_append_left (by omega)
        simp only [hget]
        exact hblocks t htm
      · have hteq : t = m + 1 := by omega
        subst hteq
        have hget : (blocks ++ [P])[m + 1]'(by simp [hblen]) = P := by
          rw [List.getElem_append_right (by omega)]
          simp [hblen]
        simp only [hget]
        exact ⟨hPlen, hPnd, hPadj, hPcov⟩
    · intro h0
      have hget : (blocks ++ [P])[0]'(by simp [hblen]) = blocks[0]'(by omega) :=
        List.getElem_append_left (by omega)
      simp only [hget]
      exact hb0 (by simpa [hget] using h0)
    · intro t ht h1 h2
      by_cases htm : t + 1 < m + 1
      · have hg1 : (blocks ++ [P])[t]'(by simp [hblen]; omega) = blocks[t]'(by omega) :=
          List.getElem_append_left (by omega)
        have hg2 : (blocks ++ [P])[t + 1]'(by simp [hblen]; omega) = blocks[t + 1]'(by omega) :=
          List.getElem_append_left (by omega)
        simp only [hg1, hg2]
        exact hbconn t htm (by simpa [hg1] using h1) (by simpa [hg2] using h2)
      · have hteq : t = m := by omega
        have hg1 : (blocks ++ [P])[t]'(by simp [hblen]; omega) = blocks[m]'(by omega) := by
          rw [List.getElem_append_left (by omega)]
          simp only [hteq]
        have hg2 : (blocks ++ [P])[t + 1]'(by simp [hblen]; omega) = P := by
          rw [List.getElem_append_right (by omega)]
          simp [hteq, hblen]
        simp only [hg1, hg2]
        exact hP0
    · intro _
      have hg : (blocks ++ [P])[m + 1]'(by simp [hblen]) = P := by
        rw [List.getElem_append_right (by omega)]
        simp [hblen]
      simp only [show m + 2 - 1 = m + 1 by omega, hg]
      have hprev_par := hbpar hlast_len
      simp only [Nat.add_sub_cancel] at hprev_par
      have hmod : (m + 2) % 2 = if (m + 1) % 2 = 1 then 0 else 1 := by split_ifs <;> omega
      by_cases hodd : (m + 1) % 2 = 1
      · simp only [hodd, ↓reduceIte] at hprev_par hmod
        simp only [hmod, zero_ne_one, ↓reduceIte]
        cases h1 : q3Parity (toFin8 (P[7]'(by omega))) <;>
          cases h2 : q3Parity (toFin8 u0) <;>
          simp_all [u_prev]
      · simp only [hodd, ↓reduceIte] at hprev_par hmod
        simp only [hmod, ↓reduceIte]
        cases h1 : q3Parity (toFin8 (P[7]'(by omega))) <;>
          cases h2 : q3Parity (toFin8 u0) <;>
          simp_all [u_prev]

/-- Flatten a list of `N` lists each of length `8`: length is `8 * N`. -/
lemma flatten_length_of_all_eight {α : Type*} :
    ∀ (Bs : List (List α)), (∀ b ∈ Bs, b.length = 8) → Bs.flatten.length = 8 * Bs.length
  | [], _ => by simp
  | b :: rest, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h b (List.mem_cons_self ..),
        flatten_length_of_all_eight rest (fun b' hb' => h b' (List.mem_cons_of_mem b hb'))]
    omega

/-- Indexing into the flattened list of length-8 blocks: `Bs.flatten[8 * t + r] = Bs[t][r]`. -/
lemma flatten_getElem_of_all_eight {α : Type*} :
    ∀ (Bs : List (List α)) (h8 : ∀ b ∈ Bs, b.length = 8)
      (t r : ℕ) (ht : t < Bs.length) (hr : r < 8),
      (Bs.flatten)[8 * t + r]'(by rw [flatten_length_of_all_eight Bs h8]; omega) =
        (Bs[t]'ht)[r]'(by rw [h8 _ (List.getElem_mem ht)]; exact hr)
  | [], _, _, _, ht, _ => by simp at ht
  | b :: rest, h8, 0, r, _, hr => by
    simp only [List.flatten_cons, mul_zero, zero_add, List.getElem_cons_zero]
    rw [List.getElem_append_left (by rw [h8 b (List.mem_cons_self ..)]; exact hr)]
  | b :: rest, h8, t + 1, r, ht, hr => by
    have hb8 : b.length = 8 := h8 b (List.mem_cons_self ..)
    have hrest8 : ∀ b' ∈ rest, b'.length = 8 := fun b' hb' => h8 b' (List.mem_cons_of_mem b hb')
    simp only [List.flatten_cons, List.getElem_cons_succ]
    rw [List.getElem_append_right (by rw [hb8]; omega)]
    have hidx : 8 * (t + 1) + r - b.length = 8 * t + r := by omega
    simp only [hidx]
    exact flatten_getElem_of_all_eight rest hrest8 t r (by simpa using ht) hr

/-- Case 2: if some `Q_3`-fiber `y0` has an unmatched vertex `u0`, then `M` extends to a
Hamiltonian cycle of `Q_{3 + k}`. -/
lemma h1_case2 {k : ℕ} (hk : 1 ≤ k)
    (M : (hypercube (3 + k)).Subgraph) (hM : M.IsMatching)
    (hdir : ∀ x z, M.Adj x z → ∀ i : Fin (3 + k), x i ≠ z i → i.val < 3)
    (y0 : Fin k → Bool) (u0 : Fin 3 → Bool)
    (hmiss : ∀ z, ¬ M.Adj (pairVert u0 y0) z) :
    ∃ (a : Fin (3 + k) → Bool) (p : (hypercube (3 + k)).Walk a a),
      p.IsHamiltonianCycle ∧ ∀ e ∈ M.edgeSet, e ∈ p.edges := by
  obtain ⟨Y, hYlen, hYnd, hY0, hYcyc⟩ := exists_gray_starting_at hk y0
  have h2k_ge2 : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  have h2k_even : 2 ^ k % 2 = 0 := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.pow_succ]
  have hm_odd : (2 ^ k - 1) % 2 = 1 := by omega
  obtain ⟨blocks, hblen, hblocks, hb0, hbconn, hbpar⟩ :=
    exists_fiber_chain M hM Y u0 (2 ^ k - 1) (by omega) (by omega)
  have hlast_len : (blocks[2 ^ k - 2]'(by omega)).length = 8 := (hblocks (2 ^ k - 2) (by omega)).1
  let u_end := (blocks[2 ^ k - 2]'(by omega))[7]'(by omega)
  have hpar_end : q3Parity (toFin8 u0) ≠ q3Parity (toFin8 u_end) := by
    have hp := hbpar (by simpa [show 2 ^ k - 1 - 1 = 2 ^ k - 2 by omega] using hlast_len)
    simp only [show 2 ^ k - 1 - 1 = 2 ^ k - 2 by omega, hm_odd, ↓reduceIte] at hp
    change q3Parity (toFin8 u_end) = !q3Parity (toFin8 u0) at hp
    cases h1 : q3Parity (toFin8 u0) <;> simp_all
  have hmiss_f : ∀ w, ¬ (fiberM M y0).Adj u0 w := fun w hw => hmiss (pairVert w y0) hw
  obtain ⟨P0, hP0len, hP0nd, hP00, hP07, hP0adj, hP0cov⟩ :=
    q3_close (fiberM M y0) (fiberM_isMatching M hM y0) u0 u_end hmiss_f hpar_end
  let allBlocks : List (List (Fin 3 → Bool)) := blocks ++ [P0.reverse]
  have haB_len : allBlocks.length = 2 ^ k := by
    simp only [allBlocks, List.length_append, List.length_singleton, hblen]
    omega
  have haB_get_lt : ∀ t (ht : t < 2 ^ k - 1),
      allBlocks[t]'(by omega) = blocks[t]'(by omega) := fun t ht =>
    List.getElem_append_left (by omega)
  have haB_get_last : allBlocks[2 ^ k - 1]'(by omega) = P0.reverse := by
    simp only [allBlocks]
    rw [List.getElem_append_right (by omega)]
    simp [hblen]
  have haB_len8 : ∀ t (ht : t < 2 ^ k), (allBlocks[t]'(by omega)).length = 8 := by
    intro t ht
    by_cases hlt : t < 2 ^ k - 1
    · rw [haB_get_lt t hlt]; exact (hblocks t hlt).1
    · have hteq : t = 2 ^ k - 1 := by omega
      subst hteq
      rw [haB_get_last]; simp [hP0len]
  have haB_nd : ∀ t (ht : t < 2 ^ k), (allBlocks[t]'(by omega)).Nodup := by
    intro t ht
    by_cases hlt : t < 2 ^ k - 1
    · rw [haB_get_lt t hlt]; exact (hblocks t hlt).2.1
    · have hteq : t = 2 ^ k - 1 := by omega
      subst hteq
      rw [haB_get_last]; exact List.nodup_reverse.mpr hP0nd
  have haB_adj : ∀ t (ht : t < 2 ^ k) (r : ℕ) (hr : r + 1 < 8),
      (hypercube 3).Adj ((allBlocks[t]'(by omega))[r]'(by rw [haB_len8 t ht]; omega))
        ((allBlocks[t]'(by omega))[r + 1]'(by rw [haB_len8 t ht]; omega)) := by
    intro t ht r hr
    by_cases hlt : t < 2 ^ k - 1
    · simp only [haB_get_lt t hlt]
      exact (hblocks t hlt).2.2.1 r hr
    · have hteq : t = 2 ^ k - 1 := by omega
      subst hteq
      simp only [haB_get_last, List.getElem_reverse]
      have hsub : P0.length - 1 - (r + 1) + 1 = P0.length - 1 - r := by omega
      have hadj := hP0adj (P0.length - 1 - (r + 1)) (by omega)
      simp only [hsub] at hadj
      exact hadj.symm
  have haB_conn : ∀ t (ht : t < 2 ^ k),
      (allBlocks[(t + 1) % 2 ^ k]'(by rw [haB_len]; exact Nat.mod_lt _ (by omega)))[0]'(by
          rw [haB_len8 _ (Nat.mod_lt _ (by omega))]; omega) =
        (allBlocks[t]'(by omega))[7]'(by rw [haB_len8 t ht]; omega) := by
    intro t ht
    by_cases hlt1 : t + 1 < 2 ^ k - 1
    · have hmod : (t + 1) % 2 ^ k = t + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, haB_get_lt t (by omega), haB_get_lt (t + 1) hlt1]
      exact hbconn t hlt1 (hblocks t (by omega)).1 (hblocks (t + 1) hlt1).1
    · by_cases hlt2 : t < 2 ^ k - 1
      · have hteq : t = 2 ^ k - 2 := by omega
        subst hteq
        have hmod : (2 ^ k - 2 + 1) % 2 ^ k = 2 ^ k - 1 := by
          rw [show 2 ^ k - 2 + 1 = 2 ^ k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod, haB_get_lt (2 ^ k - 2) hlt2, haB_get_last, List.getElem_reverse]
        have h7 : P0.length - 1 - 0 = 7 := by omega
        simp only [h7]
        exact hP07
      · have hteq : t = 2 ^ k - 1 := by omega
        subst hteq
        have hmod : (2 ^ k - 1 + 1) % 2 ^ k = 0 := by
          rw [show 2 ^ k - 1 + 1 = 2 ^ k by omega, Nat.mod_self]
        simp only [hmod, haB_get_lt 0 (by omega), haB_get_last, List.getElem_reverse]
        have h0' : P0.length - 1 - 7 = 0 := by omega
        simp only [h0', hP00]
        exact hb0 (hblocks 0 (by omega)).1
  -- Lift each block `t` to `Fin (3 + k) → Bool` at fiber `Y[(t + 1) % 2^k]`
  let lifted : List (List (Fin (3 + k) → Bool)) :=
    (List.finRange (2 ^ k)).map fun t =>
      (allBlocks[t.val]'(by omega)).map fun u =>
        pairVert u (Y[(t.val + 1) % 2 ^ k]'(by rw [hYlen]; exact Nat.mod_lt _ (by omega)))
  have hlifted_len : lifted.length = 2 ^ k := by simp [lifted]
  have hlifted_all8 : ∀ b ∈ lifted, b.length = 8 := by
    intro b hb
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb
    simp [haB_len8 t.val t.isLt]
  let L : List (Fin (3 + k) → Bool) := lifted.flatten
  have hLlen : L.length = 2 ^ (3 + k) := by
    rw [flatten_length_of_all_eight lifted hlifted_all8, hlifted_len, Nat.pow_add]
  have hLget : ∀ t (ht : t < 2 ^ k) (r : ℕ) (hr : r < 8),
      L[8 * t + r]'(by rw [hLlen, Nat.pow_add]; omega) =
        pairVert ((allBlocks[t]'(by omega))[r]'(by rw [haB_len8 t ht]; exact hr))
          (Y[(t + 1) % 2 ^ k]'(by rw [hYlen]; exact Nat.mod_lt _ (by omega))) := by
    intro t ht r hr
    have h1 := flatten_getElem_of_all_eight lifted hlifted_all8 t r (by omega) hr
    simpa [L, lifted] using h1
  have hLnd : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [Fin.mk.injEq]
    dsimp only at hij
    have hi' : i < 8 * 2 ^ k := by rw [hLlen, Nat.pow_add] at hi; omega
    have hj' : j < 8 * 2 ^ k := by rw [hLlen, Nat.pow_add] at hj; omega
    have hi_eq : i = 8 * (i / 8) + (i % 8) := by omega
    have hj_eq : j = 8 * (j / 8) + (j % 8) := by omega
    have hti : i / 8 < 2 ^ k := by omega
    have htj : j / 8 < 2 ^ k := by omega
    have hri : i % 8 < 8 := Nat.mod_lt _ (by omega)
    have hrj : j % 8 < 8 := Nat.mod_lt _ (by omega)
    have hLi : L[i]'hi = pairVert ((allBlocks[i / 8]'(by omega))[i % 8]'(by rw [haB_len8 _ hti]; exact hri))
        (Y[(i / 8 + 1) % 2 ^ k]'(by rw [hYlen]; exact Nat.mod_lt _ (by omega))) := by
      convert hLget (i / 8) hti (i % 8) hri using 2
    have hLj : L[j]'hj = pairVert ((allBlocks[j / 8]'(by omega))[j % 8]'(by rw [haB_len8 _ htj]; exact hrj))
        (Y[(j / 8 + 1) % 2 ^ k]'(by rw [hYlen]; exact Nat.mod_lt _ (by omega))) := by
      convert hLget (j / 8) htj (j % 8) hrj using 2
    rw [hLi, hLj] at hij
    obtain ⟨hu, hy⟩ := pairVert_injective hij
    have hYinj := List.nodup_iff_injective_getElem.mp hYnd
    have hmod_eq : (i / 8 + 1) % 2 ^ k = (j / 8 + 1) % 2 ^ k := by
      have := hYinj (a₁ := ⟨(i / 8 + 1) % 2 ^ k, by rw [hYlen]; exact Nat.mod_lt _ (by omega)⟩)
        (a₂ := ⟨(j / 8 + 1) % 2 ^ k, by rw [hYlen]; exact Nat.mod_lt _ (by omega)⟩) hy
      simpa using this
    have ht_eq : i / 8 = j / 8 := by
      by_cases h1 : i / 8 + 1 < 2 ^ k <;> by_cases h2 : j / 8 + 1 < 2 ^ k
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq; omega
      · have hj_last : j / 8 + 1 = 2 ^ k := by omega
        rw [Nat.mod_eq_of_lt h1, hj_last, Nat.mod_self] at hmod_eq; omega
      · have hi_last : i / 8 + 1 = 2 ^ k := by omega
        rw [hi_last, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod_eq; omega
      · omega
    have hBinj := List.nodup_iff_injective_getElem.mp (haB_nd (i / 8) hti)
    have hr_eq : i % 8 = j % 8 := by
      have hu' : (allBlocks[i / 8]'(by omega))[i % 8]'(by rw [haB_len8 _ hti]; exact hri) =
          (allBlocks[i / 8]'(by omega))[j % 8]'(by rw [haB_len8 _ hti]; exact hrj) := by
        simpa [ht_eq] using hu
      have := hBinj (a₁ := ⟨i % 8, by rw [haB_len8 _ hti]; exact hri⟩)
        (a₂ := ⟨j % 8, by rw [haB_len8 _ hti]; exact hrj⟩) hu'
      simpa using this
    omega
  have hLcard : L.length = Fintype.card (Fin (3 + k) → Bool) := by
    rw [hLlen]; simp
  have hL3 : 3 ≤ L.length := by
    rw [hLlen, Nat.pow_add]; omega
  have hLchain : ∀ i : ℕ, (hi : i < L.length) →
      (hypercube (3 + k)).Adj L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    have hi' : i < 8 * 2 ^ k := by rw [hLlen, Nat.pow_add] at hi; omega
    let t := i / 8
    let r := i % 8
    have ht : t < 2 ^ k := by omega
    have hr : r < 8 := Nat.mod_lt _ (by omega)
    have hLi : L[i]'hi = pairVert ((allBlocks[t]'(by omega))[r]'(by rw [haB_len8 t ht]; exact hr))
        (Y[(t + 1) % 2 ^ k]'(by rw [hYlen]; exact Nat.mod_lt _ (by omega))) := by
      convert hLget t ht r hr using 2; omega
    rw [hLi]
    by_cases hr7 : r < 7
    · have hmod : (i + 1) % L.length = 8 * t + (r + 1) := by
        rw [Nat.mod_eq_of_lt (by rw [hLlen, Nat.pow_add]; omega)]; omega
      have hLnxt : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
          pairVert ((allBlocks[t]'(by omega))[r + 1]'(by rw [haB_len8 t ht]; omega))
            (Y[(t + 1) % 2 ^ k]'(by rw [hYlen]; exact Nat.mod_lt _ (by omega))) := by
        convert hLget t ht (r + 1) (by omega) using 2
      rw [hLnxt, hypercube_adj_iff, hammingDist_pairVert, hammingDist_self, add_zero]
      exact (hypercube_adj_iff _ _).mp (haB_adj t ht r (by omega))
    · have hr_eq : r = 7 := by omega
      let t' := (t + 1) % 2 ^ k
      have ht' : t' < 2 ^ k := Nat.mod_lt _ (by omega)
      have hmod : (i + 1) % L.length = 8 * t' + 0 := by
        rw [hLlen, show 2 ^ (3 + k) = 8 * 2 ^ k by rw [Nat.pow_add]]
        have hi1 : i + 1 = 8 * (t + 1) := by omega
        rw [hi1, add_zero, Nat.mul_mod_mul_left]
      have hLnxt : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
          pairVert ((allBlocks[t']'(by omega))[0]'(by rw [haB_len8 t' ht']; omega))
            (Y[(t' + 1) % 2 ^ k]'(by rw [hYlen]; exact Nat.mod_lt _ (by omega))) := by
        convert hLget t' ht' 0 (by omega) using 2
      rw [hLnxt, hypercube_adj_iff, hammingDist_pairVert]
      have hu_eq : (allBlocks[t']'(by omega))[0]'(by rw [haB_len8 t' ht']; omega) =
          (allBlocks[t]'(by omega))[r]'(by rw [haB_len8 t ht]; exact hr) := by
        simp only [hr_eq]
        exact haB_conn t ht
      rw [hu_eq, hammingDist_self, zero_add]
      have hy_step := hYcyc ((t + 1) % 2 ^ k) (by rw [hYlen]; exact Nat.mod_lt _ (by omega))
      have hmod2 : ((t + 1) % 2 ^ k + 1) % Y.length = (t' + 1) % 2 ^ k := by
        rw [hYlen]
      simpa [hmod2] using hy_step
  obtain ⟨a, p, hham, hedges⟩ := hamCycle_of_list L hLnd hLcard hL3 hLchain
  refine ⟨a, p, hham, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ x z =>
    have hxz : M.Adj x z := he
    have hy_eq : (splitVert x).2 = (splitVert z).2 := by
      funext j
      by_contra hne
      have := hdir x z hxz (Fin.natAdd 3 j) hne
      simp at this
    let y := (splitVert x).2
    let u₁ := (splitVert x).1
    let u₂ := (splitVert z).1
    have hx_eq : x = pairVert u₁ y := (pairVert_splitVert x).symm
    have hz_eq : z = pairVert u₂ y := by
      rw [show y = (splitVert z).2 from hy_eq]
      exact (pairVert_splitVert z).symm
    have hfib_adj : (fiberM M y).Adj u₁ u₂ := by
      change M.Adj (pairVert u₁ y) (pairVert u₂ y)
      rwa [← hx_eq, ← hz_eq]
    have hy_mem : y ∈ Y := by
      have hfin : Y.toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hYnd, hYlen]; simp
      exact List.mem_toFinset.mp (hfin ▸ Finset.mem_univ y)
    obtain ⟨idx, hidx, hYidx⟩ := List.getElem_of_mem hy_mem
    let t := (idx + 2 ^ k - 1) % 2 ^ k
    have ht : t < 2 ^ k := Nat.mod_lt _ (by omega)
    have hYt : Y[(t + 1) % 2 ^ k]'(by rw [hYlen]; exact Nat.mod_lt _ (by omega)) = y := by
      have hmod : (t + 1) % 2 ^ k = idx := by
        have hidx' : idx < 2 ^ k := by omega
        by_cases h0 : idx = 0
        · subst h0; simp [t]; rw [show 2 ^ k - 1 + 1 = 2 ^ k by omega, Nat.mod_self]
        · have ht_val : t = idx - 1 := by
            dsimp [t]
            rw [show idx + 2 ^ k - 1 = (idx - 1) + 2 ^ k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [ht_val, show idx - 1 + 1 = idx by omega, Nat.mod_eq_of_lt hidx']
      simpa [hmod] using hYidx
    have hcov_t : ∃ (r : ℕ) (hr : r + 1 < 8),
        s((allBlocks[t]'(by omega))[r]'(by rw [haB_len8 t ht]; omega),
          (allBlocks[t]'(by omega))[r + 1]'(by rw [haB_len8 t ht]; omega)) = s(u₁, u₂) := by
      by_cases hlt : t < 2 ^ k - 1
      · have hmod_t : (t + 1) % 2 ^ k = t + 1 := Nat.mod_eq_of_lt (by omega)
        have hYt' : Y[t + 1]'(by omega) = y := by simpa [hmod_t] using hYt
        simp only [haB_get_lt t hlt]
        exact (hblocks t hlt).2.2.2 u₁ u₂ (by simpa [hYt'] using hfib_adj)
      · have hteq : t = 2 ^ k - 1 := by omega
        have hmod_t : (t + 1) % 2 ^ k = 0 := by
          rw [hteq, show 2 ^ k - 1 + 1 = 2 ^ k by omega, Nat.mod_self]
        have hy_eq_y0 : y = y0 := by
          rw [← hYt]; simpa [hmod_t] using hY0
        obtain ⟨r, hr, hsym⟩ := hP0cov u₁ u₂ (by simpa [hy_eq_y0] using hfib_adj)
        refine ⟨6 - r, by omega, ?_⟩
        simp only [hteq, haB_get_last, List.getElem_reverse]
        have h1 : P0.length - 1 - (6 - r) = r + 1 := by omega
        have h2 : P0.length - 1 - (6 - r + 1) = r := by omega
        simp only [h1, h2]
        exact Sym2.eq_swap.trans hsym
    obtain ⟨r, hr, hsym⟩ := hcov_t
    have hi_lt : 8 * t + r < L.length := by rw [hLlen, Nat.pow_add]; omega
    have hedges_i := hedges (8 * t + r) hi_lt
    have hmod_nxt : (8 * t + r + 1) % L.length = 8 * t + (r + 1) := by
      rw [Nat.mod_eq_of_lt (by rw [hLlen, Nat.pow_add]; omega)]; omega
    have hL1 : L[8 * t + r]'hi_lt =
        pairVert ((allBlocks[t]'(by omega))[r]'(by rw [haB_len8 t ht]; omega)) y := by
      simpa [hYt] using hLget t ht r (by omega)
    have hL2 : L[(8 * t + r + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
        pairVert ((allBlocks[t]'(by omega))[r + 1]'(by rw [haB_len8 t ht]; omega)) y := by
      have := hLget t ht (r + 1) (by omega)
      simpa [hmod_nxt, hYt] using this
    rw [hL1, hL2] at hedges_i
    have hmap := congrArg (Sym2.map (fun u => pairVert u y)) hsym
    simp only [Sym2.map_mk] at hmap
    rw [hmap, ← hx_eq, ← hz_eq] at hedges_i
    exact hedges_i

end Case2Stitching

section Case1Fink

/-- A fixed-point-free involution on `α`. -/
def IsFpfInvolution {α : Type*} (f : α → α) : Prop :=
  (∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x)

lemma IsFpfInvolution.injective {α : Type*} {f : α → α} (hf : IsFpfInvolution f) :
    Function.Injective f := by
  intro a b h
  have := congrArg f h
  simpa [hf.1] using this

lemma IsFpfInvolution.eq_iff {α : Type*} {f : α → α} (hf : IsFpfInvolution f) (x y : α) :
    f x = y ↔ f y = x := by
  constructor <;> (intro h; rw [← h, hf.1])

/-- Any finite set closed under a fixed-point-free involution has even cardinality. -/
lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] (f : α → α)
    (hf : IsFpfInvolution f) :
    ∀ (n : ℕ) (S : Finset α), S.card = n → (∀ x ∈ S, f x ∈ S) → Even S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard hcl
    by_cases hempty : S = ∅
    · subst hempty; simp
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hfa : f a ∈ S := hcl a ha
      have hne : f a ≠ a := hf.2 a
      let S' := (S.erase a).erase (f a)
      have hcard' : S'.card + 2 = S.card := by
        have h1 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
        have hfa' : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, hfa⟩
        have h2 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one hfa'
        omega
      have hcl' : ∀ x ∈ S', f x ∈ S' := by
        intro x hx
        have hx1 : x ≠ f a := (Finset.mem_erase.mp hx).1
        have hx2 : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hcl x hxS⟩⟩
        · intro h; exact hx2 (hf.injective h)
        · intro h; exact hx1 ((hf.eq_iff x a).mp h).symm
      have hev' : Even S'.card := ih S'.card (by omega) S' rfl hcl'
      obtain ⟨k, hk⟩ := hev'
      exact ⟨k + 1, by omega⟩

/-- Any even-length `Nodup` list admits a fixed-point-free involution on its elements that fixes
everything outside the list. -/
lemma exists_involution_on_list {α : Type*} [DecidableEq α] :
    ∀ (L : List α), L.Nodup → Even L.length →
    ∃ g : α → α, (∀ x, g (g x) = x) ∧ (∀ x ∈ L, g x ∈ L ∧ g x ≠ x) ∧ (∀ x ∉ L, g x = x)
  | [], _, _ => ⟨id, fun _ => rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
  | [_], _, hev => by simp at hev
  | a :: b :: rest, hnd, hev => by
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hab : a ≠ b := fun h => hnd1.1 (by simp [h])
    have ha_rest : a ∉ rest := fun h => hnd1.1 (List.mem_cons_of_mem b h)
    have hb_rest : b ∉ rest := hnd2.1
    have hev_rest : Even rest.length := by
      obtain ⟨k, hk⟩ := hev
      simp at hk
      exact ⟨k - 1, by omega⟩
    obtain ⟨g', hg'inv, hg'in, hg'out⟩ := exists_involution_on_list rest hnd2.2 hev_rest
    let g : α → α := fun x => if x = a then b else if x = b then a else g' x
    refine ⟨g, ?_, ?_, ?_⟩
    · intro x
      by_cases hxa : x = a
      · subst hxa; simp [g, hab.symm]
      · by_cases hxb : x = b
        · subst hxb; simp [g, hab]
        · have hg'x_ne_a : g' x ≠ a := by
            by_cases hxr : x ∈ rest
            · intro h; exact ha_rest (h ▸ (hg'in x hxr).1)
            · rw [hg'out x hxr]; exact hxa
          have hg'x_ne_b : g' x ≠ b := by
            by_cases hxr : x ∈ rest
            · intro h; exact hb_rest (h ▸ (hg'in x hxr).1)
            · rw [hg'out x hxr]; exact hxb
          simp [g, hxa, hxb, hg'x_ne_a, hg'x_ne_b, hg'inv x]
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hxr
      · exact ⟨by simp [g], by simp [g, hab.symm]⟩
      · exact ⟨by simp [g, hab.symm], by simp [g, hab, hab.symm]⟩
      · have hxa : x ≠ a := fun h => ha_rest (h ▸ hxr)
        have hxb : x ≠ b := fun h => hb_rest (h ▸ hxr)
        simp only [g, hxa, hxb, ↓reduceIte]
        exact ⟨List.mem_cons_of_mem a (List.mem_cons_of_mem b (hg'in x hxr).1), (hg'in x hxr).2⟩
    · intro x hx
      simp only [List.mem_cons, not_or] at hx
      simp [g, hx.1, hx.2.1, hg'out x hx.2.2]

/-- Linear alternating-edge property for Fink's theorem: even steps are `f`-edges,
odd internal steps are hypercube edges (`hammingDist = 1`). -/
def GoodAlt {d : ℕ} (f : (Fin d → Bool) → (Fin d → Bool)) (L : List (Fin d → Bool)) : Prop :=
  Even L.length ∧
  (∀ j, (hj : 2 * j + 1 < L.length) → L[2 * j + 1]'hj = f (L[2 * j]'(by omega))) ∧
  (∀ j, (hj : 2 * j + 2 < L.length) →
    hammingDist (L[2 * j + 1]'(by omega)) (L[2 * j + 2]'hj) = 1)

lemma goodAlt_append {d : ℕ} {f : (Fin d → Bool) → (Fin d → Bool)}
    {L₁ L₂ : List (Fin d → Bool)}
    (h1 : GoodAlt f L₁) (h2 : GoodAlt f L₂)
    (hjoin : ∀ (hne1 : L₁ ≠ []) (hne2 : L₂ ≠ []),
      hammingDist (L₁.getLast hne1) (L₂.head hne2) = 1) :
    GoodAlt f (L₁ ++ L₂) := by
  obtain ⟨⟨m1, hm1⟩, hev1, hodd1⟩ := h1
  obtain ⟨⟨m2, hm2⟩, hev2, hodd2⟩ := h2
  refine ⟨⟨m1 + m2, by simp; omega⟩, ?_, ?_⟩
  · intro j hj
    by_cases hlt : 2 * j + 1 < L₁.length
    · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
      exact hev1 j hlt
    · have hge : L₁.length ≤ 2 * j := by omega
      rw [List.getElem_append_right (by omega), List.getElem_append_right hge]
      have hidx1 : 2 * j - L₁.length = 2 * (j - m1) := by omega
      have hidx2 : 2 * j + 1 - L₁.length = 2 * (j - m1) + 1 := by omega
      simp only [hidx1, hidx2]
      exact hev2 (j - m1) (by simp at hj; omega)
  · intro j hj
    by_cases hlt : 2 * j + 2 < L₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact hodd1 j hlt
    · by_cases hmid : 2 * j + 2 = L₁.length
      · have hne1 : L₁ ≠ [] := by intro h; simp [h] at hmid
        have hne2 : L₂ ≠ [] := by intro h; simp [h] at hj; omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hsub : 2 * j + 2 - L₁.length = 0 := by omega
        simp only [hsub]
        have hl1 : L₁[2 * j + 1]'(by omega) = L₁.getLast hne1 := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have hl2 : L₂[0]'(by simp at hj; omega) = L₂.head hne2 := by
          rw [List.head_eq_getElem]
        rw [hl1, hl2]
        exact hjoin hne1 hne2
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hidx1 : 2 * j + 1 - L₁.length = 2 * (j - m1) + 1 := by omega
        have hidx2 : 2 * j + 2 - L₁.length = 2 * (j - m1) + 2 := by omega
        simp only [hidx1, hidx2]
        exact hodd2 (j - m1) (by simp at hj; omega)

/-- Split an even-length list `R` into contiguous even-length segments, cutting after every
second element `b` of a pair `(a, b)` where `isCross b = true`. -/
def splitPairs {α : Type*} (isCross : α → Bool) : List α → List (List α)
  | [] => []
  | [a] => [[a]]
  | a :: b :: rest =>
    if isCross b then
      [a, b] :: splitPairs isCross rest
    else
      match splitPairs isCross rest with
      | [] => [[a, b]]
      | seg :: segs => (a :: b :: seg) :: segs

lemma splitPairs_flatten {α : Type*} (isCross : α → Bool) :
    ∀ L : List α, (splitPairs isCross L).flatten = L
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    unfold splitPairs
    split_ifs with h
    · simp [splitPairs_flatten isCross rest]
    · have ih := splitPairs_flatten isCross rest
      cases hsp : splitPairs isCross rest with
      | nil =>
        rw [hsp] at ih
        simp only [List.flatten_nil] at ih
        subst ih; rfl
      | cons seg segs =>
        rw [hsp] at ih
        simp only [List.flatten_cons] at ih ⊢
        simpa [List.cons_append] using congrArg (fun l => a :: b :: l) ih

/-- Structural helper for `splitPairs`: does not require `isCross (R.head) = true`,
so the induction closes directly on both `isCross b = true` and `isCross b = false`. -/
lemma splitPairs_props_aux {d : ℕ} (isCross : (Fin d → Bool) → Bool)
    (f0 : (Fin d → Bool) → (Fin d → Bool)) :
    ∀ (R : List (Fin d → Bool)),
      Even R.length →
      (∀ (hne : R ≠ []), isCross (R.getLast hne) = true) →
      (∀ j, (hj : 2 * j + 1 < R.length) → hammingDist (R[2 * j]'(by omega)) (R[2 * j + 1]'hj) = 1) →
      (∀ j, (hj : 2 * j + 2 < R.length) → R[2 * j + 2]'hj = f0 (R[2 * j + 1]'(by omega))) →
      (∀ j, (hj : 2 * j + 2 < R.length) →
        isCross (R[2 * j + 1]'(by omega)) = isCross (R[2 * j + 2]'hj)) →
      (∀ (hne : R ≠ []), ∃ seg0 segs, splitPairs isCross R = seg0 :: segs ∧
        (∀ (h0 : seg0 ≠ []), seg0.head h0 = R.head hne) ∧
        (∀ seg ∈ segs, ∀ (hs : seg ≠ []), isCross (seg.head hs) = true)) ∧
      (∀ seg ∈ splitPairs isCross R,
        Even seg.length ∧ 2 ≤ seg.length ∧
        (∀ (hne : seg ≠ []), isCross (seg.getLast hne) = true) ∧
        (∀ j, (hj : 2 * j + 1 < seg.length) →
          hammingDist (seg[2 * j]'(by omega)) (seg[2 * j + 1]'hj) = 1) ∧
        (∀ j, (hj : 2 * j + 2 < seg.length) →
          seg[2 * j + 2]'hj = f0 (seg[2 * j + 1]'(by omega)) ∧
          isCross (seg[2 * j + 1]'(by omega)) = false) ∧
        (∀ i, (hi : i < seg.length) → isCross (seg[i]'hi) = true →
          i = 0 ∨ i + 1 = seg.length))
  | [], _, _, _, _, _ => ⟨fun h => (h rfl).elim, fun _ h => by simp [splitPairs] at h⟩
  | [_], hev, _, _, _, _ => by simp at hev
  | a :: b :: rest, hev, hlast, hq, hf0, hpres => by
    have hev_rest : Even rest.length := by
      obtain ⟨k, hk⟩ := hev; simp at hk; exact ⟨k - 1, by omega⟩
    have hq0 : hammingDist a b = 1 := hq 0 (by simp)
    have hq_rest : ∀ j, (hj : 2 * j + 1 < rest.length) →
        hammingDist (rest[2 * j]'(by omega)) (rest[2 * j + 1]'hj) = 1 := fun j hj => by
      have h := hq (j + 1) (by simp; omega)
      simpa [show 2 * (j + 1) = 2 * j + 2 by omega] using h
    have hf0_rest : ∀ j, (hj : 2 * j + 2 < rest.length) →
        rest[2 * j + 2]'hj = f0 (rest[2 * j + 1]'(by omega)) := fun j hj => by
      have h := hf0 (j + 1) (by simp; omega)
      simpa [show 2 * (j + 1) = 2 * j + 2 by omega] using h
    have hpres_rest : ∀ j, (hj : 2 * j + 2 < rest.length) →
        isCross (rest[2 * j + 1]'(by omega)) = isCross (rest[2 * j + 2]'hj) := fun j hj => by
      have h := hpres (j + 1) (by simp; omega)
      simpa [show 2 * (j + 1) = 2 * j + 2 by omega] using h
    have hlast_rest : ∀ (hne : rest ≠ []), isCross (rest.getLast hne) = true := by
      intro hne
      have : rest.getLast hne = (a :: b :: rest).getLast (List.cons_ne_nil _ _) := by
        cases rest with | nil => exact (hne rfl).elim | cons _ _ => simp
      rw [this]; exact hlast (List.cons_ne_nil _ _)
    obtain ⟨ih_hd, ih_all⟩ :=
      splitPairs_props_aux isCross f0 rest hev_rest hlast_rest hq_rest hf0_rest hpres_rest
    cases hcb : isCross b with
    | true =>
      have hsp_eq : splitPairs isCross (a :: b :: rest) = [a, b] :: splitPairs isCross rest := by
        simp [splitPairs, hcb]
      rw [hsp_eq]
      constructor
      · intro _
        refine ⟨[a, b], splitPairs isCross rest, rfl, fun _ => rfl, ?_⟩
        cases hrest : rest with
        | nil => simp [splitPairs]
        | cons c tl =>
          have hne_r : rest ≠ [] := by rw [hrest]; exact List.cons_ne_nil _ _
          obtain ⟨seg0, segs, hsp0, hhd0, htail0⟩ := ih_hd hne_r
          rw [← hrest, hsp0]
          intro seg hseg hs
          simp only [List.mem_cons] at hseg
          rcases hseg with rfl | hseg'
          · rw [hhd0 hs]
            have h0 := hpres 0 (by simp [hrest])
            simpa [hrest, hcb] using h0.symm
          · exact htail0 seg hseg' hs
      · intro seg hseg
        simp only [List.mem_cons] at hseg
        rcases hseg with rfl | hseg'
        · refine ⟨⟨1, rfl⟩, le_rfl, fun _ => by simpa using hcb, ?_, ?_, ?_⟩
          · intro j hj
            have hj0 : j = 0 := by simp at hj; omega
            subst hj0; exact hq0
          · intro j hj; simp at hj
          · intro i hi _; simp at hi ⊢; omega
        · exact ih_all seg hseg'
    | false =>
      have hrest_ne : rest ≠ [] := by
        intro hnil; subst hnil
        have hl := hlast (List.cons_ne_nil _ _)
        simp [hcb] at hl
      obtain ⟨seg0, segs, hsp0, hhd0, htail0⟩ := ih_hd hrest_ne
      have hsp_eq : splitPairs isCross (a :: b :: rest) = (a :: b :: seg0) :: segs := by
        simp [splitPairs, hcb, hsp0]
      have hseg0_props := ih_all seg0 (by rw [hsp0]; exact List.mem_cons_self ..)
      have hseg0_ne : seg0 ≠ [] := by
        intro hnil; have := hseg0_props.2.1; simp [hnil] at this
      have hc_eq : seg0[0]'(by have := hseg0_props.2.1; omega) = rest.head hrest_ne := by
        rw [← List.head_eq_getElem hseg0_ne, hhd0 hseg0_ne]
      have hf0_0 : rest.head hrest_ne = f0 b := by
        have h := hf0 0 (by cases rest with | nil => exact (hrest_ne rfl).elim | cons _ _ => simp)
        cases rest with | nil => exact (hrest_ne rfl).elim | cons _ _ => simpa using h
      have hc_false : isCross (seg0[0]'(by have := hseg0_props.2.1; omega)) = false := by
        rw [hc_eq]
        have h := hpres 0 (by cases rest with | nil => exact (hrest_ne rfl).elim | cons _ _ => simp)
        cases rest with | nil => exact (hrest_ne rfl).elim | cons _ _ => simpa [hcb] using h.symm
      rw [hsp_eq]
      constructor
      · intro _
        exact ⟨a :: b :: seg0, segs, rfl, fun _ => rfl, htail0⟩
      · intro seg hseg
        simp only [List.mem_cons] at hseg
        rcases hseg with rfl | hseg'
        · obtain ⟨⟨k0, hk0⟩, hge2, hlast0, hq0', hf0', hinter0⟩ := hseg0_props
          refine ⟨⟨k0 + 1, by simp; omega⟩, by simp, ?_, ?_, ?_, ?_⟩
          · intro _
            have : (a :: b :: seg0).getLast (List.cons_ne_nil _ _) = seg0.getLast hseg0_ne := by
              cases seg0 with | nil => exact (hseg0_ne rfl).elim | cons _ _ => simp
            rw [this]; exact hlast0 hseg0_ne
          · intro j hj
            cases j with
            | zero => exact hq0
            | succ j' =>
              have h := hq0' j' (by simp at hj; omega)
              simpa [show 2 * (j' + 1) = 2 * j' + 2 by omega] using h
          · intro j hj
            cases j with
            | zero =>
              simp only [Nat.mul_zero, zero_add, List.getElem_cons_succ, List.getElem_cons_zero]
              exact ⟨hc_eq.trans hf0_0, hcb⟩
            | succ j' =>
              have h := hf0' j' (by simp at hj; omega)
              simpa [show 2 * (j' + 1) = 2 * j' + 2 by omega] using h
          · intro i hi hci
            cases i with
            | zero => left; rfl
            | succ i' =>
              cases i' with
              | zero => simp [hcb] at hci
              | succ i'' =>
                simp only [List.getElem_cons_succ] at hci
                rcases hinter0 i'' (by simp at hi; omega) hci with h0 | hlast_i
                · subst h0; simp [hc_false] at hci
                · right; simp; omega
        · exact ih_all seg (by rw [hsp0]; exact List.mem_cons_of_mem seg0 hseg')

/-- Splice a block list into each even pair `(a, b)` of `L`. -/
def splicePairs {α β : Type*} (block : α → α → List β) : List α → List β
  | a :: b :: rest => block a b ++ splicePairs block rest
  | _ => []

/-- Base case `d = 2` of Fink's theorem. -/
lemma fink_list_dim2 (f : (Fin 2 → Bool) → (Fin 2 → Bool)) (hf : IsFpfInvolution f) :
    ∃ (L : List (Fin 2 → Bool)) (hlen : L.length = 2 ^ 2),
      L.Nodup ∧
      (∀ j, (hj : 2 * j + 1 < L.length) → L[2 * j + 1]'hj = f (L[2 * j]'(by omega))) ∧
      (∀ j, (hj : 2 * j + 1 < L.length) →
        hammingDist (L[2 * j + 1]'hj) (L[(2 * j + 2) % L.length]'(Nat.mod_lt _ (by omega))) = 1) := by
  let a : Fin 2 → Bool := fun _ => false
  let b : Fin 2 → Bool := f a
  have hab : b ≠ a := hf.2 a
  have hex_c_aux : ∀ b' : Fin 2 → Bool, b' ≠ (fun _ => false) →
      ∃ c : Fin 2 → Bool, c ≠ (fun _ => false) ∧ c ≠ b' ∧ hammingDist b' c = 1 := by
    decide
  obtain ⟨c, hca, hcb, hbc_hd⟩ := hex_c_aux b hab
  let d' : Fin 2 → Bool := f c
  have hda : d' ≠ a := by intro h; exact hcb (hf.injective (h.trans (hf.1 a).symm))
  have hdb : d' ≠ b := by intro h; exact hca (hf.injective h)
  have hdc : d' ≠ c := hf.2 c
  have hda_aux : ∀ b' c' d'' : Fin 2 → Bool,
      b' ≠ (fun _ => false) → c' ≠ (fun _ => false) → c' ≠ b' → hammingDist b' c' = 1 →
      d'' ≠ (fun _ => false) → d'' ≠ b' → d'' ≠ c' → hammingDist d'' (fun _ => false) = 1 := by
    intro b' c' d''
    fin_cases b' <;> fin_cases c' <;> fin_cases d'' <;> decide
  have hda_hd : hammingDist d' a = 1 := hda_aux b c d' hab hca hcb hbc_hd hda hdb hdc
  let L : List (Fin 2 → Bool) := [a, b, c, d']
  refine ⟨L, rfl, ?_, ?_, ?_⟩
  · simp [L, a, hab.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm]
  · intro j hj
    have : j = 0 ∨ j = 1 := by simp [L] at hj; omega
    rcases this with rfl | rfl <;> rfl
  · intro j hj
    have : j = 0 ∨ j = 1 := by simp [L] at hj; omega
    rcases this with rfl | rfl
    · exact hbc_hd
    · simpa [L] using hda_hd

@[simp] lemma bcons_zero {k : ℕ} (b : Bool) (u : Fin k → Bool) : bcons b u 0 = b := rfl

@[simp] lemma tail_bcons {k : ℕ} (b : Bool) (u : Fin k → Bool) : Fin.tail (bcons b u) = u := by
  funext i; rfl

/-- Extract the even-indexed elements of a list (`L[0], L[2], ...`). -/
def evenOf {α : Type*} : List α → List α
  | a :: _ :: rest => a :: evenOf rest
  | _ => []

lemma mem_of_mem_evenOf {α : Type*} : ∀ (L : List α) (x : α), x ∈ evenOf L → x ∈ L
  | [], _, h => by simp [evenOf] at h
  | [_], _, h => by simp [evenOf] at h
  | a :: b :: rest, x, h => by
    simp only [evenOf, List.mem_cons] at h
    rcases h with rfl | h'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (mem_of_mem_evenOf rest x h'))

/-- Fink's Theorem (2007): for every `d ≥ 2` and every fixed-point-free involution `f` on
`Fin d → Bool`, there is a cyclic Hamiltonian vertex list `L` of `Q_d` whose even steps are
`f`-edges and whose odd steps are `Q_d`-edges. -/
lemma fink_list : ∀ (d : ℕ), 2 ≤ d →
    ∀ (f : (Fin d → Bool) → (Fin d → Bool)), IsFpfInvolution f →
    ∃ (L : List (Fin d → Bool)) (hlen : L.length = 2 ^ d),
      L.Nodup ∧
      (∀ j, (hj : 2 * j + 1 < L.length) → L[2 * j + 1]'hj = f (L[2 * j]'(by omega))) ∧
      (∀ j, (hj : 2 * j + 1 < L.length) →
        hammingDist (L[2 * j + 1]'hj) (L[(2 * j + 2) % L.length]'(Nat.mod_lt _ (by omega))) = 1)
  | 0, hd, _, _ => by omega
  | 1, hd, _, _ => by omega
  | 2, _, f, hf => fink_list_dim2 f hf
  | d + 3, _, f, hf => by
    classical
    -- Let `n = d + 2 ≥ 2`, so we are in dimension `n + 1 = d + 3`.
    -- Step 1: find a coordinate `i0` crossed by `f`, and swap it to coordinate `0`.
    let x0 : Fin (d + 3) → Bool := fun _ => false
    have hx0_ne : f x0 ≠ x0 := hf.2 x0
    have hex_coord : ∃ i0 : Fin (d + 3), f x0 i0 ≠ x0 i0 := by
      by_contra hall
      push_neg at hall
      exact hx0_ne (funext hall)
    obtain ⟨i0, hi0⟩ := hex_coord
    let σ : Equiv.Perm (Fin (d + 3)) := Equiv.swap 0 i0
    let permV : (Fin (d + 3) → Bool) ≃ (Fin (d + 3) → Bool) :=
      Equiv.arrowCongr σ (Equiv.refl Bool)
    have hpermV_hd : ∀ x y, hammingDist (permV x) (permV y) = hammingDist x y := by
      intro x y
      simp only [hammingDist, Finset.card_filter]
      exact Fintype.sum_equiv σ.symm _ _ (fun i => by simp [permV, Equiv.arrowCongr])
    let g : (Fin (d + 3) → Bool) → (Fin (d + 3) → Bool) := fun x => permV (f (permV.symm x))
    have hg : IsFpfInvolution g := by
      refine ⟨fun x => by simp [g, hf.1], fun x h => hf.2 (permV.symm x) ?_⟩
      simpa [g] using congrArg permV.symm h
    have hg_cross_ex : ∃ u : Fin (d + 2) → Bool, (g (bcons false u)) 0 = true := by
      let y := permV x0
      have hy0 : y 0 = false := by simp [y, permV, x0]
      have hgy0 : g y 0 = true := by
        have hxx : permV.symm y = x0 := permV.symm_apply_apply x0
        have : g y 0 = f x0 i0 := by
          dsimp only [g]
          rw [hxx]
          simp [permV, σ, Equiv.arrowCongr]
        rw [this]
        cases h : f x0 i0 <;> simp_all [x0]
      refine ⟨Fin.tail y, ?_⟩
      have hb : bcons false (Fin.tail y) = y := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [bcons, hy0]
        · simp [bcons, Fin.tail]
      rwa [hb]
    -- Step 2: split along coordinate 0 into Q^0 and Q^1.
    let isCross0 : (Fin (d + 2) → Bool) → Bool := fun u => (g (bcons false u)) 0
    let R0 : Finset (Fin (d + 2) → Bool) := Finset.univ.filter fun u => isCross0 u = true
    have hR0_ne : R0.Nonempty := by
      obtain ⟨u, hu⟩ := hg_cross_ex
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    -- Non-crossing elements of Q^0 are paired by `g`, so `R0ᶜ` has even cardinality.
    let g0_int : (Fin (d + 2) → Bool) → (Fin (d + 2) → Bool) := fun u => Fin.tail (g (bcons false u))
    have hg0_int_prop : ∀ u, isCross0 u = false →
        isCross0 (g0_int u) = false ∧ g0_int (g0_int u) = u ∧ g0_int u ≠ u := by
      intro u hu
      have hgb : bcons false (g0_int u) = g (bcons false u) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [bcons, isCross0] using hu.symm
        · simp [bcons, g0_int, Fin.tail]
      have hgg : g (bcons false (g0_int u)) = bcons false u := by
        rw [hgb, hg.1]
      refine ⟨?_, ?_, ?_⟩
      · simp [isCross0, hgg]
      · simp [g0_int, hgg]
      · intro heq
        rw [heq] at hgb
        exact hg.2 (bcons false u) hgb.symm
    have hR0_even : Even R0.card := by
      let S := R0ᶜ
      have hS_even : Even S.card := by
        -- Build an fpf involution on the whole type extending `g0_int` on `S`, or use `even_card_of_fpf_involution`
        -- Actually `S` is closed under `g0_int`; we only need `g0_int` to be an fpf involution on `S`!
        -- Let's prove `Even S.card` directly by strong induction on `S.card`? No, we can extend `g0_int` on `S`
        -- by flipping coordinate 0 outside `S`! Wait: `g0_int` might map `u ∉ S` into `S`, so instead
        -- define `h_ext u := if u ∈ S then g0_int u else ...` - even simpler, do 8-line strong induction on `n = T.card`!
        have haux : ∀ (n : ℕ) (T : Finset (Fin (d + 2) → Bool)), T.card = n →
            (∀ u ∈ T, isCross0 u = false ∧ g0_int u ∈ T) → Even T.card := by
          intro n
          induction n using Nat.strong_induction_on with
          | _ n ih =>
            intro T hcard hT
            by_cases hem : T = ∅
            · subst hem; simp
            · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hem
              obtain ⟨ha_nc, hga_mem⟩ := hT a ha
              obtain ⟨_, hgga, hga_ne⟩ := hg0_int_prop a ha_nc
              let T' := (T.erase a).erase (g0_int a)
              have hcard' : T'.card + 2 = T.card := by
                have h1 := Finset.card_erase_add_one ha
                have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hga_ne, hga_mem⟩)
                dsimp only [T']
                omega
              have hT' : ∀ u ∈ T', isCross0 u = false ∧ g0_int u ∈ T' := by
                intro u hu
                have hu1 : u ≠ g0_int a := (Finset.mem_erase.mp hu).1
                have hu2 : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
                have huT : u ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
                obtain ⟨hu_nc, hgu_mem⟩ := hT u huT
                obtain ⟨_, hggu, _⟩ := hg0_int_prop u hu_nc
                refine ⟨hu_nc, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hgu_mem⟩⟩⟩
                · intro h
                  have := congrArg g0_int h
                  rw [hggu, hgga] at this
                  exact hu2 this
                · intro h
                  have := congrArg g0_int h
                  rw [hggu] at this
                  exact hu1 this
              obtain ⟨k, hk⟩ := ih T'.card (by omega) T' rfl hT'
              exact ⟨k + 1, by omega⟩
        apply haux S.card S rfl
        intro u hu
        have hu_nc : isCross0 u = false := by
          have : u ∉ R0 := Finset.mem_compl.mp hu
          simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and] at this
          cases h : isCross0 u <;> simp_all
        refine ⟨hu_nc, Finset.mem_compl.mpr ?_⟩
        simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [(hg0_int_prop u hu_nc).1]
        simp
      have htot : R0.card + S.card = 2 ^ (d + 2) := by
        have := Finset.card_add_card_compl R0
        simpa [S] using this
      have hpow_even : Even (2 ^ (d + 2)) := ⟨2 ^ (d + 1), by rw [Nat.pow_succ]; ring⟩
      obtain ⟨k1, hk1⟩ := hS_even
      obtain ⟨k2, hk2⟩ := hpow_even
      exact ⟨k2 - k1, by omega⟩
    -- Pair up `R0` arbitrarily to form `f0 : (Fin (d + 2) → Bool) → (Fin (d + 2) → Bool)`.
    obtain ⟨pairR0, hpair_inv, hpair_in, hpair_out⟩ :=
      exists_involution_on_list R0.toList (Finset.nodup_toList R0) (by simpa using hR0_even)
    let f0 : (Fin (d + 2) → Bool) → (Fin (d + 2) → Bool) :=
      fun u => if isCross0 u then pairR0 u else g0_int u
    have hf0_cross : ∀ u, isCross0 (f0 u) = isCross0 u := by
      intro u
      cases hu : isCross0 u with
      | true =>
        have hu_mem : u ∈ R0.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
        have hpu := (hpair_in u hu_mem).1
        have hpu' := (Finset.mem_filter.mp (Finset.mem_toList.mp hpu)).2
        simp [f0, hu, hpu']
      | false =>
        simp [f0, hu, (hg0_int_prop u hu).1]
    have hf0_inv : IsFpfInvolution f0 := by
      constructor
      · intro u
        cases hu : isCross0 u with
        | true =>
          have h1 : isCross0 (f0 u) = true := by rw [hf0_cross, hu]
          have h2 : isCross0 (pairR0 u) = true := by simpa [f0, hu] using h1
          simp [f0, hu, h2, hpair_inv u]
        | false =>
          have h1 : isCross0 (g0_int u) = false := (hg0_int_prop u hu).1
          simp [f0, hu, h1, (hg0_int_prop u hu).2.1]
      · intro u
        cases hu : isCross0 u with
        | true =>
          have hu_mem : u ∈ R0.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
          simpa [f0, hu] using (hpair_in u hu_mem).2
        | false =>
          simpa [f0, hu] using (hg0_int_prop u hu).2.2
    -- Step 3: apply IH to `(d + 2, f0)` to obtain `L0`.
    obtain ⟨L0, hL0len, hL0nd, hL0ev, hL0odd⟩ := fink_list (d + 2) (by omega) f0 hf0_inv
    -- Find an even index `2 * j0` in `L0` with `isCross0 L0[2 * j0] = true`.
    obtain ⟨u_c, hu_c⟩ := hR0_ne
    have hu_c_cross : isCross0 u_c = true := (Finset.mem_filter.mp hu_c).2
    have hu_c_mem : u_c ∈ L0 := by
      have hfin : L0.toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hL0nd, hL0len]; simp
      exact List.mem_toFinset.mp (hfin ▸ Finset.mem_univ u_c)
    obtain ⟨idx_c, hidx_c, hL0_idx_c⟩ := List.getElem_of_mem hu_c_mem
    let j0 := idx_c / 2
    have hj0 : 2 * j0 + 1 < L0.length := by
      have : L0.length % 2 = 0 := by rw [hL0len, Nat.pow_succ]; omega
      omega
    have hL0_2j0_cross : isCross0 (L0[2 * j0]'(by omega)) = true := by
      by_cases hev_idx : idx_c % 2 = 0
      · have : 2 * j0 = idx_c := by omega
        simpa [this, hL0_idx_c] using hu_c_cross
      · have hodd_idx : 2 * j0 + 1 = idx_c := by omega
        have heq := hL0ev j0 hj0
        have h1 : f0 (L0[2 * j0]'(by omega)) = u_c := by simpa [hodd_idx, hL0_idx_c] using heq.symm
        have := congrArg isCross0 h1
        rw [hf0_cross] at this
        exact this.trans hu_c_cross
    have hL0_2j0_1_cross : isCross0 (L0[2 * j0 + 1]'hj0) = true := by
      rw [hL0ev j0 hj0, hf0_cross]; exact hL0_2j0_cross
    -- Rotate `L0` by `2 * j0 + 1` to get `R`, which starts and ends at crossing vertices!
    let R := L0.rotate (2 * j0 + 1)
    have hRlen : R.length = 2 ^ (d + 2) := by simp [R, hL0len]
    have hRnd : R.Nodup := (List.rotate_perm L0 (2 * j0 + 1)).nodup_iff.mpr hL0nd
    have hRget : ∀ k (hk : k < R.length),
        R[k]'hk = L0[(k + (2 * j0 + 1)) % L0.length]'(Nat.mod_lt _ (by omega)) := fun k hk =>
      List.getElem_rotate (l := L0) (n := 2 * j0 + 1) (k := k) (by simpa [R] using hk)
    have hR_even : Even R.length := ⟨2 ^ (d + 1), by rw [hRlen, Nat.pow_succ]; ring⟩
    have hR_ne : R ≠ [] := by
      intro h; rw [h] at hRlen; exact Nat.ne_of_lt (by positivity) hRlen
    have hR_head_cross : isCross0 (R.head hR_ne) = true := by
      rw [List.head_eq_getElem, hRget 0 (by rw [hRlen]; positivity)]
      simpa [Nat.mod_eq_of_lt hj0] using hL0_2j0_1_cross
    have hR_last_cross : ∀ (hne : R ≠ []), isCross0 (R.getLast hne) = true := by
      intro hne
      rw [List.getLast_eq_getElem, hRget (R.length - 1) (by rw [hRlen]; exact Nat.sub_lt (by positivity) (by omega))]
      have hmod : (R.length - 1 + (2 * j0 + 1)) % L0.length = 2 * j0 := by
        have h1 : R.length - 1 + (2 * j0 + 1) = 2 * j0 + L0.length := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simpa [hmod] using hL0_2j0_cross
    have hL0len_even : L0.length % 2 = 0 := by rw [hL0len, Nat.pow_succ]; omega
    have hR_q : ∀ k, (hk : 2 * k + 1 < R.length) →
        hammingDist (R[2 * k]'(by omega)) (R[2 * k + 1]'hk) = 1 := by
      intro k hk
      rw [hRget (2 * k) (by omega), hRget (2 * k + 1) hk]
      let m := (2 * k + (2 * j0 + 1)) % L0.length
      have hm_lt : m < L0.length := Nat.mod_lt _ (by omega)
      have hm_odd : m % 2 = 1 := by
        have h1 : (2 * k + (2 * j0 + 1)) % 2 = 1 := by omega
        have h2 : m % 2 = (2 * k + (2 * j0 + 1)) % 2 := by
          dsimp [m]; exact Nat.mod_mod_of_dvd _ ⟨L0.length / 2, by omega⟩
        omega
      have hnxt : (2 * k + 1 + (2 * j0 + 1)) % L0.length = (m + 1) % L0.length := by
        dsimp [m]; rw [Nat.mod_add_mod]; congr 1; omega
      have hodd := hL0odd (m / 2) (by omega)
      have hm1 : 2 * (m / 2) + 1 = m := by omega
      have hm2 : 2 * (m / 2) + 2 = m + 1 := by omega
      simp only [hm1, hm2] at hodd
      simpa only [hnxt] using hodd
    have hR_f0 : ∀ k, (hk : 2 * k + 2 < R.length) →
        R[2 * k + 2]'hk = f0 (R[2 * k + 1]'(by omega)) := by
      intro k hk
      rw [hRget (2 * k + 2) hk, hRget (2 * k + 1) (by omega)]
      let m := (2 * k + 1 + (2 * j0 + 1)) % L0.length
      have hm_lt : m < L0.length := Nat.mod_lt _ (by omega)
      have hm_even : m % 2 = 0 := by
        have h1 : (2 * k + 1 + (2 * j0 + 1)) % 2 = 0 := by omega
        have h2 : m % 2 = (2 * k + 1 + (2 * j0 + 1)) % 2 := by
          dsimp [m]; exact Nat.mod_mod_of_dvd _ ⟨L0.length / 2, by omega⟩
        omega
      have hnxt : (2 * k + 2 + (2 * j0 + 1)) % L0.length = m + 1 := by
        have h1 : (2 * k + 2 + (2 * j0 + 1)) % L0.length = (m + 1) % L0.length := by
          dsimp [m]; rw [Nat.mod_add_mod]; congr 1; omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hev := hL0ev (m / 2) (by omega)
      have hm0 : 2 * (m / 2) = m := by omega
      simp only [hm0] at hev
      simpa only [hnxt] using hev
    have hR_pres : ∀ k, (hk : 2 * k + 2 < R.length) →
        isCross0 (R[2 * k + 1]'(by omega)) = isCross0 (R[2 * k + 2]'hk) := by
      intro k hk
      rw [hR_f0 k hk, hf0_cross]
    -- Step 4: split `R` into segments via `splitPairs`.
    let segs := splitPairs isCross0 R
    have hsegs_flat : segs.flatten = R := splitPairs_flatten isCross0 R
    obtain ⟨hsegs_hd, hsegs_all⟩ :=
      splitPairs_props_aux isCross0 f0 R hR_even hR_last_cross hR_q hR_f0 hR_pres
    have hsegs_ends_cross : ∀ seg ∈ segs, ∀ (hne : seg ≠ []),
        isCross0 (seg.head hne) = true ∧ isCross0 (seg.getLast hne) = true := by
      obtain ⟨seg0, rest_s, hsp0, hhd0, htail0⟩ := hsegs_hd hR_ne
      intro seg hseg hne
      refine ⟨?_, (hsegs_all seg hseg).2.2.1 hne⟩
      dsimp only [segs] at hseg
      rw [hsp0, List.mem_cons] at hseg
      rcases hseg with rfl | hseg'
      · rw [hhd0 hne]; exact hR_head_cross
      · exact htail0 seg hseg' hne
    -- Every segment `seg ∈ segs` is nonempty, Nodup, and its two endpoints are distinct.
    have hsegs_ne : ∀ seg ∈ segs, seg ≠ [] := by
      intro seg hseg hnil
      have := (hsegs_all seg hseg).2.1; simp [hnil] at this
    -- Step 5: define `f1` on `Q^1` by pairing the `Q^1`-partners of `(seg.head, seg.getLast)`
    -- for each `seg ∈ segs`, and keeping internal `g`-edges of `Q^1`.
    let isCross1 : (Fin (d + 2) → Bool) → Bool := fun v => !(g (bcons true v)) 0
    let crossTo1 : (Fin (d + 2) → Bool) → (Fin (d + 2) → Bool) := fun u => Fin.tail (g (bcons false u))
    let crossTo0 : (Fin (d + 2) → Bool) → (Fin (d + 2) → Bool) := fun v => Fin.tail (g (bcons true v))
    have hcross_bi1 : ∀ u, isCross0 u = true →
        bcons true (crossTo1 u) = g (bcons false u) ∧ isCross1 (crossTo1 u) = true ∧
        crossTo0 (crossTo1 u) = u := by
      intro u hu
      have hgb : bcons true (crossTo1 u) = g (bcons false u) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [bcons, isCross0] using hu.symm
        · simp [bcons, crossTo1, Fin.tail]
      have hgg : g (bcons true (crossTo1 u)) = bcons false u := by rw [hgb, hg.1]
      exact ⟨hgb, by simp [isCross1, hgg], by simp [crossTo0, hgg]⟩
    have hcross_bi0 : ∀ v, isCross1 v = true →
        bcons false (crossTo0 v) = g (bcons true v) ∧ isCross0 (crossTo0 v) = true ∧
        crossTo1 (crossTo0 v) = v := by
      intro v hv
      have hv0 : (g (bcons true v)) 0 = false := by
        simpa [isCross1] using hv
      have hgb : bcons false (crossTo0 v) = g (bcons true v) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [bcons] using hv0.symm
        · simp [bcons, crossTo0, Fin.tail]
      have hgg : g (bcons false (crossTo0 v)) = bcons true v := by rw [hgb, hg.1]
      exact ⟨hgb, by simp [isCross0, hgg], by simp [crossTo1, hgg]⟩
    -- For every `u ∈ R0`, there is a unique segment in `segs` having `u` as head or getLast!
    have hex_seg_for_cross : ∀ u, isCross0 u = true →
        ∃ seg ∈ segs, ∃ (hne : seg ≠ []), u = seg.head hne ∨ u = seg.getLast hne := by
      intro u hu
      have hu_mem : u ∈ segs.flatten := by
        rw [hsegs_flat]
        have hfin : R.toFinset = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [List.toFinset_card_of_nodup hRnd, hRlen]; simp
        exact List.mem_toFinset.mp (hfin ▸ Finset.mem_univ u)
      obtain ⟨seg, hseg, hu_seg⟩ := List.mem_flatten.mp hu_mem
      obtain ⟨i, hi, hsi⟩ := List.getElem_of_mem hu_seg
      have hne := hsegs_ne seg hseg
      rcases (hsegs_all seg hseg).2.2.2.2.2 i hi (by simpa [hsi] using hu) with rfl | hlast_i
      · exact ⟨seg, hseg, hne, Or.inl (by rw [List.head_eq_getElem, hsi])⟩
      · exact ⟨seg, hseg, hne, Or.inr (by rw [List.getLast_eq_getElem]; simp [← hsi, show seg.length - 1 = i by omega])⟩
    -- Since `segs.flatten = R` is `Nodup`, any two occurrences of a vertex in `segs` are the same
    -- segment and same index!
    have hsegs_disj : ∀ s₁ ∈ segs, ∀ s₂ ∈ segs, ∀ x, x ∈ s₁ → x ∈ s₂ → s₁ = s₂ := by
      intro s₁ hs₁ s₂ hs₂ x hx₁ hx₂
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hs₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hs₂
      by_contra hne_s
      have hi_ne : i₁ ≠ i₂ := fun h => hne_s (by subst h; rfl)
      have hpw := List.nodup_flatten.mp (hsegs_flat ▸ hRnd)
      have hdisj := (List.pairwise_iff_getElem.mp hpw.2)
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · exact hdisj i₁ i₂ hi₁ hi₂ hlt hx₁ hx₂
      · exact hdisj i₂ i₁ hi₂ hi₁ hgt hx₂ hx₁
    have hseg_hd_ne_last : ∀ seg ∈ segs, ∀ (hne : seg ≠ []), seg.head hne ≠ seg.getLast hne := by
      intro seg hseg hne heq
      have hnd_seg : seg.Nodup := (List.nodup_flatten.mp (hsegs_flat ▸ hRnd)).1 seg hseg
      have hlen2 : 2 ≤ seg.length := (hsegs_all seg hseg).2.1
      rw [List.head_eq_getElem, List.getLast_eq_getElem] at heq
      have hinj := List.nodup_iff_injective_getElem.mp hnd_seg
      have := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨seg.length - 1, by omega⟩) heq
      simp at this; omega
    -- Define `segPartner : (Fin (d + 2) → Bool) → (Fin (d + 2) → Bool)` on `R0` by swapping
    -- `seg.head ↔ seg.getLast`.
    let segPartner : (Fin (d + 2) → Bool) → (Fin (d + 2) → Bool) := fun u =>
      if hu : isCross0 u = true then
        let seg := (hex_seg_for_cross u hu).choose
        have hne : seg ≠ [] := (hex_seg_for_cross u hu).choose_spec.2.choose
        if u = seg.head hne then seg.getLast hne else seg.head hne
      else u
    have hchoose_seg : ∀ (u : Fin (d + 2) → Bool) (hu : isCross0 u = true)
        (seg : List (Fin (d + 2) → Bool)), seg ∈ segs → u ∈ seg →
        (hex_seg_for_cross u hu).choose = seg := by
      intro u hu seg hseg hu_seg
      let s := (hex_seg_for_cross u hu).choose
      have hs_mem : s ∈ segs := (hex_seg_for_cross u hu).choose_spec.1
      have hne' : s ≠ [] := (hex_seg_for_cross u hu).choose_spec.2.choose
      have hmem_in : u ∈ s := by
        have hside : u = s.head hne' ∨ u = s.getLast hne' :=
          (hex_seg_for_cross u hu).choose_spec.2.choose_spec
        rcases hside with h | h
        · rw [h]; exact List.head_mem hne'
        · rw [h]; exact List.getLast_mem hne'
      exact hsegs_disj s hs_mem seg hseg u hmem_in hu_seg
    have hsegPartner_spec : ∀ seg ∈ segs, ∀ (hne : seg ≠ []),
        segPartner (seg.head hne) = seg.getLast hne ∧
        segPartner (seg.getLast hne) = seg.head hne := by
      intro seg hseg hne
      obtain ⟨hhd_c, hlast_c⟩ := hsegs_ends_cross seg hseg hne
      have hne_hl := hseg_hd_ne_last seg hseg hne
      constructor
      · simp only [segPartner, hhd_c, ↓reduceDIte]
        have hEq := hchoose_seg (seg.head hne) hhd_c seg hseg (List.head_mem hne)
        simp only [hEq, ↓reduceIte]
      · simp only [segPartner, hlast_c, ↓reduceDIte]
        have hEq := hchoose_seg (seg.getLast hne) hlast_c seg hseg (List.getLast_mem hne)
        simp only [hEq, hne_hl.symm, ↓reduceIte]
    -- Now define `f1` on `Q^1`!
    let g1_int : (Fin (d + 2) → Bool) → (Fin (d + 2) → Bool) := fun v => Fin.tail (g (bcons true v))
    have hg1_int_prop : ∀ v, isCross1 v = false →
        bcons true (g1_int v) = g (bcons true v) ∧
        isCross1 (g1_int v) = false ∧ g1_int (g1_int v) = v ∧ g1_int v ≠ v := by
      intro v hv
      have hv0 : (g (bcons true v)) 0 = true := by simpa [isCross1] using hv
      have hgb : bcons true (g1_int v) = g (bcons true v) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [bcons] using hv0.symm
        · simp [bcons, g1_int, Fin.tail]
      have hgg : g (bcons true (g1_int v)) = bcons true v := by rw [hgb, hg.1]
      exact ⟨hgb, by simp [isCross1, hgg], by simp [g1_int, hgg],
        fun heq => hg.2 (bcons true v) (by rw [heq] at hgb; exact hgb.symm)⟩
    let f1 : (Fin (d + 2) → Bool) → (Fin (d + 2) → Bool) := fun v =>
      if isCross1 v then crossTo1 (segPartner (crossTo0 v)) else g1_int v
    have hf1_inv : IsFpfInvolution f1 := by
      constructor
      · intro v
        cases hv : isCross1 v with
        | false =>
          have h1 := hg1_int_prop v hv
          simp [f1, hv, h1.2.1, h1.2.2.1]
        | true =>
          have h0 := hcross_bi0 v hv
          obtain ⟨seg, hseg, hne, hside⟩ := hex_seg_for_cross (crossTo0 v) h0.2.1
          obtain ⟨hsp1, hsp2⟩ := hsegPartner_spec seg hseg hne
          obtain ⟨hhd_c, hlast_c⟩ := hsegs_ends_cross seg hseg hne
          rcases hside with hside | hside
          · have hsp : segPartner (crossTo0 v) = seg.getLast hne := by rw [hside, hsp1]
            have hbi := hcross_bi1 (seg.getLast hne) hlast_c
            simp only [f1, hv, ↓reduceIte, hsp, hbi.2.1, hbi.2.2, hsp2, ← hside, h0.2.2]
          · have hsp : segPartner (crossTo0 v) = seg.head hne := by rw [hside, hsp2]
            have hbi := hcross_bi1 (seg.head hne) hhd_c
            simp only [f1, hv, ↓reduceIte, hsp, hbi.2.1, hbi.2.2, hsp1, ← hside, h0.2.2]
      · intro v
        cases hv : isCross1 v with
        | false => simpa [f1, hv] using (hg1_int_prop v hv).2.2.2
        | true =>
          have h0 := hcross_bi0 v hv
          obtain ⟨seg, hseg, hne, hside⟩ := hex_seg_for_cross (crossTo0 v) h0.2.1
          obtain ⟨hsp1, hsp2⟩ := hsegPartner_spec seg hseg hne
          obtain ⟨hhd_c, hlast_c⟩ := hsegs_ends_cross seg hseg hne
          have hne_hl := hseg_hd_ne_last seg hseg hne
          simp only [f1, hv, ↓reduceIte]
          intro heq
          have h1 := congrArg crossTo0 heq
          rcases hside with hside | hside
          · rw [hside, hsp1, (hcross_bi1 _ hlast_c).2.2] at h1
            exact hne_hl h1.symm
          · rw [hside, hsp2, (hcross_bi1 _ hhd_c).2.2] at h1
            exact hne_hl h1
    -- Step 6: apply IH to `(d + 2, f1)` to obtain `L1`.
    obtain ⟨L1, hL1len, hL1nd, hL1ev, hL1odd⟩ := fink_list (d + 2) (by omega) f1 hf1_inv
    -- Step 7: define the splicing block for each pair `(u1, v1)` (where `v1 = f1 u1`).
    let segFor : (Fin (d + 2) → Bool) → List (Fin (d + 2) → Bool) := fun u1 =>
      if h : isCross1 u1 = true then
        let u0 := crossTo0 u1
        have hu0 : isCross0 u0 = true := (hcross_bi0 u1 h).2.1
        let seg := (hex_seg_for_cross u0 hu0).choose
        have hne : seg ≠ [] := (hex_seg_for_cross u0 hu0).choose_spec.2.choose
        if u0 = seg.head hne then seg else seg.reverse
      else []
    let block : (Fin (d + 2) → Bool) → (Fin (d + 2) → Bool) → List (Fin (d + 3) → Bool) :=
      fun u1 v1 =>
        if isCross1 u1 then
          [bcons true u1] ++ (segFor u1).map (bcons false) ++ [bcons true v1]
        else
          [bcons true u1, bcons true v1]
    have hblock_ne : ∀ u1 v1, block u1 v1 ≠ [] := by
      intro u1 v1; dsimp [block]; split_ifs <;> simp
    have hblock_head : ∀ u1 v1, (block u1 v1).head (hblock_ne u1 v1) = bcons true u1 := by
      intro u1 v1; dsimp [block]; split_ifs <;> simp
    have hblock_last : ∀ u1 v1, (block u1 v1).getLast (hblock_ne u1 v1) = bcons true v1 := by
      intro u1 v1; dsimp [block]; split_ifs <;> simp
    -- Helper: `block u1 (f1 u1)` satisfies `GoodAlt g`!
    have hblock_alt : ∀ u1, GoodAlt g (block u1 (f1 u1)) := by
      intro u1
      cases hu1 : isCross1 u1 with
      | false =>
        have h1 := hg1_int_prop u1 hu1
        simp only [block, hu1, Bool.false_eq_true, ↓reduceIte, f1]
        refine ⟨⟨1, rfl⟩, ?_, ?_⟩
        · intro j hj
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0; exact h1.1
        · intro j hj; simp at hj
      | true =>
        have h0 := hcross_bi0 u1 hu1
        let u0 := crossTo0 u1
        have hu0 : isCross0 u0 = true := h0.2.1
        set seg := (hex_seg_for_cross u0 hu0).choose
        have hseg_mem : seg ∈ segs := (hex_seg_for_cross u0 hu0).choose_spec.1
        have hne : seg ≠ [] := (hex_seg_for_cross u0 hu0).choose_spec.2.choose
        have hside := (hex_seg_for_cross u0 hu0).choose_spec.2.choose_spec
        obtain ⟨⟨m_s, hm_s⟩, hge2, hlast_c, hq_s, hf0_s, _⟩ := hsegs_all seg hseg_mem
        obtain ⟨hhd_c, _⟩ := hsegs_ends_cross seg hseg_mem hne
        obtain ⟨hsp1, hsp2⟩ := hsegPartner_spec seg hseg_mem hne
        -- Let `P := segFor u1` (either `seg` or `seg.reverse`).
        -- Check `P`'s properties: length `2 * m_s ≥ 2`, `P[0] = u0`, `P[2*m_s - 1] = segPartner u0`,
        -- `(P[2s], P[2s+1])` has `hammingDist = 1`, `(P[2s+1], P[2s+2])` is an internal `g`-edge in `Q^0`.
        let P := segFor u1
        have hP_eq : P = if u0 = seg.head hne then seg else seg.reverse := by
          simp only [P, segFor, hu1, ↓reduceDIte]
          rfl
        have hP_len : P.length = 2 * m_s := by
          rw [hP_eq]; split_ifs <;> (simp [hm_s]; omega)
        have hP_0 : P[0]'(by omega) = u0 := by
          have hget : ∀ (Q : List (Fin (d + 2) → Bool)) (hQ : P = Q),
              P[0]'(by omega) = Q[0]'(by rw [← hQ]; omega) := fun Q hQ => by subst hQ; rfl
          rw [hget _ hP_eq]
          split_ifs with h
          · rw [← List.head_eq_getElem hne]; exact h.symm
          · rcases hside with h1 | h2
            · exact (h h1).elim
            · simp only [List.getElem_reverse, Nat.sub_zero]
              rw [← List.getLast_eq_getElem hne, h2]
        have hP_last : P[2 * m_s - 1]'(by omega) = segPartner u0 := by
          have hget : ∀ (Q : List (Fin (d + 2) → Bool)) (hQ : P = Q),
              P[2 * m_s - 1]'(by omega) = Q[2 * m_s - 1]'(by rw [← hQ]; omega) := fun Q hQ => by subst hQ; rfl
          rw [hget _ hP_eq]
          split_ifs with h
          · have h1 : seg.length - 1 = 2 * m_s - 1 := by omega
            simp only [← h1]
            rw [← List.getLast_eq_getElem hne, h, hsp1]
          · rcases hside with h1 | h2
            · exact (h h1).elim
            · simp only [List.getElem_reverse]
              have : seg.length - 1 - (2 * m_s - 1) = 0 := by omega
              simp only [this, ← List.head_eq_getElem hne]
              rw [h2, hsp2]
        have hP_q : ∀ s, (hs : 2 * s + 1 < P.length) →
            hammingDist (P[2 * s]'(by omega)) (P[2 * s + 1]'hs) = 1 := by
          intro s hs
          simp only [hP_eq]
          split_ifs
          · exact hq_s s (by rw [hP_len] at hs; omega)
          · simp only [List.getElem_reverse]
            have h1 : seg.length - 1 - (2 * s + 1) = 2 * (m_s - 1 - s) := by omega
            have h2 : seg.length - 1 - 2 * s = 2 * (m_s - 1 - s) + 1 := by omega
            simp only [h1, h2]
            rw [hammingDist_comm]
            exact hq_s (m_s - 1 - s) (by omega)
        have hP_g : ∀ s, (hs : 2 * s + 2 < P.length) →
            bcons false (P[2 * s + 2]'hs) = g (bcons false (P[2 * s + 1]'(by omega))) := by
          intro s hs
          have hstep : ∀ (a b : Fin (d + 2) → Bool), b = f0 a → isCross0 a = false →
              bcons false b = g (bcons false a) := by
            intro a b hba ha_nc
            rw [hba]
            simp only [f0, ha_nc, Bool.false_eq_true, ↓reduceIte]
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · simpa [bcons, isCross0] using ha_nc.symm
            · simp [bcons, g0_int, Fin.tail]
          simp only [hP_eq]
          split_ifs
          · obtain ⟨hf0e, hnc⟩ := hf0_s s (by rw [hP_len] at hs; omega)
            exact hstep _ _ hf0e hnc
          · simp only [List.getElem_reverse]
            have h1 : seg.length - 1 - (2 * s + 2) = 2 * (m_s - 2 - s) + 1 := by omega
            have h2 : seg.length - 1 - (2 * s + 1) = 2 * (m_s - 2 - s) + 2 := by omega
            simp only [h1, h2]
            obtain ⟨hf0e, hnc⟩ := hf0_s (m_s - 2 - s) (by omega)
            have hfwd := hstep _ _ hf0e hnc
            have := congrArg g hfwd
            simpa [hg.1] using this.symm
        -- Now verify `GoodAlt g ([bcons true u1] ++ P.map (bcons false) ++ [bcons true (f1 u1)])`!
        let B := [bcons true u1] ++ P.map (bcons false) ++ [bcons true (f1 u1)]
        have hB_eq : block u1 (f1 u1) = B := by simp [block, hu1, B, P]
        rw [hB_eq]
        have hB_len : B.length = 2 * m_s + 2 := by simp [B, hP_len]
        have hB_0 : B[0]'(by omega) = bcons true u1 := by simp [B]
        have hB_mid : ∀ t (ht : t < 2 * m_s),
            B[t + 1]'(by omega) = bcons false (P[t]'(by omega)) := by
          intro t ht
          simp only [B, List.singleton_append]
          rw [List.getElem_append_left (by simp [hP_len]; omega)]
          simp
        have hB_end : B[2 * m_s + 1]'(by omega) = bcons true (f1 u1) := by
          simp only [B, List.singleton_append]
          rw [List.getElem_append_right (by simp [hP_len])]
          simp [hP_len]
        refine ⟨⟨m_s + 1, by omega⟩, ?_, ?_⟩
        · intro j hj
          by_cases hj0 : j = 0
          · subst hj0
            rw [hB_0, hB_mid 0 (by omega), hP_0]
            exact h0.1
          · by_cases hjm : j = m_s
            · simp only [hjm]
              have hmid_last := hB_mid (2 * m_s - 1) (by omega)
              have hidx_last : 2 * m_s - 1 + 1 = 2 * m_s := by omega
              simp only [hidx_last] at hmid_last
              rw [hB_end, hmid_last, hP_last]
              have hf1_eq : f1 u1 = crossTo1 (segPartner u0) := by simp [f1, hu1, u0]
              rw [hf1_eq]
              have hsp_c : isCross0 (segPartner u0) = true := by
                rcases hside with h1 | h2
                · rw [h1, hsp1]; exact hlast_c hne
                · rw [h2, hsp2]; exact hhd_c
              exact (hcross_bi1 _ hsp_c).1
            · have h1 := hB_mid (2 * j - 1) (by omega)
              have h2 := hB_mid (2 * j) (by omega)
              have hidx1 : 2 * j - 1 + 1 = 2 * j := by omega
              simp only [hidx1] at h1
              rw [h1, h2]
              have := hP_g (j - 1) (by omega)
              simpa [show 2 * (j - 1) + 1 = 2 * j - 1 by omega,
                     show 2 * (j - 1) + 2 = 2 * j by omega] using this
        · intro j hj
          have h1 := hB_mid (2 * j) (by omega)
          have h2 := hB_mid (2 * j + 1) (by omega)
          rw [h1, h2, hammingDist_bcons_same]
          exact hP_q j (by omega)
    -- Step 8: splice `L1`!
    -- Wait: `splicePairs_goodAlt` requires `hblock_alt` for ALL `a, b`, whereas `block a b` only
    -- satisfies `GoodAlt g` when `b = f1 a`! Since `L1` only calls `block` on `(L1[2j], L1[2j+1])`
    -- where `L1[2j+1] = f1 L1[2j]`, let's define `block' u1 _ := block u1 (f1 u1)`!
    let block' : (Fin (d + 2) → Bool) → (Fin (d + 2) → Bool) → List (Fin (d + 3) → Bool) :=
      fun u1 _ => block u1 (f1 u1)
    let Lp := splicePairs block' L1
    -- For every `a :: b :: rest` where `b = f1 a`, `block' a b = block a b` has last `bcons true b`!
    -- Even better: prove `GoodAlt g Lp` and endpoints directly by induction on `L1` (only 15 lines)
    -- OR define `L1_pairs := (List.finRange (2 ^ (d + 1))).map (fun j => L1[2 * j.val])`!
    -- OH!! `(List.finRange (2 ^ (d + 1))).map (fun j => block (L1[2 * j.val]) (f1 (L1[2 * j.val])))`!
    -- Wait: `splicePairs` on `L1` with `block'` is ALREADY clean if we pass `hL1ev`!
    have hL1_even : Even L1.length := ⟨2 ^ (d + 1), by rw [hL1len, Nat.pow_succ]; ring⟩
    have hLp_alt_aux : ∀ (n : ℕ) (M_l : List (Fin (d + 2) → Bool)), M_l.length = n →
        Even M_l.length →
        (∀ j, (hj : 2 * j + 1 < M_l.length) → M_l[2 * j + 1]'hj = f1 (M_l[2 * j]'(by omega))) →
        (∀ j, (hj : 2 * j + 2 < M_l.length) →
          hammingDist (M_l[2 * j + 1]'(by omega)) (M_l[2 * j + 2]'hj) = 1) →
        GoodAlt g (splicePairs block' M_l) ∧
        (∀ (hne : M_l ≠ []), ∃ (hsp : splicePairs block' M_l ≠ []),
          (splicePairs block' M_l).head hsp = bcons true (M_l.head hne) ∧
          (splicePairs block' M_l).getLast hsp = bcons true (M_l.getLast hne)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro M_l hMlen
        match M_l with
        | [] =>
          intro _ _ _
          exact ⟨⟨⟨0, rfl⟩, fun _ hj => by simp [splicePairs] at hj,
              fun _ hj => by simp [splicePairs] at hj⟩,
            fun h => (h rfl).elim⟩
        | [_] => intro hev _ _; simp at hev
        | a :: b :: rest =>
          intro hev hMe hMo
          have hb_eq : b = f1 a := hMe 0 (by simp)
          have hev_r : Even rest.length := by
            obtain ⟨k, hk⟩ := hev; simp at hk; exact ⟨k - 1, by omega⟩
          have hMe_r : ∀ j, (hj : 2 * j + 1 < rest.length) →
              rest[2 * j + 1]'hj = f1 (rest[2 * j]'(by omega)) := fun j hj => by
            have h := hMe (j + 1) (by simp; omega)
            simpa [show 2 * (j + 1) = 2 * j + 2 by omega] using h
          have hMo_r : ∀ j, (hj : 2 * j + 2 < rest.length) →
              hammingDist (rest[2 * j + 1]'(by omega)) (rest[2 * j + 2]'hj) = 1 := fun j hj => by
            have h := hMo (j + 1) (by simp; omega)
            simpa [show 2 * (j + 1) = 2 * j + 2 by omega] using h
          obtain ⟨ih_alt, ih_ends⟩ := ih rest.length (by simp at hMlen; omega) rest rfl hev_r hMe_r hMo_r
          simp only [splicePairs, block']
          cases rest with
          | nil =>
            simp only [splicePairs, List.append_nil]
            refine ⟨hblock_alt a, fun _ => ⟨hblock_ne a (f1 a), hblock_head a (f1 a), ?_⟩⟩
            rw [hblock_last a (f1 a), ← hb_eq]; rfl
          | cons c tl =>
            obtain ⟨hsp_ne, hsp_hd, hsp_last⟩ := ih_ends (List.cons_ne_nil _ _)
            have hbc_hd : hammingDist b c = 1 := by simpa using hMo 0 (by simp)
            have halt : GoodAlt g (block a (f1 a) ++ splicePairs block' (c :: tl)) := by
              apply goodAlt_append (hblock_alt a) ih_alt
              intro hne1 hne2
              rw [hblock_last a (f1 a), ← hb_eq, hsp_hd, List.head_cons, hammingDist_bcons_same]
              exact hbc_hd
            refine ⟨halt, fun _ => ⟨by simp [hblock_ne a (f1 a)], ?_, ?_⟩⟩
            · rw [List.head_append_of_ne_nil (hblock_ne a (f1 a)), hblock_head a (f1 a)]; rfl
            · rw [List.getLast_append_of_ne_nil _ hsp_ne, hsp_last]; simp
    have hL1_odd_lin : ∀ j, (hj : 2 * j + 2 < L1.length) →
        hammingDist (L1[2 * j + 1]'(by omega)) (L1[2 * j + 2]'hj) = 1 := by
      intro j hj
      have := hL1odd j (by omega)
      simpa [Nat.mod_eq_of_lt hj] using this
    obtain ⟨hLp_alt, hLp_ends⟩ := hLp_alt_aux L1.length L1 rfl hL1_even hL1ev hL1_odd_lin
    -- Step 9: prove `Lp.length = 2 ^ (d + 3)` and `Lp.Nodup` via `List.Perm`!
    have hLp_perm_split : ∀ (n : ℕ) (M_l : List (Fin (d + 2) → Bool)), M_l.length = n →
        Even M_l.length →
        (∀ j, (hj : 2 * j + 1 < M_l.length) → M_l[2 * j + 1]'hj = f1 (M_l[2 * j]'(by omega))) →
        (splicePairs block' M_l).Perm
          (M_l.map (bcons true) ++ (evenOf M_l).flatMap (fun u1 => (segFor u1).map (bcons false))) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro M_l hMlen
        match M_l with
        | [] => intro _ _; simp [splicePairs, evenOf]
        | [_] => intro hev _; simp at hev
        | a :: b :: rest =>
          intro hev hMe
          have hb_eq : b = f1 a := hMe 0 (by simp)
          have hev_r : Even rest.length := by
            obtain ⟨k, hk⟩ := hev; simp at hk; exact ⟨k - 1, by omega⟩
          have hMe_r : ∀ j, (hj : 2 * j + 1 < rest.length) →
              rest[2 * j + 1]'hj = f1 (rest[2 * j]'(by omega)) := fun j hj => by
            have h := hMe (j + 1) (by simp; omega)
            simpa [show 2 * (j + 1) = 2 * j + 2 by omega] using h
          have ih' := ih rest.length (by simp at hMlen; omega) rest rfl hev_r hMe_r
          simp only [splicePairs, block', evenOf, List.map_cons, List.flatMap_cons]
          have hblk_perm : (block a (f1 a)).Perm
              ([bcons true a, bcons true b] ++ (segFor a).map (bcons false)) := by
            rw [← hb_eq]
            cases ha : isCross1 a with
            | false => simp [block, segFor, ha]
            | true =>
              simp only [block, ha, ↓reduceIte, List.cons_append]
              apply List.Perm.cons
              exact List.perm_append_singleton (bcons true b) ((segFor a).map (bcons false))
          have hstep1 : (block a (f1 a) ++ splicePairs block' rest).Perm
              (([bcons true a, bcons true b] ++ (segFor a).map (bcons false)) ++
                (rest.map (bcons true) ++ (evenOf rest).flatMap (fun u1 => (segFor u1).map (bcons false)))) :=
            hblk_perm.append ih'
          refine hstep1.trans ?_
          simp only [List.cons_append, List.nil_append]
          apply List.Perm.cons
          apply List.Perm.cons
          exact List.perm_append_comm_assoc _ _ _
    have hevenOf_spec : ∀ (n : ℕ) (M_l : List (Fin (d + 2) → Bool)), M_l.length = n →
        Even M_l.length →
        (∀ j, (hj : 2 * j + 1 < M_l.length) → M_l[2 * j + 1]'hj = f1 (M_l[2 * j]'(by omega))) →
        M_l.Nodup →
        (evenOf M_l).Nodup ∧
        (∀ x ∈ M_l, (x ∈ evenOf M_l ∧ f1 x ∉ evenOf M_l) ∨ (f1 x ∈ evenOf M_l ∧ x ∉ evenOf M_l)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro M_l hMlen
        match M_l with
        | [] => intro _ _ _; exact ⟨List.nodup_nil, fun _ h => by simp at h⟩
        | [_] => intro hev _ _; simp at hev
        | a :: b :: rest =>
          intro hev hMe hnd
          have hb_eq : b = f1 a := hMe 0 (by simp)
          have hnd1 := List.nodup_cons.mp hnd
          have hnd2 := List.nodup_cons.mp hnd1.2
          have hab : a ≠ b := fun h => hnd1.1 (by simp [h])
          have hev_r : Even rest.length := by
            obtain ⟨k, hk⟩ := hev; simp at hk; exact ⟨k - 1, by omega⟩
          have hMe_r : ∀ j, (hj : 2 * j + 1 < rest.length) →
              rest[2 * j + 1]'hj = f1 (rest[2 * j]'(by omega)) := fun j hj => by
            have h := hMe (j + 1) (by simp; omega)
            simpa [show 2 * (j + 1) = 2 * j + 2 by omega] using h
          obtain ⟨ih_nd, ih_mem⟩ := ih rest.length (by simp at hMlen; omega) rest rfl hev_r hMe_r hnd2.2
          have ha_not_ev : a ∉ evenOf rest := fun h => hnd1.1 (List.mem_cons_of_mem b (mem_of_mem_evenOf rest a h))
          have hb_not_ev : b ∉ evenOf rest := fun h => hnd2.1 (mem_of_mem_evenOf rest b h)
          refine ⟨List.nodup_cons.mpr ⟨ha_not_ev, ih_nd⟩, ?_⟩
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hxr
          · left; refine ⟨by simp [evenOf], ?_⟩
            rw [← hb_eq]; simp [evenOf, hab.symm, hb_not_ev]
          · right; rw [hb_eq, hf1_inv.1 a]
            refine ⟨by simp [evenOf], ?_⟩
            rw [← hb_eq]; simp [evenOf, hab.symm, hb_not_ev]
          · rcases ih_mem x hxr with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              refine ⟨List.mem_cons_of_mem a h1, ?_⟩
              simp only [evenOf, List.mem_cons, not_or]
              refine ⟨?_, h2⟩
              intro heq
              have : x = b := by rw [hb_eq, ← heq, hf1_inv.1]
              exact hnd2.1 (this ▸ hxr)
            · right
              refine ⟨List.mem_cons_of_mem a h1, ?_⟩
              simp only [evenOf, List.mem_cons, not_or]
              refine ⟨?_, h2⟩
              intro heq; exact hnd1.1 (List.mem_cons_of_mem b (heq ▸ hxr))
    obtain ⟨hevL1_nd, hevL1_mem⟩ := hevenOf_spec L1.length L1 rfl hL1_even hL1ev hL1nd
    -- Every `x : Fin (d + 2) → Bool` is in `L1`.
    have hL1_all : ∀ x : Fin (d + 2) → Bool, x ∈ L1 := by
      intro x
      have hfin : L1.toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hL1nd, hL1len]; simp
      exact List.mem_toFinset.mp (hfin ▸ Finset.mem_univ x)
    -- Therefore, `((evenOf L1).flatMap segFor)` is a permutation of `segs.flatten = R`!
    -- Proof via `List.perm_iff_count`: for every `x : Fin (d + 2) → Bool`, count in `R` is 1,
    -- and count in `(evenOf L1).flatMap segFor` is 1!
    have hflat_perm : ((evenOf L1).flatMap segFor).Perm R := by
      rw [List.perm_iff_count]
      intro x
      have hx_R : x ∈ R := by
        have hfin : R.toFinset = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [List.toFinset_card_of_nodup hRnd, hRlen]; simp
        exact List.mem_toFinset.mp (hfin ▸ Finset.mem_univ x)
      rw [List.count_eq_one_of_mem hRnd hx_R]
      -- Find the unique segment `seg ∈ segs` containing `x`.
      obtain ⟨seg, hseg, hx_seg⟩ := List.mem_flatten.mp (hsegs_flat.symm ▸ hx_R)
      have hne := hsegs_ne seg hseg
      obtain ⟨hhd_c, hlast_c⟩ := hsegs_ends_cross seg hseg hne
      obtain ⟨hsp1, hsp2⟩ := hsegPartner_spec seg hseg hne
      let v_hd := crossTo1 (seg.head hne)
      let v_last := crossTo1 (seg.getLast hne)
      have hv_hd_bi := hcross_bi1 (seg.head hne) hhd_c
      have hv_last_bi := hcross_bi1 (seg.getLast hne) hlast_c
      have hf1_hd : f1 v_hd = v_last := by
        simp [f1, v_hd, hv_hd_bi.2.1, hv_hd_bi.2.2, hsp1, v_last]
      -- Define the unique `u_win ∈ evenOf L1` with `u_win ∈ {v_hd, v_last}`.
      have hwin : (v_hd ∈ evenOf L1 ∧ v_last ∉ evenOf L1) ∨
          (v_last ∈ evenOf L1 ∧ v_hd ∉ evenOf L1) := by
        simpa [hf1_hd] using hevL1_mem v_hd (hL1_all v_hd)
      -- For any `u1 ∈ evenOf L1`, `List.count x (segFor u1)` is `1` if `u1 ∈ {v_hd, v_last}`, else `0`!
      have hcount_u1 : ∀ u1, List.count x (segFor u1) =
          if u1 = v_hd ∨ u1 = v_last then 1 else 0 := by
        intro u1
        have hnd_seg : seg.Nodup := (List.nodup_flatten.mp (hsegs_flat ▸ hRnd)).1 seg hseg
        by_cases hhit : u1 = v_hd ∨ u1 = v_last
        · simp only [hhit, ↓reduceIte]
          rcases hhit with rfl | rfl
          · dsimp only [segFor]
            rw [dif_pos hv_hd_bi.2.1]
            have hEq := hchoose_seg (crossTo0 v_hd) (hcross_bi0 v_hd hv_hd_bi.2.1).2.1 seg hseg
              (by rw [hv_hd_bi.2.2]; exact List.head_mem hne)
            simp only [hEq]
            split_ifs
            · exact List.count_eq_one_of_mem hnd_seg hx_seg
            · rw [List.count_reverse]; exact List.count_eq_one_of_mem hnd_seg hx_seg
          · dsimp only [segFor]
            rw [dif_pos hv_last_bi.2.1]
            have hEq := hchoose_seg (crossTo0 v_last) (hcross_bi0 v_last hv_last_bi.2.1).2.1 seg hseg
              (by rw [hv_last_bi.2.2]; exact List.getLast_mem hne)
            simp only [hEq]
            split_ifs
            · exact List.count_eq_one_of_mem hnd_seg hx_seg
            · rw [List.count_reverse]; exact List.count_eq_one_of_mem hnd_seg hx_seg
        · simp only [hhit, ↓reduceIte]
          apply List.count_eq_zero.mpr
          intro hx_in
          cases hc1 : isCross1 u1 with
          | false => simp [segFor, hc1] at hx_in
          | true =>
            simp only [segFor, hc1, ↓reduceDIte] at hx_in
            set seg' := (hex_seg_for_cross (crossTo0 u1) (hcross_bi0 u1 hc1).2.1).choose
            have hseg'_mem : seg' ∈ segs :=
              (hex_seg_for_cross (crossTo0 u1) (hcross_bi0 u1 hc1).2.1).choose_spec.1
            have hne' : seg' ≠ [] :=
              (hex_seg_for_cross (crossTo0 u1) (hcross_bi0 u1 hc1).2.1).choose_spec.2.choose
            have hx_seg' : x ∈ seg' := by
              split_ifs at hx_in
              · exact hx_in
              · exact List.mem_reverse.mp hx_in
            have hEq : seg' = seg := hsegs_disj seg' hseg'_mem seg hseg x hx_seg' hx_seg
            have hside' := (hex_seg_for_cross (crossTo0 u1) (hcross_bi0 u1 hc1).2.1).choose_spec.2.choose_spec
            have hbi0 := hcross_bi0 u1 hc1
            rcases hside' with h | h
            · apply hhit; left
              have hhd_eq : seg'.head hne' = seg.head hne := by
                rw [List.head_eq_getElem, List.head_eq_getElem]
                simp only [hEq]
              have : crossTo0 u1 = seg.head hne := h.trans hhd_eq
              have := congrArg crossTo1 this
              simpa [hbi0.2.2, v_hd] using this
            · apply hhit; right
              have hlast_eq : seg'.getLast hne' = seg.getLast hne := by
                rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
                simp only [hEq]
              have : crossTo0 u1 = seg.getLast hne := h.trans hlast_eq
              have := congrArg crossTo1 this
              simpa [hbi0.2.2, v_last] using this
      -- Now sum `List.count x (segFor u1)` over `u1 ∈ evenOf L1`!
      have hcount_flat : ∀ (xs : List (Fin (d + 2) → Bool)),
          List.count x (xs.flatMap segFor) = (xs.map (fun u1 => List.count x (segFor u1))).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons hd tl ih => simp [List.flatMap_cons, List.count_append, ih]
      rw [hcount_flat]
      have hsum_one : ∀ (xs : List (Fin (d + 2) → Bool)) (w : Fin (d + 2) → Bool),
          xs.Nodup → w ∈ xs →
          (∀ y ∈ xs, List.count x (segFor y) = if y = w then 1 else 0) →
          (xs.map (fun u1 => List.count x (segFor u1))).sum = 1 := by
        intro xs w hnd_xs hw hval
        induction xs with
        | nil => simp at hw
        | cons hd tl ih =>
          have hnd' := List.nodup_cons.mp hnd_xs
          simp only [List.map_cons, List.sum_cons, List.mem_cons] at hw ⊢
          rcases hw with rfl | hwtl
          · rw [hval w (List.mem_cons_self ..), if_pos rfl]
            have hzero : (tl.map (fun u1 => List.count x (segFor u1))).sum = 0 := by
              rw [List.sum_eq_zero_iff]
              intro n hn
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
              have hne_yw : y ≠ w := fun h => hnd'.1 (h ▸ hy)
              rw [hval y (List.mem_cons_of_mem w hy), if_neg hne_yw]
            omega
          · have hne_hd : hd ≠ w := fun h => hnd'.1 (h ▸ hwtl)
            rw [hval hd (List.mem_cons_self ..), if_neg hne_hd, zero_add]
            exact ih hnd'.2 hwtl (fun y hy => hval y (List.mem_cons_of_mem hd hy))
      rcases hwin with ⟨hmem, hnot⟩ | ⟨hmem, hnot⟩
      · apply hsum_one (evenOf L1) v_hd hevL1_nd hmem
        intro y hy
        rw [hcount_u1 y]
        by_cases h1 : y = v_hd
        · simp [h1]
        · have h2 : y ≠ v_last := fun h => hnot (h ▸ hy)
          simp [h1, h2]
      · apply hsum_one (evenOf L1) v_last hevL1_nd hmem
        intro y hy
        rw [hcount_u1 y]
        by_cases h1 : y = v_last
        · simp [h1]
        · have h2 : y ≠ v_hd := fun h => hnot (h ▸ hy)
          simp [h1, h2]
    -- Combine `hLp_perm_split` and `hflat_perm`!
    have hLp_perm : Lp.Perm (L1.map (bcons true) ++ R.map (bcons false)) := by
      refine (hLp_perm_split L1.length L1 rfl hL1_even hL1ev).trans ?_
      apply List.Perm.append_left
      have hmap_flat : (evenOf L1).flatMap (fun u1 => (segFor u1).map (bcons false)) =
          ((evenOf L1).flatMap segFor).map (bcons false) := by
        induction evenOf L1 with
        | nil => simp
        | cons hd tl ih => simp [List.flatMap_cons, List.map_append, ih]
      rw [hmap_flat]
      exact hflat_perm.map (bcons false)
    have hLp_len : Lp.length = 2 ^ (d + 3) := by
      rw [hLp_perm.length_eq, List.length_append, List.length_map, List.length_map,
          hL1len, hRlen, Nat.pow_succ]
      ring
    have hLp_nd : Lp.Nodup := by
      rw [hLp_perm.nodup_iff, List.nodup_append]
      refine ⟨hL1nd.map (bcons_injective true), hRnd.map (bcons_injective false), ?_⟩
      intro x hx1 y hy2 hxy
      obtain ⟨u1, _, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨u0, _, rfl⟩ := List.mem_map.mp hy2
      have := congrFun hxy 0
      simp [bcons] at this
    -- Wraparound step of `Lp`!
    have hLp_odd_cyc : ∀ j, (hj : 2 * j + 1 < Lp.length) →
        hammingDist (Lp[2 * j + 1]'hj) (Lp[(2 * j + 2) % Lp.length]'(Nat.mod_lt _ (by omega))) = 1 := by
      intro j hj
      by_cases hlt : 2 * j + 2 < Lp.length
      · simp only [Nat.mod_eq_of_lt hlt]
        exact hLp_alt.2.2 j hlt
      · have hlast_eq : 2 * j + 2 = Lp.length := by
          have : Lp.length % 2 = 0 := by rw [hLp_len, Nat.pow_succ]; omega
          omega
        simp only [hlast_eq, Nat.mod_self]
        have hL1_ne : L1 ≠ [] := by
          intro h; rw [h] at hL1len; exact Nat.ne_of_lt (by positivity) hL1len
        obtain ⟨hsp_ne, hsp_hd, hsp_last⟩ := hLp_ends hL1_ne
        have h1 : Lp[2 * j + 1]'hj = Lp.getLast hsp_ne := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have h2 : Lp[0]'(by omega) = Lp.head hsp_ne := (List.head_eq_getElem hsp_ne).symm
        rw [h1, h2, hsp_last, hsp_hd, hammingDist_bcons_same]
        rw [List.getLast_eq_getElem, List.head_eq_getElem]
        have hL1_len_ge2 : 2 ≤ L1.length := by rw [hL1len]; exact Nat.le_self_pow (by omega) 2
        have hL1_even' : L1.length % 2 = 0 := by rw [hL1len, Nat.pow_succ]; omega
        have hj_last : 2 * (L1.length / 2 - 1) + 1 = L1.length - 1 := by omega
        have hwrap := hL1odd (L1.length / 2 - 1) (by omega)
        have hmod0 : (2 * (L1.length / 2 - 1) + 2) % L1.length = 0 := by
          rw [show 2 * (L1.length / 2 - 1) + 2 = L1.length by omega, Nat.mod_self]
        simpa [hj_last, hmod0] using hwrap
    -- Step 10: un-permute coordinates by `permV.symm`!
    let L := Lp.map permV.symm
    refine ⟨L, by simp [L, hLp_len], hLp_nd.map permV.symm.injective, ?_, ?_⟩
    · intro j hj
      have hj' : 2 * j + 1 < Lp.length := by simpa [L] using hj
      simp only [L, List.getElem_map]
      rw [hLp_alt.2.1 j hj']
      simp [g]; rfl
    · intro j hj
      have hj' : 2 * j + 1 < Lp.length := by simpa [L] using hj
      have hLlen : L.length = Lp.length := by simp [L]
      simp only [L, List.getElem_map, hLlen]
      have := hLp_odd_cyc j hj'
      rw [← hpermV_hd]
      simpa using this

/-- Case 1: any perfect matching of `Q_d` (`d ≥ 2`) extends to a Hamiltonian cycle. -/
lemma h1_case1 {d : ℕ} (hd : 2 ≤ d) (M : (hypercube d).Subgraph) (hM : M.IsMatching)
    (hperf : ∀ x : Fin d → Bool, ∃ z, M.Adj x z) :
    ∃ (a : Fin d → Bool) (p : (hypercube d).Walk a a),
      p.IsHamiltonianCycle ∧ ∀ e ∈ M.edgeSet, e ∈ p.edges := by
  classical
  let f : (Fin d → Bool) → (Fin d → Bool) := fun x => (hperf x).choose
  have hf_adj : ∀ x, M.Adj x (f x) := fun x => (hperf x).choose_spec
  have hf_uniq : ∀ x y, M.Adj x y → y = f x := by
    intro x y hxy
    obtain ⟨w, _, hw⟩ := hM (M.edge_vert hxy)
    exact (hw y hxy).trans (hw (f x) (hf_adj x)).symm
  have hf_inv : IsFpfInvolution f := by
    refine ⟨fun x => (hf_uniq (f x) x (hf_adj x).symm).symm, fun x h => ?_⟩
    exact (M.adj_sub (hf_adj x)).ne h.symm
  obtain ⟨L, hLlen, hLnd, hLev, hLodd⟩ := fink_list d hd f hf_inv
  have hLcard : L.length = Fintype.card (Fin d → Bool) := by rw [hLlen]; simp
  have hL3 : 3 ≤ L.length := by
    have : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    omega
  have hLchain : ∀ i : ℕ, (hi : i < L.length) →
      (hypercube d).Adj L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    rw [hypercube_adj_iff]
    have hLlen_even : L.length % 2 = 0 := by
      cases d with
      | zero => omega
      | succ d' => rw [hLlen, Nat.pow_succ]; omega
    by_cases hev : i % 2 = 0
    · have hi_eq : i = 2 * (i / 2) := by omega
      have hlt : i + 1 < L.length := by omega
      simp only [Nat.mod_eq_of_lt hlt]
      have heq := hLev (i / 2) (by omega)
      simp only [← hi_eq] at heq
      rw [heq]
      exact (hypercube_adj_iff _ _).mp (M.adj_sub (hf_adj _))
    · have hi_eq : i = 2 * (i / 2) + 1 := by omega
      have h := hLodd (i / 2) (by omega)
      have hi2 : 2 * (i / 2) + 2 = i + 1 := by omega
      simpa [← hi_eq, hi2] using h
  obtain ⟨a, p, hham, hedges⟩ := hamCycle_of_list L hLnd hLcard hL3 hLchain
  refine ⟨a, p, hham, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : M.Adj x y := he
    have hy_eq : y = f x := hf_uniq x y hxy
    have hx_mem : x ∈ L := by
      have hfin : L.toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hLnd, hLcard]
      exact List.mem_toFinset.mp (hfin ▸ Finset.mem_univ x)
    obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hx_mem
    have hLlen_even : L.length % 2 = 0 := by
      cases d with
      | zero => omega
      | succ d' => rw [hLlen, Nat.pow_succ]; omega
    by_cases hev : i % 2 = 0
    · have hi_eq : i = 2 * (i / 2) := by omega
      have hlt : i + 1 < L.length := by omega
      have heq := hLev (i / 2) (by omega)
      simp only [← hi_eq] at heq
      have hedge := hedges i hi
      simp only [Nat.mod_eq_of_lt hlt, heq, hLi, ← hy_eq] at hedge
      exact hedge
    · have hi_eq : i = 2 * (i / 2) + 1 := by omega
      have hlt : 2 * (i / 2) < L.length := by omega
      have heq := hLev (i / 2) (by omega)
      simp only [← hi_eq, hLi] at heq
      have hx_f : L[2 * (i / 2)]'hlt = y := by
        rw [hy_eq, heq, hf_inv.1]
      have hedge := hedges (2 * (i / 2)) hlt
      have hmod_i : (2 * (i / 2) + 1) % L.length = i := by
        rw [← hi_eq, Nat.mod_eq_of_lt hi]
      simp only [hmod_i, hLi, hx_f] at hedge
      rwa [Sym2.eq_swap] at hedge

/-- Transport a Hamiltonian cycle covering `M'` back along a graph isomorphism `iso : G ≃g H`. -/
lemma hamCycle_transport {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (iso : G ≃g H)
    {M : G.Subgraph} {M' : H.Subgraph}
    (hM_eq : ∀ x y, M.Adj x y ↔ M'.Adj (iso x) (iso y))
    (hres : ∃ (a' : W) (p' : H.Walk a' a'), p'.IsHamiltonianCycle ∧ ∀ e ∈ M'.edgeSet, e ∈ p'.edges) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle ∧ ∀ e ∈ M.edgeSet, e ∈ p.edges := by
  obtain ⟨a', p', hham', hcov'⟩ := hres
  let p : G.Walk (iso.symm a') (iso.symm a') := p'.map iso.symm.toHom
  have hp_supp : p.support = p'.support.map iso.symm := SimpleGraph.Walk.support_map _ _
  have hp_edges : p.edges = p'.edges.map (Sym2.map iso.symm) := SimpleGraph.Walk.edges_map _ _
  have hp_ne : p ≠ SimpleGraph.Walk.nil := by
    intro hnil
    have h1 := congrArg List.length hp_supp
    rw [hnil] at h1
    simp only [SimpleGraph.Walk.support_nil, List.length_singleton, List.length_map] at h1
    cases p' with
    | nil => exact hham'.toIsCycle.ne_nil rfl
    | cons _ _ => simp at h1
  have hp_edges_nd : p.edges.Nodup := by
    rw [hp_edges]
    exact hham'.toIsCycle.edges_nodup.map (Sym2.map.injective iso.symm.injective)
  have hp_tail_nd : p.support.tail.Nodup := by
    rw [hp_supp, ← List.map_tail]
    exact hham'.toIsCycle.support_nodup.map iso.symm.injective
  have hp_tail_ham : p.tail.IsHamiltonian := by
    intro v
    rw [walk_tail_support p hp_ne, hp_supp, ← List.map_tail]
    have hts' : p'.tail.support = p'.support.tail :=
      walk_tail_support p' hham'.toIsCycle.ne_nil
    have hcnt := hham'.isHamiltonian_tail (iso v)
    rw [hts'] at hcnt
    rw [← iso.symm_apply_apply v]
    rw [List.count_map_of_injective _ _ iso.symm.injective]
    exact hcnt
  refine ⟨iso.symm a', p, ⟨⟨⟨⟨hp_edges_nd⟩, hp_ne⟩, hp_tail_nd⟩, hp_tail_ham⟩, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have hxy' : M'.Adj (iso x) (iso y) := (hM_eq x y).mp he
    have hmem' : s(iso x, iso y) ∈ p'.edges := hcov' _ hxy'
    rw [hp_edges]
    have := List.mem_map_of_mem (f := Sym2.map iso.symm) hmem'
    simpa [Sym2.map_mk] using this

end Case1Fink

end OMA.HypercubeMatching

theorem OMA.solution : OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R1.H1 := by
  intro d hd M hM ⟨S, hScard, hS⟩
  by_cases hd2 : d = 2
  · subst hd2; exact OMA.HypercubeMatching.h1_dim2 M
  · by_cases hd3 : d = 3
    · subst hd3; exact OMA.HypercubeMatching.h1_dim3 M hM
    · have hd4 : 4 ≤ d := by omega
      let k := d - 3
      have hk : 1 ≤ k := by omega
      have hdk : 3 + k = d := by omega
      obtain ⟨σ, hσ⟩ := OMA.HypercubeMatching.exists_coord_perm_of_card_le_three (by omega) S hScard
      let e_idx : Fin d ≃ Fin (3 + k) := σ.trans (finCongr hdk.symm)
      let iso : hypercube d ≃g hypercube (3 + k) :=
        { toEquiv := Equiv.arrowCongr e_idx (Equiv.refl Bool)
          map_rel_iff' := by
            intro x y
            simp only [OMA.HypercubeMatching.hypercube_adj_iff, hammingDist, Finset.card_filter]
            have hsum : (∑ i : Fin (3 + k),
                if (Equiv.arrowCongr e_idx (Equiv.refl Bool) x) i ≠
                   (Equiv.arrowCongr e_idx (Equiv.refl Bool) y) i then 1 else 0) =
                ∑ i : Fin d, if x i ≠ y i then 1 else 0 :=
              Fintype.sum_equiv e_idx.symm _ _ (fun i => by simp [Equiv.arrowCongr])
            rw [hsum] }
      let M' : (hypercube (3 + k)).Subgraph :=
        { verts := iso '' M.verts
          Adj := fun x' y' => M.Adj (iso.symm x') (iso.symm y')
          adj_sub := fun h => by
            have := M.adj_sub h
            simpa using (iso.symm.map_rel_iff).mp this
          edge_vert := fun h => ⟨iso.symm _, M.edge_vert h, iso.apply_symm_apply _⟩
          symm := ⟨fun _ _ h => h.symm⟩ }
      have hM_eq : ∀ x y, M.Adj x y ↔ M'.Adj (iso x) (iso y) := by
        intro x y; simp [M']
      have hM' : M'.IsMatching := by
        intro x' hx'
        obtain ⟨x, hx, rfl⟩ := hx'
        obtain ⟨y, hxy, hyuniq⟩ := hM hx
        refine ⟨iso y, (hM_eq x y).mp hxy, ?_⟩
        intro z' hz'
        have hxz : M.Adj x (iso.symm z') := by simpa [M'] using hz'
        have := hyuniq (iso.symm z') hxz
        simpa using congrArg iso this
      have hdir' : ∀ x' z', M'.Adj x' z' → ∀ i : Fin (3 + k), x' i ≠ z' i → i.val < 3 := by
        intro x' z' hxz' i hi
        have hxz : M.Adj (iso.symm x') (iso.symm z') := hxz'
        have hne : iso.symm x' (e_idx.symm i) ≠ iso.symm z' (e_idx.symm i) := by
          simpa [iso, Equiv.arrowCongr] using hi
        have hmemS : e_idx.symm i ∈ S := hS _ _ hxz (e_idx.symm i) hne
        have hlt := hσ (e_idx.symm i) hmemS
        have hval : (σ (e_idx.symm i)).val = i.val := by
          simp [e_idx]
        omega
      apply OMA.HypercubeMatching.hamCycle_transport iso hM_eq
      by_cases hcase2 : ∃ (y0 : Fin k → Bool) (u0 : Fin 3 → Bool),
          ∀ z', ¬ M'.Adj (OMA.HypercubeMatching.pairVert u0 y0) z'
      · obtain ⟨y0, u0, hmiss⟩ := hcase2
        exact OMA.HypercubeMatching.h1_case2 hk M' hM' hdir' y0 u0 hmiss
      · push Not at hcase2
        have hperf : ∀ x' : Fin (3 + k) → Bool, ∃ z', M'.Adj x' z' := by
          intro x'
          rw [← OMA.HypercubeMatching.pairVert_splitVert x']
          exact hcase2 (OMA.HypercubeMatching.splitVert x').2 (OMA.HypercubeMatching.splitVert x').1
        exact OMA.HypercubeMatching.h1_case1 (by omega) M' hM' hperf
