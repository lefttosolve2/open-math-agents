import OMAStatements.S_mo_247738

namespace Proof_S_mo_247738

open OMA.S_mo_247738 (contract)

private abbrev V := Fin 25
private abbrev Block := Fin 5

private def block (v : V) : Block := ⟨v.val % 5, by omega⟩

private def consecutive (i j : Block) : Prop := i + 1 = j ∨ j + 1 = i

private instance : DecidableRel consecutive := fun i j =>
  inferInstanceAs (Decidable (i + 1 = j ∨ j + 1 = i))

-- The complement consists of complete bipartite graphs between consecutive blocks.
private def G : SimpleGraph V where
  Adj u v := u ≠ v ∧ ¬ consecutive (block u) (block v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hc => h.2 (hc.elim Or.inr Or.inl)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def vertex (i j : Block) : V := ⟨i.val + 5 * j.val, by omega⟩

private theorem block_vertex (i j : Block) : block (vertex i j) = i := by
  apply Fin.ext
  change (i.val + 5 * j.val) % 5 = i.val
  omega

private theorem vertex_injective (i : Block) : Function.Injective (vertex i) := by
  intro a b h
  have hv := congrArg Fin.val h
  change i.val + 5 * a.val = i.val + 5 * b.val at hv
  exact Fin.ext (by omega)

private theorem fresh_vertex (T : Finset V) (hT : T.card < 5) (i : Block) :
    ∃ v : V, block v = i ∧ v ∉ T := by
  classical
  by_contra! hn
  let f : Block ↪ V := ⟨vertex i, vertex_injective i⟩
  have hs : Finset.univ.map f ⊆ T := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
    exact hn _ (block_vertex i j)
  have h := Finset.card_le_card hs
  simp at h
  omega

private theorem connected : G.Connected := by
  refine { nonempty := ⟨0⟩, preconnected := ?_ }
  intro u v
  by_cases huv : u = v
  · subst v
    exact ⟨SimpleGraph.Walk.nil⟩
  by_cases hc : consecutive (block u) (block v)
  · have step : ∀ i j : Block, consecutive i j →
        ∃ k : Block, k ≠ i ∧ k ≠ j ∧ ¬ consecutive i k ∧ ¬ consecutive k j := by
      decide
    obtain ⟨k, hku, hkv, h1, h2⟩ := step _ _ hc
    let w := vertex k 0
    have hw : block w = k := block_vertex _ _
    have huw : G.Adj u w := by
      refine ⟨?_, by rwa [hw]⟩
      intro he
      exact hku (hw.symm.trans (congrArg block he.symm))
    have hwv : G.Adj w v := by
      refine ⟨?_, by rwa [hw]⟩
      intro he
      exact hkv (hw.symm.trans (congrArg block he))
    exact huw.reachable.trans hwv.reachable
  · exact (show G.Adj u v from ⟨huv, hc⟩).reachable

private theorem noncomplete : G ≠ ⊤ := by
  intro h
  have ha : G.Adj (0 : V) 1 := by
    rw [h]
    decide
  exact ha.2 (by decide)

private theorem two_edges : 2 ≤ G.edgeSet.ncard := by
  classical
  let E : Finset (Sym2 V) := {s(0, 5), s(0, 10)}
  have hne : s((0 : V), 5) ≠ s(0, 10) := by
    exact fun h => (by decide : (5 : V) ≠ 10) (Sym2.congr_right.mp h)
  have hE : E.card = 2 := by
    simp [E, hne]
  have hsub : (E : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    simp only [E, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact show G.Adj (0 : V) 5 from ⟨by decide, by decide⟩
    · exact show G.Adj (0 : V) 10 from ⟨by decide, by decide⟩
  simpa [hE] using Set.ncard_le_ncard hsub

private theorem no_three (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    G.Adj u v ∨ G.Adj v w ∨ G.Adj u w := by
  have h : ∀ i j k : Block,
      ¬ consecutive i j ∨ ¬ consecutive j k ∨ ¬ consecutive i k := by decide
  rcases h (block u) (block v) (block w) with h | h | h
  · exact Or.inl ⟨huv, h⟩
  · exact Or.inr (Or.inl ⟨hvw, h⟩)
  · exact Or.inr (Or.inr ⟨huw, h⟩)

private theorem chromatic_gt : (12 : ℕ∞) < G.chromaticNumber := by
  classical
  refine lt_of_not_ge (fun hle => ?_)
  obtain ⟨C⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (f := (C : V → Fin 12)) (n := 2) (by decide)
  let A := Finset.univ.filter (fun v : V => C v = c)
  have hA : 2 < A.card := hc
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := Finset.two_lt_card_iff.mp hA
  have cu : C u = c := (Finset.mem_filter.mp hu).2
  have cv : C v = c := (Finset.mem_filter.mp hv).2
  have cw : C w = c := (Finset.mem_filter.mp hw).2
  rcases no_three u v w huv hvw huw with h | h | h
  · exact C.valid h (cu.trans cv.symm)
  · exact C.valid h (cv.trans cw.symm)
  · exact C.valid h (cu.trans cw.symm)

-- The palette shared by blocks i and i+1 has size pairs a i.
-- These sizes solve pairs a (i - 1) + pairs a i = a i for every block.
private def pairs (a : Block → ℕ) (i : Block) : ℕ :=
  (a i + a (i + 1) + a (i + 3) - (a (i + 2) + a (i + 4))) / 2

private theorem pair_counts (a : Block → ℕ) (ha : ∀ i, a i ≤ 5)
    (hs : (∑ i, a i) = 22 ∨ (∑ i, a i) = 20) :
    (∀ i, pairs a (i - 1) + pairs a i = a i) ∧
      2 * (∑ i, pairs a i) = ∑ i, a i := by
  have hsum : (∑ i : Block, a i) = a 0 + a 1 + a 2 + a 3 + a 4 := by
    simp [Fin.sum_univ_succ]
    omega
  rw [hsum] at hs
  have ha0 := ha 0
  have ha1 := ha 1
  have ha2 := ha 2
  have ha3 := ha 3
  have ha4 := ha 4
  have hi (i : Block) : pairs a (i - 1) + pairs a i = a i := by
    have casesBlock : ∀ j : Block, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
    rcases casesBlock i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [pairs, Fin.reduceAdd, Fin.reduceSub] <;> omega
  refine ⟨hi, ?_⟩
  rw [hsum]
  have hsum' : (∑ i : Block, pairs a i) =
      pairs a 0 + pairs a 1 + pairs a 2 + pairs a 3 + pairs a 4 := by
    simp [Fin.sum_univ_succ]
    omega
  rw [hsum']
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have h3 := hi 3
  have h4 := hi 4
  simp only [Fin.reduceSub] at h0 h1 h2 h3 h4
  omega

private theorem prev_eq : ∀ i j : Block, i - 1 = j ↔ j + 1 = i := by decide

private theorem prev_ne_self : ∀ i : Block, i - 1 ≠ i := by decide

private theorem prev_injective : ∀ i j : Block, i - 1 = j - 1 → i = j := by decide

private def slot {p : Block → ℕ} (i : Block)
    (x : Fin (p (i - 1)) ⊕ Fin (p i)) : Σ j : Block, Fin (p j) :=
  x.elim (fun y => ⟨i - 1, y⟩) (fun y => ⟨i, y⟩)

private theorem slot_injective {p : Block → ℕ} (i : Block) :
    Function.Injective (slot (p := p) i) := by
  intro x y h
  have hf := congrArg Sigma.fst h
  have hv := congrArg (fun z : Σ j : Block, Fin (p j) => z.2.val) h
  cases x <;> cases y
  · exact congrArg Sum.inl (Fin.ext hv)
  · exact (prev_ne_self i hf).elim
  · exact (prev_ne_self i hf.symm).elim
  · exact congrArg Sum.inr (Fin.ext hv)

private theorem slot_eq {p : Block → ℕ} {i j : Block}
    {x : Fin (p (i - 1)) ⊕ Fin (p i)} {y : Fin (p (j - 1)) ⊕ Fin (p j)}
    (h : slot i x = slot j y) : i = j ∨ consecutive i j := by
  have hf := congrArg Sigma.fst h
  cases x <;> cases y
  · exact Or.inl (prev_injective i j hf)
  · exact Or.inr (Or.inr ((prev_eq i j).mp hf))
  · exact Or.inr (Or.inl ((prev_eq j i).mp hf.symm))
  · exact Or.inl hf

private theorem outside_colorable (T : Finset V) {k : ℕ}
    (hk : T.card = 3 ∧ k = 11 ∨ T.card = 5 ∧ k = 10) :
    (G.induce {v | v ∉ T}).Colorable k := by
  classical
  let A := {v : V // v ∉ T}
  let fiber (i : Block) := {v : A // block v.val = i}
  let a (i : Block) := Fintype.card (fiber i)
  have ha (i : Block) : a i ≤ 5 := by
    let index (v : fiber i) : Block := ⟨v.val.val.val / 5, by have := v.val.val.isLt; omega⟩
    have hinj : Function.Injective index := by
      intro v w h
      have hdiv := congrArg Fin.val h
      change v.val.val.val / 5 = w.val.val.val / 5 at hdiv
      have hmod := congrArg Fin.val (v.prop.trans w.prop.symm)
      change v.val.val.val % 5 = w.val.val.val % 5 at hmod
      apply Subtype.ext
      apply Subtype.ext
      apply Fin.ext
      omega
    simpa [a] using Fintype.card_le_of_injective index hinj
  have hs : (∑ i, a i) = 25 - T.card := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun v : A => block v.val))
    rw [Fintype.card_sigma] at h
    rw [show (∑ i, a i) = _ from h]
    change Fintype.card {v : V // ¬ v ∈ T} = 25 - T.card
    rw [Fintype.card_subtype_compl]
    simp
  obtain ⟨hp, hsum⟩ := pair_counts a ha (by rcases hk with h | h <;> omega)
  let rank (i : Block) : fiber i ≃ Fin (pairs a (i - 1)) ⊕ Fin (pairs a i) :=
    (Fintype.equivFinOfCardEq (hp i).symm).trans finSumFinEquiv.symm
  let color (v : A) : Σ j : Block, Fin (pairs a j) :=
    slot (block v.val) (rank (block v.val) ⟨v, rfl⟩)
  have C : (G.induce {v | v ∉ T}).Coloring (Σ j : Block, Fin (pairs a j)) :=
    SimpleGraph.Coloring.mk color (by
      intro u v huv he
      change G.Adj u.val v.val at huv
      rcases slot_eq he with hh | hh
      · have aux (i : Block) (x y : fiber i)
            (h : slot i (rank i x) = slot i (rank i y)) : x.val = y.val :=
          congrArg Subtype.val ((rank i).injective (slot_injective i h))
        have hleft (i : Block) (hi : block u.val = i) :
            color u = slot i (rank i ⟨u, hi⟩) := by
          subst i
          rfl
        exact huv.1 (congrArg Subtype.val
          (aux _ ⟨u, hh⟩ ⟨v, rfl⟩ ((hleft _ hh).symm.trans he)))
      · exact huv.2 hh)
  have hcard : Fintype.card (Σ j : Block, Fin (pairs a j)) = k := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    rcases hk with h | h <;> omega
  rw [← hcard]
  exact C.colorable

private abbrev collapse (S : Set (Sym2 V)) (v : V) :=
  Quot.mk (fun a b : V => s(a, b) ∈ S) v

private theorem collapse_edge {S : Set (Sym2 V)} {u v : V} (h : s(u, v) ∈ S) :
    collapse S u = collapse S v :=
  Quot.sound h

-- Color the exceptional vertices with a palette disjoint from the paired vertices.
private theorem extend_coloring {T : Finset V} {S : Set (Sym2 V)} {k l : ℕ}
    (hout : (G.induce {v | v ∉ T}).Colorable k) (inside : V → Fin l)
    (hS : ∀ u v : V, s(u, v) ∈ S → u ∈ T ∧ v ∈ T ∧ inside u = inside v)
    (hT : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → inside u = inside v →
      collapse S u = collapse S v) :
    (contract G S).Colorable (k + l) := by
  obtain ⟨C⟩ := hout
  let f (v : V) : Fin k ⊕ Fin l :=
    if h : v ∈ T then Sum.inr (inside v) else Sum.inl (C ⟨v, h⟩)
  have hr (u v : V) (h : s(u, v) ∈ S) : f u = f v := by
    obtain ⟨hu, hv, hcol⟩ := hS u v h
    simp [f, hu, hv, hcol]
  have hv (u v : V) (ha : G.Adj u v) (he : f u = f v) :
      collapse S u = collapse S v := by
    by_cases hu : u ∈ T <;> by_cases hw : v ∈ T
    · exact hT u hu v hw ha (by simpa [f, hu, hw] using he)
    · simp [f, hu, hw] at he
    · simp [f, hu, hw] at he
    · have hne := C.valid (show (G.induce {v | v ∉ T}).Adj ⟨u, hu⟩ ⟨v, hw⟩ from ha)
      exact (hne (by simpa [f, hu, hw] using he)).elim
  let color := Quot.lift f hr
  have C' : (contract G S).Coloring (Fin k ⊕ Fin l) := SimpleGraph.Coloring.mk color (by
    intro x y ha he
    rw [contract, SimpleGraph.fromRel_adj] at ha
    obtain ⟨hne, ⟨u, v, rfl, rfl, hadj⟩ | ⟨u, v, rfl, rfl, hadj⟩⟩ := ha
    · exact hne (hv u v hadj he)
    · exact hne (hv v u hadj.symm he))
  simpa using C'.colorable

private theorem fresh_nonadjacent (T : Finset V) (hT : T.card < 5)
    {a b : V} (hab : G.Adj a b) :
    ∃ w : V, w ∉ T ∧ ¬G.Adj a w ∧ ¬G.Adj b w := by
  have common : ∀ i j : Block, ¬consecutive i j →
      ∃ k : Block, consecutive i k ∧ consecutive j k := by decide
  obtain ⟨k, hka, hkb⟩ := common _ _ hab.2
  obtain ⟨w, hwk, hw⟩ := fresh_vertex T hT k
  refine ⟨w, hw, fun h => h.2 ?_, fun h => h.2 ?_⟩
  · rwa [hwk]
  · rwa [hwk]

private theorem protected_pair {S : Set (Sym2 V)} {a b w : V}
    (hab : s(a, b) ∈ S) (haw : ¬G.Adj a w) (hbw : ¬G.Adj b w) :
    ∀ u ∈ ({w, a, b} : Finset V), ∀ v ∈ ({w, a, b} : Finset V),
      G.Adj u v → collapse S u = collapse S v := by
  intro u hu v hv h
  have he := collapse_edge hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first
    | rfl
    | exact he
    | exact he.symm
    | exact (haw h).elim
    | exact (hbw h).elim
    | exact (haw h.symm).elim
    | exact (hbw h.symm).elim

private theorem contract_one {a b : V} (hab : G.Adj a b) :
    (contract G ({s(a, b)} : Set (Sym2 V))).Colorable 12 := by
  obtain ⟨w, hw, haw, hbw⟩ :=
    fresh_nonadjacent {a, b} (Finset.card_le_two.trans_lt (by decide)) hab
  let T : Finset V := {w, a, b}
  let S : Set (Sym2 V) := {s(a, b)}
  have hT : T.card = 3 := by simp [T, hw, hab.1]
  have hout : (G.induce {v | v ∉ T}).Colorable 11 :=
    outside_colorable T (Or.inl ⟨hT, rfl⟩)
  refine extend_coloring (S := S) hout (fun _ => (0 : Fin 1)) ?_ ?_
  · intro u v h
    simp only [S, Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [T]
  · intro u hu v hv ha _
    exact protected_pair (S := S) (by simp [S]) haw hbw u hu v hv ha

private theorem contract_incident {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : b ≠ c) :
    (contract G ({s(a, b), s(a, c)} : Set (Sym2 V))).Colorable 12 := by
  let T : Finset V := {a, b, c}
  let S : Set (Sym2 V) := {s(a, b), s(a, c)}
  have hT : T.card = 3 := by simp [T, hab.1, hac.1, hbc]
  have hout : (G.induce {v | v ∉ T}).Colorable 11 :=
    outside_colorable T (Or.inl ⟨hT, rfl⟩)
  have h1 : collapse S a = collapse S b := collapse_edge (by simp [S])
  have h2 : collapse S a = collapse S c := collapse_edge (by simp [S])
  have hall (u : V) (hu : u ∈ T) : collapse S u = collapse S a := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · rfl
    · exact h1.symm
    · exact h2.symm
  refine extend_coloring (S := S) hout (fun _ => (0 : Fin 1)) ?_ ?_
  · intro u v h
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [T]
  · intro u hu v hv _ _
    exact (hall u hu).trans (hall v hv).symm

private theorem contract_disjoint {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (contract G ({s(a, b), s(c, d)} : Set (Sym2 V))).Colorable 12 := by
  obtain ⟨w, hw, haw, hbw⟩ :=
    fresh_nonadjacent {a, b, c, d} (Finset.card_le_four.trans_lt (by decide)) hab
  let A : Finset V := {w, a, b}
  let B : Finset V := {c, d}
  let T := A ∪ B
  let S : Set (Sym2 V) := {s(a, b), s(c, d)}
  let inside (u : V) : Fin 2 := if u ∈ B then 1 else 0
  have hT' : T = {w, a, b, c, d} := by
    ext x
    simp only [T, A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hT : T.card = 5 := by
    rw [hT']
    simp [hw, hab.1, hcd.1, hac, had, hbc, hbd]
  have hout : (G.induce {v | v ∉ T}).Colorable 10 :=
    outside_colorable T (Or.inr ⟨hT, rfl⟩)
  refine extend_coloring (S := S) hout inside ?_ ?_
  · intro u v h
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [hT', inside, B, hac, had, hbc, hbd]
  · intro u hu v hv ha he
    by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
    · have h : collapse S c = collapse S d := collapse_edge (by simp [S])
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at huB hvB
      rcases huB with rfl | rfl <;> rcases hvB with rfl | rfl
      · rfl
      · exact h
      · exact h.symm
      · rfl
    · simp [inside, huB, hvB] at he
    · simp [inside, huB, hvB] at he
    · have huA := (Finset.mem_union.mp hu).resolve_right huB
      have hvA := (Finset.mem_union.mp hv).resolve_right hvB
      exact protected_pair (S := S) (by simp [S]) haw hbw u huA v hvA ha

private theorem contract_two {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hne : s(a, b) ≠ s(c, d)) :
    (contract G ({s(a, b), s(c, d)} : Set (Sym2 V))).Colorable 12 := by
  by_cases hac : a = c
  · subst c
    exact contract_incident hab hcd (fun h => hne (Sym2.congr_right.mpr h))
  by_cases had : a = d
  · subst d
    rw [show s(c, a) = s(a, c) from Sym2.eq_swap]
    exact contract_incident hab hcd.symm
      (fun h => hne ((Sym2.congr_right.mpr h).trans Sym2.eq_swap))
  by_cases hbc : b = c
  · subst c
    rw [show s(a, b) = s(b, a) from Sym2.eq_swap]
    exact contract_incident hab.symm hcd
      (fun h => hne (Sym2.eq_swap.trans (Sym2.congr_right.mpr h)))
  by_cases hbd : b = d
  · subst d
    rw [show s(a, b) = s(b, a) from Sym2.eq_swap, show s(c, b) = s(b, c) from Sym2.eq_swap]
    exact contract_incident hab.symm hcd.symm
      (fun h => hne (Sym2.eq_swap.trans ((Sym2.congr_right.mpr h).trans Sym2.eq_swap)))
  exact contract_disjoint hab hcd hac had hbc hbd

private theorem contractions (S : Finset (Sym2 V)) (hS : (S : Set (Sym2 V)) ⊆ G.edgeSet)
    (h₁ : 1 ≤ S.card) (h₂ : S.card ≤ 2) :
    (contract G (S : Set (Sym2 V))).Colorable 12 := by
  classical
  have hc : S.card = 1 ∨ S.card = 2 := by omega
  rcases hc with hc | hc
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc
    obtain ⟨⟨a, b⟩, rfl⟩ := Sym2.mk_surjective e
    have ha : G.Adj a b := @hS s(a, b) (by simp)
    change (contract G (({s(a, b)} : Finset (Sym2 V)) : Set (Sym2 V))).Colorable 12
    rw [Finset.coe_singleton]
    exact contract_one ha
  · obtain ⟨e, f, hne, rfl⟩ := Finset.card_eq_two.mp hc
    obtain ⟨⟨a, b⟩, rfl⟩ := Sym2.mk_surjective e
    obtain ⟨⟨c, d⟩, rfl⟩ := Sym2.mk_surjective f
    have ha : G.Adj a b := @hS s(a, b) (by simp)
    have hb : G.Adj c d := @hS s(c, d) (by simp)
    change (contract G (({s(a, b), s(c, d)} : Finset (Sym2 V)) : Set (Sym2 V))).Colorable 12
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact contract_two ha hb hne

end Proof_S_mo_247738

theorem OMA.solution : type_of% @OMA.S_mo_247738.main := by
  open Proof_S_mo_247738 in
  exact ⟨25, G, connected, noncomplete, two_edges, fun S hS h₁ h₂ =>
    lt_of_le_of_lt (contractions S hS h₁ h₂).chromaticNumber_le chromatic_gt⟩
