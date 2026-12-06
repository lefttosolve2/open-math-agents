import OMAStatements.S_mo_415193

/-!
# Proof of MathOverflow 415193 (Complements of trees)

We prove all seven statements for finite tree complements:
1. Maximality without spanning bicliques (`Gᶜ.IsTree ↔ NoSpanningBiclique G ∧ maximal`).
2. Co-bipartiteness via path-length parity in a tree.
3. Chordality iff `Gᶜ.diam ≤ 3`.
4. Disconnectedness of `G` iff `Gᶜ` is a star.
5. Path characterization (`∀ v, codegree G v ≤ 2`) via a longest path in `Gᶜ`.
6–7. Caterpillar and lobster characterizations via `deleteCodegreeOne` and locally
     injective embeddings of `spider 2` and `spider 3`.
-/

namespace OMA.S_mo_415193_proof

open SimpleGraph OMA.S_mo_415193

/-! ### Part 1: Connectivity, trees, path uniqueness, and walk helpers -/

private lemma tree_path_unique {V : Type*} {T : SimpleGraph V} (hacyc : T.IsAcyclic)
    {a b : V} (p q : T.Path a b) : p = q :=
  (hacyc.subsingleton_path a b).elim p q

private lemma isPath_getVert_inj {V : Type*} {T : SimpleGraph V} {u v : V}
    {w : T.Walk u v} (hw : w.IsPath) {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length)
    (heq : w.getVert i = w.getVert j) : i = j := by
  induction w generalizing i j with
  | nil => simp at hi hj; omega
  | @cons a b c hab rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [Walk.getVert_zero, Walk.getVert_cons] at heq
        have hmem : rest.getVert j' ∈ rest.support := Walk.getVert_mem_support rest j'
        have hnot : a ∉ rest.support := (List.nodup_cons.mp hw.support_nodup).1
        rw [heq] at hnot
        exact False.elim (hnot hmem)
    | succ i' =>
      cases j with
      | zero =>
        simp only [Walk.getVert_zero, Walk.getVert_cons] at heq
        have hmem : rest.getVert i' ∈ rest.support := Walk.getVert_mem_support rest i'
        have hnot : a ∉ rest.support := (List.nodup_cons.mp hw.support_nodup).1
        rw [← heq] at hnot
        exact False.elim (hnot hmem)
      | succ j' =>
        simp only [Walk.getVert_cons, Walk.length_cons] at hi hj heq
        exact congrArg Nat.succ (ih hw.of_cons (by omega) (by omega) heq)

private lemma exists_path_le_length {V : Type*} [DecidableEq V] {T : SimpleGraph V} :
    ∀ {u v : V} (w : T.Walk u v), ∃ p : T.Path u v, p.1.length ≤ w.length
  | _, _, .nil => ⟨⟨.nil, by simp⟩, le_rfl⟩
  | u, _, .cons hadj rest => by
    obtain ⟨p, hp⟩ := exists_path_le_length rest
    by_cases hu : u ∈ p.1.support
    · refine ⟨⟨p.1.dropUntil u hu, p.2.dropUntil hu⟩, ?_⟩
      have hlen := congrArg Walk.length (p.1.take_spec hu)
      rw [Walk.length_append] at hlen
      simp only [Walk.length_cons]
      omega
    · refine ⟨⟨Walk.cons hadj p.1, p.2.cons hu⟩, ?_⟩
      simp only [Walk.length_cons]
      omega

private lemma walk_dropUntil_avoid_head {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    {a b c z : V} {hab : T.Adj a b} {rest : T.Walk b c} (hw : (Walk.cons hab rest).IsPath)
    (hz : z ∈ rest.support) : a ∉ (rest.dropUntil z hz).support := by
  intro ha_in
  have hnot : a ∉ rest.support := (List.nodup_cons.mp hw.support_nodup).1
  exact hnot (Walk.support_dropUntil_subset_support rest hz ha_in)

private lemma noSpanningBiclique_iff_connected {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    NoSpanningBiclique G ↔ Gᶜ.Connected := by
  constructor
  · intro hns
    obtain ⟨u₀⟩ := ‹Nonempty V›
    rw [connected_iff_exists_forall_reachable]
    refine ⟨u₀, fun v => ?_⟩
    by_contra hnr
    let S : Set V := {x | Gᶜ.Reachable u₀ x}
    have hS : S.Nonempty := ⟨u₀, Reachable.refl u₀⟩
    have hSc : Sᶜ.Nonempty := ⟨v, hnr⟩
    obtain ⟨a, ha, b, hb, hnot⟩ := hns S hS hSc
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    have hadj : Gᶜ.Adj a b := (compl_adj _ _ _).mpr ⟨hab, hnot⟩
    exact hb (ha.trans hadj.reachable)
  · intro hconn S hS hSc
    obtain ⟨u, hu⟩ := hS
    obtain ⟨v, hv⟩ := hSc
    obtain ⟨w⟩ := hconn u v
    induction w with
    | nil => exact absurd hu hv
    | @cons a b c hadj _ ih =>
      by_cases hb : b ∈ S
      · exact ih hb hv
      · exact ⟨a, hu, b, hb, ((compl_adj _ _ _).mp hadj).2⟩

private lemma walk_in_deleteEdges_of_avoid {V : Type*} (T : SimpleGraph V)
    (e : Sym2 V) {a b : V} (q : T.Walk a b) (hq : e ∉ q.edges) :
    (T.deleteEdges {e}).Reachable a b := by
  induction q with
  | nil => exact Reachable.refl _
  | @cons x y z hxy rest ih =>
    have hne : s(x, y) ≠ e := fun h => hq (by simp [h])
    have hrest : e ∉ rest.edges := fun h => hq (by simp [h])
    have hadj : (T.deleteEdges {e}).Adj x y := ⟨hxy, fun h => hne (Set.mem_singleton_iff.mp h.1)⟩
    exact hadj.reachable.trans (ih hrest)

private lemma walk_in_deleteEdges_replace {V : Type*} (T : SimpleGraph V)
    {u w : V} (hp_del : (T.deleteEdges {s(u, w)}).Reachable w u)
    {a b : V} (q : T.Walk a b) :
    (T.deleteEdges {s(u, w)}).Reachable a b := by
  induction q with
  | nil => exact Reachable.refl _
  | @cons x y z hxy _ ih =>
    by_cases hxy_eq : s(x, y) = s(u, w)
    · rw [Sym2.eq_iff] at hxy_eq
      rcases hxy_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp_del.symm.trans ih
      · exact hp_del.trans ih
    · have hadj : (T.deleteEdges {s(u, w)}).Adj x y :=
        ⟨hxy, fun h => hxy_eq (Set.mem_singleton_iff.mp h.1)⟩
      exact hadj.reachable.trans ih

private lemma compl_isTree_iff_maximal {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    Gᶜ.IsTree ↔ NoSpanningBiclique G ∧
      ∀ H : SimpleGraph (Fin n), G ≤ H → NoSpanningBiclique H → G = H := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [isTree_iff, noSpanningBiclique_iff_connected]
  constructor
  · rintro ⟨hconn, hacyc⟩
    refine ⟨hconn, fun H hGH hnsH => ?_⟩
    have hconnH : Hᶜ.Connected := (noSpanningBiclique_iff_connected H).mp hnsH
    have hcompl : Hᶜ ≤ Gᶜ := fun u v huv =>
      ⟨((compl_adj _ _ _).mp huv).1, fun hG => ((compl_adj _ _ _).mp huv).2 (hGH hG)⟩
    suffices hEq : Gᶜ = Hᶜ by
      have := congrArg Compl.compl hEq
      simpa using this
    ext u v
    constructor
    · intro huv
      by_contra hnot
      obtain ⟨p⟩ := hconnH u v
      let q : Hᶜ.Path u v := p.toPath
      let qG : Gᶜ.Path u v := ⟨q.1.map (Hom.ofLE hcompl), q.2.map Function.injective_id⟩
      have hadj_path : (⟨Walk.cons huv Walk.nil, by simp [huv.ne]⟩ : Gᶜ.Path u v) = qG :=
        tree_path_unique hacyc _ _
      have hlen := congrArg (fun x : Gᶜ.Path u v => x.1.length) hadj_path
      have hqlen : q.1.length = 1 := by simpa [qG] using hlen.symm
      cases hq : q.1 with
      | nil => rw [hq] at hqlen; simp at hqlen
      | @cons _ w _ hqw qrest =>
        rw [hq] at hqlen
        simp only [Walk.length_cons] at hqlen
        have hrest0 : qrest.length = 0 := by omega
        have hweq : w = v := Walk.eq_of_length_eq_zero hrest0
        subst hweq
        exact hnot hqw
    · exact fun huv => hcompl huv
  · rintro ⟨hconn, hmax⟩
    refine ⟨hconn, fun v c hc => ?_⟩
    cases hcw : c with
    | nil => exact hc.ne_nil hcw
    | @cons _ w _ hadj p =>
      have hp_avoid : s(v, w) ∉ p.edges := by
        intro hmem
        have hnodup := hc.edges_nodup
        rw [hcw] at hnodup
        simp at hnodup
        exact hnodup.1 hmem
      let T' := Gᶜ.deleteEdges {s(v, w)}
      let H : SimpleGraph (Fin n) := T'ᶜ
      have hGH : G ≤ H := by
        intro a b hab
        by_contra hnot
        have hT' : T'.Adj a b := by
          have hne : a ≠ b := G.ne_of_adj hab
          by_contra hnT'
          exact hnot ⟨hne, hnT'⟩
        exact ((compl_adj _ _ _).mp hT'.1).2 hab
      have hp_del : T'.Reachable w v := walk_in_deleteEdges_of_avoid Gᶜ s(v, w) p hp_avoid
      have hconnH : Hᶜ.Connected := by
        rw [connected_iff_exists_forall_reachable]
        refine ⟨v, fun z => ?_⟩
        obtain ⟨q⟩ := hconn v z
        have : T'.Reachable v z := walk_in_deleteEdges_replace Gᶜ hp_del q
        simpa [H] using this
      have hnsH : NoSpanningBiclique H := (noSpanningBiclique_iff_connected H).mpr hconnH
      have hEq := hmax H hGH hnsH
      have hH_not : ¬ Hᶜ.Adj v w := by
        change ¬ T'ᶜᶜ.Adj v w
        simp [T']
      rw [← hEq] at hH_not
      exact hH_not hadj

/-! ### Part 2: Co-bipartiteness -/

private lemma path_takeUntil_lt {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hacyc : T.IsAcyclic) {r u v : V} (hne : u ≠ v) (p : T.Path r u) (q : T.Path r v)
    (hv : v ∈ p.1.support) : q.1.length < p.1.length := by
  let pt : T.Path r v := ⟨p.1.takeUntil v hv, p.2.takeUntil hv⟩
  have hpt : pt = q := tree_path_unique hacyc pt q
  have hlen_sum : p.1.length = (p.1.takeUntil v hv).length + (p.1.dropUntil v hv).length := by
    have happ := p.1.take_spec hv
    have hl := congrArg Walk.length happ
    rw [Walk.length_append] at hl
    exact hl.symm
  have hdrop_pos : 0 < (p.1.dropUntil v hv).length := by
    by_contra h0
    have h0' : (p.1.dropUntil v hv).length = 0 := by omega
    exact hne (Walk.eq_of_length_eq_zero h0').symm
  have hqlen : q.1.length = (p.1.takeUntil v hv).length := by
    simpa [pt] using congrArg (fun x : T.Path r v => x.1.length) hpt.symm
  omega

private lemma tree_bipartite {V : Type*} [DecidableEq V] {T : SimpleGraph V} (ht : T.IsTree) :
    ∃ c : V → Bool, ∀ u v : V, T.Adj u v → c u ≠ c v := by
  have htree := ht
  rw [isTree_iff] at htree
  obtain ⟨hconn, hacyc⟩ := htree
  obtain ⟨root⟩ := hconn.nonempty
  have hpath : ∀ v : V, Nonempty (T.Path root v) := fun v => ⟨(hconn root v).some.toPath⟩
  let q : ∀ v : V, T.Path root v := fun v => Classical.choice (hpath v)
  refine ⟨fun v => decide (Even (q v).1.length), fun u v huv hcol => ?_⟩
  have heven : Even (q u).1.length ↔ Even (q v).1.length := by simpa using hcol
  by_cases hv : v ∈ (q u).1.support
  · by_cases hu : u ∈ (q v).1.support
    · have h1 := path_takeUntil_lt hacyc huv.ne (q u) (q v) hv
      have h2 := path_takeUntil_lt hacyc huv.ne.symm (q v) (q u) hu
      omega
    · let q' : T.Path root u := ⟨(q v).1.concat huv.symm, (q v).2.concat hu huv.symm⟩
      have hq' := tree_path_unique hacyc q' (q u)
      have hlen := congrArg (fun x : T.Path root u => x.1.length) hq'
      simp [q'] at hlen
      rw [← hlen, Nat.even_add_one] at heven
      rcases Nat.even_or_odd (q v).1.length with h | h
      · simp [h] at heven
      · exact (Nat.not_even_iff_odd.mpr h) (by simpa [Nat.not_even_iff_odd.mpr h] using heven)
  · let q' : T.Path root v := ⟨(q u).1.concat huv, (q u).2.concat hv huv⟩
    have hq' := tree_path_unique hacyc q' (q v)
    have hlen := congrArg (fun x : T.Path root v => x.1.length) hq'
    simp [q'] at hlen
    rw [← hlen, Nat.even_add_one] at heven
    rcases Nat.even_or_odd (q u).1.length with h | h
    · simp [h] at heven
    · exact (Nat.not_even_iff_odd.mpr h) (by simpa [Nat.not_even_iff_odd.mpr h] using heven)

/-! ### Part 3: Chordality iff diameter ≤ 3 -/

private lemma tree_dist_eq_path_length {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (ht : T.IsTree) {u v : V} (p : T.Path u v) : T.dist u v = p.1.length := by
  have htree := ht
  rw [isTree_iff] at htree
  obtain ⟨hconn, hacyc⟩ := htree
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u v
  obtain ⟨pw, hpw_le⟩ := exists_path_le_length w
  have hle : T.dist u v ≤ p.1.length := dist_le p.1
  have heq : pw = p := tree_path_unique hacyc pw p
  rw [heq] at hpw_le
  omega

private lemma tree_path_not_adj_of_ge_two {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    (hacyc : T.IsAcyclic) {u v : V} (w : T.Walk u v) (hw : w.IsPath) {i j : ℕ}
    (hi : i + 2 ≤ j) (hj : j ≤ w.length) :
    ¬ T.Adj (w.getVert i) (w.getVert j) := by
  induction w generalizing i j with
  | nil => simp at hj; omega
  | @cons a b c hab rest ih =>
    cases i with
    | zero =>
      intro hadj
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => omega
        | succ j'' =>
          have hj_le : j'' + 1 ≤ rest.length := by simp at hj; omega
          let z := rest.getVert (j'' + 1)
          have hz_mem : z ∈ rest.support := Walk.getVert_mem_support rest (j'' + 1)
          have hadj' : T.Adj a z := by simpa [z] using hadj
          let rest_p : T.Path b c := ⟨rest, hw.of_cons⟩
          have ha_not : a ∉ (rest.dropUntil z hz_mem).support :=
            walk_dropUntil_avoid_head hw hz_mem
          let p_short : T.Path a c :=
            ⟨Walk.cons hadj' (rest.dropUntil z hz_mem),
              (rest_p.2.dropUntil hz_mem).cons ha_not⟩
          have hp_eq := tree_path_unique hacyc ⟨Walk.cons hab rest, hw⟩ p_short
          have hlen := congrArg (fun x : T.Path a c => x.1.length) hp_eq
          have hsum := congrArg Walk.length (rest.take_spec hz_mem)
          rw [Walk.length_append] at hsum
          have htake_pos : 2 ≤ (rest.takeUntil z hz_mem).length + 1 := by
            by_cases ht0 : (rest.takeUntil z hz_mem).length = 0
            · have hzb : z = b := (Walk.eq_of_length_eq_zero ht0).symm
              have hidx : rest.getVert 0 = rest.getVert (j'' + 1) := by simpa [z] using hzb.symm
              have := isPath_getVert_inj hw.of_cons (Nat.zero_le _) hj_le hidx
              omega
            · omega
          simp [p_short] at hlen
          omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [Walk.length_cons] at hj
        exact ih hw.of_cons (by omega) (by omega)

private lemma tree_diam_ne_top {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hconn : T.Connected) : T.ediam ≠ ⊤ := by
  apply ne_of_lt
  refine lt_of_le_of_lt (iSup_le fun u => iSup_le fun v => ?_) (WithTop.coe_lt_top (Fintype.card V))
  obtain ⟨w⟩ := hconn u v
  let p := w.toPath
  have hdist : T.edist u v ≤ p.1.length := Walk.edist_le p.1
  have hlen : p.1.length ≤ Fintype.card V := by
    have h1 := p.2.support_nodup.length_le_card
    have h2 : p.1.support.length = p.1.length + 1 := Walk.length_support p.1
    omega
  exact hdist.trans (Nat.cast_le.mpr hlen)

private lemma tree_diam_le_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : SimpleGraph V} (ht : T.IsTree) (k : ℕ) :
    T.diam ≤ k ↔ ∀ u v : V, ∀ p : T.Path u v, p.1.length ≤ k := by
  have htree := ht
  rw [isTree_iff] at htree
  obtain ⟨hconn, _⟩ := htree
  have hne : T.ediam ≠ ⊤ := tree_diam_ne_top hconn
  constructor
  · intro hdiam u v p
    rw [← tree_dist_eq_path_length ht p]
    exact (dist_le_diam hne).trans hdiam
  · intro hp
    have he : T.ediam ≤ k := iSup_le fun u => iSup_le fun v => by
      obtain ⟨w⟩ := hconn u v
      let p := w.toPath
      have hlen : p.1.length ≤ k := hp u v p
      have hd : T.edist u v ≤ p.1.length := Walk.edist_le p.1
      exact hd.trans (Nat.cast_le.mpr hlen)
    exact ENat.toNat_le_of_le_natCast he

private lemma chordal_iff_compl_diam_le_three {n : ℕ} (G : SimpleGraph (Fin n))
    (ht : Gᶜ.IsTree) : Chordal G ↔ Gᶜ.diam ≤ 3 := by
  have htree := ht
  rw [isTree_iff] at htree
  obtain ⟨hconn, hacyc⟩ := htree
  have : Nonempty (Fin n) := hconn.nonempty
  constructor
  · intro hch
    rw [tree_diam_le_iff ht]
    intro u v p
    by_contra hlt
    have h4 : 4 ≤ p.1.length := by omega
    let x0 := p.1.getVert 0
    let x1 := p.1.getVert 1
    let x3 := p.1.getVert 3
    let x4 := p.1.getVert 4
    let f : Fin 4 → Fin n := ![x0, x3, x1, x4]
    have hget_inj : ∀ {a b : ℕ}, a ≤ 4 → b ≤ 4 → p.1.getVert a = p.1.getVert b → a = b :=
      fun ha hb heq => isPath_getVert_inj p.2 (ha.trans h4) (hb.trans h4) heq
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      all_goals have := hget_inj (by omega) (by omega) hij; omega
    have hadj01 : Gᶜ.Adj x0 x1 := p.1.adj_getVert_succ (by omega)
    have hadj34 : Gᶜ.Adj x3 x4 := p.1.adj_getVert_succ (by omega)
    have h3le : 3 ≤ p.1.length := by omega
    have h4le : 4 ≤ p.1.length := by omega
    have hna03 : ¬ Gᶜ.Adj x0 x3 :=
      tree_path_not_adj_of_ge_two hacyc p.1 p.2 (i := 0) (j := 3) (by omega) h3le
    have hna04 : ¬ Gᶜ.Adj x0 x4 :=
      tree_path_not_adj_of_ge_two hacyc p.1 p.2 (i := 0) (j := 4) (by omega) h4le
    have hna13 : ¬ Gᶜ.Adj x1 x3 :=
      tree_path_not_adj_of_ge_two hacyc p.1 p.2 (i := 1) (j := 3) (by omega) h3le
    have hna14 : ¬ Gᶜ.Adj x1 x4 :=
      tree_path_not_adj_of_ge_two hacyc p.1 p.2 (i := 1) (j := 4) (by omega) h4le
    have hG : ∀ a b : Fin n, G.Adj a b ↔ a ≠ b ∧ ¬ Gᶜ.Adj a b := fun a b =>
      ⟨fun h => ⟨h.ne, fun hc => ((compl_adj _ _ _).mp hc).2 h⟩,
       fun ⟨hne, hnc⟩ => by_contra fun hn => hnc ((compl_adj _ _ _).mpr ⟨hne, hn⟩)⟩
    refine hch 0 ⟨⟨⟨f, hf_inj⟩, ?_⟩⟩
    intro i j
    rw [show cycleGraph (0 + 4) = cycleGraph 4 from rfl, hG]
    fin_cases i <;> fin_cases j <;> dsimp [f] <;>
      first
      | exact ⟨fun ⟨hne, _⟩ => absurd rfl hne, fun hc => absurd hc (by rw [cycleGraph_adj]; decide)⟩
      | exact ⟨fun ⟨_, hnc⟩ => absurd (by first | exact hadj01 | exact hadj01.symm | exact hadj34 | exact hadj34.symm) hnc,
               fun hc => absurd hc (by rw [cycleGraph_adj]; decide)⟩
      | exact ⟨fun _ => by rw [cycleGraph_adj]; decide,
               fun _ => ⟨fun h => by have := hget_inj (by omega) (by omega) h; omega,
                         by first | exact hna03 | exact fun h => hna03 h.symm
                                  | exact hna13 | exact fun h => hna13 h.symm
                                  | exact hna14 | exact fun h => hna14 h.symm
                                  | exact hna04 | exact fun h => hna04 h.symm⟩⟩
  · intro hdiam k ⟨f⟩
    rw [tree_diam_le_iff ht] at hdiam
    obtain ⟨c, hc⟩ := tree_bipartite ht
    have hGcol : ∀ a b : Fin (k + 4), a ≠ b → c (f a) = c (f b) → (cycleGraph (k + 4)).Adj a b := by
      intro a b hab hceq
      rw [← f.map_rel_iff]
      by_contra hnot
      have hadjc : Gᶜ.Adj (f a) (f b) := (compl_adj _ _ _).mpr ⟨f.injective.ne hab, hnot⟩
      exact hc (f a) (f b) hadjc hceq
    have hge2 : ∀ {a b : Fin n} (hne : a ≠ b) (hnadj : ¬ Gᶜ.Adj a b) (w : Gᶜ.Walk a b),
        2 ≤ w.length := fun hne hnadj w => by
      cases w with
      | nil => exact absurd rfl hne
      | @cons _ y _ hay rest =>
        cases rest with
        | nil => exact absurd hay hnadj
        | cons _ _ => simp
    cases k with
    | zero =>
      let v0 := f 0; let v1 := f 1; let v2 := f 2; let v3 := f 3
      have h02 : Gᶜ.Adj v0 v2 := (compl_adj _ _ _).mpr
        ⟨f.injective.ne (by decide), by rw [f.map_rel_iff, cycleGraph_adj]; decide⟩
      have h13 : Gᶜ.Adj v1 v3 := (compl_adj _ _ _).mpr
        ⟨f.injective.ne (by decide), by rw [f.map_rel_iff, cycleGraph_adj]; decide⟩
      have hn01 : ¬ Gᶜ.Adj v0 v1 := fun h =>
        ((compl_adj _ _ _).mp h).2 (by rw [f.map_rel_iff, cycleGraph_adj]; decide)
      have hn03 : ¬ Gᶜ.Adj v0 v3 := fun h =>
        ((compl_adj _ _ _).mp h).2 (by rw [f.map_rel_iff, cycleGraph_adj]; decide)
      have hn21 : ¬ Gᶜ.Adj v2 v1 := fun h =>
        ((compl_adj _ _ _).mp h).2 (by rw [f.map_rel_iff, cycleGraph_adj]; decide)
      have hn23 : ¬ Gᶜ.Adj v2 v3 := fun h =>
        ((compl_adj _ _ _).mp h).2 (by rw [f.map_rel_iff, cycleGraph_adj]; decide)
      have hne01 : v0 ≠ v1 := f.injective.ne (by decide)
      have hne21 : v2 ≠ v1 := f.injective.ne (by decide)
      have hne03 : v0 ≠ v3 := f.injective.ne (by decide)
      have hne23 : v2 ≠ v3 := f.injective.ne (by decide)
      obtain ⟨w01⟩ := hconn v0 v1
      let p : Gᶜ.Path v0 v1 := w01.toPath
      by_cases hv2 : v2 ∈ p.1.support
      · let p2 : Gᶜ.Path v2 v1 := ⟨p.1.dropUntil v2 hv2, p.2.dropUntil hv2⟩
        have hfirst : p.1.takeUntil v2 hv2 = Walk.cons h02 Walk.nil := by
          let pt : Gᶜ.Path v0 v2 := ⟨p.1.takeUntil v2 hv2, p.2.takeUntil hv2⟩
          exact congrArg Subtype.val (tree_path_unique hacyc pt ⟨Walk.cons h02 Walk.nil, by simp [h02.ne]⟩)
        have hv0_not : v0 ∉ p2.1.support := by
          intro hmem
          have hsp := p.1.take_spec hv2
          have hnodup := p.2.support_nodup
          rw [← hsp, hfirst] at hnodup
          simp at hnodup
          exact hnodup.1 hmem
        have hp2_ge2 : 2 ≤ p2.1.length := hge2 hne21 hn21 p2.1
        by_cases hv3 : v3 ∈ p2.1.support
        · let p3 : Gᶜ.Path v2 v3 := ⟨p2.1.takeUntil v3 hv3, p2.2.takeUntil hv3⟩
          have hp3_ge2 : 2 ≤ p3.1.length := hge2 hne23 hn23 p3.1
          have hp2_len : p.1.length = 1 + p2.1.length := by
            have hsp := congrArg Walk.length (p.1.take_spec hv2)
            rw [Walk.length_append, hfirst] at hsp
            simpa [p2] using hsp.symm
          have hdrop3 : 1 ≤ (p2.1.dropUntil v3 hv3).length := by
            let pd : Gᶜ.Path v3 v1 := ⟨p2.1.dropUntil v3 hv3, p2.2.dropUntil hv3⟩
            have := tree_path_unique hacyc pd ⟨Walk.cons h13.symm Walk.nil, by simp [h13.ne.symm]⟩
            have hl := congrArg (fun x : Gᶜ.Path v3 v1 => x.1.length) this
            simp [pd] at hl
            omega
          have hp2_sum := congrArg Walk.length (p2.1.take_spec hv3)
          rw [Walk.length_append] at hp2_sum
          have hp_le := hdiam v0 v1 p
          have hp3_len : p3.1.length = (p2.1.takeUntil v3 hv3).length := rfl
          omega
        · let q03 : Gᶜ.Path v0 v3 :=
            ⟨Walk.cons h02 (p2.1.concat h13),
              ((p2.2.concat hv3 h13).cons (by
                intro hmem
                rw [Walk.support_concat] at hmem
                simp at hmem
                rcases hmem with hmem | heq
                · exact hv0_not hmem
                · exact hne03 heq))⟩
          have hq_le := hdiam v0 v3 q03
          simp [q03] at hq_le
          omega
      · by_cases hv3 : v3 ∈ p.1.support
        · let p3 : Gᶜ.Path v0 v3 := ⟨p.1.takeUntil v3 hv3, p.2.takeUntil hv3⟩
          have hlast : p.1.dropUntil v3 hv3 = Walk.cons h13.symm Walk.nil := by
            let pd : Gᶜ.Path v3 v1 := ⟨p.1.dropUntil v3 hv3, p.2.dropUntil hv3⟩
            exact congrArg Subtype.val (tree_path_unique hacyc pd ⟨Walk.cons h13.symm Walk.nil, by simp [h13.ne.symm]⟩)
          have hv1_not : v1 ∉ p3.1.support := by
            intro hmem
            have hsp := p.1.take_spec hv3
            have hnodup := p.2.support_nodup
            rw [← hsp, hlast] at hnodup
            rw [Walk.support_append] at hnodup
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons] at hnodup
            exact ((List.nodup_append.mp hnodup).2.2 v1 hmem v1 (by simp)) rfl
          have hp3_ge2 : 2 ≤ p3.1.length := hge2 hne03 hn03 p3.1
          let q21 : Gᶜ.Path v2 v1 :=
            ⟨Walk.cons h02.symm (p3.1.concat h13.symm),
              ((p3.2.concat hv1_not h13.symm).cons (by
                intro hmem
                rw [Walk.support_concat] at hmem
                simp at hmem
                rcases hmem with hmem | heq
                · exact hv2 (Walk.support_takeUntil_subset_support p.1 hv3 hmem)
                · exact hne21 heq))⟩
          have hq_le := hdiam v2 v1 q21
          simp [q21] at hq_le
          omega
        · have hp_ge2 : 2 ≤ p.1.length := hge2 hne01 hn01 p.1
          let q23 : Gᶜ.Path v2 v3 :=
            ⟨Walk.cons h02.symm (p.1.concat h13),
              ((p.2.concat hv3 h13).cons (by
                intro hmem
                rw [Walk.support_concat] at hmem
                simp at hmem
                rcases hmem with hmem | heq
                · exact hv2 hmem
                · exact hne23 heq))⟩
          have hq_le := hdiam v2 v3 q23
          simp [q23] at hq_le
          omega
    | succ k' =>
      cases k' with
      | zero =>
        have h02 : c (f 0) ≠ c (f 2) := fun h => by
          have := hGcol 0 2 (by decide) h; rw [cycleGraph_adj] at this; exact absurd this (by decide)
        have h03 : c (f 0) ≠ c (f 3) := fun h => by
          have := hGcol 0 3 (by decide) h; rw [cycleGraph_adj] at this; exact absurd this (by decide)
        have h13 : c (f 1) ≠ c (f 3) := fun h => by
          have := hGcol 1 3 (by decide) h; rw [cycleGraph_adj] at this; exact absurd this (by decide)
        have h14 : c (f 1) ≠ c (f 4) := fun h => by
          have := hGcol 1 4 (by decide) h; rw [cycleGraph_adj] at this; exact absurd this (by decide)
        have h24 : c (f 2) ≠ c (f 4) := fun h => by
          have := hGcol 2 4 (by decide) h; rw [cycleGraph_adj] at this; exact absurd this (by decide)
        cases hc0 : c (f 0) <;> cases hc1 : c (f 1) <;> cases hc2 : c (f 2) <;>
          cases hc3 : c (f 3) <;> cases hc4 : c (f 4) <;>
          (rw [hc0, hc2] at h02; rw [hc0, hc3] at h03; rw [hc1, hc3] at h13;
           rw [hc1, hc4] at h14; rw [hc2, hc4] at h24;
           first | exact h02 rfl | exact h03 rfl | exact h13 rfl | exact h14 rfl | exact h24 rfl)
      | succ k'' =>
        have hcyc_nadj : ∀ a b : ℕ, (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 4) ∨ (a = 2 ∧ b = 4) →
            ∀ (ha : a < k'' + 6) (hb : b < k'' + 6),
              ¬ (cycleGraph (k'' + 6)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b hab ha hb hadj
          rw [cycleGraph_adj] at hadj
          have hsub : ∀ x y : Fin (k'' + 6), x - y = 1 →
              (x.val ≥ y.val ∧ x.val - y.val = 1) ∨ (x.val < y.val ∧ x.val + (k'' + 6) - y.val = 1) := by
            intro x y hxy
            have hx := x.isLt
            have hy := y.isLt
            have hv := congrArg Fin.val hxy
            simp only [Fin.val_sub, Fin.val_one'] at hv
            have hm : (k'' + 6) > 1 := by omega
            rw [Nat.mod_eq_of_lt hm] at hv
            by_cases hle : y.val ≤ x.val
            · left; refine ⟨hle, ?_⟩
              have hlt : x.val - y.val < k'' + 6 := by omega
              have : ((k'' + 6 - y.val) + x.val) % (k'' + 6) = (x.val - y.val) := by
                rw [show (k'' + 6 - y.val) + x.val = (k'' + 6) + (x.val - y.val) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
              omega
            · right; refine ⟨by omega, ?_⟩
              have hlt : x.val + (k'' + 6) - y.val < k'' + 6 := by omega
              have : ((k'' + 6 - y.val) + x.val) % (k'' + 6) = x.val + (k'' + 6) - y.val := by
                rw [show (k'' + 6 - y.val) + x.val = x.val + (k'' + 6) - y.val by omega,
                  Nat.mod_eq_of_lt hlt]
              omega
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hadj with heq | heq <;>
            rcases hsub _ _ heq with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
            simp only at h1 <;> omega
        have h02 : c (f ⟨0, by omega⟩) ≠ c (f ⟨2, by omega⟩) := fun h =>
          hcyc_nadj 0 2 (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega)
            (hGcol _ _ (by simp [Fin.ext_iff]) h)
        have h04 : c (f ⟨0, by omega⟩) ≠ c (f ⟨4, by omega⟩) := fun h =>
          hcyc_nadj 0 4 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by omega) (by omega)
            (hGcol _ _ (by simp [Fin.ext_iff]) h)
        have h24 : c (f ⟨2, by omega⟩) ≠ c (f ⟨4, by omega⟩) := fun h =>
          hcyc_nadj 2 4 (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by omega) (by omega)
            (hGcol _ _ (by simp [Fin.ext_iff]) h)
        cases hc0 : c (f ⟨0, by omega⟩) <;> cases hc2 : c (f ⟨2, by omega⟩) <;>
          cases hc4 : c (f ⟨4, by omega⟩)
        all_goals
          first
          | exact h02 (hc0.trans hc2.symm)
          | exact h04 (hc0.trans hc4.symm)
          | exact h24 (hc2.trans hc4.symm)

/-! ### Part 4: Disconnectedness iff universal vertex in complement -/

private lemma mk_cycle4 {V : Type*} {T : SimpleGraph V} {a₁ a₂ b₁ b₂ : V}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hab₁ : a₁ ≠ b₁) (hab₂ : a₁ ≠ b₂) (ha₂b₁ : a₂ ≠ b₁) (ha₂b₂ : a₂ ≠ b₂)
    (h1 : T.Adj a₁ b₁) (h2 : T.Adj a₂ b₁) (h3 : T.Adj a₂ b₂) (h4 : T.Adj a₁ b₂) :
    ∃ c : T.Walk a₁ a₁, c.IsCycle := by
  let c : T.Walk a₁ a₁ :=
    Walk.cons h1 (Walk.cons h2.symm (Walk.cons h3 (Walk.cons h4.symm Walk.nil)))
  refine ⟨c, ?_⟩
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, by simp [c], ?_⟩
  · simp_all [c, Walk.edges_cons, Sym2.eq_iff, ha.symm, hb.symm, hab₁.symm, hab₂.symm, ha₂b₁.symm, ha₂b₂.symm]
  · simp_all [c, List.nodup_cons, ha.symm, hb.symm, hab₁.symm, hab₂.symm, ha₂b₁.symm, ha₂b₂.symm]

private lemma mk_cycle3 {V : Type*} {T : SimpleGraph V} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : T.Adj a b) (h2 : T.Adj b c) (h3 : T.Adj c a) :
    ∃ w : T.Walk a a, w.IsCycle := by
  let w : T.Walk a a := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
  refine ⟨w, ?_⟩
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, by simp [w], ?_⟩
  · simp_all [w, Walk.edges_cons, Sym2.eq_iff, hab.symm, hac.symm, hbc.symm]
  · simp_all [w, List.nodup_cons, hab.symm, hac.symm, hbc.symm]

private lemma not_reachable_of_isolated {V : Type*} {G : SimpleGraph V} {v w : V}
    (hvw : v ≠ w) (hvisol : ∀ z, ¬ G.Adj v z) : ¬ G.Reachable v w := by
  intro ⟨p⟩
  cases p with
  | nil => exact hvw rfl
  | cons hadj _ => exact hvisol _ hadj

private lemma not_connected_iff_star {n : ℕ} (G : SimpleGraph (Fin n)) (ht : Gᶜ.IsTree)
    (hn : 2 ≤ n) :
    ¬ G.Connected ↔ ∃ v, (∀ w, ¬ G.Adj v w) ∧ ∀ u w, u ≠ v → w ≠ v → u ≠ w → G.Adj u w := by
  have htree := ht
  rw [isTree_iff] at htree
  obtain ⟨_, hacyc⟩ := htree
  constructor
  · intro hnc
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨v₀, w₀, hnr⟩ : ∃ v₀ w₀ : Fin n, ¬ G.Reachable v₀ w₀ := by
      by_contra hall
      push Not at hall
      exact hnc ⟨hall⟩
    let S : Set (Fin n) := {x | G.Reachable v₀ x}
    have hS : v₀ ∈ S := Reachable.refl v₀
    have hSc : w₀ ∈ Sᶜ := hnr
    have hadj_cross : ∀ a ∈ S, ∀ b ∈ Sᶜ, Gᶜ.Adj a b := fun a ha b hb =>
      (compl_adj _ _ _).mpr ⟨fun heq => hb (heq ▸ ha), fun hadj => hb (ha.trans hadj.reachable)⟩
    have hcard : (∀ a ∈ S, a = v₀) ∨ (∀ b ∈ Sᶜ, b = w₀) := by
      by_contra hboth
      push Not at hboth
      obtain ⟨⟨a₂, ha₂, ha₂_ne⟩, ⟨b₂, hb₂, hb₂_ne⟩⟩ := hboth
      have hne_ab : ∀ a ∈ S, ∀ b ∈ Sᶜ, a ≠ b := fun a ha b hb h => hb (h ▸ ha)
      obtain ⟨c, hc⟩ := mk_cycle4 ha₂_ne.symm hb₂_ne.symm
        (hne_ab v₀ hS w₀ hSc) (hne_ab v₀ hS b₂ hb₂) (hne_ab a₂ ha₂ w₀ hSc) (hne_ab a₂ ha₂ b₂ hb₂)
        (hadj_cross v₀ hS w₀ hSc) (hadj_cross a₂ ha₂ w₀ hSc)
        (hadj_cross a₂ ha₂ b₂ hb₂) (hadj_cross v₀ hS b₂ hb₂)
      exact hacyc c hc
    have hex_univ : ∃ v, ∀ w, w ≠ v → Gᶜ.Adj v w := by
      rcases hcard with hS1 | hSc1
      · refine ⟨v₀, fun z hz => hadj_cross v₀ hS z (fun hzS => hz (hS1 z hzS))⟩
      · refine ⟨w₀, fun z hz => ?_⟩
        by_cases hzS : z ∈ S
        · exact (hadj_cross z hzS w₀ hSc).symm
        · exact absurd (hSc1 z hzS) hz
    obtain ⟨v, hv⟩ := hex_univ
    refine ⟨v, fun w hadj => ?_, fun u w huv hwv huw => ?_⟩
    · have hne : w ≠ v := (G.ne_of_adj hadj).symm
      exact ((compl_adj _ _ _).mp (hv w hne)).2 hadj
    · by_contra hnot
      have huw_c : Gᶜ.Adj u w := (compl_adj _ _ _).mpr ⟨huw, hnot⟩
      obtain ⟨c, hc⟩ := mk_cycle3 huv.symm hwv.symm huw (hv u huv) huw_c (hv w hwv).symm
      exact hacyc c hc
  · rintro ⟨v, hvisol, _⟩ hconn
    by_cases hv0 : v.val = 0
    · let w : Fin n := ⟨1, by omega⟩
      have hvw : v ≠ w := fun h => by
        have := congrArg Fin.val h
        dsimp [w] at this
        omega
      exact not_reachable_of_isolated hvw hvisol (hconn v w)
    · let w : Fin n := ⟨0, by omega⟩
      have hvw : v ≠ w := fun h => by
        have := congrArg Fin.val h
        dsimp [w] at this
        omega
      exact not_reachable_of_isolated hvw hvisol (hconn v w)

/-! ### Part 5: Path characterization -/

private lemma pathShape_congr {V W : Type*} {H : SimpleGraph V} {K : SimpleGraph W}
    (e : H ≃g K) : PathShape H ↔ PathShape K := by
  constructor <;> rintro ⟨m, ⟨em⟩⟩
  · exact ⟨m, ⟨em.trans e⟩⟩
  · exact ⟨m, ⟨em.trans e.symm⟩⟩

private lemma pathShape_deg_le_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hp : PathShape T) : ∀ v : V, Nat.card (T.neighborSet v) ≤ 2 := by
  rintro v
  obtain ⟨m, ⟨e⟩⟩ := hp
  let side : T.neighborSet v → Bool := fun w => decide ((e.symm w.1).val < (e.symm v).val)
  have hside : Function.Injective side := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hseq
    have hadj₁ : (pathGraph m).Adj (e.symm v) (e.symm w₁) := e.symm.map_rel_iff.mpr hw₁
    have hadj₂ : (pathGraph m).Adj (e.symm v) (e.symm w₂) := e.symm.map_rel_iff.mpr hw₂
    rw [pathGraph_adj] at hadj₁ hadj₂
    have hlt : (e.symm w₁).val < (e.symm v).val ↔ (e.symm w₂).val < (e.symm v).val := by
      simpa [side] using hseq
    have hval : (e.symm w₁).val = (e.symm w₂).val := by omega
    have heq : e.symm w₁ = e.symm w₂ := Fin.ext hval
    exact Subtype.ext (e.symm.injective heq)
  calc Nat.card (T.neighborSet v) ≤ Nat.card Bool := Nat.card_le_card_of_injective side hside
    _ = 2 := by simp

private lemma exists_adj_across {V : Type*} {T : SimpleGraph V} (S : Set V)
    {z u : V} (q : T.Walk z u) (hz : z ∉ S) (hu : u ∈ S) :
    ∃ x ∉ S, ∃ y ∈ S, T.Adj x y := by
  induction q with
  | nil => exact absurd hu hz
  | @cons a b c hab rest ih =>
    by_cases hb : b ∈ S
    · exact ⟨a, hz, b, hb, hab⟩
    · exact ih hb hu

private lemma path_interior_neighbors_ge_two {V : Type*} {T : SimpleGraph V}
    {u v z : V} (p : T.Path u v) (hz : z ∈ p.1.support) (hzu : z ≠ u) (hzv : z ≠ v) :
    ∃ y1 y2 : V, T.Adj z y1 ∧ T.Adj z y2 ∧ y1 ≠ y2 ∧
      y1 ∈ p.1.support ∧ y2 ∈ p.1.support := by
  obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hz
  have hsup := Walk.length_support p.1
  have hidx_le : idx ≤ p.1.length := by omega
  have hidx_eq : p.1.getVert idx = z := by
    rw [Walk.getVert_eq_support_getElem]
    all_goals first | exact hget | exact hidx_le
  have hidx_pos : 0 < idx := by
    by_contra h0
    have : idx = 0 := by omega
    subst this
    rw [Walk.getVert_zero] at hidx_eq
    exact hzu hidx_eq.symm
  have hidx_lt_len : idx < p.1.length := by
    by_contra hge
    have : idx = p.1.length := by omega
    subst this
    rw [Walk.getVert_length] at hidx_eq
    exact hzv hidx_eq.symm
  let y1 := p.1.getVert (idx - 1)
  let y2 := p.1.getVert (idx + 1)
  have hy1 : T.Adj z y1 := by
    rw [← hidx_eq]
    have := p.1.adj_getVert_succ (by omega : idx - 1 < p.1.length)
    have heq1 : idx - 1 + 1 = idx := by omega
    rw [heq1] at this
    exact this.symm
  have hy2 : T.Adj z y2 := by
    rw [← hidx_eq]
    exact p.1.adj_getVert_succ hidx_lt_len
  have h12 : y1 ≠ y2 := fun h => by
    have := isPath_getVert_inj p.2 (by omega) (by omega) h
    omega
  exact ⟨y1, y2, hy1, hy2, h12, Walk.getVert_mem_support _ _, Walk.getVert_mem_support _ _⟩

private lemma deg_le_two_pathShape {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : SimpleGraph V} (ht : T.IsTree) (hdeg : ∀ v : V, Nat.card (T.neighborSet v) ≤ 2) :
    PathShape T := by
  classical
  have htree := ht
  rw [isTree_iff] at htree
  obtain ⟨hconn, hacyc⟩ := htree
  let LSet : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    fun k => ∃ u w : V, ∃ p : T.Path u w, p.1.length = k
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h0_mem : 0 ∈ LSet := by
    simp only [LSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, v₀, v₀, ⟨Walk.nil, by simp⟩, rfl⟩
  have hne : LSet.Nonempty := ⟨0, h0_mem⟩
  let L := LSet.max' hne
  have hL_mem : L ∈ LSet := Finset.max'_mem LSet hne
  simp only [LSet, Finset.mem_filter, Finset.mem_range] at hL_mem
  obtain ⟨_, u, w, p, hpL⟩ := hL_mem
  have hmax : ∀ {a b : V} (q : T.Path a b), q.1.length ≤ L := by
    intro a b q
    have hq_bound : q.1.length < Fintype.card V := by
      have h1 := q.2.support_nodup.length_le_card
      have h2 : q.1.support.length = q.1.length + 1 := Walk.length_support q.1
      omega
    exact Finset.le_max' LSet q.1.length (by
      simp only [LSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, a, b, q, rfl⟩)
  have hcover : ∀ z : V, z ∈ p.1.support := by
    intro z
    by_contra hz
    obtain ⟨q⟩ := hconn z u
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      exists_adj_across {x | x ∈ p.1.support} q hz (Walk.start_mem_support p.1)
    change x ∉ p.1.support at hx
    change y ∈ p.1.support at hy
    by_cases hyu : y = u
    · subst hyu
      let p' : T.Path x w := ⟨Walk.cons hxy p.1, p.2.cons hx⟩
      have := hmax p'
      simp [p', hpL] at this
    · by_cases hyw : y = w
      · subst hyw
        let p' : T.Path u x := ⟨p.1.concat hxy.symm, p.2.concat hx hxy.symm⟩
        have := hmax p'
        simp [p', hpL] at this
      · obtain ⟨y1, y2, hy1, hy2, h12, hy1_mem, hy2_mem⟩ :=
          path_interior_neighbors_ge_two p hy hyu hyw
        let tri : Fin 3 → T.neighborSet y :=
          ![⟨y1, hy1⟩, ⟨y2, hy2⟩, ⟨x, hxy.symm⟩]
        have htri : Function.Injective tri := by
          intro a b hab
          have hab' := congrArg Subtype.val hab
          fin_cases a <;> fin_cases b <;> simp [tri] at hab' ⊢
          all_goals
            first
            | exact absurd hab' h12
            | exact absurd hab'.symm h12
            | (rw [hab'] at hy1_mem; exact hx hy1_mem)
            | (rw [← hab'] at hy1_mem; exact hx hy1_mem)
            | (rw [hab'] at hy2_mem; exact hx hy2_mem)
            | (rw [← hab'] at hy2_mem; exact hx hy2_mem)
        have h3 := Nat.card_le_card_of_injective tri htri
        rw [Nat.card_fin] at h3
        have := hdeg y
        omega
  have hsup_len : p.1.support.length = Fintype.card V := by
    have hsub : Finset.univ ⊆ p.1.support.toFinset := fun z _ => List.mem_toFinset.mpr (hcover z)
    have hcard : Fintype.card V ≤ p.1.support.toFinset.card := by
      simpa using Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup p.2.support_nodup] at hcard
    have hle := p.2.support_nodup.length_le_card
    omega
  have hplen : p.1.length + 1 = Fintype.card V := by
    have := Walk.length_support p.1
    omega
  let fn : Fin (Fintype.card V) → V := fun i => p.1.getVert i.val
  have hfn_inj : Function.Injective fn := fun i j hij =>
    Fin.ext (isPath_getVert_inj p.2 (by omega) (by omega) hij)
  have hfn_bij : Function.Bijective fn :=
    (Fintype.bijective_iff_injective_and_card fn).mpr ⟨hfn_inj, by simp⟩
  let eqv := Equiv.ofBijective fn hfn_bij
  refine ⟨Fintype.card V, ⟨⟨eqv, ?_⟩⟩⟩
  intro i j
  rw [pathGraph_adj]
  constructor
  · intro hadj
    change T.Adj (p.1.getVert i.val) (p.1.getVert j.val) at hadj
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · by_cases h1 : i.val + 1 = j.val
      · exact Or.inl h1
      · exact absurd hadj (tree_path_not_adj_of_ge_two hacyc p.1 p.2 (i := i.val) (j := j.val) (by omega) (by omega))
    · rw [hij] at hadj
      exact False.elim (hadj.ne rfl)
    · by_cases h1 : j.val + 1 = i.val
      · exact Or.inr h1
      · exact absurd hadj.symm (tree_path_not_adj_of_ge_two hacyc p.1 p.2 (i := j.val) (j := i.val) (by omega) (by omega))
  · rintro (h | h)
    · change T.Adj (p.1.getVert i.val) (p.1.getVert j.val)
      rw [← h]
      exact p.1.adj_getVert_succ (by omega)
    · change T.Adj (p.1.getVert i.val) (p.1.getVert j.val)
      rw [← h]
      exact (p.1.adj_getVert_succ (by omega)).symm

private lemma pathShape_iff_deg_le_two {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {T : SimpleGraph V} (ht : T.IsTree) :
    PathShape T ↔ ∀ v : V, Nat.card (T.neighborSet v) ≤ 2 :=
  ⟨pathShape_deg_le_two, deg_le_two_pathShape ht⟩

/-! ### Part 6 & 7: Leaf pruning, spiders, caterpillars, and lobsters -/

private noncomputable def pruneTree {V : Type*} (T : SimpleGraph V) :
    SimpleGraph {v : V // Nat.card (T.neighborSet v) ≠ 1} :=
  T.induce {v | Nat.card (T.neighborSet v) ≠ 1}

private noncomputable def complDeleteCodegreeOneIso {V : Type*} (G : SimpleGraph V) :
    (deleteCodegreeOne G)ᶜ ≃g pruneTree Gᶜ where
  toFun x := ⟨x.1, by simpa [codegree] using x.2⟩
  invFun x := ⟨x.1, by simpa [codegree] using x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro ⟨u, hu⟩ ⟨v, hv⟩
    change Gᶜ.Adj u v ↔ (deleteCodegreeOne G)ᶜ.Adj ⟨u, hu⟩ ⟨v, hv⟩
    constructor
    · intro h
      have ⟨hne, hnG⟩ := (compl_adj _ _ _).mp h
      exact (compl_adj _ _ _).mpr ⟨fun heq => hne (congrArg Subtype.val heq), hnG⟩
    · intro h
      have ⟨hne, hnG⟩ := (compl_adj _ _ _).mp h
      exact (compl_adj _ _ _).mpr ⟨fun heq => hne (Subtype.ext heq), hnG⟩

private noncomputable def pruneCongr {V W : Type*} {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    (e : T₁ ≃g T₂) : pruneTree T₁ ≃g pruneTree T₂ := by
  have hdeg : ∀ v : V, Nat.card (T₁.neighborSet v) = Nat.card (T₂.neighborSet (e v)) := by
    intro v
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨x, hx⟩ => ⟨e x, e.map_rel_iff.mpr hx⟩
        invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by simpa using e.symm.map_rel_iff.mpr hy⟩
        left_inv := fun ⟨x, _⟩ => by simp
        right_inv := fun ⟨y, _⟩ => by simp }
  refine
    { toFun := fun ⟨v, hv⟩ => ⟨e v, by rw [← hdeg v]; exact hv⟩
      invFun := fun ⟨w, hw⟩ => ⟨e.symm w, by rw [hdeg, e.apply_symm_apply]; exact hw⟩
      left_inv := fun ⟨v, _⟩ => by simp
      right_inv := fun ⟨w, _⟩ => by simp
      map_rel_iff' := by
        intro ⟨u, _⟩ ⟨v, _⟩
        exact e.map_rel_iff }

private lemma pathShape_of_isEmpty {V : Type*} [IsEmpty V] (T : SimpleGraph V) : PathShape T := by
  refine ⟨0, ⟨⟨Equiv.equivOfIsEmpty (Fin 0) V, ?_⟩⟩⟩
  intro i; exact Fin.elim0 i

private lemma induce_isAcyclic {V : Type*} {T : SimpleGraph V} (hacyc : T.IsAcyclic)
    (S : Set V) : (T.induce S).IsAcyclic := by
  intro v c hc
  exact hacyc (c.map (Embedding.induce S).toHom) (hc.map Subtype.coe_injective)

private lemma pruneTree_isTree {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (ht : T.IsTree) [Nonempty {v : V // Nat.card (T.neighborSet v) ≠ 1}] :
    (pruneTree T).IsTree := by
  have htree := ht
  rw [isTree_iff] at htree
  obtain ⟨hconn, hacyc⟩ := htree
  rw [isTree_iff]
  refine ⟨?_, induce_isAcyclic hacyc _⟩
  rw [connected_iff_exists_forall_reachable]
  obtain ⟨u⟩ := ‹Nonempty {v : V // Nat.card (T.neighborSet v) ≠ 1}›
  refine ⟨u, fun v => ?_⟩
  obtain ⟨w⟩ := hconn u.1 v.1
  let p : T.Path u.1 v.1 := w.toPath
  have hmemS : ∀ z ∈ p.1.support, Nat.card (T.neighborSet z) ≠ 1 := by
    intro z hz
    by_cases hzu : z = u.1
    · exact hzu ▸ u.2
    · by_cases hzv : z = v.1
      · exact hzv ▸ v.2
      · obtain ⟨y1, y2, hy1, hy2, h12, _, _⟩ :=
          path_interior_neighbors_ge_two p hz hzu hzv
        let pair : Fin 2 → T.neighborSet z := ![⟨y1, hy1⟩, ⟨y2, hy2⟩]
        have hpair : Function.Injective pair := by
          intro a b hab
          have hab' := congrArg Subtype.val hab
          fin_cases a <;> fin_cases b <;> simp [pair] at hab' ⊢
          · exact absurd hab' h12
          · exact absurd hab'.symm h12
        have h2 := Nat.card_le_card_of_injective pair hpair
        rw [Nat.card_fin] at h2
        omega
  have lift : ∀ {a b : V} (q : T.Walk a b) (ha : Nat.card (T.neighborSet a) ≠ 1)
      (hb : Nat.card (T.neighborSet b) ≠ 1) (hq : ∀ z ∈ q.support, Nat.card (T.neighborSet z) ≠ 1),
      (pruneTree T).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q
    induction q with
    | nil => intro ha hb _; exact Reachable.refl _
    | @cons x y z hxy rest ih =>
      intro hx hz hsupp
      have hy : Nat.card (T.neighborSet y) ≠ 1 := hsupp y (by simp)
      have hadj : (pruneTree T).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
      exact hadj.reachable.trans (ih hy hz (fun t ht => hsupp t (by simp [ht])))
  exact lift p.1 u.2 v.2 hmemS

private lemma compl_embedding_equiv {V W : Type*} (H : SimpleGraph V) (G : SimpleGraph W) :
    Nonempty (Hᶜ ↪g G) ↔ Nonempty (H ↪g Gᶜ) := by
  constructor <;> rintro ⟨f⟩
  · refine ⟨⟨⟨f.toFun, f.injective⟩, ?_⟩⟩
    intro a b
    have hmap := f.map_rel_iff (a := a) (b := b)
    constructor
    · intro hGc
      have ⟨hne, hnG⟩ := (compl_adj _ _ _).mp hGc
      by_contra hnH
      have hc : Hᶜ.Adj a b := (compl_adj _ _ _).mpr ⟨fun h => hne (congrArg f h), hnH⟩
      exact hnG (hmap.mpr hc)
    · intro hab
      refine (compl_adj _ _ _).mpr ⟨f.injective.ne hab.ne, fun hG => ?_⟩
      have hc := hmap.mp hG
      exact ((compl_adj _ _ _).mp hc).2 hab
  · refine ⟨⟨⟨f.toFun, f.injective⟩, ?_⟩⟩
    intro a b
    have hmap := f.map_rel_iff (a := a) (b := b)
    constructor
    · intro hG
      refine (compl_adj _ _ _).mpr ⟨fun h => hG.ne (congrArg f h), fun hH => ?_⟩
      have hGc := hmap.mpr hH
      exact ((compl_adj _ _ _).mp hGc).2 hG
    · intro hc
      have ⟨hne, hnH⟩ := (compl_adj _ _ _).mp hc
      by_contra hnG
      have hGc : Gᶜ.Adj (f a) (f b) := (compl_adj _ _ _).mpr ⟨f.injective.ne hne, hnG⟩
      exact hnH (hmap.mp hGc)

private lemma not_mem_edges_of_isPath_length_ge_two {V : Type*} {T : SimpleGraph V}
    {x y : V} {r : T.Walk x y} (hr : r.IsPath) (hlen : 2 ≤ r.length) :
    s(x, y) ∉ r.edges := by
  cases r with
  | nil => simp at hlen
  | @cons _ w _ hxw r1 =>
    cases r1 with
    | nil => simp at hlen
    | @cons _ w2 _ hww2 r2 =>
      intro hmem
      simp only [Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hmem_tail
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hwy⟩ | ⟨hxw', _⟩
        · have hy_mem : y ∈ r2.support := Walk.end_mem_support r2
          have hw_not : w ∉ r2.support := (List.nodup_cons.mp hr.of_cons.support_nodup).1
          rw [← hwy] at hw_not
          exact hw_not hy_mem
        · exact hxw.ne hxw'
      · have aux : ∀ {u v : V} (q : T.Walk u v), s(x, y) ∈ q.edges → x ∈ q.support := by
          intro u v q hq
          induction q with
          | nil => simp at hq
          | @cons a b c hab q' ih =>
            simp only [Walk.edges_cons, List.mem_cons] at hq
            rcases hq with heq | hq'
            · have hmem_sym : x ∈ s(a, b) := heq ▸ Sym2.mem_mk_left x y
              rw [Sym2.mem_iff] at hmem_sym
              rcases hmem_sym with rfl | rfl
              · simp
              · exact List.mem_cons_of_mem _ (Walk.start_mem_support q')
            · exact List.mem_cons_of_mem _ (ih hq')
        exact (List.nodup_cons.mp hr.support_nodup).1
          (aux (Walk.cons hww2 r2) (by simpa only [Walk.edges_cons, List.mem_cons] using hmem_tail))

private lemma walk_map_isPath_of_locallyInjective {W V : Type*} [DecidableEq V]
    {H : SimpleGraph W} {T : SimpleGraph V} (hacyc : T.IsAcyclic) (f : H →g T)
    (hloc : ∀ a x y : W, H.Adj a x → H.Adj a y → x ≠ y → f x ≠ f y)
    {a b : W} (p : H.Path a b) : (p.1.map f).IsPath := by
  have hlen : ∀ (n : ℕ) {u v : W} (q : H.Path u v), q.1.length ≤ n → (q.1.map f).IsPath := by
    intro n
    induction n with
    | zero =>
      intro u v q hq0
      rcases q with ⟨w, hw⟩
      cases w with
      | nil => simp
      | cons _ _ => simp at hq0
    | succ n ih =>
      intro u v q hqn
      rcases q with ⟨w, hw⟩
      cases w with
      | nil => simp
      | @cons _ b' _ hub rest =>
        have hrest_path : (rest.map f).IsPath :=
          ih ⟨rest, hw.of_cons⟩ (by simp at hqn; omega)
        simp only [Walk.map_cons]
        refine hrest_path.cons ?_
        intro hmem
        let r : T.Walk (f b') (f u) := (rest.map f).takeUntil (f u) hmem
        have hr_path : r.IsPath := hrest_path.takeUntil hmem
        have hr_ge2 : 2 ≤ r.length := by
          by_contra hlt2
          have hle1 : r.length ≤ 1 := by omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hr0 | hr1
          · have heq := (Walk.eq_of_length_eq_zero hr0).symm
            exact (f.map_adj hub).ne heq
          · cases hrl : rest with
            | nil =>
              rw [hrl] at hmem
              simp at hmem
              exact (f.map_adj hub).ne hmem
            | @cons _ b'' _ hb' rest' =>
              have hne_ub : f b' ≠ f u := (f.map_adj hub).ne.symm
              have hmem' : f u ∈ (rest'.map f).support := by
                rw [hrl, Walk.map_cons, Walk.support_cons] at hmem
                exact (List.mem_cons.mp hmem).resolve_left hne_ub.symm
              have hrt : r = Walk.cons (f.map_adj hb') ((rest'.map f).takeUntil (f u) hmem') := by
                simp only [r, hrl, Walk.map_cons]
                rw [Walk.takeUntil_cons hmem' hne_ub]
              have hlen0 : ((rest'.map f).takeUntil (f u) hmem').length = 0 := by
                have := congrArg Walk.length hrt
                simp only [Walk.length_cons] at this
                omega
              have heq_u : f b'' = f u := Walk.eq_of_length_eq_zero hlen0
              have hne_ub'' : u ≠ b'' := fun heq => by
                have hnot : u ∉ rest.support := (List.nodup_cons.mp hw.support_nodup).1
                rw [hrl, heq] at hnot
                exact hnot (by simp)
              exact hloc b' u b'' hub.symm hb' hne_ub'' heq_u.symm
        let c : T.Walk (f u) (f u) := Walk.cons (f.map_adj hub) r
        have hc : c.IsCycle := by
          rw [Walk.isCycle_def]
          refine ⟨⟨?_⟩, by simp [c], ?_⟩
          · rw [Walk.edges_cons, List.nodup_cons]
            refine ⟨?_, hr_path.edges_nodup⟩
            rw [Sym2.eq_swap]
            exact not_mem_edges_of_isPath_length_ge_two hr_path hr_ge2
          · simpa [c] using hr_path.support_nodup
        exact hacyc c hc
  exact hlen p.1.length p le_rfl

private lemma walk_ends_ne_of_isPath_pos {V : Type*} {T : SimpleGraph V} :
    ∀ {x y : V} (w : T.Walk x y), w.IsPath → 0 < w.length → x ≠ y
  | x, _, .nil, _, hpos => by simp at hpos
  | x, _, .cons _ rest, hw, _ => fun heq => by
    have hnot : x ∉ rest.support := (List.nodup_cons.mp hw.support_nodup).1
    have hmem : x ∈ rest.support := heq ▸ Walk.end_mem_support rest
    exact hnot hmem

private noncomputable def locallyInjective_hom_to_embedding {W V : Type*}
    [DecidableEq W] [DecidableEq V] {H : SimpleGraph W} {T : SimpleGraph V}
    (hH : H.Connected) (ht : T.IsTree) (f : H →g T)
    (hloc : ∀ a x y : W, H.Adj a x → H.Adj a y → x ≠ y → f x ≠ f y) :
    H ↪g T := by
  have htree := ht
  rw [isTree_iff] at htree
  obtain ⟨_, hacyc⟩ := htree
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    obtain ⟨w⟩ := hH a b
    let p : H.Path a b := w.toPath
    have hp_path : (p.1.map f).IsPath := walk_map_isPath_of_locallyInjective hacyc f hloc p
    have hpos : 0 < (p.1.map f).length := by
      rw [Walk.length_map]
      by_contra h0
      have h0' : p.1.length = 0 := by omega
      exact hne (Walk.eq_of_length_eq_zero h0')
    exact walk_ends_ne_of_isPath_pos (p.1.map f) hp_path hpos hab
  refine ⟨⟨f, hinj⟩, ?_⟩
  intro a b
  constructor
  · intro hadjT
    have hab : a ≠ b := fun heq => hadjT.ne (congrArg f heq)
    obtain ⟨w⟩ := hH a b
    let p : H.Path a b := w.toPath
    have hp_path : (p.1.map f).IsPath := walk_map_isPath_of_locallyInjective hacyc f hloc p
    have hadj_path : (Walk.cons hadjT Walk.nil : T.Walk (f a) (f b)).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp only [Walk.support_nil, List.mem_singleton]; exact hadjT.ne)
    have heq := tree_path_unique hacyc ⟨p.1.map f, hp_path⟩ ⟨Walk.cons hadjT Walk.nil, hadj_path⟩
    have hlen := congrArg (fun x : T.Path (f a) (f b) => x.1.length) heq
    simp only [Walk.length_map, Walk.length_cons, Walk.length_nil, zero_add] at hlen
    cases hpl : p.1 with
    | nil => rw [hpl] at hlen; simp at hlen
    | @cons _ y _ hay rest =>
      rw [hpl] at hlen
      simp only [Walk.length_cons] at hlen
      have hrest0 : rest.length = 0 := by omega
      have hyb : y = b := Walk.eq_of_length_eq_zero hrest0
      subst hyb
      exact hay
  · exact fun hab => f.map_adj hab

private lemma spider_connected (k : ℕ) : (spider k).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨none, fun x => ?_⟩
  rcases x with _ | ⟨i, j⟩
  · exact Reachable.refl _
  · have aux : ∀ m (hm : m < k), (spider k).Reachable none (some (i, ⟨m, hm⟩)) := by
      intro m
      induction m with
      | zero =>
        intro hm
        exact (by simp [spider, spiderAdj] : (spider k).Adj none (some (i, ⟨0, hm⟩))).reachable
      | succ m ih =>
        intro hm
        have hadj : (spider k).Adj (some (i, ⟨m, by omega⟩)) (some (i, ⟨m + 1, hm⟩)) := by
          simp [spider, spiderAdj]
        exact (ih (by omega)).trans hadj.reachable
    exact aux j.val j.isLt

private lemma exists_three_neighbors {V : Type*} [Fintype V] {T : SimpleGraph V} {v : V}
    (h3 : 3 ≤ Nat.card (T.neighborSet v)) :
    ∃ u : Fin 3 → V, Function.Injective u ∧ ∀ i, T.Adj v (u i) := by
  letI : Fintype (T.neighborSet v) := Fintype.ofFinite _
  have hcard : 3 ≤ Fintype.card (T.neighborSet v) := by simpa using h3
  let e := (Fintype.equivFin (T.neighborSet v)).symm
  refine ⟨fun i => (e ⟨i.val, by omega⟩).1, ?_, fun i => (e ⟨i.val, by omega⟩).2⟩
  intro i j hij
  have : (⟨i.val, by omega⟩ : Fin (Fintype.card (T.neighborSet v))) = ⟨j.val, by omega⟩ :=
    e.injective (Subtype.ext hij)
  exact Fin.ext (by simpa using congrArg Fin.val this)

private lemma exists_other_neighbor {V : Type*} [Fintype V] {T : SimpleGraph V} {v u : V}
    (huv : T.Adj v u) (hne1 : Nat.card (T.neighborSet u) ≠ 1) :
    ∃ w : V, T.Adj u w ∧ w ≠ v := by
  letI : Fintype (T.neighborSet u) := Fintype.ofFinite _
  have hpos : 0 < Fintype.card (T.neighborSet u) := Fintype.card_pos_iff.mpr ⟨⟨v, huv.symm⟩⟩
  have hcard1 : Fintype.card (T.neighborSet u) ≠ 1 := by simpa using hne1
  have hlt0 : 0 < Fintype.card (T.neighborSet u) := by omega
  have hlt1 : 1 < Fintype.card (T.neighborSet u) := by omega
  let e := (Fintype.equivFin (T.neighborSet u)).symm
  let x0 := e ⟨0, hlt0⟩
  let x1 := e ⟨1, hlt1⟩
  have hx01 : x0 ≠ x1 := fun h => by
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val (e.injective h)
    omega
  by_cases hx0 : x0.1 = v
  · exact ⟨x1.1, x1.2, fun h => hx01 (Subtype.ext (hx0.trans h.symm))⟩
  · exact ⟨x0.1, x0.2, hx0⟩

private lemma pruneTree_spider2_iff {n : ℕ} (G : SimpleGraph (Fin n)) (ht : Gᶜ.IsTree) :
    PathShape (deleteCodegreeOne G)ᶜ ↔ ¬ Nonempty ((spider 2)ᶜ ↪g G) := by
  rw [pathShape_congr (complDeleteCodegreeOneIso G), compl_embedding_equiv]
  by_cases hemp : IsEmpty {v : Fin n // Nat.card (Gᶜ.neighborSet v) ≠ 1}
  · have hps : PathShape (pruneTree Gᶜ) := pathShape_of_isEmpty _
    refine ⟨fun _ ⟨f⟩ => ?_, fun _ => hps⟩
    have hv : Nat.card (Gᶜ.neighborSet (f none)) ≠ 1 := by
      let tri : Fin 3 → Gᶜ.neighborSet (f none) := fun i =>
        ⟨f (some (i, 0)), f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩
      have htri : Function.Injective tri := fun i j hij => by
        have := f.injective (congrArg Subtype.val hij)
        simpa using this
      have h3 := Nat.card_le_card_of_injective tri htri
      rw [Nat.card_fin] at h3
      omega
    exact hemp.false ⟨f none, hv⟩
  · rw [not_isEmpty_iff] at hemp
    haveI : Nonempty {v : Fin n // Nat.card (Gᶜ.neighborSet v) ≠ 1} := hemp
    have ht' : (pruneTree Gᶜ).IsTree := pruneTree_isTree ht
    rw [pathShape_iff_deg_le_two ht']
    constructor
    · intro hdeg ⟨f⟩
      have hu_mem : ∀ i : Fin 3, Nat.card (Gᶜ.neighborSet (f (some (i, 0)))) ≠ 1 := by
        intro i
        let pair : Fin 2 → Gᶜ.neighborSet (f (some (i, 0))) :=
          ![⟨f none, f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩,
            ⟨f (some (i, 1)), f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩]
        have hpair : Function.Injective pair := fun a b hab => by
          have hab' := congrArg Subtype.val hab
          fin_cases a <;> fin_cases b <;> simp [pair] at hab' ⊢
          all_goals exact absurd (f.injective hab') (fun h => by simp at h; exact absurd h (by decide))
        have h2 := Nat.card_le_card_of_injective pair hpair
        rw [Nat.card_fin] at h2
        omega
      have hv_mem : Nat.card (Gᶜ.neighborSet (f none)) ≠ 1 := by
        let tri : Fin 3 → Gᶜ.neighborSet (f none) := fun i =>
          ⟨f (some (i, 0)), f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩
        have htri : Function.Injective tri := fun i j hij => by
          have := f.injective (congrArg Subtype.val hij)
          simpa using this
        have h3 := Nat.card_le_card_of_injective tri htri
        rw [Nat.card_fin] at h3
        omega
      let v : {v : Fin n // Nat.card (Gᶜ.neighborSet v) ≠ 1} := ⟨f none, hv_mem⟩
      let tri' : Fin 3 → (pruneTree Gᶜ).neighborSet v := fun i =>
        ⟨⟨f (some (i, 0)), hu_mem i⟩, f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩
      have htri' : Function.Injective tri' := fun i j hij => by
        have := f.injective (congrArg (fun x => x.1.1) hij)
        simpa using this
      have h3 := Nat.card_le_card_of_injective tri' htri'
      rw [Nat.card_fin] at h3
      have := hdeg v
      omega
    · intro hnot
      by_contra hdeg
      push Not at hdeg
      obtain ⟨v, hv⟩ := hdeg
      obtain ⟨u, hu_inj, hu_adj⟩ := exists_three_neighbors (T := pruneTree Gᶜ) (v := v) (by omega)
      choose w hw_adj hw_ne using
        fun i : Fin 3 => exists_other_neighbor (T := Gᶜ) (hu_adj i) (u i).2
      let f_fn : Option (Fin 3 × Fin 2) → Fin n
        | none => v.1
        | some (i, j) => if j.val = 0 then (u i).1 else w i
      let f_hom : spider 2 →g Gᶜ :=
        { toFun := f_fn
          map_rel' := by
            rintro (_ | ⟨i, j⟩) (_ | ⟨i', j'⟩) hadj
            · simp [spider, spiderAdj] at hadj
            · simp [spider, spiderAdj] at hadj
              fin_cases j' <;> simp at hadj ⊢
              exact hu_adj i'
            · simp [spider, spiderAdj] at hadj
              fin_cases j <;> simp at hadj ⊢
              exact (hu_adj i).symm
            · simp [spider, spiderAdj] at hadj
              rcases hadj with ⟨rfl, h1⟩
              fin_cases j <;> fin_cases j' <;> simp at h1 ⊢
              · exact hw_adj i
              · exact (hw_adj i).symm }
      have hloc : ∀ a x y : Option (Fin 3 × Fin 2),
          (spider 2).Adj a x → (spider 2).Adj a y → x ≠ y → f_hom x ≠ f_hom y := by
        rintro (_ | ⟨i, j⟩) (_ | ⟨i1, j1⟩) (_ | ⟨i2, j2⟩) h1 h2 hne
        · simp [spider, spiderAdj] at h1
        · simp [spider, spiderAdj] at h1
        · simp [spider, spiderAdj] at h2
        · simp [spider, spiderAdj] at h1 h2
          fin_cases j1 <;> fin_cases j2 <;> simp at h1 h2 ⊢
          intro heq
          have : i1 = i2 := hu_inj (Subtype.ext heq)
          subst this
          exact hne rfl
        · exact absurd rfl hne
        · simp [spider, spiderAdj] at h1 h2
          rcases h2 with ⟨rfl, h2'⟩
          fin_cases j <;> fin_cases j2 <;> simp at h1 h2' ⊢
          intro heq; dsimp [f_hom, f_fn] at heq
          exact (hw_ne i) heq.symm
        · simp [spider, spiderAdj] at h1 h2
          rcases h1 with ⟨rfl, h1'⟩
          fin_cases j <;> fin_cases j1 <;> simp at h1' h2 ⊢
          intro heq; dsimp [f_hom, f_fn] at heq
          exact (hw_ne i) heq
        · simp [spider, spiderAdj] at h1 h2
          rcases h1 with ⟨rfl, h1'⟩; rcases h2 with ⟨rfl, h2'⟩
          fin_cases j <;> fin_cases j1 <;> fin_cases j2 <;> simp at h1' h2' ⊢
          all_goals exact hne rfl
      exact hnot ⟨locallyInjective_hom_to_embedding (spider_connected 2) ht f_hom hloc⟩

private lemma pruneTree_spider3_iff {n : ℕ} (G : SimpleGraph (Fin n)) (ht : Gᶜ.IsTree) :
    PathShape (deleteCodegreeOne (deleteCodegreeOne G))ᶜ ↔ ¬ Nonempty ((spider 3)ᶜ ↪g G) := by
  have hiso : (deleteCodegreeOne (deleteCodegreeOne G))ᶜ ≃g pruneTree (pruneTree Gᶜ) :=
    (complDeleteCodegreeOneIso (deleteCodegreeOne G)).trans (pruneCongr (complDeleteCodegreeOneIso G))
  rw [pathShape_congr hiso, compl_embedding_equiv]
  by_cases hemp1 : IsEmpty {v : Fin n // Nat.card (Gᶜ.neighborSet v) ≠ 1}
  · have hps : PathShape (pruneTree (pruneTree Gᶜ)) := pathShape_of_isEmpty _
    refine ⟨fun _ ⟨f⟩ => ?_, fun _ => hps⟩
    have hv : Nat.card (Gᶜ.neighborSet (f none)) ≠ 1 := by
      let tri : Fin 3 → Gᶜ.neighborSet (f none) := fun i =>
        ⟨f (some (i, 0)), f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩
      have htri : Function.Injective tri := fun i j hij => by
        have := f.injective (congrArg Subtype.val hij)
        simpa using this
      have h3 := Nat.card_le_card_of_injective tri htri
      rw [Nat.card_fin] at h3
      omega
    exact hemp1.false ⟨f none, hv⟩
  · rw [not_isEmpty_iff] at hemp1
    haveI : Nonempty {v : Fin n // Nat.card (Gᶜ.neighborSet v) ≠ 1} := hemp1
    have ht1 : (pruneTree Gᶜ).IsTree := pruneTree_isTree ht
    by_cases hemp2 : IsEmpty {v : {v : Fin n // Nat.card (Gᶜ.neighborSet v) ≠ 1} //
        Nat.card ((pruneTree Gᶜ).neighborSet v) ≠ 1}
    · have hps : PathShape (pruneTree (pruneTree Gᶜ)) := pathShape_of_isEmpty _
      refine ⟨fun _ ⟨f⟩ => ?_, fun _ => hps⟩
      have hu_mem : ∀ i : Fin 3, Nat.card (Gᶜ.neighborSet (f (some (i, 0)))) ≠ 1 := by
        intro i
        let pair : Fin 2 → Gᶜ.neighborSet (f (some (i, 0))) :=
          ![⟨f none, f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩,
            ⟨f (some (i, 1)), f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩]
        have hpair : Function.Injective pair := fun a b hab => by
          have hab' := congrArg Subtype.val hab
          fin_cases a <;> fin_cases b <;> simp [pair] at hab' ⊢
          all_goals exact absurd (f.injective hab') (fun h => by simp at h; exact absurd h (by decide))
        have h2 := Nat.card_le_card_of_injective pair hpair
        rw [Nat.card_fin] at h2
        omega
      have hv_mem : Nat.card (Gᶜ.neighborSet (f none)) ≠ 1 := by
        let tri : Fin 3 → Gᶜ.neighborSet (f none) := fun i =>
          ⟨f (some (i, 0)), f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩
        have htri : Function.Injective tri := fun i j hij => by
          have := f.injective (congrArg Subtype.val hij)
          simpa using this
        have h3 := Nat.card_le_card_of_injective tri htri
        rw [Nat.card_fin] at h3
        omega
      let v1 : {v : Fin n // Nat.card (Gᶜ.neighborSet v) ≠ 1} := ⟨f none, hv_mem⟩
      have hv2 : Nat.card ((pruneTree Gᶜ).neighborSet v1) ≠ 1 := by
        let tri' : Fin 3 → (pruneTree Gᶜ).neighborSet v1 := fun i =>
          ⟨⟨f (some (i, 0)), hu_mem i⟩, f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩
        have htri' : Function.Injective tri' := fun i j hij => by
          have := f.injective (congrArg (fun x => x.1.1) hij)
          simpa using this
        have h3 := Nat.card_le_card_of_injective tri' htri'
        rw [Nat.card_fin] at h3
        omega
      exact hemp2.false ⟨v1, hv2⟩
    · rw [not_isEmpty_iff] at hemp2
      haveI : Nonempty {v : {v : Fin n // Nat.card (Gᶜ.neighborSet v) ≠ 1} //
          Nat.card ((pruneTree Gᶜ).neighborSet v) ≠ 1} := hemp2
      have ht2 : (pruneTree (pruneTree Gᶜ)).IsTree := pruneTree_isTree ht1
      rw [pathShape_iff_deg_le_two ht2]
      constructor
      · intro hdeg ⟨f⟩
        have hw_mem : ∀ i : Fin 3, Nat.card (Gᶜ.neighborSet (f (some (i, 1)))) ≠ 1 := by
          intro i
          let pair : Fin 2 → Gᶜ.neighborSet (f (some (i, 1))) :=
            ![⟨f (some (i, 0)), f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩,
              ⟨f (some (i, 2)), f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩]
          have hpair : Function.Injective pair := fun a b hab => by
            have hab' := congrArg Subtype.val hab
            fin_cases a <;> fin_cases b <;> simp [pair] at hab' ⊢
            all_goals exact absurd (f.injective hab') (fun h => by simp at h; exact absurd h (by decide))
          have h2 := Nat.card_le_card_of_injective pair hpair
          rw [Nat.card_fin] at h2
          omega
        have hu_mem1 : ∀ i : Fin 3, Nat.card (Gᶜ.neighborSet (f (some (i, 0)))) ≠ 1 := by
          intro i
          let pair : Fin 2 → Gᶜ.neighborSet (f (some (i, 0))) :=
            ![⟨f none, f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩,
              ⟨f (some (i, 1)), f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩]
          have hpair : Function.Injective pair := fun a b hab => by
            have hab' := congrArg Subtype.val hab
            fin_cases a <;> fin_cases b <;> simp [pair] at hab' ⊢
            all_goals exact absurd (f.injective hab') (fun h => by simp at h; exact absurd h (by decide))
          have h2 := Nat.card_le_card_of_injective pair hpair
          rw [Nat.card_fin] at h2
          omega
        have hv_mem1 : Nat.card (Gᶜ.neighborSet (f none)) ≠ 1 := by
          let tri : Fin 3 → Gᶜ.neighborSet (f none) := fun i =>
            ⟨f (some (i, 0)), f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩
          have htri : Function.Injective tri := fun i j hij => by
            have := f.injective (congrArg Subtype.val hij)
            simpa using this
          have h3 := Nat.card_le_card_of_injective tri htri
          rw [Nat.card_fin] at h3
          omega
        let v1 : {v : Fin n // Nat.card (Gᶜ.neighborSet v) ≠ 1} := ⟨f none, hv_mem1⟩
        let u1 : Fin 3 → {v : Fin n // Nat.card (Gᶜ.neighborSet v) ≠ 1} := fun i =>
          ⟨f (some (i, 0)), hu_mem1 i⟩
        let w1 : Fin 3 → {v : Fin n // Nat.card (Gᶜ.neighborSet v) ≠ 1} := fun i =>
          ⟨f (some (i, 1)), hw_mem i⟩
        have hu_mem2 : ∀ i : Fin 3, Nat.card ((pruneTree Gᶜ).neighborSet (u1 i)) ≠ 1 := by
          intro i
          let pair : Fin 2 → (pruneTree Gᶜ).neighborSet (u1 i) :=
            ![⟨v1, f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩,
              ⟨w1 i, f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩]
          have hpair : Function.Injective pair := fun a b hab => by
            have hab' := congrArg (fun x => x.1.1) hab
            fin_cases a <;> fin_cases b <;> simp [pair, v1, w1] at hab' ⊢
            all_goals exact absurd (f.injective hab') (fun h => by simp at h; exact absurd h (by decide))
          have h2 := Nat.card_le_card_of_injective pair hpair
          rw [Nat.card_fin] at h2
          omega
        have hv_mem2 : Nat.card ((pruneTree Gᶜ).neighborSet v1) ≠ 1 := by
          let tri : Fin 3 → (pruneTree Gᶜ).neighborSet v1 := fun i =>
            ⟨u1 i, f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩
          have htri : Function.Injective tri := fun i j hij => by
            have := f.injective (congrArg (fun x => x.1.1) hij)
            simpa using this
          have h3 := Nat.card_le_card_of_injective tri htri
          rw [Nat.card_fin] at h3
          omega
        let v2 := (⟨v1, hv_mem2⟩ : {v // Nat.card ((pruneTree Gᶜ).neighborSet v) ≠ 1})
        let tri2 : Fin 3 → (pruneTree (pruneTree Gᶜ)).neighborSet v2 := fun i =>
          ⟨⟨u1 i, hu_mem2 i⟩, f.map_rel_iff.mpr (by simp [spider, spiderAdj])⟩
        have htri2 : Function.Injective tri2 := fun i j hij => by
          have := f.injective (congrArg (fun x => x.1.1.1) hij)
          simpa using this
        have h3 := Nat.card_le_card_of_injective tri2 htri2
        rw [Nat.card_fin] at h3
        have := hdeg v2
        omega
      · intro hnot
        by_contra hdeg
        push Not at hdeg
        obtain ⟨v, hv⟩ := hdeg
        obtain ⟨u, hu_inj, hu_adj⟩ :=
          exists_three_neighbors (T := pruneTree (pruneTree Gᶜ)) (v := v) (by omega)
        choose w hw_adj hw_ne using
          fun i : Fin 3 => exists_other_neighbor (T := pruneTree Gᶜ) (hu_adj i) (u i).2
        choose z hz_adj hz_ne using
          fun i : Fin 3 => exists_other_neighbor (T := Gᶜ) (hw_adj i) (w i).2
        let f_fn : Option (Fin 3 × Fin 3) → Fin n
          | none => v.1.1
          | some (i, j) =>
            if j.val = 0 then (u i).1.1 else if j.val = 1 then (w i).1 else z i
        let f_hom : spider 3 →g Gᶜ :=
          { toFun := f_fn
            map_rel' := by
              rintro (_ | ⟨i, j⟩) (_ | ⟨i', j'⟩) hadj
              · simp [spider, spiderAdj] at hadj
              · simp [spider, spiderAdj] at hadj
                fin_cases j' <;> simp at hadj ⊢
                exact hu_adj i'
              · simp [spider, spiderAdj] at hadj
                fin_cases j <;> simp at hadj ⊢
                exact (hu_adj i).symm
              · simp [spider, spiderAdj] at hadj
                rcases hadj with ⟨rfl, h1⟩
                fin_cases j <;> fin_cases j' <;> simp at h1 ⊢
                · exact hw_adj i
                · exact (hw_adj i).symm
                · exact hz_adj i
                · exact (hz_adj i).symm }
        have hloc : ∀ a x y : Option (Fin 3 × Fin 3),
            (spider 3).Adj a x → (spider 3).Adj a y → x ≠ y → f_hom x ≠ f_hom y := by
          rintro (_ | ⟨i, j⟩) (_ | ⟨i1, j1⟩) (_ | ⟨i2, j2⟩) h1 h2 hne
          · simp [spider, spiderAdj] at h1
          · simp [spider, spiderAdj] at h1
          · simp [spider, spiderAdj] at h2
          · simp [spider, spiderAdj] at h1 h2
            fin_cases j1 <;> fin_cases j2 <;> simp at h1 h2 ⊢
            intro heq
            have : i1 = i2 := hu_inj (Subtype.ext (Subtype.ext heq))
            subst this
            exact hne rfl
          · exact absurd rfl hne
          · simp [spider, spiderAdj] at h1 h2
            rcases h2 with ⟨rfl, h2'⟩
            fin_cases j <;> fin_cases j2 <;> simp at h1 h2' ⊢
            intro heq; dsimp [f_hom, f_fn] at heq
            exact (hw_ne i) (Subtype.ext heq.symm)
          · simp [spider, spiderAdj] at h1 h2
            rcases h1 with ⟨rfl, h1'⟩
            fin_cases j <;> fin_cases j1 <;> simp at h1' h2 ⊢
            intro heq; dsimp [f_hom, f_fn] at heq
            exact (hw_ne i) (Subtype.ext heq)
          · simp [spider, spiderAdj] at h1 h2
            rcases h1 with ⟨rfl, h1'⟩; rcases h2 with ⟨rfl, h2'⟩
            fin_cases j <;> fin_cases j1 <;> fin_cases j2 <;> simp at h1' h2' ⊢
            all_goals
              first
              | exact hne rfl
              | exact fun heq => by dsimp [f_hom, f_fn] at heq; exact (hz_ne i) heq.symm
              | exact fun heq => by dsimp [f_hom, f_fn] at heq; exact (hz_ne i) heq
        exact hnot ⟨locallyInjective_hom_to_embedding (spider_connected 3) ht f_hom hloc⟩

private lemma main_proof : type_of% @OMA.S_mo_415193.main := by
  refine ⟨fun n G hn => compl_isTree_iff_maximal G hn, fun n G ht => ?_⟩
  have htree := ht
  rw [isTree_iff] at htree
  obtain ⟨hconn, _⟩ := htree
  have : Nonempty (Fin n) := hconn.nonempty
  refine ⟨?_, chordal_iff_compl_diam_le_three G ht,
    fun hn => not_connected_iff_star G ht hn, ?_,
    pruneTree_spider2_iff G ht, pruneTree_spider3_iff G ht⟩
  · obtain ⟨c, hc⟩ := tree_bipartite ht
    exact ⟨c, fun u v huv hcol => by
      by_contra hnot
      exact hc u v ((compl_adj _ _ _).mpr ⟨huv, hnot⟩) hcol⟩
  · simpa [codegree] using pathShape_iff_deg_le_two ht

end OMA.S_mo_415193_proof

open OMA.S_mo_415193_proof in
theorem OMA.solution : type_of% @OMA.S_mo_415193.main := main_proof
