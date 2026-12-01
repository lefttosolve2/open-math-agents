import OMAStatements.S_mo_417254
import Mathlib

namespace OMA.P417254

open SimpleGraph OMA.S_mo_417254

variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma dist_getVert (hG : G.Connected) {u v : Fin n} (p : G.Walk u v) (i k : ℕ)
    (h : i + k ≤ p.length) : G.dist (p.getVert i) (p.getVert (i + k)) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 : G.dist (p.getVert (i + k)) (p.getVert (i + k + 1)) = 1 :=
      dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))
    have h3 := hG.dist_triangle (u := p.getVert i) (v := p.getVert (i + k))
      (w := p.getVert (i + k + 1))
    rw [← add_assoc]; omega

lemma cost_ge {S : Type*} {T : SimpleGraph S} (w : S → S → ℝ)
    (hw : ∀ a b, T.Adj a b → 1 ≤ w a b)
    {x y : S} (p : T.Walk x y) : (p.length : ℝ) ≤ realEdgeCost w p := by
  induction p with
  | nil => simp [realEdgeCost]
  | cons h p ih =>
    simp only [realEdgeCost, Walk.length_cons]; push_cast; linarith [hw _ _ h]

lemma edge_forced (hG : G.Connected) (c : Fin n) (r : ℕ)
    (T : SimpleGraph {x : Fin n // G.dist c x ≤ r}) (w : {x : Fin n // G.dist c x ≤ r} →
      {x : Fin n // G.dist c x ≤ r} → ℝ) (hT : T.IsTree)
    (hp : ∀ {x y} (p : T.Walk x y), p.IsPath → realEdgeCost w p = (G.dist x.1 y.1 : ℝ))
    (a b : {x : Fin n // G.dist c x ≤ r}) (hab : G.Adj a.1 b.1) : T.Adj a b ∧ w a b = 1 := by
  classical
  have hw1 : ∀ u v, T.Adj u v → 1 ≤ w u v := by
    intro u v huv
    have hpath : (Walk.cons huv Walk.nil).IsPath := by simp [huv.ne]
    have h1 := hp _ hpath
    simp only [realEdgeCost, add_zero] at h1
    have hne : u.1 ≠ v.1 := fun e => huv.ne (Subtype.ext e)
    have h2 : 1 ≤ G.dist u.1 v.1 := hG.pos_dist_of_ne hne
    rw [h1]; exact_mod_cast h2
  obtain ⟨q0⟩ := hT.1.preconnected a b
  have hq := (q0.toPath).2
  have hc := hp _ hq
  have hd : G.dist a.1 b.1 = 1 := dist_eq_one_iff_adj.mpr hab
  rw [hd] at hc
  have hl := cost_ge w hw1 (q0.toPath : T.Walk a b)
  have hne : a ≠ b := fun e => hab.ne (congrArg Subtype.val e)
  generalize (q0.toPath : T.Walk a b) = q at hc hl
  cases q with
  | nil => exact absurd rfl hne
  | cons h q' =>
    cases q' with
    | nil =>
      refine ⟨h, ?_⟩
      simpa [realEdgeCost] using hc
    | cons h2 q'' =>
      simp only [Walk.length_cons] at hl
      push_cast at hl
      rw [hc] at hl
      push_cast at hl
      have : (0 : ℝ) ≤ (q''.length : ℝ) := Nat.cast_nonneg _
      linarith

lemma lift_walk (c : Fin n) (r : ℕ)
    (T : SimpleGraph {x : Fin n // G.dist c x ≤ r}) (w : {x : Fin n // G.dist c x ≤ r} →
      {x : Fin n // G.dist c x ≤ r} → ℝ)
    (hE : ∀ a b : {x : Fin n // G.dist c x ≤ r}, G.Adj a.1 b.1 → T.Adj a b ∧ w a b = 1) :
    ∀ {x y : Fin n} (p : G.Walk x y) (hs : ∀ v ∈ p.support, G.dist c v ≤ r),
      ∃ q : T.Walk ⟨x, hs x p.start_mem_support⟩ ⟨y, hs y p.end_mem_support⟩,
        realEdgeCost w q = p.length ∧ q.support.map Subtype.val = p.support := by
  intro x y p
  induction p with
  | nil => intro hs; exact ⟨Walk.nil, by simp [realEdgeCost], by simp⟩
  | cons h p ih =>
    intro hs
    obtain ⟨q, hq1, hq2⟩ := ih (fun v hv => hs v (by simp [hv]))
    have hadj := hE ⟨_, hs _ (Walk.start_mem_support _)⟩ ⟨_, hs _ (by simp)⟩ h
    refine ⟨Walk.cons hadj.1 q, ?_, by simp [hq2]⟩
    simp only [realEdgeCost, hq1, hadj.2, Walk.length_cons]
    push_cast; ring

lemma only_if (hG : G.Connected) (r : ℕ)
    (hR : ∀ c : Fin n, RealWeightedTree (fun a b : {x : Fin n // G.dist c x ≤ r} =>
      G.dist a.val b.val)) (hna : ¬ G.IsAcyclic) : r ≤ G.girth / 4 := by
  classical
  by_contra hcon
  obtain ⟨v, C, hC, hgl⟩ := exists_girth_eq_length.mpr hna
  have h3 := hC.three_le_length
  have hq : C.tail.IsPath := hC.isPath_tail
  have hql : C.tail.length = C.length - 1 := C.length_tail
  have hadj : G.Adj v C.snd := C.adj_snd hC.not_nil
  generalize C.tail = q at hq hql
  set m := min (2 * r) (C.length - 1) with hm
  set c := q.getVert (m / 2) with hc
  obtain ⟨T, w, hT, -, hp⟩ := hR c
  have hE := edge_forced hG c r T w hT hp
  have hs : ∀ z ∈ (q.take m).support, G.dist c z ≤ r := by
    intro z hz
    obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    rw [Walk.take_getVert] at hi
    rw [Walk.take_length] at hil
    subst hi
    rw [hc]
    rcases le_total (m / 2) (min m i) with hle | hle
    · have := dist_getVert hG q (m / 2) (min m i - m / 2) (by omega)
      rw [Nat.add_sub_cancel' hle] at this
      omega
    · have := dist_getVert hG q (min m i) (m / 2 - min m i) (by omega)
      rw [Nat.add_sub_cancel' hle, SimpleGraph.dist_comm] at this
      omega
  obtain ⟨Q, hQ1, hQ2⟩ := lift_walk c r T w hE (q.take m) hs
  have hQp : Q.IsPath := by
    rw [Walk.isPath_def]
    apply List.Nodup.of_map Subtype.val
    rw [hQ2]
    exact (hq.take m).support_nodup
  have h1 := hp Q hQp
  rw [hQ1] at h1
  have h1' : (q.take m).length = G.dist C.snd (q.getVert m) := by exact_mod_cast h1
  rw [Walk.take_length] at h1'
  have h4 := dist_getVert hG q m (q.length - m) (by omega)
  rw [Nat.add_sub_cancel' (by omega), Walk.getVert_length] at h4
  have h5 : G.dist C.snd v = 1 := dist_eq_one_iff_adj.mpr hadj.symm
  have h6 := hG.dist_triangle (u := C.snd) (v := v) (w := q.getVert m)
  rw [SimpleGraph.dist_comm] at h4
  omega

lemma cyc {u v : Fin n} (h : G.Adj u v) (W : G.Walk v u) (hW : s(u, v) ∉ W.edges) :
    ∃ (a : Fin n) (C : G.Walk a a), C.IsCycle ∧ C.length ≤ W.length + 1 := by
  classical
  have hW' : (W.toDeleteEdge s(u, v) hW).bypass.IsPath := Walk.bypass_isPath _
  have hlen : (W.toDeleteEdge s(u, v) hW).bypass.length ≤ W.length := by
    calc (W.toDeleteEdge s(u, v) hW).bypass.length
        ≤ (W.toDeleteEdge s(u, v) hW).length := Walk.length_bypass_le_length _
      _ = W.length := by simp
  generalize (W.toDeleteEdge s(u, v) hW).bypass = W' at hW' hlen
  have hpath : (W'.mapLe (G.deleteEdges_le _)).IsPath := hW'.mapLe _
  have hedge : s(u, v) ∉ (W'.mapLe (G.deleteEdges_le _)).edges := by
    intro he
    have he' : s(u, v) ∈ W'.edges := by simpa using he
    have := W'.edges_subset_edgeSet he'
    simp at this
  exact ⟨u, Walk.cons h (W'.mapLe (G.deleteEdges_le _)),
    (Walk.cons_isCycle_iff _ h).mpr ⟨hpath, hedge⟩, by simp; omega⟩

lemma geo_lt {c u z : Fin n} (q : G.Walk c u) (hq : q.length = G.dist c u)
    (hz : z ∈ q.support) (hne : z ≠ u) : G.dist c z < G.dist c u := by
  classical
  have h1 := dist_le (q.takeUntil z hz)
  have h2 : 0 < (q.dropUntil z hz).length := by
    rcases Nat.eq_zero_or_pos (q.dropUntil z hz).length with h0 | h0
    · exact absurd (Walk.eq_of_length_eq_zero h0) hne
    · exact h0
  have h3 := congrArg Walk.length (q.take_spec hz)
  rw [Walk.length_append] at h3
  omega

lemma vstrict (hG : G.Connected) (c : Fin n) (r : ℕ)
    (H : ∀ (a : Fin n) (C : G.Walk a a), C.IsCycle → 4 * r ≤ C.length)
    (a x b : Fin n) (hax : G.Adj a x) (hab : G.Adj a b) (hxb : x ≠ b)
    (hx : G.dist c x ≤ G.dist c a) (hb : G.dist c b < G.dist c a) (ha : G.dist c a ≤ r) :
    False := by
  obtain ⟨q1, hq1⟩ := hG.exists_walk_length_eq_dist c x
  obtain ⟨q2, hq2⟩ := hG.exists_walk_length_eq_dist c b
  have hW : s(a, x) ∉ (q1.reverse.append (q2.append (Walk.cons hab.symm Walk.nil))).edges := by
    intro he
    rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at he
    rcases he with he | he | he
    · rw [Walk.edges_reverse, List.mem_reverse] at he
      have hs := q1.fst_mem_support_of_mem_edges he
      have := geo_lt q1 hq1 hs hax.ne
      omega
    · have hs := q2.fst_mem_support_of_mem_edges he
      have := geo_lt q2 hq2 hs hab.ne
      omega
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton, Sym2.eq, Sym2.rel_iff',
        Prod.mk.injEq, Prod.swap_prod_mk] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab.ne h1
      · exact hxb h2
  obtain ⟨a', C, hC, hCl⟩ := cyc hax _ hW
  have := H a' C hC
  simp only [Walk.length_append, Walk.length_reverse, Walk.length_cons, Walk.length_nil] at hCl
  omega

lemma no_horiz (hG : G.Connected) (c : Fin n) (r : ℕ)
    (H : ∀ (a : Fin n) (C : G.Walk a a), C.IsCycle → 4 * r ≤ C.length)
    (a x : Fin n) (hax : G.Adj a x)
    (hx : G.dist c x = G.dist c a) (ha : G.dist c a ≤ r) : False := by
  have hac : a ≠ c := by
    rintro rfl
    rw [SimpleGraph.dist_self] at hx
    exact hax.ne (hG.dist_eq_zero_iff.mp hx)
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist a c
  obtain ⟨b, hb, q', hqq⟩ := Walk.exists_eq_cons_of_ne hac q
  have h1 := dist_le q'
  have h2 : q.length = q'.length + 1 := by rw [hqq]; simp
  have h3 : G.dist c b < G.dist c a := by
    rw [SimpleGraph.dist_comm (u := c) (v := b), SimpleGraph.dist_comm (u := c) (v := a)]
    omega
  have hxb : x ≠ b := by
    rintro rfl
    omega
  exact vstrict hG c r H a x b hax hb hxb hx.le h3 ha

lemma vfull (hG : G.Connected) (c : Fin n) (r : ℕ)
    (H : ∀ (a : Fin n) (C : G.Walk a a), C.IsCycle → 4 * r ≤ C.length)
    (a x b : Fin n) (hax : G.Adj a x) (hab : G.Adj a b) (hxb : x ≠ b)
    (hx : G.dist c x ≤ G.dist c a) (hb : G.dist c b ≤ G.dist c a) (ha : G.dist c a ≤ r) :
    False := by
  rcases Nat.lt_or_ge (G.dist c b) (G.dist c a) with h | h
  · exact vstrict hG c r H a x b hax hab hxb hx h ha
  · exact no_horiz hG c r H a b hab (le_antisymm hb h) ha

lemma qlem (hG : G.Connected) (c : Fin n) (r : ℕ)
    (H : ∀ (a : Fin n) (C : G.Walk a a), C.IsCycle → 4 * r ≤ C.length) :
    ∀ {x y : Fin n} (p : G.Walk x y), p.IsPath → (∀ v ∈ p.support, G.dist c v ≤ r) →
      ∀ a, G.Adj a x → a ∉ p.support → G.dist c a < G.dist c x →
        p.length + G.dist c x ≤ G.dist c y := by
  intro x y p
  induction p with
  | nil => intro _ _ a _ _ _; simp
  | @cons x b y h p ih =>
    intro hp hs a hax hap hd
    rw [Walk.cons_isPath_iff] at hp
    have hab : a ≠ b := by
      rintro rfl
      exact hap (by simp)
    rcases Nat.lt_or_ge (G.dist c x) (G.dist c b) with hlt | hge
    · have := ih hp.1 (fun v hv => hs v (by simp [hv])) x h hp.2 hlt
      simp only [Walk.length_cons]
      omega
    · exact (vfull hG c r H x a b hax.symm h hab hd.le hge (hs x (by simp))).elim

lemma rlem (hG : G.Connected) (c : Fin n) (r : ℕ)
    (H : ∀ (a : Fin n) (C : G.Walk a a), C.IsCycle → 4 * r ≤ C.length) :
    ∀ {x y : Fin n} (p : G.Walk x y), p.IsPath → (∀ v ∈ p.support, G.dist c v ≤ r) →
        p.length ≤ G.dist c x + G.dist c y := by
  intro x y p
  induction p with
  | nil => intro _ _; simp
  | @cons x a y h p ih =>
    intro hp hs
    rw [Walk.cons_isPath_iff] at hp
    have hs' : ∀ v ∈ p.support, G.dist c v ≤ r := fun v hv => hs v (by simp [hv])
    simp only [Walk.length_cons]
    rcases Nat.lt_trichotomy (G.dist c x) (G.dist c a) with hlt | heq | hgt
    · have := qlem hG c r H p hp.1 hs' x h hp.2 hlt
      omega
    · exact (no_horiz hG c r H x a h heq.symm (hs x (by simp))).elim
    · have := ih hp.1 hs'
      omega

lemma first_edge {x a y : Fin n} (q : G.Walk x y) (hq : q.IsPath) (he : s(x, a) ∈ q.edges) :
    ∃ q' : G.Walk a y, q'.length + 1 = q.length := by
  cases q with
  | nil => simp at he
  | @cons _ b _ h2 q'' =>
    rw [Walk.cons_isPath_iff] at hq
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at he
      rcases he with ⟨-, h2'⟩ | ⟨h1, h2'⟩
      · subst h2'
        exact ⟨q'', by simp⟩
      · subst h2'
        exact absurd h1 h2.ne
    · exact absurd (q''.fst_mem_support_of_mem_edges he) hq.2

lemma star (hG : G.Connected) (c : Fin n) (r : ℕ)
    (H : ∀ (a : Fin n) (C : G.Walk a a), C.IsCycle → 4 * r ≤ C.length) :
    ∀ {x y : Fin n} (p : G.Walk x y), p.IsPath → (∀ v ∈ p.support, G.dist c v ≤ r) →
        p.length = G.dist x y := by
  intro x y p
  induction p with
  | nil => intro _ _; simp
  | @cons x a y h p ih =>
    intro hp hs
    have hR := rlem hG c r H _ hp hs
    have hx := hs x (by simp)
    have hy := hs y (by simp)
    have hle := dist_le (Walk.cons h p)
    rw [Walk.cons_isPath_iff] at hp
    have hs' : ∀ v ∈ p.support, G.dist c v ≤ r := fun v hv => hs v (by simp [hv])
    have ih' := ih hp.1 hs'
    simp only [Walk.length_cons] at hR hle ⊢
    by_contra hne
    obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist x y
    by_cases he : s(x, a) ∈ q.edges
    · obtain ⟨q', hq'⟩ := first_edge q (q.isPath_of_length_eq_dist hq) he
      have := dist_le q'
      omega
    · have hW : s(x, a) ∉ (p.append q.reverse).edges := by
        intro hmem
        rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at hmem
        rcases hmem with hmem | hmem
        · exact hp.2 (p.fst_mem_support_of_mem_edges hmem)
        · exact he hmem
      obtain ⟨a', C, hC, hCl⟩ := cyc h _ hW
      have := H a' C hC
      simp only [Walk.length_append, Walk.length_reverse] at hCl
      omega

lemma cost_one {S : Type*} {T : SimpleGraph S} {x y : S} (p : T.Walk x y) :
    realEdgeCost (fun _ _ => (1 : ℝ)) p = p.length := by
  induction p with
  | nil => simp [realEdgeCost]
  | cons h p ih => simp only [realEdgeCost, ih, Walk.length_cons]; push_cast; ring

lemma if_dir (hG : G.Connected) (r : ℕ)
    (H : ∀ (a : Fin n) (C : G.Walk a a), C.IsCycle → 4 * r ≤ C.length) (c : Fin n) :
    RealWeightedTree (fun a b : {x : Fin n // G.dist c x ≤ r} => G.dist a.val b.val) := by
  classical
  let f : G.comap (fun a : {x : Fin n // G.dist c x ≤ r} => a.1) →g G := ⟨fun a => a.1, fun h => h⟩
  have hinj : Function.Injective f := fun a b hab => Subtype.ext hab
  have hmapsupp : ∀ {x y} (p : (G.comap (fun a : {x : Fin n // G.dist c x ≤ r} => a.1)).Walk x y),
      ∀ v ∈ (p.map f).support, G.dist c v ≤ r := by
    intro x y p v hv
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨u, -, rfl⟩ := hv
    exact u.2
  have hpl : ∀ {x y} (p : (G.comap (fun a : {x : Fin n // G.dist c x ≤ r} => a.1)).Walk x y),
      p.IsPath → p.length = G.dist x.1 y.1 := by
    intro x y p hp
    have h1 := star hG c r H (p.map f) ((Walk.isPath_map_iff_of_injective hinj).mpr hp)
      (hmapsupp p)
    rw [Walk.length_map] at h1
    exact h1
  refine ⟨G.comap (fun a : {x : Fin n // G.dist c x ≤ r} => a.1), fun _ _ => 1, ⟨?_, ?_⟩,
    fun _ _ _ => ⟨one_pos, rfl⟩, ?_⟩
  · have hreach : ∀ a : {x : Fin n // G.dist c x ≤ r},
        (G.comap (fun a : {x : Fin n // G.dist c x ≤ r} => a.1)).Reachable
          ⟨c, by simp⟩ a := by
      intro a
      obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist c a.1
      have hs : ∀ v ∈ q.support, G.dist c v ≤ r := by
        intro v hv
        by_cases hva : v = a.1
        · rw [hva]; exact a.2
        · have := geo_lt q hq hv hva
          have := a.2
          omega
      obtain ⟨Q, -, -⟩ := lift_walk c r (G.comap (fun a : {x : Fin n // G.dist c x ≤ r} => a.1))
        (fun _ _ => 1) (fun _ _ hab => ⟨hab, rfl⟩) q hs
      exact ⟨Q⟩
    have : Nonempty {x : Fin n // G.dist c x ≤ r} := ⟨⟨c, by simp⟩⟩
    exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
  · intro v C hC
    have h3 := hC.three_le_length
    have hq : C.tail.IsPath := hC.isPath_tail
    have hql : C.tail.length = C.length - 1 := C.length_tail
    have hadj := C.adj_snd hC.not_nil
    have h1 := hpl C.tail hq
    have h2 : G.dist C.snd.1 v.1 = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    omega
  · intro x y p hp
    rw [cost_one, hpl p hp]

theorem solution_aux :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → ∀ r : ℕ,
    (∀ c : Fin n, RealWeightedTree (fun a b : {x : Fin n // G.dist c x ≤ r} =>
      G.dist a.val b.val)) ↔ G.IsAcyclic ∨ r ≤ G.girth / 4 := by
  intro n G hG r
  constructor
  · intro hR
    by_cases hac : G.IsAcyclic
    · exact Or.inl hac
    · exact Or.inr (only_if hG r hR hac)
  · intro h c
    apply if_dir hG r _ c
    intro a C hC
    rcases h with h | h
    · exact absurd hC (h C)
    · have := girth_le_length hC
      omega

end OMA.P417254

theorem OMA.solution : type_of% @OMA.S_mo_417254.main :=
  OMA.P417254.solution_aux
