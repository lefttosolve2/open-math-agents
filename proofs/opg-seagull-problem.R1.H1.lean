import OMAReductions.R_opg_seagull_problem_R1

open OMA.S_opg_seagull_problem

namespace SeagullStep

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Three mutually nonadjacent vertices form an independent triple. -/
lemma indep_triple (G : SimpleGraph V) {a x y : V}
    (hax : ¬ G.Adj a x) (hay : ¬ G.Adj a y) (hxy : ¬ G.Adj x y)
    (hax' : a ≠ x) (hay' : a ≠ y) (hxy' : x ≠ y) : G.IsNIndepSet 3 {a, x, y} := by
  classical
  rw [SimpleGraph.isNIndepSet_iff]
  refine ⟨?_, by rw [Finset.card_insert_of_notMem (by simp [hax', hay']),
    Finset.card_pair hxy']⟩
  rw [SimpleGraph.isIndepSet_iff]
  intro p hp q hq hpq
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact absurd rfl hpq
  · exact hax
  · exact hay
  · exact fun h => hax h.symm
  · exact absurd rfl hpq
  · exact hxy
  · exact fun h => hay h.symm
  · exact fun h => hxy h.symm
  · exact absurd rfl hpq

/-- Three pairwise adjacent vertices form a triangle. -/
lemma clique_triple (G : SimpleGraph V) {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hxy' : x ≠ y) (hxz' : x ≠ z) (hyz' : y ≠ z) : G.IsNClique 3 {x, y, z} := by
  classical
  rw [SimpleGraph.isNClique_iff]
  refine ⟨?_, by rw [Finset.card_insert_of_notMem (by simp [hxy', hxz']),
    Finset.card_pair hyz']⟩
  rw [SimpleGraph.isClique_iff]
  intro p hp q hq hpq
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact absurd rfl hpq
  · exact hxy
  · exact hxz
  · exact hxy.symm
  · exact absurd rfl hpq
  · exact hyz
  · exact hxz.symm
  · exact hyz.symm
  · exact absurd rfl hpq

/-- R(3,3) <= 6 on a six element vertex set: there is an independent triple or a triangle. -/
lemma exists_indep_or_clique_of_six (G : SimpleGraph V) {s : Finset V} (hs : s.card = 6) :
    (∃ t ⊆ s, t.card = 3 ∧ G.IsNIndepSet 3 t) ∨
      (∃ t ⊆ s, t.card = 3 ∧ G.IsNClique 3 t) := by
  classical
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 ∈ s := Finset.card_pos.mp (by omega)
  have ht5 : (s.erase a0).card = 5 := by
    rw [Finset.card_erase_of_mem ha0, hs]
  have hsplit : 3 ≤ ((s.erase a0).filter (fun x => G.Adj a0 x)).card ∨
      3 ≤ ((s.erase a0).filter (fun x => ¬ G.Adj a0 x)).card := by
    have hcard := Finset.card_filter_add_card_filter_not (s := s.erase a0) (p := fun x => G.Adj a0 x)
    omega
  have hsub : s.erase a0 ⊆ s := Finset.erase_subset _ _
  have ha0t : a0 ∉ s.erase a0 := Finset.notMem_erase _ _
  rcases hsplit with hN | hM
  · obtain ⟨u, huN, hu3⟩ := Finset.exists_subset_card_eq hN
    have hus : u ⊆ s := fun z hz => hsub (Finset.mem_filter.mp (huN hz)).1
    have ha0u : a0 ∉ u := fun hz => ha0t (Finset.mem_filter.mp (huN hz)).1
    have hadj : ∀ z ∈ u, G.Adj a0 z := fun z hz => (Finset.mem_filter.mp (huN hz)).2
    by_cases hedge : ∃ x ∈ u, ∃ y ∈ u, G.Adj x y
    · obtain ⟨x, hx, y, hy, hxy⟩ := hedge
      have hxy' : x ≠ y := G.ne_of_adj hxy
      have hax : G.Adj a0 x := hadj x hx
      have hay : G.Adj a0 y := hadj y hy
      have hsub3 : {a0, x, y} ⊆ s := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ha0
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hus hx
        · rw [Finset.mem_singleton] at hz
          exact hus (hz ▸ hy)
      have hcard3 : ({a0, x, y} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hax, G.ne_of_adj hay]),
          Finset.card_pair hxy']
      exact Or.inr ⟨{a0, x, y}, hsub3, hcard3,
        clique_triple G hax hay hxy (G.ne_of_adj hax) (G.ne_of_adj hay) hxy'⟩
    · push_neg at hedge
      exact Or.inl ⟨u, hus, hu3, by
        rw [SimpleGraph.isNIndepSet_iff]
        exact ⟨by
          rw [SimpleGraph.isIndepSet_iff]
          intro x hx y hy _
          exact hedge x hx y hy, hu3⟩⟩
  · obtain ⟨u, huM, hu3⟩ := Finset.exists_subset_card_eq hM
    have hus : u ⊆ s := fun z hz => hsub (Finset.mem_filter.mp (huM hz)).1
    have ha0u : a0 ∉ u := fun hz => ha0t (Finset.mem_filter.mp (huM hz)).1
    have hnonadj : ∀ z ∈ u, ¬ G.Adj a0 z := fun z hz => (Finset.mem_filter.mp (huM hz)).2
    by_cases hedge : ∃ x ∈ u, ∃ y ∈ u, G.Adj x y
    · obtain ⟨x, hx, y, hy, hxy⟩ := hedge
      have hxy' : x ≠ y := G.ne_of_adj hxy
      have hy' : y ∈ u.erase x := Finset.mem_erase.mpr ⟨hxy'.symm, hy⟩
      have hcard_rest : ((u.erase x).erase y).card = 1 := by
        rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, hu3]
      obtain ⟨z, hz⟩ : ∃ z, z ∈ (u.erase x).erase y := Finset.card_pos.mp (by omega)
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hz' : z ∈ u.erase x := (Finset.mem_erase.mp hz).2
      have hzx : z ≠ x := (Finset.mem_erase.mp hz').1
      have hzu : z ∈ u := (Finset.mem_erase.mp hz').2
      have hza0 : a0 ≠ z := fun h => ha0u (h ▸ hzu)
      have hzay : a0 ≠ y := fun h => ha0u (h ▸ hy)
      have hzax : a0 ≠ x := fun h => ha0u (h ▸ hx)
      by_cases hzx_adj : G.Adj z x
      · by_cases hzy_adj : G.Adj z y
        · have hsub3 : {x, y, z} ⊆ s := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hus hx
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hus hy
            · rw [Finset.mem_singleton] at hw
              exact hus (hw ▸ hzu)
          have hcard3 : ({x, y, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hxy', Ne.symm hzx]), Finset.card_pair (Ne.symm hzy)]
          exact Or.inr ⟨{x, y, z}, hsub3, hcard3,
            clique_triple G hxy hzx_adj.symm hzy_adj.symm hxy' (G.ne_of_adj hzx_adj).symm
              (G.ne_of_adj hzy_adj).symm⟩
        · have hsub3 : {a0, y, z} ⊆ s := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact ha0
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hus hy
            · rw [Finset.mem_singleton] at hw
              exact hus (hw ▸ hzu)
          have hcard3 : ({a0, y, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hzay, hza0]), Finset.card_pair (Ne.symm hzy)]
          exact Or.inl ⟨{a0, y, z}, hsub3, hcard3,
            indep_triple G (hnonadj y hy) (hnonadj z hzu) (fun h => hzy_adj h.symm) hzay hza0
              (Ne.symm hzy)⟩
      · have hsub3 : {a0, x, z} ⊆ s := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact ha0
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hus hx
          · rw [Finset.mem_singleton] at hw
            exact hus (hw ▸ hzu)
        have hcard3 : ({a0, x, z} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hzax, hza0]), Finset.card_pair (Ne.symm hzx)]
        exact Or.inl ⟨{a0, x, z}, hsub3, hcard3,
          indep_triple G (hnonadj x hx) (hnonadj z hzu) (fun h => hzx_adj h.symm) hzax hza0 (Ne.symm hzx)⟩
    · push_neg at hedge
      exact Or.inl ⟨u, hus, hu3, by
        rw [SimpleGraph.isNIndepSet_iff]
        exact ⟨by
          rw [SimpleGraph.isIndepSet_iff]
          intro x hx y hy _
          exact hedge x hx y hy, hu3⟩⟩

/-- A graph on at least six vertices has an independent triple or a triangle. -/
lemma card_le_five (G : SimpleGraph V) (hind : G.IndepSetFree 3) (hcf : G.CliqueFree 3) :
    Fintype.card V ≤ 5 := by
  classical
  by_contra hle
  push_neg at hle
  have h6 : 6 ≤ (Finset.univ : Finset V).card := by
    have : 6 ≤ Fintype.card V := by omega
    simpa using this
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq h6
  rcases exists_indep_or_clique_of_six G hs with ⟨t, -, ht3, hti⟩ | ⟨t, -, ht3, htc⟩
  · exact hind t hti
  · exact hcf t htc

section Main

variable (G : SimpleGraph V) (hind : G.IndepSetFree 3) (hcf : G.CliqueFree 3)
variable [DecidableRel G.Adj]

/-- A vertex of degree two with two distinct neighbours has exactly those neighbours. -/
lemma neighborFinset_eq_pair {w u1 u2 : V} (hw : G.degree w = 2) (h1 : G.Adj w u1)
    (h2 : G.Adj w u2) (h12 : u1 ≠ u2) : G.neighborFinset w = {u1, u2} := by
  classical
  have hsub : ({u1, u2} : Finset V) ⊆ G.neighborFinset w := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl
    · exact h1
    · exact h2
  have hcard : (G.neighborFinset w).card ≤ ({u1, u2} : Finset V).card := by
    rw [Finset.card_pair h12]
    have h2' : (G.neighborFinset w).card = 2 := hw
    omega
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- A vertex of degree two is not adjacent to anything outside a known neighbour pair. -/
lemma not_adj_of_ne_pair {w z u1 u2 : V} (hw : G.degree w = 2) (h1 : G.Adj w u1)
    (h2 : G.Adj w u2) (h12 : u1 ≠ u2) (hz1 : z ≠ u1) (hz2 : z ≠ u2) : ¬ G.Adj w z := by
  classical
  have heq := neighborFinset_eq_pair G hw h1 h2 h12
  rw [← SimpleGraph.mem_neighborFinset, heq]
  simp [hz1, hz2]

/-- The neighbourhood of a vertex is an independent set, so its size is at most two. -/
lemma degree_le_two (hind : G.IndepSetFree 3) (hcf : G.CliqueFree 3) : ∀ v, G.degree v ≤ 2 := by
  classical
  intro v
  by_contra h
  push_neg at h
  have h3 : 3 ≤ (G.neighborFinset v).card := h
  obtain ⟨t, ht, ht3⟩ := Finset.exists_subset_card_eq h3
  have htmem : ∀ z ∈ t, G.Adj v z := by
    intro z hz
    rw [← SimpleGraph.mem_neighborFinset]
    exact ht hz
  have hindep : G.IsNIndepSet 3 t := by
    rw [SimpleGraph.isNIndepSet_iff]
    refine ⟨?_, ht3⟩
    rw [SimpleGraph.isIndepSet_iff]
    intro p hp q hq hpq
    by_contra hadj
    have hvp : G.Adj v p := htmem p hp
    have hvq : G.Adj v q := htmem q hq
    exact hcf {p, q, v} (clique_triple G hadj hvp.symm hvq.symm hpq (G.ne_of_adj hvp).symm
      (G.ne_of_adj hvq).symm)
  exact hind t hindep

/-- In a connected graph every vertex has positive degree. -/
lemma degree_pos (hconn : G.Connected) (hcard : Fintype.card V = 5) : ∀ v, 1 ≤ G.degree v := by
  classical
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  intro v
  have hsupp : v ∈ G.support := by
    rw [hconn.preconnected.support_eq_univ]
    trivial
  have hpos : 0 < G.degree v := (G.degree_pos_iff_mem_support v).mpr hsupp
  omega

/-- No vertex has degree one: its three remaining vertices would have to be pairwise
adjacent, giving a triangle. -/
lemma degree_ne_one (hind : G.IndepSetFree 3) (hcf : G.CliqueFree 3)
    (hcard : Fintype.card V = 5) : ∀ v, G.degree v ≠ 1 := by
  classical
  intro v hv1
  have hv1' : (G.neighborFinset v).card = 1 := hv1
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hv1'
  have hv_not_mem : v ∉ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset]
    exact G.irrefl
  have hvu : v ≠ u := by
    intro h
    have : v ∈ G.neighborFinset v := by
      rw [hu]
      simpa using h
    exact hv_not_mem this
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp (show
    (Finset.univ \ ({v, u} : Finset V)).card = 3 by
      rw [Finset.card_sdiff, Finset.card_univ, Finset.inter_univ, Finset.card_pair hvu, hcard])
  have hmem : ∀ z ∈ ({a, b, c} : Finset V), z ≠ v ∧ z ≠ u := by
    intro z hz
    have hz' : z ∈ Finset.univ \ ({v, u} : Finset V) := by rw [hset]; exact hz
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hz'
    exact hz'
  have hnot : ∀ z ∈ ({a, b, c} : Finset V), ¬ G.Adj v z := by
    intro z hz
    rw [← SimpleGraph.mem_neighborFinset, hu]
    simp [(hmem z hz).2]
  have hab_adj : G.Adj a b := by
    by_contra h'
    exact hind {v, a, b} (indep_triple G (hnot a (by simp)) (hnot b (by simp)) h'
      (Ne.symm (hmem a (by simp)).1) (Ne.symm (hmem b (by simp)).1) hab)
  have hac_adj : G.Adj a c := by
    by_contra h'
    exact hind {v, a, c} (indep_triple G (hnot a (by simp)) (hnot c (by simp)) h'
      (Ne.symm (hmem a (by simp)).1) (Ne.symm (hmem c (by simp)).1) hac)
  have hbc_adj : G.Adj b c := by
    by_contra h'
    exact hind {v, b, c} (indep_triple G (hnot b (by simp)) (hnot c (by simp)) h'
      (Ne.symm (hmem b (by simp)).1) (Ne.symm (hmem c (by simp)).1) hbc)
  exact hcf {a, b, c} (clique_triple G hab_adj hac_adj hbc_adj hab hac hbc)

/-- With at least five vertices, connected and both Ramsey-free, every vertex has degree 2. -/
lemma degree_eq_two (hind : G.IndepSetFree 3) (hcf : G.CliqueFree 3) (hconn : G.Connected) (hcard : Fintype.card V = 5) :
    ∀ v, G.degree v = 2 := by
  classical
  intro v
  have h1 := degree_pos (G := G) hconn hcard v
  have h2 := degree_le_two (G := G) (hind := hind) (hcf := hcf) v
  have h3 := degree_ne_one (G := G) (hind := hind) (hcf := hcf) hcard v
  omega






/-- Two adjacent vertices induce a connected subgraph. -/
lemma connected_induce_pair {p q : V} (hpq : G.Adj p q) :
    (G.induce ({p, q} : Set V)).Connected := by
  constructor
  · intro u v
    have hu : u.val = p ∨ u.val = q := by
      have h := u.property
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      exact h
    have hv : v.val = p ∨ v.val = q := by
      have h := v.property
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      exact h
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · rw [show u = v from Subtype.ext (hu.trans hv.symm)]
    · exact SimpleGraph.Adj.reachable (by rw [SimpleGraph.induce_adj]; rw [hu, hv]; exact hpq)
    · exact SimpleGraph.Adj.reachable (by rw [SimpleGraph.induce_adj]; rw [hu, hv]; exact hpq.symm)
    · exact (Subtype.ext (hu.trans hv.symm)) ▸ SimpleGraph.Reachable.rfl

/-- A single vertex induces a connected subgraph. -/
lemma connected_induce_single (p : V) : (G.induce ({p} : Set V)).Connected := by
  constructor
  · intro u v
    have hu : u.val = p := by
      have h := u.property
      rw [Set.mem_singleton_iff] at h
      exact h
    have hv : v.val = p := by
      have h := v.property
      rw [Set.mem_singleton_iff] at h
      exact h
    rw [show u = v from Subtype.ext (hu.trans hv.symm)]

/-- On five vertices, triangle-free and with no independent triple, `G` has a `K₃` minor. -/
lemma hasCompleteMinor_three (hind : G.IndepSetFree 3) (hcf : G.CliqueFree 3)
    (hconn : G.Connected) (h5 : 5 ≤ Fintype.card V) :
    HasCompleteMinor G 3 := by
  classical
  have hcard : Fintype.card V = 5 := le_antisymm (card_le_five G hind hcf) h5
  have hdeg : ∀ v, G.degree v = 2 := degree_eq_two G hind hcf hconn hcard
  have mem_adj : ∀ {u w : V}, w ∈ G.neighborFinset u → G.Adj u w := by
    intro u w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact hw
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, b, hab, hnb⟩ := Finset.card_eq_two.mp (show (G.neighborFinset v0).card = 2 from hdeg v0)
  have hva : G.Adj v0 a := by rw [← SimpleGraph.mem_neighborFinset, hnb]; simp
  have hvb : G.Adj v0 b := by rw [← SimpleGraph.mem_neighborFinset, hnb]; simp
  have hpair3 : ({v0, a, b} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hva, G.ne_of_adj hvb]),
      Finset.card_pair hab]
  have hrest : (Finset.univ \ ({v0, a, b} : Finset V)).card = 2 := by
    rw [Finset.card_sdiff, Finset.card_univ, Finset.inter_univ, hpair3, hcard]
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hrest
  have avoid : ∀ z, z ∈ ({x, y} : Finset V) → z ≠ v0 ∧ z ≠ a ∧ z ≠ b := by
    intro z hz
    have hz' : z ∈ Finset.univ \ ({v0, a, b} : Finset V) := by
      rw [← hset] at hz
      exact hz
    have hz'' : z ∉ ({v0, a, b} : Finset V) := (Finset.mem_sdiff.mp hz').2
    exact ⟨fun h => hz'' (by simp [h]), fun h => hz'' (by simp [h]), fun h => hz'' (by simp [h])⟩
  have hx := avoid x (by simp)
  have hy := avoid y (by simp)
  have hxv0 : ¬ G.Adj v0 x := by
    rw [← SimpleGraph.mem_neighborFinset, hnb]; simp [hx.2.1, hx.2.2]
  have hyv0 : ¬ G.Adj v0 y := by
    rw [← SimpleGraph.mem_neighborFinset, hnb]; simp [hy.2.1, hy.2.2]
  have key : ∀ z, z ≠ x → z ≠ y → z = v0 ∨ z = a ∨ z = b := by
    intro z hzx hzy
    by_contra h
    push_neg at h
    obtain ⟨h1, h2, h3⟩ := h
    have hz' : z ∈ Finset.univ \ ({v0, a, b} : Finset V) := by
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, by simp [h1, h2, h3]⟩
    rw [hset] at hz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with h' | h' <;> contradiction
  have hxy_adj : G.Adj x y := by
    by_contra h'
    have hxb : G.neighborFinset x = {a, b} := by
      have hsub : G.neighborFinset x ⊆ ({a, b} : Finset V) := by
        intro z hz
        have hxz : G.Adj x z := mem_adj hz
        have hzx : z ≠ x := (G.ne_of_adj hxz).symm
        have hzy : z ≠ y := by intro h; exact h' (h ▸ hxz)
        rcases key z hzx hzy with h | h | h
        · exact (hxv0 (h ▸ hxz).symm).elim
        · simp [h]
        · simp [h]
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_pair hab]
      have h2 : (G.neighborFinset x).card = 2 := hdeg x
      omega
    have hyb : G.neighborFinset y = {a, b} := by
      have hsub : G.neighborFinset y ⊆ ({a, b} : Finset V) := by
        intro z hz
        have hyz : G.Adj y z := mem_adj hz
        have hzy : z ≠ y := (G.ne_of_adj hyz).symm
        have hzx : z ≠ x := by intro h; exact h' ((h ▸ hyz).symm)
        rcases key z hzx hzy with h | h | h
        · exact (hyv0 (h ▸ hyz).symm).elim
        · simp [h]
        · simp [h]
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_pair hab]
      have h2 : (G.neighborFinset y).card = 2 := hdeg y
      omega
    have hsub_a : ({v0, x, y} : Finset V) ⊆ G.neighborFinset a := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h
      · rw [h]
        exact hva.symm
      · rw [h]
        have hm : G.Adj x a := mem_adj (by rw [hxb]; simp)
        exact hm.symm
      · rw [h]
        have hm : G.Adj y a := mem_adj (by rw [hyb]; simp)
        exact hm.symm
    have hcard3 : ({v0, x, y} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hx.1.symm, hy.1.symm⟩),
        Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub_a
    rw [hcard3] at hle
    have h2 : (G.neighborFinset a).card = 2 := hdeg a
    omega
  have hab_not : ¬ G.Adj a b := by
    intro h
    exact hcf {v0, a, b} (clique_triple G hva hvb h (G.ne_of_adj hva) (G.ne_of_adj hvb) hab)
  have ha_xy : G.Adj a x ∨ G.Adj a y := by
    by_contra h
    push_neg at h
    have hsub : G.neighborFinset a ⊆ ({v0} : Finset V) := by
      intro z hz
      have haz : G.Adj a z := mem_adj hz
      have hzx : z ≠ x := by intro hh; exact h.1 (hh ▸ haz)
      have hzy : z ≠ y := by intro hh; exact h.2 (hh ▸ haz)
      rcases key z hzx hzy with h1 | h1 | h1
      · simp [h1]
      · exact absurd (h1 ▸ haz) G.irrefl
      · exact absurd (h1 ▸ haz) hab_not
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    have h2 : (G.neighborFinset a).card = 2 := hdeg a
    omega
  rcases ha_xy with hax | hay
  · have hya : ¬ G.Adj a y := by
      have hnb_a : G.neighborFinset a = {v0, x} :=
        neighborFinset_eq_pair (G := G) (hdeg a) hva.symm hax hx.1.symm
      rw [← SimpleGraph.mem_neighborFinset, hnb_a]
      simp [hy.1, hxy.symm]
    have hby : G.Adj b y := by
      have hsub : G.neighborFinset y ⊆ ({x, b} : Finset V) := by
        intro z hz
        have hyz : G.Adj y z := mem_adj hz
        have hzy : z ≠ y := (G.ne_of_adj hyz).symm
        by_cases hzx : z = x
        · simp [hzx]
        · rcases key z hzx hzy with h1 | h1 | h1
          · exact (hyv0 (h1 ▸ hyz).symm).elim
          · exact (hya (h1 ▸ hyz).symm).elim
          · simp [h1]
      have hyb' : G.neighborFinset y = {x, b} := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_pair hx.2.2]
        have h2 : (G.neighborFinset y).card = 2 := hdeg y
        omega
      exact (mem_adj (u := y) (w := b) (by rw [hyb']; simp)).symm
    let B : Fin 3 → Set V := fun i => if i = 0 then ({v0} : Set V) else if i = 1 then {a, x} else {b, y}
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [B]
    · intro i
      fin_cases i
      · simpa [B] using connected_induce_single (G := G) v0
      · simpa [B] using connected_induce_pair (G := G) hax
      · simpa [B] using connected_induce_pair (G := G) hby
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
          | exact False.elim (absurd rfl hij)
          | simp [B, hab, hab.symm, hxy, hxy.symm, hx.1, hx.1.symm, hx.2.1, hx.2.1.symm,
              hx.2.2, hx.2.2.symm, hy.1, hy.1.symm, hy.2.1, hy.2.1.symm, hy.2.2, hy.2.2.symm,
              G.ne_of_adj hva, (G.ne_of_adj hva).symm, G.ne_of_adj hvb, (G.ne_of_adj hvb).symm]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact False.elim (absurd rfl hij)
      · exact ⟨v0, by simp [B], a, by simp [B], hva⟩
      · exact ⟨v0, by simp [B], b, by simp [B], hvb⟩
      · exact ⟨a, by simp [B], v0, by simp [B], hva.symm⟩
      · exact False.elim (absurd rfl hij)
      · exact ⟨x, by simp [B], y, by simp [B], hxy_adj⟩
      · exact ⟨b, by simp [B], v0, by simp [B], hvb.symm⟩
      · exact ⟨y, by simp [B], x, by simp [B], hxy_adj.symm⟩
      · exact False.elim (absurd rfl hij)
  · have hxa : ¬ G.Adj a x := by
      have hnb_a : G.neighborFinset a = {v0, y} :=
        neighborFinset_eq_pair (G := G) (hdeg a) hva.symm hay hy.1.symm
      rw [← SimpleGraph.mem_neighborFinset, hnb_a]
      simp [hx.1, hxy]
    have hbx : G.Adj b x := by
      have hsub : G.neighborFinset x ⊆ ({y, b} : Finset V) := by
        intro z hz
        have hxz : G.Adj x z := mem_adj hz
        have hzx : z ≠ x := (G.ne_of_adj hxz).symm
        by_cases hzy : z = y
        · simp [hzy]
        · rcases key z hzx hzy with h1 | h1 | h1
          · exact (hxv0 (h1 ▸ hxz).symm).elim
          · exact (hxa (h1 ▸ hxz).symm).elim
          · simp [h1]
      have hxb' : G.neighborFinset x = {y, b} := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_pair hy.2.2]
        have h2 : (G.neighborFinset x).card = 2 := hdeg x
        omega
      exact (mem_adj (u := x) (w := b) (by rw [hxb']; simp)).symm
    let B : Fin 3 → Set V := fun i => if i = 0 then ({v0} : Set V) else if i = 1 then {a, y} else {b, x}
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [B]
    · intro i
      fin_cases i
      · simpa [B] using connected_induce_single (G := G) v0
      · simpa [B] using connected_induce_pair (G := G) hay
      · simpa [B] using connected_induce_pair (G := G) hbx
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
          | exact False.elim (absurd rfl hij)
          | simp [B, hab, hab.symm, hxy, hxy.symm, hx.1, hx.1.symm, hx.2.1, hx.2.1.symm,
              hx.2.2, hx.2.2.symm, hy.1, hy.1.symm, hy.2.1, hy.2.1.symm, hy.2.2, hy.2.2.symm,
              G.ne_of_adj hva, (G.ne_of_adj hva).symm, G.ne_of_adj hvb, (G.ne_of_adj hvb).symm]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact False.elim (absurd rfl hij)
      · exact ⟨v0, by simp [B], a, by simp [B], hva⟩
      · exact ⟨v0, by simp [B], b, by simp [B], hvb⟩
      · exact ⟨a, by simp [B], v0, by simp [B], hva.symm⟩
      · exact False.elim (absurd rfl hij)
      · exact ⟨y, by simp [B], x, by simp [B], hxy_adj.symm⟩
      · exact ⟨b, by simp [B], v0, by simp [B], hvb.symm⟩
      · exact ⟨x, by simp [B], y, by simp [B], hxy_adj⟩
      · exact False.elim (absurd rfl hij)

end Main

end SeagullStep

theorem OMA.solution : OMA.R_opg_seagull_problem_R1.H1 := by
  intro V _ G hind hconn h5 hcf
  classical
  have hcard : Fintype.card V = 5 := le_antisymm (SeagullStep.card_le_five G hind hcf) h5
  have h3 : HasCompleteMinor G 3 :=
    SeagullStep.hasCompleteMinor_three (V := V) (G := G) hind hcf hconn h5
  simpa [hcard] using h3
