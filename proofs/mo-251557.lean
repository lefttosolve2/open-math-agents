import OMAStatements.S_mo_251557

open SimpleGraph

namespace OMA.Mo251557Disproof

/-- Graph property: isomorphic to the empty graph on 2 vertices. -/
private def P (W : Type) (H : SimpleGraph W) : Prop :=
  Nonempty (H ≃g (⊥ : SimpleGraph (Fin 2)))

private lemma P_isGraphProperty : OMA.S_mo_251557.IsGraphProperty P := by
  intro W W' H H' ⟨e⟩
  exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Every vertex in a locally-`P` graph has exactly two distinct neighbors. -/
private lemma two_neighbors_of_isLocally_P {V : Type} {G : SimpleGraph V}
    (hloc : OMA.S_mo_251557.IsLocally P G) (v : V) :
    ∃ x y : V, x ≠ y ∧ ∀ z : V, G.Adj v z ↔ z = x ∨ z = y := by
  obtain ⟨e⟩ := hloc v
  refine ⟨(e.symm 0).1, (e.symm 1).1, ?_, ?_⟩
  · intro h
    have h01 : e.symm 0 = e.symm 1 := Subtype.ext h
    have : (0 : Fin 2) = 1 := e.symm.injective h01
    exact Fin.zero_ne_one this
  · intro z
    constructor
    · intro hz
      have hmem : z ∈ G.neighborSet v := hz
      match hfin : e ⟨z, hmem⟩ with
      | 0 =>
        left
        have := congrArg (fun t => (e.symm t).1) hfin
        simpa using this
      | 1 =>
        right
        have := congrArg (fun t => (e.symm t).1) hfin
        simpa using this
    · rintro (rfl | rfl)
      · exact (e.symm 0).2
      · exact (e.symm 1).2

/-- A vertex with only two neighbors cannot have three pairwise distinct neighbors. -/
private lemma not_three_neighbors {V : Type} {G : SimpleGraph V}
    (h2 : ∀ v : V, ∃ x y : V, x ≠ y ∧ ∀ z : V, G.Adj v z ↔ z = x ∨ z = y)
    {v a b c : V} (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  obtain ⟨x, y, _, hxy⟩ := h2 v
  rcases (hxy a).mp ha with rfl | rfl <;>
  rcases (hxy b).mp hb with rfl | rfl <;>
  rcases (hxy c).mp hc with rfl | rfl <;>
  first | exact hab rfl | exact hac rfl | exact hbc rfl

/-- Along any walk from inside `S` to outside `S`, some edge crosses out of `S`. -/
private lemma exists_edge_leaving {V : Type} {G : SimpleGraph V} (S : Set V)
    {u v : V} (w : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x y : V, G.Adj x y ∧ x ∈ S ∧ y ∉ S := by
  induction w with
  | nil => exact (hv hu).elim
  | @cons u₁ u₂ u₃ hadj rest ih =>
    by_cases hu₂ : u₂ ∈ S
    · exact ih hu₂ hv
    · exact ⟨u₁, u₂, hadj, hu, hu₂⟩

/-- Every connected finite 2-regular graph on at least 3 vertices is Hamiltonian. -/
private lemma isHamiltonian_of_two_neighbors {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (h2 : ∀ v : V, ∃ x y : V, x ≠ y ∧ ∀ z : V, G.Adj v z ↔ z = x ∨ z = y) :
    G.IsHamiltonian := by
  classical
  -- Step 1: Existence of a maximum-length path.
  have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let Q : ℕ → Prop := fun k => ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ p.length = k
  have hQ0 : Q 0 := by
    obtain ⟨v⟩ := hnonempty
    exact ⟨v, v, Walk.nil, Walk.IsPath.nil, rfl⟩
  have hQ_bound : ∀ k, Q k → k ≤ Fintype.card V := by
    rintro k ⟨a, b, p, hp, rfl⟩
    have hlen : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
    have : p.support.length = p.length + 1 := Walk.length_support p
    omega
  let kmax := Nat.findGreatest Q (Fintype.card V)
  have hkmax : Q kmax := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hQ0
  have hmax : ∀ (u v : V) (q : G.Walk u v), q.IsPath → q.length ≤ kmax := by
    intro u v q hq
    have hle : q.length ≤ Fintype.card V := hQ_bound q.length ⟨u, v, q, hq, rfl⟩
    exact Nat.le_findGreatest hle ⟨u, v, q, hq, rfl⟩
  obtain ⟨a, b, p, hp, hplen⟩ := hkmax
  -- Step 2: Every neighbor of b lies in p.support.
  have hnb_mem : ∀ w, G.Adj b w → w ∈ p.support := by
    intro w hbw
    by_contra hw
    have hq : (p.concat hbw).IsPath := by
      refine Walk.IsPath.mk' ?_
      rw [Walk.support_concat]
      simpa only [List.concat_eq_append] using hp.support_nodup.concat hw
    have hle := hmax a w (p.concat hbw) hq
    rw [Walk.length_concat] at hle
    omega
  -- Step 3: p has length at least 2.
  have hp_len2 : 2 ≤ p.length := by
    obtain ⟨x, y, hxy, hnb⟩ := h2 b
    have hbx : G.Adj b x := (hnb x).mpr (Or.inl rfl)
    have hby : G.Adj b y := (hnb y).mpr (Or.inr rfl)
    have hx_mem : x ∈ p.support := hnb_mem x hbx
    have hy_mem : y ∈ p.support := hnb_mem y hby
    have hb_mem : b ∈ p.support := p.end_mem_support
    have hxb : x ≠ b := hbx.ne'
    have hyb : y ≠ b := hby.ne'
    have hsub : ({b, x, y} : Finset V) ⊆ p.support.toFinset := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [List.mem_toFinset]
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({b, x, y} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hxy]
      · simp [hxb.symm, hyb.symm]
    have hle1 : 3 ≤ p.support.toFinset.card := hcard3 ▸ Finset.card_le_card hsub
    have hle2 : p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le p.support
    have hlen_supp : p.support.length = p.length + 1 := Walk.length_support p
    omega
  -- Step 4: b is adjacent to a.
  have hba : G.Adj b a := by
    obtain ⟨x, y, hxy, hnb⟩ := h2 b
    have hbx : G.Adj b x := (hnb x).mpr (Or.inl rfl)
    have hby : G.Adj b y := (hnb y).mpr (Or.inr rfl)
    have ⟨u, hbu, hupen⟩ : ∃ u, G.Adj b u ∧ u ≠ p.penultimate := by
      by_cases hx : x = p.penultimate
      · exact ⟨y, hby, fun hy => hxy (hx.trans hy.symm)⟩
      · exact ⟨x, hbx, hx⟩
    have hu_mem : u ∈ p.support := hnb_mem u hbu
    have hub : u ≠ b := hbu.ne'
    suffices hua : u = a by rwa [← hua]
    by_contra hua
    let p₁ := p.takeUntil u hu_mem
    let p₂ := p.dropUntil u hu_mem
    have hp₁_not_nil : ¬ p₁.Nil := by
      intro hnil
      generalize p₁ = q at hnil
      cases hnil
      exact hua rfl
    have hp₂_not_nil : ¬ p₂.Nil := by
      intro hnil
      generalize p₂ = q at hnil
      cases hnil
      exact hub rfl
    let u₁ := p₁.penultimate
    let u₂ := p₂.snd
    have hu_u₁ : G.Adj u u₁ := (p₁.adj_penultimate hp₁_not_nil).symm
    have hu_u₂ : G.Adj u u₂ := p₂.adj_snd hp₂_not_nil
    have hu_b : G.Adj u b := hbu.symm
    have hu₁_mem : u₁ ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
    have hb_not_p₁ : b ∉ p₁.support := Walk.endpoint_notMem_support_takeUntil hp hu_mem hub.symm
    have hu₁_ne_b : u₁ ≠ b := fun h => hb_not_p₁ (h ▸ hu₁_mem)
    have hu₁_ne_u₂ : u₁ ≠ u₂ := by
      intro h
      have hspec : p₁.append p₂ = p := Walk.take_spec p hu_mem
      have hsupp : p.support = p₁.support ++ p₂.support.tail := by
        rw [← hspec, Walk.support_append]
      have hnodup : (p₁.support ++ p₂.support.tail).Nodup := hsupp ▸ hp.support_nodup
      have hdisj := List.disjoint_of_nodup_append hnodup
      have hu₂_mem_tail : u₂ ∈ p₂.support.tail := by
        cases hq : p₂ with
        | nil => exact (hp₂_not_nil (hq ▸ Walk.Nil.nil)).elim
        | cons hadj r =>
          simp [u₂, hq]
      exact hdisj hu₁_mem (h ▸ hu₂_mem_tail)
    have hu₂_ne_b : u₂ ≠ b := by
      intro hu₂b
      have hp₂_path : p₂.IsPath := hp.dropUntil hu_mem
      have hp₂_len1 : p₂.length = 1 := by
        cases hq : p₂ with
        | nil => exact (hp₂_not_nil (hq ▸ Walk.Nil.nil)).elim
        | @cons _ v' _ hadj r =>
          have hnodup : (Walk.cons hadj r).support.Nodup := hq ▸ hp₂_path.support_nodup
          have hu₂_eq : v' = b := by simpa [u₂, hq] using hu₂b
          cases r with
          | nil => rfl
          | cons hadj2 r2 =>
            exfalso
            subst hu₂_eq
            simp only [Walk.support_cons, List.nodup_cons] at hnodup
            exact hnodup.2.1 (Walk.end_mem_support r2)
      have hspec : p₁.append p₂ = p := Walk.take_spec p hu_mem
      have hlen_eq : p₁.length + p₂.length = p.length := by
        rw [← Walk.length_append, hspec]
      have hpen_eq : p.penultimate = u := by
        rw [Walk.penultimate, ← hspec]
        have hsub : p.length - 1 = p₁.length := by omega
        rw [hspec, hsub, ← hspec, Walk.getVert_append]
        simp
      exact hupen hpen_eq.symm
    exact not_three_neighbors h2 hu_u₁ hu_u₂ hu_b hu₁_ne_u₂ hu₁_ne_b hu₂_ne_b
  -- Step 5: Form the cycle c = cons hba p and prove it visits all vertices.
  let c : G.Walk b b := Walk.cons hba p
  have hc_cycle : c.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · simpa [c] using hp
    · simp only [c, Walk.length_cons]
      omega
  have hc_all : ∀ z : V, z ∈ c.support := by
    intro z
    by_contra hz
    obtain ⟨w⟩ := hconn b z
    have hex : ∃ v y : V, G.Adj v y ∧ v ∈ c.support ∧ y ∉ c.support :=
      exists_edge_leaving {x | x ∈ c.support} w c.start_mem_support hz
    obtain ⟨v, y, hvy, hv_in, hy_out⟩ := hex
    let c' := c.rotate v hv_in
    have hc'_cycle : c'.IsCycle := hc_cycle.rotate hv_in
    have hv_snd : G.Adj v c'.snd := c'.adj_snd hc'_cycle.not_nil
    have hv_pen : G.Adj v c'.penultimate := (c'.adj_penultimate hc'_cycle.not_nil).symm
    have hsnd_ne_pen : c'.snd ≠ c'.penultimate := hc'_cycle.snd_ne_penultimate
    have hsnd_mem : c'.snd ∈ c.support := by
      simpa only [c', Walk.mem_support_rotate_iff] using c'.getVert_mem_support 1
    have hpen_mem : c'.penultimate ∈ c.support := by
      simpa only [c', Walk.mem_support_rotate_iff] using c'.getVert_mem_support (c'.length - 1)
    have hsnd_ne_y : c'.snd ≠ y := fun h => hy_out (h ▸ hsnd_mem)
    have hpen_ne_y : c'.penultimate ≠ y := fun h => hy_out (h ▸ hpen_mem)
    exact not_three_neighbors h2 hv_snd hv_pen hvy hsnd_ne_pen hsnd_ne_y hpen_ne_y
  -- Step 6: Conclude G.IsHamiltonian.
  intro _
  refine ⟨b, c, hc_cycle, ?_⟩
  refine hc_cycle.isPath_tail.isHamiltonian_of_mem ?_
  intro z
  have hz : z = b ∨ z ∈ p.support := by simpa [c, Walk.support_cons] using hc_all z
  rcases hz with rfl | hz
  · simp [c]
  · simpa [c] using hz

/-- The 4-cycle graph on `Fin 4`. -/
private def C4 : SimpleGraph (Fin 4) where
  Adj i j := i - j = 1 ∨ j - i = 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by
    rcases h with h | h <;> rw [sub_self] at h <;> exact (by decide : (0 : Fin 4) ≠ 1) h⟩

private instance : DecidableRel C4.Adj := fun i j =>
  inferInstanceAs (Decidable (i - j = 1 ∨ j - i = 1))

private lemma C4_connected : C4.Connected := by
  refine Connected.mk ?_
  intro u v
  suffices h0 : ∀ x : Fin 4, C4.Reachable 0 x from (h0 u).symm.trans (h0 v)
  intro x
  fin_cases x
  · exact Reachable.refl 0
  · exact Adj.reachable (by decide : C4.Adj 0 1)
  · exact (Adj.reachable (by decide : C4.Adj 0 1)).trans (Adj.reachable (by decide : C4.Adj 1 2))
  · exact Adj.reachable (by decide : C4.Adj 0 3)

private lemma C4_parity {u v : Fin 4} (h : C4.Adj u v) : u.val % 2 ≠ v.val % 2 := by
  rcases h with h | h
  · have hv : u = 1 + v := eq_add_of_sub_eq h
    subst hv
    have := v.isLt
    change (1 + v.val) % 4 % 2 ≠ v.val % 2
    omega
  · have hu : v = 1 + u := eq_add_of_sub_eq h
    subst hu
    have := u.isLt
    change u.val % 2 ≠ (1 + u.val) % 4 % 2
    omega

private lemma C4_isLocally_P : OMA.S_mo_251557.IsLocally P C4 := by
  intro v
  have hv1 : v + 1 ∈ C4.neighborSet v := by
    show C4.Adj v (v + 1)
    right
    simp
  have hv3 : v - 1 ∈ C4.neighborSet v := by
    show C4.Adj v (v - 1)
    left
    simp
  have hmem_cases : ∀ x : C4.neighborSet v, x.1 = v + 1 ∨ x.1 = v - 1 := by
    intro ⟨x, hx⟩
    rcases hx with h | h
    · right
      exact eq_sub_of_add_eq' (eq_add_of_sub_eq h).symm
    · left
      exact (eq_add_of_sub_eq h).trans (add_comm 1 v)
  have hne : v + 1 ≠ v - 1 := by
    intro h
    have h2 : (1 : Fin 4) = -1 := by
      have := congrArg (fun t => t - v) h
      simpa [sub_eq_add_neg, add_assoc] using this
    exact (by decide : (1 : Fin 4) ≠ -1) h2
  have hno_edge : ∀ x y : C4.neighborSet v, ¬ C4.Adj x.1 y.1 := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have h1 := C4_parity hx
    have h2 := C4_parity hy
    have h3 := C4_parity hxy
    dsimp at h3
    omega
  refine ⟨{
    toFun := fun x => if x.1 = v + 1 then 0 else 1
    invFun := fun i => if i = 0 then ⟨v + 1, hv1⟩ else ⟨v - 1, hv3⟩
    left_inv := by
      intro x
      rcases hmem_cases x with h | h
      · apply Subtype.ext
        simp [h]
      · apply Subtype.ext
        simp [h, hne.symm]
    right_inv := by
      intro i
      fin_cases i
      · simp
      · simp [hne.symm]
    map_rel_iff' := by
      intro x y
      simp only [bot_adj]
      exact ⟨False.elim, hno_edge x y⟩
  }⟩

private lemma C4_triangle_free (u v w : Fin 4) :
    C4.Adj u v → C4.Adj v w → C4.Adj w u → False := by
  intro h1 h2 h3
  have p1 := C4_parity h1
  have p2 := C4_parity h2
  have p3 := C4_parity h3
  omega

private lemma C4_not_isPancyclic : ¬ OMA.S_mo_251557.IsPancyclic C4 := by
  intro hpan
  obtain ⟨u, c, _, hlen⟩ := hpan 3 (le_refl 3) (by decide)
  cases c with
  | nil => simp at hlen
  | cons h1 c1 =>
    cases c1 with
    | nil => simp at hlen
    | cons h2 c2 =>
      cases c2 with
      | nil => simp at hlen
      | cons h3 c3 =>
        cases c3 with
        | nil => exact C4_triangle_free _ _ _ h1 h2 h3
        | cons _ _ => simp at hlen

end OMA.Mo251557Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251557.main) := by
  intro hmain
  have hham :
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        G.Connected → 3 ≤ Fintype.card V → OMA.S_mo_251557.IsLocally OMA.Mo251557Disproof.P G →
        G.IsHamiltonian := by
    intro V _ _ G hconn hcard hloc
    exact OMA.Mo251557Disproof.isHamiltonian_of_two_neighbors G hconn hcard
      (OMA.Mo251557Disproof.two_neighbors_of_isLocally_P hloc)
  have hpan := hmain OMA.Mo251557Disproof.P OMA.Mo251557Disproof.P_isGraphProperty hham
    (Fin 4) OMA.Mo251557Disproof.C4 OMA.Mo251557Disproof.C4_connected (by decide)
    OMA.Mo251557Disproof.C4_isLocally_P
  exact OMA.Mo251557Disproof.C4_not_isPancyclic hpan
