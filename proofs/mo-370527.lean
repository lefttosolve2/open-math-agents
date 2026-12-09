import OMAStatements.S_mo_370527

open OMA.S_mo_370527 Finset SimpleGraph

private theorem connected_union {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {C Z : Finset V} (hC : (H.induce (C : Set V)).Connected)
    (hZ : ∀ z ∈ Z, ∃ c ∈ C, H.Adj z c) :
    (H.induce ((C ∪ Z : Finset V) : Set V)).Connected := by
  let f := (H.induceHomOfLE (s := (C : Set V)) (s' := ((C ∪ Z : Finset V) : Set V))
    (by intro x hx; exact mem_union_left _ hx)).toHom
  obtain ⟨r⟩ := hC.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨f r, ?_⟩
  intro x
  by_cases hx : x.val ∈ C
  · exact (hC r ⟨x.val,hx⟩).map f
  · have hxZ : x.val ∈ Z := (mem_union.mp x.property).resolve_left hx
    obtain ⟨c,hc,hxc⟩ := hZ _ hxZ
    have hadj : (H.induce ((C ∪ Z : Finset V) : Set V)).Adj (f ⟨c,hc⟩) x := hxc.symm
    exact ((hC r ⟨c,hc⟩).map f).trans hadj.reachable

private theorem connected_insert {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {C : Finset V} (hC : (H.induce (C : Set V)).Connected)
    {x y : V} (hy : y ∈ C) (hxy : H.Adj x y) :
    (H.induce ((insert x C : Finset V) : Set V)).Connected := by
  have h : ∀ z ∈ ({x} : Finset V), ∃ c ∈ C, H.Adj z c := by
    intro z hz
    rw [mem_singleton.mp hz]
    exact ⟨y,hy,hxy⟩
  have he : C ∪ ({x} : Finset V) = insert x C := by
    ext z
    simp
  rw [← he]
  exact connected_union hC h

private structure Growth {V : Type*} (H : SimpleGraph V) where
  core : Finset V
  visited : Finset V
  marked : Finset V
  connected : (H.induce (core : Set V)).Connected
  core_visited : core ⊆ visited
  marked_visited : marked ⊆ visited
  marked_outside : ∀ x ∈ marked, x ∉ core
  attached : ∀ x ∈ visited, x ∉ core → ∃ c ∈ core, H.Adj x c
  sealed : ∀ x ∈ marked, ∀ y, H.Adj x y → y ∈ visited
  budget : 3 * core.card ≤ 2 * visited.card + marked.card + 1

private theorem Growth.extend {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    (P : Growth H) (C U D : Finset V)
    (hC : P.core ⊆ C) (hU : P.visited ⊆ U)
    (hc : (H.induce (C : Set V)).Connected)
    (hCU : C ⊆ U) (hDU : D ⊆ U) (hDC : ∀ x ∈ D, x ∉ C)
    (hnew : ∀ x ∈ U, x ∉ P.visited → x ∉ C → ∃ c ∈ C, H.Adj x c)
    (hseal : ∀ x ∈ D, x ∉ P.marked → ∀ y, H.Adj x y → y ∈ U)
    (hbudget : 3 * C.card ≤ 2 * U.card + D.card + 1)
    (hmore : P.visited.card < U.card) :
    ∃ Q : Growth H, P.visited.card < Q.visited.card := by
  refine ⟨⟨C,U,D,hc,hCU,hDU,hDC,?_,?_,hbudget⟩, hmore⟩
  · intro x hx hxC
    by_cases hold : x ∈ P.visited
    · obtain ⟨c,hc,hxc⟩ := P.attached x hold (fun hp => hxC (hC hp))
      exact ⟨c,hC hc,hxc⟩
    · exact hnew x hx hold hxC
  · intro x hx y hxy
    by_cases hold : x ∈ P.marked
    · exact hU (P.sealed x hold y hxy)
    · exact hseal x hx hold y hxy

private theorem connected_crosses {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hH : H.Connected) (U : Finset V)
    (hU : U.Nonempty) (hfull : U ≠ univ) :
    ∃ v ∈ U, ∃ w ∉ U, H.Adj v w := by
  obtain ⟨a,ha⟩ := hU
  obtain ⟨b,hb⟩ : ∃ b, b ∉ U := by
    by_contra! h
    exact hfull (eq_univ_of_forall h)
  obtain ⟨p⟩ := hH a b
  obtain ⟨⟨⟨v,w⟩,hvw⟩, -, hv, hw⟩ := p.exists_boundary_dart (U : Set V) ha hb
  exact ⟨v,hv,w,hw,hvw⟩

private theorem growth_step {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hH : H.Connected)
    (hdeg : ∀ v, 4 ≤ (H.neighborSet v).ncard)
    (P : Growth H) (hfull : P.visited ≠ univ) :
    ∃ Q : Growth H, P.visited.card < Q.visited.card := by
  classical
  by_cases hc : ∃ c ∈ P.core, ∃ w ∉ P.visited, H.Adj c w
  · obtain ⟨c,hc,w,hw,hcw⟩ := hc
    refine P.extend P.core (insert w P.visited) P.marked (Subset.rfl) (subset_insert _ _)
      P.connected ?_ ?_ P.marked_outside ?_ ?_ ?_ ?_
    · exact P.core_visited.trans (subset_insert _ _)
    · exact P.marked_visited.trans (subset_insert _ _)
    · intro x hx hxold _
      have he : x = w := (mem_insert.mp hx).resolve_right hxold
      exact ⟨c,hc,he.symm ▸ hcw.symm⟩
    · exact fun x hx hn => (hn hx).elim
    · rw [card_insert_of_notMem hw]
      have := P.budget
      omega
    · rw [card_insert_of_notMem hw]
      omega
  push Not at hc
  by_cases ht : ∃ v ∈ P.visited, v ∉ P.core ∧ ∃ x y, x ∉ P.visited ∧ y ∉ P.visited ∧
      x ≠ y ∧ H.Adj v x ∧ H.Adj v y
  · obtain ⟨v,hv,hvC,x,y,hx,hy,hxy,hvx,hvy⟩ := ht
    obtain ⟨c,hcC,hvc⟩ := P.attached v hv hvC
    have hvD : v ∉ P.marked := fun hd => hx (P.sealed v hd x hvx)
    have hcard : (insert x (insert y P.visited)).card = P.visited.card + 2 := by
      rw [card_insert_of_notMem (by simp [hxy,hx]), card_insert_of_notMem hy]
    refine P.extend (insert v P.core) (insert x (insert y P.visited)) P.marked
      (subset_insert _ _) ((subset_insert _ _).trans (subset_insert _ _))
      (connected_insert P.connected hcC hvc) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simp [hv]
      · simp [P.core_visited hz]
    · intro z hz
      simp [P.marked_visited hz]
    · intro z hz
      have hne : z ≠ v := fun he => hvD (he ▸ hz)
      simp [hne, P.marked_outside z hz]
    · intro z hz hzold _
      have he : z = x ∨ z = y := by simpa [hzold] using hz
      rcases he with rfl | rfl
      · exact ⟨v, by simp, hvx.symm⟩
      · exact ⟨v, by simp, hvy.symm⟩
    · exact fun z hz hn => (hn hz).elim
    · rw [card_insert_of_notMem hvC, hcard]
      have := P.budget
      omega
    · rw [hcard]
      omega
  have huniq {v x y : V} (hv : v ∈ P.visited) (hvC : v ∉ P.core)
      (hx : x ∉ P.visited) (hy : y ∉ P.visited)
      (hvx : H.Adj v x) (hvy : H.Adj v y) : x = y := by
    by_contra hne
    exact ht ⟨v,hv,hvC,x,y,hx,hy,hne,hvx,hvy⟩
  obtain ⟨r⟩ := P.connected.nonempty
  obtain ⟨v,hv,w,hw,hvw⟩ := connected_crosses hH P.visited
    ⟨r.val,P.core_visited r.property⟩ hfull
  have hvC : v ∉ P.core := fun hvC => hc v hvC w hw hvw
  obtain ⟨c,hcC,hvc⟩ := P.attached v hv hvC
  have hvD : v ∉ P.marked := fun hd => hw (P.sealed v hd w hvw)
  have hwC : w ∉ P.core := fun hp => hw (P.core_visited hp)
  have hwv : w ≠ v := hvw.ne.symm
  have hc' := connected_insert P.connected hcC hvc
  by_cases ht' : ∃ x y, x ∉ P.visited ∧ y ∉ P.visited ∧ x ≠ y ∧ H.Adj w x ∧ H.Adj w y
  · obtain ⟨x,y,hx,hy,hxy,hwx,hwy⟩ := ht'
    have hxw : x ≠ w := hwx.ne.symm
    have hyw : y ≠ w := hwy.ne.symm
    have hcard : (insert x (insert y (insert w P.visited))).card = P.visited.card + 3 := by
      rw [card_insert_of_notMem (by simp [hxy,hxw,hx]),
        card_insert_of_notMem (by simp [hyw,hy]), card_insert_of_notMem hw]
    have hcore : (insert w (insert v P.core)).card = P.core.card + 2 := by
      rw [card_insert_of_notMem (by simp [hwv,hwC]), card_insert_of_notMem hvC]
    refine P.extend (insert w (insert v P.core)) (insert x (insert y (insert w P.visited)))
      P.marked ((subset_insert _ _).trans (subset_insert _ _))
      ((subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _)))
      (connected_insert hc' (by simp) hvw.symm) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simp
      rcases mem_insert.mp hz with rfl | hz
      · simp [hv]
      · simp [P.core_visited hz]
    · intro z hz
      simp [P.marked_visited hz]
    · intro z hz
      have hne₁ : z ≠ w := fun he => hw (P.marked_visited (he ▸ hz))
      have hne₂ : z ≠ v := fun he => hvD (he ▸ hz)
      simp [hne₁,hne₂,P.marked_outside z hz]
    · intro z hz hzold hzC
      have hzw : z ≠ w := fun he => hzC (he ▸ mem_insert_self _ _)
      have he : z = x ∨ z = y := by simpa [hzold,hzw] using hz
      rcases he with rfl | rfl
      · exact ⟨w, by simp, hwx.symm⟩
      · exact ⟨w, by simp, hwy.symm⟩
    · exact fun z hz hn => (hn hz).elim
    · rw [hcore,hcard]
      have := P.budget
      omega
    · rw [hcard]
      omega
  have htwo : 1 < ((H.neighborFinset w).erase v).card := by
    rw [card_erase_of_mem ((H.mem_neighborFinset w v).mpr hvw.symm)]
    have hd := hdeg w
    rw [Set.ncard_eq_toFinset_card', ← H.neighborFinset_def] at hd
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp htwo
  have ha' := mem_erase.mp ha
  have hb' := mem_erase.mp hb
  have hwa := (H.mem_neighborFinset w a).mp ha'.2
  have hwb := (H.mem_neighborFinset w b).mp hb'.2
  obtain ⟨z,hz,hzv,hwz⟩ : ∃ z ∈ P.visited, z ≠ v ∧ H.Adj w z := by
    by_cases h : a ∈ P.visited
    · exact ⟨a,h,ha'.1,hwa⟩
    · have hbU : b ∈ P.visited := by
        by_contra hbU
        exact ht' ⟨a,b,h,hbU,hab,hwa,hwb⟩
      exact ⟨b,hbU,hb'.1,hwb⟩
  have hzD : z ∉ P.marked := fun hd => hw (P.sealed z hd w hwz.symm)
  have hzC : z ∉ P.core := fun hzc => hc z hzc w hw hwz.symm
  refine P.extend (insert v P.core) (insert w P.visited) (insert z P.marked)
    (subset_insert _ _) (subset_insert _ _) hc' ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp [hv]
    · simp [P.core_visited hx]
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp [hz]
    · simp [P.marked_visited hx]
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp [hzv,hzC]
    · have hne : x ≠ v := fun he => hvD (he ▸ hx)
      simp [hne,P.marked_outside x hx]
  · intro x hx hxold _
    have he : x = w := (mem_insert.mp hx).resolve_right hxold
    exact ⟨v, by simp, he.symm ▸ hvw.symm⟩
  · intro x hx hxold y hxy
    have he : x = z := (mem_insert.mp hx).resolve_right hxold
    subst x
    by_cases hy : y ∈ P.visited
    · simp [hy]
    · have hey := huniq hz hzC hy hw hxy hwz.symm
      simp [hey]
  · rw [card_insert_of_notMem hvC, card_insert_of_notMem hw, card_insert_of_notMem hzD]
    have := P.budget
    omega
  · rw [card_insert_of_notMem hw]
    omega

private def initial_core {V : Type*} [DecidableEq V] (H : SimpleGraph V) (r : V) :
    Growth H := by
  refine ⟨{r},{r},∅,?_,Subset.rfl,empty_subset _,?_,?_,?_,by simp⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨r,by simp⟩, ?_⟩
    intro x
    have hx : x.val = r := mem_singleton.mp x.property
    have he : x = ⟨r,by simp⟩ := Subtype.ext hx
    rw [he]
  · simp
  · exact fun x hx hn => (hn hx).elim
  · simp

private theorem complete_growth {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hH : H.Connected) (hdeg : ∀ v, 4 ≤ (H.neighborSet v).ncard)
    (P : Growth H) : ∃ Q : Growth H, Q.visited = univ := by
  have go (n : ℕ) : ∀ P : Growth H, Fintype.card V - P.visited.card = n →
      ∃ Q : Growth H, Q.visited = univ := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hP
      by_cases h : P.visited = univ
      · exact ⟨P,h⟩
      · obtain ⟨Q,hQ⟩ := growth_step hH hdeg P h
        exact ih _ (by have := Q.visited.card_le_univ; omega) Q rfl
  exact go _ P rfl

private theorem opposite_color (a b k : Fin 2) : a ≠ k → a ≠ b → b = k := by
  revert a b k
  decide

private theorem opposite_one (a : Fin 2) : a ≠ 1 ↔ a = 0 := by
  revert a
  decide

theorem OMA.solution : type_of% @OMA.S_mo_370527.main := by
  classical
  intro V _ G H hG hGH _ hdeg
  obtain ⟨r⟩ := hG.nonempty
  have hN : 2 ≤ Fintype.card V := by
    have hd := hdeg r
    rw [Set.ncard_eq_toFinset_card', ← H.neighborFinset_def] at hd
    have := (H.neighborFinset r).card_le_univ
    omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨P,hfull⟩ := complete_growth (hG.mono hGH) hdeg (initial_core H r)
  let L := P.visited \ P.core
  have hL : L.card + P.core.card = Fintype.card V := by
    rw [← card_univ, ← hfull]
    exact card_sdiff_add_card_eq_card P.core_visited
  have hD : P.marked.card ≤ L.card := card_le_card fun x hx =>
    mem_sdiff.mpr ⟨P.marked_visited hx,P.marked_outside x hx⟩
  have hlarge : Fintype.card V ≤ 8 * L.card := by
    have hp := P.budget
    rw [hfull,card_univ] at hp
    omega
  obtain ⟨T,hTG,hT⟩ := hG.exists_isTree_le
  obtain ⟨col⟩ := hT.colorable_two
  let Q (k : Fin 2) := L.filter fun x => col x ≠ k
  have hsplit : (Q 1).card + (Q 0).card = L.card := by
    simpa only [Q, opposite_one] using card_filter_add_card_filter_not
      (s := L) (fun x => col x = 0)
  obtain ⟨k,hk⟩ : ∃ k : Fin 2, L.card ≤ 2 * (Q k).card := by
    by_cases h : (Q 0).card ≤ (Q 1).card
    · exact ⟨1,by omega⟩
    · exact ⟨0,by omega⟩
  let Z := L.filter fun x => col x = k
  let S := P.core ∪ Z
  have hZ : ∀ z ∈ Z, ∃ c ∈ P.core, H.Adj z c := by
    intro z hz
    obtain ⟨hzU,hzC⟩ := mem_sdiff.mp (mem_filter.mp hz).1
    exact P.attached z hzU hzC
  refine ⟨S,connected_union P.connected hZ,?_⟩
  have hsubset : Q k ⊆ boundary G S := by
    intro x hx
    obtain ⟨hxL,hxcol⟩ := mem_filter.mp hx
    have hxC := (mem_sdiff.mp hxL).2
    have hxZ : x ∉ Z := fun hh => hxcol (mem_filter.mp hh).2
    obtain ⟨y,hxy⟩ := hT.connected.preconnected.exists_adj_of_nontrivial x
    have hycol := opposite_color _ _ _ hxcol (col.valid hxy)
    have hyU : y ∈ P.visited := by simp [hfull]
    have hyS : y ∈ S := by
      by_cases hyC : y ∈ P.core
      · exact mem_union_left _ hyC
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyU,hyC⟩,hycol⟩)
    have hxS : x ∉ S := by simp [S,hxC,hxZ]
    exact mem_filter.mpr ⟨mem_univ _,hxS,y,hyS,hTG hxy⟩
  have hcard := card_le_card hsubset
  omega
