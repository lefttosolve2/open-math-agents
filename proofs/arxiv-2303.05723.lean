import OMAStatements.S_arxiv_2303_05723

open OMA.S_arxiv_2303_05723

private lemma adj_mem_K_of_not_mem_K {V : Type} (G : SimpleGraph V) (K : Set V)
    (hK_indep : ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, ¬ G.Adj x y) {u w : V} (hu : u ∉ K) (hadj : G.Adj u w) :
    w ∈ K := by
  by_contra hw
  exact hK_indep u hu w hw hadj

private lemma exists_K_neighbor {V : Type} (G : SimpleGraph V) (hG : G.Connected)
    (K : Set V) (hK_indep : ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, ¬ G.Adj x y) {v0 u : V} (hv0 : v0 ∈ K)
    (hu : u ∉ K) : ∃ w ∈ K, G.Adj u w := by
  have hne : u ≠ v0 := fun h => hu (h ▸ hv0)
  obtain ⟨p⟩ := hG u v0
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj _ => exact ⟨_, adj_mem_K_of_not_mem_K G K hK_indep hu hadj, hadj⟩

private lemma walk_end_mem_edges {V : Type} {T : SimpleGraph V} {p0 b : V}
    (huniq : ∀ w, T.Adj b w → w = p0) :
    ∀ {a : V} (p : T.Walk a b), a ≠ b → s(p0, b) ∈ p.edges := by
  intro a p hne
  induction p with
  | nil => exact absurd rfl hne
  | @cons x y z hxy rest ih =>
    by_cases hyz : y = z
    · subst hyz
      have hxp : x = p0 := huniq x hxy.symm
      subst hxp
      simp
    · exact List.mem_cons_of_mem _ (ih huniq hyz)

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_05723.main := by
  classical
  intro V _ G hG ⟨K, hK_clique, hK_indep⟩
  by_cases hK_empty : K.Nonempty
  · obtain ⟨v0, hv0⟩ := hK_empty
    have hex : ∀ u : V, u ∉ K → ∃ w : V, w ∈ K ∧ G.Adj u w :=
      fun u hu => exists_K_neighbor G hG K hK_indep hv0 hu
    let f : V → V := fun u => if hu : u ∈ K then v0 else Classical.choose (hex u hu)
    have hf_mem : ∀ u, f u ∈ K := by
      intro u
      by_cases hu : u ∈ K
      · simp [f, hu, hv0]
      · simp [f, hu, (Classical.choose_spec (hex u hu)).1]
    have hf_adj : ∀ u, u ∉ K → G.Adj u (f u) := by
      intro u hu
      simpa [f, hu] using (Classical.choose_spec (hex u hu)).2
    let T : SimpleGraph V :=
      { Adj := fun x y =>
          (x ∈ K ∧ x ≠ v0 ∧ y = v0) ∨
          (y ∈ K ∧ y ≠ v0 ∧ x = v0) ∨
          (x ∉ K ∧ y = f x) ∨
          (y ∉ K ∧ x = f y)
        symm := ⟨fun x y h => by
          rcases h with h1 | h2 | h3 | h4
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h2
          · exact Or.inr (Or.inr (Or.inr h3))
          · exact Or.inr (Or.inr (Or.inl h4))⟩
        loopless := ⟨fun x h => by
          rcases h with ⟨_, hne, hve⟩ | ⟨_, hne, hve⟩ | ⟨hx, hfx⟩ | ⟨hx, hfx⟩
          · exact hne hve
          · exact hne hve
          · exact hx (hfx ▸ hf_mem x)
          · exact hx (hfx ▸ hf_mem x)⟩ }
    have hTG : T ≤ G := by
      intro x y h
      rcases h with ⟨hx, hne, rfl⟩ | ⟨hy, hne, rfl⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩
      · exact hK_clique hx hv0 hne
      · exact hK_clique hv0 hy hne.symm
      · exact hf_adj x hx
      · exact (hf_adj y hy).symm
    have hT_reach_v0 : ∀ x : V, T.Reachable x v0 := by
      intro x
      by_cases hx : x ∈ K
      · by_cases hxv0 : x = v0
        · subst hxv0; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable (Or.inl ⟨hx, hxv0, rfl⟩)
      · have h1 : T.Adj x (f x) := Or.inr (Or.inr (Or.inl ⟨hx, rfl⟩))
        have hfx : f x ∈ K := hf_mem x
        by_cases hfx0 : f x = v0
        · rw [hfx0] at h1; exact h1.reachable
        · exact h1.reachable.trans (SimpleGraph.Adj.reachable (Or.inl ⟨hfx, hfx0, rfl⟩))
    have hT_conn : T.Connected := by
      have : Nonempty V := hG.nonempty
      exact ⟨fun x y => (hT_reach_v0 x).trans (hT_reach_v0 y).symm⟩
    have hT_leaf : ∀ {u w : V}, u ∉ K → T.Adj u w → w = f u := by
      intro u w hu h
      rcases h with ⟨hx, _, _⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨hw, hux⟩
      · exact absurd hx hu
      · exact absurd hv0 hu
      · rfl
      · exact absurd (hux ▸ hf_mem w) hu
    have hT_in_K : ∀ {x y : V}, x ∈ K → y ∈ K → T.Adj x y → x = v0 ∨ y = v0 := by
      intro x y hx hy h
      rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨hx', _⟩ | ⟨hy', _⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact absurd hx hx'
      · exact absurd hy hy'
    have hT_acyc : T.IsAcyclic := by
      intro v c hc
      have h_no_leaf : ∀ u ∈ c.support, u ∈ K := by
        intro u hu
        by_contra huK
        have huniq : ∀ w, T.Adj u w → w = f u := fun w hw => hT_leaf huK hw
        by_cases huv : u = v
        · subst huv
          cases c with
          | nil => exact hc.ne_nil rfl
          | @cons _ y _ hvy rest =>
            have hy_eq : y = f u := huniq y hvy
            subst hy_eq
            have hne_fu : f u ≠ u := fun h => huK (h ▸ hf_mem u)
            have hmem : s(f u, u) ∈ rest.edges :=
              walk_end_mem_edges huniq rest hne_fu
            have hnodup : (s(u, f u) :: rest.edges).Nodup := hc.edges_nodup
            rw [List.nodup_cons] at hnodup
            exact hnodup.1 (Sym2.eq_swap ▸ hmem)
        · let p₁ := c.takeUntil u hu
          let p₂ := c.dropUntil u hu
          have hp1_ne : v ≠ u := fun h => huv h.symm
          have hmem1 : s(f u, u) ∈ p₁.edges :=
            walk_end_mem_edges huniq p₁ hp1_ne
          have hmem2 : s(u, f u) ∈ p₂.edges := by
            cases p₂ with
            | nil => exact absurd rfl huv
            | @cons _ w _ huw _ =>
              have hw_eq : w = f u := huniq w huw
              subst hw_eq
              simp
          have hconcat : p₁.append p₂ = c := SimpleGraph.Walk.take_spec c hu
          have hedges : c.edges = p₁.edges ++ p₂.edges := by
            rw [← hconcat, SimpleGraph.Walk.edges_append]
          have hnodup := hc.edges_nodup
          rw [hedges, List.nodup_append] at hnodup
          exact hnodup.2.2 _ hmem1 _ hmem2 Sym2.eq_swap
      have h3 : 3 ≤ c.length := hc.three_le_length
      cases c with
      | nil => simp at h3
      | @cons _ x _ hvx c1 =>
        cases c1 with
        | nil => simp at h3
        | @cons _ y _ hxy c2 =>
          cases c2 with
          | nil => simp at h3
          | @cons _ z _ hyz c3 =>
            have hvK : v ∈ K := h_no_leaf v (by simp)
            have hxK : x ∈ K := h_no_leaf x (by simp)
            have hyK : y ∈ K := h_no_leaf y (by simp)
            have hzK : z ∈ K := h_no_leaf z (by simp)
            by_cases hvv0 : v = v0
            · have hx_ne : x ≠ v0 := hvv0 ▸ hvx.ne.symm
              rcases hT_in_K hxK hyK hxy with hx0 | hy0
              · exact hx_ne hx0
              · subst hvv0 hy0
                have hnodup := hc.edges_nodup
                simp [Sym2.eq_swap] at hnodup
            · rcases hT_in_K hvK hxK hvx with hv0' | hx0
              · exact hvv0 hv0'
              · have hy_ne : y ≠ v0 := hx0 ▸ hxy.ne.symm
                rcases hT_in_K hyK hzK hyz with hy0 | hz0
                · exact hy_ne hy0
                · have hnodup := hc.support_nodup
                  simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnodup
                  exact hnodup.1 (List.mem_cons_of_mem _ (hx0.symm ▸ hz0 ▸ c3.start_mem_support))
    have hwalk_K : ∀ a ∈ K, ∀ b ∈ K, ∃ p : T.Walk a b, p.length ≤ 2 := by
      intro a ha b hb
      by_cases hav0 : a = v0
      · by_cases hbv0 : b = v0
        · subst hav0 hbv0; exact ⟨.nil, by simp⟩
        · subst hav0
          exact ⟨.cons (Or.inr (Or.inl ⟨hb, hbv0, rfl⟩)) .nil, by simp⟩
      · by_cases hbv0 : b = v0
        · subst hbv0
          exact ⟨.cons (Or.inl ⟨ha, hav0, rfl⟩) .nil, by simp⟩
        · exact ⟨.cons (Or.inl ⟨ha, hav0, rfl⟩)
            (.cons (Or.inr (Or.inl ⟨hb, hbv0, rfl⟩)) .nil), by simp⟩
    refine ⟨T, hTG, ⟨hT_conn, hT_acyc⟩, fun x y hxy => ?_⟩
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · obtain ⟨p, hp⟩ := hwalk_K x hx y hy
      exact le_trans (SimpleGraph.dist_le p) (by omega)
    · obtain ⟨p, hp⟩ := hwalk_K x hx (f y) (hf_mem y)
      have hadj : T.Adj (f y) y := Or.inr (Or.inr (Or.inr ⟨hy, rfl⟩))
      let q : T.Walk x y := p.concat hadj
      exact le_trans (SimpleGraph.dist_le q) (by simp [q]; omega)
    · obtain ⟨p, hp⟩ := hwalk_K (f x) (hf_mem x) y hy
      have hadj : T.Adj x (f x) := Or.inr (Or.inr (Or.inl ⟨hx, rfl⟩))
      let q : T.Walk x y := .cons hadj p
      exact le_trans (SimpleGraph.dist_le q) (by simp [q]; omega)
    · exact absurd hxy (hK_indep x hx y hy)
  · have hno_edge : ∀ x y : V, ¬ G.Adj x y := by
      intro x y
      exact hK_indep x (fun hx => hK_empty ⟨x, hx⟩) y (fun hy => hK_empty ⟨y, hy⟩)
    have hsub : Subsingleton V := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨p⟩ := hG x y
      cases p with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (hno_edge _ _)
    have : Nonempty V := hG.nonempty
    refine ⟨⊥, bot_le, ?_, fun x y hxy => absurd hxy (hno_edge x y)⟩
    refine ⟨⟨fun x y => by rw [Subsingleton.elim x y]⟩, fun v c hc => ?_⟩
    have h3 := hc.three_le_length
    cases c with
    | nil => simp at h3
    | cons hadj _ => exact hadj
