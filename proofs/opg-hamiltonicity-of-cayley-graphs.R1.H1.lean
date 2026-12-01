import OMAReductions.R_opg_hamiltonicity_of_cayley_graphs_R1

-- Step opg-hamiltonicity-of-cayley-graphs.R1.H1: hypothesis H1 of reduction opg-hamiltonicity-of-cayley-graphs.R1
-- Credit: @benfavre
-- H1 := ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], 3 ≤ Fintype.card G →     (Fintype.card G).Prime →     ∀ S : Set G, Subgroup.closure S = ⊤ → (OMA.S_opg_hamiltonicity_of_cayley_graphs.cayley S).IsHamiltonian

theorem OMA.solution : OMA.R_opg_hamiltonicity_of_cayley_graphs_R1.H1 := by
  unfold OMA.R_opg_hamiltonicity_of_cayley_graphs_R1.H1
  intro G _ _ _ h3 hp S hS
  -- a nontrivial element of S
  obtain ⟨s, hsS, hs1⟩ : ∃ s ∈ S, s ≠ 1 := by
    by_contra h
    push Not at h
    have : S ⊆ {1} := fun x hx => h x hx
    have h2 : Subgroup.closure S = ⊥ := by
      rw [Subgroup.closure_eq_bot_iff]; exact this
    rw [h2] at hS
    have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    exact bot_ne_top hS
  set n := Fintype.card G with hn
  have hord : orderOf s = n := by
    have hd : orderOf s ∣ n := orderOf_dvd_card
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hs1
    · exact h
  have hadj : ∀ a : G, (OMA.S_opg_hamiltonicity_of_cayley_graphs.cayley S).Adj a (a * s) := by
    intro a
    simp only [OMA.S_opg_hamiltonicity_of_cayley_graphs.cayley, SimpleGraph.fromRel_adj]
    refine ⟨by simpa using hs1, Or.inl (by simpa using hsS)⟩
  -- path through s^0 .. s^k
  let P : (k : ℕ) → (OMA.S_opg_hamiltonicity_of_cayley_graphs.cayley S).Walk 1 (s ^ k) := fun k => Nat.rec (motive := fun k => (OMA.S_opg_hamiltonicity_of_cayley_graphs.cayley S).Walk 1 (s ^ k))
    (SimpleGraph.Walk.nil.copy rfl (pow_zero s).symm) (fun k w => w.concat (by rw [pow_succ]; exact hadj _)) k
  have hsupp : ∀ k, (P k).support = (List.range (k + 1)).map (s ^ ·) := by
    intro k
    induction k with
    | zero => simp [P]
    | succ k ih =>
      change ((P k).concat _).support = _
      rw [SimpleGraph.Walk.support_concat, ih, show List.range (k+1+1) = List.range (k+1) ++ [k+1] from List.range_succ, List.map_append]
      rfl
  have hedges : ∀ k, ∀ e ∈ (P k).edges, ∃ i < k, e = s(s ^ i, s ^ (i + 1)) := by
    intro k
    induction k with
    | zero => intro e he; simp [P] at he
    | succ k ih =>
      intro e he
      change e ∈ ((P k).concat _).edges at he
      rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨i, hi, rfl⟩ := ih e he; exact ⟨i, by omega, rfl⟩
      · simp at he; exact ⟨k, by omega, he⟩
  have hinj : ∀ i j, i < n → j < n → s ^ i = s ^ j → i = j := by
    intro i j hi hj h
    exact pow_injOn_Iio_orderOf (by rw [hord]; exact hi) (by rw [hord]; exact hj) h
  have hpath : ∀ k, k < n → (P k).IsPath := by
    intro k hk
    rw [SimpleGraph.Walk.isPath_def, hsupp]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj h
    simp at hi hj
    exact hinj i j (by omega) (by omega) h
  have hn1 : n - 1 + 1 = n := by omega
  have hsn : s ^ n = 1 := by rw [← hord]; exact pow_orderOf_eq_one s
  have hlast : s ^ (n - 1) * s = 1 := by rw [← pow_succ, hn1, hsn]
  have hA : (OMA.S_opg_hamiltonicity_of_cayley_graphs.cayley S).Adj 1 (s ^ (n - 1)) := by
    have := hadj (s ^ (n - 1)); rw [hlast] at this; exact this.symm
  intro _
  refine ⟨1, SimpleGraph.Walk.cons hA (P (n - 1)).reverse, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq,
    SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨⟨(hpath _ (by omega)).reverse, ?_⟩, ?_⟩
  · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
    intro he
    obtain ⟨i, hi, he⟩ := hedges _ _ he
    rw [Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hinj 0 i (by omega) (by omega) (by simpa using h1)
      subst this
      have := hinj (n-1) 1 (by omega) (by omega) (by simpa using h2)
      omega
    · have := hinj 0 (i+1) (by omega) (by omega) (by simpa using h1)
      omega
  · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
    have : ∀ k, (P k).length = k := by
      intro k; induction k with
      | zero => simp [P]
      | succ k ih => change ((P k).concat _).length = _; rw [SimpleGraph.Walk.length_concat, ih]
    rw [this]; omega

