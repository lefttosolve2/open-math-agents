import OMAReductions.R_opg_hamiltonicity_of_cayley_graphs_R1

-- Credit: @dogaozden

open OMA.S_opg_hamiltonicity_of_cayley_graphs SimpleGraph in
theorem OMA.R_opg_hamiltonicity_of_cayley_graphs_R1.H1_holds : OMA.R_opg_hamiltonicity_of_cayley_graphs_R1.H1 := by
  intro G _ _ _ h3 hp S hS
  haveI : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨s, hsS, hs1⟩ : ∃ s ∈ S, s ≠ 1 := by
    by_contra h
    push_neg at h
    have hb : Subgroup.closure S = ⊥ := Subgroup.closure_eq_bot_iff.2 fun x hx => h x hx
    exact bot_ne_top (hb.symm.trans hS)
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card G = n + 3 := ⟨Fintype.card G - 3, by omega⟩
  have hord : orderOf s = n + 3 := by
    have hd : orderOf s ∣ Fintype.card G := orderOf_dvd_card
    rcases hp.eq_one_or_self_of_dvd _ hd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hs1
    · omega
  have hadj : ∀ a b : ℕ, b % (n + 3) = (a + 1) % (n + 3) → (cayley S).Adj (s ^ a) (s ^ b) := by
    intro a b hab
    have hb : s ^ b = s ^ a * s := by
      have e1 : s ^ b = s ^ (b % orderOf s) := by rw [pow_mod_orderOf]
      have e2 : s ^ (a + 1) = s ^ ((a + 1) % orderOf s) := by rw [pow_mod_orderOf]
      rw [e1, hord, hab, ← hord, ← e2, pow_succ]
    rw [cayley, SimpleGraph.fromRel_adj, hb]
    refine ⟨fun h => hs1 ?_, Or.inl (by simpa using hsS)⟩
    have h' : s ^ a * 1 = s ^ a * s := by simpa using h
    exact (mul_left_cancel h').symm
  let f : cycleGraph (n + 3) →g cayley S :=
    ⟨fun i => s ^ i.val, by
      intro u v huv
      rcases (cycleGraph_adj.1 huv) with h | h
      · have hu : u = 1 + v := sub_eq_iff_eq_add.1 h
        refine (hadj v.val u.val ?_).symm
        rw [hu, Fin.val_add]
        simp [Nat.add_comm]
      · have hv : v = 1 + u := sub_eq_iff_eq_add.1 h
        refine hadj u.val v.val ?_
        rw [hv, Fin.val_add]
        simp [Nat.add_comm]⟩
  have finj : Function.Injective f := by
    intro i j hij
    have hi : i.val ∈ Set.Iio (orderOf s) := by rw [hord]; exact i.isLt
    have hj : j.val ∈ Set.Iio (orderOf s) := by rw [hord]; exact j.isLt
    exact Fin.ext (pow_injOn_Iio_orderOf hi hj hij)
  intro _
  refine ⟨f 0, (cycleGraph.cycle n).map f, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  exact ⟨cycleGraph.isCycle_cycle.map finj, by rw [Walk.length_map, cycleGraph.length_cycle, hn]⟩
