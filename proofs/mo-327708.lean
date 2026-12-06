import OMAStatements.S_mo_327708

theorem OMA.solution : type_of% @OMA.S_mo_327708.main := by
  intro k A M V _ _ _ _ _ _ _ _ _ _ _diagram
  classical
  let G : SimpleGraph V := SimpleGraph.hasse V
  have htri : ∀ u v w : V, G.Adj u v → G.Adj u w → ¬ G.Adj v w := by
    intro u v w huv huw hvw
    rcases huv with huv | huv <;> rcases huw with huw | huw <;> rcases hvw with hvw | hvw
    · exact huw.2 huv.lt hvw.lt
    · exact huv.2 huw.lt hvw.lt
    · exact lt_irrefl u (huv.lt.trans (hvw.lt.trans huw.lt))
    · exact hvw.2 huw.lt huv.lt
    · exact hvw.2 huv.lt huw.lt
    · exact lt_irrefl v (huv.lt.trans (huw.lt.trans hvw.lt))
    · exact huv.2 hvw.lt huw.lt
    · exact huw.2 hvw.lt huv.lt
  refine ⟨?_, ?_, ?_⟩
  · have hdisj : ∀ u v : V, G.Adj u v → Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
      intro u v huv
      rw [Finset.disjoint_left]
      intro w hwu hwv
      rw [SimpleGraph.mem_neighborFinset] at hwu hwv
      exact htri u v w huv hwu hwv
    have hdeg_add : ∀ u v : V, G.Adj u v → G.degree u + G.degree v ≤ Fintype.card V := by
      intro u v huv
      rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
        ← Finset.card_union_of_disjoint (hdisj u v huv)]
      exact Finset.card_le_univ _
    have hsum_le : ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) ≤
        ∑ u : V, ∑ _v ∈ G.neighborFinset u, Fintype.card V :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv =>
        hdeg_add u v ((SimpleGraph.mem_neighborFinset G u v).mp hv)
    have hswap : ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v = ∑ v : V, G.degree v ^ 2 := by
      calc ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v
          = ∑ u : V, ∑ v : V, if G.Adj u v then G.degree v else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext v
              simp [SimpleGraph.mem_neighborFinset]
        _ = ∑ v : V, ∑ u : V, if G.Adj v u then G.degree v else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
              rw [G.adj_comm]
        _ = ∑ v : V, ∑ _u ∈ G.neighborFinset v, G.degree v := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext u
              simp [SimpleGraph.mem_neighborFinset]
        _ = ∑ v : V, G.degree v ^ 2 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, sq]
    have hlhs : ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) =
        2 * ∑ u : V, G.degree u ^ 2 := by
      simp_rw [Finset.sum_add_distrib]
      have hfirst : ∑ u : V, ∑ _v ∈ G.neighborFinset u, G.degree u = ∑ u : V, G.degree u ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, sq]
      rw [hfirst, hswap, two_mul]
    have hrhs : ∑ u : V, ∑ _v ∈ G.neighborFinset u, Fintype.card V =
        2 * (G.edgeFinset.card * Fintype.card V) := by
      have h1 : ∑ u : V, ∑ _v ∈ G.neighborFinset u, Fintype.card V =
          (∑ u : V, G.degree u) * Fintype.card V := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul]
      rw [h1, G.sum_degrees_eq_twice_card_edges, mul_assoc]
    have hsum_sq : ∑ u : V, G.degree u ^ 2 ≤ G.edgeFinset.card * Fintype.card V := by
      rw [hlhs, hrhs] at hsum_le
      exact Nat.le_of_mul_le_mul_left hsum_le (by norm_num : 0 < 2)
    have hcs_int : (∑ u : V, (G.degree u : ℤ)) ^ 2 ≤
        (Fintype.card V : ℤ) * ∑ u : V, (G.degree u : ℤ) ^ 2 := by
      simpa [Finset.card_univ] using
        (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
          (f := fun u : V => (G.degree u : ℤ)))
    have hcs : (∑ u : V, G.degree u) ^ 2 ≤ Fintype.card V * ∑ u : V, G.degree u ^ 2 := by
      exact_mod_cast hcs_int
    have h4 : 4 * G.edgeFinset.card ^ 2 ≤ Fintype.card V ^ 2 * G.edgeFinset.card := by
      have h1 : (2 * G.edgeFinset.card) ^ 2 ≤
          Fintype.card V * (G.edgeFinset.card * Fintype.card V) := by
        calc (2 * G.edgeFinset.card) ^ 2
            = (∑ u : V, G.degree u) ^ 2 := by rw [G.sum_degrees_eq_twice_card_edges]
          _ ≤ Fintype.card V * ∑ u : V, G.degree u ^ 2 := hcs
          _ ≤ Fintype.card V * (G.edgeFinset.card * Fintype.card V) :=
                Nat.mul_le_mul_left _ hsum_sq
      linarith
    change G.edgeSet.ncard ≤ Fintype.card V ^ 2 / 4
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rcases Nat.eq_zero_or_pos G.edgeFinset.card with h0 | hpos
    · rw [h0]
      exact Nat.zero_le _
    · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
      nlinarith
  · intro hss
    have : ComplementedLattice (Submodule A M) := hss.toComplementedLattice
    change G = ⊥
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    have hnot_lt : ∀ a b : V, ¬ a < b := by
      intro a b hab
      let L : LowerSet V := ⟨Set.Iic a, fun _ _ hle hx => hle.trans hx⟩
      obtain ⟨C', hC'⟩ := exists_isCompl (_diagram L)
      let C : LowerSet V := _diagram.symm C'
      have hinf : L ⊓ C = ⊥ := _diagram.injective (by
        rw [_diagram.map_inf, _diagram.map_bot, _diagram.apply_symm_apply]
        exact hC'.inf_eq_bot)
      have hsup : L ⊔ C = ⊤ := _diagram.injective (by
        rw [_diagram.map_sup, _diagram.map_top, _diagram.apply_symm_apply]
        exact hC'.sup_eq_top)
      have ha_not_C : a ∉ C := by
        intro haC
        have ha_mem : a ∈ (L ⊓ C : LowerSet V) := ⟨le_rfl, haC⟩
        rw [hinf] at ha_mem
        exact ha_mem
      have hb_mem : b ∈ (L ⊔ C : LowerSet V) := by
        rw [hsup]
        trivial
      rcases hb_mem with hbL | hbC
      · exact not_le_of_gt hab hbL
      · exact ha_not_C (C.lower hab.le hbC)
    rintro (huv | hvu)
    · exact hnot_lt u v huv.lt
    · exact hnot_lt v u hvu.lt
  · intro htop
    by_contra hgt
    push Not at hgt
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let u : V := e.symm ⟨0, by omega⟩
    let v : V := e.symm ⟨1, by omega⟩
    let w : V := e.symm ⟨2, by omega⟩
    have huv : u ≠ v := fun h => by
      have := congrArg Fin.val (e.symm.injective h)
      norm_num at this
    have huw : u ≠ w := fun h => by
      have := congrArg Fin.val (e.symm.injective h)
      norm_num at this
    have hvw : v ≠ w := fun h => by
      have := congrArg Fin.val (e.symm.injective h)
      norm_num at this
    have hadj_uv : G.Adj u v := by change (SimpleGraph.hasse V).Adj u v; rw [htop]; exact huv
    have hadj_uw : G.Adj u w := by change (SimpleGraph.hasse V).Adj u w; rw [htop]; exact huw
    have hadj_vw : G.Adj v w := by change (SimpleGraph.hasse V).Adj v w; rw [htop]; exact hvw
    exact htri u v w hadj_uv hadj_uw hadj_vw
