import OMAStatements.S_mo_278401

open SimpleGraph

private def edgeColor (r n : ℕ) (hr : 1 ≤ r) (e : Sym2 (Fin n)) : Fin r :=
  Sym2.lift
    ⟨fun (u v : Fin n) =>
      ⟨((u.val + v.val) % (2 * r)) / 2,
        Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))⟩,
      fun u v => by simp [add_comm]⟩
    e

private lemma edgeColor_mk (r n : ℕ) (hr : 1 ≤ r) (u v : Fin n) :
    (edgeColor r n hr s(u, v)).val = ((u.val + v.val) % (2 * r)) / 2 := rfl

private lemma isAcyclic_of_nat_embed {V : Type*} (G : SimpleGraph V) (φ : V → ℕ)
    (hinj : Function.Injective φ)
    (hadj : ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) : G.IsAcyclic := by
  classical
  intro v w hw
  let S : Finset V := w.support.toFinset
  have hS : S.Nonempty := ⟨v, List.mem_toFinset.mpr w.start_mem_support⟩
  obtain ⟨m, hmS, hmmax⟩ := S.exists_max_image φ hS
  have hm_supp : m ∈ w.support := List.mem_toFinset.mp hmS
  have hcard : (w.toSubgraph.neighborSet m).ncard = 2 :=
    hw.ncard_neighborSet_toSubgraph_eq_two hm_supp
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp hcard
  have ha_sub : w.toSubgraph.Adj m a := by
    change a ∈ w.toSubgraph.neighborSet m
    rw [hset]
    simp
  have hb_sub : w.toSubgraph.Adj m b := by
    change b ∈ w.toSubgraph.neighborSet m
    rw [hset]
    simp
  have ha_adj : G.Adj m a := ha_sub.adj_sub
  have hb_adj : G.Adj m b := hb_sub.adj_sub
  have ha_supp : a ∈ w.support :=
    w.mem_verts_toSubgraph.mp (w.toSubgraph.edge_vert ha_sub.symm)
  have hb_supp : b ∈ w.support :=
    w.mem_verts_toSubgraph.mp (w.toSubgraph.edge_vert hb_sub.symm)
  have hma : φ a ≤ φ m := hmmax a (List.mem_toFinset.mpr ha_supp)
  have hmb : φ b ≤ φ m := hmmax b (List.mem_toFinset.mpr hb_supp)
  have h1 : φ m + 1 = φ a ∨ φ a + 1 = φ m := hadj m a ha_adj
  have h2 : φ m + 1 = φ b ∨ φ b + 1 = φ m := hadj m b hb_adj
  have hφeq : φ a = φ b := by omega
  exact hab (hinj hφeq)

private def shiftDist (r c u : ℕ) : ℕ :=
  if c ≤ u then u - c else 2 * r + u - c

private lemma shiftDist_lt {r c u : ℕ} (hc : c < r) (hu : u < 2 * r) :
    shiftDist r c u < 2 * r := by
  unfold shiftDist
  split_ifs <;> omega

private lemma shiftDist_inj {r c u v : ℕ} (hc : c < r) (hu : u < 2 * r) (hv : v < 2 * r)
    (h : shiftDist r c u = shiftDist r c v) : u = v := by
  unfold shiftDist at h
  split_ifs at h <;> omega

private def zigzagPos (r d : ℕ) : ℕ :=
  if d = 0 then 0 else if d ≤ r then 2 * d - 1 else 2 * (2 * r - d)

private lemma zigzagPos_inj {r d1 d2 : ℕ} (hd1 : d1 < 2 * r) (hd2 : d2 < 2 * r)
    (h : zigzagPos r d1 = zigzagPos r d2) : d1 = d2 := by
  unfold zigzagPos at h
  split_ifs at h <;> omega

private lemma zigzagPos_step {r d1 d2 : ℕ} (hd1 : d1 < 2 * r) (hd2 : d2 < 2 * r)
    (hne : d1 ≠ d2) (hsum : d1 + d2 = 1 ∨ d1 + d2 = 2 * r ∨ d1 + d2 = 2 * r + 1) :
    zigzagPos r d1 + 1 = zigzagPos r d2 ∨ zigzagPos r d2 + 1 = zigzagPos r d1 := by
  unfold zigzagPos
  split_ifs <;> omega

private lemma shiftDist_sum {r c u v : ℕ} (hc : c < r) (hu : u < 2 * r) (hv : v < 2 * r)
    (hne : u ≠ v) (hmod : (u + v) % (2 * r) = 2 * c ∨ (u + v) % (2 * r) = 2 * c + 1) :
    shiftDist r c u + shiftDist r c v = 1 ∨
      shiftDist r c u + shiftDist r c v = 2 * r ∨
      shiftDist r c u + shiftDist r c v = 2 * r + 1 := by
  have hmod_cases : (u + v) % (2 * r) =
      if u + v < 2 * r then u + v else u + v - 2 * r := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub : u + v - 2 * r < 2 * r := by omega
      have heq : u + v = 2 * r + (u + v - 2 * r) := by omega
      conv_lhs => rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
  rw [hmod_cases] at hmod
  unfold shiftDist
  split_ifs at hmod ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_278401.main := by
  intro r hr
  refine ⟨?_, ?_⟩
  · intro col
    classical
    by_contra! hacyc
    let G : Fin r → SimpleGraph (Fin (2 * r + 1)) :=
      fun c => SimpleGraph.fromEdgeSet {e | col e = c}
    have hcard_le : ∀ c : Fin r, (G c).edgeFinset.card ≤ 2 * r := by
      intro c
      have hconn : (⊤ : SimpleGraph (Fin (2 * r + 1))).Connected :=
        SimpleGraph.connected_top
      obtain ⟨T, hGT, -, hT⟩ :=
        hconn.exists_isTree_le_of_le_of_isAcyclic le_top (hacyc c)
      have h1 : (G c).edgeFinset.card ≤ T.edgeFinset.card :=
        Finset.card_le_card (SimpleGraph.edgeFinset_mono hGT)
      have h2 := hT.card_edgeFinset
      simp only [Fintype.card_fin] at h2
      omega
    have htop_sub : (⊤ : SimpleGraph (Fin (2 * r + 1))).edgeFinset ⊆
        Finset.univ.biUnion (fun c : Fin r => (G c).edgeFinset) := by
      intro e he
      have hnd : ¬ e.IsDiag :=
        (⊤ : SimpleGraph (Fin (2 * r + 1))).not_isDiag_of_mem_edgeFinset he
      refine Finset.mem_biUnion.mpr ⟨col e, Finset.mem_univ _, ?_⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨rfl, hnd⟩
    have htop_card : (⊤ : SimpleGraph (Fin (2 * r + 1))).edgeFinset.card =
        Nat.choose (2 * r + 1) 2 := by
      simpa [Fintype.card_fin] using
        (SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin (2 * r + 1)))
    have hchoose : Nat.choose (2 * r + 1) 2 = r * (2 * r + 1) := by
      rw [Nat.choose_two_right, show 2 * r + 1 - 1 = 2 * r by omega]
      have hmul : (2 * r + 1) * (2 * r) = 2 * (r * (2 * r + 1)) := by ring
      rw [hmul, Nat.mul_div_right _ (by decide)]
    have hsum_le : Nat.choose (2 * r + 1) 2 ≤ ∑ c : Fin r, (G c).edgeFinset.card := by
      rw [← htop_card]
      exact le_trans (Finset.card_le_card htop_sub) Finset.card_biUnion_le
    have hsum_ub : ∑ c : Fin r, (G c).edgeFinset.card ≤ r * (2 * r) := by
      calc ∑ c : Fin r, (G c).edgeFinset.card
          ≤ ∑ _c : Fin r, (2 * r) := Finset.sum_le_sum fun c _ => hcard_le c
        _ = r * (2 * r) := by simp
    have hbad : r * (2 * r + 1) ≤ r * (2 * r) := by
      rw [← hchoose]
      exact le_trans hsum_le hsum_ub
    nlinarith
  · intro n hn
    by_contra! hnlt
    have hnle : n ≤ 2 * r := by omega
    obtain ⟨c, hc⟩ := hn (edgeColor r n hr)
    apply hc
    let φ : Fin n → ℕ := fun u => zigzagPos r (shiftDist r c.val u.val)
    refine isAcyclic_of_nat_embed _ φ ?_ ?_
    · intro u v huv
      have hu : u.val < 2 * r := lt_of_lt_of_le u.isLt hnle
      have hv : v.val < 2 * r := lt_of_lt_of_le v.isLt hnle
      have hdeq : shiftDist r c.val u.val = shiftDist r c.val v.val :=
        zigzagPos_inj (shiftDist_lt c.isLt hu) (shiftDist_lt c.isLt hv) huv
      exact Fin.ext (shiftDist_inj c.isLt hu hv hdeq)
    · intro u v hadj
      rw [SimpleGraph.fromEdgeSet_adj] at hadj
      obtain ⟨hcol, hne⟩ := hadj
      have hval : (edgeColor r n hr s(u, v)).val = c.val := congrArg Fin.val hcol
      rw [edgeColor_mk] at hval
      have hu : u.val < 2 * r := lt_of_lt_of_le u.isLt hnle
      have hv : v.val < 2 * r := lt_of_lt_of_le v.isLt hnle
      have hmod : (u.val + v.val) % (2 * r) = 2 * c.val ∨
          (u.val + v.val) % (2 * r) = 2 * c.val + 1 := by omega
      have huv_ne : u.val ≠ v.val := fun h => hne (Fin.ext h)
      have hd_ne : shiftDist r c.val u.val ≠ shiftDist r c.val v.val :=
        fun h => huv_ne (shiftDist_inj c.isLt hu hv h)
      exact zigzagPos_step (shiftDist_lt c.isLt hu) (shiftDist_lt c.isLt hv) hd_ne
        (shiftDist_sum c.isLt hu hv huv_ne hmod)
