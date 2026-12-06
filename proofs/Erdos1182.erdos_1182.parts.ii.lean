import FormalConjectures.ErdosProblems.«1182»

open SimpleGraph Filter Asymptotics
open scoped BigOperators

private def cyc : SimpleGraph (Fin 5) where
  Adj i j := i + 1 = j ∨ j + 1 = i
  symm.symm _ _ h := h.symm
  loopless.irrefl i := (by decide : ∀ a : Fin 5, ¬(a + 1 = a ∨ a + 1 = a)) i

private instance : DecidableRel cyc.Adj := fun i j => inferInstanceAs (Decidable (i + 1 = j ∨ j + 1 = i))
private lemma cyc_ntri : ∀ a b c : Fin 5, cyc.Adj a b → cyc.Adj b c → ¬cyc.Adj a c := by decide +kernel
private lemma cyc_sp : ∀ b : Fin 5 → Bool, (∀ i j, cyc.Adj i j → b i = false ∨ b j = false) → (Finset.univ.filter fun i => b i = true).card ≤ 2 := by decide +kernel

private lemma upper_lin (n : ℕ) (hn : 100 ≤ n) : Erdos1182.F n ≤ 4801 * n := by
  classical
  let k := (n + 39) / 40
  have hkn : k ≤ n := by dsimp [k]; omega
  have hnk : n ≤ 40 * k := by dsimp [k]; omega
  have hrec : ∃ f : Fin (4800 * n) → Fin n × Fin n, ∀ S T : Finset (Fin n), k ≤ S.card → k ≤ T.card → ∃ i, (f i).1 ∈ S ∧ (f i).2 ∈ T := by
    let I := Fin (4800 * n); let E := Fin n × Fin n; let U : Finset (I → E) := Finset.univ
    let bad (ST : Finset (Fin n) × Finset (Fin n)) : Finset (I → E) := if k ≤ ST.1.card ∧ k ≤ ST.2.card then U.filter fun f => ∀ i, f i ∉ ST.1.product ST.2 else ∅
    have hbad (ST : Finset (Fin n) × Finset (Fin n)) : (bad ST).card ≤ (n ^ 2 - k ^ 2) ^ (4800 * n) := by
      by_cases hsz : k ≤ ST.1.card ∧ k ≤ ST.2.card
      · let A : Finset E := Finset.univ \ ST.1.product ST.2
        let g (f : ↥(bad ST)) (i : I) : ↥A := ⟨f.val i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (show f.val ∈ U.filter (fun f => ∀ i, f i ∉ ST.1.product ST.2) by simpa only [bad, if_pos hsz] using f.property)).2 i⟩⟩
        have hc := Fintype.card_le_of_injective g fun _ _ h => Subtype.ext (funext fun i => congrArg (fun h : I → ↥A => (h i).val) h)
        simp only [Fintype.card_coe, Fintype.card_fun, I, Fintype.card_fin] at hc
        refine hc.trans (Nat.pow_le_pow_left ?_ _)
        unfold A E; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Finset.product_eq_sprod, Finset.card_product, pow_two, pow_two]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul hsz.1 hsz.2) _
      · simp [bad, if_neg hsz]
    have hlt : ((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).biUnion bad).card < U.card := by
      have hcov : n ^ 2 ≤ 1600 * k ^ 2 := (Nat.pow_le_pow_left hnk 2).trans_eq (by ring)
      have hQM : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hkn 2
      have hhb : 2 * (n ^ 2 - k ^ 2) ^ 1600 ≤ (n ^ 2) ^ 1600 := by
        let R := n ^ 2 - k ^ 2
        have hfast : R ^ 1600 ≤ 1600 * R ^ 1599 * k ^ 2 := calc
          R ^ 1600 = R * R ^ 1599 := by rw [← pow_succ']
          _ ≤ (1600 * k ^ 2) * R ^ 1599 := Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hcov)
          _ = _ := by ac_rfl
        calc 2 * R ^ 1600 = R ^ 1600 + R ^ 1600 := by simp [two_mul]
          _ ≤ R ^ 1600 + 1600 * R ^ 1599 * k ^ 2 := Nat.add_le_add_left hfast _
          _ ≤ (R + k ^ 2) ^ 1600 := pow_add_mul_le_add_pow (Nat.zero_le _) (Nat.zero_le _) 1600
          _ = (n ^ 2) ^ 1600 := by rw [Nat.sub_add_cancel hQM]
      have hpow := Nat.pow_le_pow_left hhb (3 * n)
      rw [mul_pow, ← pow_mul, ← pow_mul, show 1600 * (3 * n) = 4800 * n by omega] at hpow
      have hb : 2 ^ (2 * n) * (n ^ 2 - k ^ 2) ^ (4800 * n) < (n ^ 2) ^ (4800 * n) := by
        by_cases hR : n ^ 2 - k ^ 2 = 0
        · rw [hR, zero_pow (by omega), mul_zero]; positivity
        · exact (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega)) (Nat.pow_pos (Nat.pos_of_ne_zero hR))).trans_le hpow
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun ST _ => hbad ST).trans_lt ?_
      simpa only [U, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← pow_add, ← two_mul, pow_two, I, E] using hb
    obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨f, fun S T hS hT => by_contra fun h => by
      push Not at h; apply hf; refine Finset.mem_biUnion.mpr ⟨(S, T), Finset.mem_univ _, ?_⟩
      simp only [bad, if_pos (And.intro hS hT), Finset.mem_filter, U, Finset.mem_univ, true_and]
      exact fun i hi => h i (Finset.mem_product.mp hi).1 (Finset.mem_product.mp hi).2⟩
  obtain ⟨f, hf⟩ := hrec
  let o : Fin n := ⟨0, by omega⟩
  let eds : Finset (Sym2 (Fin n)) := Finset.univ.image fun i => s((f i).1, (f i).2)
  let str : Finset (Sym2 (Fin n)) := Finset.univ.image fun v => s(o, v)
  let G : SimpleGraph (Fin n) := fromEdgeSet (↑(eds ∪ str) : Set (Sym2 (Fin n)))
  have hGc : G.Connected := Connected.of_isUniversal (v := o) fun v hv =>
    (fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)), hv⟩
  have hGb : G.edgeSet.ncard ≤ 4801 * n := calc
    G.edgeSet.ncard ≤ (↑(eds ∪ str) : Set (Sym2 (Fin n))).ncard := Set.ncard_le_ncard (by change (fromEdgeSet _).edgeSet ⊆ _; rw [edgeSet_fromEdgeSet]; exact Set.sdiff_subset)
    _ ≤ eds.card + str.card := by simpa only [Set.ncard_coe_finset] using Finset.card_union_le eds str
    _ ≤ 4801 * n := by
      have h1 : eds.card ≤ 4800 * n := (Finset.card_image_le ..).trans_eq (by simp)
      have h2 : str.card ≤ n := (Finset.card_image_le ..).trans_eq (by simp)
      omega
  have hhit (S T : Finset (Fin n)) (hS : k ≤ S.card) (hT : k ≤ T.card) (hdis : Disjoint S T) : ∃ u ∈ S, ∃ v ∈ T, G.Adj u v := by
    obtain ⟨i, hi, hj⟩ := hf S T hS hT
    exact ⟨(f i).1, hi, (f i).2, hj, (fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)), fun he => Finset.disjoint_left.mp hdis hi (he.symm ▸ hj)⟩⟩
  have hnot : ¬Erdos1182.IsTriangleGood G := by
    let lab (i : Fin (2 * n - 1)) : Fin 5 := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩
    let C : SimpleGraph (Fin (2 * n - 1)) := cyc.comap lab
    have htri : ¬((⊤ : SimpleGraph (Fin 3)) ⊑ C) := fun ⟨g⟩ =>
      cyc_ntri _ _ _ (g.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)) (g.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)) (g.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2))
    have hcopy : ¬G ⊑ Cᶜ := fun ⟨g⟩ => by
      let B := (2 * n + 3) / 5; let U (a : Fin 5) := Finset.univ.filter fun i : Fin n => lab (g i) = a
      have hsz (a : Fin 5) : (U a).card ≤ B := by
        let q (i : ↥(U a)) : Fin B := ⟨(g i.val).val / 5, by have := (g i.val).isLt; dsimp [B]; omega⟩
        simpa using Fintype.card_le_of_injective q fun i j h => Subtype.ext (g.injective (Fin.ext (by
          have h1 : (g i.val).val / 5 = (g j.val).val / 5 := congrArg Fin.val h
          have h2 : (g i.val).val % 5 = a.val := congrArg Fin.val (Finset.mem_filter.mp i.property).2
          have h3 : (g j.val).val % 5 = a.val := congrArg Fin.val (Finset.mem_filter.mp j.property).2
          change (g i.val).val = (g j.val).val; omega)))
      let big (a : Fin 5) : Bool := decide (k ≤ (U a).card)
      have hbc := cyc_sp big fun a b hab => by
        by_contra! h
        obtain ⟨u, hu, v, hv, huv⟩ := hhit (U a) (U b) (by simpa [big] using h.1) (by simpa [big] using h.2)
          (Finset.disjoint_left.mpr fun _ hs ht => hab.ne ((Finset.mem_filter.mp hs).2.symm.trans (Finset.mem_filter.mp ht).2))
        exact (g.toHom.map_adj huv).2 (show cyc.Adj (lab (g u)) (lab (g v)) by rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]; exact hab)
      have hsum : n = ∑ a : Fin 5, (U a).card := by
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin 5))) (f := fun i => lab (g i)) fun _ _ => Finset.mem_univ _
      have hu : n ≤ 2 * B + 5 * k := calc
        n = ∑ a : Fin 5, (U a).card := hsum
        _ ≤ ∑ a : Fin 5, ((if big a = true then B else 0) + k) := Finset.sum_le_sum fun a _ => by
          split_ifs with ha
          · exact (hsz a).trans (Nat.le_add_right _ _)
          · have : ¬k ≤ (U a).card := by simpa [big] using ha
            omega
        _ = (Finset.univ.filter fun a => big a = true).card * B + 5 * k := by rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hbc) _
      dsimp [B, k] at hu; omega
    intro he
    let good : Set ℕ := {N | ∀ H : SimpleGraph (Fin N), (⊤ : SimpleGraph (Fin 3)) ⊑ H ∨ G ⊑ Hᶜ}
    change sInf good = 2 * n - 1 at he
    have hne : good.Nonempty := by_contra fun h => by rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at he; omega
    exact ((he ▸ csInf_mem hne : ∀ H : SimpleGraph (Fin (2 * n - 1)), _) C).elim htri hcopy
  let P : Set ℕ := {q | q ≤ n.choose 2 ∧ ∀ H : SimpleGraph (Fin n), H.Connected → H.edgeSet.ncard ≤ q → Erdos1182.IsTriangleGood H}
  change sSup P ≤ _
  by_cases hP : P.Nonempty
  · exact csSup_le hP fun q ⟨_, hq⟩ => by_contra fun h => hnot (hq G hGc (hGb.trans (le_of_not_ge h)))
  · simp [Set.not_nonempty_iff_eq_empty.mp hP]

private lemma tree_copy {V : Type} [Fintype V] [Nonempty V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Type) [Fintype U] (T : SimpleGraph U) (hT : T.IsTree) (hd : ∀ v, Fintype.card U - 1 ≤ H.degree v) : T ⊑ H := by
  classical
  have hall (k : ℕ) : ∀ (A : Type) [Fintype A] (G : SimpleGraph A), Fintype.card A = k → G.IsTree → (∀ v, k - 1 ≤ H.degree v) → G ⊑ H := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A _ G hcard hG hdeg
      by_cases hk : k ≤ 1
      · let : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (hcard.trans_le hk)
        obtain ⟨w⟩ := ‹Nonempty V›
        exact ⟨⟨⟨fun _ => w, fun hab => (hab.ne (Subsingleton.elim _ _)).elim⟩, fun _ _ _ => Subsingleton.elim _ _⟩⟩
      let : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (hcard.symm ▸ (by omega : 1 < k))
      obtain ⟨v, hv⟩ := hG.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, hu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      let S : Set A := {v}ᶜ
      have hSc : Fintype.card S = k - 1 := by change Fintype.card (({v} : Set A)ᶜ : Set A) = k - 1; rw [Fintype.card_compl_set, hcard]; simp
      obtain ⟨f⟩ := ih (Fintype.card S) (by omega) S (G.induce S) rfl ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hv, hG.isAcyclic.induce S⟩
        fun w => (Nat.sub_le _ _).trans (hSc.symm ▸ hdeg w)
      let u' : S := ⟨u, hu.ne.symm⟩; let used := Finset.univ.image fun a : S => f a
      have hused : used.card = Fintype.card S := (Finset.card_image_of_injective _ f.injective).trans Finset.card_univ
      let N := H.neighborFinset (f u')
      have hlg : used.card < (insert (f u') N).card := by
        rw [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self _), hused, hSc, H.card_neighborFinset_eq_degree]; exact Nat.lt_succ_of_le (hdeg _)
      obtain ⟨w, hw, hnew⟩ := Finset.exists_mem_notMem_of_card_lt_card hlg
      have hwadj : H.Adj (f u') w := (H.mem_neighborFinset _ _).mp ((Finset.mem_insert.mp hw).resolve_left fun h => hnew (h.symm ▸ Finset.mem_image.mpr ⟨u', Finset.mem_univ _, rfl⟩))
      let g (a : A) : V := if ha : a = v then w else f ⟨a, ha⟩
      refine ⟨⟨⟨g, fun {a b} hab => ?_⟩, fun {a b} heq => ?_⟩⟩
      · by_cases ha : a = v
        · subst a; rw [huniq b hab]; simpa [g, hu.ne.symm] using hwadj.symm
        · by_cases hb : b = v
          · subst b; rw [huniq a hab.symm]; simpa [g, hu.ne.symm] using hwadj
          · simpa [g, ha, hb] using f.toHom.map_adj (show (G.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
      · change g a = g b at heq
        by_cases ha : a = v <;> by_cases hb : b = v
        · exact ha.trans hb.symm
        · subst a; exact (hnew (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, by simpa [g, hb] using heq.symm⟩)).elim
        · subst b; exact (hnew (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, by simpa [g, ha] using heq⟩)).elim
        · simp only [g, dif_neg ha, dif_neg hb] at heq; exact congrArg Subtype.val (f.injective heq)
  exact hall (Fintype.card U) U T rfl hT hd

theorem OMA.solution : type_of% @Erdos1182.erdos_1182.parts.ii := by
  classical
  have h2 (n : ℕ) (hn : 2 ≤ n) : n ≤ 2 * Erdos1182.F n := by
    have hlow : n - 1 ≤ Erdos1182.F n := by
      let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      refine Erdos1182.le_F ?_ fun T hconn hbd => ?_
      · have htop := (connected_top (V := Fin n)).card_vert_le_card_edgeSet_add_one
        rw [Nat.card_fin, Nat.card_coe_set_eq] at htop
        have hcard : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
          rw [Set.ncard_eq_toFinset_card']; change (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2; rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
        change n ≤ (⊤ : SimpleGraph (Fin n)).edgeSet.ncard + 1 at htop; rw [hcard] at htop; omega
      · have hT : T.IsTree := isTree_iff_connected_and_card.mpr ⟨hconn, by have := hconn.card_vert_le_card_edgeSet_add_one; rw [Nat.card_fin, Nat.card_coe_set_eq] at this ⊢; omega⟩
        unfold Erdos1182.IsTriangleGood graphRamsey
        let good : Set ℕ := {N | ∀ C : SimpleGraph (Fin N), (⊤ : SimpleGraph (Fin 3)) ⊑ C ∨ T ⊑ Cᶜ}
        change sInf good = 2 * n - 1
        have hup : 2 * n - 1 ∈ good := fun C => by
          by_cases htri : (⊤ : SimpleGraph (Fin 3)) ⊑ C
          · exact Or.inl htri
          refine Or.inr ?_
          have hcf : C.CliqueFree 3 := by_contra fun hc => htri (by simpa only [completeGraph_eq_top] using (not_cliqueFree_iff_top_isContained 3).mp hc)
          by_cases hdeg : ∀ v, n - 1 ≤ Cᶜ.degree v
          · have : Nonempty (Fin (2 * n - 1)) := ⟨⟨0, by omega⟩⟩
            exact tree_copy Cᶜ (Fin n) T hT (by simpa using hdeg)
          push Not at hdeg; obtain ⟨v, hv⟩ := hdeg; let S := C.neighborFinset v
          have hcard : n ≤ Fintype.card S := by have := C.degree_compl v; rw [Fintype.card_fin] at this; rw [Fintype.card_coe, C.card_neighborFinset_eq_degree]; omega
          have hcl : Cᶜ.IsClique (S : Set (Fin (2 * n - 1))) := by rw [isClique_compl]; simpa only [S, coe_neighborFinset] using isIndepSet_neighborSet_of_triangleFree C hcf v
          let f : Fin n ↪ S := (Fin.castLEEmb hcard).trans (Fintype.equivFin S).symm.toEmbedding
          exact ⟨⟨⟨fun a => (f a).val, fun hab => hcl (f _).property (f _).property fun he => hab.ne (f.injective (Subtype.ext he))⟩, fun _ _ he => f.injective (Subtype.ext he)⟩⟩
        refine le_antisymm (Nat.sInf_le hup) (le_csInf ⟨2 * n - 1, hup⟩ fun N hN => by_contra fun hlt => ?_)
        push Not at hlt
        let col (v : Fin N) : Bool := decide (v.val < n - 1)
        let C : SimpleGraph (Fin N) := (⊤ : SimpleGraph Bool).comap col
        refine (hN C).elim (fun ⟨f⟩ => ?_) (fun ⟨f⟩ => ?_)
        · have hcard := Fintype.card_le_of_injective (fun i : Fin 3 => col (f i)) fun i j he => by_contra fun hij => f.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj i j from hij) he
          norm_num at hcard
        · have hlab (i j : Fin n) : col (f i) = col (f j) := by
            obtain ⟨w⟩ := hconn.preconnected i j
            induction w with | nil => rfl | cons h _ ih => exact (not_ne_iff.mp (f.toHom.map_adj h).2).trans ih
          have hcls (i j : Fin n) : ((f i).val < n - 1) ↔ ((f j).val < n - 1) := decide_eq_decide.mp (hlab i j)
          let g (i : Fin n) : Fin (n - 1) := ⟨if (f i).val < n - 1 then (f i).val else (f i).val - (n - 1), by have := (f i).isLt; split <;> omega⟩
          have hcard := Fintype.card_le_of_injective g fun i j he => f.injective (Fin.ext <| by
            have heq := congrArg Fin.val he; dsimp only [g] at heq
            change (f i).val = (f j).val
            by_cases hi : (f i).val < n - 1
            · simpa only [if_pos hi, if_pos ((hcls i j).mp hi)] using heq
            · have hj : ¬(f j).val < n - 1 := fun h => hi ((hcls i j).mpr h); simp only [if_neg hi, if_neg hj] at heq; omega)
          simp only [Fintype.card_fin] at hcard; omega
    omega
  exact ⟨IsBigO.of_bound 4801 (by filter_upwards [eventually_ge_atTop 100] with n hn; simp only [Erdos1182.erdos_1182.parts.ii.answer, Real.norm_natCast]; exact_mod_cast upper_lin n hn),
    IsBigO.of_bound 2 (by filter_upwards [eventually_ge_atTop 2] with n hn; simp only [Erdos1182.erdos_1182.parts.ii.answer, Real.norm_natCast]; exact_mod_cast h2 n hn)⟩
