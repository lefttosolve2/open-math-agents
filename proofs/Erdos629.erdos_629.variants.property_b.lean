import FormalConjectures.ErdosProblems.«629»

open SimpleGraph Finset

private lemma extract_three {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {k : ℕ}
    (hk : 2 ≤ k) (hU : H.IsUniform k) (hNot : ¬ H.HypergraphColorable 2) :
    ∃ J ⊆ H, J.IsUniform k ∧ J.HasHypergraphChromaticNumber 3 := by
  classical
  obtain ⟨J, hJ, hmin⟩ := (H.powerset.filter fun J => ¬ J.HypergraphColorable 2).exists_min_image card
    ⟨H, mem_filter.2 ⟨mem_powerset.2 Subset.rfl, hNot⟩⟩
  obtain ⟨hsub, hJnot⟩ := mem_filter.1 hJ
  rw [mem_powerset] at hsub
  have hJU : J.IsUniform k := fun e he => hU e (hsub he)
  obtain ⟨e, he⟩ : J.Nonempty := by_contra fun h =>
    hJnot ⟨fun _ => 0, by simp [not_nonempty_iff_eq_empty.1 h, IsProperHypergraphColoring]⟩
  have ⟨col, hcol⟩ : (J.erase e).HypergraphColorable 2 := by_contra fun h => by
    have hle := hmin _ (mem_filter.2 ⟨mem_powerset.2 ((erase_subset e J).trans hsub), h⟩)
    have := card_pos.2 ⟨e, he⟩; rw [card_erase_of_mem he] at hle; omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < e.card by rw [hJU e he]; omega)
  let ext (x : V) : Fin 3 := if x = a then 2 else Fin.castLE (by omega) (col x)
  refine ⟨J, hsub, hJU, ⟨ext, fun f hf => ?_⟩, fun j hj ⟨c, hc⟩ => hJnot ⟨fun x => Fin.castLE (by omega) (c x), fun f hf => ?_⟩⟩
  · by_cases hfe : f = e
    · exact hfe ▸ ⟨a, ha, b, hb, fun h => by simp [ext, hab.symm, Fin.ext_iff] at h; omega⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hcol f (mem_erase.2 ⟨hfe, hf⟩)
      refine ⟨x, hx, y, hy, fun h => ?_⟩
      simp only [ext, Fin.ext_iff] at h
      split_ifs at h <;> first | exact hxy (by subst_vars; rfl) | exact hxy (Fin.ext (by simpa using h)) | (simp at h; omega)
  · obtain ⟨x, hx, y, hy, hxy⟩ := hc f hf
    exact ⟨x, hx, y, hy, (Fin.castLE_injective (by omega : j ≤ 2)).ne hxy⟩

theorem OMA.solution : type_of% @Erdos629.erdos_629.variants.property_b := by
  classical
  intro k hk
  have min_le {m : ℕ} {H : Finset (Finset (Fin m))} (hU : H.IsUniform k) (hC : H.HasHypergraphChromaticNumber 3) :
      Hypergraph.minChromaticEdges k 3 ≤ H.card :=
    iInf_le_of_le m (iInf_le_of_le H (iInf_le_of_le hU (iInf_le_of_le hC le_rfl)))
  let sizes : Set ℕ := {d | ∃ (m : ℕ) (J : Finset (Finset (Fin m))),
    J.IsUniform k ∧ J.HasHypergraphChromaticNumber 3 ∧ J.card = d}
  have hne : sizes.Nonempty := by
    let H := (univ : Finset (Fin (2 * k - 1))).powersetCard k
    have hNot : ¬ H.HypergraphColorable 2 := fun ⟨c, hc⟩ => by
      have ⟨b, hb⟩ : ∃ b : Fin 2, k ≤ (univ.filter fun x : Fin (2 * k - 1) => c x = b).card := by
        by_contra! h
        have h0 := h 0; have h1 := h 1
        have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k - 1)))) (fun x => c x = 0)
        have hfl : (univ.filter fun x : Fin (2 * k - 1) => ¬ c x = 0) = univ.filter (fun x => c x = 1) := by
          ext x; simp; omega
        rw [hfl, card_univ, Fintype.card_fin] at hs; omega
      obtain ⟨e, he, hec⟩ := exists_subset_card_eq hb
      obtain ⟨x, hx, y, hy, hne⟩ := hc e (mem_powersetCard.2 ⟨subset_univ _, hec⟩)
      exact hne (((mem_filter.1 (he hx)).2).trans (mem_filter.1 (he hy)).2.symm)
    obtain ⟨J, _, hJU, hJC⟩ := extract_three hk (fun _ he => (mem_powersetCard.1 he).2) hNot
    exact ⟨J.card, _, J, hJU, hJC, rfl⟩
  obtain ⟨m, H, hU, hC, hCard⟩ := Nat.sInf_mem hne
  have hmin : Hypergraph.minChromaticEdges k 3 = H.card :=
    le_antisymm (min_le hU hC) <| hCard ▸ le_iInf fun n => le_iInf fun J => le_iInf fun hJU => le_iInf fun hJC =>
      by exact_mod_cast Nat.sInf_le (s := sizes) ⟨n, J, hJU, hJC, rfl⟩
  let e : Fin (2 * H.card) ≃ Fin 2 × ↥H := Fintype.equivOfCardEq (by simp)
  let G : SimpleGraph (Fin (2 * H.card)) :=
    { Adj := fun a b => (e a).1 ≠ (e b).1, symm := ⟨fun _ _ => Ne.symm⟩, loopless := ⟨fun _ h => h rfl⟩ }
  have hGbad : ¬ G.IsKChoosable k := fun h => by
    obtain ⟨C, hC'⟩ := h (fun v => (e v).2.1.map Fin.valEmbedding) fun v => by rw [card_map]; exact hU _ (e v).2.2
    refine hC.2 2 (by omega) ⟨fun x => if ∃ d : ↥H, C (e.symm (0, d)) = x.1 then 0 else 1, fun edge he => ?_⟩
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ edge, x.1 = C (e.symm (0, ⟨edge, he⟩)) := by simpa using hC' (e.symm (0, ⟨edge, he⟩))
    obtain ⟨y, hy, hye⟩ : ∃ y ∈ edge, y.1 = C (e.symm (1, ⟨edge, he⟩)) := by simpa using hC' (e.symm (1, ⟨edge, he⟩))
    refine ⟨x, hx, y, hy, ?_⟩
    dsimp only
    rw [if_pos ⟨⟨edge, he⟩, hxe.symm⟩,
      if_neg fun ⟨F, hF⟩ => C.valid (show (e (e.symm (0, F))).1 ≠ (e (e.symm (1, ⟨edge, he⟩))).1 by simp) (hF.trans hye)]
    decide
  have hGfin : G.IsKChoosable (Fintype.card (Fin (2 * H.card))) := fun L hL => by
    obtain ⟨c, hi, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).1 fun S => by
      rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simp
      · exact (card_le_univ S).trans ((hL v).symm.trans_le (card_le_card fun _ h => mem_biUnion.2 ⟨v, hv, h⟩))
    exact ⟨Coloring.mk c fun h => hi.ne h.ne, hm⟩
  have hGlist : k < G.listChromaticNumber := by_contra fun hle => hGbad fun L hL => by
    choose M hMs hMc using fun v => exists_subset_card_eq (by rw [hL]; omega : G.listChromaticNumber ≤ (L v).card)
    obtain ⟨C, hCM⟩ := (Nat.sInf_mem (s := {j | G.IsKChoosable j}) ⟨_, hGfin⟩) M hMc
    exact ⟨C, fun v => hMs v (hCM v)⟩
  have hGcol : G.Colorable 2 := ⟨Coloring.mk (fun v => (e v).1) fun h => h⟩
  obtain ⟨J, ⟨CJ⟩, hJList⟩ := Nat.sInf_mem (⟨2 * H.card, G, hGcol, hGlist⟩ :
    {v : ℕ | ∃ J : SimpleGraph (Fin v), J.Colorable 2 ∧ k < J.listChromaticNumber}.Nonempty)
  have hJBad : ¬ J.IsKChoosable k := fun h => not_le_of_gt hJList (Nat.sInf_le h)
  simp only [SimpleGraph.IsKChoosable, not_forall] at hJBad
  obtain ⟨L, hL, hNo⟩ := hJBad
  let M := (univ.biUnion L).sup id + 1
  let E (v : Fin (Erdos629.n k)) : Finset (Fin M) := univ.filter fun x : Fin M => x.1 ∈ L v
  have hEmap v : (E v).map Fin.valEmbedding = L v := by
    ext y; simp only [E, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    exact ⟨fun ⟨_, hx, h⟩ => h ▸ hx, fun hy =>
      ⟨⟨y, Nat.lt_succ_of_le (le_sup (f := id) (mem_biUnion.2 ⟨v, mem_univ _, hy⟩))⟩, hy, rfl⟩⟩
  let K := univ.image E
  have hKU : K.IsUniform k := fun _ he => by
    obtain ⟨v, _, rfl⟩ := mem_image.1 he; rw [← card_map Fin.valEmbedding, hEmap]; exact hL v
  have hKNot : ¬ K.HypergraphColorable 2 := fun ⟨c, hc⟩ => by
    have hsel v : ∃ x : Fin M, x.1 ∈ L v ∧ c x = CJ v := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hc (E v) (mem_image_of_mem _ (mem_univ _))
      by_cases h : c x = CJ v
      · exact ⟨x, (mem_filter.1 hx).2, h⟩
      · exact ⟨y, (mem_filter.1 hy).2, by omega⟩
    choose q hqL hqC using hsel
    exact hNo ⟨Coloring.mk (fun v => (q v).1) fun hab heq =>
      CJ.valid hab ((hqC _).symm.trans ((congrArg c (Fin.ext heq)).trans (hqC _))), hqL⟩
  obtain ⟨K', hK'sub, hK'U, hK'C⟩ := extract_three hk hKU hKNot
  have hKle : H.card ≤ K'.card := by exact_mod_cast (hmin ▸ min_le hK'U hK'C)
  rw [hmin, ENat.toNat_natCast]
  exact ⟨hKle.trans ((card_le_card hK'sub).trans (card_image_le.trans_eq (by simp))), Erdos629.n_le G hGcol hGlist⟩
