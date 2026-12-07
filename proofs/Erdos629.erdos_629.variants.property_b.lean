import FormalConjectures.ErdosProblems.«629»

/-! Compare uncolorable uniform families with obstructions to bipartite list colorings. -/

open SimpleGraph Finset

private lemma extract_three {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {k : ℕ}
    (hk : 2 ≤ k) (hU : H.IsUniform k) (hNot : ¬ H.HypergraphColorable 2) :
    ∃ J ⊆ H, J.IsUniform k ∧ J.HasHypergraphChromaticNumber 3 := by
  obtain ⟨J, ⟨hsub, hJnot⟩, hmin⟩ :=
    wellFounded_lt.has_min {J | J ⊆ H ∧ ¬ J.HypergraphColorable 2} ⟨H, Subset.rfl, hNot⟩
  have hJU : J.IsUniform k := fun e he => hU e (hsub he)
  obtain ⟨e, he⟩ : J.Nonempty :=
    nonempty_iff_ne_empty.2 fun h => hJnot ⟨0, by simp [h, IsProperHypergraphColoring]⟩
  obtain ⟨col, hcol⟩ : (J.erase e).HypergraphColorable 2 :=
    not_not.1 fun h => hmin _ ⟨(erase_subset e J).trans hsub, h⟩ (erase_ssubset he)
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < e.card by rw [hJU e he]; omega)
  refine ⟨J, hsub, hJU, ⟨fun x => if x = a then 2 else (col x).castSucc, fun f hf => ?_⟩,
    fun j hj ⟨c, hc⟩ => hJnot ⟨fun x => (c x).castLE (by omega), fun f hf =>
      let ⟨x, hx, y, hy, hxy⟩ := hc f hf; ⟨x, hx, y, hy, (Fin.castLE_injective _).ne hxy⟩⟩⟩
  obtain rfl | hfe := eq_or_ne f e
  · exact ⟨b, hb, a, ha, by simp [hab.symm, Fin.ext_iff]; omega⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hcol f (mem_erase.2 ⟨hfe, hf⟩)
  exact ⟨x, hx, y, hy, by dsimp only; split_ifs <;> simp_all [Fin.ext_iff] <;> omega⟩

theorem OMA.solution : type_of% @Erdos629.erdos_629.variants.property_b := by
  classical
  intro k hk
  obtain ⟨J₀, -, hJ₀U, hJ₀C⟩ := extract_three hk (H := (univ : Finset (Fin (2 * k + 1))).powersetCard k)
    (fun _ he => (mem_powersetCard.1 he).2) fun ⟨c, hc⟩ => by
      obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := k) (by simp)
      obtain ⟨e, he, hec⟩ := exists_subset_card_eq hy.le
      obtain ⟨x, hx, z, hz, hne⟩ := hc e (mem_powersetCard.2 ⟨subset_univ _, hec⟩)
      exact hne ((mem_filter.1 (he hx)).2.trans (mem_filter.1 (he hz)).2.symm)
  have hex : ∃ d m, ∃ J : Finset (Finset (Fin m)),
      J.IsUniform k ∧ J.HasHypergraphChromaticNumber 3 ∧ J.card = d := ⟨_, _, J₀, hJ₀U, hJ₀C, rfl⟩
  obtain ⟨m, H, hU, hC, hCard⟩ := Nat.find_spec hex
  have hmin : Hypergraph.minChromaticEdges k 3 = H.card :=
    le_antisymm (iInf₂_le_of_le _ H (iInf₂_le_of_le hU hC le_rfl)) (hCard ▸ le_iInf₂ fun n J =>
      le_iInf₂ fun hJU hJC => by exact_mod_cast Nat.find_min' hex ⟨n, J, hJU, hJC, rfl⟩)
  let e : Fin (2 * H.card) ≃ Fin 2 × H := Fintype.equivOfCardEq (by simp)
  let G := (⊤ : SimpleGraph (Fin 2)).comap fun v => (e v).1
  have hGbad : ¬ G.IsKChoosable k := fun h => by
    obtain ⟨C, hC'⟩ := h (fun v => (e v).2.1.map Fin.valEmbedding) fun v =>
      (card_map _).trans (hU _ (e v).2.2)
    refine hC.2 2 (by omega) ⟨fun x => if ∃ d, C (e.symm (0, d)) = x.1 then 0 else 1, fun f hf => ?_⟩
    obtain ⟨x, hx, hxe⟩ : ∃ x ∈ f, x.1 = C (e.symm (0, ⟨f, hf⟩)) := by
      simpa using hC' (e.symm (0, ⟨f, hf⟩))
    obtain ⟨y, hy, hye⟩ : ∃ y ∈ f, y.1 = C (e.symm (1, ⟨f, hf⟩)) := by
      simpa using hC' (e.symm (1, ⟨f, hf⟩))
    exact ⟨x, hx, y, hy, by
      simp [hxe, hye, fun d => C.valid (by simp [G] : G.Adj (e.symm (0, d)) (e.symm (1, ⟨f, hf⟩)))]⟩
  have hGfin : G.IsKChoosable (Fintype.card (Fin (2 * H.card))) := fun L hL => by
    obtain ⟨c, hi, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).1 fun S => by
      obtain rfl | ⟨v, hv⟩ := S.eq_empty_or_nonempty
      · simp
      exact (card_le_univ S).trans ((hL v).ge.trans (card_le_card (subset_biUnion_of_mem L hv)))
    exact ⟨Coloring.mk c fun h => hi.ne h.ne, hm⟩
  have hGlist : k < G.listChromaticNumber := by
    by_contra! hle
    refine hGbad fun L hL => ?_
    choose M hMs hMc using fun v => exists_subset_card_eq (hle.trans (hL v).ge)
    obtain ⟨C, hCM⟩ := Nat.sInf_mem (s := {j | G.IsKChoosable j}) ⟨_, hGfin⟩ M hMc
    exact ⟨C, fun v => hMs v (hCM v)⟩
  have hGcol : G.Colorable 2 := ⟨Coloring.mk (fun v => (e v).1) fun h => h⟩
  obtain ⟨J, ⟨CJ⟩, hJList⟩ : Erdos629.n k ∈ Set.ofPred _ := Nat.sInf_mem ⟨_, G, hGcol, hGlist⟩
  have : ¬ J.IsKChoosable k := fun h => hJList.not_ge (Nat.sInf_le h)
  obtain ⟨L, hL, hNo⟩ := not_forall₂.1 this
  obtain ⟨M, hM⟩ := (univ.biUnion L).exists_nat_subset_range
  have hb (v) : ∀ x ∈ L v, x < M := fun x hx =>
    mem_range.1 (hM (subset_biUnion_of_mem L (mem_univ v) hx))
  obtain ⟨K', hK'sub, hK'U, hK'C⟩ := extract_three hk (H := univ.image fun v => (L v).attachFin (hb v))
    (fun _ he => by obtain ⟨v, -, rfl⟩ := mem_image.1 he; simp [hL]) fun ⟨c, hc⟩ => by
      choose q hqL hqC using fun v => show ∃ x ∈ (L v).attachFin (hb v), c x = CJ v by
        obtain ⟨x, hx, y, hy, hxy⟩ := hc _ (mem_image_of_mem _ (mem_univ v))
        rcases (by omega : c x = CJ v ∨ c y = CJ v) with h | h
        exacts [⟨x, hx, h⟩, ⟨y, hy, h⟩]
      exact hNo ⟨Coloring.mk (fun v => (q v).1) fun hab heq =>
        CJ.valid hab (by rw [← hqC, ← hqC, Fin.ext heq]), fun v => (mem_attachFin _).1 (hqL v)⟩
  rw [hmin, ENat.toNat_natCast]
  exact ⟨hCard ▸ (Nat.find_min' hex ⟨_, K', hK'U, hK'C, rfl⟩).trans ((card_le_card hK'sub).trans
    (card_image_le.trans_eq (card_fin _))), Erdos629.n_le G hGcol hGlist⟩
