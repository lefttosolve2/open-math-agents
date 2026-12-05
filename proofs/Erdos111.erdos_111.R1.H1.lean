import OMAReductions.R_Erdos111_erdos_111_R1

-- Credit: @Oceanswave
/-! 2-coloring monochromatic-edge lower bound on `bipartiteDistance`, `n^2` upper bound on `hG`,
and `sSup` bridge (`Erdos111.erdos_111.R1.H1`). -/

open Filter Cardinal SimpleGraph
open scoped Classical

private lemma bipartiteDistance_gt_of_mono {V : Type} (G : SimpleGraph V) (S : Finset V) (K : ℕ)
    (hmono : ∀ f : V → Bool, 2 * K < ((S ×ˢ S).filter fun p => G.Adj p.1 p.2 ∧ f p.1 = f p.2).card) :
    K < Erdos111.bipartiteDistance (G.induce (S : Set V)) := by
  unfold Erdos111.bipartiteDistance
  let GS := G.induce (S : Set V)
  have hne : {k : ℕ | ∃ H : SimpleGraph (S : Set V), H ≤ GS ∧ H.IsBipartite ∧
      Set.ncard (GS.edgeSet \ H.edgeSet) = k}.Nonempty := by
    refine ⟨Set.ncard (GS.edgeSet \ (⊥ : SimpleGraph (S : Set V)).edgeSet), ⊥, bot_le, ?_, rfl⟩
    exact ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) (by intro _ _ h; exact h.elim)⟩
  have hge : K + 1 ≤ sInf {k : ℕ | ∃ H : SimpleGraph (S : Set V), H ≤ GS ∧ H.IsBipartite ∧
      Set.ncard (GS.edgeSet \ H.edgeSet) = k} := by
    refine le_csInf hne ?_
    rintro _ ⟨H, _, ⟨col⟩, rfl⟩
    let f : V → Bool := fun v =>
      if hv : v ∈ (S : Set V) then decide (col ⟨v, hv⟩ = (0 : Fin 2)) else false
    have hmono_f := hmono f
    let M := (S ×ˢ S).filter fun p => G.Adj p.1 p.2 ∧ f p.1 = f p.2
    let D_fin : Finset (Sym2 (S : Set V)) :=
      (Finset.univ : Finset (Sym2 (S : Set V))).filter fun e => e ∈ GS.edgeSet \ H.edgeSet
    have hD_coe : (D_fin : Set (Sym2 (S : Set V))) = GS.edgeSet \ H.edgeSet := by
      ext e
      simp [D_fin]
    have hncard_eq : Set.ncard (GS.edgeSet \ H.edgeSet) = D_fin.card := by
      rw [← hD_coe, Set.ncard_coe_finset]
    rw [hncard_eq]
    let cover : Finset (V × V) :=
      D_fin.biUnion fun e => {(e.out.1.1, e.out.2.1), (e.out.2.1, e.out.1.1)}
    have hM_sub : M ⊆ cover := by
      intro p hp
      simp only [M, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hu, hv⟩, hadj, hf_eq⟩ := hp
      have hcol_eq : col ⟨p.1, hu⟩ = col ⟨p.2, hv⟩ := by
        simp only [f, Finset.mem_coe.mpr hu, Finset.mem_coe.mpr hv, ↓reduceDIte] at hf_eq
        have h1 : (col ⟨p.1, hu⟩ = 0) ↔ (col ⟨p.2, hv⟩ = 0) := by
          constructor <;> intro h
          · rw [h] at hf_eq; simpa using hf_eq.symm
          · rw [h] at hf_eq; simpa using hf_eq
        have ha : (col ⟨p.1, hu⟩).1 < 2 := (col ⟨p.1, hu⟩).2
        have hb : (col ⟨p.2, hv⟩).1 < 2 := (col ⟨p.2, hv⟩).2
        by_cases h0 : col ⟨p.1, hu⟩ = 0
        · rw [h0, h1.mp h0]
        · have h0' : col ⟨p.2, hv⟩ ≠ 0 := fun h => h0 (h1.mpr h)
          apply Fin.ext
          have ha0 : (col ⟨p.1, hu⟩).1 ≠ 0 := fun h => h0 (Fin.ext h)
          have hb0 : (col ⟨p.2, hv⟩).1 ≠ 0 := fun h => h0' (Fin.ext h)
          omega
      let e : Sym2 (S : Set V) := s(⟨p.1, hu⟩, ⟨p.2, hv⟩)
      have he_mem : e ∈ D_fin := by
        simp only [D_fin, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff]
        refine ⟨hadj, fun hH => col.valid hH hcol_eq⟩
      simp only [cover, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨e, he_mem, ?_⟩
      have hout : s(e.out.1, e.out.2) = s(⟨p.1, hu⟩, ⟨p.2, hv⟩) := Quot.out_eq e
      rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact Prod.ext (congrArg Subtype.val h1).symm (congrArg Subtype.val h2).symm
      · right; exact Prod.ext (congrArg Subtype.val h2).symm (congrArg Subtype.val h1).symm
    have hcover_card : cover.card ≤ 2 * D_fin.card := by
      calc
        cover.card ≤ ∑ e ∈ D_fin, ({(e.out.1.1, e.out.2.1), (e.out.2.1, e.out.1.1)} : Finset (V × V)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ D_fin, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
        _ = 2 * D_fin.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hM_le : M.card ≤ 2 * D_fin.card := (Finset.card_le_card hM_sub).trans hcover_card
    have hmono_M : 2 * K < M.card := hmono_f
    omega
  exact Nat.lt_of_succ_le hge

private lemma hG_bddAbove {V : Type} (G : SimpleGraph V) {n : ℕ} (hn : 1 ≤ n) :
    BddAbove {k : ℕ | ∃ S : Set V, S.ncard = n ∧ Erdos111.bipartiteDistance (G.induce S) = k} := by
  refine ⟨n * n, ?_⟩
  rintro k ⟨S, hS_card, rfl⟩
  have hS_fin : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let Sfin : Finset V := hS_fin.toFinset
  have hSfin_card : Sfin.card = n := by
    rw [← Set.ncard_coe_finset]
    simpa [Sfin] using hS_card
  have hbot : Erdos111.bipartiteDistance (G.induce S) ≤
      Set.ncard ((G.induce S).edgeSet \ (⊥ : SimpleGraph S).edgeSet) := by
    refine Nat.sInf_le ⟨⊥, bot_le, ?_, rfl⟩
    exact ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) (by intro _ _ h; exact h.elim)⟩
  have hfin_sym : (Set.univ : Set (Sym2 S)).Finite := by
    have : Finite S := hS_fin.to_subtype
    exact Set.toFinite _
  have hedge_le : Set.ncard ((G.induce S).edgeSet \ (⊥ : SimpleGraph S).edgeSet) ≤ n * n := by
    have hsub : ((G.induce S).edgeSet \ (⊥ : SimpleGraph S).edgeSet) ⊆ (Set.univ : Set (Sym2 S)) :=
      Set.subset_univ _
    have h1 := Set.ncard_le_ncard hsub hfin_sym
    let φ : Sym2 S → V × V := fun q => (q.out.1.1, q.out.2.1)
    have hφ_inj : Set.InjOn φ (Set.univ : Set (Sym2 S)) := by
      intro q₁ _ q₂ _ heq
      have h1' : q₁.out.1 = q₂.out.1 := Subtype.ext (congrArg Prod.fst heq)
      have h2' : q₁.out.2 = q₂.out.2 := Subtype.ext (congrArg Prod.snd heq)
      have hout_eq : q₁.out = q₂.out := Prod.ext h1' h2'
      rw [← Quot.out_eq q₁, ← Quot.out_eq q₂, hout_eq]
    have hφ_maps : φ '' (Set.univ : Set (Sym2 S)) ⊆ ((Sfin ×ˢ Sfin : Finset (V × V)) : Set (V × V)) := by
      rintro _ ⟨q, _, rfl⟩
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Sfin, Set.Finite.mem_toFinset]
      exact ⟨q.out.1.2, q.out.2.2⟩
    have h2 : (Set.univ : Set (Sym2 S)).ncard ≤ n * n := by
      rw [← hφ_inj.ncard_image]
      have hle_prod := Set.ncard_le_ncard hφ_maps (Sfin ×ˢ Sfin).finite_toSet
      rw [Set.ncard_coe_finset, Finset.card_product, hSfin_card] at hle_prod
      exact hle_prod
    exact h1.trans h2
  exact hbot.trans hedge_le

theorem OMA.solution : OMA.R_Erdos111_erdos_111_R1.H1 := by
  intro h2 V G hchi
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨C, hC⟩ := exists_nat_gt B
  obtain ⟨N, hN⟩ := h2 V G hchi C
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  obtain ⟨S, hScard, hmono⟩ := hN n hnN
  have hbd_gt : C * n < Erdos111.bipartiteDistance (G.induce (S : Set V)) :=
    bipartiteDistance_gt_of_mono G S (C * n) (fun f => by rw [← mul_assoc]; exact hmono f)
  have hS_ncard : (S : Set V).ncard = n := by rw [Set.ncard_coe_finset, hScard]
  have hhG_ge : Erdos111.bipartiteDistance (G.induce (S : Set V)) ≤ Erdos111.hG G n := by
    unfold Erdos111.hG
    exact le_csSup (hG_bddAbove G hn1) ⟨(S : Set V), hS_ncard, rfl⟩
  have hnat : C * n < Erdos111.hG G n := lt_of_lt_of_le hbd_gt hhG_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr : (C : ℝ) * (n : ℝ) < (Erdos111.hG G n : ℝ) := by exact_mod_cast hnat
  have hdiv : (C : ℝ) < (Erdos111.hG G n : ℝ) / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr hr
  linarith
