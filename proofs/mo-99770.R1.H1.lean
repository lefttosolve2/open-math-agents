import OMAReductions.R_mo_99770_R1

-- Step mo-99770.R1.H1: hypothesis H1 of reduction mo-99770.R1
-- Credit: @MatEE404

open SimpleGraph OMA.S_mo_99770

namespace OMA.SolMo99770

theorem no_square {n : ℕ} {G : SimpleGraph (Fin n)} (hg : HasGirthAtLeastSix G)
    {u w x y : Fin n} (huw : u ≠ w) (hxy : x ≠ y) (h1 : G.Adj u x) (h2 : G.Adj x w)
    (h3 : G.Adj w y) (h4 : G.Adj y u) : False := by
  have hux := G.ne_of_adj h1
  have hxw := G.ne_of_adj h2
  have hwy := G.ne_of_adj h3
  have hyu := G.ne_of_adj h4
  let p : G.Walk u u := .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))
  have hp : p.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    simp [Walk.cons_isPath_iff, Sym2.eq_iff, hux, hux.symm, hxw, hxw.symm, hwy, hwy.symm,
      hyu, hyu.symm, huw, huw.symm, hxy]
  have := hg u p hp
  simp [p] at this

theorem key {n : ℕ} (G : SimpleGraph (Fin n)) (hg : HasGirthAtLeastSix G)
    (hc : G.Colorable 2) :
    ∃ a b, a + b = n ∧ ∃ R : Fin b → Finset (Fin a),
      (∀ i j, i ≠ j → (R i ∩ R j).card ≤ 1) ∧ G.edgeSet.ncard = ∑ i, (R i).card := by
  classical
  obtain ⟨c⟩ := hc
  let A : Finset (Fin n) := Finset.univ.filter (fun v => c v = 0)
  let B : Finset (Fin n) := Finset.univ.filter (fun v => ¬ c v = 0)
  have hAB : A.card + B.card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun v : Fin n => c v = 0)
    simpa [A, B] using this
  have side : ∀ v w, G.Adj v w → (c v = 0 ↔ ¬ c w = 0) := by
    intro v w h
    have hne := c.valid h
    constructor
    · intro hv hw; exact hne (hv.trans hw.symm)
    · intro hw
      by_contra hv
      apply hne
      have h1 : ∀ z : Fin 2, ¬ z = 0 → z = 1 := by decide
      rw [h1 _ hv, h1 _ hw]
  have hbip : G.IsBipartiteWith (A : Set (Fin n)) (B : Set (Fin n)) := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_coe]
      exact Finset.disjoint_filter_filter_not _ _ _
    · intro v w h
      have := side v w h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
      tauto
  let eA : {x // x ∈ A} ≃ Fin A.card := A.equivFin
  let eB : Fin B.card ≃ {x // x ∈ B} := B.equivFin.symm
  let R : Fin B.card → Finset (Fin A.card) := fun i =>
    (A.attach.filter (fun x => G.Adj (eB i).1 x.1)).map eA.toEmbedding
  have memR : ∀ i (z : Fin A.card), z ∈ R i ↔ G.Adj (eB i).1 (eA.symm z).1 := by
    intro i z
    simp only [R, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨eA.symm z, h, by simp⟩
  have cardR : ∀ i, (R i).card = G.degree (eB i).1 := by
    intro i
    simp only [R, Finset.card_map]
    rw [← G.card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun x _ => x.1)
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact (G.mem_neighborFinset _ _).mpr hx.2
    · intro x _ y _ h
      exact Subtype.ext h
    · intro w hw
      rw [G.mem_neighborFinset] at hw
      have hA : w ∈ A := by
        have hb := (eB i).2
        simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        have := side _ _ hw
        tauto
      exact ⟨⟨w, hA⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hw⟩, rfl⟩
  refine ⟨A.card, B.card, hAB, R, ?_, ?_⟩
  · intro i j hij
    rw [Finset.card_le_one]
    intro p hp q hq
    rw [Finset.mem_inter, memR, memR] at hp hq
    by_contra hpq
    have hx : (eA.symm p).1 ≠ (eA.symm q).1 := by
      intro h
      exact hpq (eA.symm.injective (Subtype.ext h))
    have hu : (eB i).1 ≠ (eB j).1 := by
      intro h
      exact hij (eB.injective (Subtype.ext h))
    exact no_square hg hu hx hp.1 hp.2.symm hq.2 hq.1.symm
  · rw [← G.coe_edgeFinset, Set.ncard_coe_finset,
      ← isBipartiteWith_sum_degrees_eq_card_edges' hbip]
    simp_rw [cardR]
    rw [← Finset.sum_coe_sort B]
    exact (Equiv.sum_comp eB (fun x => G.degree x.1)).symm

end OMA.SolMo99770

theorem OMA.solution : OMA.R_mo_99770_R1.H1 := by
  let pack (a b : ℕ) : Finset (Finset (Fin a)) → ℕ :=
    Nat.rec (fun _ => 0)
      (fun _ prev used =>
        (Finset.univ.filter (fun x : Finset (Fin a) =>
          ∀ y ∈ used, (x ∩ y).card ≤ 1)).sup (fun x => x.card + prev (insert x used))) b
  obtain ⟨score, -⟩ := MO65Cap.packing_bounds pack (by intros; rfl) (by intros; rfl)
  intro n G hg hc
  obtain ⟨a, b, hab, R, lin, he⟩ := OMA.SolMo99770.key G hg hc
  rw [he]
  exact score n a b hab R lin
