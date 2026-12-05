import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1

/-!
# Iterated Doubling Regularization and Canonicalization for Total Coloring

Reduces the total coloring conjecture for finite simple graphs of maximum degree at least 6
to regular simple graphs on `Fin n` via iterated graph doubling and equivalence transport.
-/

open SimpleGraph

namespace OMA.TotalColoringRegularize

private lemma totalColorable_of_inj_hom {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    {k : ℕ} (hc : H.TotalColorable k) : G.TotalColorable k := by
  rcases hc with ⟨c, hc_v, hc_e, hc_ve⟩
  have hmap_mem : ∀ e : G.edgeSet, Sym2.map f (e : Sym2 V) ∈ H.edgeSet := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact hf_adj u v he
  let mapE : G.edgeSet → H.edgeSet := fun e => ⟨Sym2.map f (e : Sym2 V), hmap_mem e⟩
  refine ⟨fun x => match x with
    | Sum.inl v => c (Sum.inl (f v))
    | Sum.inr e => c (Sum.inr (mapE e)), ?_, ?_, ?_⟩
  · intro u v huv
    exact hc_v (f u) (f v) (hf_adj u v huv)
  · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
    apply hc_e (mapE e₁) (mapE e₂)
    · intro heq
      apply hne
      apply Subtype.ext
      exact Sym2.map.injective hf_inj (congrArg Subtype.val heq)
    · exact ⟨f v, Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩, Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩⟩
  · intro v e hv
    exact hc_ve (f v) (mapE e) (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)

private lemma totalChromaticNumber_le_of_inj_hom {V W : Type*}
    [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    (f : V → W) (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) :
    G.totalChromaticNumber ≤ H.totalChromaticNumber := by
  have hne : {k | H.TotalColorable k}.Nonempty := ⟨_, H.totalColorable_card_add_card⟩
  have hcol : H.TotalColorable H.totalChromaticNumber := Nat.sInf_mem hne
  exact Nat.sInf_le (totalColorable_of_inj_hom f hf_inj hf_adj hcol)

private def doubleStep {V : Type} [Fintype V] [DecidableEq V]
    (Δ : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph (V × Bool) where
  Adj p q := (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (p.2 ≠ q.2 ∧ p.1 = q.1 ∧ G.degree p.1 < Δ)
  symm := ⟨fun p q h => by
    rcases h with ⟨hb, hadj⟩ | ⟨hb, hv, hlt⟩
    · exact Or.inl ⟨hb.symm, G.symm.symm _ _ hadj⟩
    · exact Or.inr ⟨hb.symm, hv.symm, hv ▸ hlt⟩⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, hadj⟩ | ⟨hb, _, _⟩
    · exact G.loopless.irrefl p.1 hadj
    · exact hb rfl⟩

private instance instDecidableRelDoubleStep {V : Type} [Fintype V] [DecidableEq V]
    (Δ : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (doubleStep Δ G).Adj :=
  fun p q =>
    inferInstanceAs (Decidable ((p.2 = q.2 ∧ G.Adj p.1 q.1) ∨
      (p.2 ≠ q.2 ∧ p.1 = q.1 ∧ G.degree p.1 < Δ)))

private lemma doubleStep_degree {V : Type} [Fintype V] [DecidableEq V]
    (Δ : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (p : V × Bool) :
    (doubleStep Δ G).degree p =
      if G.degree p.1 < Δ then G.degree p.1 + 1 else G.degree p.1 := by
  rcases p with ⟨v, b⟩
  let S : Finset (V × Bool) := (G.neighborFinset v).image (fun w => (w, b))
  have hcardS : S.card = G.degree v := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    rfl
  split_ifs with hlt
  · have hmem_not : (v, !b) ∉ S := by
      simp only [S, Finset.mem_image, Prod.mk.injEq, not_exists, not_and]
      intro w _ _ hb
      cases b <;> simp at hb
    have hnf : (doubleStep Δ G).neighborFinset (v, b) = insert (v, !b) S := by
      ext ⟨w, c⟩
      simp only [mem_neighborFinset, Finset.mem_insert, S, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro (⟨hbc, hadj⟩ | ⟨hbc, hvw, _⟩)
        · right
          exact ⟨w, hadj, rfl, hbc⟩
        · left
          refine ⟨hvw.symm, ?_⟩
          cases b <;> cases c <;> simp_all
      · rintro (⟨rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩)
        · right
          refine ⟨?_, rfl, hlt⟩
          cases b <;> simp
        · left
          exact ⟨rfl, hu⟩
    rw [SimpleGraph.degree, hnf, Finset.card_insert_of_notMem hmem_not, hcardS]
  · have hnf : (doubleStep Δ G).neighborFinset (v, b) = S := by
      ext ⟨w, c⟩
      simp only [mem_neighborFinset, S, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro (⟨hbc, hadj⟩ | ⟨_, _, hlt'⟩)
        · exact ⟨w, hadj, rfl, hbc⟩
        · exact False.elim (hlt hlt')
      · rintro ⟨u, hu, rfl, rfl⟩
        exact Or.inl ⟨rfl, hu⟩
    rw [SimpleGraph.degree, hnf, hcardS]

private lemma exists_regular_embedding (Δ : ℕ) :
    ∀ (k : ℕ) {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ Δ) →
      (∀ v, Δ - k ≤ G.degree v) →
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (H : SimpleGraph W) (_ : DecidableRel H.Adj) (f : V → W),
        Function.Injective f ∧ (∀ u v, G.Adj u v → H.Adj (f u) (f v)) ∧
        (∀ w, H.degree w = Δ)
  | 0, V, _, _, G, _, hle, hge => by
    refine ⟨V, inferInstance, inferInstance, G, inferInstance, id,
      Function.injective_id, fun _ _ h => h, fun v => ?_⟩
    have h1 := hle v
    have h2 := hge v
    omega
  | k + 1, V, _, _, G, _, hle, hge => by
    let G' := doubleStep Δ G
    have hle' : ∀ p, G'.degree p ≤ Δ := by
      intro p
      rw [doubleStep_degree]
      split_ifs with hlt
      · omega
      · exact hle p.1
    have hge' : ∀ p, Δ - k ≤ G'.degree p := by
      intro p
      rw [doubleStep_degree]
      have h1 := hle p.1
      have h2 := hge p.1
      split_ifs with hlt <;> omega
    rcases exists_regular_embedding Δ k G' hle' hge' with
      ⟨W, hFW, hDEW, H, hDRH, g, hg_inj, hg_adj, hreg⟩
    refine ⟨W, hFW, hDEW, H, hDRH, fun v => g (v, false), ?_, ?_, hreg⟩
    · intro u v huv
      exact (Prod.mk.inj (hg_inj huv)).1
    · intro u v huv
      exact hg_adj (u, false) (v, false) (Or.inl ⟨rfl, huv⟩)

private def transportGraph {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) : SimpleGraph W where
  Adj u v := G.Adj (e.symm u) (e.symm v)
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

private instance instDecidableRelTransport {V W : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ W) : DecidableRel (transportGraph G e).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj (e.symm u) (e.symm v)))

private lemma transportGraph_degree {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ W) (w : W) :
    (transportGraph G e).degree w = G.degree (e.symm w) := by
  simp only [SimpleGraph.degree]
  refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
  · intro x hx
    rw [mem_neighborFinset] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    exact e.symm.injective h
  · intro y hy
    refine ⟨e y, ?_, e.symm_apply_apply y⟩
    rw [mem_neighborFinset] at hy ⊢
    change G.Adj (e.symm w) (e.symm (e y))
    rwa [e.symm_apply_apply]

end OMA.TotalColoringRegularize

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1.H1 := by
  intro hreg V _ _ G _ hΔ
  let Δ := G.maxDegree
  have hle : ∀ v, G.degree v ≤ Δ := fun v => G.degree_le_maxDegree v
  have hge : ∀ v, Δ - Δ ≤ G.degree v := fun _ => by omega
  rcases OMA.TotalColoringRegularize.exists_regular_embedding Δ Δ G hle hge with
    ⟨W, hFW, hDEW, H, hDRH, f, hf_inj, hf_adj, hHreg⟩
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) :=
    OMA.TotalColoringRegularize.transportGraph H e
  have hH'reg : ∀ w : Fin (Fintype.card W), H'.degree w = Δ := by
    intro w
    rw [OMA.TotalColoringRegularize.transportGraph_degree]
    exact hHreg (e.symm w)
  have hbound : H'.totalChromaticNumber ≤ Δ + 2 :=
    hreg (Fintype.card W) Δ H' hΔ hH'reg
  have hmono : G.totalChromaticNumber ≤ H'.totalChromaticNumber := by
    refine OMA.TotalColoringRegularize.totalChromaticNumber_le_of_inj_hom
      (fun v => e (f v)) (e.injective.comp hf_inj) ?_
    intro u v huv
    change H.Adj (e.symm (e (f u))) (e.symm (e (f v)))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact hf_adj u v huv
  exact le_trans hmono hbound
