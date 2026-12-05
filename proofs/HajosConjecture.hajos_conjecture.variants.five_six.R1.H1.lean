import OMAReductions.R_HajosConjecture_hajos_conjecture_variants_five_six_R1

-- Step HajosConjecture.hajos_conjecture.variants.five_six.R1.H1: hypothesis H1 of reduction HajosConjecture.hajos_conjecture.variants.five_six.R1
-- Credit: @sdphadke
-- H1 := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ), k = 5 ∨ k = 6 →     (k : ℕ∞) ≤ G.chromaticNumber → ¬ G.CliqueFree k →       ContainsSubdivision (completeGraph (Fin k)) G

theorem OMA.solution : OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R1.H1 := by
  intro V _ G k hk hχ hnc
  classical
  -- ¬ CliqueFree k gives an actual k-clique (IsNClique = clique + card = k).
  obtain ⟨t, ht⟩ : ∃ t : Finset V, G.IsNClique k t := by
    simpa [SimpleGraph.CliqueFree] using hnc
  obtain ⟨ht_clique, ht_card⟩ := ht
  -- Enumerate the k-clique by `Fin k`.
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans ht_card)
  let f : Fin k → V := fun i => (e.symm i : V)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h2 : e.symm i = e.symm j := Subtype.ext hij
    exact e.symm.injective h2
  have mem_f : ∀ i, f i ∈ t := fun i => (e.symm i).2
  -- Each K_k edge maps to the single edge of G between the corresponding clique vertices.
  let P : ∀ w w', (SimpleGraph.completeGraph (Fin k)).Adj w w' → G.Walk (f w) (f w') :=
    fun w w' hw => (ht_clique (mem_f w) (mem_f w')
      (fun h => (SimpleGraph.top_adj w w').mp hw (hf_inj h))).toWalk
  refine ⟨f, P, ⟨hf_inj, ?_, ?_, ?_⟩⟩
  · intro w w' hw
    have hne : f w ≠ f w' := fun h => (SimpleGraph.top_adj w w').mp hw (hf_inj h)
    have hpath : (SimpleGraph.Walk.cons (ht_clique (mem_f w) (mem_f w')
        (fun h => (SimpleGraph.top_adj w w').mp hw (hf_inj h)))
        SimpleGraph.Walk.nil).IsPath :=
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simpa using hne)
    exact hpath
  · -- A length-1 walk has no internal vertices.
    intro w w' hw x hx
    have hempty : (P w w' hw).support.tail.dropLast = [] := rfl
    rw [hempty] at hx
    exact (List.not_mem_nil hx).elim
  · intro w₁ w₁' h₁ w₂ w₂' h₂ _ x hx
    have hempty : (P w₁ w₁' h₁).support.tail.dropLast = [] := rfl
    rw [hempty] at hx
    exact (List.not_mem_nil hx).elim

