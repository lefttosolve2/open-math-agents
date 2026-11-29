import OMAReductions.R_mse_1688329_R1_H2_R1

/-!
Proof of OMA.R_mse_1688329_R1_H2_R1.H1:
Count non-backtracking two-edge walks (u, w) starting at v. Their cardinality
equals ∑ u ∈ G.neighborFinset v, (G.degree u - 1), which exceeds (V \ {v}).card.
By Finset pigeonhole, two distinct pairs share the same endpoint w ≠ v, yielding
distinct neighbors u₁ ≠ u₂ of v both adjacent to w and hence a 4-cycle.
-/

theorem OMA.solution : OMA.R_mse_1688329_R1_H2_R1.H1 := by
  intro V _ _ G _ v hcard
  let S : Finset (Σ _ : V, V) :=
    (G.neighborFinset v).sigma (fun u => (G.neighborFinset u).erase v)
  have hScard : S.card = ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hv_mem : v ∈ G.neighborFinset u := by
      rw [SimpleGraph.mem_neighborFinset] at hu ⊢
      exact hu.symm
    rw [Finset.card_erase_of_mem hv_mem, SimpleGraph.card_neighborFinset_eq_degree]
  let T : Finset V := Finset.univ.erase v
  have hTcard : T.card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hlt : T.card < S.card := by
    rw [hTcard, hScard]
    exact hcard
  have hmaps : Set.MapsTo (fun p : Σ _ : V, V => p.2) (↑S : Set (Σ _ : V, V)) (↑T : Set V) := by
    intro p hp
    rw [Finset.mem_coe] at hp ⊢
    rw [Finset.mem_sigma] at hp
    rw [Finset.mem_erase]
    exact ⟨Finset.ne_of_mem_erase hp.2, Finset.mem_univ _⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  rcases p₁ with ⟨u₁, w₁⟩
  rcases p₂ with ⟨u₂, w₂⟩
  change w₁ = w₂ at heq
  subst w₂
  have hu₁₂ : u₁ ≠ u₂ := by
    intro h
    apply hne
    rw [h]
  rw [Finset.mem_sigma] at hp₁ hp₂
  have hvu₁ : G.Adj v u₁ := (SimpleGraph.mem_neighborFinset G v u₁).mp hp₁.1
  have hvu₂ : G.Adj v u₂ := (SimpleGraph.mem_neighborFinset G v u₂).mp hp₂.1
  have hwv : w₁ ≠ v := Finset.ne_of_mem_erase hp₁.2
  have hu₁w : G.Adj u₁ w₁ :=
    (SimpleGraph.mem_neighborFinset G u₁ w₁).mp (Finset.mem_of_mem_erase hp₁.2)
  have hu₂w : G.Adj u₂ w₁ :=
    (SimpleGraph.mem_neighborFinset G u₂ w₁).mp (Finset.mem_of_mem_erase hp₂.2)
  have hvu₁_ne : v ≠ u₁ := G.ne_of_adj hvu₁
  have hvu₂_ne : v ≠ u₂ := G.ne_of_adj hvu₂
  have hu₁w_ne : u₁ ≠ w₁ := G.ne_of_adj hu₁w
  have hu₂w_ne : u₂ ≠ w₁ := G.ne_of_adj hu₂w
  let p : G.Walk v v :=
    SimpleGraph.Walk.cons hvu₁
      (SimpleGraph.Walk.cons hu₁w
        (SimpleGraph.Walk.cons hu₂w.symm
          (SimpleGraph.Walk.cons hvu₂.symm SimpleGraph.Walk.nil)))
  refine ⟨v, p, 2, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def]
      dsimp [p]
      simp [hvu₁_ne, hvu₂_ne, hwv, hwv.symm, hu₁₂, hu₁w_ne, hu₂w_ne.symm]
    · simp [p]
    · simp [p, hvu₁_ne.symm, hvu₂_ne.symm, hwv, hu₁₂, hu₁w_ne, hu₂w_ne.symm]
  · simp [p]
