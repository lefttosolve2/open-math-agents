import OMAStatements.S_arxiv_2212_06563

open OMA.S_arxiv_2212_06563
open SimpleGraph

-- Wang and Yang (arXiv:2212.06563, §1) give the five-cycle as a counterexample.
private theorem fiveCycle_mad : MadLt (cycleGraph 5) (8 / 3) := by
  intro S hS
  -- Each ordered adjacent pair is counted among the neighbors of its first vertex.
  let neighbors := fun v : Fin 5 => ({v} : Finset (Fin 5)) ×ˢ (cycleGraph 5).neighborFinset v
  have hsubset :
      ((S ×ˢ S).filter (fun p => (cycleGraph 5).Adj p.1 p.2)) ⊆ S.biUnion neighbors := by
    intro p hp
    obtain ⟨hpS, hpAdj⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨p.1, (Finset.mem_product.mp hpS).1,
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, (mem_neighborFinset _ _ _).mpr hpAdj⟩⟩
  have hcount :
      ((S ×ˢ S).filter (fun p => (cycleGraph 5).Adj p.1 p.2)).card ≤ S.card * 2 := by
    calc
      _ ≤ (S.biUnion neighbors).card := Finset.card_le_card hsubset
      _ ≤ ∑ v ∈ S, (neighbors v).card := Finset.card_biUnion_le
      _ = S.card * 2 := by
        simp [neighbors, card_neighborFinset_eq_degree, cycleGraph_degree_three_le]
  have hpos : (0 : ℚ) < S.card := by exact_mod_cast hS.card_pos
  calc
    avgDegOn (cycleGraph 5) S ≤ 2 := by
      unfold avgDegOn
      apply (div_le_iff₀ hpos).mpr
      exact_mod_cast hcount.trans_eq (Nat.mul_comm _ _)
    _ < 8 / 3 := by norm_num

private theorem fiveCycle_neighborColors_ne {f : Fin 5 → Fin 4}
    (hf : IsOddColoring (cycleGraph 5) 4 f) (v : Fin 5) :
    f (v - 1) ≠ f (v + 1) := by
  have hneighbors := cycleGraph_neighborFinset (n := 3) (v := v)
  have hadj : (cycleGraph 5).Adj v (v - 1) := by
    rw [← mem_neighborFinset, hneighbors]
    simp
  obtain ⟨a, ha⟩ := hf.2 v ⟨v - 1, hadj⟩
  rw [← Finset.filter_filter, ← neighborFinset_eq_filter, hneighbors] at ha
  -- Equal colors at the two neighbors give multiplicities zero and two.
  intro heq
  by_cases hc : f (v + 1) = a
  · have hdistinct : v - 1 ≠ v + 1 :=
      (by decide : ∀ w : Fin 5, w - 1 ≠ w + 1) v
    have htwo : ¬ Odd (2 : ℕ) := by decide
    exact htwo (by
      simpa [Finset.filter_insert, Finset.filter_singleton, heq, hc, Finset.card_pair hdistinct]
        using ha)
  · simp [Finset.filter_insert, Finset.filter_singleton, heq, hc] at ha

private theorem fiveCycle_noOddColoring (f : Fin 5 → Fin 4) :
    ¬ IsOddColoring (cycleGraph 5) 4 f := by
  intro hf
  -- Every two distinct vertices are adjacent or share a neighbor.
  have hclose : ∀ u v : Fin 5, u ≠ v → (cycleGraph 5).Adj u v ∨
      ∃ w : Fin 5, (u = w - 1 ∧ v = w + 1) ∨ (v = w - 1 ∧ u = w + 1) := by
    decide
  have hinj : Function.Injective f := by
    intro u v huv
    by_contra hne
    rcases hclose u v hne with hadj | ⟨w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hf.1 u v hadj huv
    · exact fiveCycle_neighborColors_ne hf w huv
    · exact fiveCycle_neighborColors_ne hf w huv.symm
  simpa using Fintype.card_le_of_injective f hinj

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_06563.main := by
  intro h
  have hbound : 4 * (↑(4 : ℕ) : ℚ) / ((↑(4 : ℕ) : ℚ) + 2) = 8 / 3 := by norm_num
  have hmad := fiveCycle_mad
  rw [← hbound] at hmad
  obtain ⟨f, hf⟩ := h (Fin 5) (cycleGraph 5) hmad
  exact fiveCycle_noOddColoring f hf
