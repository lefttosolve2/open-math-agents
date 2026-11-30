import OMAReductions.R_opg_domination_in_cubic_graphs_R1

-- Credit: @Oceanswave
/-! Direct proof of `opg-domination-in-cubic-graphs.R1.H1`: on a Hamiltonian cycle
`c 0, c 1, ..., c m, c 0` of a 3-connected cubic graph, every third vertex `{c i | i % 3 = 0}`
dominates the graph and has cardinality at most `⌈|V|/3⌉ = (|V| + 2) / 3`. -/

theorem OMA.solution : OMA.R_opg_domination_in_cubic_graphs_R1.H1 := by
  intro V _ _ G _ _ hcon hH
  obtain ⟨m, c, hbij, hadj⟩ := hH
  have hcardV : Fintype.card V = m + 1 := by
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  have hm : 3 < m + 1 := by have := hcon.1; omega
  have hadd1 : ∀ x : Fin (m + 1), (x + 1).val = (x.val + 1) % (m + 1) := fun x => by
    rw [Fin.val_add, Fin.val_one' (m + 1), Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]
  let I : Finset (Fin (m + 1)) := Finset.univ.filter (fun i : Fin (m + 1) => i.val % 3 = 0)
  refine ⟨I.image c, fun v => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := hbij.2 v
    rcases (show i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 by omega) with h0 | h1 | h2
    · exact Or.inl (Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩))
    · let j : Fin (m + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hji : j + 1 = i := Fin.ext (by
        rw [hadd1 j]
        have hj1 : j.val + 1 = i.val := by dsimp [j]; omega
        rw [hj1, Nat.mod_eq_of_lt i.isLt])
      exact Or.inr ⟨c j, Finset.mem_image_of_mem c
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by dsimp [j]; omega⟩), (hji ▸ hadj j).symm⟩
    · have hi1 : (i + 1).val % 3 = 0 := by
        rw [hadd1 i]
        by_cases hlt : i.val + 1 < m + 1
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have heq : i.val + 1 = m + 1 := by have := i.isLt; omega
          rw [heq, Nat.mod_self]
      exact Or.inr ⟨c (i + 1), Finset.mem_image_of_mem c
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i + 1), hi1⟩), hadj i⟩
  · rw [hcardV]
    have hI : I.card ≤ (Finset.range ((m + 1 + 2) / 3)).card :=
      Finset.card_le_card_of_injOn (fun i : Fin (m + 1) => i.val / 3)
        (fun i _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (show i.val / 3 < (m + 1 + 2) / 3 by have := i.isLt; omega)))
        (fun i hi j hj heq => Fin.ext (by
          dsimp only at heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
          omega))
    rw [Finset.card_range] at hI
    exact Finset.card_image_le.trans hI
