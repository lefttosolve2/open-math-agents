import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1

-- Credit: @dogaozden

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

theorem OMA.DirCycSmall.exists_out {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (v : V) (h : 1 ≤ outdegree G v) : ∃ w, G.Adj v w := by
  unfold outdegree at h
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card)
  exact ⟨w, (Finset.mem_filter.1 hw).2⟩

theorem OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1.H1_holds :
    OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1.H1 := by
  intro V _ _ G _ k hO _ hk hk1
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk1 with rfl | rfl
  · refine ⟨fun _ => v₀, fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega),
      fun i => by have := i.isLt; omega⟩
  · obtain ⟨v₁, h01⟩ := OMA.DirCycSmall.exists_out G v₀ (hk v₀)
    obtain ⟨v₂, h12⟩ := OMA.DirCycSmall.exists_out G v₁ (hk v₁)
    have n01 : v₀ ≠ v₁ := by
      rintro rfl
      exact hO _ _ h01 h01
    have n12 : v₁ ≠ v₂ := by
      rintro rfl
      exact hO _ _ h12 h12
    have n02 : v₀ ≠ v₂ := by
      rintro rfl
      exact hO _ _ h01 h12
    refine ⟨![v₀, v₁, v₂], ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
    · intro i
      fin_cases i
      · simpa using h01
      · simpa using h12
