import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R5.H2.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R1.H2.R1.H2.R3
-- Credit: @josusanmartin
-- Greedily pick a point and discard the at most 10 points sharing one of its three values, then recurse.

open EuclideanGeometry

lemma oma_fiber_sdiff (f : ℝ² → ℝ) (W : Finset ℝ²) (v : ℝ²) (hv : v ∈ W)
    (hW : ∀ G ⊆ W, (∀ w ∈ G, f w = f v) → G.card ≤ 4) :
    ((W.filter (fun w => f w = f v)) \ {v}).card ≤ 3 := by
  classical
  have h4 := hW (W.filter (fun w => f w = f v)) (Finset.filter_subset _ _)
    (fun w hw => (Finset.mem_filter.mp hw).2)
  have hsub : {v} ⊆ W.filter (fun w => f w = f v) := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_filter.mpr ⟨hv, rfl⟩
  rw [Finset.card_sdiff_of_subset hsub]
  simp only [Finset.card_singleton]
  omega

lemma oma_greedy (f : Fin 3 → ℝ² → ℝ) : ∀ n : ℕ, ∀ W : Finset ℝ², W.card ≤ n →
    (∀ i v, ∀ G ⊆ W, (∀ w ∈ G, f i w = f i v) → G.card ≤ 4) →
    ∃ T ⊆ W, W.card ≤ 10 * T.card ∧ ∀ i, Set.InjOn (f i) (T : Set ℝ²) := by
  classical
  intro n
  induction n with
  | zero =>
    intro W hW _
    refine ⟨∅, Finset.empty_subset _, by omega, fun i => by simp⟩
  | succ n ih =>
    intro W hW hf
    rcases W.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · subst h
      exact ⟨∅, Finset.empty_subset _, by simp, fun i => by simp⟩
    set N := W.filter (fun w => ∃ i, f i w = f i v) with hN
    have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hv, 0, rfl⟩
    have hNc : N.card ≤ 10 := by
      have hs : N \ {v} ⊆ ((W.filter (fun w => f 0 w = f 0 v)) \ {v} ∪
          (W.filter (fun w => f 1 w = f 1 v)) \ {v}) ∪ (W.filter (fun w => f 2 w = f 2 v)) \ {v} := by
        intro x hx
        rw [Finset.mem_sdiff, Finset.mem_filter] at hx
        obtain ⟨⟨hxW, i, hi⟩, hxv⟩ := hx
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
        fin_cases i
        · exact Or.inl (Or.inl ⟨⟨hxW, hi⟩, hxv⟩)
        · exact Or.inl (Or.inr ⟨⟨hxW, hi⟩, hxv⟩)
        · exact Or.inr ⟨⟨hxW, hi⟩, hxv⟩
      have c1 := Finset.card_le_card hs
      have u1 := Finset.card_union_le (((W.filter (fun w => f 0 w = f 0 v)) \ {v} ∪
          (W.filter (fun w => f 1 w = f 1 v)) \ {v})) ((W.filter (fun w => f 2 w = f 2 v)) \ {v})
      have u2 := Finset.card_union_le ((W.filter (fun w => f 0 w = f 0 v)) \ {v})
          ((W.filter (fun w => f 1 w = f 1 v)) \ {v})
      have a0 := oma_fiber_sdiff (f 0) W v hv (hf 0 v)
      have a1 := oma_fiber_sdiff (f 1) W v hv (hf 1 v)
      have a2 := oma_fiber_sdiff (f 2) W v hv (hf 2 v)
      have hvs : {v} ⊆ N := Finset.singleton_subset_iff.mpr hvN
      rw [Finset.card_sdiff_of_subset hvs, Finset.card_singleton] at c1
      have : 1 ≤ N.card := Finset.card_pos.mpr ⟨v, hvN⟩
      omega
    have hNW : N ⊆ W := Finset.filter_subset _ _
    have hcW : (W \ N).card + N.card = W.card := Finset.card_sdiff_add_card_eq_card hNW
    have hNpos : 1 ≤ N.card := Finset.card_pos.mpr ⟨v, hvN⟩
    obtain ⟨T', hT'W, hT'c, hT'i⟩ := ih (W \ N) (by omega)
      (fun i u G hG hGu => hf i u G (hG.trans Finset.sdiff_subset) hGu)
    have hvT' : v ∉ T' := fun h => (Finset.mem_sdiff.mp (hT'W h)).2 hvN
    have hfar : ∀ y ∈ T', ∀ i, f i y ≠ f i v := by
      intro y hy i he
      have hy' := Finset.mem_sdiff.mp (hT'W hy)
      exact hy'.2 (Finset.mem_filter.mpr ⟨hy'.1, i, he⟩)
    refine ⟨insert v T', ?_, ?_, ?_⟩
    · exact Finset.insert_subset hv (hT'W.trans Finset.sdiff_subset)
    · rw [Finset.card_insert_of_notMem hvT']
      omega
    · intro i x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exact absurd hxy.symm (hfar y hy i)
      · exact absurd hxy (hfar x hx i)
      · exact hT'i i hx hy hxy

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3.H1 := by
  intro W f h
  apply oma_greedy f W.card W le_rfl
  intro i v G hG hGv
  refine le_trans (Finset.card_le_card ?_) (h i (f i v))
  intro w hw
  exact Finset.mem_filter.mpr ⟨hG hw, hGv w hw⟩
