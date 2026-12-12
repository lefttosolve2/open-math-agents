import OMAReductions.R_Erdos107_variants_hmpt_bound_R1_H1_R1

private def orient (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem OMA.solution : OMA.R_Erdos107_variants_hmpt_bound_R1_H1_R1.H1 := by
  intro k hk g hpos
  change ∀ a b c : Fin k, a < b → b < c → 0 < orient (g a) (g b) (g c) at hpos
  have edge (i : Fin k) : ∃ j : Fin k, g j ≠ g i ∧
      ∀ l : Fin k, l ≠ i → l ≠ j → 0 < orient (g i) (g j) (g l) := by
    have hi := i.isLt
    let j : Fin k := if h : i.1 + 1 < k then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩
    have hj : j.1 = if i.1 + 1 < k then i.1 + 1 else 0 := by dsimp [j]; split_ifs <;> rfl
    have left (l : Fin k) (hli : l ≠ i) (hlj : l ≠ j) : 0 < orient (g i) (g j) (g l) := by
      have := l.isLt; have := Fin.val_ne_of_ne hli; have := Fin.val_ne_of_ne hlj
      have h : (i < j ∧ j < l) ∨ (j < l ∧ l < i) ∨ (l < i ∧ i < j) := by
        simp only [Fin.lt_def]; split_ifs at hj <;> omega
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact hpos i j l a b
      · rw [show orient (g i) (g j) (g l) = orient (g j) (g l) (g i) by unfold orient; ring]
        exact hpos j l i a b
      · rw [show orient (g i) (g j) (g l) = orient (g l) (g i) (g j) by unfold orient; ring]
        exact hpos l i j a b
    let l : Fin k := if h : i.1 + 2 < k then ⟨i.1 + 2, h⟩ else ⟨i.1 + 2 - k, by omega⟩
    have hl' : l.1 = if i.1 + 2 < k then i.1 + 2 else i.1 + 2 - k := by dsimp [l]; split_ifs <;> rfl
    have hl := left l (fun h => by have := congrArg Fin.val h; split_ifs at hl' <;> omega)
      (fun h => by have := congrArg Fin.val h; split_ifs at hj hl' <;> omega)
    exact ⟨j, fun he => by simp [he, orient] at hl, left⟩
  refine ⟨fun i l he => by_contra fun hli => ?_, fun _ ⟨i, hi⟩ hmem => ?_⟩
  · obtain ⟨j, hji, hleft⟩ := edge i
    have h := hleft l (Ne.symm hli) fun h => hji (h ▸ he.symm)
    simp [← he, orient] at h
  · subst hi
    obtain ⟨j, hji, hleft⟩ := edge i
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x = g j ∨ 0 < orient (g i) (g j) x}
    have hsub : Set.range g \ {g i} ⊆ S := by
      rintro _ ⟨⟨l, rfl⟩, hli⟩
      by_cases h : l = j
      · exact Or.inl (congrArg g h)
      · exact Or.inr (hleft l (fun e => hli (congrArg g e)) h)
    have hconv : Convex ℝ S := by
      intro x hx y hy s t hs ht hst
      rcases eq_or_lt_of_le hs with rfl | hs'
      · simpa [show t = 1 by linarith] using hy
      rcases eq_or_lt_of_le ht with rfl | ht'
      · simpa [show s = 1 by linarith] using hx
      have hmix : orient (g i) (g j) (s • x + t • y) =
          s * orient (g i) (g j) x + t * orient (g i) (g j) y := by
        rw [show t = 1 - s by linarith]; simp [orient]; ring
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact Or.inl (by rw [← add_smul, hst, one_smul])
      all_goals exact Or.inr (by rw [hmix]; nlinarith [show orient (g i) (g j) (g j) = 0 by unfold orient; ring])
    rcases convexHull_min hsub hconv hmem with h | h
    · exact hji h.symm
    · simp [orient] at h
