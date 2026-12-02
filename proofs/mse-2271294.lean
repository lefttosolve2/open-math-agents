import OMAStatements.S_mse_2271294

theorem OMA.solution : type_of% @OMA.S_mse_2271294.main := by
  intro V D hs depot u v hne xs hu hv
  have hcost_concat : ∀ (x y finish : V) (l : List V),
      OMA.S_mse_2271294.cost D finish x (l ++ [y]) =
        OMA.S_mse_2271294.cost D y x l + D y finish := by
    intro x y finish l
    induction l generalizing x with
    | nil => simp [OMA.S_mse_2271294.cost]
    | cons z zs ih =>
      simp only [List.cons_append, OMA.S_mse_2271294.cost, ih z]
      ring
  have hcost_rev : ∀ (start finish : V) (l : List V),
      OMA.S_mse_2271294.cost D start finish l.reverse =
        OMA.S_mse_2271294.cost D finish start l := by
    intro start finish l
    induction l generalizing start with
    | nil => simp [OMA.S_mse_2271294.cost, hs]
    | cons z zs ih =>
      rw [List.reverse_cons, hcost_concat, ih z, hs z start]
      simp only [OMA.S_mse_2271294.cost]
      ring
  have horder : OMA.S_mse_2271294.before u v xs ∨ OMA.S_mse_2271294.before v u xs := by
    obtain ⟨a, r, rfl⟩ := List.append_of_mem hu
    rw [List.mem_append, List.mem_cons] at hv
    rcases hv with hva | rfl | hvr
    · obtain ⟨a₁, a₂, rfl⟩ := List.append_of_mem hva
      right
      exact ⟨a₁, a₂, r, by simp [List.append_assoc]⟩
    · exact (hne rfl).elim
    · obtain ⟨b, c, rfl⟩ := List.append_of_mem hvr
      left
      exact ⟨a, b, c, rfl⟩
  rcases horder with huv | hvu
  · exact ⟨xs, List.Perm.refl xs, huv, rfl⟩
  · rcases hvu with ⟨a, b, c, rfl⟩
    refine ⟨(a ++ v :: (b ++ u :: c)).reverse, List.reverse_perm _, ?_, hcost_rev depot depot _⟩
    exact ⟨c.reverse, b.reverse, a.reverse, by simp [List.reverse_append, List.append_assoc]⟩
