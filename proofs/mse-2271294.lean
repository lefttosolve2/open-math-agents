import OMAStatements.S_mse_2271294

open OMA.S_mse_2271294

private theorem cost_snoc {V : Type} (D : V → V → ℝ)
    (start finish last : V) (xs : List V) :
    cost D finish start (xs ++ [last]) =
      cost D last start xs + D last finish := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, cost, ih, add_assoc]

private theorem cost_reverse {V : Type} (D : V → V → ℝ)
    (hs : ∀ a b, D a b = D b a) (start finish : V) (xs : List V) :
    cost D finish start xs.reverse = cost D start finish xs := by
  induction xs generalizing start finish with
  | nil => exact hs start finish
  | cons x xs ih =>
    rw [List.reverse_cons, cost_snoc, ih, cost, hs x finish, add_comm]

theorem OMA.solution : type_of% @OMA.S_mse_2271294.main := by
  intro V D hs depot u v hne xs hu hv
  obtain ⟨front, rest, rfl⟩ := List.append_of_mem hu
  rcases List.mem_append.mp hv with hleft | hright
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem hleft
    refine ⟨_, List.reverse_perm _, ⟨rest.reverse, b.reverse, a.reverse, ?_⟩,
      cost_reverse D hs depot depot _⟩
    simp [List.append_assoc]
  · have htail : v ∈ rest := (List.mem_cons.mp hright).resolve_left hne.symm
    obtain ⟨b, c, rfl⟩ := List.append_of_mem htail
    exact ⟨_, List.Perm.refl _, ⟨front, b, c, rfl⟩, rfl⟩
