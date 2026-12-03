import OMAStatements.S_mo_301691

theorem OMA.solution : type_of% @OMA.S_mo_301691.main := by
  intro R _ s
  refine ⟨fun x => rfl, ?_⟩
  have key : ∀ n (x : ℕ → R) k, (OMA.S_mo_301691.backward^[n]) x k = x (k + n) := by
    intro n
    induction n with
    | zero => intro x k; rfl
    | succ n ih =>
      intro x k
      rw [Function.iterate_succ_apply, ih]
      show x (k + n + 1) = x (k + (n + 1))
      rw [Nat.add_assoc]
  refine ⟨s.sup id + 1, Nat.le_add_left 1 _, ?_⟩
  intro n hn x
  funext k
  rw [key]
  unfold OMA.S_mo_301691.projection
  rw [if_neg]
  · rfl
  intro hm
  have := Finset.le_sup (f := id) hm
  simp at this
  omega
