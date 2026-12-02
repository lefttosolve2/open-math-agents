import OMAStatements.S_mo_301691

theorem OMA.solution : type_of% @OMA.S_mo_301691.main := by
  intro R _ s
  have hiter : ∀ (n : ℕ) (x : ℕ → R) (k : ℕ),
      (OMA.S_mo_301691.backward^[n]) x k = x (k + n) := by
    intro n
    induction n with
    | zero =>
      intro x k
      simp
    | succ n ih =>
      intro x k
      rw [Function.iterate_succ_apply', OMA.S_mo_301691.backward, ih]
      congr 1
      omega
  refine ⟨fun x => by funext k; rfl, s.sup id + 1, by omega, fun n hn x => ?_⟩
  funext k
  rw [hiter]
  simp only [OMA.S_mo_301691.projection, Pi.zero_apply]
  rw [if_neg]
  intro hmem
  have hle : k + n ≤ s.sup id := Finset.le_sup (f := id) hmem
  omega
