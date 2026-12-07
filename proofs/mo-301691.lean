import OMAStatements.S_mo_301691

private lemma backward_iterate {R : Type} (n : ℕ) (x : ℕ → R) (k : ℕ) :
    (OMA.S_mo_301691.backward^[n]) x k = x (k + n) := by
  induction n generalizing x k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    dsimp [OMA.S_mo_301691.backward]
    rw [ih]
    congr 1
    omega

theorem OMA.solution : type_of% @OMA.S_mo_301691.main := by
  intro R _ s
  refine ⟨fun x => by ext k; rfl, s.sup id + 1, by omega, ?_⟩
  intro n hn x
  ext k
  rw [backward_iterate]
  dsimp [OMA.S_mo_301691.projection]
  have hnot : k + n ∉ s := by
    intro hmem
    have hle : id (k + n) ≤ s.sup id := Finset.le_sup hmem
    dsimp at hle
    omega
  simp [hnot]
