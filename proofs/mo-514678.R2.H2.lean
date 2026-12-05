import OMAReductions.R_mo_514678_R2

theorem OMA.solution : OMA.R_mo_514678_R2.H2 := by
  classical
  intro R consistent
  let E := fun a b : ℕ × Bool => R a.1 b.1 (xor a.2 b.2)
  let C (i : ℕ) (s : Bool) : Quot E := Quot.mk E (i,s)
  let pair (i : ℕ) : Set (Quot E) := {C i false, C i true}
  have nh (i : ℕ) : (pair i).Nonempty := ⟨C i false, by simp [pair]⟩
  let pick (S : Set (Quot E)) (h : S.Nonempty) := h.choose
  let chosen (i : ℕ) := pick (pair i) (nh i)
  have mem (i : ℕ) : chosen i = C i false ∨ chosen i = C i true := (nh i).choose_spec
  have different (i : ℕ) : C i false ≠ C i true := fun h => consistent i (Quot.eqvGen_exact h)
  refine ⟨fun i => decide (chosen i = C i true), ?_⟩
  intro i j k h
  have glue (s : Bool) : C i s = C j (xor s k) := by
    apply Quot.sound
    change R i j (xor s (xor s k))
    simpa using h
  have samePair : pair i = pair j := by
    cases k <;> simp [pair, glue false, glue true, Set.pair_comm]
  have sameChoice : chosen i = chosen j := by
    unfold chosen
    congr 1
  cases k
  · simp [← sameChoice, ← show C i true = C j true from glue true]
  · have eq := glue false
    change C i false = C j true at eq
    rcases mem i with e | e <;> simp [← sameChoice, ← eq, e, different i, Ne.symm (different i)]
