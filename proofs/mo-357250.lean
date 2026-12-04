import OMAStatements.S_mo_357250

open OMA.S_mo_357250


lemma step (n : ℕ) [NeZero n] (hn : 3 ≤ n) (A B : ZMod n → Bool) (h : Flip A B) :
    (Finset.univ.filter (fun j => A j = false)).card ≡
      (Finset.univ.filter (fun j => B j = false)).card [MOD 3] := by
  obtain ⟨i, h1, h2, hB⟩ := h
  have nz (k : ℕ) (h0 : 0 < k) (h3 : k < 3) : (k : ZMod n) ≠ 0 := fun h =>
    by have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff k n).mp h); omega
  have n1 : (1 : ZMod n) ≠ 0 := by simpa using nz 1 (by omega) (by omega)
  have n2 : (2 : ZMod n) ≠ 0 := by simpa using nz 2 (by omega) (by omega)
  have n12 : i + 1 ≠ i + 2 := by
    intro h0
    have : (1 : ZMod n) = 2 := add_left_cancel h0
    exact n1 (by linear_combination (-1 : ZMod n) * this)
  have d1 : i ≠ i + 1 := fun h0 => n1 (by simpa using h0.symm)
  have d2 : i ≠ i + 2 := fun h0 => n2 (by simpa using h0.symm)
  set T : Finset (ZMod n) := {i, i + 1, i + 2} with hT
  have hTc : T.card = 3 := by
    rw [hT, Finset.card_insert_of_notMem, Finset.card_pair n12]
    simp [d1, d2]
  have hmem : ∀ j, j ∈ T ↔ (j = i ∨ j = i + 1 ∨ j = i + 2) := by intro j; simp [hT]
  have hAeq : ∀ j ∈ T, A j = A i := by
    intro j hj
    rcases (hmem j).1 hj with rfl | rfl | rfl
    · rfl
    · exact h1.symm
    · rw [← h2, ← h1]
  cases hAi : A i
  · -- all false: zeros of A = zeros of B plus T
    have hAT : ∀ j ∈ T, A j = false := fun j hj => (hAeq j hj).trans hAi
    have e : Finset.univ.filter (fun j => A j = false) =
        (Finset.univ.filter (fun j => B j = false)) ∪ T := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hmem j, hB j]
      by_cases hj : (j = i ∨ j = i + 1 ∨ j = i + 2)
      · simp [hj, hAT j ((hmem j).2 hj)]
      · simp [hj]
    rw [e, Finset.card_union_of_disjoint, hTc]
    · simp [Nat.ModEq]
    · rw [Finset.disjoint_left]
      intro j hj hjT
      have := hAT j hjT
      have hj' := (hmem j).1 hjT
      simp [hB j, hj', this] at hj
  · have hAT : ∀ j ∈ T, A j = true := fun j hj => (hAeq j hj).trans hAi
    have e : Finset.univ.filter (fun j => B j = false) =
        (Finset.univ.filter (fun j => A j = false)) ∪ T := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hmem j, hB j]
      by_cases hj : (j = i ∨ j = i + 1 ∨ j = i + 2)
      · simp [hj, hAT j ((hmem j).2 hj)]
      · simp [hj]
    rw [e, Finset.card_union_of_disjoint, hTc]
    · simp [Nat.ModEq]
    · rw [Finset.disjoint_left]
      intro j hj hjT
      have := hAT j hjT
      simp at hj
      simp [hj] at this


theorem OMA.solution : type_of% @OMA.S_mo_357250.main := by
  intro n _ hn A B h
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (step n hn _ _ hs)
