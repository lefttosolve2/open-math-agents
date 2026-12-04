import OMAStatements.S_oeis_a101513

open OMA.S_oeis_a101513

lemma oma_two_prior (n : ℕ) (hn : 2 ≤ n) : 2 ∈ (rowsRev n).flatten := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 2 ≤ n
    · rw [rowsRev, List.flatten_cons] <;>
        first | exact List.mem_append.mpr (Or.inr (ih h)) | omega
    · have e : n = 1 := by omega
      subst n
      change 2 ∈ ([2, 3] :: [1] :: []).flatten
      simp

lemma oma_two_not_next (n : ℕ) (hn : 2 ≤ n) : 2 ∉ row (n + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  intro h
  change 2 ∈ List.ofFn (fun i : Fin (j + 2 + 1) =>
    Nat.nth (fun x : ℕ => 0 < x ∧ x ∉ (rowsRev (j + 2)).flatten ∧
      ∃ y ∈ (rowsRev (j + 2)).headD [], ¬ Nat.Coprime x y) i.val) at h
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
  have hh := Nat.range_nth_subset ⟨i.val, hi⟩
  rcases Set.mem_insert_iff.mp hh with hz | hp
  · omega
  · exact hp.2.1 (oma_two_prior (j + 2) (by omega))

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a101513.main) := by
  intro h
  obtain ⟨r, hr, h4, h2⟩ := h.2.2.2.1 2 Nat.prime_two
  by_cases hl : 2 ≤ r
  · exact oma_two_not_next r hl h2
  · have e : r = 1 := by omega
    subst r
    change 4 ∈ ([1] : List ℕ) at h4
    simp at h4
