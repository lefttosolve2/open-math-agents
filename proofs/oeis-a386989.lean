import OMAStatements.S_oeis_a386989

namespace OMA.S_oeis_a386989

/-- Every failed adjacency test adds one new block to the nonempty suffix. -/
private theorem length_denseBlocks (x : ℕ) (xs : List ℕ) :
    (denseBlocks (x :: xs)).length =
      1 + ((x :: xs).zip xs).countP (fun (a, b) => decide (2 * a < b)) := by
  induction xs generalizing x with
  | nil => simp [denseBlocks]
  | cons y ys ih =>
      by_cases h : y ≤ 2 * x
      · have nh : ¬ 2 * x < y := Nat.not_lt.mpr h
        simpa [denseBlocks, h, nh, List.countP_cons] using ih y
      · have gap : 2 * x < y := Nat.lt_of_not_ge h
        simp [denseBlocks, h, gap, ih y, Nat.add_assoc]

/-- A pair in the shifted zip has both entries in the list and no entry between them. -/
private theorem adjacent_bounds {ds : List ℕ} (hs : ds.Pairwise (· ≤ ·))
    {a b : ℕ} (hp : (a, b) ∈ ds.zip ds.tail) :
    a ∈ ds ∧ b ∈ ds ∧ ∀ z ∈ ds, z ≤ a ∨ b ≤ z := by
  induction ds with
  | nil => simp at hp
  | cons x xs ih =>
      cases xs with
      | nil => simp at hp
      | cons y ys =>
          have hx := List.pairwise_cons.mp hs
          change (a, b) ∈ (x, y) :: (y :: ys).zip ys at hp
          rcases List.mem_cons.mp hp with h | h
          · cases h
            refine ⟨by simp, by simp, ?_⟩
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact Or.inl (Nat.le_refl _)
            · rcases List.mem_cons.mp hz with rfl | hz
              · exact Or.inr (Nat.le_refl _)
              · exact Or.inr (List.rel_of_pairwise_cons hx.2 hz)
          · obtain ⟨ha, hb, hbounds⟩ := ih hx.2 h
            refine ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, ?_⟩
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact Or.inl (hx.1 _ ha)
            · exact hbounds z hz

/-- An even upper divisor in a strict gap would have its half inside the gap. -/
private theorem gap_iff_odd_upper {n a b : ℕ} (hn : n ≠ 0)
    (hp : (a, b) ∈ (sortedDivisors n).zip (sortedDivisors n).tail) :
    2 * a < b ↔ Odd b ∧ 2 * a ≤ b := by
  have hs : (sortedDivisors n).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  obtain ⟨_, hb, hbounds⟩ := adjacent_bounds hs hp
  have hbmem : b ∈ n.divisors := by
    simpa only [sortedDivisors, Finset.mem_sort] using hb
  have hbpos := Nat.pos_of_mem_divisors hbmem
  rw [Nat.odd_iff]
  constructor
  · intro hgap
    refine ⟨?_, Nat.le_of_lt hgap⟩
    by_contra hodd
    have hhalf : b / 2 ∣ b := ⟨2, by omega⟩
    have hmem : b / 2 ∈ sortedDivisors n := by
      simpa only [sortedDivisors, Finset.mem_sort] using
        Nat.mem_divisors.mpr ⟨dvd_trans hhalf (Nat.dvd_of_mem_divisors hbmem), hn⟩
    rcases hbounds (b / 2) hmem with h | h <;> omega
  · rintro ⟨hodd, hle⟩
    omega

end OMA.S_oeis_a386989

open OMA.S_oeis_a386989 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386989.main := by
  intro n hn
  have hnz : n ≠ 0 := by omega
  have hcount :
      ((sortedDivisors n).zip (sortedDivisors n).tail).countP
          (fun (a, b) => decide (2 * a < b)) =
      ((sortedDivisors n).zip (sortedDivisors n).tail).countP
          (fun (a, b) => decide (Odd b ∧ 2 * a ≤ b)) := by
    apply List.countP_congr
    rintro ⟨a, b⟩ hp
    simpa only [decide_eq_true_eq] using gap_iff_odd_upper hnz hp
  have hlength :
      (denseBlocks (sortedDivisors n)).length =
        1 + ((sortedDivisors n).zip (sortedDivisors n).tail).countP
          (fun (a, b) => decide (2 * a < b)) := by
    have hone : 1 ∈ sortedDivisors n := by
      simpa only [sortedDivisors, Finset.mem_sort] using Nat.one_mem_divisors.mpr hnz
    cases hd : sortedDivisors n with
    | nil => simp [hd] at hone
    | cons x xs => exact length_denseBlocks x xs
  simpa only [row, List.length_map, a237271, ← hcount] using hlength
