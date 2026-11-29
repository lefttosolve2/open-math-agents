import OMAReductions.R_oeis_a108068_R1

-- Step oeis-a108068.R1.H1: hypothesis H1 of reduction oeis-a108068.R1
-- Credit: @80RED
-- H1 := 6 ∈ Set.range a, where a n counts ordered pairs (i, j) with i! * j! = n.
-- Witness: n = 720 = 6! * 0! = 6! * 1! = 5! * 3!, each in both orders, giving exactly six pairs.
-- Any solution has i! ≤ 720 < 7!, so i ≤ 6 (and likewise j ≤ 6), which leaves 49 cases.

namespace OMA.A108068H1

/-- The six ordered pairs with `i! * j! = 720`. -/
def T : Finset (ℕ × ℕ) := {(6, 0), (6, 1), (0, 6), (1, 6), (5, 3), (3, 5)}

lemma small : ∀ i ∈ Finset.range 7, ∀ j ∈ Finset.range 7,
    Nat.factorial i * Nat.factorial j = 720 → (i, j) ∈ T := by
  decide

lemma le_six {i j : ℕ} (h : Nat.factorial i * Nat.factorial j = 720) : i < 7 := by
  by_contra hc
  have h7 : Nat.factorial 7 ≤ Nat.factorial i := Nat.factorial_le (by omega)
  have h5040 : Nat.factorial 7 = 5040 := by decide
  have hj : 0 < Nat.factorial j := Nat.factorial_pos j
  nlinarith

lemma filter_eq : ((Finset.range (720 + 1) ×ˢ Finset.range (720 + 1)).filter
    (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720)) = T := by
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩
    have hi : i < 7 := le_six h
    have hj : j < 7 := le_six (i := j) (j := i) (by rw [mul_comm]; exact h)
    exact small i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj) h
  · intro h
    have h' : (i, j) = (6, 0) ∨ (i, j) = (6, 1) ∨ (i, j) = (0, 6) ∨ (i, j) = (1, 6) ∨
        (i, j) = (5, 3) ∨ (i, j) = (3, 5) := by
      simpa [T] using h
    rcases h' with h | h | h | h | h | h <;>
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨⟨by omega, by omega⟩, by decide⟩

end OMA.A108068H1

theorem OMA.solution : OMA.R_oeis_a108068_R1.H1 := by
  refine ⟨720, ?_⟩
  show ((Finset.range (720 + 1) ×ˢ Finset.range (720 + 1)).filter
    (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720)).card = 6
  rw [OMA.A108068H1.filter_eq]
  decide
