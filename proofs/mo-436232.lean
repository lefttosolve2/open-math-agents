import OMAStatements.S_mo_436232
import Mathlib

/-!
Part 1: induction on the list of rows; the search over `m < b / d + 1` is exactly the search
over `m * d ≤ b` since `d > 0`. Part 2: by Part 1 both claims reduce to evaluating the finite
search, which is done by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_436232.main := by
  have P1 : ∀ (k : ℕ) (rows : List (OMA.S_mo_436232.Row k)) (b : ℕ) (v : Fin k → ℤ),
      (∀ r ∈ rows, 0 < r.1) →
        (OMA.S_mo_436232.search rows b v = true ↔ OMA.S_mo_436232.feasible rows b v) := by
    intro k rows
    induction rows with
    | nil =>
      intro b v _
      simp [OMA.S_mo_436232.search, OMA.S_mo_436232.feasible]
    | cons r rs ih =>
      intro b v hpos
      obtain ⟨d, w⟩ := r
      have hd : 0 < d := hpos (d, w) (by simp)
      have hrs : ∀ r ∈ rs, 0 < r.1 := fun r hr => hpos r (by simp [hr])
      simp only [OMA.S_mo_436232.search, OMA.S_mo_436232.feasible, List.any_eq_true,
        List.mem_range, ih _ _ hrs]
      constructor
      · rintro ⟨m, hm, h⟩
        exact ⟨m, (Nat.le_div_iff_mul_le hd).1 (Nat.lt_succ_iff.1 hm), h⟩
      · rintro ⟨m, hm, h⟩
        exact ⟨m, Nat.lt_succ_iff.2 ((Nat.le_div_iff_mul_le hd).2 hm), h⟩
  have hseven : ∀ r ∈ OMA.S_mo_436232.seven, 0 < r.1 := by
    simp [OMA.S_mo_436232.seven]
  refine ⟨P1, ?_, ?_⟩
  · rw [← P1 _ _ _ _ hseven]
    decide +kernel
  · rw [← P1 _ _ _ _ hseven]
    decide +kernel
