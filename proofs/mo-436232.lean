import OMAStatements.S_mo_436232
import Mathlib

open OMA.S_mo_436232 in
theorem OMA.part1 {k : ℕ} (rows : List (Row k)) : ∀ (b : ℕ) (v : Fin k → ℤ),
    (∀ r ∈ rows, 0 < r.1) → (search rows b v = true ↔ feasible rows b v) := by
  induction rows with
  | nil => intro b v _; simp [search, feasible]
  | cons r rs ih =>
    obtain ⟨d, w⟩ := r
    intro b v h
    have hd : 0 < d := h (d, w) (by simp)
    have hrs : ∀ r ∈ rs, 0 < r.1 := fun r hr => h r (by simp [hr])
    simp only [search, feasible, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨m, hm, hs⟩
      refine ⟨m, ?_, (ih _ _ hrs).1 hs⟩
      have : m ≤ b / d := by omega
      exact (Nat.le_div_iff_mul_le hd).1 this
    · rintro ⟨m, hm, hf⟩
      refine ⟨m, ?_, (ih _ _ hrs).2 hf⟩
      have := (Nat.le_div_iff_mul_le hd).2 hm
      omega

open OMA.S_mo_436232 in
theorem OMA.s15 : search seven 15 0 = false := by decide +kernel

open OMA.S_mo_436232 in
theorem OMA.s16 : search seven 16 0 = true := by decide +kernel

open OMA.S_mo_436232 in
theorem OMA.solution : type_of% @OMA.S_mo_436232.main := by
  refine ⟨fun k rows b v h => OMA.part1 rows b v h, ?_, ?_⟩
  · intro hf
    have hpos : ∀ r ∈ seven, 0 < r.1 := by decide
    have := (OMA.part1 seven 15 0 hpos).2 hf
    rw [OMA.s15] at this
    exact Bool.false_ne_true this
  · have hpos : ∀ r ∈ seven, 0 < r.1 := by decide
    exact (OMA.part1 seven 16 0 hpos).1 OMA.s16
