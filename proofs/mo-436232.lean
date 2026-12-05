import OMAStatements.S_mo_436232
import Mathlib

open OMA.S_mo_436232 in
theorem OMA.aux436232 {k : ℕ} : ∀ (rows : List (Row k)) (b : ℕ) (v : Fin k → ℤ),
    (∀ r ∈ rows, 0 < r.1) → (search rows b v = true ↔ feasible rows b v)
  | [], b, v, _ => by simp [search, feasible]
  | (d, w) :: rs, b, v, h => by
    have hd : 0 < d := h (d, w) List.mem_cons_self
    have ih := fun b v => OMA.aux436232 rs b v (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp only [search, feasible, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨m, hm, hs⟩
      exact ⟨m, (Nat.le_div_iff_mul_le hd).1 (Nat.lt_succ_iff.1 hm), (ih _ _).1 hs⟩
    · rintro ⟨m, hm, hs⟩
      exact ⟨m, Nat.lt_succ_iff.2 ((Nat.le_div_iff_mul_le hd).2 hm), (ih _ _).2 hs⟩

open OMA.S_mo_436232 in
theorem OMA.pos436232 : ∀ r ∈ seven, 0 < r.1 := by
  intro r hr
  simp only [seven, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

open OMA.S_mo_436232 in
theorem OMA.s15 : search seven 15 0 = false := by
  decide +kernel

open OMA.S_mo_436232 in
theorem OMA.s16 : search seven 16 0 = true := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_436232.main := by
  refine ⟨fun k rows b v h => OMA.aux436232 rows b v h, ?_, ?_⟩
  · rw [← OMA.aux436232 _ _ _ OMA.pos436232, OMA.s15]
    simp
  · rw [← OMA.aux436232 _ _ _ OMA.pos436232]
    exact OMA.s16
