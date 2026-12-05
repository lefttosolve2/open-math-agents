import OMAStatements.S_mo_436232

open OMA.S_mo_436232

namespace OMA.P_mo_436232

theorem search_iff {k : ℕ} : ∀ (rows : List (Row k)) (b : ℕ) (v : Fin k → ℤ),
    (∀ r ∈ rows, 0 < r.1) → (search rows b v = true ↔ feasible rows b v)
  | [], b, v, _ => by simp [search, feasible]
  | (d, w) :: rs, b, v, h => by
    have hd : 0 < d := h (d, w) (by simp)
    have ih := fun b v => search_iff rs b v (fun r hr => h r (by simp [hr]))
    simp only [search, feasible, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨m, hm, hs⟩
      exact ⟨m, (Nat.le_div_iff_mul_le hd).mp (Nat.lt_succ_iff.mp hm), (ih _ _).mp hs⟩
    · rintro ⟨m, hm, hs⟩
      exact ⟨m, Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hd).mpr hm), (ih _ _).mpr hs⟩

theorem seven_pos : ∀ r ∈ seven, 0 < r.1 := by
  intro r hr
  simp only [seven, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; decide)

theorem s15 : search seven 15 0 = false := by decide

theorem s16 : search seven 16 0 = true := by decide

end OMA.P_mo_436232

theorem OMA.solution : type_of% @OMA.S_mo_436232.main := by
  refine ⟨fun k rows b v h => OMA.P_mo_436232.search_iff rows b v h, ?_, ?_⟩
  · intro hf
    have := (OMA.P_mo_436232.search_iff seven 15 0 OMA.P_mo_436232.seven_pos).mpr hf
    rw [OMA.P_mo_436232.s15] at this
    exact Bool.false_ne_true this
  · exact (OMA.P_mo_436232.search_iff seven 16 0 OMA.P_mo_436232.seven_pos).mp OMA.P_mo_436232.s16
