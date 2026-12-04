import OMAStatements.S_mo_436232

-- Problem: Need for "minimal representation" of a symmetric group
-- Upstream: formal-conjectures statements/mo-436232.lean:0 (declaration OMA.S_mo_436232.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_436232.ProofS7

open OMA.S_mo_436232

theorem search_iff : ∀ {k : ℕ} (rows : List (Row k)) (b : ℕ) (v : Fin k → ℤ),
    (∀ r ∈ rows, 0 < r.1) → (search rows b v = true ↔ feasible rows b v) := by
  intro k rows
  induction rows with
  | nil => intro b v _; simp [search, feasible]
  | cons r rs ih =>
    obtain ⟨d, w⟩ := r
    intro b v hpos
    have hd : 0 < d := hpos (d, w) (by simp)
    have hrs : ∀ r ∈ rs, 0 < r.1 := fun r hr => hpos r (by simp [hr])
    simp only [search, feasible, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨m, hm, hs⟩
      refine ⟨m, ?_, (ih _ _ hrs).mp hs⟩
      have : m ≤ b / d := Nat.lt_succ_iff.mp hm
      exact (Nat.le_div_iff_mul_le hd).mp this
    · rintro ⟨m, hm, hf⟩
      refine ⟨m, ?_, (ih _ _ hrs).mpr hf⟩
      exact Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hd).mpr hm)

theorem seven_pos : ∀ r ∈ seven, 0 < r.1 := by decide

theorem main' :
    (∀ (k : ℕ) (rows : List (Row k)) (b : ℕ) (v : Fin k → ℤ),
      (∀ r ∈ rows, 0 < r.1) → (search rows b v = true ↔ feasible rows b v)) ∧
    (¬ feasible seven 15 0 ∧ feasible seven 16 0) := by
  refine ⟨fun k rows b v h => search_iff rows b v h, ?_, ?_⟩
  · rw [← search_iff seven 15 0 seven_pos]
    decide
  · rw [← search_iff seven 16 0 seven_pos]
    decide

end OMA.S_mo_436232.ProofS7

theorem OMA.solution : type_of% @OMA.S_mo_436232.main := OMA.S_mo_436232.ProofS7.main'
