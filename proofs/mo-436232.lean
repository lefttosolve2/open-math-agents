import OMAStatements.S_mo_436232

namespace OMA.S_mo_436232

theorem search_iff_feasible {k : ℕ} (rows : List (Row k))
    (b : ℕ) (v : Fin k → ℤ) (positive : ∀ r ∈ rows, 0 < r.1) :
    search rows b v = true ↔ feasible rows b v := by
  induction rows generalizing b v with
  | nil => simp only [search, feasible, decide_eq_true_eq]
  | cons row rows ih =>
    obtain ⟨d, w⟩ := row
    have hd : 0 < d := positive (d, w) List.mem_cons_self
    have hrows : ∀ r ∈ rows, 0 < r.1 :=
      fun r hr => positive r (List.mem_cons_of_mem _ hr)
    simp only [search, feasible, List.any_eq_true, List.mem_range,
      Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd, ih _ _ hrows]

end OMA.S_mo_436232

open OMA.S_mo_436232

theorem OMA.solution : type_of% @OMA.S_mo_436232.main := by
  have positive : ∀ r ∈ seven, 0 < r.1 := by decide +kernel
  have atFifteen : search seven 15 0 = false := by decide +kernel
  have atSixteen : search seven 16 0 = true := by decide +kernel
  refine ⟨fun _ rows b v h => search_iff_feasible rows b v h, ?_, ?_⟩
  · intro h
    have found := (search_iff_feasible seven 15 0 positive).2 h
    rw [atFifteen] at found
    cases found
  · exact (search_iff_feasible seven 16 0 positive).1 atSixteen
