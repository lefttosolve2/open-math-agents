import OMAStatements.S_mo_299771

/-! Exact pairwise recovery with column weight at most two, and a trade at three.
The distinction between recovering one feasible factor and identifying the actual
factor is due to Bill Bradley's answer to MathOverflow 299771. -/

open OMA.S_mo_299771

private theorem recover {n : ℕ} {a b : Wiring n}
    (ha : bounded 2 a) (hb : bounded 2 b) (h : sameReadings a b) : a = b := by
  funext t
  refine Finset.strongDownwardInductionOn (p := fun u => a u = b u) (n := Fintype.card (Fin n)) t ?_ (Finset.card_le_univ t)
  intro u ih _
  by_cases hz : u.card = 0 ∨ 2 < u.card
  · rw [ha u hz, hb u hz]
  have observed := h u (by omega) (by omega)
  let above := Finset.univ.filter (fun s : Finset (Fin n) => u ⊆ s)
  have hu : u ∈ above := by simp [above]
  have rest : ∑ s ∈ above.erase u, a s = ∑ s ∈ above.erase u, b s := by
    apply Finset.sum_congr rfl
    intro s hs
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hs
    exact ih (Finset.card_le_univ s) (lt_of_le_of_ne (Finset.mem_filter.mp hmem).2 hne.symm)
  change ∑ s ∈ above, a s = ∑ s ∈ above, b s at observed
  rw [← Finset.sum_erase_add _ _ hu, ← Finset.sum_erase_add _ _ hu, rest] at observed
  exact Nat.add_left_cancel observed

private def leftW : Wiring 6 := fun s =>
  if s ∈ ([{0,1,2}, {0,3,4}, {1,3,5}, {2,4,5}] : List (Finset (Fin 6))) then 1 else 0

private def rightW : Wiring 6 := fun s =>
  if s ∈ ([{3,4,5}, {1,2,5}, {0,2,4}, {0,1,3}] : List (Finset (Fin 6))) then 1 else 0

set_option maxRecDepth 16384 in
theorem OMA.solution : type_of% @OMA.S_mo_299771.main := by
  constructor
  · intro n a b ha hb h
    exact recover ha hb h
  · refine ⟨leftW, rightW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold bounded
      decide +kernel
    · unfold bounded
      decide +kernel
    · unfold sameReadings
      decide +kernel
    · intro eq
      have h := congrFun eq ({0,1,2} : Finset (Fin 6))
      exact (by decide : leftW {0,1,2} ≠ rightW {0,1,2}) h
    · decide +kernel
    · decide +kernel
    · decide +kernel
