import OMAStatements.S_oeis_a181480

open OMA.S_oeis_a181480

private def cell : YoungDiagram :=
  YoungDiagram.ofRowLens [1] (by decide)

private theorem cell_membership (i j : ℕ) : (i, j) ∈ cell ↔ i = 0 ∧ j = 0 := by
  rw [cell, YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨hi, hj⟩
    have hi' : i = 0 := by simpa using hi
    subst i
    exact ⟨rfl, by simpa using hj⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, by decide⟩

private theorem cell_eq : cell.cells = {(0, 0)} := by
  ext c
  rcases c with ⟨i, j⟩
  simp [cell_membership]

private def tableau (v : Fin 8) : SemistandardYoungTableau cell where
  entry i j := if i = 0 ∧ j = 0 then v.val else 0
  row_weak' := by
    intro i j1 j2 hlt hm
    have := (cell_membership i j2).mp hm
    omega
  col_strict' := by
    intro i1 i2 j hlt hm
    have := (cell_membership i2 j).mp hm
    omega
  zeros' := by
    intro i j h
    exact if_neg (fun he => h ((cell_membership i j).mpr he))

private def weights (v : Fin 8) :
    { w : YoungDiagram × (Fin 8 → ℕ) //
      w.1.cells.card = 1 ∧ w.1.rowLens.length ≤ 8 ∧ HasWeight w.1 w.2 } := by
  refine ⟨⟨cell, fun i => if i.val = v.val then 1 else 0⟩, ?_, ?_, ?_⟩
  · simp [cell_eq]
  · rw [cell, YoungDiagram.rowLens_ofRowLens_eq_self (by simp)]
    decide
  · refine ⟨tableau v, ?_, ?_⟩
    · intro c hc
      rw [cell_eq] at hc
      obtain rfl : c = (0, 0) := Finset.mem_singleton.mp hc
      change (if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 then v.val else 0) < 8
      simpa using v.isLt
    · intro i
      have he : tableau v 0 0 = v.val := rfl
      rw [cell_eq, Finset.filter_singleton]
      simp [he, eq_comm]
      split <;> simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181480.main) := by
  intro h
  obtain ⟨e⟩ := h 1 (by decide)
  have eq : e.symm (weights 0) = e.symm (weights 1) := by
    apply Fin.ext
    have ha := (e.symm (weights 0)).isLt
    have hb := (e.symm (weights 1)).isLt
    change _ < coefficient 0 at ha hb
    have hone : coefficient 0 = 1 := by decide
    omega
  have hh := congrArg (fun z => z.val.2 0) (e.symm.injective eq)
  simp [weights] at hh
