import OMAReductions.R_mo_363120_R1

-- Step mo-363120.R1.H1: hypothesis H1 of reduction mo-363120.R1
-- Credit: @Kbuehler17

/-! Step H1. Pairing strategy: after a first move up or right from a diagonal start, the second
player always answers with the move that returns to the (next) diagonal square. The diagonal squares
above the current one are never visited, and the one below is already visited, so the first player
can only move up or right and the second player can always reply, until the first player is stuck
in the top right corner. -/

namespace OMA.S_mo_363120.StepH1

open OMA.S_mo_363120

theorem diag_win (k : ℕ) : ∀ n d : ℕ, d + n = 2 * k →
    ∀ (p : Square k) (V : Finset (Square k)),
      ((p.1.val = d ∧ p.2.val = d + 1) ∨ (p.1.val = d + 1 ∧ p.2.val = d)) →
      (∃ x ∈ V, x.1.val = d ∧ x.2.val = d) →
      (∀ x ∈ V, ∀ i : ℕ, d < i → ¬ (x.1.val = i ∧ x.2.val = i)) →
      Winning k p V := by
  intro n
  induction n with
  | zero =>
    intro d hd p V hp
    exfalso
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    omega
  | succ n ih =>
    intro d hd p V hp hd1 hdiag
    have hb : d + 1 < 2 * k + 1 := by omega
    let q : Square k := (⟨d + 1, hb⟩, ⟨d + 1, hb⟩)
    refine Winning.step (q := q) ?_ ?_ ?_
    · rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨by simp [q, h1], Fin.ext (by simp [q, h2])⟩)
      · exact Or.inr (Or.inl ⟨Fin.ext (by simp [q, h1]), by simp [q, h2]⟩)
    · intro h
      have := hdiag q h (d + 1) (by omega)
      simp [q] at this
    · intro r hr hrf
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso
        obtain ⟨x, hx, hx1, hx2⟩ := hd1
        apply hrf
        have : x = r := Prod.ext (Fin.ext (by simp [q] at h1; omega)) (Fin.ext (by simp [q] at h2; omega))
        rw [← this]
        exact Finset.mem_insert_of_mem hx
      · have h1v : r.1.val = d + 1 := by
          have := congrArg Fin.val h1
          simpa [q] using this
        have h2v : r.2.val = d + 2 := by simpa [q] using h2
        refine ih (d + 1) (by omega) r _ (Or.inl ⟨h1v, by omega⟩) ?_ ?_
        · exact ⟨q, by simp, by simp [q], by simp [q]⟩
        · intro x hx i hi
          rcases Finset.mem_insert.mp hx with hx | hx
          · rw [hx]; omega
          · rcases Finset.mem_insert.mp hx with hx | hx
            · rw [hx]; simp [q]; omega
            · exact hdiag x hx i (by omega)
      · have h2v : r.2.val = d + 1 := by
          have := congrArg Fin.val h2
          simpa [q] using this
        have h1v : r.1.val = d + 2 := by simpa [q] using h1
        refine ih (d + 1) (by omega) r _ (Or.inr ⟨h1v, h2v⟩) ?_ ?_
        · exact ⟨q, by simp, by simp [q], by simp [q]⟩
        · intro x hx i hi
          rcases Finset.mem_insert.mp hx with hx | hx
          · rw [hx]; omega
          · rcases Finset.mem_insert.mp hx with hx | hx
            · rw [hx]; simp [q]; omega
            · exact hdiag x hx i (by omega)

end OMA.S_mo_363120.StepH1

open OMA.S_mo_363120 OMA.S_mo_363120.StepH1 in
theorem OMA.solution : OMA.R_mo_363120_R1.H1 := by
  unfold OMA.R_mo_363120_R1.H1
  intro k start first hdiag hmove
  have hs1 := start.1.isLt
  have hf : (first.1.val = start.1.val ∧ first.2.val = start.1.val + 1) ∨
      (first.1.val = start.1.val + 1 ∧ first.2.val = start.1.val) := by
    rcases hmove with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      exact ⟨by rw [h1], by omega⟩
    · right
      exact ⟨h1, by rw [h2]; omega⟩
  refine diag_win k (2 * k - start.1.val) start.1.val (by omega) first {start, first} hf
    ⟨start, by simp, rfl, hdiag.symm⟩ ?_
  intro x hx i hi
  rcases Finset.mem_insert.mp hx with hx | hx
  · rw [hx]; omega
  · rw [Finset.mem_singleton.mp hx]; omega
