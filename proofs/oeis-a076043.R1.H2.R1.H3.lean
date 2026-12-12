import OMAReductions.R_oeis_a076043_R1_H2_R1

-- Credit: @billylubanski
open OMA.S_oeis_a076043 OMA.R_oeis_a076043_R1_H2_R1 Finset

private theorem earlier_ne {a : ℕ → ℕ} (ha : IsGreedy a)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  intro he
  exact (ha.2 k (by omega)).1.2.2.1
    (Finset.mem_image.mpr ⟨i, mem_Icc.mpr ⟨hi, by omega⟩, he⟩)

theorem OMA.solution : OMA.R_oeis_a076043_R1_H2_R1.H3 := by
  classical
  intro a ha m hm hsf hmiss S hS
  let visited := fun (a : ℕ → ℕ) (y : ℕ) => ∃ i, 1 ≤ i ∧ a i = y
  let idx (y : ℕ) : ℕ := if h : visited a y then h.choose else 0
  have spec (y) (h : visited a y) : 1 ≤ idx y ∧ a (idx y) = y := by
    simpa [idx, h] using h.choose_spec
  let next := fun y => a (idx y + 1)
  have hcard : S.card ≤ (Icc 1 m).card := by
    apply card_le_card_of_injOn next
    · intro y hy
      obtain ⟨hv, hs⟩ := hS y hy
      obtain ⟨hi, he⟩ := spec y hv
      have hstep := ha.2 (idx y) hi
      have elig : eligible ((Icc 1 (idx y)).image a) (a (idx y)) m := by
        refine ⟨hm, hsf, ?_, by rw [he]; exact hs⟩
        intro hin
        obtain ⟨j, hj, hej⟩ := mem_image.mp hin
        exact hmiss ⟨j, (mem_Icc.mp hj).1, hej⟩
      exact mem_Icc.mpr ⟨by have := hstep.1.1; dsimp [next]; omega, hstep.2 m elig⟩
    · intro y hy z hz eq
      obtain ⟨_, hey⟩ := spec y (hS y hy).1
      obtain ⟨_, hez⟩ := spec z (hS z hz).1
      rcases lt_trichotomy (idx y) (idx z) with h|h|h
      · exact False.elim (earlier_ne ha (i := idx y+1) (by omega) (j := idx z+1) (by omega) eq)
      · rw [← hey, ← hez, h]
      · exact False.elim (earlier_ne ha (i := idx z+1) (by omega) (j := idx y+1) (by omega) eq.symm)
  simpa using hcard
