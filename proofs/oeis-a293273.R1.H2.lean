import OMAReductions.R_oeis_a293273_R1

/-!
# A fresh gap forces a descending run at every second index

Credit: @tyagishubham177
Source: https://oeis.org/A293273 and the alternating-pair observation by
@yuka30240 in the A293273 desk notes.
-/

open OMA.S_oeis_a293273 OMA.R_oeis_a293273_R1

/-- The first move must add, and the second can subtract into the fresh gap. -/
lemma recaman_pair (s z : ℕ) (hz : recaman s = z) (hpos : 0 < z) (hlo : z ≤ s)
    (hf : z - 1 ∉ recamanRev s) :
    recamanRev (s + 2) = (z - 1) :: (z + (s + 1)) :: recamanRev s := by
  have hup : recamanRev (s + 1) = (z + (s + 1)) :: recamanRev s := by
    have hskip : ¬ (s + 1 ≤ z ∧ z - (s + 1) ∉ recamanRev s) := by omega
    rw [history_step, hz, if_neg hskip]
  have hhead : recaman (s + 1) = z + (s + 1) := by
    unfold recaman
    rw [hup] <;> rfl
  have hf' : z - 1 ∉ (z + (s + 1)) :: recamanRev s := by
    simp only [List.mem_cons]
    rintro (he | hm)
    · omega
    · exact hf hm
  have hdown : s + 1 + 1 ≤ z + (s + 1) ∧
      z - 1 ∉ (z + (s + 1)) :: recamanRev s := ⟨by omega, hf'⟩
  change recamanRev (s + 1 + 1) = _
  rw [history_step (s + 1), hhead, hup,
    show z + (s + 1) - (s + 1 + 1) = z - 1 by omega, if_pos hdown]

theorem OMA.solution : OMA.R_oeis_a293273_R1.H2 := by
  intro t x L hx hL hlow hgap i hi
  -- Track the unused part of the interval along with the current value.
  have run : ∀ j : ℕ, j ≤ L → recaman (t + 2 * j) = x - j ∧
      ∀ y : ℕ, x - L ≤ y → y < x - j → y ∉ recamanRev (t + 2 * j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using And.intro hx hgap
    | succ j ih =>
      intro hj
      obtain ⟨hcur, hfresh⟩ := ih (by omega)
      have hstep := recaman_pair (t + 2 * j) (x - j) hcur (by omega) (by omega)
        (hfresh (x - j - 1) (by omega) (by omega))
      rw [show t + 2 * (j + 1) = t + 2 * j + 2 by omega]
      constructor
      · unfold recaman
        rw [hstep] <;> exact (show x - j - 1 = x - (j + 1) by omega)
      · intro y hy hy'
        rw [hstep]
        simp only [List.mem_cons]
        rintro (he | he | hm)
        · omega
        · omega
        · exact hfresh y hy (by omega) hm
  exact (run i hi).1
