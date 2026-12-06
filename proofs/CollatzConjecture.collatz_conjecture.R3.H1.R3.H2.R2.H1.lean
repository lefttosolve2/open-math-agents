import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2.H1 := by
  intro n h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h
  · let q := n / 16
    have hn : n = 16*q+1 := by dsimp [q]; omega
    refine ⟨4, 3, by decide, by decide, ?_⟩
    rw [hn, show 3 * (16*q+1)+2=48*q+5 by omega]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [show CollatzConjecture.collatzStep (16*q+1) = 48*q+4 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (48*q+4) = 24*q+2 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (24*q+2) = 12*q+1 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (12*q+1) = 36*q+4 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (48*q+5) = 144*q+16 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (144*q+16) = 72*q+8 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (72*q+8) = 36*q+4 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
  · let q := n / 16
    have hn : n = 16*q+2 := by dsimp [q]; omega
    refine ⟨2, 1, by decide, by decide, ?_⟩
    rw [hn, show 3 * (16*q+2)+2=48*q+8 by omega]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [show CollatzConjecture.collatzStep (16*q+2) = 8*q+1 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (8*q+1) = 24*q+4 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (48*q+8) = 24*q+4 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
  · let q := n / 16
    have hn : n = 16*q+6 := by dsimp [q]; omega
    refine ⟨2, 1, by decide, by decide, ?_⟩
    rw [hn, show 3 * (16*q+6)+2=48*q+20 by omega]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [show CollatzConjecture.collatzStep (16*q+6) = 8*q+3 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (8*q+3) = 24*q+10 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (48*q+20) = 24*q+10 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
  · let q := n / 16
    have hn : n = 16*q+9 := by dsimp [q]; omega
    refine ⟨4, 3, by decide, by decide, ?_⟩
    rw [hn, show 3 * (16*q+9)+2=48*q+29 by omega]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [show CollatzConjecture.collatzStep (16*q+9) = 48*q+28 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (48*q+28) = 24*q+14 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (24*q+14) = 12*q+7 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (12*q+7) = 36*q+22 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (48*q+29) = 144*q+88 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (144*q+88) = 72*q+44 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (72*q+44) = 36*q+22 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
  · let q := n / 16
    have hn : n = 16*q+10 := by dsimp [q]; omega
    refine ⟨2, 1, by decide, by decide, ?_⟩
    rw [hn, show 3 * (16*q+10)+2=48*q+32 by omega]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [show CollatzConjecture.collatzStep (16*q+10) = 8*q+5 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (8*q+5) = 24*q+16 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (48*q+32) = 24*q+16 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
  · let q := n / 16
    have hn : n = 16*q+11 := by dsimp [q]; omega
    refine ⟨6, 5, by decide, by decide, ?_⟩
    rw [hn, show 3 * (16*q+11)+2=48*q+35 by omega]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [show CollatzConjecture.collatzStep (16*q+11) = 48*q+34 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (48*q+34) = 24*q+17 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (24*q+17) = 72*q+52 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (72*q+52) = 36*q+26 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (36*q+26) = 18*q+13 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (18*q+13) = 54*q+40 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (48*q+35) = 144*q+106 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (144*q+106) = 72*q+53 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (72*q+53) = 216*q+160 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (216*q+160) = 108*q+80 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (108*q+80) = 54*q+40 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
  · let q := n / 16
    have hn : n = 16*q+14 := by dsimp [q]; omega
    refine ⟨2, 1, by decide, by decide, ?_⟩
    rw [hn, show 3 * (16*q+14)+2=48*q+44 by omega]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [show CollatzConjecture.collatzStep (16*q+14) = 8*q+7 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (8*q+7) = 24*q+22 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
    rw [show CollatzConjecture.collatzStep (48*q+44) = 24*q+22 by
      simp only [CollatzConjecture.collatzStep, Nat.even_iff]; split <;> omega]
