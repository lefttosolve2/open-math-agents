import OMAStatements.S_mo_457470

open OMA.S_mo_457470

theorem OMA.solution : type_of% @OMA.S_mo_457470.main := by
  intro p q N hp hq _ hN
  let s := Finset.range (Nat.log q N + 1)
  let f (b : ℕ) := p ^ Nat.log p (N / q ^ b) * q ^ b
  have hqp (b : ℕ) : 0 < q ^ b := pow_pos hq.pos _
  have hbound (b : ℕ) (hb : b ∈ s) : q ^ b ≤ N := by
    apply (Nat.le_log_iff_pow_le hq.one_lt hN.ne').mp
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hfeas (b : ℕ) (hb : b ∈ s) : f b ≤ N := by
    have hd : 0 < N / q ^ b := Nat.div_pos (hbound b hb) (hqp b)
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self p hd.ne')).trans (Nat.div_mul_le_self _ _)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨b, hb, hmax⟩ := s.exists_max_image f hs
  have heq : closest p q N = f b :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := f) hb)
  constructor
  · rw [heq]
    exact ⟨hfeas b hb, Nat.log p (N / q ^ b), b, rfl⟩
  · rintro m ⟨hm, a, c, rfl⟩
    have hpow : q ^ c ≤ N :=
      (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)).trans hm
    have hc : c ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_log_iff_pow_le hq.one_lt hN.ne').mpr hpow))
    have ha : p ^ a ≤ N / q ^ c := (Nat.le_div_iff_mul_le (hqp c)).mpr hm
    have hd : N / q ^ c ≠ 0 := (Nat.div_pos hpow (hqp c)).ne'
    have ha' := (Nat.le_log_iff_pow_le hp.one_lt hd).mpr ha
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos ha')).trans
      (Finset.le_sup (f := f) hc)
