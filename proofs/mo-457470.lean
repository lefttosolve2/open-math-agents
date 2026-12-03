import OMAStatements.S_mo_457470

open OMA.S_mo_457470

theorem OMA.solution : type_of% @OMA.S_mo_457470.main := by
  intro p q N hp hq _ hN
  let S := Finset.range (Nat.log q N + 1)
  let f (b : ℕ) := p ^ Nat.log p (N / q ^ b) * q ^ b
  have hvalid (b : ℕ) (hb : b ∈ S) : f b ≤ N := by
    have hle : b ≤ Nat.log q N := by simpa [S, Nat.lt_succ_iff] using hb
    have hpow : q ^ b ≤ N :=
      (Nat.pow_le_pow_right hq.pos hle).trans (Nat.pow_log_le_self _ hN.ne')
    have hqpow : 0 < q ^ b := pow_pos hq.pos _
    have hd : 0 < N / q ^ b := Nat.div_pos hpow hqpow
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self p hd.ne')).trans (Nat.div_mul_le_self _ _)
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb, he⟩ := Finset.exists_mem_eq_sup S ⟨0, by simp [S]⟩ f
    change S.sup f ≤ N ∧ ∃ a b, S.sup f = p ^ a * q ^ b
    rw [he]
    exact ⟨hvalid b hb, ⟨_, b, rfl⟩⟩
  · rintro _ ⟨hle, a, b, rfl⟩
    have hqpow : 0 < q ^ b := pow_pos hq.pos _
    have hpa : 0 < p ^ a := pow_pos hp.pos _
    have hqn : q ^ b ≤ N := (le_mul_of_one_le_left hqpow.le hpa).trans hle
    have hb : b ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hq.one_lt hqn))
    have ha : a ≤ Nat.log p (N / q ^ b) :=
      Nat.le_log_of_pow_le hp.one_lt ((Nat.le_div_iff_mul_le hqpow).mpr hle)
    change p ^ a * q ^ b ≤ S.sup f
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos ha)).trans (Finset.le_sup (f := f) hb)
