import OMAStatements.S_mo_457470

open OMA.S_mo_457470

theorem OMA.solution : type_of% @OMA.S_mo_457470.main := by
  intro p q N hp hq _ hN
  have hne : (Finset.range (Nat.log q N + 1)).Nonempty := ⟨0, by simp⟩
  constructor
  · obtain ⟨b, hb_mem, hb_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (Nat.log q N + 1)) hne
      (fun b => p ^ Nat.log p (N / q ^ b) * q ^ b)
    have hb_le : b ≤ Nat.log q N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb_mem)
    have hqb_le : q ^ b ≤ N := Nat.pow_le_of_le_log (Nat.ne_of_gt hN) hb_le
    have hqb_pos : 0 < q ^ b := pow_pos hq.pos b
    have hdiv_pos : 0 < N / q ^ b := Nat.div_pos hqb_le hqb_pos
    have hpa_le : p ^ Nat.log p (N / q ^ b) ≤ N / q ^ b :=
      Nat.pow_log_le_self p (Nat.ne_of_gt hdiv_pos)
    have hle : p ^ Nat.log p (N / q ^ b) * q ^ b ≤ N :=
      (Nat.mul_le_mul_right (q ^ b) hpa_le).trans (Nat.div_mul_le_self N (q ^ b))
    unfold closest
    rw [hb_eq]
    exact ⟨hle, Nat.log p (N / q ^ b), b, rfl⟩
  · rintro m ⟨hmN, a, b, rfl⟩
    have hqb_pos : 0 < q ^ b := pow_pos hq.pos b
    have hpa_pos : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
    have hqb_le : q ^ b ≤ N := (Nat.le_mul_of_pos_left (q ^ b) hpa_pos).trans hmN
    have hb_le : b ≤ Nat.log q N := Nat.le_log_of_pow_le hq.one_lt hqb_le
    have hpa_le_div : p ^ a ≤ N / q ^ b := (Nat.le_div_iff_mul_le hqb_pos).2 hmN
    have ha_le : a ≤ Nat.log p (N / q ^ b) := Nat.le_log_of_pow_le hp.one_lt hpa_le_div
    have hpow_le : p ^ a ≤ p ^ Nat.log p (N / q ^ b) := Nat.pow_le_pow_right hp.pos ha_le
    exact (Nat.mul_le_mul_right (q ^ b) hpow_le).trans
      (Finset.le_sup (f := fun b => p ^ Nat.log p (N / q ^ b) * q ^ b)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hb_le)))
