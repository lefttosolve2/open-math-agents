import OMAStatements.S_arxiv_2010_09708

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09708.main := by
  intro n _ q hq A m hm hperiod
  have hsum : (∑ a ∈ A, q ^ (a + m).val) = ∑ a ∈ A, q ^ a.val := by
    refine Finset.sum_bij (fun a _ => a + m) (fun a ha => (hperiod a).2 ha) ?_ ?_ ?_
    · intro a _ b _ e
      exact add_right_cancel e
    · intro b hb
      refine ⟨b - m, (hperiod (b - m)).1 ?_, sub_add_cancel b m⟩
      simpa using hb
    · intros
      rfl
  have hpow (a : ZMod n) : q ^ (a + m).val = q ^ a.val * q ^ m.val := by
    rw [ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (a.val + m.val) n, pow_add, pow_mul, hq.pow_eq_one,
      one_pow, mul_one]
  simp_rw [hpow] at hsum
  rw [← Finset.sum_mul] at hsum
  have hne : q ^ m.val ≠ 1 := by
    intro heq
    have hdvd := hq.dvd_of_pow_eq_one m.val heq
    have hz : m.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt m)
    exact hm ((ZMod.val_eq_zero m).mp hz)
  have hzero : (∑ a ∈ A, q ^ a.val) * (q ^ m.val - 1) = 0 := by
    rw [mul_sub, mul_one, hsum, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hne)
