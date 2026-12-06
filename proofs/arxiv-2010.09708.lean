import OMAStatements.S_arxiv_2010_09708

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09708.main := by
  intro n hn q hq A m hm hA
  have hqn : q ^ n = 1 := hq.pow_eq_one
  have hpow_mod : ∀ k : ℕ, q ^ (k % n) = q ^ k := by
    intro k
    conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hqn, one_pow, one_mul]
  have hshift : q ^ m.val * ∑ a ∈ A, q ^ a.val = ∑ a ∈ A, q ^ a.val := by
    rw [Finset.mul_sum]
    have hterm : ∑ a ∈ A, q ^ m.val * q ^ a.val = ∑ a ∈ A, q ^ (a + m).val := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ZMod.val_add, hpow_mod, pow_add, mul_comm]
    rw [hterm]
    refine Finset.sum_bij (fun a _ => a + m) (fun a ha => (hA a).2 ha) ?_ ?_ (fun _ _ => rfl)
    · intro a₁ _ a₂ _ h
      exact add_right_cancel h
    · intro b hb
      refine ⟨b - m, (hA (b - m)).1 ?_, sub_add_cancel b m⟩
      simpa [sub_add_cancel] using hb
  have hm_ne : m.val ≠ 0 := by
    intro h0
    apply hm
    rw [← ZMod.natCast_zmod_val m, h0, Nat.cast_zero]
  have hne : q ^ m.val - 1 ≠ 0 :=
    sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt hm_ne (ZMod.val_lt m))
  have hmul : (q ^ m.val - 1) * ∑ a ∈ A, q ^ a.val = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left hne
