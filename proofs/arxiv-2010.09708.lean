import OMAStatements.S_arxiv_2010_09708

namespace OMA.P_arxiv_2010_09708

theorem solution : type_of% @OMA.S_arxiv_2010_09708.main := by
  intro n _ q hq A m hm hinv
  have hm_pos : 0 < m.val := Nat.pos_of_ne_zero fun h0 => hm ((ZMod.val_eq_zero m).mp h0)
  have hm_lt : m.val < n := ZMod.val_lt m
  have hqm_ne : q ^ m.val ≠ 1 := by
    intro h1
    have hdvd : n ∣ m.val := hq.dvd_of_pow_eq_one m.val h1
    exact absurd (Nat.le_of_dvd hm_pos hdvd) (not_le_of_gt hm_lt)
  have hpow_add : ∀ a : ZMod n, q ^ (a + m).val = q ^ a.val * q ^ m.val := by
    intro a
    rw [ZMod.val_add, ← pow_add]
    have hqpow : q ^ n = 1 := hq.pow_eq_one
    have hmod : a.val + m.val = n * ((a.val + m.val) / n) + (a.val + m.val) % n :=
      (Nat.div_add_mod _ _).symm
    conv_rhs => rw [hmod, pow_add, pow_mul, hqpow, one_pow, one_mul]
  have hsum_eq : (∑ a ∈ A, q ^ a.val) * q ^ m.val = ∑ a ∈ A, q ^ a.val := by
    rw [Finset.sum_mul]
    have h1 : ∑ a ∈ A, q ^ a.val * q ^ m.val = ∑ a ∈ A, q ^ (a + m).val :=
      Finset.sum_congr rfl fun a _ => (hpow_add a).symm
    rw [h1]
    refine Finset.sum_bij (fun a _ => a + m) ?_ ?_ ?_ ?_
    · intro a ha; exact (hinv a).mpr ha
    · intro a₁ _ a₂ _ heq; exact add_right_cancel heq
    · intro b hb; exact ⟨b - m, (hinv (b - m)).mp (by simpa using hb), by simp⟩
    · intro _ _; rfl
  have hzero : (∑ a ∈ A, q ^ a.val) * (q ^ m.val - 1) = 0 := by
    linear_combination hsum_eq
  exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hqm_ne)

end OMA.P_arxiv_2010_09708

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09708.main :=
  OMA.P_arxiv_2010_09708.solution
