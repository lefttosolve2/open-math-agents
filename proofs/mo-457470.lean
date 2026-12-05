import OMAStatements.S_mo_457470

namespace OMA.P_mo_457470
open OMA.S_mo_457470

theorem solution : ∀ p q N : ℕ, p.Prime → q.Prime → p ≠ q → 0 < N →
    IsGreatest {m : ℕ | m ≤ N ∧ ∃ a b : ℕ, m = p ^ a * q ^ b} (closest p q N) := by
  intro p q N hp hq _ hN
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  let f : ℕ → ℕ := fun b => p ^ Nat.log p (N / q ^ b) * q ^ b
  have hfb_mem : ∀ b ∈ Finset.range (Nat.log q N + 1),
      f b ≤ N ∧ ∃ a b' : ℕ, f b = p ^ a * q ^ b' := by
    intro b hb
    rw [Finset.mem_range] at hb
    have hqb_le : q ^ b ≤ N := Nat.pow_le_of_le_log hN.ne' (Nat.lt_succ_iff.mp hb)
    have hdiv_pos : 0 < N / q ^ b := Nat.div_pos hqb_le (pow_pos hq.pos b)
    have hpow_le : p ^ Nat.log p (N / q ^ b) ≤ N / q ^ b := Nat.pow_log_le_self p hdiv_pos.ne'
    have hprod_le : p ^ Nat.log p (N / q ^ b) * q ^ b ≤ N :=
      (Nat.mul_le_mul_right (q ^ b) hpow_le).trans (Nat.div_mul_le_self N (q ^ b))
    exact ⟨hprod_le, Nat.log p (N / q ^ b), b, rfl⟩
  constructor
  · have hne : (Finset.range (Nat.log q N + 1)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    obtain ⟨b, hb, hsup⟩ := Finset.exists_mem_eq_sup _ hne f
    change (Finset.range (Nat.log q N + 1)).sup f ∈ _
    rw [hsup]
    exact hfb_mem b hb
  · rintro m ⟨hmN, a, b, rfl⟩
    have hqb_le : q ^ b ≤ N :=
      (Nat.le_mul_of_pos_left (q ^ b) (pow_pos hp.pos a)).trans hmN
    have hb_le : b ≤ Nat.log q N := Nat.le_log_of_pow_le hq1 hqb_le
    have hpa_le : p ^ a ≤ N / q ^ b :=
      (Nat.le_div_iff_mul_le (pow_pos hq.pos b)).mpr hmN
    have ha_le : a ≤ Nat.log p (N / q ^ b) := Nat.le_log_of_pow_le hp1 hpa_le
    have hle_fb : p ^ a * q ^ b ≤ f b :=
      Nat.mul_le_mul_right (q ^ b) (Nat.pow_le_pow_right hp.pos ha_le)
    exact hle_fb.trans (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hb_le)))

end OMA.P_mo_457470

theorem OMA.solution : type_of% @OMA.S_mo_457470.main := OMA.P_mo_457470.solution
