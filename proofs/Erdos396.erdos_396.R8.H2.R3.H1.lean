import OMAReductions.R_Erdos396_erdos_396_R8_H2_R3

-- Step Erdos396.erdos_396.R8.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R8.H2.R3
-- Credit: @josusanmartin
-- Each base-p digit of n that is at least p / 2 produces a carry of n + n one position higher, and Kummer's theorem counts the carries.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R8_H2_R3.H1 := by
  intro p X hp
  haveI : Fact p.Prime := ⟨hp⟩
  have e : X + X = 2 * X := by ring
  have key := padicValNat_choose' (p := p) (n := X) (k := X) (b := Nat.log p (2 * X) + 1)
    (by rw [e]; exact Nat.lt_succ_self _)
  rw [e] at key
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose, key]
  apply Finset.card_le_card_of_injOn (fun r => r + 1)
  · intro r hr
    try simp only [Finset.mem_coe] at hr ⊢
    show r + 1 ∈ _
    have hd := (Finset.mem_filter.mp hr).2
    have h3 := Nat.mul_le_mul_left (p ^ r) hd
    have hc : p ^ (r + 1) ≤ 2 * (X % p ^ (r + 1)) := by
      rw [Nat.mod_pow_succ, pow_succ]
      nlinarith [h3, Nat.zero_le (X % p ^ r)]
    have hlog : r + 1 ≤ Nat.log p (2 * X) :=
      Nat.le_log_of_pow_le hp.one_lt (hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le X (p ^ (r + 1)))))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro a _ b _ hab
    simpa using hab
