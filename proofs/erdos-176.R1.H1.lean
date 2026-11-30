import OMAReductions.R_erdos_176_R1

open Finset in
theorem OMA.solution : OMA.R_erdos_176_R1.H1 := by
  intro k hk N hN f hf
  by_contra hcon
  push Not at hcon
  have step (b : ℕ) (hb : 1 ≤ b) (h : b + k ≤ N) : f (b + k) = f b := by
    have e1 := hcon b 1 hb le_rfl (by omega)
    have e2 := hcon (b + 1) 1 (by omega) le_rfl (by omega)
    have h1 := sum_range_succ (fun i => f (b + i)) k
    have h2 := sum_range_succ' (fun i => f (b + i)) k
    simp only [mul_one] at e1
    simp_rw [mul_one, add_assoc, Nat.add_comm 1] at e2
    simp only [add_zero] at h2
    linarith
  have per : ∀ i < k, f (1 + i * k) = f 1 := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [show 1 + (i + 1) * k = 1 + i * k + k by ring,
        step (1 + i * k) (by omega) (by nlinarith), ih (by omega)]
  have hfin := hcon 1 k le_rfl hk (by nlinarith [Nat.sub_add_cancel hk])
  rw [sum_congr rfl (fun i hi => per i (mem_range.1 hi)), sum_const, card_range, nsmul_eq_mul] at hfin
  rcases hf 1 with h | h <;> rw [h] at hfin <;> omega
