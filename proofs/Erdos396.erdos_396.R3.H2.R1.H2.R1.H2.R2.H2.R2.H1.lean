import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2

open Finset

private lemma window_val (n m p : ℕ) [Fact p.Prime] (hm : m ≤ n) :
    (∑ i ∈ range m, padicValNat p (n - i)) + padicValNat p (n - m).factorial =
      padicValNat p n.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : n - m = (n - (m + 1)) + 1 := by omega
    have hf : padicValNat p (n - m).factorial =
        padicValNat p (n - m) + padicValNat p (n - (m + 1)).factorial := by
      rw [hs, Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    rw [sum_range_succ, Nat.add_assoc, ← hf]
    exact ih (by omega)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro m n p hm hp
  letI : Fact p.Prime := ⟨hp⟩
  have hw := congrArg (fun t : ℕ => (p - 1) * t) (window_val n m p hm)
  have hb : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    simpa [Nat.centralBinom, two_mul] using Nat.add_choose_mul_factorial_mul_factorial n n
  have hc := congrArg (fun t : ℕ => (p - 1) * padicValNat p t) hb
  simp only [padicValNat.mul (Nat.mul_ne_zero (Nat.centralBinom_ne_zero n)
    (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero n),
    padicValNat.mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n),
    Nat.mul_add, sub_one_mul_padicValNat_factorial] at hc hw
  have hn := Nat.digit_sum_le p n
  have hd := Nat.digit_sum_le p (n - m)
  have ht := Nat.digit_sum_le p (2 * n)
  have hp' : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [Nat.factorization_def _ hp, ← Nat.mul_le_mul_left_iff hp']
  omega
