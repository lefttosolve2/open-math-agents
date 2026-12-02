import OMAStatements.S_mo_368214
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368214.main := by
  intro H _ _ _ _ Q P _ _ h
  have sc (n : ℕ) : Q * P^(n+1) - P^(n+1) * Q = ((n+1 : ℕ) : ℂ) • (Complex.I • P^n) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [show P^(n+1+1) = P^(n+1)*P by rw [pow_succ]]
      calc
        Q * (P^(n+1)*P) - (P^(n+1)*P)*Q =
            (Q * P^(n+1) - P^(n+1) * Q)*P + P^(n+1)*(Q*P-P*Q) := by noncomm_ring
        _ = ((n+1+1 : ℕ) : ℂ) • (Complex.I • P^(n+1)) := by
          rw [ih,h,smul_mul_assoc,smul_mul_assoc,← pow_succ,mul_smul_comm,mul_one]
          simp only [Nat.cast_add,Nat.cast_one,
            add_smul,one_smul]
  have hp (n : ℕ) : P^n ≠ 0 := by
    induction n with
    | zero => simpa
    | succ n ih =>
      intro hz
      have hh := sc n
      rw [hz,mul_zero,zero_mul,sub_zero] at hh
      exact (smul_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))
        (smul_ne_zero Complex.I_ne_zero ih)) hh.symm
  obtain ⟨n,hn⟩ := exists_nat_gt (2*‖Q‖*‖P‖)
  have hbound : ((n : ℝ)+1) * ‖P^n‖ ≤ (2*‖Q‖*‖P‖)*‖P^n‖ := by
    calc
      _ = ‖Q * P^(n+1) - P^(n+1) * Q‖ := by
        rw [sc,norm_smul,norm_smul,Complex.norm_I,one_mul,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
      _ ≤ ‖Q * P^(n+1)‖ + ‖P^(n+1) * Q‖ := norm_sub_le _ _
      _ ≤ ‖Q‖*‖P^(n+1)‖ + ‖P^(n+1)‖*‖Q‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = (2*‖Q‖) * ‖P^(n+1)‖ := by ring
      _ ≤ (2*‖Q‖) * (‖P^n‖*‖P‖) :=
        mul_le_mul_of_nonneg_left (by rw [pow_succ]; exact norm_mul_le _ _) (by positivity)
      _ = _ := by ring
  have he := le_of_mul_le_mul_right hbound (norm_pos_iff.2 (hp n))
  linarith
