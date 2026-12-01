import OMAReductions.R_Erdos396_erdos_396_R25
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R25.H1 := by
  have h1 : ∀ n m : ℕ, m ≤ n → n.descFactorial m * (n - m).factorial = n.factorial := by
    intro n m hmn
    rw [Nat.descFactorial_eq_factorial_mul_choose n m, mul_comm m.factorial (n.choose m)]
    exact Nat.choose_mul_factorial_mul_factorial hmn
  have h2 : ∀ n : ℕ, n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    intro n
    rw [Nat.centralBinom_eq_two_mul_choose n, two_mul n]
    exact Nat.add_choose_mul_factorial_mul_factorial n n
  refine ⟨h1, h2, ?_⟩
  intro k n hkn
  have hd : n.descFactorial (k + 1) * (n - (k + 1)).factorial = n.factorial :=
    h1 n (k + 1) (by omega)
  have hc : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := h2 n
  let M : ℕ := (n - (k + 1)).factorial * (n.factorial * n.factorial)
  have hM_pos : 0 < M :=
    Nat.mul_pos (Nat.factorial_pos _)
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have hlhs_eq : n.descFactorial (k + 1) * M = (n.factorial) ^ 3 := by
    calc
      n.descFactorial (k + 1) * ((n - (k + 1)).factorial * (n.factorial * n.factorial))
        = (n.descFactorial (k + 1) * (n - (k + 1)).factorial) *
            (n.factorial * n.factorial) := by ring
      _ = n.factorial * (n.factorial * n.factorial) := by rw [hd]
      _ = (n.factorial) ^ 3 := by ring
  have hrhs_eq : n.centralBinom * M = (2 * n).factorial * (n - (k + 1)).factorial := by
    calc
      n.centralBinom * ((n - (k + 1)).factorial * (n.factorial * n.factorial))
        = (n.centralBinom * n.factorial * n.factorial) * (n - (k + 1)).factorial := by ring
      _ = (2 * n).factorial * (n - (k + 1)).factorial := by rw [hc]
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_⟩
      calc
        (2 * n).factorial * (n - (k + 1)).factorial
          = n.centralBinom * M := hrhs_eq.symm
        _ = (n.descFactorial (k + 1) * q) * M := by rw [hq]
        _ = (n.descFactorial (k + 1) * M) * q := by ring
        _ = (n.factorial) ^ 3 * q := by rw [hlhs_eq]
    · rintro ⟨q, hq⟩
      refine ⟨q, Nat.mul_right_cancel hM_pos ?_⟩
      calc
        n.centralBinom * M
          = (2 * n).factorial * (n - (k + 1)).factorial := hrhs_eq
        _ = (n.factorial) ^ 3 * q := hq
        _ = (n.descFactorial (k + 1) * M) * q := by rw [← hlhs_eq]
        _ = (n.descFactorial (k + 1) * q) * M := by ring
  · intro p
    have hdf_nz : n.descFactorial (k + 1) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hd
      exact Nat.factorial_ne_zero n hd.symm
    have hcb_nz : n.centralBinom ≠ 0 := by
      intro hz
      rw [hz, zero_mul, zero_mul] at hc
      exact Nat.factorial_ne_zero (2 * n) hc.symm
    have hfd : (n.descFactorial (k + 1)).factorization p +
        ((n - (k + 1)).factorial).factorization p = (n.factorial).factorization p := by
      have := congrArg (fun x => x.factorization p) hd
      rwa [Nat.factorization_mul hdf_nz (Nat.factorial_ne_zero _), Finsupp.add_apply] at this
    have hfc : (n.centralBinom).factorization p + (n.factorial).factorization p +
        (n.factorial).factorization p = ((2 * n).factorial).factorization p := by
      have := congrArg (fun x => x.factorization p) hc
      rwa [Nat.factorization_mul (mul_ne_zero hcb_nz (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
        Nat.factorization_mul hcb_nz (Nat.factorial_ne_zero _),
        Finsupp.add_apply, Finsupp.add_apply] at this
    omega
