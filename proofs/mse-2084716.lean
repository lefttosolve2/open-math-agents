import OMAStatements.S_mse_2084716
import Mathlib

open OMA.S_mse_2084716

private noncomputable def aa (n : ℕ) : ℚ :=
  2 * (n.factorial : ℚ) * ((2 * n).factorial : ℚ) / ((3 * n + 2).factorial : ℚ)
private noncomputable def bb (n : ℕ) : ℚ :=
  3 * (n.factorial : ℚ) * ((2 * n + 2).factorial : ℚ) / ((3 * n + 3).factorial : ℚ)

private lemma aa_step (n : ℕ) : aa (n + 1) = aa n *
    (((n : ℚ) + 1) * (n + 1/2) / ((n+4/3)*(n+5/3))) * (4/27) := by
  have hf2 : (2*n+2).factorial = (2*n+2)*(2*n+1)*(2*n).factorial := by
    rw [show 2*n+2 = (2*n+1)+1 by omega, Nat.factorial_succ]
    rw [show 2*n+1 = (2*n)+1 by omega, Nat.factorial_succ]
    ring
  have hf3 : (3*n+5).factorial = (3*n+5)*(3*n+4)*(3*n+3)*(3*n+2).factorial := by
    rw [show 3*n+5 = (3*n+4)+1 by omega, Nat.factorial_succ]
    rw [show 3*n+4 = (3*n+3)+1 by omega, Nat.factorial_succ]
    rw [show 3*n+3 = (3*n+2)+1 by omega, Nat.factorial_succ]
    ring
  unfold aa
  rw [show 2*(n+1)=2*n+2 by omega, show 3*(n+1)+2=3*n+5 by omega]
  rw [hf2, hf3, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma bb_step (n : ℕ) : bb (n + 1) = bb n *
    (((n : ℚ) + 1) * (n + 3/2) / ((n+4/3)*(n+5/3))) * (4/27) := by
  have hf2 : (2*n+4).factorial = (2*n+4)*(2*n+3)*(2*n+2).factorial := by
    rw [show 2*n+4 = (2*n+3)+1 by omega, Nat.factorial_succ]
    rw [show 2*n+3 = (2*n+2)+1 by omega, Nat.factorial_succ]
    ring
  have hf3 : (3*n+6).factorial = (3*n+6)*(3*n+5)*(3*n+4)*(3*n+3).factorial := by
    rw [show 3*n+6 = (3*n+5)+1 by omega, Nat.factorial_succ]
    rw [show 3*n+5 = (3*n+4)+1 by omega, Nat.factorial_succ]
    rw [show 3*n+4 = (3*n+3)+1 by omega, Nat.factorial_succ]
    ring
  unfold bb
  rw [show 2*(n+1)+2=2*n+4 by omega, show 3*(n+1)+3=3*n+6 by omega]
  rw [hf2, hf3, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma bb_choose (n : ℕ) : bb n = 3 / (((n+1 : ℕ) : ℚ) * (Nat.choose (3*(n+1)) (n+1) : ℚ)) := by
  have hn : n+1 ≤ 3*n+3 := by omega
  have hchooseNat : Nat.choose (3*n+3) (n+1) * (n+1).factorial * (2*n+2).factorial = (3*n+3).factorial := by
    simpa only [show 3*n+3-(n+1)=2*n+2 by omega] using
      (Nat.choose_mul_factorial_mul_factorial (n:=3*n+3) (k:=n+1) hn)
  have hchoose : (Nat.choose (3*n+3) (n+1) : ℚ) * ((n+1).factorial : ℚ) * ((2*n+2).factorial : ℚ) = ((3*n+3).factorial : ℚ) := by
    exact_mod_cast hchooseNat
  have hne : (Nat.choose (3*n+3) (n+1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hn).ne' 
  unfold bb
  rw [show 3*(n+1)=3*n+3 by omega]
  rw [←hchoose]
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  rw [Nat.factorial_succ]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mse_2084716.main := by
  have ha : ∀ n : ℕ, aTerm n = aa n := by
    intro n
    induction n with
    | zero => norm_num [aTerm, aa]
    | succ n ih =>
      change aTerm (n+1) = aa (n+1)
      rw [aTerm, ih]
      exact (aa_step n).symm
  have hb : ∀ n : ℕ, bTerm n = bb n := by
    intro n
    induction n with
    | zero => norm_num [bTerm, bb]
    | succ n ih =>
      change bTerm (n+1) = bb (n+1)
      rw [bTerm, ih]
      exact (bb_step n).symm
  intro n
  constructor
  · simpa [aa] using ha n
  · exact (hb n).trans (bb_choose n)
