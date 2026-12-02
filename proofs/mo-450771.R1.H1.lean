import OMAReductions.R_mo_450771_R1
import Mathlib

lemma tri_sqrt (k m : ℕ) (h : k * (k + 1) / 2 = m) : k = Nat.sqrt (2 * m) := by
  have h2 : k * (k + 1) = 2 * m := by
    have : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    omega
  apply le_antisymm
  · apply Nat.le_sqrt.2; nlinarith
  · have := Nat.sqrt_lt.2 (show 2*m < (k+1)*(k+1) by nlinarith)
    omega

lemma fin_check : ∀ n < 101, (Nat.factorial n + 1 = Nat.sqrt (2*(Nat.factorial n+1)) * (Nat.sqrt (2*(Nat.factorial n+1)) + 1) / 2 → Nat.factorial n + 1 = 3) := by decide +kernel

theorem OMA.solution : OMA.R_mo_450771_R1.H1 := by
  intro n k hn h
  have hk := tri_sqrt k _ h.symm
  have := fin_check n (by omega)
  rw [← hk] at this
  exact this h
