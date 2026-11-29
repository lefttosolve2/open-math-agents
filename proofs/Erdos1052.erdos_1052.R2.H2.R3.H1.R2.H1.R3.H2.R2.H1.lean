import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R2.H1
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2.H1 := by
  intro m D hlt
  by_contra hne
  have hgcd : m.gcd D.factorial ≠ 1 := by
    simpa [Nat.Coprime] using hne
  set p := (m.gcd D.factorial).minFac
  have hp : p.Prime := Nat.minFac_prime hgcd
  have hdvd : p ∣ m.gcd D.factorial := Nat.minFac_dvd _
  have hm : p ∣ m := dvd_trans hdvd (Nat.gcd_dvd_left _ _)
  have hf : p ∣ D.factorial := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
  have hnot : ∀ n, n < p → ¬ p ∣ n.factorial := by
    intro n hn
    induction n with
    | zero =>
        intro h1
        exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
    | succ n ih =>
        rw [Nat.factorial_succ]
        intro hd
        rcases (hp.dvd_mul).mp hd with h1 | h2
        · have : p ≤ n + 1 := Nat.le_of_dvd (by omega) h1
          omega
        · exact ih (by omega) h2
  have hple : p ≤ D := by
    by_contra hgt
    exact hnot D (by omega) hf
  have hmin : m.minFac ≤ p := Nat.minFac_le_of_dvd (Nat.Prime.one_lt hp) hm
  omega

