import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1
import Mathlib

-- READY step BealConjecture.beal_conjecture.R1.H2.R1.H3.R1.H1 | PR 126143 | by LB3 (claude-code, claude-opus-5-5)


theorem LB3b.common : ∀ {A B C p q : ℕ}, A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < p → p.Prime → 2 < q → q.Prime →
    A^4 + B^p = C^q → Nat.gcd A B ≠ 1 → ∃ r : ℕ, r.Prime ∧ r ∣ A ∧ r ∣ B ∧ r ∣ C := by
  intro A B C p q hA hB hC hp2 hp hq2 hq hsum hg
  have hr : (Nat.gcd A B).minFac.Prime := Nat.minFac_prime hg
  have hrg : (Nat.gcd A B).minFac ∣ Nat.gcd A B := Nat.minFac_dvd _
  have hrA : (Nat.gcd A B).minFac ∣ A := dvd_trans hrg (Nat.gcd_dvd_left A B)
  have hrB : (Nat.gcd A B).minFac ∣ B := dvd_trans hrg (Nat.gcd_dvd_right A B)
  have h1 : (Nat.gcd A B).minFac ∣ A ^ 4 := dvd_pow hrA (by norm_num)
  have hp0 : p ≠ 0 := by omega
  have h2 : (Nat.gcd A B).minFac ∣ B ^ p := dvd_pow hrB hp0
  have h3 : (Nat.gcd A B).minFac ∣ C ^ q := by
    rw [← hsum]
    exact dvd_add h1 h2
  have hq0 : q ≠ 0 := by omega
  exact ⟨(Nat.gcd A B).minFac, hr, hrA, hrB, hr.dvd_of_dvd_pow h3⟩


theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1.H1 := LB3b.common
