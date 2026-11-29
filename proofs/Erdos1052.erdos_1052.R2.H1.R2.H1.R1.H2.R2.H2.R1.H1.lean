import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1
import Mathlib

/-! A divisor of `2 * e` that does not divide `e` carries exactly one extra factor of two. -/

open Nat

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1.H1 := by
  intro d e hd h2e hne
  have he : e ≠ 0 := by
    rintro rfl
    exact hne (dvd_zero d)
  have h2ne : 2 * e ≠ 0 := mul_ne_zero two_ne_zero he
  have hle : d.factorization ≤ (2 * e).factorization :=
    (factorization_le_iff_dvd hd h2ne).2 h2e
  have hnot : ¬ d.factorization ≤ e.factorization :=
    (factorization_le_iff_dvd hd he).not.2 hne
  obtain ⟨p, hpgt⟩ : ∃ p, e.factorization p < d.factorization p := by
    by_contra h
    push Not at h
    apply hnot
    rw [Finsupp.le_def]
    exact h
  have hprime : p.Prime := by
    by_contra hnp
    have hd0 : d.factorization p = 0 := factorization_eq_zero_of_not_prime d hnp
    have he0 : e.factorization p = 0 := factorization_eq_zero_of_not_prime e hnp
    omega
  have hp2 : p = 2 := by
    by_contra hne2
    have hle_p : d.factorization p ≤ e.factorization p := by
      have hbound := hle p
      rw [Nat.factorization_mul two_ne_zero he, Finsupp.add_apply] at hbound
      have h2p : (2 : ℕ).factorization p = 0 := by
        apply factorization_eq_zero_of_not_dvd
        intro hdiv
        rcases (dvd_prime prime_two).1 hdiv with hp1 | hp2'
        · exact hprime.ne_one hp1
        · exact hne2 hp2'
      simp [h2p] at hbound
      exact hbound
    omega
  subst hp2
  have hval : d.factorization 2 = e.factorization 2 + 1 := by
    have hle2 : d.factorization 2 ≤ e.factorization 2 + 1 := by
      have hbound := hle 2
      rw [Nat.factorization_mul two_ne_zero he, Finsupp.add_apply] at hbound
      have h22 : (2 : ℕ).factorization 2 = 1 := by
        have : Fact (Nat.Prime 2) := ⟨prime_two⟩
        rw [factorization_def _ prime_two, padicValNat_self]
      omega
    omega
  have hdiv2 : 2 ∣ d :=
    (prime_two.dvd_iff_one_le_factorization hd).2 (by omega : 1 ≤ d.factorization 2)
  refine ⟨hdiv2, ?_⟩
  rw [← factorization_def d prime_two, ← factorization_def e prime_two]
  exact hval
