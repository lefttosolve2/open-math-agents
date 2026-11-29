import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R1.H2.R2.H1

Credit: @DPS0340
-/

namespace W15P_R2H1R2H2R1H1R1H2R2H1

private lemma two_adic_of_dvd_two_mul (d e : ℕ) (hd0 : d ≠ 0) (hd2e : d ∣ 2 * e) (hndvd : ¬ d ∣ e) :
    2 ∣ d ∧ padicValNat 2 d = padicValNat 2 e + 1 := by
  have he0 : e ≠ 0 := by rintro rfl; exact hndvd (dvd_zero d)
  have h2e0 : 2 * e ≠ 0 := by positivity
  have hle_all : ∀ p : ℕ, d.factorization p ≤ (2 * e).factorization p :=
    (Nat.factorization_le_iff_dvd hd0 h2e0).mpr hd2e
  have h2_le : d.factorization 2 ≤ e.factorization 2 + 1 := by
    have h := hle_all 2
    rw [Nat.factorization_mul (by decide) he0, Finsupp.add_apply, Nat.prime_two.factorization_self] at h
    omega
  have hnot_le : ¬ d.factorization 2 ≤ e.factorization 2 := by
    intro hle2
    apply hndvd
    rw [← Nat.factorization_le_iff_dvd hd0 he0]
    intro p
    by_cases hp2 : p = 2
    · subst hp2; exact hle2
    · have h := hle_all p
      have h2f : (2 : ℕ).factorization p = 0 := by
        simp [Nat.prime_two.factorization, Finsupp.single_apply, hp2]
      rw [Nat.factorization_mul (by decide) he0, Finsupp.add_apply, h2f, zero_add] at h
      exact h
  have hfact_eq : d.factorization 2 = e.factorization 2 + 1 := by omega
  have h2dvd : 2 ∣ d := (Nat.prime_two.dvd_iff_one_le_factorization hd0).mpr (by omega)
  have hvd : padicValNat 2 d = d.factorization 2 := (Nat.factorization_def d Nat.prime_two).symm
  have hve : padicValNat 2 e = e.factorization 2 := (Nat.factorization_def e Nat.prime_two).symm
  exact ⟨h2dvd, by omega⟩

theorem sol : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R2.H1 :=
  two_adic_of_dvd_two_mul

end W15P_R2H1R2H2R1H1R1H2R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R2.H1 :=
  W15P_R2H1R2H2R1H1R1H2R2H1.sol
