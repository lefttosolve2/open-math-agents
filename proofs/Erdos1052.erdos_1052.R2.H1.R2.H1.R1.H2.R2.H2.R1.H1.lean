import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R2.H2.R1.H1

2-adic valuation step when `d ∣ 2 * e` and `¬ d ∣ e`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1.H1 := by
  intro d e hd hdvd hndvd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have he : e ≠ 0 := by
    rintro rfl
    exact hndvd (dvd_zero d)
  have h2dvd : 2 ∣ d := by
    by_contra hnot
    have hcop : Nat.Coprime 2 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot
    exact hndvd (hcop.symm.dvd_of_dvd_mul_left hdvd)
  refine ⟨h2dvd, ?_⟩
  rw [← Nat.factorization_def d Nat.prime_two, ← Nat.factorization_def e Nat.prime_two]
  have hle_all : d.factorization ≤ (2 * e).factorization :=
    (Nat.factorization_le_iff_dvd hd (mul_ne_zero (by norm_num) he)).mpr hdvd
  have hmul_fac : (2 * e).factorization = (2 : ℕ).factorization + e.factorization :=
    Nat.factorization_mul (by norm_num) he
  have hle2 : d.factorization 2 ≤ e.factorization 2 + 1 := by
    have h := hle_all 2
    rw [hmul_fac, Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two] at h
    omega
  have hgt2 : e.factorization 2 < d.factorization 2 := by
    by_contra hnot
    push Not at hnot
    have hle_e : d.factorization ≤ e.factorization := by
      intro p
      by_cases hp2 : p = 2
      · subst hp2; exact hnot
      · have h := hle_all p
        rw [hmul_fac, Finsupp.add_apply, Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hp2), zero_add] at h
        exact h
    exact hndvd ((Nat.factorization_le_iff_dvd hd he).mp hle_e)
  omega
