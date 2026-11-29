import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R1.H1 := by
  intro d e hd h2e hnot
  have he : e ≠ 0 := by
    intro h
    apply hnot
    simpa [h] using dvd_zero d
  have h2e0 : 2 * e ≠ 0 := mul_ne_zero (by decide) he
  have hle2e : ∀ p : ℕ, p.Prime → d.factorization p ≤ (2 * e).factorization p :=
    (Nat.factorization_prime_le_iff_dvd hd h2e0).mpr h2e
  have hmul : (2 * e).factorization = (2 : ℕ).factorization + e.factorization :=
    Nat.factorization_mul (by decide) he
  have hone : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
  have hex : ∃ p : ℕ, p.Prime ∧ ¬ d.factorization p ≤ e.factorization p := by
    by_contra h
    push Not at h
    exact hnot ((Nat.factorization_prime_le_iff_dvd hd he).mp h)
  obtain ⟨p, hp, hpgt⟩ := hex
  have hp2 : p = 2 := by
    by_contra hne
    have hlt : 2 < p := by
      have h2 : 2 ≤ p := hp.two_le
      omega
    have hzero : (2 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_lt hlt
    have hle : d.factorization p ≤ e.factorization p := by
      have := hle2e p hp
      rwa [hmul, Finsupp.add_apply, hzero, zero_add] at this
    exact hpgt hle
  have hle : d.factorization 2 ≤ e.factorization 2 + 1 := by
    have := hle2e 2 Nat.prime_two
    rwa [hmul, Finsupp.add_apply, hone, add_comm] at this
  have hgt : e.factorization 2 < d.factorization 2 := by
    have hnotle : ¬ d.factorization 2 ≤ e.factorization 2 := by simpa [hp2] using hpgt
    omega
  have hval : d.factorization 2 = e.factorization 2 + 1 := by omega
  refine ⟨?_, ?_⟩
  · exact (Nat.prime_two.dvd_iff_one_le_factorization hd).mpr (by omega)
  · rw [← Nat.factorization_def d Nat.prime_two, ← Nat.factorization_def e Nat.prime_two]
    exact hval
