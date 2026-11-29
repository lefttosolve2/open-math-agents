import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H1
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro p hp h3
  have hmod : p % 2 = 1 := by
    have hnd : ¬ 2 ∣ p := by
      intro hd
      have : p = 2 := Eq.symm ((Nat.Prime.eq_one_or_self_of_dvd hp 2 hd).resolve_left (by decide))
      omega
    have : p % 2 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hnd
    have : p % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  have hsplit : 1 + p = 2 * (p / 2 + 1) := by
    have h := Nat.div_add_mod p 2
    rw [hmod] at h
    omega
  have hm : p / 2 + 1 ≠ 0 := by omega
  have hmul := Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hm
  have happ : (2 * (p / 2 + 1)).factorization 2 =
      Nat.factorization 2 2 + (p / 2 + 1).factorization 2 := by
    simpa [Finsupp.add_apply] using congrArg (fun f : ℕ →₀ ℕ => f 2) hmul
  have hfac : (1 + p).factorization 2 = 1 + (p / 2 + 1).factorization 2 := by
    rw [hsplit, happ, Nat.Prime.factorization_self Nat.prime_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfac]
    omega
  · intro h4
    have hd : 2 ∣ p / 2 + 1 := by
      have h := Nat.div_add_mod p 4
      rw [h4] at h
      omega
    rw [hfac]
    have hrest : (p / 2 + 1).factorization 2 ≠ 0 := by
      intro h0
      rw [Nat.factorization_def _ Nat.prime_two, padicValNat.eq_zero_iff] at h0
      rcases h0 with h0 | h0 | h0
      · cases h0
      · omega
      · exact h0 hd
    omega
  · intro h4
    have hnot : ¬ 2 ∣ p / 2 + 1 := by
      intro hd
      have h := Nat.div_add_mod p 4
      rw [h4] at h
      omega
    rw [hfac, Nat.factorization_eq_zero_of_not_dvd hnot]
