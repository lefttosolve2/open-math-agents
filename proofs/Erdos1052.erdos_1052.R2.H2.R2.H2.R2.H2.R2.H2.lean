import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H1.R2.H1.lean (via LTS Wiki)
-- This step has word for word the same statement as step Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H1.R2.H1,
-- and that step has a shorter proof on main. The proof below is that proof, with only the target name changed.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2.H2 := by
  intro c _ _ a S b u _ _ hsub hS q hq p r hp hr hd h3
  have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
  have hqodd : q % 2 = 1 := (hS q hq).1.eq_two_or_odd.resolve_left (by omega)
  have hp3 : 3 ≤ p := le_trans h3 (min_le_left _ _)
  have hr3 : 3 ≤ r := le_trans h3 (min_le_right _ _)
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hro : r % 2 = 1 := hr.eq_two_or_odd.resolve_left (by omega)
  have hpr : ¬ 2 ∣ p * r := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h | h <;> omega
  have hx := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hcop2 : Nat.Coprime 2 (p * r) := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; exact hpr
  have hcop : Nat.Coprime (p * r) (2 ^ (1 + q).factorization 2) :=
    Nat.Coprime.pow_right _ hcop2.symm
  have hd' : p * r ∣ 2 ^ (1 + q).factorization 2 * ((1 + q) / 2 ^ (1 + q).factorization 2) := by
    rw [hx]; exact hd
  refine ⟨hcop.dvd_of_dvd_mul_left hd', ?_⟩
  have h2 : 2 ∣ 1 + q := by omega
  have h2pr : 2 * (p * r) ∣ 1 + q := hcop2.mul_dvd_of_dvd_of_dvd h2 hd
  have hle := Nat.le_of_dvd (by omega) h2pr
  have hm : (min p r) ^ 2 ≤ p * r := by
    rw [pow_two]; exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)
  omega
