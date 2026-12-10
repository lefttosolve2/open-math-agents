import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

-- Adapted from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H2.R1.H2 (PR #88083 by @tsik2011-dev): same argument with the constants changed.
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H2.R1.H4.R1.H3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

namespace OMA.Helpers69113H2

private def sq5Mod (p : ℕ) : ℕ → ℕ
  | 0 => 5 % p
  | k + 1 => (sq5Mod p k * sq5Mod p k) % p

private theorem sq5Mod_eq (p v : ℕ) : sq5Mod p v = 5 ^ (2 ^ v) % p := by
  induction v with
  | zero => simp [sq5Mod]
  | succ k ih =>
    simp [sq5Mod, ih, pow_succ, pow_mul, Nat.mul_mod]

private theorem dvd_one_add_five_pow_two_pow {p v : ℕ} (h : (1 + sq5Mod p v) % p = 0) :
    p ∣ 1 + 5 ^ (2 ^ v) := by
  rw [sq5Mod_eq, Nat.add_mod_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

private theorem five_pow_two_pow_dvd {e v : ℕ} (hev : e % 2 ^ (v + 1) = 2 ^ v) :
    1 + 5 ^ (2 ^ v) ∣ 1 + 5 ^ e := by
  let q := e / 2 ^ (v + 1)
  have he_eq : e = 2 ^ v * (2 * q + 1) := by
    have hdiv : e = 2 ^ (v + 1) * q + e % 2 ^ (v + 1) := (Nat.div_add_mod e (2 ^ (v + 1))).symm
    have h2 : 2 ^ (v + 1) = 2 ^ v * 2 := pow_succ 2 v
    rw [hev, h2] at hdiv
    linarith
  have hodd : Odd (2 * q + 1) := ⟨q, rfl⟩
  have hpow : (5 ^ (2 ^ v)) ^ (2 * q + 1) + 1 ^ (2 * q + 1) = 5 ^ e + 1 := by
    rw [one_pow, ← pow_mul, ← he_eq]
  rw [add_comm (1 : ℕ) (5 ^ (2 ^ v)), add_comm (1 : ℕ) (5 ^ e), ← hpow]
  exact hodd.nat_add_dvd_pow_add_pow (5 ^ (2 ^ v)) 1

private theorem obs_e_mod3 {e v p : ℕ} {P : Finset ℕ}
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hdiv : (1 + sq5Mod p v) % p = 0) (h3p : 3 ∣ p + 1) : e % 2 ^ (v + 1) ≠ 2 ^ v := by
  intro hev
  have hpe : p ∣ 1 + 5 ^ e := (dvd_one_add_five_pow_two_pow hdiv).trans (five_pow_two_pow_dvd hev)
  have hpP : p ∈ P := s7 p hp hp2 (fun h => hp5 (Finset.mem_singleton.mp h)) hpe
  exact cleanP p hpP h3p

end OMA.Helpers69113H2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H2_R1_H4_R1.H3 := by
  refine ⟨0, fun n hn hrepeat _ _ _ _ _ _ clean _ he23 => ?_⟩
  exfalso
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({5} : Finset ℕ))
  have memP (q : ℕ) : q ∈ P ↔ q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 := by
    simp [P, and_assoc, and_left_comm, and_comm]
  obtain ⟨hp, _, balance⟩ := setup hn hrepeat
  obtain ⟨_, _, _, _, _, _, s7, _⟩ := facts hp (hK5 (n.factorization 5)) balance
  have cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1 := by
    intro q hq
    exact clean q ((memP q).mp hq).1 ((memP q).mp hq).2.1 ((memP q).mp hq).2.2
  have hne := OMA.Helpers69113H2.obs_e_mod3 (v := 23) (p := 167772161) s7 cleanP
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.prime_167772161 (by decide) (by decide) (by decide) (by decide)
  exact hne (by simpa using he23)
