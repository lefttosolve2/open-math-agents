import OMAReductions.R_oeis_a090698_R1_H2_R1

/-! oeis-a090698.R1.H2.R1.H1: with p - 1 = 2 n^2, 2^(p-1) - 3 = 4^(n^2) - 3. The order d of 4 modulo
q = 23, 131, 59, 83 is 11, 65, 29, 41, and n^2 mod d is 4, 36, 25, 36 on the listed classes, where
4^(n^2 mod d) = 3 mod q (the primes and orders are from the reduction's docstring, @nunukim). -/

namespace OMA.P_oeis_a090698_R1_H2_R1_H1

theorem key {n q d s : ℕ} (hq : 4 ^ d ≡ 1 [MOD q]) (hs : n ^ 2 % d = s) (h3 : 4 ^ s ≡ 3 [MOD q]) :
    4 ^ (n ^ 2) ≡ 3 [MOD q] := by
  have e : 4 ^ (n ^ 2) = (4 ^ d) ^ (n ^ 2 / d) * 4 ^ s := by
    rw [← hs, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e]
  calc (4 ^ d) ^ (n ^ 2 / d) * 4 ^ s ≡ 1 ^ (n ^ 2 / d) * 3 [MOD q] := (hq.pow _).mul h3
    _ = 3 := by simp

theorem sq_mod {n d c : ℕ} (h : n % d = c) : n ^ 2 % d = c ^ 2 % d := by
  rw [Nat.pow_mod, h]

end OMA.P_oeis_a090698_R1_H2_R1_H1

open OMA.P_oeis_a090698_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a090698_R1_H2_R1.H1 := by
  intro p n hp _ _ hcl
  have hn2 : 2 ≤ n := by omega
  have hpow : 2 ^ (p - 1) = 4 ^ (n ^ 2) := by
    rw [hp, show 2 * n ^ 2 + 1 - 1 = 2 * n ^ 2 by omega, pow_mul]
    norm_num
  rw [hpow]
  have hbig : 256 ≤ 4 ^ (n ^ 2) := by
    calc 256 = 4 ^ 4 := by norm_num
      _ ≤ 4 ^ (n ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h23 : 4 ^ 11 ≡ 1 [MOD 23] := by decide
  have h131 : 4 ^ 65 ≡ 1 [MOD 131] := by decide
  have h59 : 4 ^ 29 ≡ 1 [MOD 59] := by decide
  have h83 : 4 ^ 41 ≡ 1 [MOD 83] := by decide
  have hq : ∃ q, 2 ≤ q ∧ q ≤ 131 ∧ 4 ^ (n ^ 2) ≡ 3 [MOD q] := by
    rcases hcl with h | h | h | h | h | h | h | h | h | h
    · exact ⟨23, by norm_num, by norm_num, key (s := 4) h23 ((sq_mod h).trans (by norm_num)) (by decide)⟩
    · exact ⟨23, by norm_num, by norm_num, key (s := 4) h23 ((sq_mod h).trans (by norm_num)) (by decide)⟩
    · exact ⟨131, by norm_num, by norm_num, key (s := 36) h131 ((sq_mod h).trans (by norm_num)) (by decide)⟩
    · exact ⟨131, by norm_num, by norm_num, key (s := 36) h131 ((sq_mod h).trans (by norm_num)) (by decide)⟩
    · exact ⟨131, by norm_num, by norm_num, key (s := 36) h131 ((sq_mod h).trans (by norm_num)) (by decide)⟩
    · exact ⟨131, by norm_num, by norm_num, key (s := 36) h131 ((sq_mod h).trans (by norm_num)) (by decide)⟩
    · exact ⟨59, by norm_num, by norm_num, key (s := 25) h59 ((sq_mod h).trans (by norm_num)) (by decide)⟩
    · exact ⟨59, by norm_num, by norm_num, key (s := 25) h59 ((sq_mod h).trans (by norm_num)) (by decide)⟩
    · exact ⟨83, by norm_num, by norm_num, key (s := 36) h83 ((sq_mod h).trans (by norm_num)) (by decide)⟩
    · exact ⟨83, by norm_num, by norm_num, key (s := 36) h83 ((sq_mod h).trans (by norm_num)) (by decide)⟩
  obtain ⟨q, hq2, hq131, hmod⟩ := hq
  have hdvd : q ∣ 4 ^ (n ^ 2) - 3 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  exact Nat.not_prime_of_dvd_of_lt hdvd hq2 (by omega)
