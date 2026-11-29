import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R1
import Mathlib

private lemma even_two_pow_mod_three {k : ℕ} (hk : Even k) : 2 ^ k % 3 = 1 := by
  obtain ⟨m, rfl⟩ := hk
  have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have hm := h.pow m
  change 4 ^ m % 3 = 1 ^ m % 3 at hm
  simpa [← two_mul, pow_mul] using hm

private lemma natCast_zmod_eq_zero_of_dvd {p n : ℕ} (h : p ∣ n) :
    (n : ZMod p) = 0 := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  simp

private lemma dvd_of_natCast_zmod_eq_zero {p n : ℕ}
    (h : (n : ZMod p) = 0) : p ∣ n := by
  have hv := congrArg ZMod.val h
  have hmod : n % p = 0 := by
    simpa [ZMod.val_natCast] using hv
  exact Nat.dvd_of_mod_eq_zero hmod

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H1_R1.H1 := by
  intro p a hp hp3 hpow hdvd
  let k := (p + 1).log2
  change p + 1 = 2 ^ k at hpow
  have hk : Odd k := by
    rcases Nat.even_or_odd k with he | ho
    · exfalso
      have hm := even_two_pow_mod_three he
      rw [← hpow] at hm
      omega
    · exact ho
  have hB : (2 : ZMod p) ^ k = 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hpow
    simpa using h.symm
  have hzero : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 :=
    natCast_zmod_eq_zero_of_dvd hdvd
  have hA : (2 : ZMod p) ^ a = -1 := by
    have hz := hzero
    push_cast at hz
    linear_combination hz
  have hone : (1 : ZMod p) = -1 := by
    calc
      (1 : ZMod p) = 1 ^ a := by simp
      _ = ((2 : ZMod p) ^ k) ^ a := by rw [hB]
      _ = (2 : ZMod p) ^ (k * a) := by rw [pow_mul]
      _ = (2 : ZMod p) ^ (a * k) := by rw [Nat.mul_comm]
      _ = ((2 : ZMod p) ^ a) ^ k := by rw [pow_mul]
      _ = (-1 : ZMod p) ^ k := by rw [hA]
      _ = -1 := hk.neg_one_pow
  have htwo : (2 : ZMod p) = 0 := by
    linear_combination hone
  have htwo' : ((2 : ℕ) : ZMod p) = 0 := by
    simpa using htwo
  have hp2 : p ∣ 2 := dvd_of_natCast_zmod_eq_zero htwo'
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hp2
  have hge := hp.two_le
  omega
