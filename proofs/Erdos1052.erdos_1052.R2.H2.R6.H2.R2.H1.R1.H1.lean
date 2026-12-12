import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2_H1_R1
import Mathlib.NumberTheory.LucasLehmer

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2_H1_R1.H1 states the same proposition as OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2_H1_R2.H1,
-- solved in proofs/Erdos1052.erdos_1052.R2.H2.R6.H2.R2.H1.R2.H1.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R2.H2.R6.H2.R2.H1.R2.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2_H1_R1.H1 := by
  intro p a hp hgt he hd
  let n := (p + 1).log2
  change p + 1 = 2 ^ n at he
  have hm : mersenne n = p := by
    unfold mersenne
    omega
  have hn : n.Prime := Nat.Prime.of_mersenne (hm ▸ hp)
  have hnodd : Odd n := hn.odd_of_ne_two (by
    intro h
    rw [h] at he
    norm_num at he
    omega)
  have hperiod : (2 : ZMod p) ^ n = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod p)) he
    simpa using h.symm
  have hzero := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hzero
  have hneg : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hzero
  have hone : (1 : ZMod p) = -1 := calc
    (1 : ZMod p) = ((2 : ZMod p) ^ n) ^ a := by simp [hperiod]
    _ = ((2 : ZMod p) ^ a) ^ n := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ = -1 := by rw [hneg, hnodd.neg_one_pow]
  have htwo : (2 : ZMod p) = 0 := by linear_combination hone
  have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using htwo)
  have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  omega
