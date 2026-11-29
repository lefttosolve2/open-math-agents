import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Push

-- Credit: @Battino1227

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H3 := by
  intro a r ha hr h3 hdvd
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : r ≠ 2 := by omega
  have htwo : (2 : ZMod r) ≠ 0 := by
    intro h
    have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast h)
    exact (by omega : ¬ r ≤ 2) (Nat.le_of_dvd (by decide) hd)
  have hneg : (-1 : ZMod r) ≠ 1 := by
    intro h
    apply htwo
    have hh := congrArg (fun v : ZMod r => v + 1) h
    simpa [one_add_one_eq_two] using hh.symm
  have haPow : (2 : ZMod r) ^ a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) r).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  let e := a.factorization 2
  let b := a / 2 ^ e
  have hab : b * 2 ^ e = a := by
    simpa [e, b, Nat.mul_comm] using Nat.ordProj_mul_ordCompl_eq_self a 2
  let y : ZMod r := (2 : ZMod r) ^ b
  have hy : y ^ 2 ^ e = -1 := by
    change ((2 : ZMod r) ^ b) ^ 2 ^ e = -1
    rw [← pow_mul, hab, haPow]
  have horder : orderOf y = 2 ^ (e + 1) := by
    apply orderOf_eq_prime_pow (p := 2)
    · rw [hy]
      exact hneg
    · rw [pow_succ 2 e, pow_mul, hy]
      simp
  have hpow_dvd : 2 ^ (e + 1) ∣ r - 1 := by
    rw [← horder]
    exact (orderOf_pow_dvd (x := (2 : ZMod r)) b).trans (ZMod.orderOf_dvd_card_sub_one htwo)
  refine ⟨hpow_dvd, ?_⟩
  intro hseven
  obtain ⟨z, hz⟩ := (ZMod.exists_sq_eq_two_iff hne).mpr (Or.inr hseven)
  have hzn : z ≠ 0 := by
    intro hz0
    exact htwo (by simpa [hz0] using hz)
  have hhalf : (2 : ZMod r) ^ ((r - 1) / 2) = 1 := by
    rw [hz, ← sq, ← pow_mul, show 2 * ((r - 1) / 2) = r - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hzn
  have hd' : orderOf y ∣ (r - 1) / 2 := by
    apply orderOf_dvd_of_pow_eq_one
    change ((2 : ZMod r) ^ b) ^ ((r - 1) / 2) = 1
    rw [pow_right_comm, hhalf, one_pow]
  rw [horder, pow_succ] at hd'
  have hev := (show 2 ∣ 2 ^ e * 2 from dvd_mul_left 2 _).trans hd'
  omega
