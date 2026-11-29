import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R1.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R1.H3.R2
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2.H1
  intro a z ha hz hz2
  intro d hd hev hda hodd
  haveI := Fact.mk hz
  have hdd : d = orderOf (2 : ZMod z) / 2 := rfl
  have h20 : (2 : ZMod z) ≠ 0 := by
    intro h
    have h' : ((2:ℕ) : ZMod z) = 0 := by exact_mod_cast h
    have hdv : z ∣ 2 := by
      first
      | exact (ZMod.natCast_eq_zero_iff 2 z).mp h'
      | exact (ZMod.natCast_zmod_eq_zero_iff_dvd 2 z).mp h'
      | exact (ZMod.natCast_self_eq_zero).mp h'
    exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp hdv)
  have hodvd : orderOf (2 : ZMod z) ∣ z - 1 := ZMod.orderOf_dvd_card_sub_one h20
  have ho : orderOf (2 : ZMod z) = 2 * d := by
    obtain ⟨k, hk⟩ := hev
    omega
  have h2d : 2 * d ∣ z - 1 := ho ▸ hodvd
  have hz1 : 0 < z - 1 := by have := hz.two_le; omega
  have hle : 2 * d ≤ z - 1 := Nat.le_of_dvd hz1 h2d
  have hv : d.factorization 2 = a.factorization 2 := by
    obtain ⟨m, hm⟩ := hda
    have hm0 : a / d = m := by rw [hm, Nat.mul_div_cancel_left m hd]
    rw [hm0] at hodd
    have hm0' : m ≠ 0 := hodd.pos.ne'
    rw [hm, Nat.factorization_mul hd.ne' hm0', Finsupp.add_apply]
    have : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro h2
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2))
    omega
  refine ⟨h2d, by omega, hv, ?_⟩
  have hpd : 2 ^ (d.factorization 2) ∣ d := by
    first
    | exact Nat.ordProj_dvd d 2
    | exact Nat.ord_proj_dvd d 2
  have h3 : 2 ^ (a.factorization 2 + 1) ∣ z - 1 := by
    rw [← hv, pow_succ, mul_comm]
    exact (Nat.mul_dvd_mul_left 2 hpd).trans h2d
  have := Nat.le_of_dvd hz1 h3
  omega

end ODStep_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2.H1 := ODStep_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2_H1.leaf
