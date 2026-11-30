import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

open Polynomial

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1.H1 := by
  intro x k r hr hv q hq
  obtain ⟨hrPrime, _, hk⟩ := Nat.mem_primeFactors.mp hr
  letI : Fact r.Prime := ⟨hrPrime⟩
  have root : (cyclotomic k (ZMod r)).IsRoot (x : ZMod r) := by
    rw [IsRoot.def, ← map_cyclotomic_int k (ZMod r), eval_map]
    convert (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hv)) using 1
    simp [← eval₂_hom]
  have cop := coprime_of_root_cyclotomic (Nat.pos_of_ne_zero hk) root
  have hx : (x : ZMod r) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff x r).mp (hrPrime.coprime_iff_not_dvd.mp cop.symm)
  obtain ⟨a, m, hm, decomp⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk r hrPrime.ne_one
  letI : NeZero (m : ZMod r) := NeZero.of_not_dvd (ZMod r) hm
  rw [decomp] at root
  have prim := isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp root
  have hmOrder : m ∣ r - 1 := prim.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one hx
  obtain ⟨hqPrime, hqDiv, _⟩ := Nat.mem_primeFactors.mp hq
  rw [decomp] at hqDiv
  rcases hqPrime.dvd_mul.mp hqDiv with h | h
  · exact Nat.le_of_dvd hrPrime.pos (hqPrime.dvd_of_dvd_pow h)
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hrPrime.one_lt) (h.trans hmOrder)).trans
      (Nat.sub_le _ _)
