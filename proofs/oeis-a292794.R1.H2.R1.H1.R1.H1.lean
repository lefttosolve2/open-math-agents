import OMAReductions.R_oeis_a292794_R1_H2_R1_H1_R1

namespace OMA.P_a292794_top_half

open OMA.S_oeis_a292794
open scoped BigOperators

private theorem multiple_in_upper_half {n i : ℕ} (hi : 0 < i) (hin : i ≤ n) :
    ∃ j ∈ Finset.Ioc (n / 2) n, i ∣ j := by
  have hn : 0 < n := hi.trans_le hin
  by_cases h : n / 2 < i
  · exact ⟨i, Finset.mem_Ioc.mpr ⟨h,hin⟩, dvd_refl _⟩
  · refine ⟨i * (n / i), Finset.mem_Ioc.mpr ⟨?_, Nat.mul_div_le n i⟩,
      ⟨n / i,rfl⟩⟩
    have mod_lt := Nat.mod_lt n hi
    have add_div := Nat.mod_add_div n i
    omega

private theorem prod_fib_le_fib_sum (s : Finset ℕ) (hne : s.Nonempty) :
    (∏ i ∈ s, Nat.fib i) ≤ Nat.fib (∑ i ∈ s, i) := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    by_cases hs : s.Nonempty
    · exact (Nat.mul_le_mul_left _ (ih hs)).trans
        (OMA.R_oeis_a292794_R1_H2_R1.fib_mul_le _ _)
    · have h : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [h]

private theorem upper_half_lcm (n : ℕ) :
    fibLcm n ∣ (Finset.Ioc (n / 2) n).lcm Nat.fib := by
  apply Finset.lcm_dvd
  intro i hi
  obtain ⟨hi0,hin⟩ := Finset.mem_Icc.mp hi
  obtain ⟨j,hj,hij⟩ := multiple_in_upper_half (Nat.succ_le_iff.mp hi0) hin
  exact (Nat.fib_dvd i j hij).trans (Finset.dvd_lcm hj)

theorem bound : OMA.R_oeis_a292794_R1_H2_R1_H1_R1.H1 := by
  intro n k hn hk
  let s := Finset.Ioc (n / 2) n
  let m := ∑ i ∈ s, i
  change m < k at hk
  have hns : n ∈ s := Finset.mem_Ioc.mpr ⟨Nat.div_lt_self (by omega) (by decide),le_rfl⟩
  have hnm : n ≤ m := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hns
  have hn2 : 2 ≤ m := by omega
  have hk2 : 2 ≤ k := by omega
  have hstrict : m - 2 < k - 2 := by omega
  have hpos : 0 < ∏ i ∈ s, Nat.fib i := Finset.prod_pos fun i hi => by
    have hh := (Finset.mem_Ioc.mp hi).1
    exact Nat.fib_pos.mpr (by omega)
  have hdiv : fibLcm n ∣ ∏ i ∈ s, Nat.fib i :=
    (upper_half_lcm n).trans (Finset.lcm_dvd fun _ hi => Finset.dvd_prod_of_mem _ hi)
  have hmono : Nat.fib m < Nat.fib k := by
    simpa only [Nat.sub_add_cancel hn2, Nat.sub_add_cancel hk2] using
      (Nat.fib_add_two_strictMono hstrict)
  exact ((Nat.le_of_dvd hpos hdiv).trans
    (prod_fib_le_fib_sum s ⟨n,hns⟩)).trans_lt hmono

end OMA.P_a292794_top_half

theorem OMA.solution : OMA.R_oeis_a292794_R1_H2_R1_H1_R1.H1 :=
  OMA.P_a292794_top_half.bound

