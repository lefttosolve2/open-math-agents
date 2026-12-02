import OMAStatements.S_mo_297397
import Mathlib

namespace MO297397

open OMA.S_mo_297397

theorem M_zero : M 0 = 0 := by
  unfold M
  simp

theorem M_succ (m : ℕ) : M (m + 1) = M m + ArithmeticFunction.moebius (m + 1) := by
  unfold M
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le m)]

theorem M_one : M 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, M_succ, M_zero]
  simp

theorem M_div (N n : ℕ) :
    M ((N + 1) / n) = M (N / n) + if n ∣ N + 1 then ArithmeticFunction.moebius ((N + 1) / n) else 0 := by
  rw [Nat.succ_div]
  by_cases h : n ∣ N + 1
  · rw [if_pos h, if_pos h, M_succ]
  · rw [if_neg h, if_neg h, add_zero, add_zero]

theorem sum_mu (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioc 0 (N + 1), (if n ∣ N + 1 then ArithmeticFunction.moebius ((N + 1) / n) else 0) = 0 := by
  have h1 : ∑ n ∈ Finset.Ioc 0 (N + 1),
      (if n ∣ N + 1 then ArithmeticFunction.moebius ((N + 1) / n) else 0)
      = ∑ n ∈ (N + 1).divisors, ArithmeticFunction.moebius ((N + 1) / n) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h2⟩
      exact ⟨h2, by omega⟩
    · rintro ⟨h2, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h2 (by omega), Nat.le_of_dvd (by omega) h2⟩, h2⟩
  rw [h1, Nat.sum_div_divisors (N + 1) (fun d => ArithmeticFunction.moebius d),
    ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply_ne (by omega)]

end MO297397

theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [show Finset.Ioc 0 1 = {1} from by decide, Finset.sum_singleton, Nat.div_self one_pos,
      MO297397.M_one]
  | succ N hN ih =>
    have h1 : ∑ n ∈ Finset.Ioc 0 (N + 1), OMA.S_mo_297397.M ((N + 1) / n)
        = ∑ n ∈ Finset.Ioc 0 (N + 1), OMA.S_mo_297397.M (N / n)
          + ∑ n ∈ Finset.Ioc 0 (N + 1),
            (if n ∣ N + 1 then ArithmeticFunction.moebius ((N + 1) / n) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun n _ => MO297397.M_div N n)
    rw [h1, MO297397.sum_mu N hN, add_zero, Finset.sum_Ioc_succ_top (Nat.zero_le N), ih,
      Nat.div_eq_of_lt (Nat.lt_succ_self N), MO297397.M_zero, add_zero]
