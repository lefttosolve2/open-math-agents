import OMAStatements.S_mo_297397
import Mathlib

theorem OMA.aux_divsum (m : ℕ) (hm : 2 ≤ m) :
    ∑ n ∈ Finset.Ioc 0 m,
      (if n ∣ m then (ArithmeticFunction.moebius (m / n) : ℤ) else 0) = 0 := by
  rw [← Finset.sum_filter]
  have h1 : (Finset.Ioc 0 m).filter (fun n => n ∣ m) = m.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hd⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), Nat.le_of_dvd (by omega) hd⟩, hd⟩
  rw [h1, Nat.sum_div_divisors m (fun d => (ArithmeticFunction.moebius d : ℤ))]
  have h2 := congrArg (fun f : ArithmeticFunction ℤ => f m)
    ArithmeticFunction.coe_zeta_mul_moebius
  simp only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h2
  rw [h2, if_neg (by omega)]

theorem OMA.aux_M_succ (x : ℕ) :
    OMA.S_mo_297397.M (x + 1)
      = OMA.S_mo_297397.M x + ArithmeticFunction.moebius (x + 1) := by
  unfold OMA.S_mo_297397.M
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le x)]

theorem OMA.aux_T (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 (N + 1), OMA.S_mo_297397.M ((N + 1) / n)
      = ∑ n ∈ Finset.Ioc 0 N, OMA.S_mo_297397.M (N / n)
        + ∑ n ∈ Finset.Ioc 0 (N + 1),
            (if n ∣ (N + 1) then (ArithmeticFunction.moebius ((N + 1) / n) : ℤ) else 0) := by
  have h0 : ∑ n ∈ Finset.Ioc 0 N, OMA.S_mo_297397.M (N / n)
      = ∑ n ∈ Finset.Ioc 0 (N + 1), OMA.S_mo_297397.M (N / n) := by
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_eq_of_lt (Nat.lt_succ_self N)]
    simp [OMA.S_mo_297397.M]
  rw [h0, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [Nat.succ_div]
  split_ifs with h
  · rw [OMA.aux_M_succ]
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Nat.Ioc_succ_singleton, Finset.sum_singleton, Nat.div_self Nat.one_pos]
    unfold OMA.S_mo_297397.M
    rw [Nat.Ioc_succ_singleton, Finset.sum_singleton]
    simp
  | succ N hN ih =>
    rw [OMA.aux_T, ih, OMA.aux_divsum (N + 1) (by omega)]
    rfl
