import OMAStatements.S_mo_297397
import Mathlib

-- Proof of mo-297397: swap the double sum over n * k <= N to sum over m = n * k <= N
-- and apply the Mobius inversion identity mu * zeta = 1.
-- Credit: @Oceanswave

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  have hswap :
      ∑ n ∈ Finset.Ioc 0 N, OMA.S_mo_297397.M (N / n) =
        ∑ m ∈ Finset.Ioc 0 N, ∑ k ∈ m.divisors, ArithmeticFunction.moebius k := by
    simp only [OMA.S_mo_297397.M]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x : Σ _ : ℕ, ℕ => ⟨x.1 * x.2, x.2⟩)
      (fun y : Σ _ : ℕ, ℕ => ⟨y.1 / y.2, y.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, k⟩ hx
      rw [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ioc] at hx
      rcases hx with ⟨⟨hn0, _hnN⟩, ⟨hk0, hkdiv⟩⟩
      rw [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors]
      have hmul_pos : 0 < n * k := Nat.mul_pos hn0 hk0
      have hmul_le : n * k ≤ N := by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hn0).mp hkdiv
      exact ⟨⟨hmul_pos, hmul_le⟩, dvd_mul_left k n, hmul_pos.ne'⟩
    · rintro ⟨m, k⟩ hy
      rw [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hy
      rcases hy with ⟨⟨hm0, hmN⟩, ⟨hkdvd, _hmne⟩⟩
      rw [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ioc]
      have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hkdvd hm0
      have hkle : k ≤ m := Nat.le_of_dvd hm0 hkdvd
      have hdiv0 : 0 < m / k := Nat.div_pos hkle hk0
      have hdiv_le : m / k ≤ N := le_trans (Nat.div_le_self m k) hmN
      have hk_le_div : k ≤ N / (m / k) :=
        (Nat.le_div_iff_mul_le hdiv0).mpr (by rw [Nat.mul_div_cancel' hkdvd]; exact hmN)
      exact ⟨⟨hdiv0, hdiv_le⟩, hk0, hk_le_div⟩
    · rintro ⟨n, k⟩ hx
      rw [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ioc] at hx
      dsimp only
      rw [Nat.mul_div_cancel n hx.2.1]
    · rintro ⟨m, k⟩ hy
      rw [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hy
      dsimp only
      rw [Nat.div_mul_cancel hy.2.1]
    · rintro ⟨n, k⟩ _
      rfl
  rw [hswap]
  have hdiv : ∀ m : ℕ, ∑ k ∈ m.divisors, ArithmeticFunction.moebius k = if m = 1 then 1 else 0 := by
    intro m
    calc ∑ k ∈ m.divisors, ArithmeticFunction.moebius k
        = (μ * ζ : ArithmeticFunction ℤ) m :=
          (ArithmeticFunction.coe_mul_zeta_apply).symm
      _ = (1 : ArithmeticFunction ℤ) m := by rw [ArithmeticFunction.moebius_mul_coe_zeta]
      _ = if m = 1 then 1 else 0 := ArithmeticFunction.one_apply
  calc ∑ m ∈ Finset.Ioc 0 N, ∑ k ∈ m.divisors, ArithmeticFunction.moebius k
      = ∑ m ∈ Finset.Ioc 0 N, (if m = 1 then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun m _ => hdiv m
    _ = 1 := by
        rw [Finset.sum_ite_eq' (Finset.Ioc 0 N) 1 (fun _ => (1 : ℤ)),
          if_pos (Finset.mem_Ioc.mpr ⟨Nat.zero_lt_one, hN⟩)]
