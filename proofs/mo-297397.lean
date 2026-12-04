import OMAStatements.S_mo_297397
import Mathlib

-- Write the double sum over pairs (k, n) with k n <= N, regroup by the product m = k n;
-- the inner sum over divisor pairs of m is (mu * zeta) m = [m = 1].

open Finset ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  unfold OMA.S_mo_297397.M
  set P : Finset (ℕ × ℕ) := (Ioc 0 N ×ˢ Ioc 0 N).filter (fun p => p.1 * p.2 ≤ N) with hPdef
  have hP : ∑ n ∈ Ioc 0 N, ∑ k ∈ Ioc 0 (N / n), (moebius k : ℤ) = ∑ p ∈ P, (moebius p.1 : ℤ) := by
    rw [hPdef, sum_filter, sum_product_right]
    apply sum_congr rfl
    intro n hn
    rw [mem_Ioc] at hn
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [mem_Ioc, mem_filter]
    constructor
    · rintro ⟨hk0, hk⟩
      have h1 : k * n ≤ N := (Nat.le_div_iff_mul_le hn.1).mp hk
      exact ⟨⟨hk0, le_trans (Nat.le_mul_of_pos_right k hn.1) h1⟩, h1⟩
    · rintro ⟨⟨hk0, _⟩, h1⟩
      exact ⟨hk0, (Nat.le_div_iff_mul_le hn.1).mpr h1⟩
  have hmaps : ∀ p ∈ P, p.1 * p.2 ∈ Ioc 0 N := by
    intro p hp
    rw [hPdef, mem_filter, mem_product, mem_Ioc, mem_Ioc] at hp
    rw [mem_Ioc]
    exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
  have hQ := (sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2) hmaps
    (fun p => (moebius p.1 : ℤ))).symm
  have hR : ∀ m ∈ Ioc 0 N, P.filter (fun p => p.1 * p.2 = m) = m.divisorsAntidiagonal := by
    intro m hm
    rw [mem_Ioc] at hm
    ext p
    rw [mem_filter, hPdef, mem_filter, mem_product, mem_Ioc, mem_Ioc, Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨_, heq⟩
      exact ⟨heq, by omega⟩
    · rintro ⟨heq, hm0⟩
      have h1 : 0 < p.1 := Nat.pos_of_ne_zero (fun h => hm0 (by rw [← heq, h, zero_mul]))
      have h2 : 0 < p.2 := Nat.pos_of_ne_zero (fun h => hm0 (by rw [← heq, h, mul_zero]))
      have h3 : p.1 ≤ m := heq ▸ Nat.le_mul_of_pos_right p.1 h2
      have h4 : p.2 ≤ m := heq ▸ Nat.le_mul_of_pos_left p.2 h1
      exact ⟨⟨⟨⟨h1, by omega⟩, ⟨h2, by omega⟩⟩, by omega⟩, heq⟩
  have hS : ∀ m ∈ Ioc 0 N, ∑ p ∈ m.divisorsAntidiagonal, (moebius p.1 : ℤ)
      = if m = 1 then 1 else 0 := by
    intro m _
    have h1 : ((moebius * (zeta : ArithmeticFunction ℤ)) : ArithmeticFunction ℤ) m
        = ∑ p ∈ m.divisorsAntidiagonal, (moebius p.1 : ℤ) := by
      rw [mul_apply]
      apply sum_congr rfl
      intro p hp
      have hp2 : p.2 ≠ 0 := by
        intro h
        have := Nat.mem_divisorsAntidiagonal.mp hp
        exact this.2 (by rw [← this.1, h, mul_zero])
      simp [natCoe_apply, zeta_apply, hp2]
    rw [← h1, moebius_mul_coe_zeta, one_apply]
  rw [hP, hQ, sum_congr rfl (fun m hm => by rw [hR m hm, hS m hm])]
  rw [sum_ite_eq']
  simp [hN]
