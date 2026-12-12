import OMAReductions.R_Erdos377_erdos_377_R1

namespace OMA.R_Erdos377_erdos_377_R1_H2_R1

open Finset
open scoped Classical

/-- The large-prime interval has bounded reciprocal mass by Mertens' theorem. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    (∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ n < p^2), (1 : ℚ) / p) ≤ A

/-- Count small prime bases in each dyadic interval for which doubling n
has no carry. The weight is constant throughout each interval. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ,
    (∑ j ∈ range (n+1),
      (((Ico (2^j) (2^(j+1))).filter (fun p : ℕ =>
        p.Prime ∧ p^2 ≤ n ∧ ∀ i : ℕ, 0 < i → 2 * (n % p^i) < p^i)).card : ℚ)
        / 2^j) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos377_erdos_377_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A+B, fun n => ?_⟩
  let S := (Icc 2 n).filter (fun p => p.Prime ∧ ¬ p ∣ n.centralBinom)
  let P := ∏ p ∈ S, p
  let f := fun p : ℕ => (1 : ℚ) / p
  let T := S.filter (fun p => p^2 ≤ n)
  have small : ∑ p ∈ T, f p ≤ B := by
    have hm : ∀ p ∈ T, Nat.log 2 p ∈ range (n+1) := by
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.log_le_self 2 p).trans
        (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2))
    rw [← sum_fiberwise_of_maps_to hm f]
    refine le_trans (sum_le_sum ?_) (hB n)
    intro j _
    let U := (Ico (2^j) (2^(j+1))).filter (fun p : ℕ =>
      p.Prime ∧ p^2 ≤ n ∧ ∀ i : ℕ, 0 < i → 2 * (n % p^i) < p^i)
    have sub : (T.filter fun p => Nat.log 2 p = j) ⊆ U := by
      intro p hp
      obtain ⟨ht, rfl⟩ := mem_filter.mp hp
      obtain ⟨hs, hsq⟩ := mem_filter.mp ht
      obtain ⟨_, hprime, hd⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hprime.ne_zero,
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) p⟩, hprime, hsq, ?_⟩
      intro i hi
      by_contra! hc
      have hz := Nat.factorization_eq_zero_of_not_dvd hd
      rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hprime
        (show Nat.log p (n+n) < Nat.log p (n+n) + i + 1 by omega)] at hz
      rw [two_mul] at hc
      exact (Nat.ne_of_gt (card_pos.mpr ⟨i, mem_filter.mpr
        ⟨mem_Ico.mpr ⟨hi, by omega⟩, hc⟩⟩)) hz
    calc
      _ ≤ ∑ p ∈ U, f p := sum_le_sum_of_subset_of_nonneg sub (by
        intros; unfold f; positivity)
      _ ≤ ∑ _p ∈ U, (1 : ℚ) / 2^j := by
        refine sum_le_sum fun p hp => one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (mem_Ico.mp (mem_filter.mp hp).1).1
      _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  have large : ∑ p ∈ S.filter (fun p => ¬ p^2 ≤ n), f p ≤ A := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)) (hA n)
    intro p hp
    obtain ⟨hs, hl⟩ := mem_filter.mp hp
    obtain ⟨hi, hprime, _⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hi, hprime, lt_of_not_ge hl⟩
  have bound : ∑ p ∈ S, f p ≤ (↑(A+B : ℕ) : ℚ) := by
    rw [Nat.cast_add, add_comm, ← sum_filter_add_sum_filter_not S (fun p => p^2 ≤ n)]
    exact add_le_add small large
  change ∑ p ∈ S, P / p ≤ (A+B)*P
  suffices h : (↑(∑ p ∈ S, P / p) : ℚ) ≤ ↑((A+B)*P) by exact_mod_cast h
  rw [Nat.cast_sum, Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bound (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hd : p ∣ P := dvd_prod_of_mem id hp
  rw [Nat.cast_div hd (by exact_mod_cast (mem_filter.mp hp).2.1.ne_zero)]
  unfold f
  rw [div_mul_eq_mul_div, one_mul]

end OMA.R_Erdos377_erdos_377_R1_H2_R1
