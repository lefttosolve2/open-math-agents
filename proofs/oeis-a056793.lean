import OMAStatements.S_oeis_a056793
import Mathlib.NumberTheory.Chebyshev

-- Credit: @tczyzycki

open Finset OMA.S_oeis_a056793

private theorem mem_lcm_divisors {m n : ℕ} (hn : 1 ≤ n) :
    m ∈ (lcmUpTo n).divisors ↔ 1 ≤ m ∧ maxPrimePower m ≤ n := by
  change m ∈ (Nat.lcmUpto n).divisors ↔ _
  have hl := Nat.lcmUpto_ne_zero n
  rw [Nat.mem_divisors, and_iff_left hl]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hl]
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  rw [and_iff_right hm1, ← Nat.factorization_le_iff_dvd hm hl,
    Finsupp.le_iff, Nat.support_factorization, maxPrimePower, max_le_iff,
    and_iff_right hn, Finset.sup_le_iff]
  refine forall₂_congr fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  rw [Nat.factorization_lcmUpto n hprime]
  exact ⟨fun h => (Nat.pow_le_pow_right hprime.pos h).trans (Nat.pow_log_le_self p (by omega)),
    Nat.le_log_of_pow_le hprime.one_lt⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a056793.main := by
  intro n hn
  unfold a056793
  rw [card_eq_sum_card_fiberwise (f := maxPrimePower) (t := Icc 1 n)]
  · apply sum_congr rfl
    intro k hk
    rw [a101207, ← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro m
    rw [mem_filter, mem_lcm_divisors hn]
    exact ⟨fun ⟨⟨hm, _⟩, h⟩ => ⟨hm, h⟩,
      fun ⟨hm, h⟩ => ⟨⟨hm, h.le.trans (mem_Icc.mp hk).2⟩, h⟩⟩
  · intro m hm
    exact mem_Icc.mpr ⟨le_max_left _ _, ((mem_lcm_divisors hn).mp hm).2⟩
