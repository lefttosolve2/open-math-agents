import OMAStatements.S_mo_358880
import Mathlib

/-! Disproof. Take `a = 1`, `k = 2`, `b = 0`. A prime dividing `1 · 2^i + 0 = 2^i` must be `2`, so
`hitCount 1 2 0 x ≤ 1` for all `x`. A positive relative density `c` would then give
`c · primeCount x ≤ 1` for all large `x`; but `primeCount x ≥ M` once `x ≥ nth Prime M`, and
`M > 1/c` gives a contradiction. -/

open OMA.S_mo_358880 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358880.main) := by
  intro h
  obtain ⟨c, hc, hev⟩ := h 1 2 0 le_rfl le_rfl
  have key : ∀ p, HitPrime 1 2 0 p → p = 2 := by
    rintro p ⟨hp, i, -, hd⟩
    simp only [Nat.cast_one, one_mul, add_zero, Nat.cast_ofNat] at hd
    have hd' : p ∣ 2 ^ i := by exact_mod_cast hd
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd')
  have hhit : ∀ x, hitCount 1 2 0 x ≤ 1 := by
    intro x
    unfold hitCount
    apply Finset.card_le_one.mpr
    intro p hp q hq
    simp only [Finset.mem_filter] at hp hq
    rw [key p hp.2, key q hq.2]
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / c)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have h1 := hN (max N (Nat.nth Nat.Prime M)) (le_max_left _ _)
  have h2 : M ≤ primeCount (max N (Nat.nth Nat.Prime M)) := by
    unfold primeCount
    rw [← Nat.count_eq_card_filter_range]
    calc M = Nat.count Nat.Prime (Nat.nth Nat.Prime M) :=
          (Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime M).symm
      _ ≤ Nat.count Nat.Prime (max N (Nat.nth Nat.Prime M) + 1) :=
          Nat.count_monotone _ ((le_max_right _ _).trans (Nat.le_succ _))
  have h3 := hhit (max N (Nat.nth Nat.Prime M))
  have h4 : c * (M : ℝ) ≤ 1 := by
    calc c * (M : ℝ) ≤ c * (primeCount (max N (Nat.nth Nat.Prime M)) : ℝ) := by
          gcongr
      _ ≤ (hitCount 1 2 0 (max N (Nat.nth Nat.Prime M)) : ℝ) := h1
      _ ≤ 1 := by exact_mod_cast h3
  rw [div_lt_iff₀ hc] at hM
  linarith
