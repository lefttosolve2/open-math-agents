import OMAReductions.R_Erdos413_erdos_413_parts_i_R1
import Mathlib

-- Step Erdos413.erdos_413.parts.i.R1.H1: hypothesis H1 of reduction Erdos413.erdos_413.parts.i.R1
-- Credit: @shenxicao
-- For m < n write d = n - m. If d <= log2 n the hypothesis gives omega(m) <= d. Otherwise
-- 2^omega(m) <= prod of the prime factors of m <= m, so omega(m) <= log2 m <= log2 n < d.
-- Either way m + omega(m) <= n, so every such n is a barrier, and they are arbitrarily large.

open ArithmeticFunction
open scoped omega

lemma OMA.omega_eq413 (n : ℕ) : ω n = n.primeFactors.card := by
  rw [cardDistinctFactors_apply, ← List.card_toFinset]; rfl

lemma OMA.card_le_log413 (m : ℕ) : m.primeFactors.card ≤ Nat.log 2 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  exact Nat.le_log_of_pow_le (by norm_num) (le_trans
    (Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le))
    (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)))

theorem OMA.solution : OMA.R_Erdos413_erdos_413_parts_i_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, hd⟩ := h (a + 1)
  refine ⟨n, ?_, by omega⟩
  intro m hm
  have key : m + ω m ≤ n := by
    rw [OMA.omega_eq413]
    by_cases hd' : n - m ≤ Nat.log 2 n
    · have := hd (n - m) (by omega) hd'
      rw [show n - (n - m) = m by omega] at this
      omega
    · have h1 := OMA.card_le_log413 m
      have h2 : Nat.log 2 m ≤ Nat.log 2 n := Nat.log_mono_right hm.le
      omega
  show (m : ℝ) + (ω m : ℝ) ≤ n
  exact_mod_cast key
