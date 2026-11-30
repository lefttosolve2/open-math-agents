import OMAStatements.S_mo_260740
import Mathlib

/-!
For `p = (i, a)` the step gives first coordinate `(i + a) % n`, so the condition is
`n ∤ i + a` (the first coordinate `i ≥ 1` is nonzero). For fixed `i ∈ [1, n-1]` the `n`
consecutive values `a ∈ [2, n+1]` contain exactly one with `n ∣ i + a`, namely `n - i` or `n + 1`;
summing `n - 1` over the `n - 1` values of `i` gives `(n - 1)²`.
-/

open OMA.S_mo_260740 Finset

namespace PF6_260740

theorem one_bad (n i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    ((Icc 2 (n + 1)).filter fun a => (i + a) % n = 0) =
      {if i + 2 ≤ n then n - i else n + 1} := by
  ext a
  simp only [mem_filter, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨⟨ha1, ha2⟩, hd⟩
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hd
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h] at hc; omega
      · exact h
    have hc2 : c ≤ 2 := by
      by_contra h
      push Not at h
      have : n * 3 ≤ n * c := Nat.mul_le_mul_left n h
      omega
    interval_cases c
    · split_ifs with h <;> omega
    · split_ifs with h <;> omega
  · intro ha
    split_ifs at ha with h
    · subst ha
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show i + (n - i) = n by omega, Nat.mod_self]
    · subst ha
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show i + (n + 1) = n * 2 by omega, Nat.mul_mod_right]

theorem good (n i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    ((Icc 2 (n + 1)).filter fun a => (i + a) % n ≠ 0).card = n - 1 := by
  have h := card_filter_add_card_filter_not (s := Icc 2 (n + 1))
    (p := fun a => (i + a) % n = 0)
  rw [one_bad n i hi1 hi2, card_singleton, Nat.card_Icc] at h
  show #((Icc 2 (n + 1)).filter fun a => ¬ (i + a) % n = 0) = n - 1
  omega

end PF6_260740

open PF6_260740 in
theorem OMA.solution : type_of% @OMA.S_mo_260740.main := by
  intro n hn
  classical
  unfold countAtLeastTwo
  have hP : ∀ p : ℕ × ℕ, p ∈ Icc 1 (n - 1) ×ˢ Icc 2 (n + 1) →
      ((∀ k : ℕ, k < 2 → ((syzygy n p.1 p.2)^[k] p).1 ≠ 0) ↔ (p.1 + p.2) % n ≠ 0) := by
    intro p hp
    have h1 : 1 ≤ p.1 := (mem_Icc.1 (mem_product.1 hp).1).1
    constructor
    · intro h
      have := h 1 (by norm_num)
      simpa [syzygy] using this
    · intro h k hk
      interval_cases k
      · simp; omega
      · simpa [syzygy] using h
  rw [filter_congr hP, card_filter, sum_product]
  simp_rw [← card_filter]
  rw [sum_congr rfl (fun i hi => good n i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2), sum_const,
    Nat.card_Icc, smul_eq_mul]
  rw [show n - 1 + 1 - 1 = n - 1 by omega, sq]
