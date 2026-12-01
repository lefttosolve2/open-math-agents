import OMAStatements.S_mo_260740
import Mathlib

open OMA.S_mo_260740

theorem OMA.solution : type_of% @OMA.S_mo_260740.main := by
  intro n hn
  classical
  unfold countAtLeastTwo
  have hcongr : ∀ p ∈ Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 2 (n + 1),
      (∀ k : ℕ, k < 2 → ((syzygy n p.1 p.2)^[k] p).1 ≠ 0) ↔ (p.1 + p.2) % n ≠ 0 := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    constructor
    · intro h
      have := h 1 (by norm_num)
      simpa [syzygy] using this
    · intro h k hk
      interval_cases k
      · simp only [Function.iterate_zero, id]; omega
      · simpa [syzygy] using h
  rw [Finset.filter_congr hcongr, Finset.card_filter, Finset.sum_product]
  have inner : ∀ i ∈ Finset.Icc 1 (n - 1),
      (∑ a ∈ Finset.Icc 2 (n + 1), if (i + a) % n ≠ 0 then 1 else 0) = n - 1 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [← Finset.card_filter]
    set a0 := if 2 ≤ n - i then n - i else 2 * n - i
    have hzero : (Finset.Icc 2 (n + 1)).filter (fun a => (i + a) % n = 0) = {a0} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨ha1, ha2⟩, hmod⟩
        obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hc1 : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with h | h
          · rw [h, mul_zero] at hc; omega
          · exact h
        have hc2 : c ≤ 2 := by
          by_contra h
          have : n * 3 ≤ n * c := Nat.mul_le_mul_left n (by omega)
          omega
        interval_cases c
        · simp only [a0]; split_ifs <;> omega
        · simp only [a0]; split_ifs <;> omega
      · intro ha
        simp only [a0] at ha
        split_ifs at ha with h
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [ha, show i + (n - i) = n by omega, Nat.mod_self]
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [ha, show i + (2 * n - i) = n * 2 by omega, Nat.mul_mod_right]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.Icc 2 (n + 1)) (fun a => (i + a) % n = 0)
    rw [hzero, Finset.card_singleton, Nat.card_Icc] at hsplit
    simp only [ne_eq] at hsplit ⊢
    omega
  rw [Finset.sum_congr rfl inner, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  rw [sq]
  congr 1
