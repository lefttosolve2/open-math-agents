import OMAStatements.S_mo_169218
import Mathlib

open OMA.S_mo_169218 

theorem S4_E (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : (1 : ℚ) / a + 1 / b + 1 / c + 1 / d = 1) :
    b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d := by
  have h' : ((b * c * d + a * c * d + a * b * d + a * b * c : ℕ) : ℚ) = ((a * b * c * d : ℕ) : ℚ) := by
    have ha' : (a : ℚ) ≠ 0 := by positivity
    have hb' : (b : ℚ) ≠ 0 := by positivity
    have hc' : (c : ℚ) ≠ 0 := by positivity
    have hd' : (d : ℚ) ≠ 0 := by positivity
    push_cast; field_simp at h; linear_combination h
  exact_mod_cast h'

theorem S4_ab (a b c d : ℕ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (E : b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d) :
    2 ≤ a ∧ a ≤ 4 ∧ a * b ≤ b + 3 * a := by
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hd : 0 < d := by omega
  refine ⟨?_, ?_, ?_⟩
  · by_contra h1
    have : a = 1 := by omega
    subst this
    nlinarith [mul_pos hc hd, mul_pos hb hd]
  · have h1 : a * (c * d) ≤ b * (c * d) := Nat.mul_le_mul_right _ hab
    have h2 : a * (b * d) ≤ c * (b * d) := Nat.mul_le_mul_right _ (le_trans hab hbc)
    have h3 : a * (b * c) ≤ d * (b * c) := Nat.mul_le_mul_right _ (le_trans (le_trans hab hbc) hcd)
    have : a * (b * c * d) ≤ 4 * (b * c * d) := by nlinarith
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  · have g1 : a * b * d ≤ a * c * d := by
      have := Nat.mul_le_mul_left (a * d) hbc; nlinarith
    have g2 : a * b * c ≤ a * c * d := by
      have := Nat.mul_le_mul_left (a * c) (le_trans hbc hcd); nlinarith
    have : (c * d) * (a * b) ≤ (c * d) * (b + 3 * a) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by positivity)

theorem S4_cd (a b c d : ℕ) (ha2 : 2 ≤ a) (ha4 : a ≤ 4) (hab : a ≤ b) (hb6 : b ≤ 6) (hbc : b ≤ c) (hcd : c ≤ d)
    (E : b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d) :
    c ≤ 48 ∧ a * b * c ≤ b * c + a * c + 2 * a * b ∧ d ≤ a * b * c := by
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hd : 0 < d := by omega
  have g3 : a * b * c ≤ a * b * d := Nat.mul_le_mul_left (a * b) hcd
  have hcc : a * b * c ≤ b * c + a * c + 2 * a * b := by
    have : d * (a * b * c) ≤ d * (b * c + a * c + 2 * a * b) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hd
  have h1 : b * c + a * c + a * b < a * b * c := by
    by_contra h
    have h := Nat.le_of_not_lt h
    have := Nat.mul_le_mul_left d h
    nlinarith [mul_pos (mul_pos (by omega : 0 < a) hb) hc]
  refine ⟨?_, hcc, ?_⟩
  · by_cases h22 : a = 2 ∧ b = 2
    · obtain ⟨rfl, rfl⟩ := h22
      exfalso; nlinarith
    · have hab1 : a + b + 1 ≤ a * b := by
        rcases Nat.lt_or_ge 2 a with h | h
        · nlinarith
        · have : a = 2 := by omega
          subst this
          have : 3 ≤ b := by omega
          nlinarith
      have hm := Nat.mul_le_mul_left c hab1
      have h2ab : c ≤ 2 * (a * b) := by nlinarith
      have : a * b ≤ 4 * 6 := Nat.mul_le_mul ha4 hb6
      omega
  · by_contra h
    have h := Nat.lt_of_not_le h
    have := Nat.mul_le_mul_left d (show b * c + a * c + a * b + 1 ≤ a * b * c by omega)
    nlinarith

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 4000000 in
theorem S4_dec : ∀ a ≤ 4, ∀ b ≤ 6, ∀ c ≤ 48, 2 ≤ a → a ≤ b → b ≤ c →
    a * b * c ≤ b * c + a * c + 2 * a * b → ∀ d ≤ a * b * c, c ≤ d →
    b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d →
    (a, b, c, d) ∈ ({(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12),
        (2, 4, 5, 20), (2, 4, 6, 12), (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6), (3, 3, 4, 12),
        (3, 3, 6, 6), (3, 4, 4, 6), (4, 4, 4, 4)} : Finset (ℕ × ℕ × ℕ × ℕ)) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_169218.main := by
  constructor
  · have hS : S3 = ↑({(2, 3, 6), (2, 4, 4), (3, 3, 3)} : Finset (ℕ × ℕ × ℕ)) := by
      ext ⟨a, b, c⟩
      simp only [S3, Set.mem_setOf_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨ha, hab, hbc, h⟩
        have hb : 0 < b := by omega
        have hc : 0 < c := by omega
        have E : b * c + a * c + a * b = a * b * c := by
          have h' : ((b * c + a * c + a * b : ℕ) : ℚ) = ((a * b * c : ℕ) : ℚ) := by
            have ha' : (a : ℚ) ≠ 0 := by positivity
            have hb' : (b : ℚ) ≠ 0 := by positivity
            have hc' : (c : ℚ) ≠ 0 := by positivity
            push_cast; field_simp at h; linear_combination h
          exact_mod_cast h'
        have h1 : a * c ≤ b * c := Nat.mul_le_mul_right c hab
        have h2 : a * b ≤ c * b := Nat.mul_le_mul_right b (le_trans hab hbc)
        have ha3 : a ≤ 3 := by
          have : a * (b * c) ≤ 3 * (b * c) := by nlinarith
          exact Nat.le_of_mul_le_mul_right this (by positivity)
        have hb3 : a * b ≤ b + 2 * a := by
          have h3 : a * b ≤ a * c := Nat.mul_le_mul_left a hbc
          have : c * (a * b) ≤ c * (b + 2 * a) := by nlinarith
          exact Nat.le_of_mul_le_mul_left this hc
        interval_cases a
        · exfalso; nlinarith
        all_goals
          have hb6 : b ≤ 6 := by omega
          interval_cases b <;> omega
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
    rw [hS, Set.ncard_coe_finset]
    decide
  · have hS : S4 = ↑({(2, 3, 7, 42), (2, 3, 8, 24), (2, 3, 9, 18), (2, 3, 10, 15), (2, 3, 12, 12),
        (2, 4, 5, 20), (2, 4, 6, 12), (2, 4, 8, 8), (2, 5, 5, 10), (2, 6, 6, 6), (3, 3, 4, 12),
        (3, 3, 6, 6), (3, 4, 4, 6), (4, 4, 4, 4)} : Finset (ℕ × ℕ × ℕ × ℕ)) := by
      ext ⟨a, b, c, d⟩
      rw [Finset.mem_coe]
      constructor
      · intro hmem
        simp only [S4, Set.mem_setOf_eq] at hmem
        obtain ⟨ha, hab, hbc, hcd, h⟩ := hmem
        have E := S4_E a b c d ha (by omega) (by omega) (by omega) h
        obtain ⟨ha2, ha4, hbb⟩ := S4_ab a b c d ha hab hbc hcd E
        have hb6 : b ≤ 6 := by
          interval_cases a <;> omega
        obtain ⟨hc48, hcc, hdb⟩ := S4_cd a b c d ha2 ha4 hab hb6 hbc hcd E
        exact S4_dec a ha4 b hb6 c hc48 ha2 hab hbc hcc d hdb hcd E
      · intro hmem
        simp only [S4, Set.mem_setOf_eq]
        fin_cases hmem <;> norm_num
    rw [hS, Set.ncard_coe_finset]
    decide
