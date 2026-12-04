import OMAStatements.S_mo_129276
import Mathlib

namespace OMA.P129276
theorem ico_sub (a b c : ℝ) (hab : a < b) : Set.Ico a b ⊆ Set.Icc 0 c ↔ 0 ≤ a ∧ b ≤ c := by
  constructor
  · intro h
    refine ⟨(h ⟨le_rfl, hab⟩).1, ?_⟩
    by_contra hbc
    push Not at hbc
    have hx := h (show max a ((c + b) / 2) ∈ Set.Ico a b from
      ⟨le_max_left _ _, max_lt hab (by linarith)⟩)
    have := hx.2
    have := le_max_right a ((c + b) / 2)
    linarith
  · rintro ⟨h0, h1⟩ x ⟨hx1, hx2⟩
    exact ⟨le_trans h0 hx1, le_trans hx2.le h1⟩
end OMA.P129276

theorem OMA.solution : type_of% @OMA.S_mo_129276.main := by
  intro n
  have hq : (0 : ℝ) < 2 ^ n := zpow_pos (by norm_num) n
  set s : ℝ := Real.pi * 2 ^ n with hs
  have hs0 : 0 ≤ s := by positivity
  have hfl : 0 ≤ ⌊s⌋ := Int.floor_nonneg.2 hs0
  have hM : {i : ℤ | (Set.Ico ((i : ℝ) / 2 ^ n) (((i : ℝ) + 1) / 2 ^ n) ∩
      Set.Icc 0 Real.pi).Nonempty} = ↑(Finset.Icc 0 ⌊s⌋) := by
    ext i
    simp only [Set.mem_setOf_eq, Finset.coe_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, hx3, hx4⟩
      constructor
      · have : (0 : ℝ) < ((i : ℝ) + 1) / 2 ^ n := lt_of_le_of_lt hx3 hx2
        rw [lt_div_iff₀ hq, zero_mul] at this
        have : (-1 : ℝ) < i := by linarith
        have : (-1 : ℤ) < i := by exact_mod_cast this
        omega
      · apply Int.le_floor.2
        have : (i : ℝ) / 2 ^ n ≤ Real.pi := le_trans hx1 hx4
        rw [div_le_iff₀ hq] at this
        rw [hs]; linarith
    · rintro ⟨h0, h1⟩
      have hi0 : (0 : ℝ) ≤ i := by exact_mod_cast h0
      have hi1 : (i : ℝ) ≤ s := Int.le_floor.1 h1
      refine ⟨(i : ℝ) / 2 ^ n, ⟨le_rfl, ?_⟩, ?_, ?_⟩
      · exact div_lt_div_of_pos_right (by linarith) hq
      · positivity
      · rw [div_le_iff₀ hq]; rw [hs] at hi1; linarith
  have hC : {i : ℤ | Set.Ico ((i : ℝ) / 2 ^ n) (((i : ℝ) + 1) / 2 ^ n) ⊆
      Set.Icc 0 Real.pi} = ↑(Finset.Icc 0 (⌊s⌋ - 1)) := by
    ext i
    simp only [Set.mem_setOf_eq, Finset.coe_Icc, Set.mem_Icc]
    rw [OMA.P129276.ico_sub _ _ _ (div_lt_div_of_pos_right (by linarith) hq)]
    constructor
    · rintro ⟨h0, h1⟩
      rw [le_div_iff₀ hq, zero_mul] at h0
      rw [div_le_iff₀ hq] at h1
      constructor
      · exact_mod_cast h0
      · have : (((i + 1 : ℤ)) : ℝ) ≤ s := by push_cast; rw [hs]; linarith
        have := Int.le_floor.2 this
        omega
    · rintro ⟨h0, h1⟩
      have hi0 : (0 : ℝ) ≤ i := by exact_mod_cast h0
      have h2 : i + 1 ≤ ⌊s⌋ := by omega
      have hi1 : ((i + 1 : ℤ) : ℝ) ≤ s := Int.le_floor.1 h2
      push_cast at hi1
      constructor
      · positivity
      · rw [div_le_iff₀ hq]; rw [hs] at hi1; linarith
  rw [hM, hC, Set.ncard_coe_finset, Set.ncard_coe_finset, Int.card_Icc, Int.card_Icc]
  omega
