import OMAStatements.S_mo_396643
import Mathlib.Tactic

-- Problem: the gcd similarities of MathOverflow 396643
-- Credit: @yhay81
-- With g = gcd a b ≤ min a b: 2g ≤ a + b and g² ≤ ab, with equality only when g = a = b;
-- gcd (a c) (b c) = gcd a b * c gives the scaling invariance.

namespace OMA.P396643

open OMA.S_mo_396643

theorem gle (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (Nat.gcd a b : ℝ) ≤ a ∧ (Nat.gcd a b : ℝ) ≤ b ∧ 0 < (Nat.gcd a b : ℝ) := by
  refine ⟨by exact_mod_cast Nat.gcd_le_left b ha, by exact_mod_cast Nat.gcd_le_right (m := a) hb, ?_⟩
  exact_mod_cast Nat.gcd_pos_of_pos_left b ha

theorem k1_diag (a : ℕ) (ha : 0 < a) : k1 a a = 1 := by
  have : (a : ℝ) ≠ 0 := by positivity
  simp only [k1, Nat.gcd_self]
  field_simp
  ring

theorem k2_diag (a : ℕ) (ha : 0 < a) : k2 a a = 1 := by
  have : (a : ℝ) ≠ 0 := by positivity
  simp only [k2, Nat.gcd_self]
  field_simp

theorem eq_of_gcd (a b : ℕ) (h1 : (Nat.gcd a b : ℝ) = a) (h2 : (Nat.gcd a b : ℝ) = b) :
    a = b := by
  exact_mod_cast h1.symm.trans h2

theorem sim1 : ScaleSimilarity k1 := by
  refine ⟨?_, ?_, ?_, ?_, k1_diag, ?_⟩
  · intro a b ha hb; unfold k1; positivity
  · intro a b _ _; unfold k1; rw [Nat.gcd_comm, add_comm]
  · intro a b ha hb
    obtain ⟨g1, g2, g0⟩ := gle a b ha hb
    rw [k1_diag a ha]; unfold k1
    rw [div_le_one (by positivity)]; linarith
  · intro a b ha hb
    obtain ⟨g1, g2, g0⟩ := gle a b ha hb
    rw [k1_diag a ha]
    constructor
    · intro h; unfold k1 at h
      rw [div_eq_one_iff_eq (by positivity)] at h
      exact eq_of_gcd a b (by linarith) (by linarith)
    · rintro rfl; exact k1_diag a ha
  · intro a b c ha hb hc
    unfold k1
    rw [Nat.gcd_mul_right]
    have : (c : ℝ) ≠ 0 := by positivity
    have : (a : ℝ) + b ≠ 0 := by positivity
    push_cast
    field_simp

theorem sim2 : ScaleSimilarity k2 := by
  refine ⟨?_, ?_, ?_, ?_, k2_diag, ?_⟩
  · intro a b ha hb; unfold k2; positivity
  · intro a b _ _; unfold k2; rw [Nat.gcd_comm, mul_comm]
  · intro a b ha hb
    obtain ⟨g1, g2, g0⟩ := gle a b ha hb
    rw [k2_diag a ha]; unfold k2
    rw [div_le_one (by positivity)]
    nlinarith
  · intro a b ha hb
    obtain ⟨g1, g2, g0⟩ := gle a b ha hb
    rw [k2_diag a ha]
    constructor
    · intro h; unfold k2 at h
      rw [div_eq_one_iff_eq (by positivity)] at h
      have hA : (Nat.gcd a b : ℝ) = a := by
        by_contra hne
        have hlt : (Nat.gcd a b : ℝ) < a := lt_of_le_of_ne g1 hne
        nlinarith
      have hB : (Nat.gcd a b : ℝ) = b := by
        by_contra hne
        have hlt : (Nat.gcd a b : ℝ) < b := lt_of_le_of_ne g2 hne
        nlinarith
      exact eq_of_gcd a b hA hB
    · rintro rfl; exact k2_diag a ha
  · intro a b c ha hb hc
    unfold k2
    rw [Nat.gcd_mul_right]
    have : (c : ℝ) ≠ 0 := by positivity
    have : (a : ℝ) ≠ 0 := by positivity
    have : (b : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

end OMA.P396643

open OMA.P396643 in
theorem OMA.solution : type_of% @OMA.S_mo_396643.main := ⟨sim1, sim2⟩
