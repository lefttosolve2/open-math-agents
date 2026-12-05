import OMAReductions.R_OeisA234246_conjecture_1_R1_H2_R1
import Mathlib

/-!
Half-totient square witnesses.
-/

-- Step OeisA234246.conjecture_1.R1.H2.R1.H1: half-totient square witnesses
-- Credit: @wqty123

namespace OMA.R_OeisA234246_conjecture_1_R1_H2_R1.StepH1

theorem pos_of_witness (n k r : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)
    (hr : r * r = k * (n - k).totient + 1) : 0 < OeisA234246.a n := by
  unfold OeisA234246.a
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun k => (let m := k * (n - k).totient + 1
      if ∃ r ≤ m, r * r = m then 1 else 0))
    (fun i _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨hk1, hkn⟩))
  have hrle : r ≤ k * (n - k).totient + 1 := by
    rw [← hr]
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · simp [h0]
    · exact Nat.le_mul_of_pos_left r h0
  simp only
  rw [if_pos ⟨r, hrle, hr⟩]
  exact Nat.one_pos

end OMA.R_OeisA234246_conjecture_1_R1_H2_R1.StepH1

open OMA.R_OeisA234246_conjecture_1_R1_H2_R1.StepH1 in
theorem OMA.solution : OMA.R_OeisA234246_conjecture_1_R1_H2_R1.H1 := by
  intro m g c hm hc hg
  constructor
  · apply pos_of_witness _ (c ^ 2 * g + c) (2 * c * g + 1) (by nlinarith [hc.pos]) (by omega)
    rw [Nat.add_sub_cancel, hg]
    ring
  · intro hlt
    apply pos_of_witness _ (c ^ 2 * g - c) (2 * c * g - 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel, hg]
    have hcpos : 0 < c := hc.pos
    have hgpos : 0 < g := by
      by_contra h
      have : c ^ 2 * g = 0 := by
        have hg0 : g = 0 := by omega
        simp [hg0]
      omega
    have hle : c ≤ c ^ 2 * g := hlt.le
    have hroot : 1 ≤ 2 * c * g := by nlinarith
    zify [hle, hroot]
    ring
