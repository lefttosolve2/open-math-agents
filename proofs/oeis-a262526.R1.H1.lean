import OMAReductions.R_oeis_a262526_R1

namespace PalSmall

open OMA.S_oeis_a262526

def good (n : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧
    (t.1 < 10 ∨ t.1 = 11) ∧ (t.2.1 < 10 ∨ t.2.1 = 11) ∧ (t.2.2 < 10 ∨ t.2.2 = 11)

instance (n : ℕ) : DecidablePred (good n) := fun t => by
  unfold good; infer_instance

def s (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (good n)).card

theorem pal (m : ℕ) (h : m ≤ 12) : IsPal m ↔ (m < 10 ∨ m = 11) := by
  unfold IsPal
  interval_cases m <;> norm_num

theorem r_eq (n : ℕ) (hn : n ≤ 12) : r n = s n := by
  unfold r s
  congr 1
  apply Finset.filter_congr
  intro t ht
  simp only [Finset.mem_product, Finset.mem_range] at ht
  unfold good
  rw [pal t.1 (by omega), pal t.2.1 (by omega), pal t.2.2 (by omega)]

set_option maxRecDepth 20000 in
theorem table : ∀ a < 5, ∀ k < 13, 0 < a → a < k → s a < s k := by
  decide +kernel

end PalSmall

theorem OMA.solution : OMA.R_oeis_a262526_R1.H1 := by
  intro a ha h4 k hk h12
  have a0 : 0 < a := by
    have : ∀ x ∈ OMA.S_oeis_a262526.aData, 0 < x := by decide
    exact this a ha
  rw [PalSmall.r_eq a (by omega), PalSmall.r_eq k h12]
  exact PalSmall.table a (by omega) k (by omega) a0 hk
