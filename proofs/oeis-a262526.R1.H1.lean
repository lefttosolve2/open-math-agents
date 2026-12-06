import OMAReductions.R_oeis_a262526_R1

-- Step oeis-a262526.R1.H1: hypothesis H1 of reduction oeis-a262526.R1
-- Credit: @58trgrgy2s-oss
-- Only a <= 4 in aData matter; r(1..12) computed in the kernel after replacing the palindrome test by its explicit form below 13.

open OMA.S_oeis_a262526

namespace OMA.P_oeis_a262526_R1_H1
open OMA.S_oeis_a262526

theorem pal_iff (m : ℕ) (hm : m ≤ 12) : IsPal m ↔ (m < 10 ∨ m = 11) := by
  interval_cases m <;> first | decide | decide +kernel

/--  with the palindrome test replaced by its explicit form below 13. -/
def r' (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧
      (t.1 < 10 ∨ t.1 = 11) ∧ (t.2.1 < 10 ∨ t.2.1 = 11) ∧ (t.2.2 < 10 ∨ t.2.2 = 11)).card

theorem r_eq (n : ℕ) (hn : n ≤ 12) : r n = r' n := by
  unfold r r'
  congr 1
  apply Finset.filter_congr
  intro t ht
  simp only [Finset.mem_product, Finset.mem_range] at ht
  rw [pal_iff t.1 (by omega), pal_iff t.2.1 (by omega), pal_iff t.2.2 (by omega)]

theorem vals' :
    r' 1 = 1 ∧ r' 2 = 2 ∧ r' 3 = 3 ∧ r' 4 = 4 ∧ r' 5 = 5 ∧ r' 6 = 7 ∧ r' 7 = 8 ∧ r' 8 = 10 ∧
    r' 9 = 12 ∧ r' 10 = 13 ∧ r' 11 = 15 ∧ r' 12 = 16 := by
  decide +kernel

theorem vals :
    r 1 = 1 ∧ r 2 = 2 ∧ r 3 = 3 ∧ r 4 = 4 ∧ r 5 = 5 ∧ r 6 = 7 ∧ r 7 = 8 ∧ r 8 = 10 ∧
    r 9 = 12 ∧ r 10 = 13 ∧ r 11 = 15 ∧ r 12 = 16 := by
  simp only [r_eq _ (by norm_num : (1:ℕ) ≤ 12), r_eq _ (by norm_num : (2:ℕ) ≤ 12),
    r_eq _ (by norm_num : (3:ℕ) ≤ 12), r_eq _ (by norm_num : (4:ℕ) ≤ 12),
    r_eq _ (by norm_num : (5:ℕ) ≤ 12), r_eq _ (by norm_num : (6:ℕ) ≤ 12),
    r_eq _ (by norm_num : (7:ℕ) ≤ 12), r_eq _ (by norm_num : (8:ℕ) ≤ 12),
    r_eq _ (by norm_num : (9:ℕ) ≤ 12), r_eq _ (by norm_num : (10:ℕ) ≤ 12),
    r_eq _ (by norm_num : (11:ℕ) ≤ 12), r_eq _ (by norm_num : (12:ℕ) ≤ 12)]
  exact vals'

end OMA.P_oeis_a262526_R1_H1

open OMA.S_oeis_a262526 in
theorem OMA.solution : OMA.R_oeis_a262526_R1.H1 := by
  intro a ha ha4 k hak hk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := OMA.P_oeis_a262526_R1_H1.vals
  have ha' : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
    simp only [aData, List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  interval_cases k <;> rcases ha' with rfl | rfl | rfl | rfl <;> simp_all
