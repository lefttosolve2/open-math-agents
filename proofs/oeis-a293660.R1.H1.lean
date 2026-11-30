import OMAReductions.R_oeis_a293660_R1

-- Step oeis-a293660.R1.H1: 13143449029 is a base-7 circular prime whose digits are not all equal.
-- Its 12 base-7 digits are pinned with `Nat.digits_ofDigits`; each of the 12 rotations is evaluated and
-- proved prime by `norm_num`.

namespace OMA_a293660_H1

/-- The base-7 digits of 13143449029, least significant first. -/
def L : List ℕ := [4, 4, 2, 1, 2, 3, 4, 6, 4, 3, 4, 6]

lemma hL : Nat.digits 7 13143449029 = L := by
  have h : (13143449029 : ℕ) = Nat.ofDigits 7 L := by decide +kernel
  rw [h]
  exact Nat.digits_ofDigits 7 (by norm_num) L (by decide) (by decide)

set_option maxRecDepth 1000000 in
lemma r0 : (Nat.ofDigits 7 (L.rotate 0)).Prime := by
  rw [show Nat.ofDigits 7 (L.rotate 0) = 13143449029 by decide +kernel]
  norm_num

set_option maxRecDepth 1000000 in
lemma r1 : (Nat.ofDigits 7 (L.rotate 1)).Prime := by
  rw [show Nat.ofDigits 7 (L.rotate 1) = 9786942547 by decide +kernel]
  norm_num

set_option maxRecDepth 1000000 in
lemma r2 : (Nat.ofDigits 7 (L.rotate 2)).Prime := by
  rw [show Nat.ofDigits 7 (L.rotate 2) = 9307441621 by decide +kernel]
  norm_num

set_option maxRecDepth 1000000 in
lemma r3 : (Nat.ofDigits 7 (L.rotate 3)).Prime := by
  rw [show Nat.ofDigits 7 (L.rotate 3) = 5284288003 by decide +kernel]
  norm_num

set_option maxRecDepth 1000000 in
lemma r4 : (Nat.ofDigits 7 (L.rotate 4)).Prime := by
  rw [show Nat.ofDigits 7 (L.rotate 4) = 2732225029 by decide +kernel]
  norm_num

set_option maxRecDepth 1000000 in
lemma r5 : (Nat.ofDigits 7 (L.rotate 5)).Prime := by
  rw [show Nat.ofDigits 7 (L.rotate 5) = 4344971347 by decide +kernel]
  norm_num

set_option maxRecDepth 1000000 in
lemma r6 : (Nat.ofDigits 7 (L.rotate 6)).Prime := by
  rw [show Nat.ofDigits 7 (L.rotate 6) = 6552690421 by decide +kernel]
  norm_num

set_option maxRecDepth 1000000 in
lemma r7 : (Nat.ofDigits 7 (L.rotate 7)).Prime := by
  rw [show Nat.ofDigits 7 (L.rotate 7) = 8845405603 by decide +kernel]
  norm_num

set_option maxRecDepth 1000000 in
lemma r8 : (Nat.ofDigits 7 (L.rotate 8)).Prime := by
  rw [show Nat.ofDigits 7 (L.rotate 8) = 13127589829 by decide +kernel]
  norm_num

set_option maxRecDepth 1000000 in
lemma r9 : (Nat.ofDigits 7 (L.rotate 9)).Prime := by
  rw [show Nat.ofDigits 7 (L.rotate 9) = 9784676947 by decide +kernel]
  norm_num

set_option maxRecDepth 1000000 in
lemma r10 : (Nat.ofDigits 7 (L.rotate 10)).Prime := by
  rw [show Nat.ofDigits 7 (L.rotate 10) = 7329791221 by decide +kernel]
  norm_num

set_option maxRecDepth 1000000 in
lemma r11 : (Nat.ofDigits 7 (L.rotate 11)).Prime := by
  rw [show Nat.ofDigits 7 (L.rotate 11) = 8956420003 by decide +kernel]
  norm_num

lemma L_len : L.length = 12 := by decide

end OMA_a293660_H1

open OMA_a293660_H1 in
theorem OMA.solution : OMA.R_oeis_a293660_R1.H1 := by
  simp only [OMA.R_oeis_a293660_R1.H1, Set.mem_ofPred_eq, OMA.S_oeis_a293660.IsCircularPrime,
    OMA.S_oeis_a293660.HasEqualDigits]
  refine ⟨fun k => ?_, ?_⟩
  · rw [hL, ← List.rotate_mod, L_len]
    have hk : k % 12 < 12 := Nat.mod_lt _ (by norm_num)
    generalize k % 12 = j at hk ⊢
    interval_cases j
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
    · exact r7
    · exact r8
    · exact r9
    · exact r10
    · exact r11
  · rw [hL]
    decide
