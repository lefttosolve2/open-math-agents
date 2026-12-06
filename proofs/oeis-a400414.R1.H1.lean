import OMAReductions.R_oeis_a400414_R1
import Mathlib

-- Step oeis-a400414.R1.H1
-- Credit: @faddat

namespace OMA.A400414Step

open OMA.S_oeis_a400414

lemma adv_odd (p q : ℕ) (ho : Odd (Nat.count Nat.Prime p + 1)) (hq : q.Prime) (hb : 2 * p < q)
    (hmin : ∀ r, r < q → 2 * p < r → ¬ r.Prime) : advance p = q := by
  unfold advance
  simp only [if_pos ho]
  apply le_antisymm
  · exact Nat.sInf_le (show q ∈ {r : ℕ | r.Prime ∧ _ < r} from ⟨hq, hb⟩)
  · apply le_csInf (show Set.Nonempty {r : ℕ | r.Prime ∧ _ < r} from ⟨q, hq, hb⟩)
    rintro r ⟨hr, hbr⟩
    by_contra h
    exact hmin r (not_le.mp h) hbr hr

lemma adv_even (p q : ℕ) (ho : ¬ Odd (Nat.count Nat.Prime p + 1)) (hq : q.Prime) (hb : p / 2 < q)
    (hmin : ∀ r, r < q → p / 2 < r → ¬ r.Prime) : advance p = q := by
  unfold advance
  simp only [if_neg ho]
  apply le_antisymm
  · exact Nat.sInf_le (show q ∈ {r : ℕ | r.Prime ∧ _ < r} from ⟨hq, hb⟩)
  · apply le_csInf (show Set.Nonempty {r : ℕ | r.Prime ∧ _ < r} from ⟨q, hq, hb⟩)
    rintro r ⟨hr, hbr⟩
    by_contra h
    exact hmin r (not_le.mp h) hbr hr

lemma a11 : advance 11 = 23 := adv_odd 11 23 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
lemma a23 : advance 23 = 47 := adv_odd 23 47 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
lemma a47 : advance 47 = 97 := adv_odd 47 97 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
lemma a97 : advance 97 = 197 := adv_odd 97 197 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
lemma a197 : advance 197 = 397 := adv_odd 197 397 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
lemma a397 : advance 397 = 199 := adv_even 397 199 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
lemma a199 : advance 199 = 101 := adv_even 199 101 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
lemma a101 : advance 101 = 53 := adv_even 101 53 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
lemma a53 : advance 53 = 29 := adv_even 53 29 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
lemma a29 : advance 29 = 17 := adv_even 29 17 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
lemma a17 : advance 17 = 37 := adv_odd 17 37 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
lemma a37 : advance 37 = 19 := adv_even 37 19 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)
lemma a19 : advance 19 = 11 := adv_even 19 11 (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)

lemma i0 : advance^[0] 11 = 11 := rfl
lemma i1 : advance^[1] 11 = 23 := by rw [Function.iterate_succ_apply', i0, a11]
lemma i2 : advance^[2] 11 = 47 := by rw [Function.iterate_succ_apply', i1, a23]
lemma i3 : advance^[3] 11 = 97 := by rw [Function.iterate_succ_apply', i2, a47]
lemma i4 : advance^[4] 11 = 197 := by rw [Function.iterate_succ_apply', i3, a97]
lemma i5 : advance^[5] 11 = 397 := by rw [Function.iterate_succ_apply', i4, a197]
lemma i6 : advance^[6] 11 = 199 := by rw [Function.iterate_succ_apply', i5, a397]
lemma i7 : advance^[7] 11 = 101 := by rw [Function.iterate_succ_apply', i6, a199]
lemma i8 : advance^[8] 11 = 53 := by rw [Function.iterate_succ_apply', i7, a101]
lemma i9 : advance^[9] 11 = 29 := by rw [Function.iterate_succ_apply', i8, a53]
lemma i10 : advance^[10] 11 = 17 := by rw [Function.iterate_succ_apply', i9, a29]
lemma i11 : advance^[11] 11 = 37 := by rw [Function.iterate_succ_apply', i10, a17]
lemma i12 : advance^[12] 11 = 19 := by rw [Function.iterate_succ_apply', i11, a37]
lemma i13 : advance^[13] 11 = 11 := by rw [Function.iterate_succ_apply', i12, a19]

def g (k : ℕ) : ℕ := [11, 23, 47, 97, 197, 397, 199, 101, 53, 29, 17, 37, 19].getD k 0

end OMA.A400414Step

open OMA.A400414Step in
theorem OMA.solution : OMA.R_oeis_a400414_R1.H1 := by
  unfold OMA.R_oeis_a400414_R1.H1
  refine ⟨i13, ?_⟩
  have h : (Finset.range 13).image (fun k => OMA.S_oeis_a400414.advance^[k] 11) =
      (Finset.range 13).image g := by
    apply Finset.image_congr
    intro k hk
    have hk' : k < 13 := Finset.mem_range.1 hk
    interval_cases k
    · exact i0
    · exact i1
    · exact i2
    · exact i3
    · exact i4
    · exact i5
    · exact i6
    · exact i7
    · exact i8
    · exact i9
    · exact i10
    · exact i11
    · exact i12
  rw [h]
  unfold OMA.S_oeis_a400414.cycle
  decide +kernel
