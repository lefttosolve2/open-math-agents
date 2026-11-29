import OMAReductions.R_oeis_a096021_R1
import Mathlib

/-!
Each listed value `m` is not divisible by 4 and has the stated number of representations.
The count `r m` is rewritten as a triple sum and evaluated by a verified two-pointer search
(for each smallest part, the middle part moves up while the largest part moves down); the
kernel then evaluates the search for every listed value.
-/

namespace ThreeSq

private def f (R d y z : ℕ) : ℕ := if y + d ≤ z ∧ y ^ 2 + z ^ 2 = R then 1 else 0

private def go (R d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, y, zc =>
    if y + d < zc then
      if R < y ^ 2 + (zc - 1) ^ 2 then go R d fuel y (zc - 1)
      else if y ^ 2 + (zc - 1) ^ 2 = R then 1 + go R d fuel (y + 1) (zc - 1)
      else go R d fuel (y + 1) zc
    else 0

private theorem f_zero_of (R d y z : ℕ) (h : ¬ (y + d ≤ z ∧ y ^ 2 + z ^ 2 = R)) :
    f R d y z = 0 := if_neg h

private theorem go_spec (R d lo U : ℕ) : ∀ fuel y zc, lo ≤ y → zc ≤ U → zc ≤ y + fuel →
    go R d fuel y zc = ∑ y' ∈ Finset.Ico y U, ∑ z' ∈ Finset.Ico lo zc, f R d y' z' := by
  intro fuel
  induction fuel with
  | zero =>
    intro y zc hy hU hf
    rw [go]
    symm
    apply Finset.sum_eq_zero; intro y' hy'
    apply Finset.sum_eq_zero; intro z' hz'
    rw [Finset.mem_Ico] at hy' hz'
    exact f_zero_of _ _ _ _ (by omega)
  | succ fuel ih =>
    intro y zc hy hU hf
    rw [go]
    split_ifs with h1 h2 h3
    · obtain ⟨z, rfl⟩ : ∃ z, zc = z + 1 := ⟨zc - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h2 ⊢
      rw [ih y z hy (by omega) (by omega)]
      apply Finset.sum_congr rfl; intro y' hy'
      rw [Finset.mem_Ico] at hy'
      rw [Finset.sum_Ico_succ_top (by omega), f_zero_of, add_zero]
      rintro ⟨_, h⟩
      have := Nat.pow_le_pow_left hy'.1 2
      omega
    · obtain ⟨z, rfl⟩ : ∃ z, zc = z + 1 := ⟨zc - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h2 h3 ⊢
      rw [ih (y + 1) z (by omega) (by omega) (by omega)]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : y < U)]
      have e1 : ∑ z' ∈ Finset.Ico lo (z + 1), f R d y z' = 1 := by
        rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_zero, zero_add]
        · exact if_pos ⟨by omega, h3⟩
        · intro z' hz'
          rw [Finset.mem_Ico] at hz'
          apply f_zero_of
          rintro ⟨_, h⟩
          have := Nat.pow_lt_pow_left hz'.2 (two_ne_zero)
          omega
      rw [e1]
      congr 1
      apply Finset.sum_congr rfl; intro y' hy'
      rw [Finset.mem_Ico] at hy'
      rw [Finset.sum_Ico_succ_top (by omega), f_zero_of, add_zero]
      rintro ⟨_, h⟩
      have := Nat.pow_lt_pow_left (show y < y' by omega) two_ne_zero
      omega
    · rw [ih (y + 1) zc (by omega) hU (by omega)]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : y < U)]
      have e0 : ∑ z' ∈ Finset.Ico lo zc, f R d y z' = 0 := by
        apply Finset.sum_eq_zero
        intro z' hz'
        rw [Finset.mem_Ico] at hz'
        apply f_zero_of
        rintro ⟨_, h⟩
        have := Nat.pow_le_pow_left (show z' ≤ zc - 1 by omega) 2
        omega
      rw [e0, zero_add]
    · symm
      apply Finset.sum_eq_zero; intro y' hy'
      apply Finset.sum_eq_zero; intro z' hz'
      rw [Finset.mem_Ico] at hy' hz'
      exact f_zero_of _ _ _ _ (by omega)

private def outer (m d B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => (if x ^ 2 ≤ m then go (m - x ^ 2) d B (x + d) B else 0) + outer m d B k (x + 1)

private theorem outer_spec (m d B : ℕ) : ∀ k x, outer m d B k x =
    ∑ x' ∈ Finset.Ico x (x + k), (if x' ^ 2 ≤ m then go (m - x' ^ 2) d B (x' + d) B else 0) := by
  intro k
  induction k with
  | zero => intro x; simp [outer]
  | succ k ih =>
    intro x
    rw [outer, ih (x + 1), Finset.sum_eq_sum_Ico_succ_bot (by omega : x < x + (k + 1))]
    rw [show x + 1 + k = x + (k + 1) by omega]

private theorem count_eq (m d lo B X : ℕ) (hB : m < B ^ 2) (hBm : B ≤ m + 1)
    (hX : m < 3 * X ^ 2) (hXB : X ≤ B) (hlo : lo ≤ X) :
    ((Finset.Ico lo (m + 1) ×ˢ Finset.Ico lo (m + 1) ×ˢ Finset.Ico lo (m + 1)).filter
      (fun t => t.1 + d ≤ t.2.1 ∧ t.2.1 + d ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m)).card
    = outer m d B (X - lo) lo := by
  rw [Finset.card_filter, Finset.sum_product, outer_spec, show lo + (X - lo) = X by omega]
  simp only [Finset.sum_product]
  rw [← Finset.sum_subset (Finset.Ico_subset_Ico le_rfl (by omega : X ≤ m + 1))]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_Ico] at hx
    by_cases hxm : x ^ 2 ≤ m
    · rw [if_pos hxm, go_spec (m - x ^ 2) d lo (m + 1) B (x + d) B (by omega) hBm (by omega)]
      rw [← Finset.sum_subset (Finset.Ico_subset_Ico (by omega : lo ≤ x + d) le_rfl)]
      · apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.mem_Ico] at hy
        rw [← Finset.sum_subset (Finset.Ico_subset_Ico le_rfl hBm)]
        · apply Finset.sum_congr rfl
          intro z hz
          unfold f
          apply if_congr _ rfl rfl
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h2, by omega⟩
          · rintro ⟨h2, h3⟩
            exact ⟨hy.1, h2, by omega⟩
        · intro z hz hnz
          rw [Finset.mem_Ico] at hz hnz
          apply if_neg
          rintro ⟨h1, h2, h3⟩
          have := Nat.pow_le_pow_left (show B ≤ z by omega) 2
          omega
      · intro y hy hny
        rw [Finset.mem_Ico] at hy hny
        apply Finset.sum_eq_zero; intro z hz
        apply if_neg
        rintro ⟨h1, h2, h3⟩
        omega
    · rw [if_neg hxm]
      apply Finset.sum_eq_zero; intro y hy
      apply Finset.sum_eq_zero; intro z hz
      apply if_neg
      rintro ⟨h1, h2, h3⟩
      omega
  · intro x hx hnx
    rw [Finset.mem_Ico] at hx hnx
    apply Finset.sum_eq_zero; intro y hy
    apply Finset.sum_eq_zero; intro z hz
    apply if_neg
    rintro ⟨h1, h2, h3⟩
    have a1 := Nat.pow_le_pow_left (show X ≤ x by omega) 2
    have a2 := Nat.pow_le_pow_left (show x ≤ y by omega) 2
    have a3 := Nat.pow_le_pow_left (show y ≤ z by omega) 2
    omega


private theorem r_eq (m B X : ℕ) (hB : m < B ^ 2) (hBm : B ≤ m + 1)
    (hX : m < 3 * X ^ 2) (hXB : X ≤ B) (hlo : 1 ≤ X) :
    OMA.S_oeis_a096021.r m = outer m 1 B (X - 1) 1 := by
  unfold OMA.S_oeis_a096021.r
  rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) from by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  exact count_eq m 1 1 B X hB hBm hX hXB hlo

private theorem c0 : outer 1507 1 39 (23 - 1) 1 = 1 := by decide +kernel

private theorem r0 : OMA.S_oeis_a096021.r 1507 = 1 := by
  rw [r_eq 1507 39 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c0

private theorem c1 : outer 4323 1 66 (38 - 1) 1 = 2 := by decide +kernel

private theorem r1 : OMA.S_oeis_a096021.r 4323 = 2 := by
  rw [r_eq 4323 66 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c1

private theorem c2 : outer 5947 1 78 (45 - 1) 1 = 3 := by decide +kernel

private theorem r2 : OMA.S_oeis_a096021.r 5947 = 3 := by
  rw [r_eq 5947 78 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c2

private theorem c3 : outer 10707 1 104 (60 - 1) 1 = 4 := by decide +kernel

private theorem r3 : OMA.S_oeis_a096021.r 10707 = 4 := by
  rw [r_eq 10707 104 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c3

private theorem c4 : outer 19723 1 141 (82 - 1) 1 = 5 := by decide +kernel

private theorem r4 : OMA.S_oeis_a096021.r 19723 = 5 := by
  rw [r_eq 19723 141 82 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c4

private theorem c5 : outer 30067 1 174 (101 - 1) 1 = 6 := by decide +kernel

private theorem r5 : OMA.S_oeis_a096021.r 30067 = 6 := by
  rw [r_eq 30067 174 101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c5

private theorem c6 : outer 34483 1 186 (108 - 1) 1 = 7 := by decide +kernel

private theorem r6 : OMA.S_oeis_a096021.r 34483 = 7 := by
  rw [r_eq 34483 186 108 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c6

private theorem c7 : outer 47107 1 218 (126 - 1) 1 = 8 := by decide +kernel

private theorem r7 : OMA.S_oeis_a096021.r 47107 = 8 := by
  rw [r_eq 47107 218 126 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c7

private theorem c8 : outer 58843 1 243 (141 - 1) 1 = 9 := by decide +kernel

private theorem r8 : OMA.S_oeis_a096021.r 58843 = 9 := by
  rw [r_eq 58843 243 141 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c8

private theorem c9 : outer 77683 1 279 (161 - 1) 1 = 10 := by decide +kernel

private theorem r9 : OMA.S_oeis_a096021.r 77683 = 10 := by
  rw [r_eq 77683 279 161 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c9

private theorem c10 : outer 111763 1 335 (194 - 1) 1 = 11 := by decide +kernel

private theorem r10 : OMA.S_oeis_a096021.r 111763 = 11 := by
  rw [r_eq 111763 335 194 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c10

private theorem c11 : outer 106723 1 327 (189 - 1) 1 = 12 := by decide +kernel

private theorem r11 : OMA.S_oeis_a096021.r 106723 = 12 := by
  rw [r_eq 106723 327 189 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c11

private theorem c12 : outer 126043 1 356 (205 - 1) 1 = 13 := by decide +kernel

private theorem r12 : OMA.S_oeis_a096021.r 126043 = 13 := by
  rw [r_eq 126043 356 205 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c12

private theorem c13 : outer 166147 1 408 (236 - 1) 1 = 14 := by decide +kernel

private theorem r13 : OMA.S_oeis_a096021.r 166147 = 14 := by
  rw [r_eq 166147 408 236 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c13

private theorem c14 : outer 164803 1 406 (235 - 1) 1 = 15 := by decide +kernel

private theorem r14 : OMA.S_oeis_a096021.r 164803 = 15 := by
  rw [r_eq 164803 406 235 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c14

private theorem c15 : outer 222643 1 472 (273 - 1) 1 = 16 := by decide +kernel

private theorem r15 : OMA.S_oeis_a096021.r 222643 = 16 := by
  rw [r_eq 222643 472 273 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c15

private theorem c16 : outer 217627 1 467 (270 - 1) 1 = 17 := by decide +kernel

private theorem r16 : OMA.S_oeis_a096021.r 217627 = 17 := by
  rw [r_eq 217627 467 270 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c16

private theorem c17 : outer 232243 1 482 (279 - 1) 1 = 18 := by decide +kernel

private theorem r17 : OMA.S_oeis_a096021.r 232243 = 18 := by
  rw [r_eq 232243 482 279 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c17

private theorem c18 : outer 289963 1 539 (311 - 1) 1 = 19 := by decide +kernel

private theorem r18 : OMA.S_oeis_a096021.r 289963 = 19 := by
  rw [r_eq 289963 539 311 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c18

private theorem c19 : outer 319243 1 566 (327 - 1) 1 = 20 := by decide +kernel

private theorem r19 : OMA.S_oeis_a096021.r 319243 = 20 := by
  rw [r_eq 319243 566 327 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c19

private theorem c20 : outer 300787 1 549 (317 - 1) 1 = 21 := by decide +kernel

private theorem r20 : OMA.S_oeis_a096021.r 300787 = 21 := by
  rw [r_eq 300787 549 317 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c20

private theorem c21 : outer 319867 1 566 (327 - 1) 1 = 22 := by decide +kernel

private theorem r21 : OMA.S_oeis_a096021.r 319867 = 22 := by
  rw [r_eq 319867 566 327 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c21

private theorem c22 : outer 462883 1 681 (393 - 1) 1 = 23 := by decide +kernel

private theorem r22 : OMA.S_oeis_a096021.r 462883 = 23 := by
  rw [r_eq 462883 681 393 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c22

private theorem c23 : outer 393187 1 628 (363 - 1) 1 = 24 := by decide +kernel

private theorem r23 : OMA.S_oeis_a096021.r 393187 = 24 := by
  rw [r_eq 393187 628 363 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c23

private theorem c24 : outer 546067 1 739 (427 - 1) 1 = 25 := by decide +kernel

private theorem r24 : OMA.S_oeis_a096021.r 546067 = 25 := by
  rw [r_eq 546067 739 427 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c24

private theorem c25 : outer 532123 1 730 (422 - 1) 1 = 26 := by decide +kernel

private theorem r25 : OMA.S_oeis_a096021.r 532123 = 26 := by
  rw [r_eq 532123 730 422 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c25

private theorem c26 : outer 502483 1 709 (410 - 1) 1 = 27 := by decide +kernel

private theorem r26 : OMA.S_oeis_a096021.r 502483 = 27 := by
  rw [r_eq 502483 709 410 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c26

private theorem c27 : outer 615883 1 785 (454 - 1) 1 = 28 := by decide +kernel

private theorem r27 : OMA.S_oeis_a096021.r 615883 = 28 := by
  rw [r_eq 615883 785 454 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c27

private theorem c28 : outer 662803 1 815 (471 - 1) 1 = 29 := by decide +kernel

private theorem r28 : OMA.S_oeis_a096021.r 662803 = 29 := by
  rw [r_eq 662803 815 471 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c28

private theorem c29 : outer 606643 1 779 (450 - 1) 1 = 30 := by decide +kernel

private theorem r29 : OMA.S_oeis_a096021.r 606643 = 30 := by
  rw [r_eq 606643 779 450 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c29

end ThreeSq

open ThreeSq in
theorem OMA.solution : OMA.R_oeis_a096021_R1.H1 := by
  unfold OMA.R_oeis_a096021_R1.H1
  intro n h1 h2
  interval_cases n
  · show ¬ 4 ∣ 1507 ∧ OMA.S_oeis_a096021.r 1507 = 1
    exact ⟨by decide, r0⟩
  · show ¬ 4 ∣ 4323 ∧ OMA.S_oeis_a096021.r 4323 = 2
    exact ⟨by decide, r1⟩
  · show ¬ 4 ∣ 5947 ∧ OMA.S_oeis_a096021.r 5947 = 3
    exact ⟨by decide, r2⟩
  · show ¬ 4 ∣ 10707 ∧ OMA.S_oeis_a096021.r 10707 = 4
    exact ⟨by decide, r3⟩
  · show ¬ 4 ∣ 19723 ∧ OMA.S_oeis_a096021.r 19723 = 5
    exact ⟨by decide, r4⟩
  · show ¬ 4 ∣ 30067 ∧ OMA.S_oeis_a096021.r 30067 = 6
    exact ⟨by decide, r5⟩
  · show ¬ 4 ∣ 34483 ∧ OMA.S_oeis_a096021.r 34483 = 7
    exact ⟨by decide, r6⟩
  · show ¬ 4 ∣ 47107 ∧ OMA.S_oeis_a096021.r 47107 = 8
    exact ⟨by decide, r7⟩
  · show ¬ 4 ∣ 58843 ∧ OMA.S_oeis_a096021.r 58843 = 9
    exact ⟨by decide, r8⟩
  · show ¬ 4 ∣ 77683 ∧ OMA.S_oeis_a096021.r 77683 = 10
    exact ⟨by decide, r9⟩
  · show ¬ 4 ∣ 111763 ∧ OMA.S_oeis_a096021.r 111763 = 11
    exact ⟨by decide, r10⟩
  · show ¬ 4 ∣ 106723 ∧ OMA.S_oeis_a096021.r 106723 = 12
    exact ⟨by decide, r11⟩
  · show ¬ 4 ∣ 126043 ∧ OMA.S_oeis_a096021.r 126043 = 13
    exact ⟨by decide, r12⟩
  · show ¬ 4 ∣ 166147 ∧ OMA.S_oeis_a096021.r 166147 = 14
    exact ⟨by decide, r13⟩
  · show ¬ 4 ∣ 164803 ∧ OMA.S_oeis_a096021.r 164803 = 15
    exact ⟨by decide, r14⟩
  · show ¬ 4 ∣ 222643 ∧ OMA.S_oeis_a096021.r 222643 = 16
    exact ⟨by decide, r15⟩
  · show ¬ 4 ∣ 217627 ∧ OMA.S_oeis_a096021.r 217627 = 17
    exact ⟨by decide, r16⟩
  · show ¬ 4 ∣ 232243 ∧ OMA.S_oeis_a096021.r 232243 = 18
    exact ⟨by decide, r17⟩
  · show ¬ 4 ∣ 289963 ∧ OMA.S_oeis_a096021.r 289963 = 19
    exact ⟨by decide, r18⟩
  · show ¬ 4 ∣ 319243 ∧ OMA.S_oeis_a096021.r 319243 = 20
    exact ⟨by decide, r19⟩
  · show ¬ 4 ∣ 300787 ∧ OMA.S_oeis_a096021.r 300787 = 21
    exact ⟨by decide, r20⟩
  · show ¬ 4 ∣ 319867 ∧ OMA.S_oeis_a096021.r 319867 = 22
    exact ⟨by decide, r21⟩
  · show ¬ 4 ∣ 462883 ∧ OMA.S_oeis_a096021.r 462883 = 23
    exact ⟨by decide, r22⟩
  · show ¬ 4 ∣ 393187 ∧ OMA.S_oeis_a096021.r 393187 = 24
    exact ⟨by decide, r23⟩
  · show ¬ 4 ∣ 546067 ∧ OMA.S_oeis_a096021.r 546067 = 25
    exact ⟨by decide, r24⟩
  · show ¬ 4 ∣ 532123 ∧ OMA.S_oeis_a096021.r 532123 = 26
    exact ⟨by decide, r25⟩
  · show ¬ 4 ∣ 502483 ∧ OMA.S_oeis_a096021.r 502483 = 27
    exact ⟨by decide, r26⟩
  · show ¬ 4 ∣ 615883 ∧ OMA.S_oeis_a096021.r 615883 = 28
    exact ⟨by decide, r27⟩
  · show ¬ 4 ∣ 662803 ∧ OMA.S_oeis_a096021.r 662803 = 29
    exact ⟨by decide, r28⟩
  · show ¬ 4 ∣ 606643 ∧ OMA.S_oeis_a096021.r 606643 = 30
    exact ⟨by decide, r29⟩
