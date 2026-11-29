import OMAReductions.R_oeis_a095812_R1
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
    OMA.S_oeis_a095812.r m = outer m 0 B (X - 1) 1 := by
  unfold OMA.S_oeis_a095812.r
  rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) from by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  exact count_eq m 0 1 B X hB hBm hX hXB hlo

private theorem c0 : outer 793 0 29 (17 - 1) 1 = 1 := by decide +kernel

private theorem r0 : OMA.S_oeis_a095812.r 793 = 1 := by
  rw [r_eq 793 29 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c0

private theorem c1 : outer 1885 0 44 (26 - 1) 1 = 2 := by decide +kernel

private theorem r1 : OMA.S_oeis_a095812.r 1885 = 2 := by
  rw [r_eq 1885 44 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c1

private theorem c2 : outer 3763 0 62 (36 - 1) 1 = 3 := by decide +kernel

private theorem r2 : OMA.S_oeis_a095812.r 3763 = 3 := by
  rw [r_eq 3763 62 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c2

private theorem c3 : outer 6307 0 80 (46 - 1) 1 = 4 := by decide +kernel

private theorem r3 : OMA.S_oeis_a095812.r 6307 = 4 := by
  rw [r_eq 6307 80 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c3

private theorem c4 : outer 13843 0 118 (68 - 1) 1 = 5 := by decide +kernel

private theorem r4 : OMA.S_oeis_a095812.r 13843 = 5 := by
  rw [r_eq 13843 118 68 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c4

private theorem c5 : outer 16003 0 127 (74 - 1) 1 = 6 := by decide +kernel

private theorem r5 : OMA.S_oeis_a095812.r 16003 = 6 := by
  rw [r_eq 16003 127 74 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c5

private theorem c6 : outer 21547 0 147 (85 - 1) 1 = 7 := by decide +kernel

private theorem r6 : OMA.S_oeis_a095812.r 21547 = 7 := by
  rw [r_eq 21547 147 85 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c6

private theorem c7 : outer 34483 0 186 (108 - 1) 1 = 8 := by decide +kernel

private theorem r7 : OMA.S_oeis_a095812.r 34483 = 8 := by
  rw [r_eq 34483 186 108 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c7

private theorem c8 : outer 48427 0 221 (128 - 1) 1 = 9 := by decide +kernel

private theorem r8 : OMA.S_oeis_a095812.r 48427 = 9 := by
  rw [r_eq 48427 221 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c8

private theorem c9 : outer 54763 0 235 (136 - 1) 1 = 10 := by decide +kernel

private theorem r9 : OMA.S_oeis_a095812.r 54763 = 10 := by
  rw [r_eq 54763 235 136 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c9

private theorem c10 : outer 85507 0 293 (169 - 1) 1 = 11 := by decide +kernel

private theorem r10 : OMA.S_oeis_a095812.r 85507 = 11 := by
  rw [r_eq 85507 293 169 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c10

private theorem c11 : outer 90787 0 302 (174 - 1) 1 = 12 := by decide +kernel

private theorem r11 : OMA.S_oeis_a095812.r 90787 = 12 := by
  rw [r_eq 90787 302 174 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c11

private theorem c12 : outer 111763 0 335 (194 - 1) 1 = 13 := by decide +kernel

private theorem r12 : OMA.S_oeis_a095812.r 111763 = 13 := by
  rw [r_eq 111763 335 194 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c12

private theorem c13 : outer 103387 0 322 (186 - 1) 1 = 14 := by decide +kernel

private theorem r13 : OMA.S_oeis_a095812.r 103387 = 14 := by
  rw [r_eq 103387 322 186 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c13

private theorem c14 : outer 166147 0 408 (236 - 1) 1 = 15 := by decide +kernel

private theorem r14 : OMA.S_oeis_a095812.r 166147 = 15 := by
  rw [r_eq 166147 408 236 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c14

private theorem c15 : outer 137083 0 371 (214 - 1) 1 = 16 := by decide +kernel

private theorem r15 : OMA.S_oeis_a095812.r 137083 = 16 := by
  rw [r_eq 137083 371 214 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c15

private theorem c16 : outer 222643 0 472 (273 - 1) 1 = 17 := by decide +kernel

private theorem r16 : OMA.S_oeis_a095812.r 222643 = 17 := by
  rw [r_eq 222643 472 273 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c16

private theorem c17 : outer 211843 0 461 (266 - 1) 1 = 18 := by decide +kernel

private theorem r17 : OMA.S_oeis_a095812.r 211843 = 18 := by
  rw [r_eq 211843 461 266 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c17

private theorem c18 : outer 289963 0 539 (311 - 1) 1 = 19 := by decide +kernel

private theorem r18 : OMA.S_oeis_a095812.r 289963 = 19 := by
  rw [r_eq 289963 539 311 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c18

private theorem c19 : outer 253507 0 504 (291 - 1) 1 = 20 := by decide +kernel

private theorem r19 : OMA.S_oeis_a095812.r 253507 = 20 := by
  rw [r_eq 253507 504 291 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c19

private theorem c20 : outer 296587 0 545 (315 - 1) 1 = 21 := by decide +kernel

private theorem r20 : OMA.S_oeis_a095812.r 296587 = 21 := by
  rw [r_eq 296587 545 315 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c20

private theorem c21 : outer 319867 0 566 (327 - 1) 1 = 22 := by decide +kernel

private theorem r21 : OMA.S_oeis_a095812.r 319867 = 22 := by
  rw [r_eq 319867 566 327 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c21

private theorem c22 : outer 462883 0 681 (393 - 1) 1 = 23 := by decide +kernel

private theorem r22 : OMA.S_oeis_a095812.r 462883 = 23 := by
  rw [r_eq 462883 681 393 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c22

private theorem c23 : outer 375523 0 613 (354 - 1) 1 = 24 := by decide +kernel

private theorem r23 : OMA.S_oeis_a095812.r 375523 = 24 := by
  rw [r_eq 375523 613 354 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c23

private theorem c24 : outer 393187 0 628 (363 - 1) 1 = 25 := by decide +kernel

private theorem r24 : OMA.S_oeis_a095812.r 393187 = 25 := by
  rw [r_eq 393187 628 363 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c24

private theorem c25 : outer 546067 0 739 (427 - 1) 1 = 26 := by decide +kernel

private theorem r25 : OMA.S_oeis_a095812.r 546067 = 26 := by
  rw [r_eq 546067 739 427 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c25

private theorem c26 : outer 502483 0 709 (410 - 1) 1 = 27 := by decide +kernel

private theorem r26 : OMA.S_oeis_a095812.r 502483 = 27 := by
  rw [r_eq 502483 709 410 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c26

private theorem c27 : outer 532123 0 730 (422 - 1) 1 = 28 := by decide +kernel

private theorem r27 : OMA.S_oeis_a095812.r 532123 = 28 := by
  rw [r_eq 532123 730 422 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c27

private theorem c28 : outer 615883 0 785 (454 - 1) 1 = 29 := by decide +kernel

private theorem r28 : OMA.S_oeis_a095812.r 615883 = 29 := by
  rw [r_eq 615883 785 454 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c28

private theorem c29 : outer 590947 0 769 (444 - 1) 1 = 30 := by decide +kernel

private theorem r29 : OMA.S_oeis_a095812.r 590947 = 30 := by
  rw [r_eq 590947 769 444 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c29

private theorem c30 : outer 662803 0 815 (471 - 1) 1 = 31 := by decide +kernel

private theorem r30 : OMA.S_oeis_a095812.r 662803 = 31 := by
  rw [r_eq 662803 815 471 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c30

private theorem c31 : outer 991027 0 996 (575 - 1) 1 = 32 := by decide +kernel

private theorem r31 : OMA.S_oeis_a095812.r 991027 = 32 := by
  rw [r_eq 991027 996 575 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c31

private theorem c32 : outer 703123 0 839 (485 - 1) 1 = 33 := by decide +kernel

private theorem r32 : OMA.S_oeis_a095812.r 703123 = 33 := by
  rw [r_eq 703123 839 485 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c32

private theorem c33 : outer 958483 0 980 (566 - 1) 1 = 34 := by decide +kernel

private theorem r33 : OMA.S_oeis_a095812.r 958483 = 34 := by
  rw [r_eq 958483 980 566 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact c33

end ThreeSq

open ThreeSq in
theorem OMA.solution : OMA.R_oeis_a095812_R1.H1 := by
  unfold OMA.R_oeis_a095812_R1.H1
  intro i hi
  have hi' : i < 34 := hi
  interval_cases i
  · show ¬ 4 ∣ 793 ∧ OMA.S_oeis_a095812.r 793 = 1
    exact ⟨by decide, r0⟩
  · show ¬ 4 ∣ 1885 ∧ OMA.S_oeis_a095812.r 1885 = 2
    exact ⟨by decide, r1⟩
  · show ¬ 4 ∣ 3763 ∧ OMA.S_oeis_a095812.r 3763 = 3
    exact ⟨by decide, r2⟩
  · show ¬ 4 ∣ 6307 ∧ OMA.S_oeis_a095812.r 6307 = 4
    exact ⟨by decide, r3⟩
  · show ¬ 4 ∣ 13843 ∧ OMA.S_oeis_a095812.r 13843 = 5
    exact ⟨by decide, r4⟩
  · show ¬ 4 ∣ 16003 ∧ OMA.S_oeis_a095812.r 16003 = 6
    exact ⟨by decide, r5⟩
  · show ¬ 4 ∣ 21547 ∧ OMA.S_oeis_a095812.r 21547 = 7
    exact ⟨by decide, r6⟩
  · show ¬ 4 ∣ 34483 ∧ OMA.S_oeis_a095812.r 34483 = 8
    exact ⟨by decide, r7⟩
  · show ¬ 4 ∣ 48427 ∧ OMA.S_oeis_a095812.r 48427 = 9
    exact ⟨by decide, r8⟩
  · show ¬ 4 ∣ 54763 ∧ OMA.S_oeis_a095812.r 54763 = 10
    exact ⟨by decide, r9⟩
  · show ¬ 4 ∣ 85507 ∧ OMA.S_oeis_a095812.r 85507 = 11
    exact ⟨by decide, r10⟩
  · show ¬ 4 ∣ 90787 ∧ OMA.S_oeis_a095812.r 90787 = 12
    exact ⟨by decide, r11⟩
  · show ¬ 4 ∣ 111763 ∧ OMA.S_oeis_a095812.r 111763 = 13
    exact ⟨by decide, r12⟩
  · show ¬ 4 ∣ 103387 ∧ OMA.S_oeis_a095812.r 103387 = 14
    exact ⟨by decide, r13⟩
  · show ¬ 4 ∣ 166147 ∧ OMA.S_oeis_a095812.r 166147 = 15
    exact ⟨by decide, r14⟩
  · show ¬ 4 ∣ 137083 ∧ OMA.S_oeis_a095812.r 137083 = 16
    exact ⟨by decide, r15⟩
  · show ¬ 4 ∣ 222643 ∧ OMA.S_oeis_a095812.r 222643 = 17
    exact ⟨by decide, r16⟩
  · show ¬ 4 ∣ 211843 ∧ OMA.S_oeis_a095812.r 211843 = 18
    exact ⟨by decide, r17⟩
  · show ¬ 4 ∣ 289963 ∧ OMA.S_oeis_a095812.r 289963 = 19
    exact ⟨by decide, r18⟩
  · show ¬ 4 ∣ 253507 ∧ OMA.S_oeis_a095812.r 253507 = 20
    exact ⟨by decide, r19⟩
  · show ¬ 4 ∣ 296587 ∧ OMA.S_oeis_a095812.r 296587 = 21
    exact ⟨by decide, r20⟩
  · show ¬ 4 ∣ 319867 ∧ OMA.S_oeis_a095812.r 319867 = 22
    exact ⟨by decide, r21⟩
  · show ¬ 4 ∣ 462883 ∧ OMA.S_oeis_a095812.r 462883 = 23
    exact ⟨by decide, r22⟩
  · show ¬ 4 ∣ 375523 ∧ OMA.S_oeis_a095812.r 375523 = 24
    exact ⟨by decide, r23⟩
  · show ¬ 4 ∣ 393187 ∧ OMA.S_oeis_a095812.r 393187 = 25
    exact ⟨by decide, r24⟩
  · show ¬ 4 ∣ 546067 ∧ OMA.S_oeis_a095812.r 546067 = 26
    exact ⟨by decide, r25⟩
  · show ¬ 4 ∣ 502483 ∧ OMA.S_oeis_a095812.r 502483 = 27
    exact ⟨by decide, r26⟩
  · show ¬ 4 ∣ 532123 ∧ OMA.S_oeis_a095812.r 532123 = 28
    exact ⟨by decide, r27⟩
  · show ¬ 4 ∣ 615883 ∧ OMA.S_oeis_a095812.r 615883 = 29
    exact ⟨by decide, r28⟩
  · show ¬ 4 ∣ 590947 ∧ OMA.S_oeis_a095812.r 590947 = 30
    exact ⟨by decide, r29⟩
  · show ¬ 4 ∣ 662803 ∧ OMA.S_oeis_a095812.r 662803 = 31
    exact ⟨by decide, r30⟩
  · show ¬ 4 ∣ 991027 ∧ OMA.S_oeis_a095812.r 991027 = 32
    exact ⟨by decide, r31⟩
  · show ¬ 4 ∣ 703123 ∧ OMA.S_oeis_a095812.r 703123 = 33
    exact ⟨by decide, r32⟩
  · show ¬ 4 ∣ 958483 ∧ OMA.S_oeis_a095812.r 958483 = 34
    exact ⟨by decide, r33⟩
