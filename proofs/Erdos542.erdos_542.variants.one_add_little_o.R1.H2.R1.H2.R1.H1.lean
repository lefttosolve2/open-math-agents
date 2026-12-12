import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1

/-!
# Erdős 542 (`1 + o(1)` variant): the case `8 ∈ A`

Uses a four-band harmonic weighting over multiples `j * a ≤ n` (`1 ≤ j ≤ 7`), exploiting that
no multiple `≤ n` is divisible by `8` and every `a ∈ A ∩ (n/7, n/6]` must be odd.
-/

-- Step Erdos542.erdos_542.variants.one_add_little_o.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos542.erdos_542.variants.one_add_little_o.R1.H2.R1.H2.R1
-- Credit: @Matrikzin
-- H1 := ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧ ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → 8 ∈ A → ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n

open Finset OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1

private lemma not_dvd_k_tail (k a b : ℕ) (hk : 2 ≤ k) (ha : k ≤ a) (hab : a ≤ b) :
    ∑ m ∈ (Ioc a b).filter (fun m => m % k ≠ 0), (1 : ℝ) / m ≤
      (((k : ℝ) - 1) / k) * (Real.log b - Real.log a) + 1 / a := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsplit :
      ∑ m ∈ (Ioc a b).filter (fun m => m % k ≠ 0), (1 : ℝ) / m +
        ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % k ≠ 0)), (1 : ℝ) / m =
      ∑ m ∈ Ioc a b, (1 : ℝ) / m :=
    Finset.sum_filter_add_sum_filter_not (Ioc a b) (fun m => m % k ≠ 0) (fun m => (1 : ℝ) / m)
  have htot := OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1.tail_le_log a (by omega) b hab
  have hfilt : (Ioc a b).filter (fun m => ¬ (m % k ≠ 0)) =
      (Ioc (a / k) (b / k)).image (fun j => k * j) := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_image, not_not]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨m / k, ⟨?_, ?_⟩, ?_⟩
      · exact Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero h3) h1
      · exact Nat.div_le_div_right h2
      · exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3)
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, Nat.mul_mod_right k j⟩
      · have := Nat.lt_mul_div_succ a (by omega : 0 < k)
        have hkj : k * (a / k + 1) ≤ k * j := Nat.mul_le_mul_left k h1
        omega
      · exact (Nat.mul_le_mul_left k h2).trans (Nat.mul_div_le b k)
  have hsumk : ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % k ≠ 0)), (1 : ℝ) / m =
      (1 / (k : ℝ)) * ∑ j ∈ Ioc (a / k) (b / k), (1 : ℝ) / j := by
    rw [hfilt, Finset.sum_image]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    · intro j _ j' _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) h
  have hak1 : 1 ≤ a / k := Nat.div_pos ha (by omega)
  have hlow := log_le_tail (a / k) (b / k) hak1 (Nat.div_le_div_right hab)
  have hapos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hak : ((a / k : ℕ) : ℝ) + 1 ≤ ((a : ℝ) + k) / k := by
    have h1 : k * (a / k) ≤ a := Nat.mul_div_le a k
    have h1R : (k : ℝ) * (a / k : ℕ) ≤ a := by exact_mod_cast h1
    rw [le_div_iff₀ hkpos]
    linarith
  have hbk : (b : ℝ) / k ≤ ((b / k : ℕ) : ℝ) + 1 := by
    have h1 : b < k * (b / k + 1) := Nat.lt_mul_div_succ b (by omega)
    have h1R : (b : ℝ) < (k : ℝ) * ((b / k : ℕ) + 1) := by exact_mod_cast h1
    rw [div_le_iff₀ hkpos]
    linarith
  have hlogb : Real.log ((b : ℝ) / k) ≤ Real.log (((b / k : ℕ) : ℝ) + 1) :=
    Real.log_le_log (by positivity) hbk
  have hloga : Real.log (((a / k : ℕ) : ℝ) + 1) ≤ Real.log (((a : ℝ) + k) / k) :=
    Real.log_le_log (by positivity) hak
  rw [Real.log_div hbpos.ne' hkpos.ne'] at hlogb
  rw [Real.log_div (by linarith) hkpos.ne'] at hloga
  have hlog_err : Real.log ((a : ℝ) + k) - Real.log a ≤ (k : ℝ) / a := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((a : ℝ) + k) / a by positivity)
    rw [Real.log_div (by linarith) hapos.ne'] at h
    have e : ((a : ℝ) + k) / a - 1 = (k : ℝ) / a := by field_simp; ring
    linarith
  have hsumk_low : (1 / (k : ℝ)) * (Real.log (((b / k : ℕ) : ℝ) + 1) - Real.log (((a / k : ℕ) : ℝ) + 1)) ≤
      ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % k ≠ 0)), (1 : ℝ) / m := by
    rw [hsumk]
    exact mul_le_mul_of_nonneg_left hlow (by positivity)
  have hk_ge : (1 / (k : ℝ)) * (Real.log b - Real.log a) - 1 / a ≤
      ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % k ≠ 0)), (1 : ℝ) / m := by
    have h1 : Real.log b - Real.log a - (k : ℝ) / a ≤
        Real.log (((b / k : ℕ) : ℝ) + 1) - Real.log (((a / k : ℕ) : ℝ) + 1) := by linarith
    have hmul : (1 / (k : ℝ)) * (Real.log b - Real.log a - (k : ℝ) / a) =
        (1 / (k : ℝ)) * (Real.log b - Real.log a) - 1 / a := by
      field_simp
    calc (1 / (k : ℝ)) * (Real.log b - Real.log a) - 1 / a
        = (1 / (k : ℝ)) * (Real.log b - Real.log a - (k : ℝ) / a) := hmul.symm
      _ ≤ (1 / (k : ℝ)) * (Real.log (((b / k : ℕ) : ℝ) + 1) - Real.log (((a / k : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ∑ m ∈ (Ioc a b).filter (fun m => ¬ (m % k ≠ 0)), (1 : ℝ) / m := hsumk_low
  have hcoeff : (1 : ℝ) - 1 / (k : ℝ) = ((k : ℝ) - 1) / k := by field_simp
  have hdiff : ∑ m ∈ (Ioc a b).filter (fun m => m % k ≠ 0), (1 : ℝ) / m ≤
      (1 - 1 / (k : ℝ)) * (Real.log b - Real.log a) + 1 / a := by linarith
  rwa [hcoeff] at hdiff

private lemma log_three_halves_lt' : Real.log (3 / 2 : ℝ) < 406 / 1000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 406 / 1000 by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma log_five_thirds_lt' : Real.log (5 / 3 : ℝ) < 512 / 1000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 512 / 1000 by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma log_seven_sixths_lt : Real.log (7 / 6 : ℝ) < 155 / 1000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 155 / 1000 by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma eight_mem_le_one (n : ℕ) (hn : 20000 ≤ n) (A : Finset ℕ) (hA : Erdos542.IsLcmFree n A)
    (h8 : 8 ∈ A) : ∑ a ∈ A, (1 : ℝ) / a ≤ 1 := by
  obtain ⟨hAsub, hpair⟩ := hA
  have hmem : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n := fun a ha => mem_Icc.mp (hAsub ha)
  have hprop : ∀ a ∈ A.erase 8, 1 ≤ a ∧ a ≤ n ∧ n < 8 * a := by
    intro a ha
    rw [mem_erase] at ha
    obtain ⟨hne, haA⟩ := ha
    obtain ⟨ha1, haN⟩ := hmem a haA
    have hlcm : n < Nat.lcm 8 a := hpair h8 haA (Ne.symm hne)
    have hd8 : Nat.lcm 8 a ∣ 8 * a := Nat.lcm_dvd (dvd_mul_right 8 a) (dvd_mul_left a 8)
    have hle8 := Nat.le_of_dvd (by omega) hd8
    omega
  let w : ℕ → ℝ := fun m =>
    if n < 2 * m then (1 : ℝ) / m
    else if n < 3 * m then (1 : ℝ) / (2 * m)
    else if n < 5 * m then (1 : ℝ) / (6 * m)
    else if 6 * m ≤ n ∧ n < 7 * m ∧ m % 2 = 1 then (2 : ℝ) / (15 * m)
    else 0
  have hw_nonneg : ∀ m : ℕ, 0 ≤ w m := by
    intro m
    dsimp [w]
    split_ifs <;> positivity
  let M : ℕ → Finset ℕ := fun a => ((Icc 1 7).image (fun j => j * a)).filter (· ≤ n)
  have hM_sub : ∀ a ∈ A.erase 8, M a ⊆ (Icc 1 n).filter (fun m => m % 8 ≠ 0) := by
    intro a ha m hm
    obtain ⟨ha1, _, _⟩ := hprop a ha
    have hne : a ≠ 8 := (mem_erase.mp ha).1
    have haA : a ∈ A := (mem_erase.mp ha).2
    simp only [M, mem_filter, mem_image, mem_Icc] at hm
    obtain ⟨⟨j, ⟨hj1, hj7⟩, rfl⟩, hmn⟩ := hm
    rw [mem_filter, mem_Icc]
    refine ⟨⟨by nlinarith, hmn⟩, ?_⟩
    intro hmod
    have hd8 : 8 ∣ j * a := Nat.dvd_of_mod_eq_zero hmod
    have hlcm_dvd : Nat.lcm 8 a ∣ j * a := Nat.lcm_dvd hd8 (dvd_mul_left a j)
    have hpos : 0 < j * a := by nlinarith
    have hle := Nat.le_of_dvd hpos hlcm_dvd
    have hlcm := hpair h8 haA (Ne.symm hne)
    omega
  have hM_disj : (A.erase 8 : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    change Disjoint (M a) (M b)
    rw [Finset.disjoint_left]
    intro m hma hmb
    simp only [M, mem_filter, mem_image, mem_Icc] at hma hmb
    obtain ⟨⟨ja, ⟨hja1, _⟩, rfl⟩, hmn⟩ := hma
    obtain ⟨⟨jb, ⟨hjb1, _⟩, hjb⟩, _⟩ := hmb
    have haA : a ∈ A := (mem_erase.mp ha).2
    have hbA : b ∈ A := (mem_erase.mp hb).2
    have hpos : 0 < ja * a := by
      have := (hmem a haA).1
      nlinarith
    have hd : Nat.lcm a b ∣ ja * a :=
      Nat.lcm_dvd (dvd_mul_left a ja) (hjb ▸ dvd_mul_left b jb)
    have hle := Nat.le_of_dvd hpos hd
    have hlcm := hpair haA hbA hab
    omega
  have hM_cover : ∀ a ∈ A.erase 8, (1 : ℝ) / a ≤ ∑ m ∈ M a, w m := by
    intro a ha
    obtain ⟨ha1, haN, ha8n⟩ := hprop a ha
    have haR : (a : ℝ) ≠ 0 := by positivity
    have hne8 : a ≠ 8 := (mem_erase.mp ha).1
    have haA : a ∈ A := (mem_erase.mp ha).2
    have hw_hi : ∀ j : ℕ, n < 2 * (j * a) → w (j * a) = 1 / ((j : ℝ) * a) := fun j hj => by
      dsimp [w]; rw [if_pos hj]; push_cast; ring
    have hw_mid : ∀ j : ℕ, 2 * (j * a) ≤ n → n < 3 * (j * a) →
        w (j * a) = 1 / (2 * (j : ℝ) * a) := fun j h1 h2 => by
      dsimp [w]; rw [if_neg (by omega), if_pos h2]; push_cast; ring
    have hw_lo : ∀ j : ℕ, 3 * (j * a) ≤ n → n < 5 * (j * a) →
        w (j * a) = 1 / (6 * (j : ℝ) * a) := fun j h1 h2 => by
      dsimp [w]; rw [if_neg (by omega), if_neg (by omega), if_pos h2]; push_cast; ring
    by_cases h2 : n < 2 * a
    · have haM : a ∈ M a := by
        simp only [M, mem_filter, mem_image, mem_Icc]
        exact ⟨⟨1, ⟨by omega, by omega⟩, by ring⟩, haN⟩
      have hwa : w a = 1 / a := by dsimp [w]; rw [if_pos h2]
      calc (1 : ℝ) / a = w a := hwa.symm
        _ ≤ ∑ m ∈ M a, w m := Finset.single_le_sum (fun m _ => hw_nonneg m) haM
    · by_cases h3 : n < 3 * a
      · have hsub : {a, 2 * a} ⊆ M a := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          simp only [M, mem_filter, mem_image, mem_Icc]
          rcases hx with rfl | rfl
          · exact ⟨⟨1, ⟨by omega, by omega⟩, by ring⟩, haN⟩
          · exact ⟨⟨2, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw_nonneg m)
        rw [Finset.sum_pair (by omega)] at hle
        have h1 : w a = 1 / (2 * a) := by dsimp [w]; rw [if_neg h2, if_pos h3]
        have h2' : w (2 * a) = 1 / (2 * a) := by
          rw [hw_hi 2 (by omega)]; norm_num
        rw [h1, h2'] at hle
        linarith [show (1 : ℝ) / a = 1 / (2 * a) + 1 / (2 * a) by field_simp; ring]
      · by_cases h4 : n < 4 * a
        · have hsub : {a, 2 * a, 3 * a} ⊆ M a := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            simp only [M, mem_filter, mem_image, mem_Icc]
            rcases hx with rfl | rfl | rfl
            · exact ⟨⟨1, ⟨by omega, by omega⟩, by ring⟩, haN⟩
            · exact ⟨⟨2, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
            · exact ⟨⟨3, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw_nonneg m)
          rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)] at hle
          have h1 : w a = 1 / (6 * a) := by
            dsimp [w]; rw [if_neg h2, if_neg h3, if_pos (by omega)]
          have h2' : w (2 * a) = 1 / (2 * a) := by
            rw [hw_hi 2 (by omega)]; norm_num
          have h3' : w (3 * a) = 1 / (3 * a) := by
            rw [hw_hi 3 (by omega)]; norm_num
          rw [h1, h2', h3'] at hle
          linarith [show (1 : ℝ) / a = 1 / (6 * a) + (1 / (2 * a) + 1 / (3 * a)) by field_simp; ring]
        · by_cases h5 : n < 5 * a
          · have hsub : {a, 2 * a, 3 * a, 4 * a} ⊆ M a := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              simp only [M, mem_filter, mem_image, mem_Icc]
              rcases hx with rfl | rfl | rfl | rfl
              · exact ⟨⟨1, ⟨by omega, by omega⟩, by ring⟩, haN⟩
              · exact ⟨⟨2, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
              · exact ⟨⟨3, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
              · exact ⟨⟨4, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw_nonneg m)
            rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
              Finset.sum_pair (by omega)] at hle
            have h1 : w a = 1 / (6 * a) := by
              dsimp [w]; rw [if_neg h2, if_neg h3, if_pos h5]
            have h2' : w (2 * a) = 1 / (4 * a) := by
              have := hw_mid 2 (by omega) (by omega); ring_nf at this ⊢; exact this
            have h3' : w (3 * a) = 1 / (3 * a) := by
              rw [hw_hi 3 (by omega)]; norm_num
            have h4' : w (4 * a) = 1 / (4 * a) := by
              rw [hw_hi 4 (by omega)]; norm_num
            rw [h1, h2', h3', h4'] at hle
            linarith [show (1 : ℝ) / a = 1 / (6 * a) + (1 / (4 * a) + (1 / (3 * a) + 1 / (4 * a))) by
              field_simp; ring]
          · by_cases h6 : n < 6 * a
            · have hsub : {2 * a, 3 * a, 4 * a, 5 * a} ⊆ M a := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                simp only [M, mem_filter, mem_image, mem_Icc]
                rcases hx with rfl | rfl | rfl | rfl
                · exact ⟨⟨2, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
                · exact ⟨⟨3, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
                · exact ⟨⟨4, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
                · exact ⟨⟨5, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw_nonneg m)
              rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
                Finset.sum_pair (by omega)] at hle
              have h2' : w (2 * a) = 1 / (4 * a) := by
                have := hw_mid 2 (by omega) (by omega); ring_nf at this ⊢; exact this
              have h3' : w (3 * a) = 1 / (3 * a) := by
                rw [hw_hi 3 (by omega)]; norm_num
              have h4' : w (4 * a) = 1 / (4 * a) := by
                rw [hw_hi 4 (by omega)]; norm_num
              have h5' : w (5 * a) = 1 / (5 * a) := by
                rw [hw_hi 5 (by omega)]; norm_num
              rw [h2', h3', h4', h5'] at hle
              have hdiff : 1 / (4 * (a : ℝ)) + (1 / (3 * a) + (1 / (4 * a) + 1 / (5 * a))) - 1 / a =
                  1 / (30 * a) := by field_simp; ring
              have hpos : (0 : ℝ) ≤ 1 / (30 * a) := by positivity
              linarith
            · by_cases h7 : n < 7 * a
              · have haodd : a % 2 = 1 := by
                  by_contra heven
                  have hd2 : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
                  have hd8 : 8 ∣ 4 * a := by
                    obtain ⟨t, rfl⟩ := hd2
                    exact ⟨t, by ring⟩
                  have hlcm_dvd : Nat.lcm 8 a ∣ 4 * a := Nat.lcm_dvd hd8 (dvd_mul_left a 4)
                  have hle4 := Nat.le_of_dvd (by omega) hlcm_dvd
                  have hlcm := hpair h8 haA (Ne.symm hne8)
                  omega
                have hsub : {a, 2 * a, 3 * a, 4 * a, 5 * a, 6 * a} ⊆ M a := by
                  intro x hx; simp only [mem_insert, mem_singleton] at hx
                  simp only [M, mem_filter, mem_image, mem_Icc]
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨⟨1, ⟨by omega, by omega⟩, by ring⟩, haN⟩
                  · exact ⟨⟨2, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
                  · exact ⟨⟨3, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
                  · exact ⟨⟨4, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
                  · exact ⟨⟨5, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
                  · exact ⟨⟨6, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
                have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw_nonneg m)
                rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
                  Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
                  Finset.sum_pair (by omega)] at hle
                have h1 : w a = 2 / (15 * a) := by
                  dsimp [w]
                  rw [if_neg h2, if_neg h3, if_neg h5, if_pos ⟨by omega, h7, haodd⟩]
                have h2' : w (2 * a) = 1 / (12 * a) := by
                  have := hw_lo 2 (by omega) (by omega); ring_nf at this ⊢; exact this
                have h3' : w (3 * a) = 1 / (6 * a) := by
                  have := hw_mid 3 (by omega) (by omega); ring_nf at this ⊢; exact this
                have h4' : w (4 * a) = 1 / (4 * a) := by
                  rw [hw_hi 4 (by omega)]; norm_num
                have h5' : w (5 * a) = 1 / (5 * a) := by
                  rw [hw_hi 5 (by omega)]; norm_num
                have h6' : w (6 * a) = 1 / (6 * a) := by
                  rw [hw_hi 6 (by omega)]; norm_num
                rw [h1, h2', h3', h4', h5', h6'] at hle
                linarith [show (1 : ℝ) / a = 2 / (15 * a) + (1 / (12 * a) +
                    (1 / (6 * a) + (1 / (4 * a) + (1 / (5 * a) + 1 / (6 * a))))) by
                  field_simp; ring]
              · have hsub : {2 * a, 3 * a, 4 * a, 5 * a, 6 * a, 7 * a} ⊆ M a := by
                  intro x hx; simp only [mem_insert, mem_singleton] at hx
                  simp only [M, mem_filter, mem_image, mem_Icc]
                  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨⟨2, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
                  · exact ⟨⟨3, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
                  · exact ⟨⟨4, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
                  · exact ⟨⟨5, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
                  · exact ⟨⟨6, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
                  · exact ⟨⟨7, ⟨by omega, by omega⟩, rfl⟩, by omega⟩
                have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hw_nonneg m)
                rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
                  Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
                  Finset.sum_pair (by omega)] at hle
                have h2' : w (2 * a) = 1 / (12 * a) := by
                  have := hw_lo 2 (by omega) (by omega); ring_nf at this ⊢; exact this
                have h3' : w (3 * a) = 1 / (6 * a) := by
                  have := hw_mid 3 (by omega) (by omega); ring_nf at this ⊢; exact this
                have h4' : w (4 * a) = 1 / (4 * a) := by
                  rw [hw_hi 4 (by omega)]; norm_num
                have h5' : w (5 * a) = 1 / (5 * a) := by
                  rw [hw_hi 5 (by omega)]; norm_num
                have h6' : w (6 * a) = 1 / (6 * a) := by
                  rw [hw_hi 6 (by omega)]; norm_num
                have h7' : w (7 * a) = 1 / (7 * a) := by
                  rw [hw_hi 7 (by omega)]; norm_num
                rw [h2', h3', h4', h5', h6', h7'] at hle
                have hdiff : 1 / (12 * (a : ℝ)) + (1 / (6 * a) + (1 / (4 * a) +
                    (1 / (5 * a) + (1 / (6 * a) + 1 / (7 * a))))) - 1 / a =
                    1 / (105 * a) := by field_simp; ring
                have hpos : (0 : ℝ) ≤ 1 / (105 * a) := by positivity
                linarith
  have hbiUnion : (A.erase 8).biUnion M ⊆ (Icc 1 n).filter (fun m => m % 8 ≠ 0) :=
    Finset.biUnion_subset.mpr hM_sub
  have hsum_erase : ∑ a ∈ A.erase 8, (1 : ℝ) / a ≤
      ∑ m ∈ (Icc 1 n).filter (fun m => m % 8 ≠ 0), w m := by
    calc ∑ a ∈ A.erase 8, (1 : ℝ) / a
        ≤ ∑ a ∈ A.erase 8, ∑ m ∈ M a, w m := Finset.sum_le_sum hM_cover
      _ = ∑ m ∈ (A.erase 8).biUnion M, w m := (Finset.sum_biUnion hM_disj).symm
      _ ≤ ∑ m ∈ (Icc 1 n).filter (fun m => m % 8 ≠ 0), w m :=
          Finset.sum_le_sum_of_subset_of_nonneg hbiUnion (fun m _ _ => hw_nonneg m)
  let S1 := (Ioc (n / 2) n).filter (fun m => m % 8 ≠ 0)
  let S2 := (Ioc (n / 3) (n / 2)).filter (fun m => m % 8 ≠ 0)
  let S3 := (Ioc (n / 5) (n / 3)).filter (fun m => m % 8 ≠ 0)
  let S4 := (Ioc (n / 7) (n / 6)).filter (fun m => m % 2 ≠ 0)
  have hS_eq : ∑ m ∈ (Icc 1 n).filter (fun m => m % 8 ≠ 0), w m =
      ∑ m ∈ S1, (1 : ℝ) / m +
      (∑ m ∈ S2, (1 : ℝ) / (2 * m) +
      (∑ m ∈ S3, (1 : ℝ) / (6 * m) + ∑ m ∈ S4, (2 : ℝ) / (15 * m))) := by
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [S1, S2, mem_filter, mem_Ioc] at hm1 hm2; omega
    have hdisj13 : Disjoint S1 S3 := by
      rw [Finset.disjoint_left]; intro m hm1 hm3
      simp only [S1, S3, mem_filter, mem_Ioc] at hm1 hm3; omega
    have hdisj14 : Disjoint S1 S4 := by
      rw [Finset.disjoint_left]; intro m hm1 hm4
      simp only [S1, S4, mem_filter, mem_Ioc] at hm1 hm4; omega
    have hdisj23 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]; intro m hm2 hm3
      simp only [S2, S3, mem_filter, mem_Ioc] at hm2 hm3; omega
    have hdisj24 : Disjoint S2 S4 := by
      rw [Finset.disjoint_left]; intro m hm2 hm4
      simp only [S2, S4, mem_filter, mem_Ioc] at hm2 hm4; omega
    have hdisj34 : Disjoint S3 S4 := by
      rw [Finset.disjoint_left]; intro m hm3 hm4
      simp only [S3, S4, mem_filter, mem_Ioc] at hm3 hm4; omega
    have hUsub : S1 ∪ (S2 ∪ (S3 ∪ S4)) ⊆ (Icc 1 n).filter (fun m => m % 8 ≠ 0) := by
      intro m hm
      simp only [S1, S2, S3, S4, mem_union, mem_filter, mem_Ioc, mem_Icc] at hm ⊢
      rcases hm with ⟨⟨h1, h2⟩, h8'⟩ | ⟨⟨h1, h2⟩, h8'⟩ | ⟨⟨h1, h2⟩, h8'⟩ | ⟨⟨h1, h2⟩, h2'⟩
      · exact ⟨⟨by omega, by omega⟩, h8'⟩
      · exact ⟨⟨by omega, by omega⟩, h8'⟩
      · exact ⟨⟨by omega, by omega⟩, h8'⟩
      · exact ⟨⟨by omega, by omega⟩, by omega⟩
    have hzero : ∀ m ∈ (Icc 1 n).filter (fun m => m % 8 ≠ 0),
        m ∉ S1 ∪ (S2 ∪ (S3 ∪ S4)) → w m = 0 := by
      intro m hm hnotin
      simp only [S1, S2, S3, S4, mem_union, mem_filter, mem_Ioc, mem_Icc, not_or, not_and] at hm hnotin
      dsimp [w]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hsum_sub : ∑ m ∈ (Icc 1 n).filter (fun m => m % 8 ≠ 0), w m =
        ∑ m ∈ S1 ∪ (S2 ∪ (S3 ∪ S4)), w m :=
      (Finset.sum_subset hUsub hzero).symm
    rw [hsum_sub,
      Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj12, Finset.disjoint_union_right.mpr ⟨hdisj13, hdisj14⟩⟩),
      Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj23, hdisj24⟩),
      Finset.sum_union hdisj34]
    have hs1 : ∑ m ∈ S1, w m = ∑ m ∈ S1, (1 : ℝ) / m := by
      apply Finset.sum_congr rfl; intro m hm
      simp only [S1, mem_filter, mem_Ioc] at hm
      dsimp [w]; rw [if_pos (by omega)]
    have hs2 : ∑ m ∈ S2, w m = ∑ m ∈ S2, (1 : ℝ) / (2 * m) := by
      apply Finset.sum_congr rfl; intro m hm
      simp only [S2, mem_filter, mem_Ioc] at hm
      dsimp [w]; rw [if_neg (by omega), if_pos (by omega)]
    have hs3 : ∑ m ∈ S3, w m = ∑ m ∈ S3, (1 : ℝ) / (6 * m) := by
      apply Finset.sum_congr rfl; intro m hm
      simp only [S3, mem_filter, mem_Ioc] at hm
      dsimp [w]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hs4 : ∑ m ∈ S4, w m = ∑ m ∈ S4, (2 : ℝ) / (15 * m) := by
      apply Finset.sum_congr rfl; intro m hm
      simp only [S4, mem_filter, mem_Ioc] at hm
      dsimp [w]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [hs1, hs2, hs3, hs4]
  have hS1_bound : ∑ m ∈ S1, (1 : ℝ) / m ≤
      (7 / 8) * (Real.log n - Real.log (n / 2 : ℕ)) + 1 / (n / 2 : ℕ) := by
    have h := not_dvd_k_tail 8 (n / 2) n (by omega) (by omega) (by omega)
    rw [show (((8 : ℕ) : ℝ) - 1) / (8 : ℕ) = 7 / 8 by norm_num] at h
    exact h
  have hS2_bound : ∑ m ∈ S2, (1 : ℝ) / (2 * m) ≤
      (1 / 2) * ((7 / 8) * (Real.log (n / 2 : ℕ) - Real.log (n / 3 : ℕ)) + 1 / (n / 3 : ℕ)) := by
    have hrew : ∑ m ∈ S2, (1 : ℝ) / (2 * m) = (1 / 2) * ∑ m ∈ S2, (1 : ℝ) / m := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    rw [hrew]
    have h := not_dvd_k_tail 8 (n / 3) (n / 2) (by omega) (by omega) (by omega)
    rw [show (((8 : ℕ) : ℝ) - 1) / (8 : ℕ) = 7 / 8 by norm_num] at h
    linarith [h]
  have hS3_bound : ∑ m ∈ S3, (1 : ℝ) / (6 * m) ≤
      (1 / 6) * ((7 / 8) * (Real.log (n / 3 : ℕ) - Real.log (n / 5 : ℕ)) + 1 / (n / 5 : ℕ)) := by
    have hrew : ∑ m ∈ S3, (1 : ℝ) / (6 * m) = (1 / 6) * ∑ m ∈ S3, (1 : ℝ) / m := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    rw [hrew]
    have h := not_dvd_k_tail 8 (n / 5) (n / 3) (by omega) (by omega) (by omega)
    rw [show (((8 : ℕ) : ℝ) - 1) / (8 : ℕ) = 7 / 8 by norm_num] at h
    linarith [h]
  have hS4_bound : ∑ m ∈ S4, (2 : ℝ) / (15 * m) ≤
      (2 / 15) * ((1 / 2) * (Real.log (n / 6 : ℕ) - Real.log (n / 7 : ℕ)) + 1 / (n / 7 : ℕ)) := by
    have hrew : ∑ m ∈ S4, (2 : ℝ) / (15 * m) = (2 / 15) * ∑ m ∈ S4, (1 : ℝ) / m := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
    rw [hrew]
    have h := not_dvd_k_tail 2 (n / 7) (n / 6) (by omega) (by omega) (by omega)
    rw [show (((2 : ℕ) : ℝ) - 1) / (2 : ℕ) = 1 / 2 by norm_num] at h
    linarith [h]
  have hl1 : Real.log n - Real.log (n / 2 : ℕ) ≤ Real.log 2 + 1 / (n / 2 : ℕ) := by
    apply log_div_bound n (n / 2) 2 (by omega) (by omega) (by norm_num)
    have h1 : n < 2 * (n / 2 + 1) := Nat.lt_mul_div_succ n (by omega)
    have h1R : (n : ℝ) < 2 * ((n / 2 : ℕ) + 1) := by exact_mod_cast h1
    linarith
  have hl2 : Real.log (n / 2 : ℕ) - Real.log (n / 3 : ℕ) ≤ Real.log (3 / 2 : ℝ) + 1 / (n / 3 : ℕ) := by
    apply log_div_bound (n / 2) (n / 3) (3 / 2) (by omega) (by omega) (by norm_num)
    have h1 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have h2 : n < 3 * (n / 3 + 1) := Nat.lt_mul_div_succ n (by omega)
    have h12R : (2 : ℝ) * (n / 2 : ℕ) < 3 * ((n / 3 : ℕ) + 1) := by
      exact_mod_cast (by omega : 2 * (n / 2) < 3 * (n / 3 + 1))
    linarith
  have hl3 : Real.log (n / 3 : ℕ) - Real.log (n / 5 : ℕ) ≤ Real.log (5 / 3 : ℝ) + 1 / (n / 5 : ℕ) := by
    apply log_div_bound (n / 3) (n / 5) (5 / 3) (by omega) (by omega) (by norm_num)
    have h1 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
    have h2 : n < 5 * (n / 5 + 1) := Nat.lt_mul_div_succ n (by omega)
    have h12R : (3 : ℝ) * (n / 3 : ℕ) < 5 * ((n / 5 : ℕ) + 1) := by
      exact_mod_cast (by omega : 3 * (n / 3) < 5 * (n / 5 + 1))
    linarith
  have hl4 : Real.log (n / 6 : ℕ) - Real.log (n / 7 : ℕ) ≤ Real.log (7 / 6 : ℝ) + 1 / (n / 7 : ℕ) := by
    apply log_div_bound (n / 6) (n / 7) (7 / 6) (by omega) (by omega) (by norm_num)
    have h1 : 6 * (n / 6) ≤ n := Nat.mul_div_le n 6
    have h2 : n < 7 * (n / 7 + 1) := Nat.lt_mul_div_succ n (by omega)
    have h12R : (6 : ℝ) * (n / 6 : ℕ) < 7 * ((n / 7 : ℕ) + 1) := by
      exact_mod_cast (by omega : 6 * (n / 6) < 7 * (n / 7 + 1))
    linarith
  have hi1 : 1 / ((n / 2 : ℕ) : ℝ) ≤ 1 / 10000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 10000 ≤ n / 2))
  have hi2 : 1 / ((n / 3 : ℕ) : ℝ) ≤ 1 / 6666 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 6666 ≤ n / 3))
  have hi3 : 1 / ((n / 5 : ℕ) : ℝ) ≤ 1 / 4000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 4000 ≤ n / 5))
  have hi4 : 1 / ((n / 7 : ℕ) : ℝ) ≤ 1 / 2857 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2857 ≤ n / 7))
  have hl2d := Real.log_two_lt_d9
  have hl32 := log_three_halves_lt'
  have hl53 := log_five_thirds_lt'
  have hl76 := log_seven_sixths_lt
  have hsplitA : ∑ a ∈ A, (1 : ℝ) / a = 1 / 8 + ∑ a ∈ A.erase 8, (1 : ℝ) / a := by
    rw [← Finset.add_sum_erase A _ h8]
    norm_num
  linarith

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1.H1 := by
  refine ⟨fun n => if n < 20000 then (n : ℝ) else 0, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 20000] with n hn
    simp [show ¬ n < 20000 by omega]
  · intro n A hA h8
    by_cases hn : n < 20000
    · simp only [hn, if_true]
      have hcard : A.card ≤ n := by
        have := card_le_card hA.1
        simpa using this
      have hterm : ∀ a ∈ A, (1 : ℝ) / a ≤ 1 := by
        intro a ha
        have h1 : (1 : ℝ) ≤ a := by exact_mod_cast (mem_Icc.mp (hA.1 ha)).1
        rw [div_le_one (by linarith)]
        exact h1
      have hs := sum_le_sum hterm
      simp only [sum_const, nsmul_eq_mul, mul_one] at hs
      have hc : (A.card : ℝ) ≤ n := by exact_mod_cast hcard
      linarith
    · simp only [hn, if_false, add_zero]
      exact eight_mem_le_one n (by omega) A hA h8
