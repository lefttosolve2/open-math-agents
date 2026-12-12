import OMAReductions.R_mo_287814_R1

-- Step mo-287814.R1.H2: hypothesis H2 of reduction mo-287814.R1
-- Credit: @josephabickel
-- H2 := ∃ c : ℝ, 0 < c ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →     ∑ v ∈ (cubics H).filter (fun v => ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧       v.1 * p ^ 3 + v.2.1 * p ^ 2 * q + v.2.2.1 * p * q ^ 2 +         v.2.2.2 * q ^ 3 = 0),       (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) <         c * (H : ℝ) ^ 2

namespace OMA_mo287814_R1_H2

open OMA.S_mo_287814 Finset
open Classical

/-! ### Part 1: Elementary Real.sqrt and Finset sum bounds -/

private lemma rpow_neg_half_eq_inv_sqrt (D : ℤ) :
    (|(D : ℝ)|) ^ (-(1 : ℝ) / 2) = (Real.sqrt (|(D : ℝ)|))⁻¹ := by
  have hnn : 0 ≤ |(D : ℝ)| := abs_nonneg _
  rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hnn, ← Real.sqrt_eq_rpow]

private lemma inv_sqrt_disc_mul_sq (D R : ℤ) :
    (Real.sqrt (|((D * R ^ 2 : ℤ) : ℝ)|))⁻¹ =
      (Real.sqrt (|(D : ℝ)|))⁻¹ * (|(R : ℝ)|)⁻¹ := by
  have hDR : |((D * R ^ 2 : ℤ) : ℝ)| = |(D : ℝ)| * |(R : ℝ)| ^ 2 := by
    push_cast
    rw [abs_mul, abs_pow]
  rw [hDR, Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq (abs_nonneg _), mul_inv]

private lemma sum_inv_le_two_sqrt (N : ℕ) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / k ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
      have ha : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
      have hb : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsq : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (n : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        push_cast; ring
      have hle1 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
      have hle2 : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity)]
      have hsum_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) := by linarith
      have hdiff : Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) =
          1 / (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) := by
        field_simp
        nlinarith [hsq]
      rw [hdiff]
      have hdenom : Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
        linarith
      rw [show 2 * (1 / (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ))) =
          2 / (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity) hsum_pos]
      linarith
    linarith

private lemma sum_inv_sqrt_le_two_sqrt (N : ℕ) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / Real.sqrt k ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have ha : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hb : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (n : ℝ) ^ 2 = 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast; ring
    have hle1 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have hsum_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) := by linarith
    have hstep : (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by
      rw [div_le_iff₀ hb]
      nlinarith [hsq, hle1]
    linarith

private lemma sum_qroot_div_le (N : ℕ) :
    ∑ k ∈ Icc 1 N, Real.sqrt (Real.sqrt k) / (k : ℝ) ≤ 4 * Real.sqrt (Real.sqrt N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    set a : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
    set b : ℝ := Real.sqrt (Real.sqrt ((n + 1 : ℕ) : ℝ))
    have ha : 0 ≤ a := Real.sqrt_nonneg _
    have hb : 0 < b := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hab : a ≤ b :=
      Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n))
    have ha4 : a ^ 4 = (n : ℝ) := by
      have h1 : a ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
      calc a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [h1]
        _ = (n : ℝ) := Real.sq_sqrt (by positivity)
    have hb4 : b ^ 4 = ((n + 1 : ℕ) : ℝ) := by
      have h1 : b ^ 2 = Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
      calc b ^ 4 = (b ^ 2) ^ 2 := by ring
        _ = (Real.sqrt ((n + 1 : ℕ) : ℝ)) ^ 2 := by rw [h1]
        _ = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hdiff4 : b ^ 4 - a ^ 4 = 1 := by rw [hb4, ha4]; push_cast; ring
    have hpoly : b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 ≤ 4 * b ^ 3 := by
      have h1 : b ^ 2 * a ≤ b ^ 3 := by nlinarith
      have h2 : b * a ^ 2 ≤ b ^ 3 := by nlinarith
      have h3 : a ^ 3 ≤ b ^ 3 := by nlinarith
      linarith
    have hstep : b / ((n + 1 : ℕ) : ℝ) ≤ 4 * (b - a) := by
      rw [← hb4, div_le_iff₀ (by positivity)]
      have hfac : (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) = 1 := by
        linarith [show (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) = b ^ 4 - a ^ 4 by ring,
          hdiff4]
      have hba : 0 ≤ b - a := by linarith
      have h1 : 1 ≤ (b - a) * (4 * b ^ 3) := by
        calc (1 : ℝ) = (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := hfac.symm
          _ ≤ (b - a) * (4 * b ^ 3) := mul_le_mul_of_nonneg_left hpoly hba
      nlinarith
    linarith

private lemma sum_inv_le_four_qroot (N : ℕ) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / k ≤ 4 * Real.sqrt (Real.sqrt N) := by
  calc ∑ k ∈ Icc 1 N, (1 : ℝ) / k
      ≤ ∑ k ∈ Icc 1 N, Real.sqrt (Real.sqrt k) / (k : ℝ) := by
        apply sum_le_sum
        intro k hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
        have hq : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (k : ℝ)) := by
          rw [show (1 : ℝ) = Real.sqrt (Real.sqrt 1) by simp]
          exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hk1)
        exact div_le_div_of_nonneg_right hq (by positivity)
    _ ≤ 4 * Real.sqrt (Real.sqrt N) := sum_qroot_div_le N

private lemma sum_inv_mul_sqrt_aux (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / ((k : ℝ) * Real.sqrt k) ≤ 3 - 2 / Real.sqrt N := by
  induction N, hN using Nat.le_induction with
  | base => simp; norm_num
  | succ n hn ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have ha : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hb : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hab : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have hsq : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (n : ℝ) ^ 2 = 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast; ring
    have hstep : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
        2 / Real.sqrt (n : ℝ) - 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      have h1 : 2 / Real.sqrt (n : ℝ) - 2 / Real.sqrt ((n + 1 : ℕ) : ℝ) =
          2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) /
            (Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
        field_simp
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) ≤
          2 * ((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have hsqb : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (by positivity)
        nlinarith [hab, hsqb]
      have h3 : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
        linarith [hsq]
      have h4 := mul_le_mul_of_nonneg_left h2
        (show 0 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) by linarith)
      have h5 : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) *
            (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ))) =
          Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        calc _ = ((Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
                  (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ))) *
                  (Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by ring
          _ = _ := by rw [h3, one_mul]
      linarith
    linarith

private lemma sum_inv_mul_sqrt_le (N : ℕ) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / ((k : ℝ) * Real.sqrt k) ≤ 3 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · have h := sum_inv_mul_sqrt_aux N hpos
    have : 0 ≤ 2 / Real.sqrt N := by positivity
    linarith

private lemma sum_inv_rearr (S : Finset ℕ) (h0 : 0 ∉ S) (M : ℕ) (hcard : S.card ≤ M) :
    ∑ a ∈ S, (1 : ℝ) / a ≤ 1 + ∑ a ∈ Icc 1 M, (1 : ℝ) / a := by
  rw [← sum_filter_add_sum_filter_not S (fun a => a ≤ M)]
  have h1 : ∑ a ∈ S.filter (fun a => a ≤ M), (1 : ℝ) / a ≤ ∑ a ∈ Icc 1 M, (1 : ℝ) / a := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro a ha
      rw [mem_filter] at ha
      rw [mem_Icc]
      refine ⟨?_, ha.2⟩
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · exact (h0 ha.1).elim
      · exact hpos
    · intro _ _ _; positivity
  have h2 : ∑ a ∈ S.filter (fun a => ¬ a ≤ M), (1 : ℝ) / a ≤ 1 := by
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · have hSe : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      simp [hSe]
    · calc ∑ a ∈ S.filter (fun a => ¬ a ≤ M), (1 : ℝ) / a
          ≤ ∑ _a ∈ S.filter (fun a => ¬ a ≤ M), (1 : ℝ) / M := by
            apply sum_le_sum
            intro a ha
            rw [mem_filter] at ha
            have hle : (M : ℝ) ≤ (a : ℝ) := by exact_mod_cast le_of_lt (lt_of_not_ge ha.2)
            exact one_div_le_one_div_of_le (by positivity) hle
        _ = ((S.filter (fun a => ¬ a ≤ M)).card : ℝ) * ((1 : ℝ) / M) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * ((1 : ℝ) / M) := by
            have hc : (S.filter (fun a => ¬ a ≤ M)).card ≤ M :=
              le_trans (card_filter_le _ _) hcard
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = 1 := by field_simp
  linarith

private lemma sum_inv_sqrt_rearr (S : Finset ℕ) (h0 : 0 ∉ S) (M : ℕ) (hcard : S.card ≤ M) :
    ∑ a ∈ S, (1 : ℝ) / Real.sqrt a ≤ 3 * Real.sqrt M := by
  rw [← sum_filter_add_sum_filter_not S (fun a => a ≤ M)]
  have h1 : ∑ a ∈ S.filter (fun a => a ≤ M), (1 : ℝ) / Real.sqrt a ≤ 2 * Real.sqrt M := by
    calc ∑ a ∈ S.filter (fun a => a ≤ M), (1 : ℝ) / Real.sqrt a
        ≤ ∑ a ∈ Icc 1 M, (1 : ℝ) / Real.sqrt a := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro a ha
            rw [mem_filter] at ha
            rw [mem_Icc]
            refine ⟨?_, ha.2⟩
            rcases Nat.eq_zero_or_pos a with rfl | hpos
            · exact (h0 ha.1).elim
            · exact hpos
          · intro _ _ _; positivity
      _ ≤ 2 * Real.sqrt M := sum_inv_sqrt_le_two_sqrt M
  have h2 : ∑ a ∈ S.filter (fun a => ¬ a ≤ M), (1 : ℝ) / Real.sqrt a ≤ Real.sqrt M := by
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · have hSe : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      simp [hSe]
    · calc ∑ a ∈ S.filter (fun a => ¬ a ≤ M), (1 : ℝ) / Real.sqrt a
          ≤ ∑ _a ∈ S.filter (fun a => ¬ a ≤ M), (1 : ℝ) / Real.sqrt M := by
            apply sum_le_sum
            intro a ha
            rw [mem_filter] at ha
            have hle : Real.sqrt (M : ℝ) ≤ Real.sqrt (a : ℝ) :=
              Real.sqrt_le_sqrt (by exact_mod_cast le_of_lt (lt_of_not_ge ha.2))
            exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hle
        _ = ((S.filter (fun a => ¬ a ≤ M)).card : ℝ) * ((1 : ℝ) / Real.sqrt M) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * ((1 : ℝ) / Real.sqrt M) := by
            have hc : (S.filter (fun a => ¬ a ≤ M)).card ≤ M :=
              le_trans (card_filter_le _ _) hcard
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = Real.sqrt M := by
            have hpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by positivity)
            field_simp
            exact (Real.sq_sqrt (by positivity)).symm
  linarith

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (S : Finset α)
    (g : α → β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ S.image g, f b ≤ ∑ a ∈ S, f (g a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [image_insert, sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [sum_insert hmem]
      linarith

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (A B : Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  rw [← sum_union_inter]
  have : 0 ≤ ∑ x ∈ A ∩ B, f x := sum_nonneg (fun x _ => hf x)
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (S : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ S.biUnion t, f b ≤ ∑ a ∈ S, ∑ b ∈ t a, f b := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h1 := sum_union_le_of_nonneg (t a) (s.biUnion t) f hf
    linarith

/-! ### Part 2: Universal AP binning lemmas -/

private lemma ap_small_card_le_two (S : Finset ℤ) (step : ℕ) (_hstep : 0 < step) (α : ℝ)
    (hcong : ∀ x ∈ S, ∀ y ∈ S, (step : ℤ) ∣ x - y)
    (hsmall : ∀ x ∈ S, |(x : ℝ) - α| < step) : S.card ≤ 2 := by
  by_cases hne : S.Nonempty
  · let a := S.min' hne
    let b := S.max' hne
    have hsub : S ⊆ {a, b} := by
      intro y hy
      simp only [mem_insert, mem_singleton]
      by_contra hnot
      push Not at hnot
      have ha_mem : a ∈ S := min'_mem S hne
      have hb_mem : b ∈ S := max'_mem S hne
      have hay : a < y := lt_of_le_of_ne (min'_le S y hy) (Ne.symm hnot.1)
      have hyb : y < b := lt_of_le_of_ne (le_max' S y hy) hnot.2
      have h1 : (step : ℤ) ≤ y - a := Int.le_of_dvd (by omega) (hcong y hy a ha_mem)
      have h2 : (step : ℤ) ≤ b - y := Int.le_of_dvd (by omega) (hcong b hb_mem y hy)
      have hba : (2 * (step : ℤ) : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        have : 2 * (step : ℤ) ≤ b - a := by omega
        exact_mod_cast this
      have ha_s := abs_lt.mp (hsmall a ha_mem)
      have hb_s := abs_lt.mp (hsmall b hb_mem)
      push_cast at hba
      linarith
    calc S.card ≤ ({a, b} : Finset ℤ).card := card_le_card hsub
      _ ≤ 2 := card_le_two
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [hne]

private lemma ap_floor_injOn (S : Finset ℤ) (step : ℕ) (hstep : 0 < step) (α : ℝ)
    (hcong : ∀ x ∈ S, ∀ y ∈ S, (step : ℤ) ∣ x - y)
    (hge : ∀ x ∈ S, (step : ℝ) ≤ (x : ℝ) - α) :
    Set.InjOn (fun x : ℤ => Nat.floor (((x : ℝ) - α) / step)) (S : Set ℤ) := by
  intro x hx y hy hfl
  by_contra hne
  have hstep_pos : (0 : ℝ) < (step : ℝ) := by exact_mod_cast hstep
  have hcase : ∀ u v : ℤ, u ∈ S → v ∈ S → u < v →
      Nat.floor (((u : ℝ) - α) / step) = Nat.floor (((v : ℝ) - α) / step) → False := by
    intro u v hu hv huv heq
    have hdvd : (step : ℤ) ≤ v - u := Int.le_of_dvd (by omega) (hcong v hv u hu)
    have hdiff : (1 : ℝ) ≤ ((v : ℝ) - α) / step - ((u : ℝ) - α) / step := by
      rw [show ((v : ℝ) - α) / step - ((u : ℝ) - α) / step = ((v - u : ℤ) : ℝ) / step by
        push_cast; ring]
      rw [one_le_div hstep_pos]
      exact_mod_cast hdvd
    have hu_nn : 0 ≤ ((u : ℝ) - α) / step := div_nonneg (by linarith [hge u hu]) hstep_pos.le
    have h1 : (Nat.floor (((u : ℝ) - α) / step) : ℝ) ≤ ((u : ℝ) - α) / step := Nat.floor_le hu_nn
    have h2 : ((v : ℝ) - α) / step < (Nat.floor (((v : ℝ) - α) / step) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [← heq] at h2
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcase x y hx hy hlt hfl
  · exact hcase y x hy hx hgt hfl.symm

private lemma sum_inv_ap_real (S : Finset ℤ) (step : ℕ) (hstep : 0 < step) (α C : ℝ) (hC : 0 ≤ C)
    (M : ℕ) (hcard : S.card ≤ M)
    (hcong : ∀ x ∈ S, ∀ y ∈ S, (step : ℤ) ∣ x - y)
    (f : ℤ → ℝ) (hf0 : ∀ x ∈ S, 0 ≤ f x) (hf1 : ∀ x ∈ S, f x ≤ 1)
    (hf2 : ∀ x ∈ S, (step : ℝ) ≤ |(x : ℝ) - α| → f x ≤ C / |(x : ℝ) - α|) :
    ∑ x ∈ S, f x ≤ 2 + 2 * (C / step) * (1 + ∑ j ∈ Icc 1 M, (1 : ℝ) / j) := by
  have hstep_pos : (0 : ℝ) < (step : ℝ) := by exact_mod_cast hstep
  let S₀ : Finset ℤ := S.filter (fun x : ℤ => |(x : ℝ) - α| < step)
  let Spos : Finset ℤ := S.filter (fun x : ℤ => (step : ℝ) ≤ (x : ℝ) - α)
  let Sneg : Finset ℤ := S.filter (fun x : ℤ => (step : ℝ) ≤ α - (x : ℝ))
  have hsplit : ∑ x ∈ S, f x ≤ ∑ x ∈ S₀, f x + ∑ x ∈ Spos, f x + ∑ x ∈ Sneg, f x := by
    rw [← sum_filter_add_sum_filter_not S (fun x : ℤ => |(x : ℝ) - α| < step)]
    have hrest : ∑ x ∈ S.filter (fun x : ℤ => ¬ |(x : ℝ) - α| < step), f x ≤
        ∑ x ∈ Spos, f x + ∑ x ∈ Sneg, f x := by
      have hsub : S.filter (fun x : ℤ => ¬ |(x : ℝ) - α| < step) ⊆ Spos ∪ Sneg := by
        intro x hx
        rw [mem_filter] at hx
        have hge : (step : ℝ) ≤ |(x : ℝ) - α| := not_lt.mp hx.2
        rw [mem_union, mem_filter, mem_filter]
        rcases le_or_gt 0 ((x : ℝ) - α) with hnn | hneg
        · left; exact ⟨hx.1, by rwa [abs_of_nonneg hnn] at hge⟩
        · right; exact ⟨hx.1, by rw [abs_of_neg hneg] at hge; linarith⟩
      calc ∑ x ∈ S.filter (fun x : ℤ => ¬ |(x : ℝ) - α| < step), f x
          ≤ ∑ x ∈ Spos ∪ Sneg, f x :=
            sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => by
              rw [mem_union, mem_filter, mem_filter] at hx
              rcases hx with h | h <;> exact hf0 x h.1)
        _ ≤ ∑ x ∈ Spos, f x + ∑ x ∈ Sneg, f x := by
            rw [← sum_union_inter]
            have : 0 ≤ ∑ x ∈ Spos ∩ Sneg, f x := sum_nonneg (fun x hx => hf0 x (mem_filter.mp (mem_inter.mp hx).1).1)
            linarith
    linarith
  have hS₀ : ∑ x ∈ S₀, f x ≤ 2 := by
    have hc : S₀.card ≤ 2 := ap_small_card_le_two S₀ step hstep α
      (fun x hx y hy => hcong x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      (fun x hx => (mem_filter.mp hx).2)
    calc ∑ x ∈ S₀, f x ≤ ∑ _x ∈ S₀, (1 : ℝ) := sum_le_sum (fun x hx => hf1 x (mem_filter.mp hx).1)
      _ = (S₀.card : ℝ) := by simp
      _ ≤ 2 := by exact_mod_cast hc
  have hpos_side : ∀ (T : Finset ℤ) (β : ℝ),
      (∀ x ∈ T, x ∈ S) →
      (∀ x ∈ T, ∀ y ∈ T, (step : ℤ) ∣ x - y) →
      (∀ x ∈ T, (step : ℝ) ≤ (x : ℝ) - β) →
      (∀ x ∈ T, f x ≤ C / ((x : ℝ) - β)) →
      T.card ≤ M →
      ∑ x ∈ T, f x ≤ (C / step) * (1 + ∑ j ∈ Icc 1 M, (1 : ℝ) / j) := by
    intro T β hTS hTcong hTge hTf hTcard
    let φ : ℤ → ℕ := fun x => Nat.floor (((x : ℝ) - β) / step)
    have hinj : Set.InjOn φ (T : Set ℤ) := ap_floor_injOn T step hstep β hTcong hTge
    have h0 : 0 ∉ T.image φ := by
      intro hmem
      obtain ⟨x, hxT, hx0⟩ := mem_image.mp hmem
      have h1 : 1 ≤ ((x : ℝ) - β) / step := (one_le_div hstep_pos).mpr (hTge x hxT)
      have hfl : 1 ≤ φ x := Nat.le_floor (by simpa using h1)
      omega
    calc ∑ x ∈ T, f x
        ≤ ∑ x ∈ T, (C / step) * ((1 : ℝ) / φ x) := by
          apply sum_le_sum
          intro x hx
          have h1 : 1 ≤ ((x : ℝ) - β) / step := (one_le_div hstep_pos).mpr (hTge x hx)
          have hfl_pos : (0 : ℝ) < (φ x : ℝ) := by
            have : 1 ≤ φ x := Nat.le_floor (by simpa using h1)
            exact_mod_cast this
          have hle : (φ x : ℝ) * step ≤ (x : ℝ) - β := by
            have := Nat.floor_le (show 0 ≤ ((x : ℝ) - β) / step by linarith)
            exact (le_div_iff₀ hstep_pos).mp this
          calc f x ≤ C / ((x : ℝ) - β) := hTf x hx
            _ ≤ C / ((φ x : ℝ) * step) :=
                div_le_div_of_nonneg_left hC (by positivity) hle
            _ = (C / step) * ((1 : ℝ) / φ x) := by ring
      _ = (C / step) * ∑ x ∈ T, (1 : ℝ) / φ x := by rw [mul_sum]
      _ = (C / step) * ∑ j ∈ T.image φ, (1 : ℝ) / j := by
          congr 1; exact (sum_image (f := fun j : ℕ => (1 : ℝ) / j) (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ (C / step) * (1 + ∑ j ∈ Icc 1 M, (1 : ℝ) / j) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_inv_rearr (T.image φ) h0 M (le_trans card_image_le hTcard)
  have hSpos : ∑ x ∈ Spos, f x ≤ (C / step) * (1 + ∑ j ∈ Icc 1 M, (1 : ℝ) / j) :=
    hpos_side Spos α (fun x hx => (mem_filter.mp hx).1)
      (fun x hx y hy => hcong x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      (fun x hx => (mem_filter.mp hx).2)
      (fun x hx => by
        have hge := (mem_filter.mp hx).2
        have hpos : 0 ≤ (x : ℝ) - α := by linarith
        have := hf2 x (mem_filter.mp hx).1 (by rwa [abs_of_nonneg hpos])
        rwa [abs_of_nonneg hpos] at this)
      (le_trans (card_filter_le _ _) hcard)
  have hSneg : ∑ x ∈ Sneg, f x ≤ (C / step) * (1 + ∑ j ∈ Icc 1 M, (1 : ℝ) / j) := by
    let T := Sneg.image (fun x : ℤ => -x)
    have hTeq : ∑ x ∈ Sneg, f x = ∑ y ∈ T, f (-y) := by
      rw [sum_image (fun x _ y _ h => neg_inj.mp h)]
      apply sum_congr rfl
      intro x _; simp
    rw [hTeq]
    let φ : ℤ → ℕ := fun y => Nat.floor (((y : ℝ) - (-α)) / step)
    have hTcong : ∀ x ∈ T, ∀ y ∈ T, (step : ℤ) ∣ x - y := by
      intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
      have h := hcong y' (mem_filter.mp hy').1 x' (mem_filter.mp hx').1
      simpa [sub_eq_add_neg, add_comm] using h
    have hTge : ∀ y ∈ T, (step : ℝ) ≤ (y : ℝ) - (-α) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have := (mem_filter.mp hx).2
      push_cast; linarith
    have hinj : Set.InjOn φ (T : Set ℤ) := ap_floor_injOn T step hstep (-α) hTcong hTge
    have h0 : 0 ∉ T.image φ := by
      intro hmem
      obtain ⟨y, hyT, hy0⟩ := mem_image.mp hmem
      have h1 : 1 ≤ ((y : ℝ) - (-α)) / step := (one_le_div hstep_pos).mpr (hTge y hyT)
      have hfl : 1 ≤ φ y := Nat.le_floor (by simpa using h1)
      omega
    calc ∑ y ∈ T, f (-y)
        ≤ ∑ y ∈ T, (C / step) * ((1 : ℝ) / φ y) := by
          apply sum_le_sum
          intro y hy
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
          have hxge := (mem_filter.mp hx).2
          have hxS := (mem_filter.mp hx).1
          have habs : |(x : ℝ) - α| = α - (x : ℝ) := by
            rw [abs_of_neg (by linarith)]; ring
          have hfx : f x ≤ C / (α - (x : ℝ)) := by
            have := hf2 x hxS (by rwa [habs])
            rwa [habs] at this
          have hy_eq : ((-x : ℤ) : ℝ) - (-α) = α - (x : ℝ) := by push_cast; ring
          have h1 : 1 ≤ (((-x : ℤ) : ℝ) - (-α)) / step :=
            (one_le_div hstep_pos).mpr (by rw [hy_eq]; exact hxge)
          have hfl_pos : (0 : ℝ) < (φ (-x) : ℝ) := by
            have : 1 ≤ φ (-x) := Nat.le_floor (by simpa using h1)
            exact_mod_cast this
          have hle : (φ (-x) : ℝ) * step ≤ α - (x : ℝ) := by
            have hfl : (φ (-x) : ℝ) ≤ (((-x : ℤ) : ℝ) - (-α)) / step :=
              Nat.floor_le (show 0 ≤ (((-x : ℤ) : ℝ) - (-α)) / step by linarith)
            rw [hy_eq] at hfl
            exact (le_div_iff₀ hstep_pos).mp hfl
          rw [neg_neg]
          calc f x ≤ C / (α - (x : ℝ)) := hfx
            _ ≤ C / ((φ (-x) : ℝ) * step) :=
                div_le_div_of_nonneg_left hC (by positivity) hle
            _ = (C / step) * ((1 : ℝ) / φ (-x)) := by ring
      _ = (C / step) * ∑ y ∈ T, (1 : ℝ) / φ y := by rw [mul_sum]
      _ = (C / step) * ∑ j ∈ T.image φ, (1 : ℝ) / j := by
          congr 1; exact (sum_image (f := fun j : ℕ => (1 : ℝ) / j) (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ (C / step) * (1 + ∑ j ∈ Icc 1 M, (1 : ℝ) / j) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_inv_rearr (T.image φ) h0 M
            (le_trans card_image_le (le_trans card_image_le (le_trans (card_filter_le _ _) hcard)))
  linarith

private lemma sum_inv_sqrt_ap_zero (S : Finset ℤ) (step : ℕ) (hstep : 0 < step)
    (M : ℕ) (hcard : S.card ≤ M)
    (hcong : ∀ x ∈ S, ∀ y ∈ S, (step : ℤ) ∣ x - y)
    (hne : ∀ x ∈ S, x ≠ 0) :
    ∑ x ∈ S, (Real.sqrt (|(x : ℝ)|))⁻¹ ≤ 2 + 6 * Real.sqrt M / Real.sqrt step := by
  have hstep_pos : (0 : ℝ) < (step : ℝ) := by exact_mod_cast hstep
  have hsqrt_step : 0 < Real.sqrt (step : ℝ) := Real.sqrt_pos.mpr hstep_pos
  let f : ℤ → ℝ := fun x => (Real.sqrt (|(x : ℝ)|))⁻¹
  let S₀ : Finset ℤ := S.filter (fun x : ℤ => |(x : ℝ) - 0| < step)
  let Spos : Finset ℤ := S.filter (fun x : ℤ => (step : ℝ) ≤ (x : ℝ) - 0)
  let Sneg : Finset ℤ := S.filter (fun x : ℤ => (step : ℝ) ≤ 0 - (x : ℝ))
  have hf0 : ∀ x ∈ S, 0 ≤ f x := fun _ _ => by positivity
  have hf1 : ∀ x ∈ S, f x ≤ 1 := fun x hx => by
    have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      have : (1 : ℤ) ≤ |x| := Int.one_le_abs (hne x hx)
      exact_mod_cast this
    have hsq : (1 : ℝ) ≤ Real.sqrt (|(x : ℝ)|) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    simpa [f] using inv_le_one_of_one_le₀ hsq
  have hsplit : ∑ x ∈ S, f x ≤ ∑ x ∈ S₀, f x + ∑ x ∈ Spos, f x + ∑ x ∈ Sneg, f x := by
    rw [← sum_filter_add_sum_filter_not S (fun x : ℤ => |(x : ℝ) - 0| < step)]
    have hrest : ∑ x ∈ S.filter (fun x : ℤ => ¬ |(x : ℝ) - 0| < step), f x ≤
        ∑ x ∈ Spos, f x + ∑ x ∈ Sneg, f x := by
      have hsub : S.filter (fun x : ℤ => ¬ |(x : ℝ) - 0| < step) ⊆ Spos ∪ Sneg := by
        intro x hx
        rw [mem_filter] at hx
        have hge : (step : ℝ) ≤ |(x : ℝ) - 0| := not_lt.mp hx.2
        rw [mem_union, mem_filter, mem_filter]
        rcases le_or_gt 0 ((x : ℝ) - 0) with hnn | hneg
        · left; exact ⟨hx.1, by rwa [abs_of_nonneg hnn] at hge⟩
        · right; exact ⟨hx.1, by rw [abs_of_neg hneg] at hge; linarith⟩
      calc ∑ x ∈ S.filter (fun x : ℤ => ¬ |(x : ℝ) - 0| < step), f x
          ≤ ∑ x ∈ Spos ∪ Sneg, f x :=
            sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => by
              rw [mem_union, mem_filter, mem_filter] at hx
              rcases hx with h | h <;> exact hf0 x h.1)
        _ ≤ ∑ x ∈ Spos, f x + ∑ x ∈ Sneg, f x := by
            rw [← sum_union_inter]
            have : 0 ≤ ∑ x ∈ Spos ∩ Sneg, f x := sum_nonneg (fun x hx => hf0 x (mem_filter.mp (mem_inter.mp hx).1).1)
            linarith
    linarith
  have hS₀ : ∑ x ∈ S₀, f x ≤ 2 := by
    have hc : S₀.card ≤ 2 := ap_small_card_le_two S₀ step hstep 0
      (fun x hx y hy => hcong x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      (fun x hx => (mem_filter.mp hx).2)
    calc ∑ x ∈ S₀, f x ≤ ∑ _x ∈ S₀, (1 : ℝ) := sum_le_sum (fun x hx => hf1 x (mem_filter.mp hx).1)
      _ = (S₀.card : ℝ) := by simp
      _ ≤ 2 := by exact_mod_cast hc
  have hside : ∀ T : Finset ℤ,
      (∀ x ∈ T, ∀ y ∈ T, (step : ℤ) ∣ x - y) →
      (∀ x ∈ T, (step : ℝ) ≤ (x : ℝ) - 0) →
      T.card ≤ M →
      ∑ x ∈ T, (Real.sqrt (|(x : ℝ)|))⁻¹ ≤ 3 * Real.sqrt M / Real.sqrt step := by
    intro T hTcong hTge hTcard
    let φ : ℤ → ℕ := fun x => Nat.floor (((x : ℝ) - 0) / step)
    have hinj : Set.InjOn φ (T : Set ℤ) := ap_floor_injOn T step hstep 0 hTcong hTge
    have h0 : 0 ∉ T.image φ := by
      intro hmem
      obtain ⟨x, hxT, hx0⟩ := mem_image.mp hmem
      have h1 : 1 ≤ ((x : ℝ) - 0) / step := (one_le_div hstep_pos).mpr (hTge x hxT)
      have hfl : 1 ≤ φ x := Nat.le_floor (by simpa using h1)
      omega
    calc ∑ x ∈ T, (Real.sqrt (|(x : ℝ)|))⁻¹
        ≤ ∑ x ∈ T, (Real.sqrt step)⁻¹ * ((1 : ℝ) / Real.sqrt (φ x)) := by
          apply sum_le_sum
          intro x hx
          have hge := hTge x hx
          have h1 : 1 ≤ ((x : ℝ) - 0) / step := (one_le_div hstep_pos).mpr hge
          have hfl_pos : (0 : ℝ) < (φ x : ℝ) := by
            have : 1 ≤ φ x := Nat.le_floor (by simpa using h1)
            exact_mod_cast this
          have hle : (φ x : ℝ) * step ≤ |(x : ℝ)| := by
            have hfl := Nat.floor_le (show 0 ≤ ((x : ℝ) - 0) / step by linarith)
            have h2 := (le_div_iff₀ hstep_pos).mp hfl
            rw [abs_of_nonneg (by linarith)]
            linarith
          have hsqle : Real.sqrt ((φ x : ℝ) * step) ≤ Real.sqrt (|(x : ℝ)|) :=
            Real.sqrt_le_sqrt hle
          rw [Real.sqrt_mul hfl_pos.le] at hsqle
          have hinv := inv_anti₀ (by positivity) hsqle
          calc (Real.sqrt (|(x : ℝ)|))⁻¹ ≤ (Real.sqrt (φ x) * Real.sqrt step)⁻¹ := hinv
            _ = (Real.sqrt step)⁻¹ * ((1 : ℝ) / Real.sqrt (φ x)) := by ring
      _ = (Real.sqrt step)⁻¹ * ∑ x ∈ T, (1 : ℝ) / Real.sqrt (φ x) := by rw [mul_sum]
      _ = (Real.sqrt step)⁻¹ * ∑ j ∈ T.image φ, (1 : ℝ) / Real.sqrt j := by
          congr 1; exact (sum_image (f := fun j : ℕ => (1 : ℝ) / Real.sqrt j) (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ (Real.sqrt step)⁻¹ * (3 * Real.sqrt M) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_inv_sqrt_rearr (T.image φ) h0 M (le_trans card_image_le hTcard)
      _ = 3 * Real.sqrt M / Real.sqrt step := by ring
  have hSpos : ∑ x ∈ Spos, f x ≤ 3 * Real.sqrt M / Real.sqrt step :=
    hside Spos (fun x hx y hy => hcong x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      (fun x hx => (mem_filter.mp hx).2) (le_trans (card_filter_le _ _) hcard)
  have hSneg : ∑ x ∈ Sneg, f x ≤ 3 * Real.sqrt M / Real.sqrt step := by
    let T := Sneg.image (fun x : ℤ => -x)
    have hTeq : ∑ x ∈ Sneg, f x = ∑ y ∈ T, (Real.sqrt (|(y : ℝ)|))⁻¹ := by
      rw [sum_image (fun x _ y _ h => neg_inj.mp h)]
      apply sum_congr rfl
      intro x _; simp [f]
    rw [hTeq]
    apply hside T
    · intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
      have h := hcong y' (mem_filter.mp hy').1 x' (mem_filter.mp hx').1
      simpa [sub_eq_add_neg, add_comm] using h
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have := (mem_filter.mp hx).2
      push_cast; linarith
    · exact le_trans card_image_le (le_trans (card_filter_le _ _) hcard)
  change ∑ x ∈ S, f x ≤ _
  have hring : 3 * Real.sqrt M / Real.sqrt step + 3 * Real.sqrt M / Real.sqrt step =
      6 * Real.sqrt M / Real.sqrt step := by ring
  linarith

/-! ### Part 3: Piece 0 (`d = 0`) bound -/

private lemma disc_d_zero (a b c : ℤ) : disc a b c 0 = c ^ 2 * (b ^ 2 - 4 * a * c) := by
  unfold disc; ring

private lemma piece0_bound (H : ℕ) (hH : 1 ≤ H) :
    ∑ v ∈ (cubics H).filter (fun v => v.2.2.2 = 0),
      (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) ≤
      150 * (H : ℝ) ^ 2 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  let Bset := Icc (-(H : ℤ)) H
  let Cset := (Icc (-(H : ℤ)) H).filter (fun c => c ≠ 0)
  let Aset (b c : ℤ) := (Icc (-(H : ℤ)) H).filter (fun a => b ^ 2 - 4 * a * c ≠ 0)
  have hsub : (cubics H).filter (fun v => v.2.2.2 = 0) ⊆
      Cset.biUnion (fun c => Bset.biUnion (fun b => (Aset b c).image (fun a => (a, b, c, (0 : ℤ))))) := by
    intro v hv
    rw [mem_filter] at hv
    obtain ⟨hv_cub, hvd⟩ := hv
    unfold cubics at hv_cub
    rw [mem_filter, mem_product, mem_product, mem_product] at hv_cub
    obtain ⟨⟨haI, hbI, hcI, _⟩, _, hdisc⟩ := hv_cub
    rw [hvd, disc_d_zero] at hdisc
    have hc0 : v.2.2.1 ≠ 0 := by intro h; rw [h] at hdisc; simp at hdisc
    have hD0 : v.2.1 ^ 2 - 4 * v.1 * v.2.2.1 ≠ 0 := by intro h; rw [h] at hdisc; simp at hdisc
    rw [mem_biUnion]
    refine ⟨v.2.2.1, mem_filter.mpr ⟨hcI, hc0⟩, mem_biUnion.mpr ⟨v.2.1, hbI, ?_⟩⟩
    rw [mem_image]
    refine ⟨v.1, mem_filter.mpr ⟨haI, hD0⟩, ?_⟩
    rcases v with ⟨a, b, c, d⟩
    simp only at hvd ⊢
    rw [hvd]
  have hstep1 : ∑ v ∈ (cubics H).filter (fun v => v.2.2.2 = 0),
        (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) ≤
      ∑ c ∈ Cset, ∑ b ∈ Bset, ∑ a ∈ Aset b c,
        (|(disc a b c 0 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) := by
    calc ∑ v ∈ (cubics H).filter (fun v => v.2.2.2 = 0),
            (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2)
        ≤ ∑ v ∈ Cset.biUnion (fun c => Bset.biUnion (fun b => (Aset b c).image (fun a => (a, b, c, (0 : ℤ))))),
            (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ c ∈ Cset, ∑ v ∈ Bset.biUnion (fun b => (Aset b c).image (fun a => (a, b, c, (0 : ℤ)))),
            (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) :=
          sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
      _ ≤ ∑ c ∈ Cset, ∑ b ∈ Bset, ∑ v ∈ (Aset b c).image (fun a => (a, b, c, (0 : ℤ))),
            (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) := by
          apply sum_le_sum; intro c _
          exact sum_biUnion_le_of_nonneg _ _ _ (fun _ => by positivity)
      _ ≤ ∑ c ∈ Cset, ∑ b ∈ Bset, ∑ a ∈ Aset b c,
            (|(disc a b c 0 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) := by
          apply sum_le_sum; intro c _
          apply sum_le_sum; intro b _
          exact sum_image_le_of_nonneg _ _ _ (fun _ => by positivity)
  have hinner : ∀ c ∈ Cset, ∀ b ∈ Bset,
      ∑ a ∈ Aset b c, (|(disc a b c 0 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) ≤
        (|(c : ℝ)|)⁻¹ * (2 + 3 * Real.sqrt (2 * H + 1) / Real.sqrt (|(c : ℝ)|)) := by
    intro c hc b _
    have hc0 : c ≠ 0 := (mem_filter.mp hc).2
    let S := (Aset b c).image (fun a => b ^ 2 - 4 * a * c)
    have hinj : Set.InjOn (fun a : ℤ => b ^ 2 - 4 * a * c) (Aset b c : Set ℤ) := by
      intro a₁ _ a₂ _ heq
      have h1 : 4 * (a₁ - a₂) * c = 0 := by linarith
      have h2 : a₁ - a₂ = 0 := by
        rcases mul_eq_zero.mp h1 with h3 | h3
        · omega
        · exact (hc0 h3).elim
      omega
    have hsum_eq : ∑ a ∈ Aset b c, (|(disc a b c 0 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) =
        (|(c : ℝ)|)⁻¹ * ∑ x ∈ S, (Real.sqrt (|(x : ℝ)|))⁻¹ := by
      rw [mul_sum, sum_image (fun x hx y hy h => hinj hx hy h)]
      apply sum_congr rfl
      intro a ha
      rw [rpow_neg_half_eq_inv_sqrt, disc_d_zero]
      have hD0 : b ^ 2 - 4 * a * c ≠ 0 := (mem_filter.mp ha).2
      rw [mul_comm (c ^ 2), inv_sqrt_disc_mul_sq _ _, mul_comm]
    rw [hsum_eq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hScard : S.card ≤ 2 * H + 1 := by
      calc S.card ≤ (Aset b c).card := card_image_le
        _ ≤ (Icc (-(H : ℤ)) H).card := card_filter_le _ _
        _ = 2 * H + 1 := by rw [Int.card_Icc]; omega
    let step : ℕ := 4 * c.natAbs
    have hstep : 0 < step := by
      have : 0 < c.natAbs := Int.natAbs_pos.mpr hc0
      omega
    have hScong : ∀ x ∈ S, ∀ y ∈ S, (step : ℤ) ∣ x - y := by
      intro x hx y hy
      obtain ⟨a₁, _, rfl⟩ := mem_image.mp hx
      obtain ⟨a₂, _, rfl⟩ := mem_image.mp hy
      have hd : (c.natAbs : ℤ) ∣ c := Int.natAbs_dvd.mpr dvd_rfl
      obtain ⟨u, hu⟩ := hd
      let m : ℤ := (c.natAbs : ℤ)
      have hm : c = m * u := hu
      have hst : (step : ℤ) = 4 * m := by simp [step, m]
      refine ⟨(a₂ - a₁) * u, ?_⟩
      calc (b ^ 2 - 4 * a₁ * c) - (b ^ 2 - 4 * a₂ * c)
          = 4 * (a₂ - a₁) * c := by ring
        _ = (4 * m) * ((a₂ - a₁) * u) := by rw [hm]; ring
        _ = (step : ℤ) * ((a₂ - a₁) * u) := by rw [hst]
    have hSne : ∀ x ∈ S, x ≠ 0 := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp ha).2
    have hap := sum_inv_sqrt_ap_zero S step hstep (2 * H + 1) hScard hScong hSne
    have hsqrt_step : Real.sqrt (step : ℝ) = 2 * Real.sqrt (|(c : ℝ)|) := by
      have h1 : (step : ℝ) = 4 * |(c : ℝ)| := by
        have hnat : ((c.natAbs : ℕ) : ℝ) = |(c : ℝ)| := by
          simp
        simp only [step, Nat.cast_mul, Nat.cast_ofNat, hnat]
      rw [h1, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    rw [hsqrt_step] at hap
    have hdiv : 6 * Real.sqrt ((2 * H + 1 : ℕ) : ℝ) / (2 * Real.sqrt (|(c : ℝ)|)) =
        3 * Real.sqrt (2 * (H : ℝ) + 1) / Real.sqrt (|(c : ℝ)|) := by
      push_cast; ring
    linarith
  have hBcard : (Bset.card : ℝ) = 2 * (H : ℝ) + 1 := by
    have : Bset.card = 2 * H + 1 := by simp [Bset, Int.card_Icc]; omega
    exact_mod_cast this
  have hCsum : ∑ c ∈ Cset, (|(c : ℝ)|)⁻¹ * (2 + 3 * Real.sqrt (2 * H + 1) / Real.sqrt (|(c : ℝ)|)) ≤
      2 * (4 * Real.sqrt H + 9 * Real.sqrt (2 * H + 1)) := by
    have hCsub : Cset ⊆ (Icc 1 H).image (fun k : ℕ => (k : ℤ)) ∪ (Icc 1 H).image (fun k : ℕ => -(k : ℤ)) := by
      intro c hc
      rw [mem_filter, mem_Icc] at hc
      rw [mem_union, mem_image, mem_image]
      rcases lt_or_gt_of_ne hc.2 with hneg | hpos
      · right; refine ⟨c.natAbs, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · left; refine ⟨c.natAbs, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    let g : ℤ → ℝ := fun c => (|(c : ℝ)|)⁻¹ * (2 + 3 * Real.sqrt (2 * H + 1) / Real.sqrt (|(c : ℝ)|))
    have hg0 : ∀ c, 0 ≤ g c := fun _ => by positivity
    have h1 : ∑ c ∈ Cset, g c ≤
        ∑ c ∈ (Icc 1 H).image (fun k : ℕ => (k : ℤ)), g c +
        ∑ c ∈ (Icc 1 H).image (fun k : ℕ => -(k : ℤ)), g c := by
      calc ∑ c ∈ Cset, g c
          ≤ ∑ c ∈ (Icc 1 H).image (fun k : ℕ => (k : ℤ)) ∪ (Icc 1 H).image (fun k : ℕ => -(k : ℤ)), g c :=
            sum_le_sum_of_subset_of_nonneg hCsub (fun _ _ _ => hg0 _)
        _ ≤ _ := by
            rw [← sum_union_inter]
            have : 0 ≤ ∑ c ∈ (Icc 1 H).image (fun k : ℕ => (k : ℤ)) ∩
                (Icc 1 H).image (fun k : ℕ => -(k : ℤ)), g c := sum_nonneg (fun _ _ => hg0 _)
            linarith
    have hpos_sum : ∑ k ∈ Icc 1 H, g (k : ℤ) ≤ 4 * Real.sqrt H + 9 * Real.sqrt (2 * H + 1) := by
      have heq : ∑ k ∈ Icc 1 H, g (k : ℤ) =
          2 * ∑ k ∈ Icc 1 H, (1 : ℝ) / k +
          3 * Real.sqrt (2 * H + 1) * ∑ k ∈ Icc 1 H, (1 : ℝ) / ((k : ℝ) * Real.sqrt k) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro k hk
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
        simp only [g, Int.cast_natCast, abs_of_pos hkpos]
        ring
      rw [heq]
      have s1 := sum_inv_le_two_sqrt H
      have s2 := sum_inv_mul_sqrt_le H
      have : 0 ≤ Real.sqrt (2 * (H : ℝ) + 1) := Real.sqrt_nonneg _
      nlinarith
    have hneg_sum : ∑ k ∈ Icc 1 H, g (-(k : ℤ)) = ∑ k ∈ Icc 1 H, g (k : ℤ) := by
      apply sum_congr rfl; intro k _; simp [g]
    have hi1 : ∑ c ∈ (Icc 1 H).image (fun k : ℕ => (k : ℤ)), g c ≤ ∑ k ∈ Icc 1 H, g (k : ℤ) :=
      sum_image_le_of_nonneg _ _ _ hg0
    have hi2 : ∑ c ∈ (Icc 1 H).image (fun k : ℕ => -(k : ℤ)), g c ≤ ∑ k ∈ Icc 1 H, g (-(k : ℤ)) :=
      sum_image_le_of_nonneg _ _ _ hg0
    linarith
  have hfin : ∑ c ∈ Cset, ∑ b ∈ Bset, ∑ a ∈ Aset b c, (|(disc a b c 0 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) ≤
      (2 * (H : ℝ) + 1) * (2 * (4 * Real.sqrt H + 9 * Real.sqrt (2 * H + 1))) := by
    calc ∑ c ∈ Cset, ∑ b ∈ Bset, ∑ a ∈ Aset b c, (|(disc a b c 0 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2)
        ≤ ∑ c ∈ Cset, ∑ _b ∈ Bset, (|(c : ℝ)|)⁻¹ * (2 + 3 * Real.sqrt (2 * H + 1) / Real.sqrt (|(c : ℝ)|)) := by
          apply sum_le_sum; intro c hc
          exact sum_le_sum (fun b hb => hinner c hc b hb)
      _ = (2 * (H : ℝ) + 1) * ∑ c ∈ Cset, (|(c : ℝ)|)⁻¹ * (2 + 3 * Real.sqrt (2 * H + 1) / Real.sqrt (|(c : ℝ)|)) := by
          simp_rw [sum_const, nsmul_eq_mul, hBcard, ← mul_sum]
      _ ≤ (2 * (H : ℝ) + 1) * (2 * (4 * Real.sqrt H + 9 * Real.sqrt (2 * H + 1))) :=
          mul_le_mul_of_nonneg_left hCsum (by positivity)
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hsqH : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
    nlinarith [Real.sq_sqrt hHpos.le, Real.sqrt_nonneg (H : ℝ)]
  have hsq2H : Real.sqrt (2 * (H : ℝ) + 1) ≤ 2 * (H : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (H : ℝ) + 1 by positivity),
      Real.sqrt_nonneg (2 * (H : ℝ) + 1)]
  calc ∑ v ∈ (cubics H).filter (fun v => v.2.2.2 = 0),
          (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2)
      ≤ (2 * (H : ℝ) + 1) * (2 * (4 * Real.sqrt H + 9 * Real.sqrt (2 * H + 1))) := le_trans hstep1 hfin
    _ ≤ (3 * (H : ℝ)) * (2 * (4 * (H : ℝ) + 9 * (2 * (H : ℝ)))) := by
        gcongr; linarith
    _ = 132 * (H : ℝ) ^ 2 := by ring
    _ ≤ 150 * (H : ℝ) ^ 2 := by nlinarith

/-! ### Part 4: Gauss factorization, resultant identity, and `s`-sum bound -/

private lemma disc_factored (p q r s t : ℤ) :
    disc (q * r) (q * s - p * r) (q * t - p * s) (-p * t) =
      (s ^ 2 - 4 * r * t) * (r * p ^ 2 + s * p * q + t * q ^ 2) ^ 2 := by
  unfold disc; ring

private lemma disc_rev (a b c d : ℤ) : disc d c b a = disc a b c d := by
  unfold disc; ring

private lemma u_sq_sub_eq (p q r s t R : ℤ) (hR : r * p ^ 2 + s * p * q + t * q ^ 2 = R) :
    (2 * r * p + s * q) ^ 2 - 4 * r * R = (s ^ 2 - 4 * r * t) * q ^ 2 := by
  rw [← hR]; ring

private lemma factor_of_primitive_root {a b c d p q : ℤ}
    (hq : 0 < q) (hcop : IsCoprime p q)
    (hroot : a * p ^ 3 + b * p ^ 2 * q + c * p * q ^ 2 + d * q ^ 3 = 0) :
    ∃ r s t : ℤ, a = q * r ∧ b = q * s - p * r ∧ c = q * t - p * s ∧ d = -p * t := by
  have hqne : q ≠ 0 := hq.ne'
  have hcop_qp : IsCoprime q p := hcop.symm
  have hdvd_a : q ∣ a := by
    have h1 : q ∣ a * p ^ 3 :=
      ⟨-(b * p ^ 2 + c * p * q + d * q ^ 2), by linarith⟩
    exact (hcop_qp.pow_right (n := 3)).dvd_of_dvd_mul_right h1
  obtain ⟨r, rfl⟩ := hdvd_a
  have hroot1 : r * p ^ 3 + b * p ^ 2 + c * p * q + d * q ^ 2 = 0 := by
    have : q * (r * p ^ 3 + b * p ^ 2 + c * p * q + d * q ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hqne
  have hdvd_b : q ∣ b + p * r := by
    have h1 : q ∣ (b + p * r) * p ^ 2 :=
      ⟨-(c * p + d * q), by linarith⟩
    exact (hcop_qp.pow_right (n := 2)).dvd_of_dvd_mul_right h1
  obtain ⟨s, hs⟩ := hdvd_b
  have hb : b = q * s - p * r := by linarith
  have hroot2 : s * p ^ 2 + c * p + d * q = 0 := by
    have : q * (s * p ^ 2 + c * p + d * q) = 0 := by rw [hb] at hroot1; linarith
    exact (mul_eq_zero.mp this).resolve_left hqne
  have hdvd_c : q ∣ c + p * s := by
    have h1 : q ∣ (c + p * s) * p := ⟨-d, by linarith⟩
    exact hcop_qp.dvd_of_dvd_mul_right h1
  obtain ⟨t, ht⟩ := hdvd_c
  have hc : c = q * t - p * s := by linarith
  have hd : d = -p * t := by
    have : q * (t * p + d) = 0 := by rw [hc] at hroot2; linarith
    have := (mul_eq_zero.mp this).resolve_left hqne
    linarith
  exact ⟨r, s, t, rfl, hb, hc, hd⟩

private lemma exists_primitive_root {a b c d p q : ℤ}
    (ha : a ≠ 0) (hd : d ≠ 0) (hpq : p ≠ 0 ∨ q ≠ 0)
    (hroot : a * p ^ 3 + b * p ^ 2 * q + c * p * q ^ 2 + d * q ^ 3 = 0) :
    ∃ p' q' : ℤ, 0 < q' ∧ p' ≠ 0 ∧ Int.gcd p' q' = 1 ∧
      a * p' ^ 3 + b * p' ^ 2 * q' + c * p' * q' ^ 2 + d * q' ^ 3 = 0 := by
  let g : ℕ := Int.gcd p q
  have hg_pos : 0 < g := by
    rcases hpq with hp | hq
    · exact Nat.pos_of_ne_zero (fun h => hp (Int.gcd_eq_zero_iff.mp h).1)
    · exact Nat.pos_of_ne_zero (fun h => hq (Int.gcd_eq_zero_iff.mp h).2)
  have hgp : (g : ℤ) ∣ p := Int.gcd_dvd_left p q
  have hgq : (g : ℤ) ∣ q := Int.gcd_dvd_right p q
  obtain ⟨p₀, hp₀⟩ := hgp
  obtain ⟨q₀, hq₀⟩ := hgq
  have hgne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hgcd1 : Int.gcd p₀ q₀ = 1 := by
    have h1 : Int.gcd ((g : ℤ) * p₀) ((g : ℤ) * q₀) = g := by
      rw [← hp₀, ← hq₀]
    rw [Int.gcd_mul_left] at h1
    simp only [Int.natAbs_natCast] at h1
    have h2 : g * Int.gcd p₀ q₀ = g * 1 := by simpa using h1
    exact Nat.eq_of_mul_eq_mul_left hg_pos h2
  have hroot0 : a * p₀ ^ 3 + b * p₀ ^ 2 * q₀ + c * p₀ * q₀ ^ 2 + d * q₀ ^ 3 = 0 := by
    have : (g : ℤ) ^ 3 * (a * p₀ ^ 3 + b * p₀ ^ 2 * q₀ + c * p₀ * q₀ ^ 2 + d * q₀ ^ 3) = 0 := by
      rw [hp₀, hq₀] at hroot; linarith
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hgne)
  have hp₀_ne : p₀ ≠ 0 := by
    intro h
    rw [h] at hroot0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      add_zero, zero_add] at hroot0
    have hq₀0 : q₀ = 0 := by
      rcases mul_eq_zero.mp hroot0 with h1 | h1
      · exact (hd h1).elim
      · exact eq_zero_of_pow_eq_zero h1
    rw [h, hq₀0] at hgcd1; simp at hgcd1
  have hq₀_ne : q₀ ≠ 0 := by
    intro h
    rw [h] at hroot0
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      add_zero] at hroot0
    rcases mul_eq_zero.mp hroot0 with h1 | h1
    · exact (ha h1).elim
    · exact hp₀_ne (eq_zero_of_pow_eq_zero h1)
  rcases lt_or_gt_of_ne hq₀_ne with hqneg | hqpos
  · refine ⟨-p₀, -q₀, by omega, by omega, ?_, by linarith⟩
    simpa [Int.gcd_neg] using hgcd1
  · exact ⟨p₀, q₀, hqpos, hp₀_ne, hgcd1, hroot0⟩

private noncomputable def ValidP (q : ℕ) : Finset ℤ :=
  (Icc (-(q : ℤ)) q).filter (fun p => p ≠ 0 ∧ Int.gcd p q = 1)

private noncomputable def Validr (H q : ℕ) : Finset ℤ :=
  (Icc (-((H / q : ℕ) : ℤ)) (H / q : ℕ)).filter (fun r => r ≠ 0)

private noncomputable def ValidR (H q : ℕ) (p r : ℤ) : Finset ℤ :=
  (Icc (-(4 * (H : ℤ) * (q : ℤ) ^ 2)) (4 * (H : ℤ) * (q : ℤ) ^ 2)).filter
    (fun R => R ≠ 0 ∧ (q : ℤ) ∣ R - r * p ^ 2)

private noncomputable def ValidS (H q : ℕ) (p r R : ℤ) : Finset ℤ :=
  (Icc (-((2 * H / q : ℕ) : ℤ)) (2 * H / q : ℕ)).filter
    (fun s => (q : ℤ) ^ 2 ∣ R - r * p ^ 2 - s * p * q ∧
      s ^ 2 - 4 * r * ((R - r * p ^ 2 - s * p * q) / (q : ℤ) ^ 2) ≠ 0)

private def mkCubic (q : ℕ) (p r R s : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let t : ℤ := (R - r * p ^ 2 - s * p * q) / (q : ℤ) ^ 2
  ((q : ℤ) * r, (q : ℤ) * s - p * r, (q : ℤ) * t - p * s, -p * t)

private lemma validS_cong {H q : ℕ} {p r R s₁ s₂ : ℤ}
    (hq : 0 < q) (hcop : Int.gcd p q = 1)
    (hs₁ : s₁ ∈ ValidS H q p r R) (hs₂ : s₂ ∈ ValidS H q p r R) :
    (q : ℤ) ∣ s₁ - s₂ := by
  have h1 := (mem_filter.mp hs₁).2.1
  have h2 := (mem_filter.mp hs₂).2.1
  have hsub : (q : ℤ) ^ 2 ∣ (s₂ - s₁) * p * (q : ℤ) := by
    have heq : (s₂ - s₁) * p * (q : ℤ) =
        (R - r * p ^ 2 - s₁ * p * (q : ℤ)) - (R - r * p ^ 2 - s₂ * p * (q : ℤ)) := by ring
    rw [heq]
    exact dvd_sub h1 h2
  obtain ⟨k, hk⟩ := hsub
  have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdvd_p : (q : ℤ) ∣ (s₂ - s₁) * p := by
    refine ⟨k, ?_⟩
    have : (q : ℤ) * ((s₂ - s₁) * p) = (q : ℤ) * ((q : ℤ) * k) := by linarith
    exact mul_left_cancel₀ hqne this
  have hcopZ : IsCoprime (q : ℤ) p := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).symm
  have hdvd := hcopZ.dvd_of_dvd_mul_right hdvd_p
  exact dvd_neg.mp (by convert hdvd using 1; ring)

private lemma validS_card_le (H q : ℕ) (p r R : ℤ) (hq : 0 < q) (hcop : Int.gcd p q = 1) :
    (ValidS H q p r R).card ≤ 1 + 4 * H / q ^ 2 := by
  let L : ℕ := 2 * H / q
  let φ : ℤ → ℕ := fun s => ((s + L) / (q : ℤ)).toNat
  have hinj : Set.InjOn φ (ValidS H q p r R : Set ℤ) := by
    intro s₁ hs₁ s₂ hs₂ hfeq
    have hs₁I := mem_Icc.mp (mem_filter.mp hs₁).1
    have hs₂I := mem_Icc.mp (mem_filter.mp hs₂).1
    have hdvd : (q : ℤ) ∣ s₁ - s₂ := validS_cong hq hcop hs₁ hs₂
    have hnn1 : 0 ≤ (s₁ + L) / (q : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    have hnn2 : 0 ≤ (s₂ + L) / (q : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    have hdiv_eq : (s₁ + L) / (q : ℤ) = (s₂ + L) / (q : ℤ) := by
      have := congr_arg (fun n : ℕ => (n : ℤ)) hfeq
      simpa [φ, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2] using this
    obtain ⟨k, hk⟩ := hdvd
    have hmod : (s₁ + L) % (q : ℤ) = (s₂ + L) % (q : ℤ) := by
      have : s₁ + L = (s₂ + L) + (q : ℤ) * k := by linarith
      rw [this, Int.add_mul_emod_self_left]
    have h1 := Int.emod_add_mul_ediv (s₁ + L) (q : ℤ)
    have h2 := Int.emod_add_mul_ediv (s₂ + L) (q : ℤ)
    rw [hdiv_eq, hmod] at h1
    linarith
  have himg : (ValidS H q p r R).image φ ⊆ range (1 + 4 * H / q ^ 2) := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
    have hsI := mem_Icc.mp (mem_filter.mp hs).1
    rw [mem_range]
    have hle1 : (s + L) / (q : ℤ) ≤ ((2 * L : ℕ) : ℤ) / (q : ℤ) :=
      Int.ediv_le_ediv (by exact_mod_cast hq) (by omega)
    have hle2 : 2 * L / q ≤ 4 * H / q ^ 2 := by
      have h1 : 2 * L ≤ 4 * H / q := by
        rw [Nat.le_div_iff_mul_le hq]
        have hdm := Nat.div_mul_le_self (2 * H) q
        show 2 * (2 * H / q) * q ≤ 4 * H
        nlinarith
      calc 2 * L / q ≤ (4 * H / q) / q := Nat.div_le_div_right h1
        _ = 4 * H / (q * q) := Nat.div_div_eq_div_mul _ _ _
        _ = 4 * H / q ^ 2 := by rw [sq]
    have hnn : 0 ≤ (s + L) / (q : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    have h3 : ((s + L) / (q : ℤ)).toNat ≤ 2 * L / q := by
      have hcast : ((2 * L : ℕ) : ℤ) / (q : ℤ) = ((2 * L / q : ℕ) : ℤ) := by norm_cast
      have hle' : (((s + L) / (q : ℤ)).toNat : ℤ) ≤ ((2 * L / q : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hnn, ← hcast]; exact hle1
      exact_mod_cast hle'
    show ((s + L) / (q : ℤ)).toNat < 1 + 4 * H / q ^ 2
    omega
  calc (ValidS H q p r R).card = ((ValidS H q p r R).image φ).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ (range (1 + 4 * H / q ^ 2)).card := card_le_card himg
    _ = 1 + 4 * H / q ^ 2 := card_range _

private lemma s_sum_bound (H q : ℕ) (p r R : ℤ) (hq : 1 ≤ q) (hcop : Int.gcd p q = 1) :
    ∑ s ∈ ValidS H q p r R,
      (Real.sqrt (|((s ^ 2 - 4 * r * ((R - r * p ^ 2 - s * p * q) / (q : ℤ) ^ 2) : ℤ) : ℝ)|))⁻¹ ≤
      16 + 16 * Real.sqrt H / (q : ℝ) ^ 2 := by
  have hqpos : 0 < q := hq
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let ufun : ℤ → ℤ := fun s => 2 * r * p + s * (q : ℤ)
  have hu_inj : Set.InjOn ufun (ValidS H q p r R : Set ℤ) := by
    intro s₁ _ s₂ _ heq
    have hqne : (q : ℤ) ≠ 0 := by exact_mod_cast hqpos.ne'
    have : (s₁ - s₂) * (q : ℤ) = 0 := by simp only [ufun] at heq; linarith
    have := (mul_eq_zero.mp this).resolve_right hqne
    omega
  let U := (ValidS H q p r R).image ufun
  let A : ℝ := (4 * r * R : ℝ)
  let α : ℝ := if 0 ≤ A then Real.sqrt A else 0
  have hα_nn : 0 ≤ α := by
    simp only [α]; split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl]
  let f : ℤ → ℝ := fun u => (q : ℝ) / Real.sqrt (|(u : ℝ) ^ 2 - A|)
  have hsum_eq :
      ∑ s ∈ ValidS H q p r R,
        (Real.sqrt (|((s ^ 2 - 4 * r * ((R - r * p ^ 2 - s * p * q) / (q : ℤ) ^ 2) : ℤ) : ℝ)|))⁻¹ =
      ∑ u ∈ U, f u := by
    rw [sum_image (fun x hx y hy h => hu_inj hx hy h)]
    apply sum_congr rfl
    intro s hs
    have hdvd := (mem_filter.mp hs).2.1
    have hDne := (mem_filter.mp hs).2.2
    let t := (R - r * p ^ 2 - s * p * q) / (q : ℤ) ^ 2
    have ht_eq : t * (q : ℤ) ^ 2 = R - r * p ^ 2 - s * p * q := Int.ediv_mul_cancel hdvd
    have hR_eq : r * p ^ 2 + s * p * q + t * (q : ℤ) ^ 2 = R := by linarith
    have hid : (ufun s) ^ 2 - 4 * r * R = (s ^ 2 - 4 * r * t) * (q : ℤ) ^ 2 :=
      u_sq_sub_eq p q r s t R hR_eq
    have hreal : |((ufun s : ℝ) ^ 2 - A)| = |((s ^ 2 - 4 * r * t : ℤ) : ℝ)| * (q : ℝ) ^ 2 := by
      have h1 : ((ufun s : ℝ) ^ 2 - A) = (((ufun s) ^ 2 - 4 * r * R : ℤ) : ℝ) := by
        simp only [A]; push_cast; ring
      rw [h1, hid]
      push_cast
      rw [abs_mul, abs_pow, abs_of_pos hqR_pos]
    simp only [f]
    rw [hreal, Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq hqR_pos.le]
    have hsqrt_pos : 0 < Real.sqrt (|((s ^ 2 - 4 * r * t : ℤ) : ℝ)|) := by
      apply Real.sqrt_pos.mpr
      have : ((s ^ 2 - 4 * r * t : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hDne
      exact abs_pos.mpr this
    field_simp; rfl
  rw [hsum_eq]
  let Upos := U.filter (fun u => 0 ≤ u)
  let Uneg := U.filter (fun u => ¬ 0 ≤ u)
  rw [← sum_filter_add_sum_filter_not U (fun u => 0 ≤ u)]
  have hUcong : ∀ x ∈ U, ∀ y ∈ U, ((q ^ 2 : ℕ) : ℤ) ∣ x - y := by
    intro x hx y hy
    obtain ⟨s₁, hs₁, rfl⟩ := mem_image.mp hx
    obtain ⟨s₂, hs₂, rfl⟩ := mem_image.mp hy
    obtain ⟨k, hk⟩ := validS_cong hqpos hcop hs₁ hs₂
    refine ⟨k, ?_⟩
    calc ufun s₁ - ufun s₂ = (s₁ - s₂) * (q : ℤ) := by simp only [ufun]; ring
      _ = ((q : ℤ) * k) * (q : ℤ) := by rw [hk]
      _ = ((q ^ 2 : ℕ) : ℤ) * k := by push_cast; ring
  have hf0 : ∀ u ∈ U, 0 ≤ f u := fun _ _ => by positivity
  have hf1 : ∀ u ∈ U, f u ≤ 1 := by
    intro u hu
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hu
    have hdvd := (mem_filter.mp hs).2.1
    have hDne := (mem_filter.mp hs).2.2
    let t := (R - r * p ^ 2 - s * p * q) / (q : ℤ) ^ 2
    have hR_eq : r * p ^ 2 + s * p * q + t * (q : ℤ) ^ 2 = R := by
      have := Int.ediv_mul_cancel hdvd; linarith
    have hid := u_sq_sub_eq p q r s t R hR_eq
    have hD1 : (1 : ℝ) ≤ |((s ^ 2 - 4 * r * t : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |s ^ 2 - 4 * r * t| := Int.one_le_abs hDne
      exact_mod_cast this
    have hreal : |((ufun s : ℝ) ^ 2 - A)| = |((s ^ 2 - 4 * r * t : ℤ) : ℝ)| * (q : ℝ) ^ 2 := by
      have h1 : ((ufun s : ℝ) ^ 2 - A) = (((ufun s) ^ 2 - 4 * r * R : ℤ) : ℝ) := by
        simp only [A]; push_cast; ring
      rw [h1, hid]; push_cast; rw [abs_mul, abs_pow, abs_of_pos hqR_pos]
    simp only [f]
    rw [hreal, Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq hqR_pos.le]
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (|((s ^ 2 - 4 * r * t : ℤ) : ℝ)|) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hD1
    rw [div_le_one (by positivity)]
    nlinarith
  have hUcard : U.card ≤ 1 + 4 * H / q ^ 2 :=
    le_trans card_image_le (validS_card_le H q p r R hqpos hcop)
  let M := 1 + 4 * H / q ^ 2
  have hpos_bound : ∑ u ∈ Upos, f u ≤ 2 + 2 * ((q : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * (1 + ∑ j ∈ Icc 1 M, (1 : ℝ) / j) := by
    apply sum_inv_ap_real Upos (q ^ 2) (by positivity) α (q : ℝ) hqR_pos.le M
      (le_trans (card_filter_le _ _) hUcard)
      (fun x hx y hy => hUcong x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      f (fun x hx => hf0 x (mem_filter.mp hx).1) (fun x hx => hf1 x (mem_filter.mp hx).1)
    intro u hu hge
    have hu_nn : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (mem_filter.mp hu).2
    have hsq_lb : ((u : ℝ) - α) ^ 2 ≤ |(u : ℝ) ^ 2 - A| := by
      by_cases hA : 0 ≤ A
      · have hα_eq : α = Real.sqrt A := if_pos hA
        have hα2 : α ^ 2 = A := by rw [hα_eq, Real.sq_sqrt hA]
        have h1 : (u : ℝ) ^ 2 - A = ((u : ℝ) - α) * ((u : ℝ) + α) := by rw [← hα2]; ring
        rw [h1, abs_mul, show |(u : ℝ) + α| = (u : ℝ) + α from abs_of_nonneg (by linarith)]
        have h2 : |(u : ℝ) - α| ≤ (u : ℝ) + α := abs_le.mpr ⟨by linarith, by linarith⟩
        calc ((u : ℝ) - α) ^ 2 = |(u : ℝ) - α| * |(u : ℝ) - α| := by rw [← sq, sq_abs]
          _ ≤ |(u : ℝ) - α| * ((u : ℝ) + α) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      · have hα_eq : α = 0 := if_neg hA
        rw [hα_eq, sub_zero, abs_of_nonneg (by nlinarith)]
        linarith
    have hrt_lb : |(u : ℝ) - α| ≤ Real.sqrt (|(u : ℝ) ^ 2 - A|) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_lb
    have hpos_dist : 0 < |(u : ℝ) - α| := lt_of_lt_of_le (by positivity) hge
    exact div_le_div_of_nonneg_left hqR_pos.le hpos_dist hrt_lb
  have hneg_bound : ∑ u ∈ Uneg, f u ≤ 2 + 2 * ((q : ℝ) / ((q ^ 2 : ℕ) : ℝ)) * (1 + ∑ j ∈ Icc 1 M, (1 : ℝ) / j) := by
    apply sum_inv_ap_real Uneg (q ^ 2) (by positivity) (-α) (q : ℝ) hqR_pos.le M
      (le_trans (card_filter_le _ _) hUcard)
      (fun x hx y hy => hUcong x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      f (fun x hx => hf0 x (mem_filter.mp hx).1) (fun x hx => hf1 x (mem_filter.mp hx).1)
    intro u hu hge
    have hu_neg : (u : ℝ) < 0 := by exact_mod_cast lt_of_not_ge (mem_filter.mp hu).2
    have hsq_lb : ((u : ℝ) - (-α)) ^ 2 ≤ |(u : ℝ) ^ 2 - A| := by
      by_cases hA : 0 ≤ A
      · have hα_eq : α = Real.sqrt A := if_pos hA
        have hα2 : α ^ 2 = A := by rw [hα_eq, Real.sq_sqrt hA]
        have h1 : (u : ℝ) ^ 2 - A = ((u : ℝ) + α) * ((u : ℝ) - α) := by rw [← hα2]; ring
        rw [sub_neg_eq_add, h1, abs_mul, show |(u : ℝ) - α| = -((u : ℝ) - α) from abs_of_neg (by linarith)]
        have h2 : |(u : ℝ) + α| ≤ -((u : ℝ) - α) := abs_le.mpr ⟨by linarith, by linarith⟩
        calc ((u : ℝ) + α) ^ 2 = |(u : ℝ) + α| * |(u : ℝ) + α| := by rw [← sq, sq_abs]
          _ ≤ |(u : ℝ) + α| * (-((u : ℝ) - α)) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      · have hα_eq : α = 0 := if_neg hA
        rw [hα_eq, neg_zero, sub_zero, abs_of_nonneg (by nlinarith)]
        linarith
    have hrt_lb : |(u : ℝ) - (-α)| ≤ Real.sqrt (|(u : ℝ) ^ 2 - A|) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_lb
    have hpos_dist : 0 < |(u : ℝ) - (-α)| := lt_of_lt_of_le (by positivity) hge
    exact div_le_div_of_nonneg_left hqR_pos.le hpos_dist hrt_lb
  have hM_le : (M : ℝ) ≤ 1 + 4 * (H : ℝ) / (q : ℝ) ^ 2 := by
    have hdiv : ((4 * H / q ^ 2 : ℕ) : ℝ) ≤ 4 * (H : ℝ) / (q : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := Nat.div_mul_le_self (4 * H) (q ^ 2)
      exact_mod_cast this
    simp only [M]; push_cast; linarith
  have hsqrtM : Real.sqrt (M : ℝ) ≤ 1 + 2 * Real.sqrt H / (q : ℝ) := by
    have h1 : Real.sqrt (M : ℝ) ≤ Real.sqrt ((1 + 2 * Real.sqrt H / (q : ℝ)) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hsq : (1 + 2 * Real.sqrt H / (q : ℝ)) ^ 2 =
          1 + 4 * Real.sqrt H / (q : ℝ) + 4 * (H : ℝ) / (q : ℝ) ^ 2 := by
        have hsqH : Real.sqrt (H : ℝ) ^ 2 = (H : ℝ) := Real.sq_sqrt (by positivity)
        field_simp; nlinarith [hsqH]
      have : 0 ≤ 4 * Real.sqrt H / (q : ℝ) := by positivity
      linarith
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hqdiv : (q : ℝ) / ((q ^ 2 : ℕ) : ℝ) = 1 / (q : ℝ) := by
    push_cast; field_simp
  have hinv_le : (1 : ℝ) / (q : ℝ) ≤ 1 := by
    rw [div_le_one hqR_pos]; exact hq1
  have hsumM : ∑ j ∈ Icc 1 M, (1 : ℝ) / j ≤ 2 * Real.sqrt M := sum_inv_le_two_sqrt M
  have htot : ∑ u ∈ Upos, f u + ∑ u ∈ Uneg, f u ≤
      4 + 4 / (q : ℝ) * (1 + 2 * (1 + 2 * Real.sqrt H / (q : ℝ))) := by
    rw [hqdiv] at hpos_bound hneg_bound
    have h1 : 4 * (1 / (q : ℝ)) * (1 + ∑ j ∈ Icc 1 M, (1 : ℝ) / j) ≤
        4 / (q : ℝ) * (1 + 2 * (1 + 2 * Real.sqrt H / (q : ℝ))) := by
      have : 4 * (1 / (q : ℝ)) = 4 / (q : ℝ) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith
  have hexpand : 4 + 4 / (q : ℝ) * (1 + 2 * (1 + 2 * Real.sqrt H / (q : ℝ))) =
      4 + 12 / (q : ℝ) + 16 * Real.sqrt H / (q : ℝ) ^ 2 := by ring
  rw [hexpand] at htot
  have h12 : 12 / (q : ℝ) ≤ 12 := by
    rw [div_le_iff₀ hqR_pos]; linarith
  linarith

/-! ### Part 5: Part A (`|R| ≥ q`) and Part B (`0 < |R| < q`) bounds -/

private lemma partA_R_bound (H q : ℕ) (p r : ℤ) (hq : 1 ≤ q) :
    ∑ R ∈ (ValidR H q p r).filter (fun R => (q : ℤ) ≤ |R|), (|(R : ℝ)|)⁻¹ ≤
      8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ))) := by
  have hqpos : 0 < q := hq
  have hqZpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqpos
  have hqZne : (q : ℤ) ≠ 0 := hqZpos.ne'
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  let S := (ValidR H q p r).filter (fun R => (q : ℤ) ≤ |R|)
  let Spos := S.filter (fun R => 0 < R)
  let Sneg := S.filter (fun R => ¬ 0 < R)
  rw [← sum_filter_add_sum_filter_not S (fun R => 0 < R)]
  have hside : ∀ T : Finset ℤ,
      (∀ R ∈ T, (q : ℤ) ≤ R ∧ R ≤ 4 * (H : ℤ) * (q : ℤ) ^ 2) →
      (∀ x ∈ T, ∀ y ∈ T, (q : ℤ) ∣ x - y) →
      ∑ R ∈ T, (|(R : ℝ)|)⁻¹ ≤ 4 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ))) := by
    intro T hTbd hTcong
    let φ : ℤ → ℕ := fun R => (R / (q : ℤ)).toNat
    have hinj : Set.InjOn φ (T : Set ℤ) := by
      intro x hx y hy hfeq
      have hx0 : 0 ≤ x / (q : ℤ) := Int.ediv_nonneg (by linarith [(hTbd x hx).1]) (by omega)
      have hy0 : 0 ≤ y / (q : ℤ) := Int.ediv_nonneg (by linarith [(hTbd y hy).1]) (by omega)
      have hdiv_eq : x / (q : ℤ) = y / (q : ℤ) := by
        have := congr_arg (fun n : ℕ => (n : ℤ)) hfeq
        simpa [φ, Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0] using this
      obtain ⟨k, hk⟩ := hTcong x hx y hy
      have hmod : x % (q : ℤ) = y % (q : ℤ) := by
        have : x = y + (q : ℤ) * k := by linarith
        rw [this, Int.add_mul_emod_self_left]
      have hx1 := Int.emod_add_mul_ediv x (q : ℤ)
      have hy1 := Int.emod_add_mul_ediv y (q : ℤ)
      rw [hdiv_eq, hmod] at hx1
      linarith
    have himg : T.image φ ⊆ Icc 1 (4 * H * q) := by
      intro m hm
      obtain ⟨R, hR, rfl⟩ := mem_image.mp hm
      obtain ⟨hRlo, hRhi⟩ := hTbd R hR
      rw [mem_Icc]
      have h1 : 1 ≤ R / (q : ℤ) := by
        have := Int.ediv_le_ediv hqZpos hRlo
        rwa [Int.ediv_self hqZne] at this
      have h2 : R / (q : ℤ) ≤ ((4 * H * q : ℕ) : ℤ) := by
        have h4 : 4 * (H : ℤ) * (q : ℤ) ^ 2 = (q : ℤ) * ((4 * H * q : ℕ) : ℤ) := by
          push_cast; ring
        have := Int.ediv_le_ediv hqZpos (h4 ▸ hRhi)
        rwa [Int.mul_ediv_cancel_left _ hqZne] at this
      have hnn : 0 ≤ R / (q : ℤ) := by omega
      have h1' : (1 : ℤ) ≤ ((φ R : ℕ) : ℤ) := by simpa [φ, Int.toNat_of_nonneg hnn] using h1
      have h2' : ((φ R : ℕ) : ℤ) ≤ ((4 * H * q : ℕ) : ℤ) := by
        simpa [φ, Int.toNat_of_nonneg hnn] using h2
      exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
    calc ∑ R ∈ T, (|(R : ℝ)|)⁻¹
        ≤ ∑ R ∈ T, (1 / (q : ℝ)) * ((1 : ℝ) / φ R) := by
          apply sum_le_sum
          intro R hR
          obtain ⟨hRlo, _⟩ := hTbd R hR
          have hRpos : (0 : ℝ) < (R : ℝ) := by
            have : (0 : ℤ) < R := by omega
            exact_mod_cast this
          have h1 : 1 ≤ R / (q : ℤ) := by
            have := Int.ediv_le_ediv hqZpos hRlo
            rwa [Int.ediv_self hqZne] at this
          have hnn : 0 ≤ R / (q : ℤ) := by omega
          have h1' : (1 : ℤ) ≤ ((φ R : ℕ) : ℤ) := by simpa [φ, Int.toNat_of_nonneg hnn] using h1
          have hφ_pos : (0 : ℝ) < (φ R : ℝ) := by
            have : 1 ≤ φ R := by exact_mod_cast h1'
            exact_mod_cast this
          have hmul_le : (q : ℝ) * (φ R : ℝ) ≤ (R : ℝ) := by
            have hle : (q : ℤ) * (R / (q : ℤ)) ≤ R := by
              have hmod : 0 ≤ R % (q : ℤ) := Int.emod_nonneg R hqZne
              have := Int.emod_add_mul_ediv R (q : ℤ)
              linarith
            have : (q : ℤ) * ((φ R : ℕ) : ℤ) ≤ R := by
              simpa [φ, Int.toNat_of_nonneg hnn] using hle
            exact_mod_cast this
          rw [abs_of_pos hRpos]
          calc (R : ℝ)⁻¹ ≤ ((q : ℝ) * (φ R : ℝ))⁻¹ := inv_anti₀ (by positivity) hmul_le
            _ = (1 / (q : ℝ)) * ((1 : ℝ) / φ R) := by ring
      _ = (1 / (q : ℝ)) * ∑ R ∈ T, (1 : ℝ) / φ R := by rw [mul_sum]
      _ = (1 / (q : ℝ)) * ∑ m ∈ T.image φ, (1 : ℝ) / m := by
          congr 1; exact (sum_image (f := fun m : ℕ => (1 : ℝ) / m) (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ (1 / (q : ℝ)) * ∑ m ∈ Icc 1 (4 * H * q), (1 : ℝ) / m :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity))
            (by positivity)
      _ ≤ (1 / (q : ℝ)) * (4 * Real.sqrt (Real.sqrt ((4 * H * q : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_inv_le_four_qroot (4 * H * q)) (by positivity)
      _ = 4 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ))) := by
          push_cast; ring
  have hScong : ∀ x ∈ S, ∀ y ∈ S, (q : ℤ) ∣ x - y := by
    intro x hx y hy
    have h1 := (mem_filter.mp (mem_filter.mp hx).1).2.2
    have h2 := (mem_filter.mp (mem_filter.mp hy).1).2.2
    have hsub : x - y = (x - r * p ^ 2) - (y - r * p ^ 2) := by ring
    rw [hsub]
    exact dvd_sub h1 h2
  have h1 : ∑ R ∈ Spos, (|(R : ℝ)|)⁻¹ ≤ 4 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ))) := by
    apply hside Spos
    · intro R hR
      have hpos := (mem_filter.mp hR).2
      have hS := (mem_filter.mp hR).1
      have hge := (mem_filter.mp hS).2
      have hI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hS).1).1
      have habs : |R| = R := abs_of_pos hpos
      exact ⟨by omega, hI.2⟩
    · intro x hx y hy; exact hScong x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  have h2 : ∑ R ∈ Sneg, (|(R : ℝ)|)⁻¹ ≤ 4 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ))) := by
    let T := Sneg.image (fun R : ℤ => -R)
    have hTeq : ∑ R ∈ Sneg, (|(R : ℝ)|)⁻¹ = ∑ R ∈ T, (|(R : ℝ)|)⁻¹ := by
      rw [sum_image (fun x _ y _ h => neg_inj.mp h)]
      apply sum_congr rfl; intro R _; simp
    rw [hTeq]
    apply hside T
    · intro R hR
      obtain ⟨R', hR', rfl⟩ := mem_image.mp hR
      have hnp := (mem_filter.mp hR').2
      have hS := (mem_filter.mp hR').1
      have hge := (mem_filter.mp hS).2
      have hne := (mem_filter.mp (mem_filter.mp hS).1).2.1
      have hI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hS).1).1
      have habs : |R'| = -R' := abs_of_neg (by omega)
      exact ⟨by omega, by omega⟩
    · intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
      have h := hScong y' (mem_filter.mp hy').1 x' (mem_filter.mp hx').1
      have hsub : -x' - -y' = y' - x' := by ring
      rwa [hsub]
  change ∑ R ∈ Spos, (|(R : ℝ)|)⁻¹ + ∑ R ∈ Sneg, (|(R : ℝ)|)⁻¹ ≤ _
  have hring : 4 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ))) +
      4 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ))) =
      8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ))) := by ring
  linarith

private lemma partB_rR_bound (H q : ℕ) (p : ℤ) (hq : 1 ≤ q) (hqH : q ≤ H)
    (hcop : Int.gcd p q = 1) :
    ∑ r ∈ Validr H q, ∑ R ∈ (ValidR H q p r).filter (fun R => ¬ (q : ℤ) ≤ |R|), (|(R : ℝ)|)⁻¹ ≤
      12 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * Real.sqrt ((H : ℝ) / (q : ℝ)) := by
  have hqpos : 0 < q := hq
  have hqZpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqpos
  have hqZne : (q : ℤ) ≠ 0 := hqZpos.ne'
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  let M : ℕ := H / q
  have hMpos : 1 ≤ M := Nat.div_pos hqH hqpos
  have hM_le_div : (M : ℝ) ≤ (H : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hqR_pos]
    exact_mod_cast Nat.div_mul_le_self H q
  let g : ℤ → ℝ := fun r =>
    let a : ℤ := (r * p ^ 2) % (q : ℤ)
    if a = 0 then 0
    else ((a : ℝ))⁻¹ + ((((q : ℤ) - a : ℤ) : ℝ))⁻¹
  have hinner_two : ∀ r : ℤ,
      ∑ R ∈ (ValidR H q p r).filter (fun R => ¬ (q : ℤ) ≤ |R|), (|(R : ℝ)|)⁻¹ ≤ g r := by
    intro r
    let a : ℤ := (r * p ^ 2) % (q : ℤ)
    have ha_nn : 0 ≤ a := Int.emod_nonneg _ hqZne
    have ha_lt : a < (q : ℤ) := Int.emod_lt_of_pos _ hqZpos
    let T := (ValidR H q p r).filter (fun R => ¬ (q : ℤ) ≤ |R|)
    change ∑ R ∈ T, (|(R : ℝ)|)⁻¹ ≤ if a = 0 then 0 else ((a : ℝ))⁻¹ + ((((q : ℤ) - a : ℤ) : ℝ))⁻¹
    by_cases ha0 : a = 0
    · rw [if_pos ha0]
      have hTe : T = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro R hR
        have hlt : |R| < (q : ℤ) := not_le.mp (mem_filter.mp hR).2
        have hne : R ≠ 0 := (mem_filter.mp (mem_filter.mp hR).1).2.1
        have hdvd : (q : ℤ) ∣ R - r * p ^ 2 := (mem_filter.mp (mem_filter.mp hR).1).2.2
        have hdvd2 : (q : ℤ) ∣ r * p ^ 2 := Int.dvd_of_emod_eq_zero ha0
        have hdvdR : (q : ℤ) ∣ R := by
          have := dvd_add hdvd hdvd2
          simpa using this
        obtain ⟨k, hk⟩ := hdvdR
        have hk0 : k ≠ 0 := fun h => hne (by rw [hk, h, mul_zero])
        have h1 : 1 ≤ |k| := Int.one_le_abs hk0
        have h2 : |R| = (q : ℤ) * |k| := by rw [hk, abs_mul, abs_of_pos hqZpos]
        nlinarith
      rw [hTe, sum_empty]
    · rw [if_neg ha0]
      have hsub : T ⊆ {a, a - (q : ℤ)} := by
        intro R hR
        rw [mem_insert, mem_singleton]
        have hlt : |R| < (q : ℤ) := not_le.mp (mem_filter.mp hR).2
        have hRabs := abs_lt.mp hlt
        have hne : R ≠ 0 := (mem_filter.mp (mem_filter.mp hR).1).2.1
        have hdvd : (q : ℤ) ∣ R - r * p ^ 2 := (mem_filter.mp (mem_filter.mp hR).1).2.2
        have hmod : R % (q : ℤ) = a := by
          obtain ⟨k, hk⟩ := hdvd
          have : R = r * p ^ 2 + (q : ℤ) * k := by linarith
          rw [this, Int.add_mul_emod_self_left]
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · right
          have h1 : R + (q : ℤ) = (R + (q : ℤ)) % (q : ℤ) :=
            (Int.emod_eq_of_lt (by omega) (by omega)).symm
          rw [Int.add_emod_right, hmod] at h1
          linarith
        · left
          have h1 : R = R % (q : ℤ) := (Int.emod_eq_of_lt (by omega) (by omega)).symm
          rw [hmod] at h1
          exact h1
      have hane : a ≠ a - (q : ℤ) := by omega
      calc ∑ R ∈ T, (|(R : ℝ)|)⁻¹
          ≤ ∑ R ∈ ({a, a - (q : ℤ)} : Finset ℤ), (|(R : ℝ)|)⁻¹ :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (|(a : ℝ)|)⁻¹ + (|((a - (q : ℤ) : ℤ) : ℝ)|)⁻¹ := by
            rw [sum_pair hane]
        _ = ((a : ℝ))⁻¹ + ((((q : ℤ) - a : ℤ) : ℝ))⁻¹ := by
            have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
            have hqa_pos : (0 : ℝ) < (((q : ℤ) - a : ℤ) : ℝ) := by
              exact_mod_cast (show 0 < (q : ℤ) - a by omega)
            rw [abs_of_pos ha_pos]
            congr 1
            have : ((a - (q : ℤ) : ℤ) : ℝ) = -((((q : ℤ) - a : ℤ) : ℝ)) := by push_cast; ring
            rw [this, abs_neg, abs_of_pos hqa_pos]
  have hg_nn : ∀ r, 0 ≤ g r := by
    intro r
    dsimp only [g]
    split_ifs with h0
    · exact le_rfl
    · have ha_nn : 0 ≤ (r * p ^ 2) % (q : ℤ) := Int.emod_nonneg _ hqZne
      have ha_lt : (r * p ^ 2) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hqZpos
      have h1 : (0 : ℝ) ≤ (((r * p ^ 2) % (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast ha_nn
      have h2 : (0 : ℝ) ≤ ((((q : ℤ) - (r * p ^ 2) % (q : ℤ) : ℤ) : ℝ)) := by
        exact_mod_cast (show 0 ≤ (q : ℤ) - (r * p ^ 2) % (q : ℤ) by omega)
      positivity
  have hblock : ∀ (B : Finset ℤ), B.card ≤ M →
      (∀ x ∈ B, ∀ y ∈ B, |x - y| < (q : ℤ)) →
      ∑ r ∈ B, g r ≤ 2 * (1 + 2 * Real.sqrt M) := by
    intro B hBcard hBdiam
    let B' := B.filter (fun r => (r * p ^ 2) % (q : ℤ) ≠ 0)
    have hsumB : ∑ r ∈ B, g r =
        ∑ r ∈ B', ((((r * p ^ 2) % (q : ℤ)).toNat : ℝ))⁻¹ +
        ∑ r ∈ B', ((((q : ℤ) - (r * p ^ 2) % (q : ℤ)).toNat : ℝ))⁻¹ := by
      rw [← sum_add_distrib, ← sum_filter_add_sum_filter_not B (fun r => (r * p ^ 2) % (q : ℤ) ≠ 0)]
      have hzero : ∑ r ∈ B.filter (fun r => ¬ (r * p ^ 2) % (q : ℤ) ≠ 0), g r = 0 := by
        apply sum_eq_zero
        intro r hr
        have h0 : (r * p ^ 2) % (q : ℤ) = 0 := not_not.mp (mem_filter.mp hr).2
        dsimp only [g]
        rw [if_pos h0]
      rw [hzero, add_zero]
      apply sum_congr rfl
      intro r hr
      have hne := (mem_filter.mp hr).2
      have ha_nn : 0 ≤ (r * p ^ 2) % (q : ℤ) := Int.emod_nonneg _ hqZne
      have ha_lt : (r * p ^ 2) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hqZpos
      dsimp only [g]
      rw [if_neg hne]
      have h1 : ((((r * p ^ 2) % (q : ℤ)).toNat : ℕ) : ℝ) = (((r * p ^ 2) % (q : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg ha_nn
      have h2 : ((((q : ℤ) - (r * p ^ 2) % (q : ℤ)).toNat : ℕ) : ℝ) =
          ((((q : ℤ) - (r * p ^ 2) % (q : ℤ) : ℤ) : ℝ)) := by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ (q : ℤ) - (r * p ^ 2) % (q : ℤ) by omega)
      rw [h1, h2]
    rw [hsumB]
    have hmod_inj : Set.InjOn (fun r : ℤ => (r * p ^ 2) % (q : ℤ)) (B' : Set ℤ) := by
      intro x hx y hy heq
      dsimp only at heq
      have hdvd : (q : ℤ) ∣ (x - y) * p ^ 2 := by
        have h1 := Int.dvd_of_emod_eq_zero (show (x * p ^ 2 - y * p ^ 2) % (q : ℤ) = 0 by
          rw [Int.sub_emod, heq, sub_self, Int.zero_emod])
        convert h1 using 1; ring
      have hcopZ : IsCoprime (q : ℤ) (p ^ 2) := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).symm.pow_right
      have hdvd_xy : (q : ℤ) ∣ x - y := hcopZ.dvd_of_dvd_mul_right hdvd
      have hdiam := hBdiam x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      by_contra hne
      obtain ⟨k, hk⟩ := hdvd_xy
      have hk0 : k ≠ 0 := fun h => hne (by linarith [show x - y = 0 by rw [hk, h, mul_zero]])
      have h1 : 1 ≤ |k| := Int.one_le_abs hk0
      have h2 : |x - y| = (q : ℤ) * |k| := by rw [hk, abs_mul, abs_of_pos hqZpos]
      nlinarith
    let φ₁ : ℤ → ℕ := fun r => ((r * p ^ 2) % (q : ℤ)).toNat
    let φ₂ : ℤ → ℕ := fun r => ((q : ℤ) - (r * p ^ 2) % (q : ℤ)).toNat
    have hinj₁ : Set.InjOn φ₁ (B' : Set ℤ) := by
      intro x hx y hy heq
      apply hmod_inj hx hy
      have hx_nn := Int.emod_nonneg (x * p ^ 2) hqZne
      have hy_nn := Int.emod_nonneg (y * p ^ 2) hqZne
      have := congr_arg (fun n : ℕ => (n : ℤ)) heq
      simpa [φ₁, Int.toNat_of_nonneg hx_nn, Int.toNat_of_nonneg hy_nn] using this
    have hinj₂ : Set.InjOn φ₂ (B' : Set ℤ) := by
      intro x hx y hy heq
      apply hmod_inj hx hy
      have hx_lt := Int.emod_lt_of_pos (x * p ^ 2) hqZpos
      have hy_lt := Int.emod_lt_of_pos (y * p ^ 2) hqZpos
      have := congr_arg (fun n : ℕ => (n : ℤ)) heq
      have h1 : (q : ℤ) - (x * p ^ 2) % (q : ℤ) = (q : ℤ) - (y * p ^ 2) % (q : ℤ) := by
        simpa [φ₂, Int.toNat_of_nonneg (by omega : 0 ≤ (q : ℤ) - (x * p ^ 2) % (q : ℤ)),
          Int.toNat_of_nonneg (by omega : 0 ≤ (q : ℤ) - (y * p ^ 2) % (q : ℤ))] using this
      dsimp only
      omega
    have h0₁ : 0 ∉ B'.image φ₁ := by
      intro hm
      obtain ⟨r, hr, hr0⟩ := mem_image.mp hm
      have hne := (mem_filter.mp hr).2
      have hnn := Int.emod_nonneg (r * p ^ 2) hqZne
      have : (r * p ^ 2) % (q : ℤ) = 0 := by
        have := congr_arg (fun n : ℕ => (n : ℤ)) hr0
        simpa [φ₁, Int.toNat_of_nonneg hnn] using this
      exact hne this
    have h0₂ : 0 ∉ B'.image φ₂ := by
      intro hm
      obtain ⟨r, hr, hr0⟩ := mem_image.mp hm
      have hlt := Int.emod_lt_of_pos (r * p ^ 2) hqZpos
      have : (q : ℤ) - (r * p ^ 2) % (q : ℤ) = 0 := by
        have := congr_arg (fun n : ℕ => (n : ℤ)) hr0
        simpa [φ₂, Int.toNat_of_nonneg (by omega : 0 ≤ (q : ℤ) - (r * p ^ 2) % (q : ℤ))] using this
      omega
    have hB'card : B'.card ≤ M := le_trans (card_filter_le _ _) hBcard
    have hs1 : ∑ r ∈ B', ((φ₁ r : ℝ))⁻¹ ≤ 1 + 2 * Real.sqrt M := by
      have heq : ∑ r ∈ B', ((φ₁ r : ℝ))⁻¹ = ∑ a ∈ B'.image φ₁, (1 : ℝ) / a := by
        rw [sum_image (fun x hx y hy h => hinj₁ hx hy h)]
        apply sum_congr rfl; intro r _; simp [one_div]
      rw [heq]
      linarith [sum_inv_rearr (B'.image φ₁) h0₁ M (le_trans card_image_le hB'card),
        sum_inv_le_two_sqrt M]
    have hs2 : ∑ r ∈ B', ((φ₂ r : ℝ))⁻¹ ≤ 1 + 2 * Real.sqrt M := by
      have heq : ∑ r ∈ B', ((φ₂ r : ℝ))⁻¹ = ∑ a ∈ B'.image φ₂, (1 : ℝ) / a := by
        rw [sum_image (fun x hx y hy h => hinj₂ hx hy h)]
        apply sum_congr rfl; intro r _; simp [one_div]
      rw [heq]
      linarith [sum_inv_rearr (B'.image φ₂) h0₂ M (le_trans card_image_le hB'card),
        sum_inv_le_two_sqrt M]
    linarith
  have hpos_M : ∑ r ∈ Icc (1 : ℤ) (M : ℤ), g r ≤
      ((M / q + 1 : ℕ) : ℝ) * (2 * (1 + 2 * Real.sqrt M)) := by
    let Blk (b : ℕ) : Finset ℤ :=
      (Icc (1 : ℤ) (M : ℤ)).filter (fun r => ((r - 1) / (q : ℤ)).toNat = b)
    have hsub : Icc (1 : ℤ) (M : ℤ) ⊆ (range (M / q + 1)).biUnion Blk := by
      intro r hr
      rw [mem_Icc] at hr
      rw [mem_biUnion]
      let b := ((r - 1) / (q : ℤ)).toNat
      refine ⟨b, mem_range.mpr ?_, mem_filter.mpr ⟨mem_Icc.mpr hr, rfl⟩⟩
      have hnn : 0 ≤ (r - 1) / (q : ℤ) := Int.ediv_nonneg (by omega) (by omega)
      have h1 : (r - 1) / (q : ℤ) ≤ (M : ℤ) / (q : ℤ) :=
        Int.ediv_le_ediv hqZpos (by omega)
      have h3 : (M : ℤ) / (q : ℤ) = ((M / q : ℕ) : ℤ) := by norm_cast
      have hle : (b : ℤ) ≤ ((M / q : ℕ) : ℤ) := by
        have hb_eq : (b : ℤ) = (r - 1) / (q : ℤ) := Int.toNat_of_nonneg hnn
        rw [hb_eq, ← h3]
        exact h1
      have hleN : b ≤ M / q := by exact_mod_cast hle
      omega
    calc ∑ r ∈ Icc (1 : ℤ) (M : ℤ), g r
        ≤ ∑ r ∈ (range (M / q + 1)).biUnion Blk, g r :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hg_nn _)
      _ ≤ ∑ b ∈ range (M / q + 1), ∑ r ∈ Blk b, g r :=
          sum_biUnion_le_of_nonneg _ _ _ hg_nn
      _ ≤ ∑ _b ∈ range (M / q + 1), (2 * (1 + 2 * Real.sqrt M)) := by
          apply sum_le_sum
          intro b _
          apply hblock (Blk b)
          · calc (Blk b).card ≤ (Icc (1 : ℤ) (M : ℤ)).card := card_filter_le _ _
              _ = M := by rw [Int.card_Icc]; omega
          · intro x hx y hy
            have hxI := mem_Icc.mp (mem_filter.mp hx).1
            have hyI := mem_Icc.mp (mem_filter.mp hy).1
            have hxb := (mem_filter.mp hx).2
            have hyb := (mem_filter.mp hy).2
            have hxnn : 0 ≤ (x - 1) / (q : ℤ) := Int.ediv_nonneg (by omega) (by omega)
            have hynn : 0 ≤ (y - 1) / (q : ℤ) := Int.ediv_nonneg (by omega) (by omega)
            have hdiv : (x - 1) / (q : ℤ) = (y - 1) / (q : ℤ) := by
              have := congr_arg (fun n : ℕ => (n : ℤ)) (hxb.trans hyb.symm)
              simpa [Int.toNat_of_nonneg hxnn, Int.toNat_of_nonneg hynn] using this
            have hx1 := Int.emod_add_mul_ediv (x - 1) (q : ℤ)
            have hy1 := Int.emod_add_mul_ediv (y - 1) (q : ℤ)
            have hx_m1 := Int.emod_nonneg (x - 1) hqZne
            have hx_m2 := Int.emod_lt_of_pos (x - 1) hqZpos
            have hy_m1 := Int.emod_nonneg (y - 1) hqZne
            have hy_m2 := Int.emod_lt_of_pos (y - 1) hqZpos
            have hdiff : x - y = (x - 1) % (q : ℤ) - (y - 1) % (q : ℤ) := by
              rw [hdiv] at hx1; linarith
            rw [hdiff, abs_lt]
            omega
      _ = ((M / q + 1 : ℕ) : ℝ) * (2 * (1 + 2 * Real.sqrt M)) := by
          rw [sum_const, card_range, nsmul_eq_mul]
  have hneg_M : ∑ r ∈ Icc (-(M : ℤ)) (-1 : ℤ), g r ≤
      ((M / q + 1 : ℕ) : ℝ) * (2 * (1 + 2 * Real.sqrt M)) := by
    have hge : ∀ r : ℤ, g (-r) = g r := by
      intro r
      dsimp only [g]
      have hneg_mul : (-r) * p ^ 2 = -(r * p ^ 2) := by ring
      rw [hneg_mul]
      by_cases h0 : (r * p ^ 2) % (q : ℤ) = 0
      · have h0' : (-(r * p ^ 2)) % (q : ℤ) = 0 :=
          Int.emod_eq_zero_of_dvd (dvd_neg.mpr (Int.dvd_of_emod_eq_zero h0))
        rw [if_pos h0', if_pos h0]
      · have hne' : (-(r * p ^ 2)) % (q : ℤ) ≠ 0 := by
          intro h
          exact h0 (Int.emod_eq_zero_of_dvd (dvd_neg.mp (Int.dvd_of_emod_eq_zero h)))
        rw [if_neg hne', if_neg h0]
        have hmod_neg : (-(r * p ^ 2)) % (q : ℤ) = (q : ℤ) - (r * p ^ 2) % (q : ℤ) := by
          have ha_nn := Int.emod_nonneg (r * p ^ 2) hqZne
          have ha_lt := Int.emod_lt_of_pos (r * p ^ 2) hqZpos
          have hdiv := Int.emod_add_mul_ediv (r * p ^ 2) (q : ℤ)
          have heq : -(r * p ^ 2) = ((q : ℤ) - (r * p ^ 2) % (q : ℤ)) +
              (q : ℤ) * (-((r * p ^ 2) / (q : ℤ)) - 1) := by linarith
          rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hmod_neg]
        have hsub_eq : (q : ℤ) - ((q : ℤ) - (r * p ^ 2) % (q : ℤ)) = (r * p ^ 2) % (q : ℤ) := by ring
        rw [hsub_eq, add_comm]
    have heq : ∑ r ∈ Icc (-(M : ℤ)) (-1 : ℤ), g r = ∑ r ∈ Icc (1 : ℤ) (M : ℤ), g (-r) := by
      have himg : (Icc (1 : ℤ) (M : ℤ)).image (fun r : ℤ => -r) = Icc (-(M : ℤ)) (-1 : ℤ) := by
        ext x; simp only [mem_image, mem_Icc]
        constructor
        · rintro ⟨r, ⟨h1, h2⟩, rfl⟩; omega
        · intro ⟨h1, h2⟩; exact ⟨-x, ⟨by omega, by omega⟩, by omega⟩
      rw [← himg, sum_image (fun x _ y _ h => neg_inj.mp h)]
    rw [heq]
    simp_rw [hge]
    exact hpos_M
  have hr_sub : Validr H q ⊆ Icc (-(M : ℤ)) (-1 : ℤ) ∪ Icc (1 : ℤ) (M : ℤ) := by
    intro r hr
    rw [Validr, mem_filter, mem_Icc] at hr
    rw [mem_union, mem_Icc, mem_Icc]
    rcases lt_or_gt_of_ne hr.2 with hneg | hpos
    · left; omega
    · right; omega
  have htot : ∑ r ∈ Validr H q, g r ≤
      4 * ((M / q + 1 : ℕ) : ℝ) * (1 + 2 * Real.sqrt M) := by
    calc ∑ r ∈ Validr H q, g r
        ≤ ∑ r ∈ Icc (-(M : ℤ)) (-1 : ℤ) ∪ Icc (1 : ℤ) (M : ℤ), g r :=
          sum_le_sum_of_subset_of_nonneg hr_sub (fun _ _ _ => hg_nn _)
      _ ≤ ∑ r ∈ Icc (-(M : ℤ)) (-1 : ℤ), g r + ∑ r ∈ Icc (1 : ℤ) (M : ℤ), g r :=
          sum_union_le_of_nonneg _ _ g hg_nn
      _ ≤ _ := by linarith
  have h1 : ((M / q + 1 : ℕ) : ℝ) ≤ 1 + (H : ℝ) / (q : ℝ) ^ 2 := by
    have hd : M / q ≤ H / q ^ 2 := by
      simp only [M, Nat.div_div_eq_div_mul, sq]; exact le_rfl
    have hdiv : ((H / q ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) / (q : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self H (q ^ 2)
    have hcast : ((M / q : ℕ) : ℝ) ≤ ((H / q ^ 2 : ℕ) : ℝ) := by exact_mod_cast hd
    push_cast; linarith
  have h2 : 1 + 2 * Real.sqrt (M : ℝ) ≤ 3 * Real.sqrt ((H : ℝ) / (q : ℝ)) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMpos
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM1
    have hsq2 : Real.sqrt (M : ℝ) ≤ Real.sqrt ((H : ℝ) / (q : ℝ)) :=
      Real.sqrt_le_sqrt hM_le_div
    linarith
  calc ∑ r ∈ Validr H q, ∑ R ∈ (ValidR H q p r).filter (fun R => ¬ (q : ℤ) ≤ |R|), (|(R : ℝ)|)⁻¹
      ≤ ∑ r ∈ Validr H q, g r := sum_le_sum (fun r _ => hinner_two r)
    _ ≤ 4 * ((M / q + 1 : ℕ) : ℝ) * (1 + 2 * Real.sqrt M) := htot
    _ ≤ 4 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * (3 * Real.sqrt ((H : ℝ) / (q : ℝ))) := by
        gcongr
    _ = 12 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * Real.sqrt ((H : ℝ) / (q : ℝ)) := by ring

/-! ### Part 6: Assemble Piece 1, Piece 2, and full `H2` -/

private lemma piece1_subset_img (H : ℕ) :
    (cubics H).filter (fun v => v.2.2.2 ≠ 0 ∧
        ∃ p q : ℤ, 0 < q ∧ p ≠ 0 ∧ |p| ≤ q ∧ Int.gcd p q = 1 ∧
          v.1 * p ^ 3 + v.2.1 * p ^ 2 * q + v.2.2.1 * p * q ^ 2 + v.2.2.2 * q ^ 3 = 0) ⊆
    (Icc 1 H).biUnion (fun q =>
      (ValidP q).biUnion (fun p =>
        (Validr H q).biUnion (fun r =>
          (ValidR H q p r).biUnion (fun R =>
            (ValidS H q p r R).image (fun s => mkCubic q p r R s))))) := by
    intro v hv
    rw [mem_filter] at hv
    obtain ⟨hv_cub, hvd0, p, q, hqpos, hp0, hpq, hgcd, hroot⟩ := hv
    unfold cubics at hv_cub
    rw [mem_filter, mem_product, mem_product, mem_product] at hv_cub
    obtain ⟨⟨haI, hbI, hcI, hdI⟩, hva0, hdisc⟩ := hv_cub
    have haB : |v.1| ≤ (H : ℤ) := abs_le.mpr (mem_Icc.mp haI)
    have hbB : |v.2.1| ≤ (H : ℤ) := abs_le.mpr (mem_Icc.mp hbI)
    have hcB : |v.2.2.1| ≤ (H : ℤ) := abs_le.mpr (mem_Icc.mp hcI)
    have hdB : |v.2.2.2| ≤ (H : ℤ) := abs_le.mpr (mem_Icc.mp hdI)
    have hcop : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
    obtain ⟨r, s, t, ha_eq, hb_eq, hc_eq, hd_eq⟩ := factor_of_primitive_root hqpos hcop hroot
    have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at ha_eq; exact hva0 ha_eq
    have ht0 : t ≠ 0 := by intro h; rw [h, mul_zero] at hd_eq; exact hvd0 hd_eq
    let qN : ℕ := q.toNat
    have hqN_eq : (qN : ℤ) = q := Int.toNat_of_nonneg (by omega)
    have hqN_ge1 : 1 ≤ qN := by omega
    have hqN_leH : qN ≤ H := by
      have h1 : q * |r| = |v.1| := by
        rw [ha_eq, abs_mul, abs_of_pos hqpos]
      have h2 : 1 ≤ |r| := Int.one_le_abs hr0
      have h3 : q ≤ |v.1| := by nlinarith
      omega
    have hr_bd : |r| ≤ ((H / qN : ℕ) : ℤ) := by
      have h1 : (qN : ℤ) * |r| = |v.1| := by rw [hqN_eq, ha_eq, abs_mul, abs_of_pos hqpos]
      have h2 : |r| ≤ |v.1| / (qN : ℤ) := by
        rw [Int.le_ediv_iff_mul_le (by omega)]
        rw [mul_comm]; exact h1.le
      have h3 : |v.1| / (qN : ℤ) ≤ (H : ℤ) / (qN : ℤ) :=
        Int.ediv_le_ediv (by omega) haB
      have h4 : (H : ℤ) / (qN : ℤ) = ((H / qN : ℕ) : ℤ) := by norm_cast
      linarith
    have hs_bd : |s| ≤ ((2 * H / qN : ℕ) : ℤ) := by
      have h1 : (qN : ℤ) * |s| ≤ 2 * (H : ℤ) := by
        have hqs : (qN : ℤ) * s = v.2.1 + p * r := by rw [hqN_eq, hb_eq]; ring
        have h2 : (qN : ℤ) * |s| = |v.2.1 + p * r| := by
          rw [← abs_of_pos (by omega : (0 : ℤ) < qN), ← abs_mul, hqs]
        have h3 : |p * r| ≤ (H : ℤ) := by
          rw [abs_mul]
          have hqr : q * |r| ≤ (H : ℤ) := by
            rw [← abs_of_pos hqpos, ← abs_mul, ← ha_eq]; exact haB
          nlinarith [abs_nonneg r]
        have h4 := abs_add_le v.2.1 (p * r)
        linarith
      have h2 : |s| ≤ (2 * (H : ℤ)) / (qN : ℤ) := by
        rw [Int.le_ediv_iff_mul_le (by omega)]
        rw [mul_comm]; exact h1
      have h3 : (2 * (H : ℤ)) / (qN : ℤ) = ((2 * H / qN : ℕ) : ℤ) := by norm_cast
      linarith
    have ht_bd : |t| ≤ (H : ℤ) := by
      have h1 : |p| * |t| = |v.2.2.2| := by rw [hd_eq, abs_mul, abs_neg]
      have h2 : 1 ≤ |p| := Int.one_le_abs hp0
      nlinarith [abs_nonneg t]
    let R : ℤ := r * p ^ 2 + s * p * q + t * q ^ 2
    have hR_bd : |R| ≤ 4 * (H : ℤ) * (qN : ℤ) ^ 2 := by
      have h1 : |r * p ^ 2| ≤ (H : ℤ) * (qN : ℤ) := by
        rw [abs_mul, abs_pow, hqN_eq]
        have hqr : q * |r| ≤ (H : ℤ) := by
          rw [← abs_of_pos hqpos, ← abs_mul, ← ha_eq]; exact haB
        have hp2 : |p| ^ 2 ≤ q ^ 2 := sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hqpos]; exact hpq)
        calc |r| * |p| ^ 2 ≤ |r| * q ^ 2 := mul_le_mul_of_nonneg_left hp2 (abs_nonneg r)
          _ = (q * |r|) * q := by ring
          _ ≤ (H : ℤ) * q := mul_le_mul_of_nonneg_right hqr hqpos.le
      have h2 : |s * p * q| ≤ 2 * (H : ℤ) * (qN : ℤ) := by
        rw [abs_mul, abs_mul, abs_of_pos hqpos, hqN_eq]
        have hqs : q * |s| ≤ 2 * (H : ℤ) := by
          have hdm := Nat.div_mul_le_self (2 * H) qN
          have h3 : (qN : ℤ) * ((2 * H / qN : ℕ) : ℤ) ≤ 2 * (H : ℤ) := by
            rw [mul_comm]; exact_mod_cast hdm
          rw [← hqN_eq]
          exact le_trans (mul_le_mul_of_nonneg_left hs_bd (by omega)) h3
        calc |s| * |p| * q ≤ |s| * q * q :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpq (abs_nonneg s)) hqpos.le
          _ = (q * |s|) * q := by ring
          _ ≤ 2 * (H : ℤ) * q := mul_le_mul_of_nonneg_right hqs hqpos.le
      have h3 : |t * q ^ 2| ≤ (H : ℤ) * (qN : ℤ) ^ 2 := by
        rw [abs_mul, abs_pow, abs_of_pos hqpos, hqN_eq]
        exact mul_le_mul_of_nonneg_right ht_bd (by positivity)
      have hHq : (H : ℤ) * (qN : ℤ) ≤ (H : ℤ) * (qN : ℤ) ^ 2 := by
        have hqle : (qN : ℤ) ≤ (qN : ℤ) ^ 2 := by
          have : (1 : ℤ) ≤ (qN : ℤ) := by omega
          nlinarith
        exact mul_le_mul_of_nonneg_left hqle (Int.natCast_nonneg H)
      have htri := abs_add_le (r * p ^ 2 + s * p * q) (t * q ^ 2)
      have htri2 := abs_add_le (r * p ^ 2) (s * p * q)
      show |r * p ^ 2 + s * p * q + t * q ^ 2| ≤ 4 * (H : ℤ) * (qN : ℤ) ^ 2
      linarith only [htri, htri2, h1, h2, h3, hHq]
    have hdisc_eq : disc v.1 v.2.1 v.2.2.1 v.2.2.2 = (s ^ 2 - 4 * r * t) * R ^ 2 := by
      rw [ha_eq, hb_eq, hc_eq, hd_eq]; exact disc_factored p q r s t
    have hR0 : R ≠ 0 := by intro h; rw [hdisc_eq, h] at hdisc; simp at hdisc
    have hD0 : s ^ 2 - 4 * r * t ≠ 0 := by intro h; rw [hdisc_eq, h] at hdisc; simp at hdisc
    have hRdvd : (qN : ℤ) ∣ R - r * p ^ 2 := ⟨s * p + t * q, by rw [hqN_eq]; simp only [R]; ring⟩
    have hSdvd : (qN : ℤ) ^ 2 ∣ R - r * p ^ 2 - s * p * qN :=
      ⟨t, by rw [hqN_eq]; simp only [R]; ring⟩
    have ht_div : (R - r * p ^ 2 - s * p * (qN : ℤ)) / (qN : ℤ) ^ 2 = t := by
      have h1 : R - r * p ^ 2 - s * p * (qN : ℤ) = (qN : ℤ) ^ 2 * t := by
        rw [hqN_eq]; simp only [R]; ring
      rw [h1, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (by omega))]
    rw [mem_biUnion]
    refine ⟨qN, mem_Icc.mpr ⟨hqN_ge1, hqN_leH⟩, mem_biUnion.mpr ⟨p, ?_, mem_biUnion.mpr ⟨r, ?_,
      mem_biUnion.mpr ⟨R, ?_, mem_image.mpr ⟨s, ?_, ?_⟩⟩⟩⟩⟩
    · rw [ValidP, mem_filter, mem_Icc]
      have hpI := abs_le.mp hpq
      exact ⟨⟨by omega, by omega⟩, hp0, by rw [← hqN_eq] at hgcd; simpa using hgcd⟩
    · rw [Validr, mem_filter, mem_Icc]
      exact ⟨abs_le.mp hr_bd, hr0⟩
    · rw [ValidR, mem_filter, mem_Icc]
      exact ⟨abs_le.mp hR_bd, hR0, hRdvd⟩
    · rw [ValidS, mem_filter, mem_Icc]
      refine ⟨abs_le.mp hs_bd, hSdvd, ?_⟩
      rwa [ht_div]
    · simp only [mkCubic]
      rw [ht_div, hqN_eq]
      rcases v with ⟨a, b, c, d⟩
      simp only at ha_eq hb_eq hc_eq hd_eq
      rw [ha_eq, hb_eq, hc_eq, hd_eq]

private lemma q_sum_algebra_bound (H : ℕ) (hH : 1 ≤ H) :
    ∑ q ∈ Icc 1 H, (2 * (q : ℝ)) * (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
      ((2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ)))) +
        12 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * Real.sqrt ((H : ℝ) / (q : ℝ))) ≤
    12000 * (H : ℝ) ^ 2 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  -- Final termwise bound for each q ∈ Icc 1 H
  have hqterm : ∀ q ∈ Icc 1 H,
      (2 * (q : ℝ)) * (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
        ((2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ)))) +
          12 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * Real.sqrt ((H : ℝ) / (q : ℝ))) ≤
      1024 * (H : ℝ) * Real.sqrt (Real.sqrt H) * (Real.sqrt (Real.sqrt q) / (q : ℝ)) +
      1024 * (H : ℝ) * Real.sqrt H * Real.sqrt (Real.sqrt H) * ((1 : ℝ) / ((q : ℝ) * Real.sqrt q)) +
      384 * Real.sqrt H * Real.sqrt q +
      384 * (H : ℝ) * Real.sqrt H * ((1 : ℝ) / ((q : ℝ) * Real.sqrt q)) +
      384 * (H : ℝ) * ((1 : ℝ) / ((q : ℝ) * Real.sqrt q)) +
      384 * (H : ℝ) ^ 2 * ((1 : ℝ) / ((q : ℝ) * Real.sqrt q)) := by
    intro q hq
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (mem_Icc.mp hq).1
    have hqR_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hsqrtq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqR_pos
    have hsqrtq_ge1 : 1 ≤ Real.sqrt (q : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq1
    have hqroot4 : Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ))) ≤
        2 * Real.sqrt (Real.sqrt H) * Real.sqrt (Real.sqrt q) := by
      have h4 : Real.sqrt (Real.sqrt 4) ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      have hmul : Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ))) =
          Real.sqrt (Real.sqrt 4) * Real.sqrt (Real.sqrt H) * Real.sqrt (Real.sqrt q) := by
        calc Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ)))
            = Real.sqrt (Real.sqrt (4 * (H : ℝ)) * Real.sqrt (q : ℝ)) := by
              rw [Real.sqrt_mul (by positivity)]
          _ = Real.sqrt (Real.sqrt 4 * Real.sqrt (H : ℝ) * Real.sqrt (q : ℝ)) := by
              congr 1; rw [Real.sqrt_mul (by positivity)]
          _ = Real.sqrt (Real.sqrt 4 * Real.sqrt (H : ℝ)) * Real.sqrt (Real.sqrt (q : ℝ)) := by
              rw [Real.sqrt_mul (by positivity)]
          _ = Real.sqrt (Real.sqrt 4) * Real.sqrt (Real.sqrt (H : ℝ)) * Real.sqrt (Real.sqrt (q : ℝ)) := by
              rw [Real.sqrt_mul (by positivity)]
      rw [hmul]
      have : 0 ≤ Real.sqrt (Real.sqrt H) * Real.sqrt (Real.sqrt q) := by positivity
      nlinarith
    have hqroot_le_sqrt : Real.sqrt (Real.sqrt (q : ℝ)) ≤ Real.sqrt (q : ℝ) := by
      have h1 : Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
        nlinarith [Real.sq_sqrt hqR_pos.le, hsqrtq_ge1]
      exact Real.sqrt_le_sqrt h1
    have hA_part :
        (2 * (q : ℝ)) * (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
          ((2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ))))) ≤
        1024 * (H : ℝ) * Real.sqrt (Real.sqrt H) * (Real.sqrt (Real.sqrt q) / (q : ℝ)) +
        1024 * (H : ℝ) * Real.sqrt H * Real.sqrt (Real.sqrt H) * ((1 : ℝ) / ((q : ℝ) * Real.sqrt q)) := by
      have h1 : (2 * (q : ℝ)) * (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
            ((2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ))))) ≤
          (2 * (q : ℝ)) * (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
            ((2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * (2 * Real.sqrt (Real.sqrt H) * Real.sqrt (Real.sqrt q)))) := by
        gcongr
      have h2 : (2 * (q : ℝ)) * (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
            ((2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * (2 * Real.sqrt (Real.sqrt H) * Real.sqrt (Real.sqrt q)))) =
          1024 * (H : ℝ) * Real.sqrt (Real.sqrt H) * (Real.sqrt (Real.sqrt q) / (q : ℝ)) +
          1024 * (H : ℝ) * Real.sqrt H * Real.sqrt (Real.sqrt H) * (Real.sqrt (Real.sqrt q) / (q : ℝ) ^ 3) := by
        field_simp; ring
      have h3 : Real.sqrt (Real.sqrt (q : ℝ)) / (q : ℝ) ^ 3 ≤ (1 : ℝ) / ((q : ℝ) * Real.sqrt q) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hqR_pos.le
        have h4 : Real.sqrt (Real.sqrt (q : ℝ)) * Real.sqrt (q : ℝ) ≤ (q : ℝ) ^ 2 := by
          nlinarith [hqroot_le_sqrt, hsq, hq1]
        nlinarith
      rw [h2] at h1
      have : 0 ≤ 1024 * (H : ℝ) * Real.sqrt H * Real.sqrt (Real.sqrt H) := by positivity
      nlinarith
    have hB_part :
        (2 * (q : ℝ)) * (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
          (12 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * Real.sqrt ((H : ℝ) / (q : ℝ))) ≤
        384 * Real.sqrt H * Real.sqrt q +
        384 * (H : ℝ) * Real.sqrt H * ((1 : ℝ) / ((q : ℝ) * Real.sqrt q)) +
        384 * (H : ℝ) * ((1 : ℝ) / ((q : ℝ) * Real.sqrt q)) +
        384 * (H : ℝ) ^ 2 * ((1 : ℝ) / ((q : ℝ) * Real.sqrt q)) := by
      have hdiv_sqrt : Real.sqrt ((H : ℝ) / (q : ℝ)) = Real.sqrt H / Real.sqrt q :=
        Real.sqrt_div hHpos.le (q : ℝ)
      rw [hdiv_sqrt]
      have hsqH : Real.sqrt (H : ℝ) ^ 2 = (H : ℝ) := Real.sq_sqrt hHpos.le
      have hsqq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hqR_pos.le
      have hexp : (2 * (q : ℝ)) * (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
            (12 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * (Real.sqrt H / Real.sqrt q)) =
          384 * Real.sqrt H * Real.sqrt q +
          384 * (H : ℝ) * Real.sqrt H * ((1 : ℝ) / ((q : ℝ) * Real.sqrt q)) +
          384 * (H : ℝ) * ((1 : ℝ) / ((q : ℝ) * Real.sqrt q)) +
          384 * (H : ℝ) ^ 2 * ((1 : ℝ) / ((q : ℝ) ^ 3 * Real.sqrt q)) := by
        set sH : ℝ := Real.sqrt (H : ℝ)
        set sq : ℝ := Real.sqrt (q : ℝ)
        have hq_eq : (q : ℝ) = sq ^ 2 := hsqq.symm
        have hH_eq : (H : ℝ) = sH ^ 2 := hsqH.symm
        rw [hq_eq, hH_eq]
        have hsq_ne : sq ≠ 0 := hsqrtq_pos.ne'
        field_simp
        ring
      rw [hexp]
      have hq3 : (1 : ℝ) / ((q : ℝ) ^ 3 * Real.sqrt q) ≤ (1 : ℝ) / ((q : ℝ) * Real.sqrt q) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (q : ℝ) ≤ (q : ℝ) ^ 3 := by nlinarith
        nlinarith
      have : 0 ≤ 384 * (H : ℝ) ^ 2 := by positivity
      nlinarith
    linarith [show (2 * (q : ℝ)) * (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
          ((2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ)))) +
            12 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * Real.sqrt ((H : ℝ) / (q : ℝ))) =
        (2 * (q : ℝ)) * (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
          ((2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ))))) +
        (2 * (q : ℝ)) * (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
          (12 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * Real.sqrt ((H : ℝ) / (q : ℝ))) by ring]
  -- Sum the 6 terms over q ∈ Icc 1 H
  have hsum_final :
      ∑ q ∈ Icc 1 H, (2 * (q : ℝ)) * (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
        ((2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ)))) +
          12 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * Real.sqrt ((H : ℝ) / (q : ℝ))) ≤
      12000 * (H : ℝ) ^ 2 := by
    have hs1 := sum_qroot_div_le H
    have hs2 := sum_inv_mul_sqrt_le H
    have hs3 : ∑ q ∈ Icc 1 H, Real.sqrt q ≤ (H : ℝ) * Real.sqrt H := by
      calc ∑ q ∈ Icc 1 H, Real.sqrt q
          ≤ ∑ _q ∈ Icc 1 H, Real.sqrt H :=
            sum_le_sum (fun q hq => Real.sqrt_le_sqrt (by exact_mod_cast (mem_Icc.mp hq).2))
        _ = (H : ℝ) * Real.sqrt H := by
            rw [sum_const, Nat.card_Icc, show H + 1 - 1 = H by omega, nsmul_eq_mul]
    have hsqH : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
      nlinarith [Real.sq_sqrt hHpos.le, Real.sqrt_nonneg (H : ℝ)]
    have hqH_sq : Real.sqrt (Real.sqrt (H : ℝ)) ^ 2 = Real.sqrt (H : ℝ) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have hqH_le_sqH : Real.sqrt (Real.sqrt (H : ℝ)) ≤ Real.sqrt (H : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (H : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hH1
      nlinarith [hqH_sq, Real.sqrt_nonneg (Real.sqrt (H : ℝ))]
    have hqH_le_H : Real.sqrt (Real.sqrt (H : ℝ)) ≤ (H : ℝ) := le_trans hqH_le_sqH hsqH
    have hsqH_sq : Real.sqrt (H : ℝ) ^ 2 = (H : ℝ) := Real.sq_sqrt hHpos.le
    calc ∑ q ∈ Icc 1 H, (2 * (q : ℝ)) * (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
            ((2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ)))) +
              12 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * Real.sqrt ((H : ℝ) / (q : ℝ)))
        ≤ ∑ q ∈ Icc 1 H, (1024 * (H : ℝ) * Real.sqrt (Real.sqrt H) * (Real.sqrt (Real.sqrt q) / (q : ℝ)) +
            1024 * (H : ℝ) * Real.sqrt H * Real.sqrt (Real.sqrt H) * ((1 : ℝ) / ((q : ℝ) * Real.sqrt q)) +
            384 * Real.sqrt H * Real.sqrt q +
            384 * (H : ℝ) * Real.sqrt H * ((1 : ℝ) / ((q : ℝ) * Real.sqrt q)) +
            384 * (H : ℝ) * ((1 : ℝ) / ((q : ℝ) * Real.sqrt q)) +
            384 * (H : ℝ) ^ 2 * ((1 : ℝ) / ((q : ℝ) * Real.sqrt q))) :=
          sum_le_sum hqterm
      _ = 1024 * (H : ℝ) * Real.sqrt (Real.sqrt H) * (∑ q ∈ Icc 1 H, Real.sqrt (Real.sqrt q) / (q : ℝ)) +
          1024 * (H : ℝ) * Real.sqrt H * Real.sqrt (Real.sqrt H) * (∑ q ∈ Icc 1 H, (1 : ℝ) / ((q : ℝ) * Real.sqrt q)) +
          384 * Real.sqrt H * (∑ q ∈ Icc 1 H, Real.sqrt q) +
          384 * (H : ℝ) * Real.sqrt H * (∑ q ∈ Icc 1 H, (1 : ℝ) / ((q : ℝ) * Real.sqrt q)) +
          384 * (H : ℝ) * (∑ q ∈ Icc 1 H, (1 : ℝ) / ((q : ℝ) * Real.sqrt q)) +
          384 * (H : ℝ) ^ 2 * (∑ q ∈ Icc 1 H, (1 : ℝ) / ((q : ℝ) * Real.sqrt q)) := by
          simp only [sum_add_distrib, ← mul_sum]
      _ ≤ 1024 * (H : ℝ) * Real.sqrt (Real.sqrt H) * (4 * Real.sqrt (Real.sqrt H)) +
          1024 * (H : ℝ) * Real.sqrt H * Real.sqrt (Real.sqrt H) * 3 +
          384 * Real.sqrt H * ((H : ℝ) * Real.sqrt H) +
          384 * (H : ℝ) * Real.sqrt H * 3 +
          384 * (H : ℝ) * 3 +
          384 * (H : ℝ) ^ 2 * 3 := by
          gcongr
      _ ≤ 4096 * (H : ℝ) ^ 2 + 3072 * (H : ℝ) ^ 2 + 384 * (H : ℝ) ^ 2 +
          1152 * (H : ℝ) ^ 2 + 1152 * (H : ℝ) ^ 2 + 1152 * (H : ℝ) ^ 2 := by
          have t1 : 1024 * (H : ℝ) * Real.sqrt (Real.sqrt H) * (4 * Real.sqrt (Real.sqrt H)) ≤ 4096 * (H : ℝ) ^ 2 := by
            have : Real.sqrt (Real.sqrt (H : ℝ)) * Real.sqrt (Real.sqrt (H : ℝ)) = Real.sqrt (H : ℝ) := by
              rw [← sq, hqH_sq]
            nlinarith [hsqH]
          have t2 : 1024 * (H : ℝ) * Real.sqrt H * Real.sqrt (Real.sqrt H) * 3 ≤ 3072 * (H : ℝ) ^ 2 := by
            have : Real.sqrt (H : ℝ) * Real.sqrt (Real.sqrt (H : ℝ)) ≤ (H : ℝ) := by
              nlinarith [hqH_le_sqH, hsqH_sq, Real.sqrt_nonneg (H : ℝ)]
            nlinarith
          have t3 : 384 * Real.sqrt H * ((H : ℝ) * Real.sqrt H) = 384 * (H : ℝ) ^ 2 := by
            nlinarith [hsqH_sq]
          have t4 : 384 * (H : ℝ) * Real.sqrt H * 3 ≤ 1152 * (H : ℝ) ^ 2 := by nlinarith [hsqH]
          have t5 : 384 * (H : ℝ) * 3 ≤ 1152 * (H : ℝ) ^ 2 := by nlinarith [hH1]
          linarith
      _ = 11008 * (H : ℝ) ^ 2 := by ring
      _ ≤ 12000 * (H : ℝ) ^ 2 := by nlinarith
  exact hsum_final

private lemma piece1_bound (H : ℕ) (hH : 1 ≤ H) :
    ∑ v ∈ (cubics H).filter (fun v => v.2.2.2 ≠ 0 ∧
        ∃ p q : ℤ, 0 < q ∧ p ≠ 0 ∧ |p| ≤ q ∧ Int.gcd p q = 1 ∧
          v.1 * p ^ 3 + v.2.1 * p ^ 2 * q + v.2.2.1 * p * q ^ 2 + v.2.2.2 * q ^ 3 = 0),
      (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) ≤
      12000 * (H : ℝ) ^ 2 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  let P₁ := (cubics H).filter (fun v => v.2.2.2 ≠ 0 ∧
      ∃ p q : ℤ, 0 < q ∧ p ≠ 0 ∧ |p| ≤ q ∧ Int.gcd p q = 1 ∧
        v.1 * p ^ 3 + v.2.1 * p ^ 2 * q + v.2.2.1 * p * q ^ 2 + v.2.2.2 * q ^ 3 = 0)
  let Img := (Icc 1 H).biUnion (fun q =>
    (ValidP q).biUnion (fun p =>
      (Validr H q).biUnion (fun r =>
        (ValidR H q p r).biUnion (fun R =>
          (ValidS H q p r R).image (fun s => mkCubic q p r R s)))))
  have hP₁_sub : P₁ ⊆ Img := piece1_subset_img H
  -- Expand sum over Img
  let w : ℤ × ℤ × ℤ × ℤ → ℝ := fun v => (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2)
  have hw0 : ∀ v, 0 ≤ w v := fun _ => by positivity
  have hstep1 : ∑ v ∈ P₁, w v ≤
      ∑ q ∈ Icc 1 H, ∑ p ∈ ValidP q, ∑ r ∈ Validr H q, ∑ R ∈ ValidR H q p r,
        ∑ s ∈ ValidS H q p r R, w (mkCubic q p r R s) := by
    calc ∑ v ∈ P₁, w v
        ≤ ∑ v ∈ Img, w v := sum_le_sum_of_subset_of_nonneg hP₁_sub (fun _ _ _ => hw0 _)
      _ ≤ ∑ q ∈ Icc 1 H, ∑ v ∈ (ValidP q).biUnion (fun p => (Validr H q).biUnion (fun r =>
            (ValidR H q p r).biUnion (fun R => (ValidS H q p r R).image (fun s => mkCubic q p r R s)))), w v :=
          sum_biUnion_le_of_nonneg _ _ _ hw0
      _ ≤ ∑ q ∈ Icc 1 H, ∑ p ∈ ValidP q, ∑ v ∈ (Validr H q).biUnion (fun r =>
            (ValidR H q p r).biUnion (fun R => (ValidS H q p r R).image (fun s => mkCubic q p r R s))), w v := by
          apply sum_le_sum; intro q _
          exact sum_biUnion_le_of_nonneg _ _ _ hw0
      _ ≤ ∑ q ∈ Icc 1 H, ∑ p ∈ ValidP q, ∑ r ∈ Validr H q, ∑ v ∈ (ValidR H q p r).biUnion (fun R =>
            (ValidS H q p r R).image (fun s => mkCubic q p r R s)), w v := by
          apply sum_le_sum; intro q _; apply sum_le_sum; intro p _
          exact sum_biUnion_le_of_nonneg _ _ _ hw0
      _ ≤ ∑ q ∈ Icc 1 H, ∑ p ∈ ValidP q, ∑ r ∈ Validr H q, ∑ R ∈ ValidR H q p r,
            ∑ v ∈ (ValidS H q p r R).image (fun s => mkCubic q p r R s), w v := by
          apply sum_le_sum; intro q _; apply sum_le_sum; intro p _; apply sum_le_sum; intro r _
          exact sum_biUnion_le_of_nonneg _ _ _ hw0
      _ ≤ ∑ q ∈ Icc 1 H, ∑ p ∈ ValidP q, ∑ r ∈ Validr H q, ∑ R ∈ ValidR H q p r,
            ∑ s ∈ ValidS H q p r R, w (mkCubic q p r R s) := by
          apply sum_le_sum; intro q _; apply sum_le_sum; intro p _
          apply sum_le_sum; intro r _; apply sum_le_sum; intro R _
          exact sum_image_le_of_nonneg _ _ _ hw0
  -- Evaluate w (mkCubic q p r R s) and apply s_sum_bound
  have hstep2 : ∀ q ∈ Icc 1 H, ∀ p ∈ ValidP q, ∀ r ∈ Validr H q, ∀ R ∈ ValidR H q p r,
      ∑ s ∈ ValidS H q p r R, w (mkCubic q p r R s) ≤
        (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) * (|(R : ℝ)|)⁻¹ := by
    intro q hq p hp r _ R hR
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hcop : Int.gcd p q = 1 := (mem_filter.mp hp).2.2
    have hR0 : R ≠ 0 := (mem_filter.mp hR).2.1
    have heq : ∑ s ∈ ValidS H q p r R, w (mkCubic q p r R s) =
        (∑ s ∈ ValidS H q p r R,
          (Real.sqrt (|((s ^ 2 - 4 * r * ((R - r * p ^ 2 - s * p * q) / (q : ℤ) ^ 2) : ℤ) : ℝ)|))⁻¹) *
        (|(R : ℝ)|)⁻¹ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro s hs
      have hdvd := (mem_filter.mp hs).2.1
      have hD0 := (mem_filter.mp hs).2.2
      simp only [w, mkCubic]
      rw [rpow_neg_half_eq_inv_sqrt, disc_factored]
      have hReq : r * p ^ 2 + s * p * (q : ℤ) +
          (R - r * p ^ 2 - s * p * (q : ℤ)) / (q : ℤ) ^ 2 * (q : ℤ) ^ 2 = R := by
        have := Int.ediv_mul_cancel hdvd; linarith
      rw [hReq]
      exact inv_sqrt_disc_mul_sq _ _
    rw [heq]
    exact mul_le_mul_of_nonneg_right (s_sum_bound H q p r R hq1 hcop) (by positivity)
  -- Bound the (r, R) sum for each (q, p)
  have hstep3 : ∀ q ∈ Icc 1 H, ∀ p ∈ ValidP q,
      ∑ r ∈ Validr H q, ∑ R ∈ ValidR H q p r, (|(R : ℝ)|)⁻¹ ≤
        (2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ)))) +
        12 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * Real.sqrt ((H : ℝ) / (q : ℝ)) := by
    intro q hq p hp
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hqH : q ≤ H := (mem_Icc.mp hq).2
    have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hcop : Int.gcd p q = 1 := (mem_filter.mp hp).2.2
    have hsplit : ∑ r ∈ Validr H q, ∑ R ∈ ValidR H q p r, (|(R : ℝ)|)⁻¹ =
        (∑ r ∈ Validr H q, ∑ R ∈ (ValidR H q p r).filter (fun R => (q : ℤ) ≤ |R|), (|(R : ℝ)|)⁻¹) +
        (∑ r ∈ Validr H q, ∑ R ∈ (ValidR H q p r).filter (fun R => ¬ (q : ℤ) ≤ |R|), (|(R : ℝ)|)⁻¹) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro r _
      exact (sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hrcard : ((Validr H q).card : ℝ) ≤ 2 * (H : ℝ) / (q : ℝ) := by
      have hc1 : (Validr H q).card ≤ 2 * (H / q) := by
        have hsub : Validr H q ⊆ (Icc (-((H / q : ℕ) : ℤ)) (H / q : ℕ)).erase 0 := by
          intro r hr
          rw [Validr, mem_filter] at hr
          exact mem_erase.mpr ⟨hr.2, hr.1⟩
        have h0mem : (0 : ℤ) ∈ Icc (-((H / q : ℕ) : ℤ)) (H / q : ℕ) := by
          rw [mem_Icc]
          have hnn : (0 : ℤ) ≤ ((H / q : ℕ) : ℤ) := Int.natCast_nonneg _
          exact ⟨by linarith, hnn⟩
        calc (Validr H q).card ≤ ((Icc (-((H / q : ℕ) : ℤ)) (H / q : ℕ)).erase 0).card := card_le_card hsub
          _ = (Icc (-((H / q : ℕ) : ℤ)) (H / q : ℕ)).card - 1 := card_erase_of_mem h0mem
          _ = 2 * (H / q) := by rw [Int.card_Icc]; omega
      have hdiv : ((H / q : ℕ) : ℝ) ≤ (H : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hqR_pos]; exact_mod_cast Nat.div_mul_le_self H q
      have hc2 : ((Validr H q).card : ℝ) ≤ 2 * ((H / q : ℕ) : ℝ) := by exact_mod_cast hc1
      have h2 : 2 * ((H : ℝ) / (q : ℝ)) = 2 * (H : ℝ) / (q : ℝ) := by ring
      linarith
    have hA : ∑ r ∈ Validr H q, ∑ R ∈ (ValidR H q p r).filter (fun R => (q : ℤ) ≤ |R|), (|(R : ℝ)|)⁻¹ ≤
        (2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ)))) := by
      calc ∑ r ∈ Validr H q, ∑ R ∈ (ValidR H q p r).filter (fun R => (q : ℤ) ≤ |R|), (|(R : ℝ)|)⁻¹
          ≤ ∑ _r ∈ Validr H q, (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ)))) :=
            sum_le_sum (fun r _ => partA_R_bound H q p r hq1)
        _ = ((Validr H q).card : ℝ) * (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ)))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hrcard (by positivity)
    have hB := partB_rR_bound H q p hq1 hqH hcop
    linarith
  -- Bound ValidP.card ≤ 2 * q
  have hPcard : ∀ q ∈ Icc 1 H, ((ValidP q).card : ℝ) ≤ 2 * (q : ℝ) := by
    intro q _
    have hc : (ValidP q).card ≤ 2 * q := by
      have hsub : ValidP q ⊆ (Icc (-(q : ℤ)) q).erase 0 := by
        intro p hp
        rw [ValidP, mem_filter] at hp
        exact mem_erase.mpr ⟨hp.2.1, hp.1⟩
      have h0mem : (0 : ℤ) ∈ Icc (-(q : ℤ)) q := by rw [mem_Icc]; omega
      calc (ValidP q).card ≤ ((Icc (-(q : ℤ)) q).erase 0).card := card_le_card hsub
        _ = (Icc (-(q : ℤ)) q).card - 1 := card_erase_of_mem h0mem
        _ = 2 * q := by rw [Int.card_Icc]; omega
    exact_mod_cast hc
  -- Combine over q ∈ Icc 1 H
  have hstep4 : ∑ q ∈ Icc 1 H, ∑ p ∈ ValidP q, ∑ r ∈ Validr H q, ∑ R ∈ ValidR H q p r,
        ∑ s ∈ ValidS H q p r R, w (mkCubic q p r R s) ≤
      ∑ q ∈ Icc 1 H, (2 * (q : ℝ)) * (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
        ((2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ)))) +
          12 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * Real.sqrt ((H : ℝ) / (q : ℝ))) := by
    apply sum_le_sum
    intro q hq
    calc ∑ p ∈ ValidP q, ∑ r ∈ Validr H q, ∑ R ∈ ValidR H q p r,
            ∑ s ∈ ValidS H q p r R, w (mkCubic q p r R s)
        ≤ ∑ p ∈ ValidP q, (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
            (∑ r ∈ Validr H q, ∑ R ∈ ValidR H q p r, (|(R : ℝ)|)⁻¹) := by
          apply sum_le_sum; intro p hp
          rw [mul_sum]
          apply sum_le_sum; intro r hr
          rw [mul_sum]
          exact sum_le_sum (fun R hR => hstep2 q hq p hp r hr R hR)
      _ ≤ ∑ _p ∈ ValidP q, (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
            ((2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ)))) +
              12 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * Real.sqrt ((H : ℝ) / (q : ℝ))) := by
          apply sum_le_sum; intro p hp
          exact mul_le_mul_of_nonneg_left (hstep3 q hq p hp) (by positivity)
      _ = ((ValidP q).card : ℝ) * ((16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
            ((2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ)))) +
              12 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * Real.sqrt ((H : ℝ) / (q : ℝ)))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          rw [mul_assoc (2 * (q : ℝ))]
          have hnn : 0 ≤ (16 + 16 * Real.sqrt H / (q : ℝ) ^ 2) *
              ((2 * (H : ℝ) / (q : ℝ)) * (8 / (q : ℝ) * Real.sqrt (Real.sqrt (4 * (H : ℝ) * (q : ℝ)))) +
                12 * (1 + (H : ℝ) / (q : ℝ) ^ 2) * Real.sqrt ((H : ℝ) / (q : ℝ))) := by positivity
          exact mul_le_mul_of_nonneg_right (hPcard q hq) hnn
  exact le_trans hstep1 (le_trans hstep4 (q_sum_algebra_bound H hH))

private lemma piece2_bound (H : ℕ) (hH : 1 ≤ H) :
    ∑ v ∈ (cubics H).filter (fun v => v.2.2.2 ≠ 0 ∧
        ∃ p q : ℤ, 0 < q ∧ p ≠ 0 ∧ q ≤ |p| ∧ Int.gcd p q = 1 ∧
          v.1 * p ^ 3 + v.2.1 * p ^ 2 * q + v.2.2.1 * p * q ^ 2 + v.2.2.2 * q ^ 3 = 0),
      (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2) ≤
      12000 * (H : ℝ) ^ 2 := by
  let P₁ := (cubics H).filter (fun v => v.2.2.2 ≠ 0 ∧
      ∃ p q : ℤ, 0 < q ∧ p ≠ 0 ∧ |p| ≤ q ∧ Int.gcd p q = 1 ∧
        v.1 * p ^ 3 + v.2.1 * p ^ 2 * q + v.2.2.1 * p * q ^ 2 + v.2.2.2 * q ^ 3 = 0)
  let P₂ := (cubics H).filter (fun v => v.2.2.2 ≠ 0 ∧
      ∃ p q : ℤ, 0 < q ∧ p ≠ 0 ∧ q ≤ |p| ∧ Int.gcd p q = 1 ∧
        v.1 * p ^ 3 + v.2.1 * p ^ 2 * q + v.2.2.1 * p * q ^ 2 + v.2.2.2 * q ^ 3 = 0)
  let rev : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun v => (v.2.2.2, v.2.2.1, v.2.1, v.1)
  have hrev_inj : Function.Injective rev := by
    rintro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
    simp only [rev, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  have hsub : P₂.image rev ⊆ P₁ := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    rw [mem_filter] at hv
    obtain ⟨hv_cub, hvd0, p, q, hqpos, hp0, hqp, hgcd, hroot⟩ := hv
    unfold cubics at hv_cub
    rw [mem_filter, mem_product, mem_product, mem_product] at hv_cub
    obtain ⟨⟨haI, hbI, hcI, hdI⟩, hva0, hdisc⟩ := hv_cub
    rw [mem_filter]
    refine ⟨?_, hva0, ?_⟩
    · unfold cubics
      rw [mem_filter, mem_product, mem_product, mem_product]
      refine ⟨⟨hdI, hcI, hbI, haI⟩, hvd0, ?_⟩
      simpa [rev, disc_rev] using hdisc
    · rcases lt_or_gt_of_ne hp0 with hpneg | hppos
      · have hpabs : |p| = -p := abs_of_neg hpneg
        have hqabs : |-q| = q := by rw [abs_neg, abs_of_pos hqpos]
        refine ⟨-q, -p, by omega, by omega, by omega, ?_, ?_⟩
        · have : Int.gcd (-q) (-p) = Int.gcd p q := by
            rw [Int.gcd_neg, Int.gcd_comm, Int.gcd_neg]
          rw [this, hgcd]
        · simp only [rev]; linarith
      · have hpabs : |p| = p := abs_of_pos hppos
        have hqabs : |q| = q := abs_of_pos hqpos
        refine ⟨q, p, hppos, by omega, by omega, ?_, ?_⟩
        · rw [Int.gcd_comm, hgcd]
        · simp only [rev]; linarith
  let w : ℤ × ℤ × ℤ × ℤ → ℝ := fun v => (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2)
  have heq : ∑ v ∈ P₂, w v = ∑ u ∈ P₂.image rev, w u := by
    rw [sum_image (fun x _ y _ h => hrev_inj h)]
    apply sum_congr rfl
    intro v _
    simp only [w, rev, disc_rev]
  rw [heq]
  calc ∑ u ∈ P₂.image rev, w u
      ≤ ∑ u ∈ P₁, w u := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 12000 * (H : ℝ) ^ 2 := piece1_bound H hH

end OMA_mo287814_R1_H2

theorem OMA.solution : OMA.R_mo_287814_R1.H2 := by
  open OMA.S_mo_287814 Finset Classical in
  refine ⟨25000, by norm_num, 1, fun H hH => ?_⟩
  let S := (cubics H).filter (fun v => ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧
      v.1 * p ^ 3 + v.2.1 * p ^ 2 * q + v.2.2.1 * p * q ^ 2 +
        v.2.2.2 * q ^ 3 = 0)
  let P₀ := (cubics H).filter (fun v => v.2.2.2 = 0)
  let P₁ := (cubics H).filter (fun v => v.2.2.2 ≠ 0 ∧
      ∃ p q : ℤ, 0 < q ∧ p ≠ 0 ∧ |p| ≤ q ∧ Int.gcd p q = 1 ∧
        v.1 * p ^ 3 + v.2.1 * p ^ 2 * q + v.2.2.1 * p * q ^ 2 + v.2.2.2 * q ^ 3 = 0)
  let P₂ := (cubics H).filter (fun v => v.2.2.2 ≠ 0 ∧
      ∃ p q : ℤ, 0 < q ∧ p ≠ 0 ∧ q ≤ |p| ∧ Int.gcd p q = 1 ∧
        v.1 * p ^ 3 + v.2.1 * p ^ 2 * q + v.2.2.1 * p * q ^ 2 + v.2.2.2 * q ^ 3 = 0)
  have hsub : S ⊆ P₀ ∪ (P₁ ∪ P₂) := by
    intro v hv
    rw [mem_filter] at hv
    obtain ⟨hv_cub, p, q, hpq, hroot⟩ := hv
    rw [mem_union, mem_union]
    by_cases hd0 : v.2.2.2 = 0
    · left; exact mem_filter.mpr ⟨hv_cub, hd0⟩
    · right
      have ha0 : v.1 ≠ 0 := (mem_filter.mp hv_cub).2.1
      obtain ⟨p', q', hq', hp', hgcd', hroot'⟩ :=
        OMA_mo287814_R1_H2.exists_primitive_root ha0 hd0 hpq hroot
      rcases le_total |p'| q' with hle | hge
      · left; exact mem_filter.mpr ⟨hv_cub, hd0, p', q', hq', hp', hle, hgcd', hroot'⟩
      · right; exact mem_filter.mpr ⟨hv_cub, hd0, p', q', hq', hp', hge, hgcd', hroot'⟩
  let w : ℤ × ℤ × ℤ × ℤ → ℝ := fun v =>
    (|(disc v.1 v.2.1 v.2.2.1 v.2.2.2 : ℤ)| : ℝ) ^ (-(1 : ℝ) / 2)
  have hw0 : ∀ v, 0 ≤ w v := fun _ => by positivity
  have hle : ∑ v ∈ S, w v ≤ ∑ v ∈ P₀, w v + ∑ v ∈ P₁, w v + ∑ v ∈ P₂, w v := by
    have hu1 := OMA_mo287814_R1_H2.sum_union_le_of_nonneg P₀ (P₁ ∪ P₂) w hw0
    have hu2 := OMA_mo287814_R1_H2.sum_union_le_of_nonneg P₁ P₂ w hw0
    have hsub_le : ∑ v ∈ S, w v ≤ ∑ v ∈ P₀ ∪ (P₁ ∪ P₂), w v :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hw0 _)
    linarith
  have h0 : ∑ v ∈ P₀, w v ≤ 150 * (H : ℝ) ^ 2 := OMA_mo287814_R1_H2.piece0_bound H hH
  have h1 : ∑ v ∈ P₁, w v ≤ 12000 * (H : ℝ) ^ 2 := OMA_mo287814_R1_H2.piece1_bound H hH
  have h2 : ∑ v ∈ P₂, w v ≤ 12000 * (H : ℝ) ^ 2 := OMA_mo287814_R1_H2.piece2_bound H hH
  have hHpos : (0 : ℝ) < (H : ℝ) ^ 2 := by
    have : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    positivity
  change ∑ v ∈ S, w v < 25000 * (H : ℝ) ^ 2
  linarith

