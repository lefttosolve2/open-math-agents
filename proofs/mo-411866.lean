import OMAStatements.S_mo_411866

namespace OMA.P_mo_411866
open OMA.S_mo_411866

private lemma weight_nonneg (p : ℕ × ℕ) : 0 ≤ weight p := by
  dsimp only [weight]
  have h1 : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (p.2 : ℝ) + 1 := by positivity
  have h3 : (0 : ℝ) < max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := lt_of_lt_of_le h1 (le_max_left _ _)
  positivity

private lemma summable_weight : Summable weight := by
  have h1 : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have hp := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using hp.comp_injective Nat.succ_injective
  have hprod : Summable (fun p : ℕ × ℕ => ((1 : ℝ) / ((p.1 : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((p.2 : ℝ) + 1) ^ 2)) :=
    h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le weight_nonneg (fun p => ?_) hprod
  dsimp only [weight]
  have h1p : (1 : ℝ) ≤ max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) :=
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) p.1]) (le_max_left _ _)
  have hd : (0 : ℝ) < ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 := by positivity
  rw [one_div_mul_one_div]
  exact one_div_le_one_div_of_le hd (by nlinarith)

theorem solution :
    (∀ (a : ℕ × ℕ → ℝ), (∀ p, |a p| ≤ 1) →
      Summable (fun p => a p * weight p) ∧
      ∀ U : Finset (ℕ × ℕ), |tail U a| ≤ tail U (fun _ => 1)) ∧
    (∀ (U : Finset (ℕ × ℕ)) (c : ℝ), 0 ≤ c →
      (∀ p, p ∈ U ↔ c ≤ weight p) →
      ∀ V : Finset (ℕ × ℕ), V.card ≤ U.card →
        tail U (fun _ => 1) ≤ tail V (fun _ => 1)) ∧
    (∀ c : ℝ, 0 < c → ∃ U : Finset (ℕ × ℕ), ∀ p, p ∈ U ↔ c ≤ weight p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have hsum_abs : Summable (fun p => ‖a p * weight p‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) summable_weight
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg p)]
      nlinarith [ha p, weight_nonneg p]
    have hsum : Summable (fun p => a p * weight p) := hsum_abs.of_norm
    refine ⟨hsum, fun U => ?_⟩
    dsimp only [tail]
    have hsum_sub : Summable (fun p : {p // p ∉ U} => a p * weight p) := hsum.subtype _
    have hsum_w : Summable (fun p : {p // p ∉ U} => (1 : ℝ) * weight p) :=
      (summable_weight.mul_left 1).subtype _
    have hsum_norm : Summable (fun p : {p // p ∉ U} => ‖a p * weight p‖) := hsum_abs.subtype _
    calc |∑' p : {p // p ∉ U}, a p * weight p|
        = ‖∑' p : {p // p ∉ U}, a p * weight p‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' p : {p // p ∉ U}, ‖a p * weight p‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' p : {p // p ∉ U}, (1 : ℝ) * weight p := by
          refine Summable.tsum_le_tsum (fun p => ?_) hsum_norm hsum_w
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg p.val)]
          nlinarith [ha p.val, weight_nonneg p.val]
  · intro U c _ hU V hVcard
    have hsplit : ∀ W : Finset (ℕ × ℕ),
        (∑ p ∈ W, weight p) + tail W (fun _ => 1) = ∑' p, weight p := by
      intro W
      dsimp only [tail]
      simp only [one_mul]
      exact summable_weight.sum_add_tsum_compl (s := W)
    have hUeq := hsplit U
    have hVeq := hsplit V
    have hsum_le : ∑ p ∈ V, weight p ≤ ∑ p ∈ U, weight p := by
      have hcard_diff : (V \ U).card ≤ (U \ V).card := by
        have h1 := Finset.card_sdiff_add_card_inter V U
        have h2 := Finset.card_sdiff_add_card_inter U V
        rw [Finset.inter_comm] at h2
        omega
      have hV_split : ∑ p ∈ V, weight p = (∑ p ∈ V ∩ U, weight p) + ∑ p ∈ V \ U, weight p := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
        congr 1; ext p; simp [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hU_split : ∑ p ∈ U, weight p = (∑ p ∈ U ∩ V, weight p) + ∑ p ∈ U \ V, weight p := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
        congr 1; ext p; simp [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hle1 : ∑ p ∈ V \ U, weight p ≤ ((V \ U).card : ℝ) * c := by
        calc ∑ p ∈ V \ U, weight p
            ≤ ∑ _p ∈ V \ U, c := Finset.sum_le_sum fun p hp => by
                have hnot : p ∉ U := (Finset.mem_sdiff.mp hp).2
                exact le_of_lt (not_le.mp ((hU p).not.mp hnot))
          _ = ((V \ U).card : ℝ) * c := by simp
      have hge2 : ((U \ V).card : ℝ) * c ≤ ∑ p ∈ U \ V, weight p := by
        calc ((U \ V).card : ℝ) * c
            = ∑ _p ∈ U \ V, c := by simp
          _ ≤ ∑ p ∈ U \ V, weight p := Finset.sum_le_sum fun p hp =>
              (hU p).mp (Finset.mem_sdiff.mp hp).1
      have hc_le : ((V \ U).card : ℝ) * c ≤ ((U \ V).card : ℝ) * c :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_diff) (by assumption)
      rw [hV_split, hU_split, Finset.inter_comm U V]
      linarith
    linarith
  · intro c hc
    let K : ℕ := Nat.ceil c⁻¹ + 1
    let box : Finset (ℕ × ℕ) := Finset.range K ×ˢ Finset.range K
    refine ⟨box.filter (fun p => c ≤ weight p), fun p => ?_⟩
    simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
    intro hle
    have hw_le1 : weight p ≤ 1 / ((p.1 : ℝ) + 1) := by
      dsimp only [weight]
      have h1 : (1 : ℝ) ≤ (p.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
      have h2 : (1 : ℝ) ≤ (p.2 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.2]
      have h3 : (1 : ℝ) ≤ max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := le_trans h1 (le_max_left _ _)
      have hd : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
      have hmul : (p.1 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 *
          max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := by
        have ha : (p.1 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) ^ 2 := by nlinarith
        have hb : (1 : ℝ) ≤ ((p.2 : ℝ) + 1) ^ 2 := by nlinarith
        have hab : (p.1 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith
      exact one_div_le_one_div_of_le hd hmul
    have hw_le2 : weight p ≤ 1 / ((p.2 : ℝ) + 1) := by
      dsimp only [weight]
      have h1 : (1 : ℝ) ≤ (p.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
      have h2 : (1 : ℝ) ≤ (p.2 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.2]
      have h3 : (1 : ℝ) ≤ max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := le_trans h1 (le_max_left _ _)
      have hd : (0 : ℝ) < (p.2 : ℝ) + 1 := by positivity
      have hmul : (p.2 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 *
          max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := by
        have ha : (1 : ℝ) ≤ ((p.1 : ℝ) + 1) ^ 2 := by nlinarith
        have hb : (p.2 : ℝ) + 1 ≤ ((p.2 : ℝ) + 1) ^ 2 := by nlinarith
        have hab : (p.2 : ℝ) + 1 ≤ ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith
      exact one_div_le_one_div_of_le hd hmul
    have hbound1 : (p.1 : ℝ) + 1 ≤ c⁻¹ := by
      have h1 := le_trans hle hw_le1
      rw [le_div_iff₀ (by positivity)] at h1
      rw [le_inv_comm₀ (by positivity) hc, inv_eq_one_div, le_div_iff₀ (by positivity)]
      linarith
    have hbound2 : (p.2 : ℝ) + 1 ≤ c⁻¹ := by
      have h2 := le_trans hle hw_le2
      rw [le_div_iff₀ (by positivity)] at h2
      rw [le_inv_comm₀ (by positivity) hc, inv_eq_one_div, le_div_iff₀ (by positivity)]
      linarith
    have hceil := Nat.le_ceil c⁻¹
    constructor
    · have : (p.1 : ℝ) < (K : ℝ) := by push_cast [K]; linarith
      exact_mod_cast this
    · have : (p.2 : ℝ) < (K : ℝ) := by push_cast [K]; linarith
      exact_mod_cast this

end OMA.P_mo_411866

theorem OMA.solution : type_of% @OMA.S_mo_411866.main := OMA.P_mo_411866.solution
