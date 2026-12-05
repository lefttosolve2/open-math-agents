import OMAStatements.S_mo_356802
import Mathlib

open OMA.S_mo_356802

namespace OMA.P356802

noncomputable def pt (δ : ℝ) (M : ℕ) (i : Fin (M * M)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[δ * ((i.val / M : ℕ) : ℝ), δ * ((i.val % M : ℕ) : ℝ)]

abbrev near (M K : ℕ) (i j : Fin (M * M)) : Prop :=
  j.val / M < i.val / M + K ∧ i.val / M < j.val / M + K ∧
    j.val % M < i.val % M + K ∧ i.val % M < j.val % M + K

lemma norm_sq_sub (δ : ℝ) (M : ℕ) (i j : Fin (M * M)) :
    ‖pt δ M i - pt δ M j‖ ^ 2
      = δ ^ 2 * ((((i.val / M : ℕ) : ℝ) - ((j.val / M : ℕ) : ℝ)) ^ 2
        + (((i.val % M : ℕ) : ℝ) - ((j.val % M : ℕ) : ℝ)) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [pt, Fin.sum_univ_two]
  simp
  ring

lemma norm_sq_pt (δ : ℝ) (M : ℕ) (i : Fin (M * M)) :
    ‖pt δ M i‖ ^ 2
      = δ ^ 2 * (((i.val / M : ℕ) : ℝ) ^ 2 + ((i.val % M : ℕ) : ℝ) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [pt, Fin.sum_univ_two]
  simp
  rw [mul_pow, mul_pow, sq_abs]
  ring

lemma coord_inj (M : ℕ) (i j : Fin (M * M)) (h1 : i.val / M = j.val / M)
    (h2 : i.val % M = j.val % M) : i = j := by
  apply Fin.ext
  have hi := Nat.div_add_mod i.val M
  have hj := Nat.div_add_mod j.val M
  rw [h1, h2] at hi
  exact hi.symm.trans hj

lemma coord_ne (M : ℕ) (i j : Fin (M * M)) (h : i ≠ j) :
    i.val / M ≠ j.val / M ∨ i.val % M ≠ j.val % M := by
  by_cases e1 : i.val / M = j.val / M
  · right
    intro e2
    exact h (coord_inj M i j e1 e2)
  · left
    exact e1

lemma int_sq (z : ℤ) (hz : z ≠ 0) : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
  have h1 : 1 ≤ |z| := Int.one_le_abs hz
  have h2 : (1 : ℤ) ≤ z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  exact_mod_cast h2

lemma sep_nat (a a' b b' : ℕ) (h : a ≠ a' ∨ b ≠ b') :
    (1 : ℝ) ≤ ((a : ℝ) - (a' : ℝ)) ^ 2 + ((b : ℝ) - (b' : ℝ)) ^ 2 := by
  rcases h with h | h
  · have hz : (a : ℤ) - (a' : ℤ) ≠ 0 := by omega
    have h3 := int_sq _ hz
    push_cast at h3
    nlinarith [sq_nonneg ((b : ℝ) - (b' : ℝ))]
  · have hz : (b : ℤ) - (b' : ℤ) ≠ 0 := by omega
    have h3 := int_sq _ hz
    push_cast at h3
    nlinarith [sq_nonneg ((a : ℝ) - (a' : ℝ))]

lemma far_nat (a a' b b' K : ℕ)
    (h : ¬ (a' < a + K ∧ a < a' + K ∧ b' < b + K ∧ b < b' + K)) :
    (K : ℝ) ^ 2 ≤ ((a : ℝ) - (a' : ℝ)) ^ 2 + ((b : ℝ) - (b' : ℝ)) ^ 2 := by
  have hk : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have h4 : a + K ≤ a' ∨ a' + K ≤ a ∨ b + K ≤ b' ∨ b' + K ≤ b := by omega
  rcases h4 with h | h | h | h
  · have h' : (a : ℝ) + (K : ℝ) ≤ (a' : ℝ) := by exact_mod_cast h
    nlinarith [sq_nonneg ((b : ℝ) - (b' : ℝ)), mul_nonneg (sub_nonneg.mpr h') hk,
      sq_nonneg ((a' : ℝ) - (a : ℝ) - (K : ℝ))]
  · have h' : (a' : ℝ) + (K : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    nlinarith [sq_nonneg ((b : ℝ) - (b' : ℝ)), mul_nonneg (sub_nonneg.mpr h') hk,
      sq_nonneg ((a : ℝ) - (a' : ℝ) - (K : ℝ))]
  · have h' : (b : ℝ) + (K : ℝ) ≤ (b' : ℝ) := by exact_mod_cast h
    nlinarith [sq_nonneg ((a : ℝ) - (a' : ℝ)), mul_nonneg (sub_nonneg.mpr h') hk,
      sq_nonneg ((b' : ℝ) - (b : ℝ) - (K : ℝ))]
  · have h' : (b' : ℝ) + (K : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    nlinarith [sq_nonneg ((a : ℝ) - (a' : ℝ)), mul_nonneg (sub_nonneg.mpr h') hk,
      sq_nonneg ((b : ℝ) - (b' : ℝ) - (K : ℝ))]

lemma pt_inj (δ : ℝ) (hδ : 0 < δ) (M : ℕ) : Function.Injective (pt δ M) := by
  intro i j hij
  by_contra hne
  have h1 := norm_sq_sub δ M i j
  rw [hij, sub_self, norm_zero] at h1
  have h2 := sep_nat (i.val / M) (j.val / M) (i.val % M) (j.val % M) (coord_ne M i j hne)
  have hδ2 : 0 < δ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hδ2.le]

lemma term_bound (δ : ℝ) (hδ : 0 < δ) (M K : ℕ) (hK : 0 < K) (i j : Fin (M * M))
    (hij : j ≠ i) :
    (‖pt δ M i - pt δ M j‖ ^ 2)⁻¹
      ≤ (if near M K i j then (δ ^ 2)⁻¹ else 0) + (δ ^ 2 * (K : ℝ) ^ 2)⁻¹ := by
  rw [norm_sq_sub]
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := pow_pos hKr 2
  have hsep := sep_nat (i.val / M) (j.val / M) (i.val % M) (j.val % M)
    (coord_ne M i j (Ne.symm hij))
  have hinv : 0 ≤ (δ ^ 2 * (K : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (mul_pos hδ2 hK2).le
  split_ifs with hn
  · have h5 : (δ ^ 2 * ((((i.val / M : ℕ) : ℝ) - ((j.val / M : ℕ) : ℝ)) ^ 2
        + (((i.val % M : ℕ) : ℝ) - ((j.val % M : ℕ) : ℝ)) ^ 2))⁻¹ ≤ (δ ^ 2)⁻¹ :=
      inv_anti₀ hδ2 (by nlinarith [mul_le_mul_of_nonneg_left hsep hδ2.le])
    linarith
  · have hfar := far_nat (i.val / M) (j.val / M) (i.val % M) (j.val % M) K hn
    have h5 : (δ ^ 2 * ((((i.val / M : ℕ) : ℝ) - ((j.val / M : ℕ) : ℝ)) ^ 2
        + (((i.val % M : ℕ) : ℝ) - ((j.val % M : ℕ) : ℝ)) ^ 2))⁻¹
        ≤ (δ ^ 2 * (K : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (mul_pos hδ2 hK2) (mul_le_mul_of_nonneg_left hfar hδ2.le)
    linarith

lemma near_card (M K : ℕ) (i : Fin (M * M)) :
    (Finset.univ.filter (fun j : Fin (M * M) => near M K i j)).card ≤ (2 * K) * (2 * K) := by
  refine le_trans (Finset.card_le_card_of_injOn
    (t := Finset.range (2 * K) ×ˢ Finset.range (2 * K))
    (fun j : Fin (M * M) => (j.val / M + K - i.val / M, j.val % M + K - i.val % M)) ?_ ?_) ?_
  · intro j hj
    have hj1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    obtain ⟨a1, a2, a3, a4⟩ := hj1
    apply Finset.mem_coe.mpr
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      show j.val / M + K - i.val / M < 2 * K
      omega
    · apply Finset.mem_range.mpr
      show j.val % M + K - i.val % M < 2 * K
      omega
  · intro j hj j' hj' heq
    have hj1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    have hj2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj')).2
    obtain ⟨a1, a2, a3, a4⟩ := hj1
    obtain ⟨b1, b2, b3, b4⟩ := hj2
    have e1 : j.val / M + K - i.val / M = j'.val / M + K - i.val / M :=
      congrArg Prod.fst heq
    have e2 : j.val % M + K - i.val % M = j'.val % M + K - i.val % M :=
      congrArg Prod.snd heq
    exact coord_inj M j j' (by omega) (by omega)
  · rw [Finset.card_product, Finset.card_range]

lemma inner_bound (δ : ℝ) (hδ : 0 < δ) (M K : ℕ) (hK : 0 < K) (i : Fin (M * M)) :
    ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖pt δ M i - pt δ M j‖ ^ 2)⁻¹
      ≤ (((2 * K) * (2 * K) : ℕ) : ℝ) * (δ ^ 2)⁻¹
        + ((M * M : ℕ) : ℝ) * (δ ^ 2 * (K : ℝ) ^ 2)⁻¹ := by
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := pow_pos hKr 2
  have hinv : 0 ≤ (δ ^ 2 * (K : ℝ) ^ 2)⁻¹ := inv_nonneg.mpr (mul_pos hδ2 hK2).le
  have hinv2 : 0 ≤ (δ ^ 2)⁻¹ := inv_nonneg.mpr hδ2.le
  have hpos : ∀ j : Fin (M * M),
      0 ≤ (if near M K i j then (δ ^ 2)⁻¹ else 0) + (δ ^ 2 * (K : ℝ) ^ 2)⁻¹ := by
    intro j
    apply add_nonneg _ hinv
    split_ifs
    · exact hinv2
    · exact le_refl _
  have hc := near_card M K i
  have hc' : ((Finset.univ.filter (fun j : Fin (M * M) => near M K i j)).card : ℝ)
      ≤ (((2 * K) * (2 * K) : ℕ) : ℝ) := by exact_mod_cast hc
  calc ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖pt δ M i - pt δ M j‖ ^ 2)⁻¹
      ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          ((if near M K i j then (δ ^ 2)⁻¹ else 0) + (δ ^ 2 * (K : ℝ) ^ 2)⁻¹) :=
        Finset.sum_le_sum
          (fun j hj => term_bound δ hδ M K hK i j (Finset.mem_filter.mp hj).2)
    _ ≤ ∑ j : Fin (M * M),
          ((if near M K i j then (δ ^ 2)⁻¹ else 0) + (δ ^ 2 * (K : ℝ) ^ 2)⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j _ _ => hpos j)
    _ = ((Finset.univ.filter (fun j : Fin (M * M) => near M K i j)).card : ℝ) * (δ ^ 2)⁻¹
          + ((M * M : ℕ) : ℝ) * (δ ^ 2 * (K : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ (((2 * K) * (2 * K) : ℕ) : ℝ) * (δ ^ 2)⁻¹
          + ((M * M : ℕ) : ℝ) * (δ ^ 2 * (K : ℝ) ^ 2)⁻¹ := by
        have h6 := mul_le_mul_of_nonneg_right hc' hinv2
        linarith

lemma F_le (δ : ℝ) (hδ : 0 < δ) (M K : ℕ) (hK : 0 < K) (hM : 0 < M)
    (h1 : 2 ≤ δ * (K : ℝ)) (h2 : 3 * (K : ℝ) ≤ δ * (M : ℝ)) : F (pt δ M) ≤ 1 := by
  unfold F
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := pow_pos hKr 2
  have hN : (0 : ℝ) < ((M * M : ℕ) : ℝ) := by
    push_cast
    exact mul_pos hMr hMr
  have hsum : ∑ i : Fin (M * M), ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      (‖pt δ M i - pt δ M j‖ ^ 2)⁻¹
      ≤ ((M * M : ℕ) : ℝ) * ((((2 * K) * (2 * K) : ℕ) : ℝ) * (δ ^ 2)⁻¹
          + ((M * M : ℕ) : ℝ) * (δ ^ 2 * (K : ℝ) ^ 2)⁻¹) := by
    calc ∑ i : Fin (M * M), ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          (‖pt δ M i - pt δ M j‖ ^ 2)⁻¹
        ≤ ∑ i : Fin (M * M), ((((2 * K) * (2 * K) : ℕ) : ℝ) * (δ ^ 2)⁻¹
          + ((M * M : ℕ) : ℝ) * (δ ^ 2 * (K : ℝ) ^ 2)⁻¹) :=
          Finset.sum_le_sum (fun i _ => inner_bound δ hδ M K hK i)
      _ = ((M * M : ℕ) : ℝ) * ((((2 * K) * (2 * K) : ℕ) : ℝ) * (δ ^ 2)⁻¹
          + ((M * M : ℕ) : ℝ) * (δ ^ 2 * (K : ℝ) ^ 2)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB : (((2 * K) * (2 * K) : ℕ) : ℝ) * (δ ^ 2)⁻¹
      + ((M * M : ℕ) : ℝ) * (δ ^ 2 * (K : ℝ) ^ 2)⁻¹ ≤ ((M * M : ℕ) : ℝ) := by
    push_cast
    have e : 2 * (K : ℝ) * (2 * (K : ℝ)) * (δ ^ 2)⁻¹
          + (M : ℝ) * (M : ℝ) * (δ ^ 2 * (K : ℝ) ^ 2)⁻¹
        = (4 * (K : ℝ) ^ 2 * (K : ℝ) ^ 2 + (M : ℝ) ^ 2) / (δ ^ 2 * (K : ℝ) ^ 2) := by
      field_simp
      ring
    rw [e, div_le_iff₀ (mul_pos hδ2 hK2)]
    have a1 : 4 ≤ δ ^ 2 * (K : ℝ) ^ 2 := by nlinarith [mul_pos hδ hKr]
    have a2 : 9 * (K : ℝ) ^ 2 ≤ δ ^ 2 * (M : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (add_nonneg (mul_pos hδ hMr).le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hKr.le))]
    nlinarith [mul_le_mul_of_nonneg_right a1 (sq_nonneg (M : ℝ)),
      mul_le_mul_of_nonneg_right a2 (sq_nonneg (K : ℝ)), sq_nonneg (M : ℝ),
      sq_nonneg ((K : ℝ) ^ 2)]
  have hN2 : (0 : ℝ) ≤ 1 / ((M * M : ℕ) : ℝ) ^ 2 := by positivity
  calc 1 / ((M * M : ℕ) : ℝ) ^ 2 * ∑ i : Fin (M * M),
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), (‖pt δ M i - pt δ M j‖ ^ 2)⁻¹
      ≤ 1 / ((M * M : ℕ) : ℝ) ^ 2 * (((M * M : ℕ) : ℝ) * ((M * M : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (le_trans hsum (mul_le_mul_of_nonneg_left hB hN.le)) hN2
    _ = 1 := by
        field_simp

lemma conf_lt (c : ℝ) (hc : 0 < c) (M : ℕ) (hM : 0 < M) :
    confNorm (pt (c / 2) M) < c * ((M * M : ℕ) : ℝ) := by
  unfold confNorm
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hb : ∀ i : Fin (M * M),
      ‖pt (c / 2) M i‖ ^ 2 ≤ (c / 2) ^ 2 * (2 * (M : ℝ) ^ 2) := by
    intro i
    rw [norm_sq_pt]
    have h1 : i.val / M < M := Nat.div_lt_of_lt_mul i.isLt
    have h2 : i.val % M < M := Nat.mod_lt _ hM
    have h1' : ((i.val / M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1.le
    have h2' : ((i.val % M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2.le
    have h3 : (0 : ℝ) ≤ ((i.val / M : ℕ) : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ ((i.val % M : ℕ) : ℝ) := Nat.cast_nonneg _
    have h5 : ((i.val / M : ℕ) : ℝ) ^ 2 + ((i.val % M : ℕ) : ℝ) ^ 2 ≤ 2 * (M : ℝ) ^ 2 := by
      nlinarith
    exact mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
  have hs : ∑ i : Fin (M * M), ‖pt (c / 2) M i‖ ^ 2
      ≤ ((M * M : ℕ) : ℝ) * ((c / 2) ^ 2 * (2 * (M : ℝ) ^ 2)) := by
    calc ∑ i : Fin (M * M), ‖pt (c / 2) M i‖ ^ 2
        ≤ ∑ i : Fin (M * M), (c / 2) ^ 2 * (2 * (M : ℝ) ^ 2) :=
          Finset.sum_le_sum (fun i _ => hb i)
      _ = ((M * M : ℕ) : ℝ) * ((c / 2) ^ 2 * (2 * (M : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : 0 < c * ((M * M : ℕ) : ℝ) := by
    push_cast
    exact mul_pos hc (mul_pos hMr hMr)
  rw [Real.sqrt_lt' hpos]
  refine lt_of_le_of_lt hs ?_
  push_cast
  have h6 : 0 < c ^ 2 * (M : ℝ) ^ 4 := by positivity
  nlinarith

end OMA.P356802

open OMA.P356802 in
theorem OMA.solution : type_of% @OMA.S_mo_356802.main := by
  rintro ⟨c, hc, N₀, h⟩
  have hδ : 0 < c / 2 := by positivity
  obtain ⟨K, hK⟩ := exists_nat_ge (2 / (c / 2))
  obtain ⟨M, hM⟩ := exists_nat_ge (3 * (K : ℝ) / (c / 2) + (N₀ : ℝ) + 1)
  have h1 : 2 ≤ c / 2 * (K : ℝ) := by
    rw [div_le_iff₀ hδ] at hK
    linarith
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0] at h1
      norm_num at h1
    · exact h0
  have hKr : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hN0 : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
  have hq : 0 ≤ 3 * (K : ℝ) / (c / 2) := by positivity
  have h2 : 3 * (K : ℝ) ≤ c / 2 * (M : ℝ) := by
    have h7 : 3 * (K : ℝ) / (c / 2) ≤ (M : ℝ) := by linarith
    rw [div_le_iff₀ hδ] at h7
    linarith
  have hMpos : 0 < M := by
    have h8 : (0 : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast h8
  have hNM : N₀ ≤ M := by
    have h9 : (N₀ : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast h9
  have hge : M * M ≥ N₀ := le_trans hNM (Nat.le_mul_of_pos_left M hMpos)
  have key := h (M * M) hge (pt (c / 2) M) (pt_inj (c / 2) hδ M)
    (F_le (c / 2) hδ M K hKpos hMpos h1 h2)
  exact absurd key (not_le.mpr (conf_lt c hc M hMpos))
