import OMAStatements.S_mo_411866
import Mathlib

open OMA.S_mo_411866

theorem OMA.P411866.weight_pos (p : ℕ × ℕ) : 0 < weight p := by
  unfold weight
  have h1 : (0:ℝ) < (p.1:ℝ) + 1 := by positivity
  have h3 : (0:ℝ) < max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := lt_max_of_lt_left h1
  positivity

theorem OMA.P411866.weight_le_prod (p : ℕ × ℕ) :
    weight p ≤ 1 / ((p.1:ℝ) + 1) ^ 2 * (1 / ((p.2:ℝ) + 1) ^ 2) := by
  unfold weight
  have h1 : (1:ℝ) ≤ (p.1:ℝ) + 1 := by
    have : (0:ℝ) ≤ (p.1:ℝ) := Nat.cast_nonneg _
    linarith
  have h3 : (1:ℝ) ≤ max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := le_max_of_le_left h1
  rw [div_mul_div_comm, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_right (by positivity) h3

theorem OMA.P411866.weight_le_inv1 (p : ℕ × ℕ) :
    weight p ≤ 1 / ((p.1:ℝ) + 1) := by
  unfold weight
  have h1 : (1:ℝ) ≤ (p.1:ℝ) + 1 := by
    have : (0:ℝ) ≤ (p.1:ℝ) := Nat.cast_nonneg _
    linarith
  have h2 : (1:ℝ) ≤ (p.2:ℝ) + 1 := by
    have : (0:ℝ) ≤ (p.2:ℝ) := Nat.cast_nonneg _
    linarith
  have h3 : (1:ℝ) ≤ max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := le_max_of_le_left h1
  apply one_div_le_one_div_of_le (by positivity)
  have hA : (p.1:ℝ) + 1 ≤ ((p.1:ℝ) + 1) ^ 2 := by nlinarith
  have hB : (1:ℝ) ≤ ((p.2:ℝ) + 1) ^ 2 := by nlinarith
  calc (p.1:ℝ) + 1 = ((p.1:ℝ) + 1) * 1 * 1 := by ring
    _ ≤ ((p.1:ℝ) + 1) ^ 2 * ((p.2:ℝ) + 1) ^ 2 * max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := by
        gcongr

theorem OMA.P411866.weight_le_inv2 (p : ℕ × ℕ) :
    weight p ≤ 1 / ((p.2:ℝ) + 1) := by
  unfold weight
  have h1 : (1:ℝ) ≤ (p.1:ℝ) + 1 := by
    have : (0:ℝ) ≤ (p.1:ℝ) := Nat.cast_nonneg _
    linarith
  have h2 : (1:ℝ) ≤ (p.2:ℝ) + 1 := by
    have : (0:ℝ) ≤ (p.2:ℝ) := Nat.cast_nonneg _
    linarith
  have h3 : (1:ℝ) ≤ max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := le_max_of_le_left h1
  apply one_div_le_one_div_of_le (by positivity)
  have hA : (1:ℝ) ≤ ((p.1:ℝ) + 1) ^ 2 := by nlinarith
  have hB : (p.2:ℝ) + 1 ≤ ((p.2:ℝ) + 1) ^ 2 := by nlinarith
  calc (p.2:ℝ) + 1 = 1 * ((p.2:ℝ) + 1) * 1 := by ring
    _ ≤ ((p.1:ℝ) + 1) ^ 2 * ((p.2:ℝ) + 1) ^ 2 * max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := by
        gcongr

theorem OMA.P411866.summable_weight : Summable weight := by
  have hg : Summable (fun n : ℕ => 1 / ((n:ℝ) + 1) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h' := (summable_nat_add_iff 1).mpr h
    simpa using h'
  have hgg := hg.mul_of_nonneg hg
    (by intro n; simp only [Pi.zero_apply]; positivity)
    (by intro n; simp only [Pi.zero_apply]; positivity)
  exact Summable.of_nonneg_of_le (fun p => (OMA.P411866.weight_pos p).le)
    OMA.P411866.weight_le_prod hgg

theorem OMA.P411866.part1 (a : ℕ × ℕ → ℝ) (ha : ∀ p, |a p| ≤ 1) :
    Summable (fun p => a p * weight p) ∧
      ∀ U : Finset (ℕ × ℕ), |tail U a| ≤ tail U (fun _ => 1) := by
  have hb : ∀ p, ‖a p * weight p‖ ≤ weight p := by
    intro p
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (OMA.P411866.weight_pos p)]
    have := mul_le_mul_of_nonneg_right (ha p) (OMA.P411866.weight_pos p).le
    linarith
  refine ⟨Summable.of_norm_bounded OMA.P411866.summable_weight hb, fun U => ?_⟩
  unfold tail
  have hs : Summable (fun p : {p // p ∉ U} => (1:ℝ) * weight p) :=
    (OMA.P411866.summable_weight.subtype (fun p => p ∉ U)).congr (fun p => by simp)
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hs.hasSum (fun p => ?_)
  rw [one_mul]
  exact hb p

theorem OMA.P411866.part2 (U : Finset (ℕ × ℕ)) (c : ℝ) (hc : 0 ≤ c)
    (hU : ∀ p, p ∈ U ↔ c ≤ weight p) (V : Finset (ℕ × ℕ)) (hV : V.card ≤ U.card) :
    tail U (fun _ => 1) ≤ tail V (fun _ => 1) := by
  classical
  have key : ∀ W : Finset (ℕ × ℕ),
      tail W (fun _ => 1) = (∑' p, weight p) - ∑ p ∈ W, weight p := by
    intro W
    have := OMA.P411866.summable_weight.sum_add_tsum_subtype_compl W
    unfold tail
    simp only [one_mul]
    linarith
  rw [key U, key V]
  have h1 := Finset.sum_inter_add_sum_sdiff V U weight
  have h2 := Finset.sum_inter_add_sum_sdiff U V weight
  rw [Finset.inter_comm] at h2
  have h3 : ∑ p ∈ V \ U, weight p ≤ (V \ U).card • c := by
    apply Finset.sum_le_card_nsmul
    intro p hp
    rw [Finset.mem_sdiff] at hp
    have := hp.2
    rw [hU] at this
    exact (not_le.mp this).le
  have h4 : (U \ V).card • c ≤ ∑ p ∈ U \ V, weight p := by
    apply Finset.card_nsmul_le_sum
    intro p hp
    rw [Finset.mem_sdiff] at hp
    exact (hU p).mp hp.1
  have h5 : (V \ U).card ≤ (U \ V).card := by
    have e1 := Finset.card_sdiff_add_card_inter V U
    have e2 := Finset.card_sdiff_add_card_inter U V
    rw [Finset.inter_comm] at e2
    omega
  have h6 : ((V \ U).card : ℝ) * c ≤ ((U \ V).card : ℝ) * c := by
    apply mul_le_mul_of_nonneg_right _ hc
    exact_mod_cast h5
  rw [nsmul_eq_mul] at h3 h4
  linarith

theorem OMA.P411866.part3 (c : ℝ) (hc : 0 < c) :
    ∃ U : Finset (ℕ × ℕ), ∀ p, p ∈ U ↔ c ≤ weight p := by
  classical
  refine ⟨(Finset.range (⌈1 / c⌉₊ + 1) ×ˢ Finset.range (⌈1 / c⌉₊ + 1)).filter
    (fun p => c ≤ weight p), fun p => ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  have hN : (1 / c) ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
  · have h1 := h.trans (OMA.P411866.weight_le_inv1 p)
    have h2 : (p.1:ℝ) + 1 ≤ 1 / c := by
      rw [le_div_iff₀ hc]
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have h3 : (p.1 : ℝ) < (⌈1 / c⌉₊ : ℝ) + 1 := by linarith
    exact_mod_cast h3
  · have h1 := h.trans (OMA.P411866.weight_le_inv2 p)
    have h2 : (p.2:ℝ) + 1 ≤ 1 / c := by
      rw [le_div_iff₀ hc]
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have h3 : (p.2 : ℝ) < (⌈1 / c⌉₊ : ℝ) + 1 := by linarith
    exact_mod_cast h3

theorem OMA.solution : type_of% @OMA.S_mo_411866.main := by
  exact ⟨OMA.P411866.part1, OMA.P411866.part2, OMA.P411866.part3⟩
