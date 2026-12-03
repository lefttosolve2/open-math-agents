import OMAStatements.S_mo_411866
import Mathlib

namespace OMA.X_mo_411866
open OMA.S_mo_411866

theorem weight_nonneg (p : ℕ × ℕ) : 0 ≤ weight p := by
  unfold weight
  apply div_nonneg zero_le_one
  have h1 : (0:ℝ) ≤ (p.1 : ℝ) + 1 := by positivity
  have h2 : (0:ℝ) ≤ max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := le_trans h1 (le_max_left _ _)
  positivity

theorem weight_le_prod (p : ℕ × ℕ) :
    weight p ≤ 1 / ((p.1 : ℝ) + 1) ^ 2 * (1 / ((p.2 : ℝ) + 1) ^ 2) := by
  unfold weight
  have hA : (1:ℝ) ≤ (p.1 : ℝ) + 1 := by have := p.1.cast_nonneg (α := ℝ); linarith
  have hB : (1:ℝ) ≤ (p.2 : ℝ) + 1 := by have := p.2.cast_nonneg (α := ℝ); linarith
  have hM : (1:ℝ) ≤ max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := le_trans hA (le_max_left _ _)
  rw [div_mul_div_comm, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  have : 0 < ((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2 := by positivity
  nlinarith

theorem weight_le_fst (p : ℕ × ℕ) : weight p ≤ 1 / ((p.1 : ℝ) + 1) := by
  unfold weight
  have hA : (1:ℝ) ≤ (p.1 : ℝ) + 1 := by have := p.1.cast_nonneg (α := ℝ); linarith
  have hB : (1:ℝ) ≤ (p.2 : ℝ) + 1 := by have := p.2.cast_nonneg (α := ℝ); linarith
  have hM : (1:ℝ) ≤ max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := le_trans hA (le_max_left _ _)
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : (1:ℝ) ≤ ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ^ 2 * max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := by
    have : (1:ℝ) ≤ ((p.2 : ℝ) + 1) ^ 2 := by nlinarith
    calc (1:ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  nlinarith

theorem summable_u : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).mpr
    ((Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two)
  simpa using this

theorem summable_weight : Summable weight := by
  have hprod := summable_u.mul_of_nonneg summable_u (fun _ => by positivity)
    (fun _ => by positivity)
  exact Summable.of_nonneg_of_le weight_nonneg weight_le_prod hprod

theorem tail_eq (U : Finset (ℕ × ℕ)) :
    tail U (fun _ => 1) = ∑' p, weight p - ∑ p ∈ U, weight p := by
  have h := summable_weight.sum_add_tsum_subtype_compl U
  unfold tail
  simp only [one_mul]
  linarith

end OMA.X_mo_411866

open OMA.S_mo_411866 OMA.X_mo_411866 in
theorem OMA.solution : type_of% @OMA.S_mo_411866.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have hs : Summable (fun p => a p * weight p) := by
      refine Summable.of_norm_bounded summable_weight fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg p)]
      exact mul_le_of_le_one_left (weight_nonneg p) (ha p)
    refine ⟨hs, fun U => ?_⟩
    have hs' := hs.subtype {p | p ∉ U}
    have hw' := summable_weight.subtype {p | p ∉ U}
    unfold tail
    simp only [one_mul]
    rw [abs_le]
    constructor
    · rw [← tsum_neg]
      exact hw'.neg.tsum_le_tsum (fun p => by
        have := (abs_le.mp (ha p)).1
        have := weight_nonneg p
        show -weight p ≤ a p * weight p
        nlinarith) hs'
    · exact hs'.tsum_le_tsum (fun p => by
        have := (abs_le.mp (ha p)).2
        have := weight_nonneg p
        show a p * weight p ≤ weight p
        nlinarith) hw'
  · intro U c hc hU V hV
    rw [tail_eq, tail_eq]
    suffices h : ∑ p ∈ V, weight p ≤ ∑ p ∈ U, weight p by linarith
    rw [← Finset.sum_inter_add_sum_sdiff V U, ← Finset.sum_inter_add_sum_sdiff U V,
      Finset.inter_comm]
    have h1 : ∑ p ∈ V \ U, weight p ≤ (V \ U).card • c :=
      Finset.sum_le_card_nsmul _ _ _ fun p hp => by
        have hpU : p ∉ U := (Finset.mem_sdiff.mp hp).2
        rw [hU] at hpU
        exact (not_le.mp hpU).le
    have h2 : (U \ V).card • c ≤ ∑ p ∈ U \ V, weight p :=
      Finset.card_nsmul_le_sum _ _ _ fun p hp => (hU p).mp (Finset.mem_sdiff.mp hp).1
    have hcard : (V \ U).card ≤ (U \ V).card := by
      have e1 := Finset.card_sdiff_add_card_inter V U
      have e2 := Finset.card_sdiff_add_card_inter U V
      rw [Finset.inter_comm] at e2
      omega
    have h3 : (V \ U).card • c ≤ (U \ V).card • c := by
      rw [nsmul_eq_mul, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc
    linarith
  · intro c hc
    classical
    let N := ⌈1 / c⌉₊ + 1
    refine ⟨(Finset.range N ×ˢ Finset.range N).filter (fun p => c ≤ weight p), fun p => ?_⟩
    rw [Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have key : ∀ m : ℕ, c ≤ 1 / ((m : ℝ) + 1) → m < N := by
      intro m hm
      have hm1 : (0:ℝ) < (m : ℝ) + 1 := by positivity
      have : (m : ℝ) + 1 ≤ 1 / c := by
        rw [le_div_iff₀ hc]
        rw [le_div_iff₀ hm1] at hm
        linarith
      have h2 := Nat.le_ceil (1 / c)
      have : (m : ℝ) < (N : ℝ) := by
        simp only [N, Nat.cast_add, Nat.cast_one]
        linarith
      exact_mod_cast this
    have hsym : weight p = weight (p.2, p.1) := by
      unfold weight
      simp only
      rw [max_comm]
      ring
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨key _ (h.trans (weight_le_fst p)),
      key _ (h.trans (hsym ▸ weight_le_fst (p.2, p.1)))⟩
