import OMAStatements.S_arxiv_2610_33897
import Mathlib

open OMA.S_arxiv_2610_33897
open Filter MeasureTheory
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33897.main := by
  intro Ray _ _ _ _ position _ ν htail
  let μ : Measure Ray := (ν 0 : Measure Ray)
  let M : ℝ≥0∞ := optimum position
  let ε : ℕ → ℝ≥0∞ := fun n => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n =>
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hpick : ∀ n : ℕ, ∃ K : ℕ,
      μ {ξ | ∃ k ≥ K, occupation position k ξ < M - ε n} < (1 / 4 : ℝ≥0∞) ^ (n + 1) := by
    intro n
    have hpos : (0 : ℝ≥0∞) < (1 / 4 : ℝ≥0∞) ^ (n + 1) := by
      refine ENNReal.pow_pos ?_ _
      exact ENNReal.div_pos one_ne_zero (by norm_num)
    have ht := (htail (ε n) (hε_pos n)).eventually (Iio_mem_nhds hpos)
    obtain ⟨K, hK⟩ := ht.exists
    refine ⟨K, lt_of_le_of_lt ?_ hK⟩
    exact le_iSup (fun m => (ν m : Measure Ray) {ξ | ∃ k ≥ K, occupation position k ξ < M - ε n}) 0
  choose K hK using hpick
  let Bad : ℕ → Set Ray := fun n => {ξ | ∃ k ≥ K n, occupation position k ξ < M - ε n}
  have hBad_lt : μ (⋃ n : ℕ, Bad n) < 1 := by
    have hsum : (∑' n : ℕ, (1 / 4 : ℝ≥0∞) ^ (n + 1)) < 1 := by
      have hrew : (fun n : ℕ => (1 / 4 : ℝ≥0∞) ^ (n + 1)) =
          fun n : ℕ => (1 / 4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ n := by
        ext n; rw [pow_succ']
      rw [hrew, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have h1 : (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 := by
        refine ENNReal.sub_eq_of_eq_add (by norm_num) ?_
        rw [← ENNReal.add_div]
        norm_num
        exact (ENNReal.div_self (by norm_num) (by norm_num)).symm
      rw [h1]
      have h2 : (1 / 4 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞)⁻¹ = 1 / 3 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          inv_inv, mul_comm (3 : ℝ≥0∞)⁻¹, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
          one_mul, one_div]
      rw [h2]
      exact ENNReal.div_lt_of_lt_mul (by norm_num)
    calc μ (⋃ n : ℕ, Bad n) ≤ ∑' n : ℕ, μ (Bad n) := measure_iUnion_le Bad
      _ ≤ ∑' n : ℕ, (1 / 4 : ℝ≥0∞) ^ (n + 1) := ENNReal.tsum_le_tsum fun n => le_of_lt (hK n)
      _ < 1 := hsum
  have hex : ∃ ξ : Ray, ξ ∉ ⋃ n : ℕ, Bad n := by
    by_contra hall
    push Not at hall
    have huniv : (⋃ n : ℕ, Bad n) = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv, measure_univ] at hBad_lt
    exact lt_irrefl 1 hBad_lt
  obtain ⟨ξ, hξ⟩ := hex
  refine ⟨ξ, le_antisymm ?_ ?_⟩
  · exact le_iSup (fun ξ' => liminf (fun k => occupation position k ξ') atTop) ξ
  · have hge_n : ∀ n : ℕ, M - ε n ≤ liminf (fun k => occupation position k ξ) atTop := by
      intro n
      have hnot : ξ ∉ Bad n := fun h => hξ (Set.mem_iUnion.mpr ⟨n, h⟩)
      have hall : ∀ k ≥ K n, M - ε n ≤ occupation position k ξ := by
        intro k hk
        by_contra hlt
        exact hnot ⟨k, hk, lt_of_not_ge hlt⟩
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop (K n)] with k hk
      exact hall k hk
    by_contra hlt
    have hlt' : liminf (fun k => occupation position k ξ) atTop < M := lt_of_not_ge hlt
    by_cases hMtop : M = ⊤
    · have h0 := hge_n 0
      have hε0_ne_top : ε 0 ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp)
      rw [hMtop, ENNReal.top_sub hε0_ne_top] at h0
      rw [hMtop] at hlt'
      exact not_lt_of_ge h0 hlt'
    · have hdiff_pos : 0 < M - liminf (fun k => occupation position k ξ) atTop :=
        tsub_pos_of_lt hlt'
      have hdiff_ne_top : M - liminf (fun k => occupation position k ξ) atTop ≠ ⊤ :=
        ne_top_of_le_ne_top hMtop tsub_le_self
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos (ne_of_gt hdiff_pos) hdiff_ne_top)
      have hε_lt : ε n < M - liminf (fun k => occupation position k ξ) atTop := by
        have h1 : ε n = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          dsimp only [ε]
          rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
          norm_cast
        rw [h1, ← ENNReal.ofReal_toReal hdiff_ne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (ne_of_gt hdiff_pos) hdiff_ne_top)).mpr hn
      have hlim_lt : liminf (fun k => occupation position k ξ) atTop < M - ε n := by
        have hsum_lt : liminf (fun k => occupation position k ξ) atTop + ε n < M := by
          have := ENNReal.add_lt_add_left (ne_top_of_lt hlt') hε_lt
          rwa [add_tsub_cancel_of_le (le_of_lt hlt')] at this
        by_contra hge
        exact not_lt_of_ge (tsub_le_iff_right.mp (not_lt.mp hge)) hsum_lt
      exact not_lt_of_ge (hge_n n) hlim_lt
