import OMAStatements.S_arxiv_2610_33897
import Mathlib

open Filter MeasureTheory OMA.S_arxiv_2610_33897
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33897.main := by
  intro Ray _ _ _ _ position _ ν hν
  set opt := optimum position with hopt
  let ε : ℕ → ℝ≥0∞ := fun j => ((j : ℝ≥0∞) + 1)⁻¹
  have hε : ∀ j, 0 < ε j := fun j => ENNReal.inv_pos.mpr (by simp)
  have hεtop : ∀ j, ε j ≠ ⊤ := fun j => by simp [ε]
  let δ : ℕ → ℝ≥0∞ := fun j => 2 ^ (-1 - j : ℤ) * 2⁻¹
  have hδ : ∀ j, 0 < δ j := fun j =>
    ENNReal.mul_pos (ENNReal.zpow_pos two_ne_zero ENNReal.ofNat_ne_top _).ne'
      (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top).ne'
  have hK : ∀ j, ∃ K : ℕ, (ν 0 : Measure Ray)
      {ξ | ∃ k ≥ K, occupation position k ξ < opt - ε j} ≤ δ j := by
    intro j
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((ENNReal.tendsto_nhds_zero.mp (hν (ε j) (hε j))) (δ j) (hδ j))
    exact ⟨K, le_trans (le_iSup (fun m => (ν m : Measure Ray)
      {ξ | ∃ k ≥ K, occupation position k ξ < opt - ε j}) 0) (hK K le_rfl)⟩
  choose K hK using hK
  let B : ℕ → Set Ray := fun j => {ξ | ∃ k ≥ K j, occupation position k ξ < opt - ε j}
  have hU : (ν 0 : Measure Ray) (⋃ j, B j) < 1 := by
    calc (ν 0 : Measure Ray) (⋃ j, B j) ≤ ∑' j, (ν 0 : Measure Ray) (B j) := measure_iUnion_le _
      _ ≤ ∑' j, δ j := ENNReal.tsum_le_tsum hK
      _ = 2⁻¹ := by
        simp only [δ]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_two_zpow_neg_add_one, one_mul]
      _ < 1 := ENNReal.inv_lt_one.mpr ENNReal.one_lt_two
  have hex : ∃ ξ, ξ ∉ ⋃ j, B j := by
    by_contra h
    push Not at h
    have h2 : (⋃ j, B j) = Set.univ := Set.eq_univ_of_forall h
    rw [h2, measure_univ] at hU
    exact lt_irrefl _ hU
  obtain ⟨ξ, hξ⟩ := hex
  refine ⟨ξ, le_antisymm (le_iSup (fun ξ => liminf (fun k => occupation position k ξ) atTop) ξ) ?_⟩
  have hj : ∀ j, opt - ε j ≤ liminf (fun k => occupation position k ξ) atTop := by
    intro j
    refine Filter.le_liminf_of_le (by isBoundedDefault) (Filter.eventually_atTop.mpr ⟨K j, fun k hk => ?_⟩)
    by_contra hlt
    push Not at hlt
    exact hξ (Set.mem_iUnion.mpr ⟨j, k, hk, hlt⟩)
  set L := liminf (fun k => occupation position k ξ) atTop
  by_cases htop : opt = ⊤
  · have h0 := hj 0
    rw [htop, ENNReal.top_sub (hεtop 0)] at h0
    rw [htop]; exact h0
  · refine ENNReal.le_of_forall_pos_le_add (fun e he _ => ?_)
    obtain ⟨j, hj'⟩ := ENNReal.exists_inv_nat_lt (a := (e : ℝ≥0∞)) (by simpa using he.ne')
    have h1 := hj j
    rw [tsub_le_iff_right] at h1
    have h2 : ε j ≤ (j : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr le_self_add
    calc opt ≤ L + ε j := h1
      _ ≤ L + e := add_le_add le_rfl (h2.trans hj'.le)
