import OMAStatements.S_arxiv_2407_04837
import Mathlib

open scoped NNReal

namespace OMA.S_arxiv_2407_04837

private lemma homothety_iterate (r : ℝ≥0) (p x : Plane) (k : ℕ) :
    (homothety r p)^[k] x - p = ((r : ℝ) ^ k) • (x - p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', homothety]
    have hstep : (r : ℝ) • (homothety r p)^[k] x + (1 - (r : ℝ)) • p - p =
        (r : ℝ) • ((homothety r p)^[k] x - p) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hstep, ih, smul_smul, pow_succ']

lemma solution_aux : ∀ (n : ℕ) (r : Fin n → ℝ≥0) (p : Fin n → Plane) (C : Set Plane),
    (∀ i, 0 < r i ∧ r i < 1) → IsCompact C → C.Nonempty →
    C = (⋃ i, homothety (r i) (p i) '' C) →
    convexHull ℝ C = convexHull ℝ (Set.range p) := by
  intro n r p C hr hCcomp hCne hCeq
  have hrange_sub : Set.range p ⊆ C := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨x₀, hx₀⟩ := hCne
    have hmem : ∀ k : ℕ, (homothety (r i) (p i))^[k] x₀ ∈ C := by
      intro k
      induction k with
      | zero => exact hx₀
      | succ k ih =>
        rw [Function.iterate_succ_apply', hCeq]
        exact Set.mem_iUnion.mpr ⟨i, (homothety (r i) (p i))^[k] x₀, ih, rfl⟩
    have hlim : Filter.Tendsto (fun k : ℕ => (homothety (r i) (p i))^[k] x₀)
        Filter.atTop (nhds (p i)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm : (fun k : ℕ => ‖(homothety (r i) (p i))^[k] x₀ - p i‖) =
          (fun k : ℕ => (r i : ℝ) ^ k * ‖x₀ - p i‖) := by
        ext k
        rw [homothety_iterate, norm_smul, Real.norm_of_nonneg (pow_nonneg (r i).coe_nonneg k)]
      rw [hnorm]
      have hr0 : (0 : ℝ) ≤ (r i : ℝ) := (r i).coe_nonneg
      have hr1 : (r i : ℝ) < 1 := hr i |>.2
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const ‖x₀ - p i‖
    exact hCcomp.isClosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem)
  set K : Set Plane := convexHull ℝ (Set.range p)
  have hKne : K.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hCne
    rw [hCeq] at hx₀
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp hx₀
    exact ⟨p i, subset_convexHull ℝ (Set.range p) ⟨i, rfl⟩⟩
  have hKcomp : IsCompact K := (Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)
  have hKconv : Convex ℝ K := convex_convexHull ℝ (Set.range p)
  have hCsub : C ⊆ K := by
    have hcont : ContinuousOn (fun x : Plane => Metric.infDist x K) C :=
      Metric.continuous_infDist_pt K |>.continuousOn
    obtain ⟨x_max, hx_maxC, hmax⟩ := hCcomp.exists_isMaxOn hCne hcont
    set D : ℝ := Metric.infDist x_max K
    have hD_zero : D = 0 := by
      have hD_nn : 0 ≤ D := Metric.infDist_nonneg
      have hx_in : x_max ∈ ⋃ i, homothety (r i) (p i) '' C := hCeq ▸ hx_maxC
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx_in
      obtain ⟨y, hyC, hy_eq⟩ := hi
      obtain ⟨q, hqK, hq_dist⟩ := hKcomp.exists_infDist_eq_dist hKne y
      have hpK : p i ∈ K := subset_convexHull ℝ (Set.range p) ⟨i, rfl⟩
      have hr_nn : (0 : ℝ) ≤ (r i : ℝ) := (r i).coe_nonneg
      have hr_lt : (r i : ℝ) < 1 := (hr i).2
      have hq'K : homothety (r i) (p i) q ∈ K :=
        hKconv hqK hpK hr_nn (by linarith : 0 ≤ 1 - (r i : ℝ)) (by ring)
      have hdist_eq : dist x_max (homothety (r i) (p i) q) = (r i : ℝ) * dist y q := by
        rw [← hy_eq, dist_eq_norm, dist_eq_norm, homothety, homothety]
        have hsub : ((r i : ℝ) • y + (1 - (r i : ℝ)) • p i) -
            ((r i : ℝ) • q + (1 - (r i : ℝ)) • p i) = (r i : ℝ) • (y - q) := by
          rw [smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hr_nn]
      have hD_le : D ≤ (r i : ℝ) * D := by
        calc D = Metric.infDist x_max K := rfl
          _ ≤ dist x_max (homothety (r i) (p i) q) := Metric.infDist_le_dist_of_mem hq'K
          _ = (r i : ℝ) * dist y q := hdist_eq
          _ = (r i : ℝ) * Metric.infDist y K := by rw [hq_dist]
          _ ≤ (r i : ℝ) * D := mul_le_mul_of_nonneg_left (hmax hyC) hr_nn
      nlinarith
    intro x hxC
    have hle : Metric.infDist x K ≤ D := hmax hxC
    have hinf0 : Metric.infDist x K = 0 :=
      le_antisymm (by linarith) Metric.infDist_nonneg
    exact (hKcomp.isClosed.mem_iff_infDist_zero hKne).mpr hinf0
  apply le_antisymm
  · exact convexHull_min hCsub hKconv
  · exact convexHull_mono hrange_sub

end OMA.S_arxiv_2407_04837

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_04837.main := OMA.S_arxiv_2407_04837.solution_aux
