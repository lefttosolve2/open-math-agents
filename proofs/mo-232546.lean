import OMAStatements.S_mo_232546
open OMA.S_mo_232546
open Set Metric
namespace OMAAux_S_mo_232546

theorem main_aux : ∀ (M : Type*) [MetricSpace M] [CompleteSpace M],
    CATZero (M := M) → ∀ S : Set M, ediam (geodesicHull S) = ediam S  := by
  intro M _ _ hcat S
  have hball : ∀ (c : M) (r : ℝ), 0 ≤ r → GeodesicallyConvex {z | dist z c ≤ r} := by
    intro c r hr x y z hx hy h
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | h0
    · have : dist x z = 0 := by
        have := dist_nonneg (x := x) (y := z)
        have := dist_nonneg (x := z) (y := y)
        linarith
      rw [dist_eq_zero] at this
      exact this ▸ hx
    · set t := dist x z / dist x y with ht
      have ht0 : 0 ≤ t := div_nonneg dist_nonneg dist_nonneg
      have ht1 : t ≤ 1 := by
        rw [ht, div_le_one h0]
        have := dist_nonneg (x := z) (y := y)
        linarith
      have e1 : dist x z = t * dist x y := by
        rw [ht, div_mul_cancel₀ _ h0.ne']
      have e2 : dist z y = (1 - t) * dist x y := by
        rw [sub_mul, one_mul, ← e1]
        linarith
      have key := hcat.2 x y z c t ht0 ht1 e1 e2
      have hx2 : dist x c ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hx 2
      have hy2 : dist y c ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hy 2
      have : dist z c ^ 2 ≤ r ^ 2 := by
        have a := mul_le_mul_of_nonneg_left hx2 (sub_nonneg.mpr ht1)
        have b := mul_le_mul_of_nonneg_left hy2 ht0
        have c' : 0 ≤ t * (1 - t) * dist x y ^ 2 :=
          mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg _)
        linarith
      exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).mp this
  have hsub : S ⊆ geodesicHull S := fun x hx => Set.mem_sInter.mpr (fun K hK => hK.1 hx)
  refine le_antisymm ?_ (Metric.ediam_mono hsub)
  by_cases hD : Metric.ediam S = ⊤
  · rw [hD]; exact le_top
  set r := (Metric.ediam S).toReal with hr
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have step : ∀ c : M, (∀ s ∈ S, dist s c ≤ r) → ∀ z ∈ geodesicHull S, dist z c ≤ r := by
    intro c hc z hz
    exact Set.mem_sInter.mp hz {z | dist z c ≤ r} ⟨hc, hball c r hr0⟩
  have h1 : ∀ c ∈ S, ∀ z ∈ geodesicHull S, dist z c ≤ r := by
    intro c hc
    refine step c (fun s hs => ?_)
    rw [hr, dist_edist]
    exact ENNReal.toReal_mono hD (Metric.edist_le_ediam_of_mem hs hc)
  refine Metric.ediam_le (fun x hx y hy => ?_)
  have : dist x y ≤ r := by
    refine step y (fun s hs => ?_) x hx
    rw [dist_comm]
    exact h1 s hs y hy
  rw [edist_dist]
  exact (ENNReal.ofReal_le_ofReal this).trans (le_of_eq (ENNReal.ofReal_toReal hD))
end OMAAux_S_mo_232546

theorem OMA.solution : type_of% @OMA.S_mo_232546.main := by exact @OMAAux_S_mo_232546.main_aux
