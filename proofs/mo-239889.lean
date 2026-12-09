import OMAStatements.S_mo_239889

open OMA.S_mo_239889
open MeasureTheory
open scoped ENNReal NNReal

private lemma collapse_aux {ε : ℝ} (hε : 0 < ε) (d : ℝ → ℝ → ℝ)
    (hc : ∀ a b, 0 < dist a b → dist a b < ε → d a b = d a a) :
    ¬ (∀ a b, d a b = 0 ↔ a = b) ∧
      ((∀ a, d a a = 0) → ∀ a b, 0 < dist a b → dist a b < ε → d a b = 0) := by
  have hdist : dist (0 : ℝ) (ε / 2) = ε / 2 := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hε)]
  constructor
  · intro hs
    have hpos : 0 < dist (0 : ℝ) (ε / 2) := by
      rw [hdist]
      exact half_pos hε
    have hlt : dist (0 : ℝ) (ε / 2) < ε := by
      rw [hdist]
      linarith
    have hzero : d 0 (ε / 2) = 0 :=
      (hc 0 (ε / 2) hpos hlt).trans ((hs 0 0).2 rfl)
    have heq : (0 : ℝ) = ε / 2 := (hs 0 (ε / 2)).1 hzero
    linarith
  · intro hd a b hab hlt
    exact (hc a b hab hlt).trans (hd a)

theorem OMA.solution : type_of% @OMA.S_mo_239889.main := by
  intro P hP hstart ε hε T hT g h f
  dsimp only
  intro d hd
  have hD : ∀ a b : ℝ, dist a b < ε →
      (∫⁻ w, commute ε a b w ∂P a) = 0 := by
    intro a b hab
    have hc : ∀ᵐ w ∂P a, commute ε a b w = 0 := by
      filter_upwards [hstart a] with w hw
      apply le_antisymm
      · apply sInf_le
        refine ⟨0, 0, le_rfl, ?_, hw, ?_⟩
        · change w 0 ∈ Metric.ball b ε
          rw [hw]
          exact Metric.mem_ball.mpr hab
        · simp
      · exact zero_le
    calc
      (∫⁻ w, commute ε a b w ∂P a) =
          ∫⁻ _w, (0 : ℝ≥0∞) ∂P a := lintegral_congr_ae hc
      _ = 0 := by simp
  have hQ : ∀ a b : ℝ, dist a b < ε → P a (hit ε b T) = 1 := by
    intro a b hab
    have ha : ∀ᵐ w ∂P a, w ∈ hit ε b T := by
      filter_upwards [hstart a] with w hw
      refine ⟨0, hT, ?_⟩
      change w 0 ∈ Metric.ball b ε
      rw [hw]
      exact Metric.mem_ball.mpr hab
    have heq : hit ε b T =ᵐ[P a] (Set.univ : Set PathR) := by
      filter_upwards [ha] with w hw
      exact propext ⟨fun _ => Set.mem_univ w, fun _ => hw⟩
    have : IsProbabilityMeasure (P a) := hP a
    calc
      P a (hit ε b T) = P a Set.univ := measure_congr heq
      _ = 1 := measure_univ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl
  · apply collapse_aux hε
    intro a b _ hab
    rw [hD a b hab, hD a a (by simpa using hε)]
  · apply collapse_aux hε
    intro a b _ hab
    rw [hQ a b hab, hQ a a (by simpa using hε)]
