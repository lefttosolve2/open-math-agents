import OMAStatements.S_mo_392982

namespace OMA392982Proof

open OMA.S_mo_392982 MeasureTheory

private lemma distortion_nonneg {d : ℕ}
    (S : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (hS : S.Nonempty)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 ≤ distortion S hS x := by
  have hmem := Finset.min'_mem (S.image (fun y => dist x y ^ 2)) (hS.image _)
  rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
  rw [distortion, ← hy]
  exact sq_nonneg _

private lemma distortion_le_iff {d : ℕ}
    (S : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) (hS : S.Nonempty)
    {r : ℝ} (hr : 0 < r) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    distortion S hS x ≤ r ^ 2 ↔ ∃ y ∈ S, dist x y ≤ r := by
  constructor
  · intro hle
    have hmem := Finset.min'_mem (S.image (fun y => dist x y ^ 2)) (hS.image _)
    rcases Finset.mem_image.mp hmem with ⟨y, hyS, hy⟩
    rw [distortion, ← hy] at hle
    exact ⟨y, hyS, by nlinarith [dist_nonneg (x := x) (y := y)]⟩
  · rintro ⟨y, hyS, hle⟩
    have h1 : distortion S hS x ≤ dist x y ^ 2 :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hyS)
    nlinarith [dist_nonneg (x := x) (y := y)]

private lemma main_proof :
    ∀ (d : ℕ)
      (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
      [IsProbabilityMeasure μ]
      (S : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
      (hS : S.Nonempty) (ε r p : ℝ),
      0 < ε → 0 < r → ε < r ^ 2 → 0 < p →
      Integrable (distortion S hS) μ →
      (∫ x, distortion S hS x ∂μ) ≤ ε →
      (∀ y ∈ S, μ.real {x | dist x y ≤ r} ≤ p) →
      (1 - ε / r ^ 2) / p ≤ (S.card : ℝ) := by
  intro d μ _ S hS ε r p _ hr _ hp hint hint_le hcap
  let E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⋃ y ∈ (S : Set _), {x | dist x y ≤ r}
  have hE_meas : MeasurableSet E :=
    Finset.measurableSet_biUnion S fun y _ =>
      (isClosed_le (continuous_id.dist continuous_const) continuous_const).measurableSet
  have hE_eq : E = {x | distortion S hS x ≤ r ^ 2} := by
    ext x
    simp only [E, Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq, distortion_le_iff S hS hr]
    exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, h⟩⟩
  have hEc_eq : Eᶜ = {x | r ^ 2 < distortion S hS x} := by
    ext x
    simp only [Set.mem_compl_iff, hE_eq, Set.mem_ofPred_eq, not_le]
  -- Union bound: `μ.real E ≤ S.card * p`
  have hE_le : μ.real E ≤ (S.card : ℝ) * p := by
    calc μ.real E
        ≤ ∑ y ∈ S, μ.real {x | dist x y ≤ r} := measureReal_biUnion_finset_le S _
      _ ≤ ∑ _y ∈ S, p := Finset.sum_le_sum fun y hy => hcap y hy
      _ = (S.card : ℝ) * p := by simp
  -- Markov's inequality: `r ^ 2 * μ.real Eᶜ ≤ ε`
  have hmarkov : r ^ 2 * μ.real Eᶜ ≤ ε := by
    have hsub : Eᶜ ⊆ {x | r ^ 2 ≤ distortion S hS x} := by
      intro x hx
      rw [hEc_eq] at hx
      exact le_of_lt (show r ^ 2 < distortion S hS x from hx)
    have h1 := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ (distortion_nonneg S hS)) hint (r ^ 2)
    have h2 : μ.real Eᶜ ≤ μ.real {x | r ^ 2 ≤ distortion S hS x} :=
      measureReal_mono hsub
    have h3 : r ^ 2 * μ.real Eᶜ ≤ r ^ 2 * μ.real {x | r ^ 2 ≤ distortion S hS x} :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
    exact le_trans h3 (le_trans h1 hint_le)
  -- Complement identity: `μ.real E + μ.real Eᶜ = 1`
  have hcompl : μ.real E + μ.real Eᶜ = 1 := by
    have h := measureReal_add_measureReal_compl (μ := μ) hE_meas
    simpa [Measure.real, measure_univ] using h
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hEc_le : μ.real Eᶜ ≤ ε / r ^ 2 := (le_div_iff₀' hr2_pos).mpr hmarkov
  rw [div_le_iff₀ hp]
  linarith

end OMA392982Proof

theorem OMA.solution : type_of% @OMA.S_mo_392982.main :=
  OMA392982Proof.main_proof
