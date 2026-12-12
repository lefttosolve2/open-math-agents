import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R1

-- Reduction of the smooth-observable step to a geometric realization and
-- equidistribution for the squared trace of the second fundamental form.
-- Credit: @yilinma9680-cmyk

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R1_H1_R1

open Filter Manifold MeasureTheory OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold BigOperators

noncomputable section

/-- Realize a prescribed smooth observable as a difference of squared
vector Laplacians of two embeddings with the original intrinsic geometry.
The scalar operator, curvature sign and volume are given in source terms.
Straight and circular scalar coordinates of equal speed give a geometric
construction, since bending changes the squared Laplacian by |grad h|^4. -/
def H1 : Prop :=
    ∀ (d e : ℕ), 2 ≤ d →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
      [IsManifold 𝓘(ℝ, Coordinates d) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ F : M → Ambient e,
      IsSmoothEmbedding 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Ambient e) ∞ F →
      NegativelyCurved (d := d) F →
    ∀ μ : Measure M, IsInducedVolume (d := d) F μ →
    let L {p : ℕ} (G : M → Ambient p) (v : M → ℝ) (x : M) :=
      let C := chartAt (Coordinates d) x
      laplaceBeltrami (G ∘ C.symm) (v ∘ C.symm) (C x)
    let K {p : ℕ} (G : M → Ambient p) (x : M) := ∑ i, L G (fun y => G y i) x ^ 2
    ∀ a : M → ℝ, ContMDiff 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ) ∞ a →
    ∃ (p : ℕ) (P Q : M → Ambient p),
      (∀ G : M → Ambient p, G = P ∨ G = Q →
        IsSmoothEmbedding 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Ambient p) ∞ G ∧
        NegativelyCurved (d := d) G ∧ IsInducedVolume (d := d) G μ ∧
        (∀ (v : M → ℝ) (x : M), L G v x = L F v x) ∧ Continuous (K G)) ∧
      ∀ x, a x = K P x - K Q x

/-- For each embedding test only the squared norm of its own vector
Laplacian. Equivalently, this controls the order-one correction to the
summed second spectral transition moment of its ambient coordinates. -/
def H2 : Prop :=
    ∀ (d e : ℕ), 2 ≤ d →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
      [IsManifold 𝓘(ℝ, Coordinates d) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ F : M → Ambient e,
      IsSmoothEmbedding 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Ambient e) ∞ F →
      NegativelyCurved (d := d) F →
    ∀ μ : Measure M, IsInducedVolume (d := d) F μ →
    0 < μ Set.univ → μ Set.univ < ⊤ →
    ∀ (u : ℕ → M → ℝ) (E : ℕ → ℝ),
      (∀ n, IsLaplaceEigenfunction (d := d) F (u n) (E n)) →
      Tendsto E atTop atTop →
      (∀ n, ∫ x, (u n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ) = 1) →
    let L {p : ℕ} (G : M → Ambient p) (v : M → ℝ) (x : M) :=
      let C := chartAt (Coordinates d) x
      laplaceBeltrami (G ∘ C.symm) (v ∘ C.symm) (C x)
    let K {p : ℕ} (G : M → Ambient p) (x : M) := ∑ i, L G (fun y => G y i) x ^ 2
    Tendsto (fun n => ∫ x, K F x * (u n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ))
      atTop (nhds (∫ x, K F x ∂((μ Set.univ)⁻¹ • μ)))

theorem main : H1 → H2 → OMA.R_wp_quantum_unique_ergodicity_conjecture_R1.H1 := by
  intro geom scalar d e hd M _ _ _ _ _ _ _ _ _ F hF hneg μ hμ hp hf u E he hE hn a ha
  let L {p : ℕ} (G : M → Ambient p) (v : M → ℝ) (x : M) :=
    let C := chartAt (Coordinates d) x
    laplaceBeltrami (G ∘ C.symm) (v ∘ C.symm) (C x)
  let K {p : ℕ} (G : M → Ambient p) (x : M) := ∑ i, L G (fun y => G y i) x ^ 2
  let ν := (μ Set.univ)⁻¹ • μ
  let _ : IsProbabilityMeasure ν := ⟨by
    change (μ Set.univ)⁻¹ * μ Set.univ = 1
    exact ENNReal.inv_mul_cancel hp.ne' hf.ne⟩
  obtain ⟨p, P, Q, h, ha'⟩ := geom d e hd M F hF hneg μ hμ a ha
  have go (G : M → Ambient p) (hG : G = P ∨ G = Q) :
      Continuous (K G) ∧ Tendsto (fun n => ∫ x, K G x * (u n x) ^ 2 ∂ν)
        atTop (nhds (∫ x, K G x ∂ν)) := by
    obtain ⟨hemb, hcurv, hvol, hL, hK⟩ := h G hG
    refine ⟨hK, scalar d p hd M G hemb hcurv μ hvol hp hf u E (fun n => ⟨(he n).1, ?_⟩) hE hn⟩
    intro x
    exact (hL (u n) x).trans ((he n).2 x)
  obtain ⟨hP, tP⟩ := go P (Or.inl rfl)
  obtain ⟨hQ, tQ⟩ := go Q (Or.inr rfl)
  have hi (b : M → ℝ) (hb : Continuous b) : Integrable b ν :=
    hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlim := tP.sub tQ
  have hw (n : ℕ) : (∫ x, a x * (u n x) ^ 2 ∂ν) =
      (∫ x, K P x * (u n x) ^ 2 ∂ν) - ∫ x, K Q x * (u n x) ^ 2 ∂ν := by
    have hPI : Integrable (fun x => K P x * (u n x) ^ 2) ν :=
      hi _ (hP.mul ((he n).1.continuous.pow 2))
    have hQI : Integrable (fun x => K Q x * (u n x) ^ 2) ν :=
      hi _ (hQ.mul ((he n).1.continuous.pow 2))
    rw [← integral_sub hPI hQI]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change a x * (u n x) ^ 2 = K P x * (u n x) ^ 2 - K Q x * (u n x) ^ 2
      rw [ha' x, sub_mul]
  have hm : (∫ x, a x ∂ν) = (∫ x, K P x ∂ν) - ∫ x, K Q x ∂ν := by
    rw [← integral_sub (hi _ hP) (hi _ hQ)]
    exact integral_congr_ae (Eventually.of_forall ha')
  change Tendsto (fun n => ∫ x, a x * (u n x) ^ 2 ∂ν) atTop (nhds (∫ x, a x ∂ν))
  simpa only [hw, hm] using hlim

end
end OMA.R_wp_quantum_unique_ergodicity_conjecture_R1_H1_R1
