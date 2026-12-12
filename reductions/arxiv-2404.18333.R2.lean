import OMAStatements.S_arxiv_2404_18333
import Mathlib

/-!
# Passage to the limit for stationary Bingham flow
Credit: @Genbox. The regularized equation below follows @MBimrose's R1
and equation (2.4) in https://arxiv.org/abs/2404.18333.

The estimate is needed only for the regularized solutions. Approximation
only needs to hold against derivatives of individual test functions.
This formulation avoids the undefined integrals in R1.H4 (issue 271409).
The weak derivative is constructed here using Banach-Alaoglu and Riesz
representation. No compactness or limit-passage hypothesis remains.
-/

namespace OMA.R_arxiv_2404_18333_R2

open MeasureTheory Set Filter OMA.S_arxiv_2404_18333
open scoped ContDiff Topology

-- A single vector represents all convergent scalar pairings, even when
-- the sequence itself has several weak accumulation points.
lemma represent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (v : ℕ → E) (C : ℝ) (hb : ∀ n, ‖v n‖ ≤ C) :
    ∃ z : E, ‖z‖ ≤ C ∧ ∀ (y : E) (b : ℝ),
      Tendsto (fun n => inner ℝ (v n) y) atTop (𝓝 b) → inner ℝ z y = b := by
  let R := InnerProductSpace.toDual ℝ E
  let F : ℕ → WeakDual ℝ E := fun n => StrongDual.toWeakDual (R (v n))
  let L := Filter.map F atTop
  have hc := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) C
  have hs : L ≤ 𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) C) := by
    apply le_principal_iff.mpr
    apply Filter.mem_map.mpr
    apply Eventually.of_forall
    intro n
    change R (v n) ∈ Metric.closedBall (0 : StrongDual ℝ E) C
    simpa [Metric.mem_closedBall] using hb n
  obtain ⟨f,hf,hcl⟩ := hc hs
  obtain ⟨z,hz⟩ := R.surjective (WeakDual.toStrongDual f)
  refine ⟨z,?_,?_⟩
  · change WeakDual.toStrongDual f ∈ Metric.closedBall (0 : StrongDual ℝ E) C at hf
    rw [← hz] at hf
    simpa [Metric.mem_closedBall] using hf
  intro y b ht
  let g : WeakDual ℝ E → ℝ := fun u => u y
  have hg : Continuous g := WeakDual.eval_continuous y
  have hlim : Tendsto g L (𝓝 b) := by
    apply tendsto_map'_iff.mpr
    exact ht
  have : NeBot (𝓝 f ⊓ L) := hcl
  have he : g f = b := tendsto_nhds_unique
    (hg.continuousAt.tendsto.mono_left (inf_le_left : 𝓝 f ⊓ L ≤ 𝓝 f))
    (hlim.mono_left inf_le_right)
  change R z y = b
  rw [hz]
  exact he

lemma pairing {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply,hx,hy]

lemma passLimit {d : ℕ} (Ω : Set (Space d)) (k : Fin d)
    (u : Space d → ℝ) (v : ℕ → Space d → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n, ∃ w : Space d → ℝ, MemLp w 2 (volume.restrict Ω) ∧
      IsWeakPartial Ω k (v n) w ∧ (∫ x in Ω, (w x)^2) ≤ C^2)
    (ht : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Tendsto (fun n => ∫ x in Ω, v n x * coordinateDerivative k φ x)
        atTop (𝓝 (∫ x in Ω, u x * coordinateDerivative k φ x))) :
    ∃ w : Space d → ℝ, MemLp w 2 (volume.restrict Ω) ∧ IsWeakPartial Ω k u w := by
  choose w hw hder hbound using hb
  let μ := volume.restrict Ω
  let V : ℕ → Lp ℝ 2 μ := fun n => (hw n).toLp (w n)
  have hn : ∀ n, ‖V n‖ ≤ C := by
    intro n
    have hh : ‖V n‖^2 ≤ C^2 := by
      rw [← real_inner_self_eq_norm_sq]
      unfold V
      rw [pairing]
      simpa only [sq] using hbound n
    nlinarith
  obtain ⟨z,_,hz⟩ := represent V C hn
  refine ⟨z,Lp.memLp z,?_⟩
  intro φ hd hs hΩ
  have hp : MemLp φ 2 μ := hd.continuous.memLp_of_hasCompactSupport hs
  have h := (ht φ hd hs hΩ).neg
  have he := hz (hp.toLp φ) (-(∫ x in Ω, u x * coordinateDerivative k φ x)) (by
    apply h.congr'
    filter_upwards with n
    rw [hder n φ hd hs hΩ, neg_neg]
    exact (pairing (hw n) hp).symm)
  rw [L2.inner_def] at he
  have hf : (∫ x in Ω, z x * φ x) = -(∫ x in Ω, u x * coordinateDerivative k φ x) := by
    rw [← he]
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with x hx
    rw [Real.inner_apply,hx]
  rw [hf, neg_neg]

/-- Uniform second derivative estimate for the regularized equation.
The constant is independent of the regularization parameter and solution. -/
def H1 : Prop :=
  ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ Ω : Set (Space d), IsC31Domain Ω →
    ∀ (g : ℝ), 0 ≤ g → ∀ (f : Field d),
      (∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (u : Field d) (D : Gradient d),
        (IsH1WithGradient Ω u D ∧ HasZeroDivergenceAndNormalTrace Ω u ∧
          ∀ (v : Field d) (Dv : Gradient d),
            IsH1WithGradient Ω v Dv → HasZeroDivergenceAndNormalTrace Ω v →
            (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, D x i j * Dv x i j) +
              (∫ x in Ω, g * ((∑ i : Fin d, ∑ j : Fin d, D x i j * Dv x i j) /
                Real.sqrt ((frobeniusNorm (D x)) ^ 2 + ε ^ 2)))
              = ∫ x in Ω, ∑ i : Fin d, f x i * v x i) →
          ∀ i j k : Fin d, ∃ w : Space d → ℝ,
            MemLp w 2 (volume.restrict Ω) ∧ IsWeakPartial Ω k (fun x => D x i j) w ∧
              (∫ x in Ω, (w x) ^ 2) ≤ C ^ 2

/-- Distributional approximation by solutions of the regularized equation.
Both gradients are in L² by the hypotheses on their solutions. -/
def H2 : Prop :=
  ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ Ω : Set (Space d), IsC31Domain Ω →
    ∀ (g : ℝ), 0 ≤ g → ∀ (f u : Field d) (D : Gradient d),
      (∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω)) →
      SolvesStationaryInequality Ω g f u D →
      ∃ (ε : ℕ → ℝ) (U : ℕ → Field d) (V : ℕ → Gradient d),
        (∀ n, 0 < ε n ∧ ε n ≤ 1) ∧
        (∀ n : ℕ,
          IsH1WithGradient Ω (U n) (V n) ∧ HasZeroDivergenceAndNormalTrace Ω (U n) ∧
            ∀ (v : Field d) (Dv : Gradient d),
              IsH1WithGradient Ω v Dv → HasZeroDivergenceAndNormalTrace Ω v →
              (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, V n x i j * Dv x i j) +
                (∫ x in Ω, g * ((∑ i : Fin d, ∑ j : Fin d, V n x i j * Dv x i j) /
                  Real.sqrt ((frobeniusNorm (V n x)) ^ 2 + (ε n) ^ 2)))
                = ∫ x in Ω, ∑ i : Fin d, f x i * v x i) ∧
        ∀ (i j k : Fin d) (φ : Space d → ℝ),
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          Tendsto (fun n => ∫ x in Ω, V n x i j * coordinateDerivative k φ x)
            atTop (𝓝 (∫ x in Ω, D x i j * coordinateDerivative k φ x))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2404_18333.main := by
  intro estimate approx d hd Ω hΩ g hg f u D hf sol i j k
  obtain ⟨C,hC,uniform⟩ := estimate d hd Ω hΩ g hg f hf
  obtain ⟨ε,U,V,hε,reg,conv⟩ := approx d hd Ω hΩ g hg f u D hf sol
  exact passLimit Ω k (fun x => D x i j) (fun n x => V n x i j) C hC
    (fun n => uniform (ε n) (hε n).1 (hε n).2 (U n) (V n) (reg n) i j k)
    (conv i j k)

end OMA.R_arxiv_2404_18333_R2