import OMAStatements.S_mo_424343

-- Reduction mo-424343.R1 of Counterexamples to the Ahlfors measure conjecture in higher dimensions
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_424343_R1

open Set Filter MeasureTheory
open scoped ENNReal Topology
open OMA.S_mo_424343

/-- A proper limit set forces convergence of the Poincaré series at the boundary
dimension. The inverse time coordinate is the hyperbolic secant of the orbit distance. -/
def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ Γ : Subgroup (Matrix.GeneralLinearGroup (LorentzIndex n) ℝ),
      Γ.FG → (∀ g : Γ, IsHyperbolicIsometry g.val.val) →
      IsDiscrete (range fun g : Γ => g.val.val) →
      limitSet Γ ≠ Metric.sphere 0 1 →
      (∑' g : Γ, ENNReal.ofReal ((g.val.val (Sum.inr ()) (Sum.inr ()))⁻¹) ^
        ((n : ℝ) - 1)) ≠ ⊤

/-- The part of a proper limit set outside the fixed-aperture conical shadows is null.
The shadow aperture may depend on the boundary point. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ Γ : Subgroup (Matrix.GeneralLinearGroup (LorentzIndex n) ℝ),
      Γ.FG → (∀ g : Γ, IsHyperbolicIsometry g.val.val) →
      IsDiscrete (range fun g : Γ => g.val.val) →
      limitSet Γ ≠ Metric.sphere 0 1 →
      Measure.hausdorffMeasure ((n : ℝ) - 1)
        (limitSet Γ \ {x | ∃ k : ℕ, ∀ F : Finset Γ, ∃ g : Γ, g ∉ F ∧
          x ∈ Metric.closedEBall (orbitPoint g.val.val)
            (((k : ℝ≥0∞) + 1) * ENNReal.ofReal ((g.val.val (Sum.inr ()) (Sum.inr ()))⁻¹))}) = 0

/-- A finite total diameter cost makes the points covered by every tail Hausdorff null. -/
theorem hausdorffNullOfTailCovers {X ι : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Countable ι]
    {d : ℝ} (hd : 0 < d) (s : Set X) (A : ι → Set X) (r : ι → ℝ≥0∞)
    (hr : ∀ i, Metric.ediam (A i) ≤ r i) (hsum : (∑' i, r i ^ d) ≠ ⊤)
    (hcover : ∀ F : Finset ι, s ⊆ ⋃ i : {i // i ∉ F}, A i) :
    Measure.hausdorffMeasure d s = 0 := by
  classical
  let cost (F : Finset ι) := ∑' i : {i // i ∉ F}, r i ^ d
  have hcost : Tendsto cost atTop (𝓝 0) := ENNReal.tendsto_tsum_compl_atTop_zero hsum
  let scale (F : Finset ι) := cost F ^ d⁻¹
  have hscale : Tendsto scale atTop (𝓝 0) := by
    simpa only [scale, Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hd)] using
      (ENNReal.continuous_rpow_const (y := d⁻¹)).tendsto (0 : ℝ≥0∞) |>.comp hcost
  have hdiam (F : Finset ι) (i : {i // i ∉ F}) : Metric.ediam (A i) ≤ scale F := by
    apply (hr i).trans
    have hi : r i ^ d ≤ cost F := ENNReal.le_tsum (f := fun j : {i // i ∉ F} => r j ^ d) i
    have hp := ENNReal.rpow_le_rpow hi (inv_nonneg.mpr hd.le)
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hd.ne', ENNReal.rpow_one] at hp
    exact hp
  have hbound := Measure.hausdorffMeasure_le_liminf_tsum d s scale hscale
    (fun (F : Finset ι) (i : {i // i ∉ F}) => A i)
    (Eventually.of_forall hdiam) (Eventually.of_forall hcover)
  apply nonpos_iff_eq_zero.mp (hbound.trans ?_)
  rw [← hcost.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun F =>
    ENNReal.tsum_le_tsum fun i : {i // i ∉ F} => ENNReal.rpow_le_rpow (hr i) hd.le)

theorem main : H1 → H2 → type_of% @OMA.S_mo_424343.main := by
  intro h₁ h₂ n hn Γ hfg hiso hdisc
  classical
  by_cases hfull : limitSet Γ = Metric.sphere 0 1
  · exact Or.inl hfull
  right
  let d : ℝ := (n : ℝ) - 1
  have hd : 0 < d := by
    have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [d]
    linarith
  let w (g : Γ) : ℝ≥0∞ := ENNReal.ofReal ((g.val.val (Sum.inr ()) (Sum.inr ()))⁻¹)
  have hsum : (∑' g : Γ, w g ^ d) ≠ ⊤ := h₁ n hn Γ hfg hiso hdisc hfull
  have hsupport : Function.support (fun g : Γ => w g ^ d) = univ := by
    apply Set.eq_univ_of_forall
    intro g
    exact (ENNReal.rpow_pos_of_nonneg
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hiso g).2.1)) hd.le).ne'
  let _ : Countable Γ := Set.countable_univ_iff.mp
    (hsupport ▸ Summable.countable_support_ennreal hsum)
  let A (k : ℕ) (g : Γ) :=
    Metric.closedEBall (orbitPoint g.val.val) (((k : ℝ≥0∞) + 1) * w g)
  let S (k : ℕ) := {x | ∀ F : Finset Γ, ∃ g : Γ, g ∉ F ∧ x ∈ A k g}
  have hS (k : ℕ) : Measure.hausdorffMeasure d (S k) = 0 := by
    let C : ℝ≥0∞ := 2 * ((k : ℝ≥0∞) + 1)
    apply hausdorffNullOfTailCovers hd (S k) (A k) (fun g => C * w g)
    · intro g
      simpa only [A, C, mul_assoc] using
        (Metric.ediam_closedEBall_le (x := orbitPoint g.val.val)
          (r := ((k : ℝ≥0∞) + 1) * w g))
    · simp only [ENNReal.mul_rpow_of_nonneg _ _ hd.le, ENNReal.tsum_mul_left]
      have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hd.le hC) hsum
    · intro F x hx
      obtain ⟨g, hg, hxg⟩ := hx F
      exact mem_iUnion.mpr ⟨⟨g, hg⟩, hxg⟩
  let N := {x | ∃ k : ℕ, ∀ F : Finset Γ, ∃ g : Γ, g ∉ F ∧ x ∈ A k g}
  have hN : N = ⋃ k : ℕ, S k := by
    ext x
    simp [N, S]
  have hnull : Measure.hausdorffMeasure d N = 0 := by
    rw [hN]
    exact measure_iUnion_null hS
  have hother : Measure.hausdorffMeasure d (limitSet Γ \ N) = 0 :=
    h₂ n hn Γ hfg hiso hdisc hfull
  apply measure_mono_null (t := N ∪ (limitSet Γ \ N)) _ (measure_union_null hnull hother)
  intro x hx
  by_cases hxN : x ∈ N
  · exact Or.inl hxN
  · exact Or.inr ⟨hx, hxN⟩

end OMA.R_mo_424343_R1
