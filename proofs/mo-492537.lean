import OMAStatements.S_mo_492537
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A counterexample to equation (1) away from the base law

Source: https://mathoverflow.net/questions/492537
Credit: @lzhzju

On the real line take half the second moment. Its Lions derivative is the
identity field. The first coordinate of any coupling out of the point mass at
zero is zero almost surely. The proposed first-order term is therefore the
zero functional. At the point mass at one its derivative in the direction of
a small translation cannot equal the identity field.
-/

open MeasureTheory OMA.S_mo_492537

namespace OMA.WassersteinCounterexample

private noncomputable def energy (μ : Law ℝ) : ℝ := (∫ x, x ^ 2 ∂μ.measure) / 2

private def field (_ : Measure ℝ) (x : ℝ) : ℝ := x

private theorem marginal_square {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
    {μ : Measure ℝ} {X : Ω → ℝ} (h : MeasurePreserving X ρ μ) :
    ∫ x, x ^ 2 ∂μ = ∫ q, (X q) ^ 2 ∂ρ := by
  rw [← h.map_eq]
  exact integral_map h.aemeasurable (continuous_id.pow 2).aestronglyMeasurable

private theorem cost_square {μ ν : Law ℝ} (π : Plan μ ν) :
    cost π ^ 2 = ∫ q, (q.2 - q.1) ^ 2 ∂π.measure := by
  simp only [cost, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private theorem energy_identity {μ ν : Law ℝ} (π : Plan μ ν) :
    energy ν - energy μ - firstTerm id π = cost π ^ 2 / 2 := by
  have hx : MemLp (fun q : ℝ × ℝ => q.1) 2 π.measure := μ.moment.comp_measurePreserving π.first
  have hy : MemLp (fun q : ℝ × ℝ => q.2) 2 π.measure := ν.moment.comp_measurePreserving π.second
  have hd : MemLp (fun q : ℝ × ℝ => q.2 - q.1) 2 π.measure := hy.sub hx
  have hprod : Integrable (fun q : ℝ × ℝ => q.1 * (q.2 - q.1)) π.measure :=
    hx.integrable_mul hd
  have hsum : (∫ q, q.2 ^ 2 ∂π.measure) =
      (∫ q, q.1 ^ 2 ∂π.measure) + 2 * (∫ q, q.1 * (q.2 - q.1) ∂π.measure) +
      ∫ q, (q.2 - q.1) ^ 2 ∂π.measure := by
    calc
      _ = ∫ q, (q.1 ^ 2 + 2 * (q.1 * (q.2 - q.1))) + (q.2 - q.1) ^ 2 ∂π.measure :=
        integral_congr_ae (Filter.Eventually.of_forall fun q => by ring)
      _ = _ := by
        have hleft : Integrable (fun q : ℝ × ℝ => q.1 ^ 2 + 2 * (q.1 * (q.2 - q.1)))
            π.measure := hx.integrable_sq.add (hprod.const_mul 2)
        rw [integral_add hleft hd.integrable_sq,
          integral_add hx.integrable_sq (hprod.const_mul 2), integral_const_mul]
  simp only [energy, firstTerm, id_eq, Real.inner_apply, cost_square]
  rw [marginal_square π.second, marginal_square π.first]
  linarith

private theorem energy_derivative (μ : Law ℝ) : HasLionsDerivative energy μ (field μ.measure) := by
  refine ⟨μ.moment, fun ε hε => ⟨2 * ε, by linarith, ?_⟩⟩
  intro ν π h
  change |energy ν - energy μ - firstTerm id π| ≤ ε * cost π
  rw [energy_identity, abs_of_nonneg (by positivity)]
  have hn : 0 ≤ cost π := Real.sqrt_nonneg _
  nlinarith [mul_nonneg hn (sub_nonneg.mpr h.le)]

private theorem field_lipschitz : ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ ν : Law ℝ) (x y : ℝ),
    ‖field μ.measure x - field ν.measure y‖ ≤ K * (w₂ μ ν + ‖x - y‖) := by
  refine ⟨1, by norm_num, fun μ ν x y => ?_⟩
  have hw : 0 ≤ w₂ μ ν := Real.sInf_nonneg fun _ ⟨π, he⟩ => he ▸ Real.sqrt_nonneg _
  simp only [field, one_mul]
  linarith

private theorem integral_step (x y : ℝ) :
    (∫ t in (0 : ℝ)..1, inner ℝ ((x + t • (y - x)) - x) (y - x)) =
      (y - x) ^ 2 / 2 := by
  calc
    _ = ∫ t in (0 : ℝ)..1, t * (y - x) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      simp only [Real.inner_apply, smul_eq_mul]
      ring
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_id]; ring

private theorem energy_expansion {μ ν : Law ℝ} (π : Plan μ ν) :
    energy ν - energy μ = firstTerm (field μ.measure) π + remainder field π := by
  have hr : remainder field π = cost π ^ 2 / 2 := by
    simp only [remainder, field, integral_step, integral_div, cost_square]
  rw [hr]
  change energy ν - energy μ = firstTerm id π + cost π ^ 2 / 2
  linarith [energy_identity π]

private noncomputable def atom (x : ℝ) : Law ℝ where
  measure := Measure.dirac x
  probability := inferInstance
  moment := (memLp_two_iff_integrable_sq continuous_id.aestronglyMeasurable).mpr
    (integrable_dirac (by simp))

private noncomputable def atomPlan (x y : ℝ) : Plan (atom x) (atom y) where
  measure := Measure.dirac (x, y)
  first := ⟨measurable_fst, Measure.map_dirac _⟩
  second := ⟨measurable_snd, Measure.map_dirac _⟩

private theorem firstTerm_at_zero {ν : Law ℝ} (π : Plan (atom 0) ν) :
    firstTerm (field (atom 0).measure) π = 0 := by
  have ha : ∀ᵐ x ∂(atom 0).measure, x = 0 := by simp [atom, ae_dirac_eq]
  have hx : ∀ᵐ q ∂π.measure, q.1 = 0 := π.first.quasiMeasurePreserving.ae ha
  calc
    _ = ∫ _ : ℝ × ℝ, (0 : ℝ) ∂π.measure := by
      apply integral_congr_ae
      filter_upwards [hx] with q hq
      simp [field, hq]
    _ = _ := integral_zero _ _

theorem no_selection : ¬ (type_of% @OMA.S_mo_492537.main) := by
  intro h
  obtain ⟨P, hD, _, _⟩ := h ℝ energy field energy_derivative field_lipschitz (atom 0)
    (fun _ π => energy_expansion π)
  obtain ⟨δ, hδ, hsmall⟩ := (hD (atom 1)).2 (1 / 2) (by norm_num)
  let t : ℝ := δ / 2
  have ht : 0 < t := by dsimp [t]; linarith
  let π := atomPlan 1 (1 + t)
  have hc : cost π = t := by
    simp [π, cost, atomPlan, Real.norm_eq_abs, Real.sqrt_sq ht.le]
  have hl : firstTerm (field (atom 0).measure) π = t := by
    simp [π, firstTerm, atomPlan, field]
  have hin := hsmall (atom (1 + t)) π (by rw [hc]; dsimp [t]; linarith)
  simp only [firstTerm_at_zero, hc, hl, sub_self, zero_sub, abs_neg, abs_of_pos ht] at hin
  linarith

end OMA.WassersteinCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492537.main) :=
  OMA.WassersteinCounterexample.no_selection
