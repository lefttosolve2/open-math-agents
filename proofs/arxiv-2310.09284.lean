import OMAStatements.S_arxiv_2310_09284
import Mathlib

open OMA.S_arxiv_2310_09284
open MeasureTheory

namespace OMA.P_arxiv_2310_09284

instance instFin (u : ℝ) : IsFiniteMeasure (ber u) := by
  unfold ber; 
  refine ⟨?_⟩
  simp

theorem ber_single (u : ℝ) (b : Bool) : ber u {b} = ENNReal.ofReal (if b then u else 1 - u) := by
  cases b <;> simp [ber]

theorem coord (u w : ℝ) (hu : 0 < u) (hu1 : u < 1) (hw : 0 < w) (hw1 : w < 1) (b : Bool) :
    (if b then w else 1 - w) = ((1 - w) / (1 - u) *
      Real.exp ((Real.log (w / (1 - w)) - Real.log (u / (1 - u))) * (if b then (1 : ℝ) else 0)))
      * (if b then u else 1 - u) := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 - w := by linarith
  cases b
  · simp; field_simp
  · simp only [if_true, mul_one]
    rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
    field_simp

theorem dens_eq : ∀ (m : ℕ) (u w : ℝ), 0 < u → u < 1 → 0 < w → w < 1 →
    P m w = (P m u).withDensity (fun x => ENNReal.ofReal (dens m u w x)) := by
  intro m u w hu hu1 hw hw1
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 - w := by linarith
  apply Measure.ext_of_singleton
  intro x
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  unfold P
  rw [Measure.pi_singleton, Measure.pi_singleton]
  simp only [ber_single]
  have hd : dens m u w x = ∏ i : Fin m, ((1 - w) / (1 - u) *
      Real.exp ((Real.log (w / (1 - w)) - Real.log (u / (1 - u))) * (if x i then (1 : ℝ) else 0))) := by
    unfold dens
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, Finset.mul_sum]
  rw [hd, ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  exact coord u w hu hu1 hw hw1 (x i)

end OMA.P_arxiv_2310_09284

open OMA.P_arxiv_2310_09284 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09284.main := by
  intro m u w hu hu1 hw hw1
  have h1 := dens_eq m u w hu hu1 hw hw1
  have h2 := dens_eq m w u hw hw1 hu hu1
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]; exact withDensity_absolutelyContinuous _ _
  · rw [h2]; exact withDensity_absolutelyContinuous _ _
