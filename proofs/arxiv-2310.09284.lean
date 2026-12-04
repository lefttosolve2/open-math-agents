import OMAStatements.S_arxiv_2310_09284
import Mathlib

namespace OMA.P2310
open MeasureTheory OMA.S_arxiv_2310_09284

noncomputable def q (v : ℝ) (b : Bool) : ℝ := if b then v else 1 - v

instance berFinite (v : ℝ) : IsFiniteMeasure (ber v) := ⟨by simp [ber]⟩

lemma ber_single (v : ℝ) (b : Bool) : ber v {b} = ENNReal.ofReal (q v b) := by
  cases b <;> simp [ber, q]

lemma P_single (m : ℕ) (v : ℝ) (hv0 : 0 < v) (hv1 : v < 1) (x : Fin m → Bool) :
    P m v {x} = ENNReal.ofReal (∏ i, q v (x i)) := by
  rw [show ({x} : Set (Fin m → Bool)) = Set.univ.pi (fun i => {x i}) by
    ext y; simp [funext_iff]]
  rw [P, Measure.pi_pi]
  simp only [ber_single]
  rw [ENNReal.ofReal_prod_of_nonneg]
  intro i _
  unfold q; split_ifs <;> linarith

lemma real_id (m : ℕ) (u w : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (hw0 : 0 < w) (hw1 : w < 1)
    (x : Fin m → Bool) :
    ∏ i, q w (x i) = dens m u w x * ∏ i, q u (x i) := by
  unfold dens
  rw [Finset.mul_sum, Real.exp_sum, show ((1 - w) / (1 - u)) ^ m = ∏ _i : Fin m, ((1 - w) / (1 - u)) by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hu' : 0 < 1 - u := by linarith
    have hw' : 0 < 1 - w := by linarith
    have hL : Real.exp (Real.log (w / (1 - w)) - Real.log (u / (1 - u))) =
        (w / (1 - w)) / (u / (1 - u)) := by
      rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
    cases x i
    · simp [q]
      field_simp
    · simp only [q, if_true, mul_one]
      rw [hL]
      field_simp

lemma part1 (m : ℕ) (u w : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    P m w = (P m u).withDensity (fun x => ENNReal.ofReal (dens m u w x)) := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac]
  rw [smul_eq_mul, mul_comm, P_single m w hw0 hw1, P_single m u hu0 hu1, ← ENNReal.ofReal_mul, real_id m u w hu0 hu1 hw0 hw1]
  unfold dens
  positivity

end OMA.P2310

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09284.main := by
  intro m u w hu0 hu1 hw0 hw1
  have h1 := OMA.P2310.part1 m u w hu0 hu1 hw0 hw1
  have h2 := OMA.P2310.part1 m w u hw0 hw1 hu0 hu1
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]; exact MeasureTheory.withDensity_absolutelyContinuous _ _
  · rw [h2]; exact MeasureTheory.withDensity_absolutelyContinuous _ _
