import OMAStatements.S_mo_116167
import Mathlib

open MeasureTheory Set

namespace OMA.Sol116167

noncomputable def F (t : ℝ) : ℝ := max t (2 * t - 1)

noncomputable def G (t : ℝ) : ℝ := min t ((t + 1) / 2)

noncomputable def U (_ : ℝ) (z : ℝ) : ℝ := (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z

theorem ballC (c : ℝ) : ∫ _ in Metric.ball (0 : ℝ) 1, c = 2 * c := by
  rw [setIntegral_const, Real.ball_eq_Ioo]
  simp [Measure.real, Real.volume_Ioo]
  norm_num

theorem ballI (c : ℝ) :
    ∫ z in Metric.ball (0 : ℝ) 1, (Ioi (0 : ℝ)).indicator (fun _ => c) z = c := by
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    setIntegral_const, Real.ball_eq_Ioo]
  have : Ioi (0 : ℝ) ∩ Ioo (0 - 1) (0 + 1) = Ioo 0 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]; constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, by linarith⟩
  rw [this]
  simp [Measure.real, Real.volume_Ioo]

theorem U_cases (x z : ℝ) : (0 < z ∧ U x z = 1) ∨ (¬ 0 < z ∧ U x z = 0) := by
  by_cases hz : 0 < z
  · left; exact ⟨hz, by simp [U, hz]⟩
  · right; exact ⟨hz, by simp [U, hz]⟩

end OMA.Sol116167

open OMA.Sol116167 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116167.main) := by
  intro H
  have hFnn : ∀ t, 0 ≤ t → 0 ≤ F t := fun t ht => le_max_of_le_left ht
  have hFmono : MonotoneOn F (Ici 0) := fun a _ b _ hab => max_le_max hab (by linarith)
  have hFconv : ConvexOn ℝ (Ici 0) F := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [F, smul_eq_mul]
    apply max_le
    · nlinarith [mul_le_mul_of_nonneg_left (le_max_left x (2 * x - 1)) ha,
        mul_le_mul_of_nonneg_left (le_max_left y (2 * y - 1)) hb]
    · nlinarith [mul_le_mul_of_nonneg_left (le_max_right x (2 * x - 1)) ha,
        mul_le_mul_of_nonneg_left (le_max_right y (2 * y - 1)) hb]
  have hGnn : ∀ t, 0 ≤ t → 0 ≤ G t := fun t ht => le_min ht (by linarith)
  have hGmono : MonotoneOn G (Ici 0) := fun a _ b _ hab => min_le_min hab (by linarith)
  have hGconc : ConcaveOn ℝ (Ici 0) G := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [G, smul_eq_mul]
    apply le_min
    · nlinarith [mul_le_mul_of_nonneg_left (min_le_left x ((x + 1) / 2)) ha,
        mul_le_mul_of_nonneg_left (min_le_left y ((y + 1) / 2)) hb]
    · nlinarith [mul_le_mul_of_nonneg_left (min_le_right x ((x + 1) / 2)) ha,
        mul_le_mul_of_nonneg_left (min_le_right y ((y + 1) / 2)) hb]
  have hGF : ∀ t, 0 ≤ t → G (F t) = t := by
    intro t _
    simp only [F, G]
    rcases le_total t 1 with h | h
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
  have hFG : ∀ t, 0 ≤ t → F (G t) = t := by
    intro t _
    simp only [F, G]
    rcases le_total t 1 with h | h
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  have hρ : ∫ _ in Metric.ball (0 : ℝ) 1, (1 / 2 : ℝ) = 1 := by rw [ballC]; norm_num
  have hmeas : Measurable (Function.uncurry U) :=
    (measurable_const.indicator measurableSet_Ioi).comp measurable_snd
  have hbdd : ∃ C, ∀ x z, |U x z| ≤ C := ⟨1, fun x z => by
    rcases U_cases x z with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> norm_num⟩
  have key := H F G (fun _ => 1 / 2) U 1 1 one_pos one_pos hFnn hFmono hFconv hGnn hGmono hGconc
    hGF hFG continuous_const (fun _ => by norm_num) hρ hmeas hbdd
  have hin : ∀ x, ∫ z in Metric.ball (0 : ℝ) 1, |U x z| * (1 / 2 : ℝ) = 1 / 2 := by
    intro x
    refine Eq.trans ?_ (ballI (1 / 2))
    congr 1
    funext z
    rcases U_cases x z with ⟨hz, h⟩ | ⟨hz, h⟩ <;> rw [h] <;> simp [Set.indicator_apply, hz]
  have hrhs : ∀ z, G (∫ x in Metric.ball (0 : ℝ) 1, F |U x z|) * (1 / 2 : ℝ) =
      (Ioi (0 : ℝ)).indicator (fun _ => (3 / 4 : ℝ)) z := by
    intro z
    show G (∫ _ in Metric.ball (0 : ℝ) 1, F |U 0 z|) * (1 / 2 : ℝ) = _
    rw [ballC]
    rcases U_cases 0 z with ⟨hz, h⟩ | ⟨hz, h⟩ <;> rw [h] <;>
      simp [Set.indicator_apply, hz, F, G] <;> norm_num
  simp only [hin] at key
  rw [show (∫ z in Metric.ball (0 : ℝ) 1, G (∫ x in Metric.ball (0 : ℝ) 1, F |U x z|) * (1 / 2 : ℝ))
      = ∫ z in Metric.ball (0 : ℝ) 1, (Ioi (0 : ℝ)).indicator (fun _ => (3 / 4 : ℝ)) z by
      congr 1; funext z; exact hrhs z, ballI, ballC] at key
  norm_num [F, G] at key
