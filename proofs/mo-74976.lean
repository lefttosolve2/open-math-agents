import OMAStatements.S_mo_74976
import Mathlib

namespace OMA.P74976
open MeasureTheory

lemma step_int (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : (n : ℝ) ≤ t) :
    (∫ s in (0 : ℝ)..t, (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ) / n) s) = (t - n) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [intervalIntegral.integral_of_le (hn'.le.trans ht),
    integral_indicator_const _ measurableSet_Ici, measureReal_restrict_apply measurableSet_Ici]
  have hset : Set.Ici (n : ℝ) ∩ Set.Ioc 0 t = Set.Icc (n : ℝ) t := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
  rw [hset, Real.volume_real_Icc_of_le ht, smul_eq_mul]
  ring

lemma sum_eq (t s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    (∑ n ∈ Finset.Icc 1 ⌊s⌋₊, (1 : ℝ) / n) =
      ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ) / n) s := by
  classical
  simp only [Set.indicator_apply, Set.mem_Ici]
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_Icc, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, h2.trans (Nat.floor_le_floor hst)⟩, ?_⟩
    exact (Nat.le_floor_iff hs).1 h2
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, (Nat.le_floor_iff hs).2 h3⟩

end OMA.P74976

theorem OMA.solution : type_of% @OMA.S_mo_74976.main := by
  intro t ht
  unfold OMA.S_mo_74976.F OMA.S_mo_74976.f
  have hcongr : Set.EqOn (fun s : ℝ => (∑ n ∈ Finset.Icc 1 ⌊s⌋₊, (1 : ℝ) / n) - Real.log s)
      (fun s => (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ) / n) s) -
        Real.log s) (Set.uIcc 0 t) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    simp only
    rw [OMA.P74976.sum_eq t s hs.1 hs.2]
  rw [intervalIntegral.integral_congr hcongr]
  have hint : ∀ n ∈ Finset.Icc 1 ⌊t⌋₊, IntervalIntegrable
      (fun s : ℝ => (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ) / n) s) MeasureTheory.volume 0 t := by
    intro n _
    refine (intervalIntegrable_const (c := (1 : ℝ) / n)).mono_fun ?_ ?_
    · exact (measurable_const.indicator measurableSet_Ici).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun s => ?_
      by_cases h : (n : ℝ) ≤ s <;> simp [h]
  have hsum : IntervalIntegrable (fun s : ℝ => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊,
      (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ) / n) s) MeasureTheory.volume 0 t := by
    have := IntervalIntegrable.sum (Finset.Icc 1 ⌊t⌋₊) hint
    rw [Finset.sum_fn] at this
    exact this
  rw [intervalIntegral.integral_sub hsum intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_finsetSum hint, integral_log]
  rw [Finset.sum_congr rfl fun n hn => OMA.P74976.step_int n (Finset.mem_Icc.1 hn).1 t
    ((Nat.le_floor_iff ht).1 (Finset.mem_Icc.1 hn).2)]
  simp only [mul_zero, Real.log_zero, sub_zero, add_zero]
  ring
