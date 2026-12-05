import OMAStatements.S_mo_266357
import Mathlib

namespace Aux266357

lemma key (t a b c d : ℝ) (ht : 0 < t) (hdet : a * d - b * c = 0)
    (h : (1 + t - a) ^ 2 + b ^ 2 + c ^ 2 + (1 - d) ^ 2 ≤ 1) : a = 1 + t ∧ d = 0 := by
  have h1t : (0 : ℝ) ≤ 1 + t := by linarith
  have hS : t * ((1 + t - a) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ≤ 0 := by
    nlinarith [sq_nonneg (b - c), sq_nonneg ((1 + t - a) - d),
      mul_le_mul_of_nonneg_left h h1t]
  have hS' : (1 + t - a) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ 0 := by
    by_contra hneg
    have hneg' := not_le.mp hneg
    nlinarith [mul_pos ht hneg']
  have hu : (1 + t - a) ^ 2 ≤ 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  have hd : d ^ 2 ≤ 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg (1 + t - a)]
  have hu0 : 1 + t - a = 0 :=
    (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hu (sq_nonneg _))
  have hd0 : d = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm hd (sq_nonneg _))
  exact ⟨by linarith, hd0⟩

lemma lim_helper (g φ : ℝ → ℝ) (hg : ContinuousAt g 0) (hφ : ContinuousAt φ 0)
    (h : ∀ t, 0 < t → g t = φ t) : g 0 = φ 0 := by
  have h1 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    hg.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 0)) :=
    hφ.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 0)) :=
    h2.congr' (eventually_nhdsWithin_of_forall (fun t ht => (h t (Set.mem_Ioi.mp ht)).symm))
  exact tendsto_nhds_unique h1 h3

end Aux266357

theorem OMA.solution : type_of% @OMA.S_mo_266357.main := by
  intro F hF hdiff
  have hc : ContinuousAt F 1 := hdiff.continuousAt
  have hc00 : ContinuousAt (fun Y : OMA.S_mo_266357.Mat => F Y 0 0) 1 :=
    (continuous_id.matrix_elem 0 0).continuousAt.comp hc
  have hγ1 : Continuous (fun t : ℝ => (!![1 + t, 0; 0, 1] : OMA.S_mo_266357.Mat)) := by
    refine continuous_matrix (fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hγ2 : Continuous (fun t : ℝ => (!![1, 0; 0, 1 + t] : OMA.S_mo_266357.Mat)) := by
    refine continuous_matrix (fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have h10 : (!![1 + (0 : ℝ), 0; 0, 1] : OMA.S_mo_266357.Mat) = 1 := by
    rw [Matrix.one_fin_two]; simp
  have h20 : (!![1, 0; 0, 1 + (0 : ℝ)] : OMA.S_mo_266357.Mat) = 1 := by
    rw [Matrix.one_fin_two]; simp
  have hg1 : ContinuousAt (fun t : ℝ => F (!![1 + t, 0; 0, 1]) 0 0) 0 :=
    ContinuousAt.comp_of_eq (g := fun Y : OMA.S_mo_266357.Mat => F Y 0 0)
      (f := fun t : ℝ => (!![1 + t, 0; 0, 1] : OMA.S_mo_266357.Mat)) hc00 hγ1.continuousAt h10
  have hg2 : ContinuousAt (fun t : ℝ => F (!![1, 0; 0, 1 + t]) 0 0) 0 :=
    ContinuousAt.comp_of_eq (g := fun Y : OMA.S_mo_266357.Mat => F Y 0 0)
      (f := fun t : ℝ => (!![1, 0; 0, 1 + t] : OMA.S_mo_266357.Mat)) hc00 hγ2.continuousAt h20
  have v1 : ∀ t : ℝ, 0 < t → F (!![1 + t, 0; 0, 1]) 0 0 = 1 + t := by
    intro t ht
    obtain ⟨hdet, hmin⟩ := hF (!![1 + t, 0; 0, 1])
    have h1 := hmin (!![1 + t, 0; 0, 0]) (by simp [Matrix.det_fin_two])
    rw [Matrix.det_fin_two] at hdet
    have h1' : (1 + t - F (!![1 + t, 0; 0, 1]) 0 0) ^ 2 + (0 - F (!![1 + t, 0; 0, 1]) 0 1) ^ 2
        + (0 - F (!![1 + t, 0; 0, 1]) 1 0) ^ 2 + (1 - F (!![1 + t, 0; 0, 1]) 1 1) ^ 2
        ≤ (1 + t - (1 + t)) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 + (1 - 0) ^ 2 := h1
    exact (Aux266357.key t _ _ _ _ ht hdet (by nlinarith [h1'])).1
  have v2 : ∀ t : ℝ, 0 < t → F (!![1, 0; 0, 1 + t]) 0 0 = 0 := by
    intro t ht
    obtain ⟨hdet, hmin⟩ := hF (!![1, 0; 0, 1 + t])
    have h1 := hmin (!![0, 0; 0, 1 + t]) (by simp [Matrix.det_fin_two])
    rw [Matrix.det_fin_two] at hdet
    have h1' : (1 - F (!![1, 0; 0, 1 + t]) 0 0) ^ 2 + (0 - F (!![1, 0; 0, 1 + t]) 0 1) ^ 2
        + (0 - F (!![1, 0; 0, 1 + t]) 1 0) ^ 2 + (1 + t - F (!![1, 0; 0, 1 + t]) 1 1) ^ 2
        ≤ (1 - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 + (1 + t - (1 + t)) ^ 2 := h1
    exact (Aux266357.key t (F (!![1, 0; 0, 1 + t]) 1 1) (F (!![1, 0; 0, 1 + t]) 1 0)
      (F (!![1, 0; 0, 1 + t]) 0 1) (F (!![1, 0; 0, 1 + t]) 0 0) ht (by linarith)
      (by nlinarith [h1'])).2
  have e1 : F (!![1 + (0 : ℝ), 0; 0, 1]) 0 0 = 1 + 0 :=
    Aux266357.lim_helper (fun t => F (!![1 + t, 0; 0, 1]) 0 0) (fun t => 1 + t) hg1
      (continuous_const.add continuous_id).continuousAt v1
  have e2 : F (!![1, 0; 0, 1 + (0 : ℝ)]) 0 0 = 0 :=
    Aux266357.lim_helper (fun t => F (!![1, 0; 0, 1 + t]) 0 0) (fun _ => 0) hg2
      continuousAt_const v2
  rw [h10] at e1
  rw [h20] at e2
  linarith
