import OMAStatements.S_mo_247032
import Mathlib

namespace MO247032

open OMA.S_mo_247032 MeasureTheory

lemma bmo_one : bmo (fun _ => (1 : ℝ)) = 0 := by
  unfold bmo
  refine le_antisymm ?_ bot_le
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
  have h : avg (fun _ => (1 : ℝ)) a b = 1 := by
    unfold avg
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hab.le]
    simp only [smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by linarith)
  simp [h]

noncomputable def f0 (x : ℝ) : ℝ := max (-1) (min 1 x)

lemma f0_cont : Continuous f0 := by
  unfold f0; fun_prop

lemma term_pos : 0 < ∫⁻ x in Set.Ioc (-1 : ℝ) 1, ‖f0 x - avg f0 (-1) 1‖ₑ := by
  set m := avg f0 (-1) 1
  have hmeas : Measurable fun x => ‖f0 x - m‖ₑ :=
    (f0_cont.sub continuous_const).enorm.measurable
  rcases le_total m 0 with hm | hm
  · have hsub : Set.Ioc (1/2 : ℝ) 1 ⊆ Set.Ioc (-1) 1 := Set.Ioc_subset_Ioc (by norm_num) le_rfl
    calc (0 : ENNReal) < ENNReal.ofReal (1/2) * volume (Set.Ioc (1/2 : ℝ) 1) := by
          rw [Real.volume_Ioc]; norm_num
      _ = ∫⁻ _ in Set.Ioc (1/2 : ℝ) 1, ENNReal.ofReal (1/2) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Set.Ioc (1/2 : ℝ) 1, ‖f0 x - m‖ₑ := by
          apply setLIntegral_mono hmeas
          intro x hx
          rw [Real.enorm_eq_ofReal_abs]
          apply ENNReal.ofReal_le_ofReal
          have : f0 x ≥ 1/2 := by
            unfold f0; obtain ⟨h1, h2⟩ := hx
            rw [ge_iff_le, le_max_iff]; right; exact le_min (by norm_num) h1.le
          rw [abs_of_nonneg (by linarith)]; linarith
      _ ≤ ∫⁻ x in Set.Ioc (-1 : ℝ) 1, ‖f0 x - m‖ₑ := lintegral_mono_set hsub
  · have hsub : Set.Ioc (-1 : ℝ) (-1/2) ⊆ Set.Ioc (-1) 1 := Set.Ioc_subset_Ioc le_rfl (by norm_num)
    calc (0 : ENNReal) < ENNReal.ofReal (1/2) * volume (Set.Ioc (-1 : ℝ) (-1/2)) := by
          rw [Real.volume_Ioc]; norm_num
      _ = ∫⁻ _ in Set.Ioc (-1 : ℝ) (-1/2), ENNReal.ofReal (1/2) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Set.Ioc (-1 : ℝ) (-1/2), ‖f0 x - m‖ₑ := by
          apply setLIntegral_mono hmeas
          intro x hx
          rw [Real.enorm_eq_ofReal_abs]
          apply ENNReal.ofReal_le_ofReal
          have : f0 x ≤ -1/2 := by
            unfold f0; obtain ⟨h1, h2⟩ := hx
            apply max_le (by norm_num)
            exact (min_le_right _ _).trans h2
          rw [abs_of_nonpos (by linarith)]; linarith
      _ ≤ ∫⁻ x in Set.Ioc (-1 : ℝ) 1, ‖f0 x - m‖ₑ := lintegral_mono_set hsub

theorem disproof : ¬ (type_of% @OMA.S_mo_247032.main) := by
  intro h
  have hb : ∃ C : ℝ, ∀ x, |f0 x| ≤ C := ⟨1, fun x => by
    unfold f0; rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_left _ _)⟩
  have key := h (fun _ => 1) f0 (locallyIntegrable_const 1) (by rw [bmo_one]; exact ENNReal.zero_lt_top)
    f0_cont hb
  rw [bmo_one, zero_mul, nonpos_iff_eq_zero] at key
  simp only [one_mul] at key
  have hle : ENNReal.ofReal ((1:ℝ) - (-1))⁻¹ * ∫⁻ x in Set.Ioc (-1 : ℝ) 1, ‖f0 x - avg f0 (-1) 1‖ₑ
      ≤ bmo f0 := by
    unfold bmo
    exact le_iSup_of_le (-1 : ℝ) (le_iSup_of_le (1 : ℝ) (le_iSup_of_le (by norm_num) le_rfl))
  have hf : (fun x => f0 x) = f0 := rfl
  rw [hf] at key
  rw [key, nonpos_iff_eq_zero, mul_eq_zero] at hle
  rcases hle with h1 | h1
  · norm_num at h1
  · exact (ne_of_gt term_pos) h1

end MO247032

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247032.main) := MO247032.disproof
