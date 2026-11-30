import OMAStatements.S_mo_322136
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_322136.main := by
  intro n hn
  have hc : Continuous (fun x : AddCircle (1 : ℝ) => ((AddCircle.toCircle x : Circle) : ℂ)) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  have hmp : ∀ m : ℤ, 1 < |m| →
      MeasurePreserving (fun y : AddCircle (1 : ℝ) => m • y) volume volume :=
    fun m hm => (AddCircle.ergodic_zsmul hm).toMeasurePreserving
  have hsm : ∀ m : ℤ, Measurable (fun y : AddCircle (1 : ℝ) => m • y) :=
    fun m => (continuous_zsmul m).measurable
  have hmap : Measure.map (fun y : AddCircle (1 : ℝ) => n • y) volume = volume := by
    rcases lt_or_eq_of_le (Int.one_le_abs hn) with h | h
    · exact (hmp n h).map_eq
    · rcases abs_eq (zero_le_one' ℤ) |>.1 h.symm with h1 | h1
      · subst h1; simp
      · subst h1
        have e2 := (hmp 2 (by norm_num)).map_eq
        have e3 := (hmp (-2) (by norm_num)).map_eq
        calc Measure.map (fun y : AddCircle (1 : ℝ) => (-1 : ℤ) • y) volume
            = Measure.map (fun y : AddCircle (1 : ℝ) => (-1 : ℤ) • y)
                (Measure.map (fun y : AddCircle (1 : ℝ) => (2 : ℤ) • y) volume) := by rw [e2]
          _ = Measure.map (fun y : AddCircle (1 : ℝ) => (-2 : ℤ) • y) volume := by
              rw [Measure.map_map (hsm _) (hsm _)]
              congr 1
              funext y
              simp only [Function.comp_apply, smul_smul]
              norm_num
          _ = volume := e3
  have e : (fun x : AddCircle (1 : ℝ) => ((AddCircle.toCircle x ^ n : Circle) : ℂ)) =
      (fun x : AddCircle (1 : ℝ) => ((AddCircle.toCircle x : Circle) : ℂ)) ∘
        (fun y : AddCircle (1 : ℝ) => n • y) := by
    funext x
    simp [AddCircle.toCircle_zsmul]
  rw [e, ← Measure.map_map hc.measurable (hsm n), hmap]
