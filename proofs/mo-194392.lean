import OMAStatements.S_mo_194392
import Mathlib

theorem OMA.aux_var_194392 (f : ℝ → ℝ) (a b : ℝ) (hf : Continuous f) (hab : a ≠ b) :
    ∫ s in a..b, (f s - OMA.S_mo_194392.center f a b)^2
      = (∫ s in a..b, (f s)^2) - (∫ s in a..b, f s)^2 / (b - a) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  obtain ⟨c, hc⟩ : ∃ c, c = OMA.S_mo_194392.center f a b := ⟨_, rfl⟩
  rw [← hc]
  have h1 : ∀ s, (f s - c)^2 = (f s)^2 - 2 * c * f s + c^2 := fun s => by ring
  simp only [h1]
  have i1 : IntervalIntegrable (fun s => (f s)^2) MeasureTheory.volume a b :=
    (hf.pow 2).intervalIntegrable a b
  have i2 : IntervalIntegrable (fun s => 2 * c * f s) MeasureTheory.volume a b :=
    (continuous_const.mul hf).intervalIntegrable a b
  have i3 : IntervalIntegrable (fun _ : ℝ => c^2) MeasureTheory.volume a b :=
    continuous_const.intervalIntegrable a b
  rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have hc' : c = (∫ s in a..b, f s) / (b - a) := hc
  rw [hc']
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_194392.main := by
  intro X Y L P hX hY hP hPL
  have hL : (0:ℝ) < L := hP.trans hPL
  have key : ∀ a b : ℝ, a ≠ b → OMA.S_mo_194392.inertia X Y a b
      = ((∫ s in a..b, (X s)^2) - (∫ s in a..b, X s)^2 / (b - a))
        + ((∫ s in a..b, (Y s)^2) - (∫ s in a..b, Y s)^2 / (b - a)) := by
    intro a b hab
    unfold OMA.S_mo_194392.inertia
    rw [intervalIntegral.integral_add, OMA.aux_var_194392 X a b hX hab,
      OMA.aux_var_194392 Y a b hY hab]
    · exact ((hX.sub continuous_const).pow 2).intervalIntegrable a b
    · exact ((hY.sub continuous_const).pow 2).intervalIntegrable a b
  rw [key 0 L hL.ne, key 0 P hP.ne, key P L hPL.ne]
  have aX := intervalIntegral.integral_add_adjacent_intervals
    (hX.intervalIntegrable (μ := MeasureTheory.volume) 0 P) (hX.intervalIntegrable P L)
  have aY := intervalIntegral.integral_add_adjacent_intervals
    (hY.intervalIntegrable (μ := MeasureTheory.volume) 0 P) (hY.intervalIntegrable P L)
  have qX : (∫ s in (0:ℝ)..P, (X s)^2) + (∫ s in P..L, (X s)^2) = ∫ s in (0:ℝ)..L, (X s)^2 :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hX.pow 2).intervalIntegrable (μ := MeasureTheory.volume) 0 P)
      ((hX.pow 2).intervalIntegrable P L)
  have qY : (∫ s in (0:ℝ)..P, (Y s)^2) + (∫ s in P..L, (Y s)^2) = ∫ s in (0:ℝ)..L, (Y s)^2 :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hY.pow 2).intervalIntegrable (μ := MeasureTheory.volume) 0 P)
      ((hY.pow 2).intervalIntegrable P L)
  simp only [OMA.S_mo_194392.center]
  rw [← aX, ← aY, ← qX, ← qY]
  have hP' : P ≠ 0 := hP.ne'
  have hL' : L ≠ 0 := hL.ne'
  have hLP : L - P ≠ 0 := sub_ne_zero.mpr hPL.ne'
  simp only [sub_zero]
  field_simp
  ring
