import OMAStatements.S_mo_194392
import Mathlib

open OMA.S_mo_194392 intervalIntegral

theorem var_eq (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) (hab : a < b) :
    (∫ s in a..b, (f s - center f a b) ^ 2)
      = (∫ s in a..b, f s ^ 2) - (∫ s in a..b, f s) ^ 2 / (b - a) := by
  have hba : b - a ≠ 0 := by linarith
  have i1 : IntervalIntegrable (fun s => f s ^ 2) MeasureTheory.volume a b :=
    (hf.pow 2).intervalIntegrable a b
  have i2 : IntervalIntegrable (fun s => 2 * center f a b * f s) MeasureTheory.volume a b :=
    (continuous_const.mul hf).intervalIntegrable a b
  have hexp : ∀ s, (f s - center f a b) ^ 2
      = (f s ^ 2 - 2 * center f a b * f s) + center f a b ^ 2 := by intro s; ring
  simp_rw [hexp]
  rw [integral_add (i1.sub i2) intervalIntegrable_const, integral_sub i1 i2, integral_const_mul,
    integral_const, smul_eq_mul]
  unfold center
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_194392.main := by
  intro X Y L P hX hY hP hPL
  have hL : 0 < L := by linarith
  have inert : ∀ a b, a < b → inertia X Y a b
      = (∫ s in a..b, X s ^ 2) - (∫ s in a..b, X s) ^ 2 / (b - a)
        + ((∫ s in a..b, Y s ^ 2) - (∫ s in a..b, Y s) ^ 2 / (b - a)) := by
    intro a b hab
    unfold inertia
    rw [integral_add (f := fun s => (X s - center X a b) ^ 2)
      (g := fun s => (Y s - center Y a b) ^ 2)
      (((hX.sub continuous_const).pow 2).intervalIntegrable a b)
      (((hY.sub continuous_const).pow 2).intervalIntegrable a b),
      var_eq X hX a b hab, var_eq Y hY a b hab]
  rw [inert 0 L hL, inert 0 P hP, inert P L hPL]
  have sX := integral_add_adjacent_intervals (hX.intervalIntegrable (μ := MeasureTheory.volume) 0 P) (hX.intervalIntegrable (μ := MeasureTheory.volume) P L)
  have sY := integral_add_adjacent_intervals (hY.intervalIntegrable (μ := MeasureTheory.volume) 0 P) (hY.intervalIntegrable (μ := MeasureTheory.volume) P L)
  have sX2 := integral_add_adjacent_intervals (f := fun s => X s ^ 2) ((hX.pow 2).intervalIntegrable (μ := MeasureTheory.volume) 0 P)
    ((hX.pow 2).intervalIntegrable (μ := MeasureTheory.volume) P L)
  have sY2 := integral_add_adjacent_intervals (f := fun s => Y s ^ 2) ((hY.pow 2).intervalIntegrable (μ := MeasureTheory.volume) 0 P)
    ((hY.pow 2).intervalIntegrable (μ := MeasureTheory.volume) P L)
  rw [← sX, ← sY, ← sX2, ← sY2]
  unfold center
  simp only [sub_zero]
  generalize (∫ s in (0:ℝ)..P, X s) = A1
  generalize (∫ s in P..L, X s) = A2
  generalize (∫ s in (0:ℝ)..P, Y s) = B1
  generalize (∫ s in P..L, Y s) = B2
  generalize (∫ s in (0:ℝ)..P, X s ^ 2) = C1
  generalize (∫ s in P..L, X s ^ 2) = C2
  generalize (∫ s in (0:ℝ)..P, Y s ^ 2) = D1
  generalize (∫ s in P..L, Y s ^ 2) = D2
  have h1 : P - 0 ≠ 0 := by linarith
  have h2 : L - P ≠ 0 := by linarith
  have h3 : L - 0 ≠ 0 := by linarith
  have h4 : L ≠ 0 := by linarith
  have h5 : P ≠ 0 := by linarith
  field_simp
  ring
