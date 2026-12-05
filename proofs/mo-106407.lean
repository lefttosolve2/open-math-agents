import OMAStatements.S_mo_106407
import Mathlib

/-!
The statement fails for the constant function `f = 1`, which is integrable on the disk. Testing
the weak Neumann equation with the constant function `φ = 1`, whose derivative vanishes, the left
side is `0` while the right side is the area of the disk, which is positive.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106407.main) := by
  intro h
  have hfin : MeasureTheory.volume OMA.S_mo_106407.disk ≠ ⊤ :=
    MeasureTheory.measure_ball_lt_top.ne
  obtain ⟨u, g, -, hN⟩ := h (fun _ => 1) (MeasureTheory.integrableOn_const hfin)
  have h1 := hN (fun _ => 1) contDiff_const
  have hL : ∀ x : OMA.S_mo_106407.Plane,
      (fderiv ℝ (fun _ : OMA.S_mo_106407.Plane => (1 : ℝ)) x) (g x) = 0 := fun x => by simp
  simp only [hL, MeasureTheory.integral_zero, mul_one, MeasureTheory.setIntegral_const,
    smul_eq_mul] at h1
  have hpos : 0 < MeasureTheory.volume.real OMA.S_mo_106407.disk :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' hfin
  linarith
