import OMAStatements.S_mo_359383
import Mathlib

/-!
Take u x = x 0. Its derivative in the time coordinate is 1 and in the space coordinates 0, so the
integrand is the constant -1 and the energy is minus the (positive, finite) volume of Ω, which is
negative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_359383.main := by
  intro Ω _ _ hpos hfin h
  have h1 := h (fun y : OMA.S_mo_359383.Space => y 0) (contDiff_apply ℝ ℝ (0 : Fin 4))
  have hc0 : ∀ x : OMA.S_mo_359383.Space,
      OMA.S_mo_359383.coordDeriv (fun y : OMA.S_mo_359383.Space => y 0) 0 x = 1 := by
    intro x
    unfold OMA.S_mo_359383.coordDeriv
    simp
  have hci : ∀ (x : OMA.S_mo_359383.Space) (i : Fin 3),
      OMA.S_mo_359383.coordDeriv (fun y : OMA.S_mo_359383.Space => y 0) i.succ x = 0 := by
    intro x i
    have hu : ∀ t : ℝ, Function.update x i.succ t 0 = x 0 :=
      fun t => Function.update_of_ne (Fin.succ_ne_zero i).symm t x
    unfold OMA.S_mo_359383.coordDeriv
    simp only [hu, deriv_const]
  have hint : ∀ x : OMA.S_mo_359383.Space,
      -(OMA.S_mo_359383.coordDeriv (fun y : OMA.S_mo_359383.Space => y 0) 0 x)^2
        + ∑ i : Fin 3, (OMA.S_mo_359383.coordDeriv (fun y : OMA.S_mo_359383.Space => y 0) i.succ x)^2
        = -1 := by
    intro x
    simp [hc0, hci]
  unfold OMA.S_mo_359383.energy at h1
  simp only [hint, MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def] at h1
  have hp : 0 < (MeasureTheory.volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  linarith
