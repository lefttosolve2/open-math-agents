import OMAStatements.S_mo_334027
import Mathlib

/-!
Counterexample: N = Ioi 0, c = 0, v = 1. Then rep x = x, which lies in N for almost every
x in Icc 0 1 (all but x = 0, a null set), yet rep 0 = 0 is not in N.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334027.main) := by
  intro h
  have hrep : ∀ x, OMA.S_mo_334027.rep 0 (fun _ => 1) x = x := by
    intro x
    unfold OMA.S_mo_334027.rep
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, zero_add]
  have hae : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1),
      OMA.S_mo_334027.rep 0 (fun _ => 1) x ∈ Set.Ioi 0 :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
      ((MeasureTheory.Measure.ae_ne MeasureTheory.volume (0 : ℝ)).mono fun x hx hmem => by
        rw [hrep]
        exact lt_of_le_of_ne hmem.1 (Ne.symm hx))
  have h0 := (h (Set.Ioi 0) isOpen_Ioi 0 (fun _ => 1)
    (continuous_const.integrableOn_Icc) hae).1
  rw [hrep] at h0
  exact lt_irrefl (0 : ℝ) h0
