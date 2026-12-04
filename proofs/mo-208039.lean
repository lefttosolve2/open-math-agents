import OMAStatements.S_mo_208039
import Mathlib

/-!
After one step from the unit mass at the origin, the values at `(-1, 1)`, `(-1, 2)`, `(-1, 0)`
are `0` and the value at `(0, 1)` is `1 / 2`. So after two steps the value at `(-1, 1)` is
`-(dy * dt / dx) * (1 / 2) < 0`, and no solution of the scheme starting from the unit mass stays
nonnegative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_208039.main := by
  intro dx dy dt hdx hdy hdt
  have q1 : OMA.S_mo_208039.step dx dy dt OMA.S_mo_208039.origin (-1) 1 = 0 := by
    norm_num [OMA.S_mo_208039.step, OMA.S_mo_208039.origin]
  have q2 : OMA.S_mo_208039.step dx dy dt OMA.S_mo_208039.origin (-1) 2 = 0 := by
    norm_num [OMA.S_mo_208039.step, OMA.S_mo_208039.origin]
  have q0 : OMA.S_mo_208039.step dx dy dt OMA.S_mo_208039.origin (-1) 0 = 0 := by
    norm_num [OMA.S_mo_208039.step, OMA.S_mo_208039.origin]
  have q01 : OMA.S_mo_208039.step dx dy dt OMA.S_mo_208039.origin 0 1 = 1 / 2 := by
    norm_num [OMA.S_mo_208039.step, OMA.S_mo_208039.origin]
  have first : OMA.S_mo_208039.step dx dy dt
      (OMA.S_mo_208039.step dx dy dt OMA.S_mo_208039.origin) (-1) 1
        = -(dy * dt / (2 * dx)) := by
    rw [OMA.S_mo_208039.step]
    norm_num [q1, q2, q0, q01]
    ring
  refine ⟨first, ?_⟩
  rintro ⟨p, h0, hstep, hnn⟩
  have h2 : p 2 = OMA.S_mo_208039.step dx dy dt
      (OMA.S_mo_208039.step dx dy dt OMA.S_mo_208039.origin) := by
    show p (1 + 1) = _
    rw [hstep 1]
    show OMA.S_mo_208039.step dx dy dt (p (0 + 1)) = _
    rw [hstep 0, h0]
  have h3 := hnn 2 (-1) 1
  rw [h2, first] at h3
  have h4 : 0 < dy * dt / (2 * dx) := by positivity
  linarith
