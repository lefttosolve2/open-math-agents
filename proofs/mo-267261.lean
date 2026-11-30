import OMAStatements.S_mo_267261
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267261.main := by
  intro t ht
  have hpos : 0 < Real.exp (-t) := Real.exp_pos _
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : HasSum (fun n : ℕ => (Real.exp (-t)) ^ n)
      ((1 - Real.exp (-t))⁻¹) :=
    hasSum_geometric_of_lt_one hpos.le hlt
  have hseries : (fun n : ℕ => Real.exp (-((n : ℝ) * t))) =
      (fun n : ℕ => (Real.exp (-t)) ^ n) := by
    funext n
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsum : HasSum (fun n : ℕ => Real.exp (-((n : ℝ) * t)))
      (1 / (1 - Real.exp (-t))) := by
    rw [hseries, one_div]
    exact hgeom
  have hprod : Real.exp (-t) * Real.exp (t / 2) =
      Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hiden : Real.exp (t / 2) - Real.exp (-(t / 2)) =
      Real.exp (t / 2) * (1 - Real.exp (-t)) := by
    nlinarith [hprod]
  have hden : 1 - Real.exp (-t) ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
  have he : Real.exp (t / 2) ≠ 0 := Real.exp_ne_zero _
  have hfirst : 1 / (1 - Real.exp (-t)) =
      Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    rw [hiden]
    field_simp
  refine ⟨hsum, hfirst, ?_⟩
  rw [Real.sinh_eq]
  have htwo : 2 * ((Real.exp (t / 2) - Real.exp (-(t / 2))) / 2) =
      Real.exp (t / 2) - Real.exp (-(t / 2)) := by ring
  rw [htwo]
  exact hfirst
