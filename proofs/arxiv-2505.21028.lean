import OMAStatements.S_arxiv_2505_21028
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21028.main := by
  intro a b x y hb h1pos h2pos h
  have hu0 : 0 < Real.sqrt ((x + a)^2 + y^2) := Real.sqrt_pos.mpr h1pos
  have hv0 : 0 < Real.sqrt ((x - a)^2 + y^2) := Real.sqrt_pos.mpr h2pos
  have hu : Real.sqrt ((x + a)^2 + y^2) ^ 2 = (x + a)^2 + y^2 := Real.sq_sqrt h1pos.le
  have hv : Real.sqrt ((x - a)^2 + y^2) ^ 2 = (x - a)^2 + y^2 := Real.sq_sqrt h2pos.le
  generalize Real.sqrt ((x + a)^2 + y^2) = u at hu0 hu h
  generalize Real.sqrt ((x - a)^2 + y^2) = v at hv0 hv h
  have h1 : b * (u + v) = 2 * u * v := by
    field_simp at h
    linarith
  have h2 : 4*u^2*v^2 - b^2*(u^2+v^2) = 2*b^2*u*v := by
    linear_combination (-(b*(u+v)+2*u*v)) * h1
  have h3 : (4*u^2*v^2 - b^2*(u^2+v^2))^2 = 4*b^4*u^2*v^2 := by
    linear_combination (4*u^2*v^2 - b^2*(u^2+v^2) + 2*b^2*u*v) * h2
  rw [hu, hv] at h3
  unfold OMA.S_arxiv_2505_21028.octic
  linear_combination h3
