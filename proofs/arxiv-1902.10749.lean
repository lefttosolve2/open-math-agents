import OMAStatements.S_arxiv_1902_10749
import Mathlib

/-!
# arXiv 1902.10749: the smoothed square fulfilling the compatibility condition

Multiplying `perim a s = a * area a s` by `a > 0` gives `(a s - 2)² = π`. Since `s ≥ 2/a`,
`a s - 2 ≥ 0`, so this is equivalent to `a s - 2 = √π`, i.e. `s = (2 + √π)/a`, and then
`s - 2/a = √π/a`.
-/

namespace OMA.A1902_10749

open OMA.S_arxiv_1902_10749

theorem main_proof : type_of% @OMA.S_arxiv_1902_10749.main := by
  intro a s ha hs
  have ha0 : a ≠ 0 := ha.ne'
  have hu : 0 ≤ a * s - 2 := by
    have := (div_le_iff₀ ha).1 hs
    linarith [mul_comm a s]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi
  have key : perim a s = a * area a s ↔ (a * s - 2) ^ 2 = Real.pi := by
    unfold perim area
    constructor
    · intro h
      field_simp at h
      linear_combination -h
    · intro h
      field_simp
      linear_combination -h
  have key2 : (a * s - 2) ^ 2 = Real.pi ↔ a * s - 2 = Real.sqrt Real.pi := by
    constructor
    · intro h
      rw [← h, Real.sqrt_sq hu]
    · intro h
      rw [h, hsq]
  have key3 : a * s - 2 = Real.sqrt Real.pi ↔ s = (2 + Real.sqrt Real.pi) / a := by
    rw [eq_div_iff ha0]
    constructor <;> intro h <;> linarith [mul_comm a s]
  refine ⟨key.trans (key2.trans key3), fun h => ?_⟩
  have h1 := (key.trans key2).1 h
  field_simp
  linarith [mul_comm a s]

end OMA.A1902_10749

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_10749.main := OMA.A1902_10749.main_proof
