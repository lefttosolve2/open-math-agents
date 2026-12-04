import OMAStatements.S_mo_396878
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_396878.main := by

  refine ⟨?_, ?_⟩
  · intro x y
    ext <;> simp [OMA.S_mo_396878.qmul] <;> ring
  · intro a b c d
    constructor
    · intro h
      obtain ⟨hr, hi, hj, hk⟩ := QuaternionAlgebra.ext_iff.mp h
      simp only [OMA.S_mo_396878.examplePoly, OMA.S_mo_396878.qmul, OMA.S_mo_396878.cplx,
        OMA.S_mo_396878.qi, OMA.S_mo_396878.qj, OMA.S_mo_396878.qk] at hr hi hj hk
      change _ - _ + _ + _ = (0 : ℝ) at hr hi hj hk
      dsimp only at hr hi hj hk
      have ha : a = 0 := by linarith
      have hb : b = 0 := by linarith
      subst ha hb
      refine ⟨rfl, rfl, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      apply QuaternionAlgebra.ext <;>
      · simp only [OMA.S_mo_396878.examplePoly, OMA.S_mo_396878.qmul, OMA.S_mo_396878.cplx,
          OMA.S_mo_396878.qi, OMA.S_mo_396878.qj, OMA.S_mo_396878.qk]
        change _ - _ + _ + _ = (0 : ℝ)
        dsimp only
        norm_num
