import OMAStatements.S_arxiv_1911_06580
import Mathlib

/-!
Evaluate at `x`: the claim `pairV.symm (φ.dualMap (pairW (φ x))) = scale • x` is equivalent to
`φ.dualMap (pairW (φ x)) = scale • pairV x`, and at any `y` both sides are
`pairW (φ x) (φ y) = scale * pairV x y`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_06580.main := by
  intro V W _ _ _ _ pairV pairW _ _ φ scale _ hφ
  refine LinearMap.ext fun x => ?_
  show pairV.symm (φ.dualMap (pairW (φ x))) = scale • x
  rw [LinearEquiv.symm_apply_eq, map_smul]
  refine LinearMap.ext fun y => ?_
  show pairW (φ x) (φ y) = (scale • pairV x) y
  rw [hφ x y, LinearMap.smul_apply, smul_eq_mul]
