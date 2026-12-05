import OMAStatements.S_mo_366570
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_366570.main := by
  intro n b c x y z
  have e : (fun t : ℝ => OMA.S_mo_366570.jac b c t x y z)
      = fun t : ℝ => (b x (b y z) + b y (b z x) + b z (b x y))
        + t • (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) + b z (c x y) + c z (b x y))
        + (t ^ 2) • (c x (c y z) + c y (c z x) + c z (c x y)) := by
    funext t
    simp only [OMA.S_mo_366570.jac, OMA.S_mo_366570.deform, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply]
    module
  rw [e]
  have h1 : HasDerivAt (fun t : ℝ => t • (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x)
      + b z (c x y) + c z (b x y)))
      ((1:ℝ) • (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x)
      + b z (c x y) + c z (b x y))) 0 := (hasDerivAt_id (0:ℝ)).smul_const _
  have h2 : HasDerivAt (fun t : ℝ => (t ^ 2) • (c x (c y z) + c y (c z x) + c z (c x y)))
      ((((2:ℕ):ℝ) * (0:ℝ) ^ (2 - 1)) • (c x (c y z) + c y (c z x) + c z (c x y))) 0 :=
    (hasDerivAt_pow 2 (0:ℝ)).smul_const _
  have h3 := ((hasDerivAt_const (0:ℝ) (b x (b y z) + b y (b z x) + b z (b x y))).add h1).add h2
  refine h3.congr_deriv ?_
  simp
