import OMAStatements.S_mo_366570

namespace OMA.P_mo_366570

open OMA.S_mo_366570

theorem solution : ∀ (n : ℕ) (b c : Bil n) (x y z : V n),
  HasDerivAt (fun t => jac b c t x y z)
    (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) +
      b z (c x y) + c z (b x y)) 0 := by
  intro n b c x y z
  let A : V n := b x (b y z) + b y (b z x) + b z (b x y)
  let B : V n := b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) +
      b z (c x y) + c z (b x y)
  let C : V n := c x (c y z) + c y (c z x) + c z (c x y)
  have hfun : (fun t : ℝ => jac b c t x y z) = fun t : ℝ => A + t • B + (t ^ 2) • C := by
    ext t i
    simp only [jac, deform, A, B, C, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun _ : ℝ => A) 0 0 := hasDerivAt_const 0 A
  have h2 : HasDerivAt (fun t : ℝ => t • B) ((1 : ℝ) • B) 0 := (hasDerivAt_id (0 : ℝ)).smul_const B
  have h3 : HasDerivAt (fun t : ℝ => (t ^ 2) • C) ((2 * (0 : ℝ) ^ 1) • C) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).smul_const C
  exact ((h1.add h2).add h3).congr_deriv (by simp [B])

end OMA.P_mo_366570

theorem OMA.solution : type_of% @OMA.S_mo_366570.main := OMA.P_mo_366570.solution
