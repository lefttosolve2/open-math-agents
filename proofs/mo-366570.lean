import OMAStatements.S_mo_366570
import Mathlib

lemma OMA.aux_mo_366570 {n : ℕ} (A B C : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => A + t • B + (t ^ 2) • C) B 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • B) ((1 : ℝ) • B) 0 :=
    (hasDerivAt_id' (0 : ℝ)).smul_const B
  have h2 : HasDerivAt (fun t : ℝ => (t ^ 2) • C) ((((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1)) • C) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).smul_const C
  have h := ((hasDerivAt_const (0 : ℝ) A).fun_add h1).fun_add h2
  exact h.congr_deriv (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_366570.main := by
  intro n b c x y z
  have key : (fun t : ℝ => OMA.S_mo_366570.jac b c t x y z) = fun t : ℝ =>
      (b x (b y z) + b y (b z x) + b z (b x y)) +
      t • (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) + b z (c x y) + c z (b x y)) +
      (t ^ 2) • (c x (c y z) + c y (c z x) + c z (c x y)) := by
    funext t
    simp only [OMA.S_mo_366570.jac, OMA.S_mo_366570.deform, map_add, map_smul,
      smul_add, smul_smul]
    module
  rw [key]
  exact OMA.aux_mo_366570 _ _ _
