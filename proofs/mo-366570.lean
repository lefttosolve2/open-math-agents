import OMAStatements.S_mo_366570

/-!
# Proof of OMA.S_mo_366570.main

Expands `jac b c t x y z` as a quadratic polynomial in `t` with coefficients in `V n`
using bilinearity of `b` and `c`, then differentiates at `t = 0`.
-/

namespace OMA.P_mo_366570

open OMA.S_mo_366570

private lemma deform_deform {n : ℕ} (b c : Bil n) (t : ℝ) (u v w : V n) :
    deform b c t u (deform b c t v w) =
      b u (b v w) + t • (b u (c v w) + c u (b v w)) + (t ^ 2) • c u (c v w) := by
  simp only [deform, map_add, map_smul]
  rw [smul_add, smul_add, smul_smul, ← pow_two]
  abel

private lemma jac_eq {n : ℕ} (b c : Bil n) (t : ℝ) (x y z : V n) :
    jac b c t x y z =
      (b x (b y z) + b y (b z x) + b z (b x y)) +
      t • (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) +
        b z (c x y) + c z (b x y)) +
      (t ^ 2) • (c x (c y z) + c y (c z x) + c z (c x y)) := by
  simp only [jac, deform_deform, smul_add]
  abel

theorem main : ∀ (n : ℕ) (b c : Bil n) (x y z : V n),
    HasDerivAt (fun t => jac b c t x y z)
      (b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) +
        b z (c x y) + c z (b x y)) 0 := by
  intro n b c x y z
  let c₀ : V n := b x (b y z) + b y (b z x) + b z (b x y)
  let c₁ : V n := b x (c y z) + c x (b y z) + b y (c z x) + c y (b z x) +
    b z (c x y) + c z (b x y)
  let c₂ : V n := c x (c y z) + c y (c z x) + c z (c x y)
  have hfun : (fun t => jac b c t x y z) = fun t => c₀ + t • c₁ + (t ^ 2) • c₂ := by
    funext t
    exact jac_eq b c t x y z
  rw [hfun]
  have h0 : HasDerivAt (fun _ : ℝ => c₀) 0 0 := hasDerivAt_const 0 c₀
  have h1 : HasDerivAt (fun t : ℝ => t • c₁) ((1 : ℝ) • c₁) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const c₁
  have h2 : HasDerivAt (fun t : ℝ => (t ^ 2) • c₂) (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) • c₂) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).smul_const c₂
  have hsum : HasDerivAt (fun t : ℝ => c₀ + t • c₁ + (t ^ 2) • c₂)
      (0 + (1 : ℝ) • c₁ + ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) • c₂) 0 :=
    (h0.add h1).add h2
  convert hsum using 1
  simp [c₁]

end OMA.P_mo_366570

theorem OMA.solution : type_of% @OMA.S_mo_366570.main :=
  OMA.P_mo_366570.main
