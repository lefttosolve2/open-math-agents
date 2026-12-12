import OMAStatements.S_mo_66613
import Mathlib

/-!
# Proof of MO 66613: Small smooth profiles can violate the area derivative bound

Take `F x = ε * (1 + sin (K * (x - 1/2))) / 2` and `H x = (4 * x * (1 - x)) ^ m * F x` with
`K = 2 * √2 / ε + 1`. Since `0 ≤ 4 * x * (1 - x) ≤ 1` on `[0, 1]` and `0 ≤ F x ≤ ε`, we have
`0 ≤ H x ≤ ε` on `[0, 1]`, while `(4 * x * (1 - x)) ^ m` has value `1` and derivative `0` at
`x = 1 / 2`, yielding `deriv H (1 / 2) = ε * K / 2 = √2 + ε / 2 > √2 / 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_66613.main := by
  intro ε hε m
  let K : ℝ := 2 * Real.sqrt 2 / ε + 1
  let F : ℝ → ℝ := fun x => ε * ((1 + Real.sin (K * (x - 1 / 2))) / 2)
  let g : ℝ → ℝ := fun x => 4 * x * (1 - x)
  let H : ℝ → ℝ := fun x => g x ^ m * F x
  have hF_smooth : ContDiff ℝ ⊤ F := by fun_prop
  have hH_smooth : ContDiff ℝ ⊤ H := by fun_prop
  have hH_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ H x ∧ H x ≤ ε := by
    intro x hx
    have hg0 : 0 ≤ g x := by
      dsimp [g]
      nlinarith [hx.1, hx.2]
    have hg1 : g x ≤ 1 := by
      dsimp [g]
      nlinarith [sq_nonneg (2 * x - 1)]
    have hgm0 : 0 ≤ g x ^ m := pow_nonneg hg0 m
    have hgm1 : g x ^ m ≤ 1 := pow_le_one₀ hg0 hg1
    have hsin1 : -1 ≤ Real.sin (K * (x - 1 / 2)) := Real.neg_one_le_sin _
    have hsin2 : Real.sin (K * (x - 1 / 2)) ≤ 1 := Real.sin_le_one _
    have hF0 : 0 ≤ F x := by
      dsimp [F]
      nlinarith
    have hF1 : F x ≤ ε := by
      dsimp [F]
      nlinarith
    refine ⟨mul_nonneg hgm0 hF0, ?_⟩
    calc
      H x = g x ^ m * F x := rfl
      _ ≤ 1 * F x := mul_le_mul_of_nonneg_right hgm1 hF0
      _ = F x := one_mul _
      _ ≤ ε := hF1
  have hg_deriv : HasDerivAt g 0 (1 / 2) := by
    have h1 : HasDerivAt (fun x : ℝ => 4 * x * (1 - x)) (4 * (1 - (1 / 2)) + 4 * (1 / 2) * (-1)) (1 / 2) := by
      have ha : HasDerivAt (fun x : ℝ => 4 * x) 4 (1 / 2) := by
        simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul 4
      have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) (1 / 2) := by
        simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
      exact ha.mul hb
    convert h1 using 1
    ring
  have hgm_deriv : HasDerivAt (fun x => g x ^ m) 0 (1 / 2) := by
    simpa [Pi.pow_def] using hg_deriv.pow m
  have hF_deriv : HasDerivAt F (ε * K / 2) (1 / 2) := by
    have harg : HasDerivAt (fun x : ℝ => K * (x - 1 / 2)) K (1 / 2) := by
      have hs : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 (1 / 2) :=
        (hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)
      simpa using hs.const_mul K
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (K * (x - 1 / 2))) (Real.cos (K * (1 / 2 - 1 / 2)) * K) (1 / 2) :=
      harg.sin
    have hlin : HasDerivAt (fun x : ℝ => ε * ((1 + Real.sin (K * (x - 1 / 2))) / 2))
        (ε * ((0 + Real.cos (K * (1 / 2 - 1 / 2)) * K) / 2)) (1 / 2) := by
      exact ((hasDerivAt_const (1 / 2 : ℝ) 1).add hsin |>.div_const 2).const_mul ε
    convert hlin using 1
    have hcos : Real.cos (K * (1 / 2 - 1 / 2)) = 1 := by
      have : K * ((1 : ℝ) / 2 - 1 / 2) = 0 := by ring
      rw [this, Real.cos_zero]
    rw [hcos]
    ring
  have hH_deriv : HasDerivAt H (0 * F (1 / 2) + g (1 / 2) ^ m * (ε * K / 2)) (1 / 2) :=
    hgm_deriv.mul hF_deriv
  have hval : 0 * F (1 / 2) + g (1 / 2) ^ m * (ε * K / 2) = ε * K / 2 := by
    have hg_half : g (1 / 2) = 1 := by dsimp [g]; norm_num
    rw [hg_half, one_pow]
    ring
  rw [hval] at hH_deriv
  refine ⟨H, hH_smooth, hH_bound, ⟨F, hF_smooth, fun _ => rfl⟩, ?_⟩
  rw [hH_deriv.deriv]
  have hK : ε * K / 2 = Real.sqrt 2 + ε / 2 := by
    dsimp [K]
    field_simp
  rw [hK]
  have hsq : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  linarith
