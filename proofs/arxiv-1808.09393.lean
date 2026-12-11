import OMAStatements.S_arxiv_1808_09393
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

-- Problem: Special solutions to a fourth-order nonlinear parabolic equation in non-divergence form
-- Upstream: formal-conjectures statements/arxiv-1808.09393.lean:0 (declaration OMA.S_arxiv_1808_09393.main)
-- Credit: @meat-daemon-404 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_1808_09393

private lemma deriv_cube_mul (c : ℝ) :
    deriv (fun s : ℝ => (c * s) ^ 3) = fun s : ℝ => 3 * c ^ 3 * s ^ 2 := by
  ext s
  have h1 : HasDerivAt (fun s : ℝ => c * s) c s := by
    simpa using (hasDerivAt_id s).const_mul c
  have h2 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * (c * s) ^ 2) (c * s) := by
    simpa using hasDerivAt_pow 3 (c * s)
  have h : HasDerivAt (fun s : ℝ => (c * s) ^ 3) (3 * (c * s) ^ 2 * c) s := h2.comp s h1
  rw [h.deriv]
  ring

private lemma deriv_sq_mul (c : ℝ) :
    deriv (fun s : ℝ => 3 * c ^ 3 * s ^ 2) = fun s : ℝ => 6 * c ^ 3 * s := by
  ext s
  have h : HasDerivAt (fun s : ℝ => 3 * c ^ 3 * s ^ 2) (3 * c ^ 3 * (2 * s ^ 1)) s :=
    (hasDerivAt_pow 2 s).const_mul (3 * c ^ 3)
  rw [h.deriv]
  ring

private lemma radialLap_cube (N : ℕ) (c : ℝ) :
    radialLap N (fun s : ℝ => (c * s) ^ 3) = fun s : ℝ => 3 * ((N : ℝ) + 1) * c ^ 3 * s := by
  ext s
  unfold radialLap
  rw [deriv_cube_mul, deriv_sq_mul]
  by_cases hs : s = 0
  · subst hs; simp
  · field_simp [hs]
    ring

private lemma deriv_linear_mul (a : ℝ) :
    deriv (fun s : ℝ => a * s) = fun _ : ℝ => a := by
  ext s
  have h : HasDerivAt (fun s : ℝ => a * s) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  exact h.deriv

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_09393.main := by
  intro N hN β c hc r hr
  rw [radialLap_cube]
  unfold radialLap
  rw [deriv_linear_mul]
  have hd0 : deriv (fun _ : ℝ => 3 * ((N : ℝ) + 1) * c ^ 3) r = 0 := deriv_const r _
  rw [hd0, zero_add]
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN2 : ((N : ℝ) + 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hc4 : 12 * ((N : ℝ) - 1) * ((N : ℝ) + 1) * c ^ 4 = 1 := by
    rw [hc]
    field_simp [hN1, hN2]
  have hstep : (c * r) ^ 2 * (((N : ℝ) - 1) / r * (3 * ((N : ℝ) + 1) * c ^ 3)) = (1 / 4 : ℝ) * (c * r) := by
    have h1 : (c * r) ^ 2 * (((N : ℝ) - 1) / r * (3 * ((N : ℝ) + 1) * c ^ 3)) =
        (1 / 4 : ℝ) * (12 * ((N : ℝ) - 1) * ((N : ℝ) + 1) * c ^ 4) * (c * r) := by
      field_simp [hr0]
      ring
    rw [h1, hc4, mul_one]
  rw [hstep]
  ring
