import OMAStatements.S_arxiv_1808_09393
import Mathlib

/-! Proof for arxiv-1808.09393: the radial Laplacian of (c s)^3 is linear, 3(N+1)c^3 s, so the bi-Laplacian term reduces to 3(N-1)(N+1)c^5 r = c r / 4. -/

namespace OMA

open OMA.S_arxiv_1808_09393

theorem solution : ∀ (N : ℕ), 2 ≤ N → ∀ (β c : ℝ),
    c ^ 4 = 1 / (12 * ((N : ℝ) - 1) * ((N : ℝ) + 1)) → ∀ r : ℝ, 0 < r →
    (c * r) ^ 2 * radialLap N (radialLap N (fun s => (c * s) ^ 3)) r - β * (r * c) +
      (4 * β - 1) / 4 * (c * r) = 0 := by
  intro N hN β c hc r hr
  have d1 : deriv (fun s : ℝ => (c * s) ^ 3) = fun s => 3 * c ^ 3 * s ^ 2 := by
    have : (fun s : ℝ => (c * s) ^ 3) = fun s => c ^ 3 * s ^ 3 := by funext s; ring
    rw [this]; funext s
    rw [((hasDerivAt_pow 3 s).const_mul (c ^ 3)).deriv]; push_cast; ring
  have d2 : deriv (fun s : ℝ => 3 * c ^ 3 * s ^ 2) = fun s => 6 * c ^ 3 * s := by
    funext s
    rw [((hasDerivAt_pow 2 s).const_mul (3 * c ^ 3)).deriv]; push_cast; ring
  set K : ℝ := 3 * ((N : ℝ) + 1) * c ^ 3 with hK
  have hL : radialLap N (fun s => (c * s) ^ 3) = fun s => K * s := by
    funext s
    simp only [radialLap, d1, d2, hK]
    rcases eq_or_ne s 0 with h0 | h0
    · subst h0; simp
    · field_simp; ring
  have e1 : deriv (fun s : ℝ => K * s) = fun _ => K := by
    funext s
    exact ((hasDerivAt_id s).const_mul K).deriv.trans (by simp)
  have e2 : deriv (fun _ : ℝ => K) = fun _ => 0 := by
    funext s; simp
  rw [hL]
  simp only [radialLap, e1, e2]
  have hc' : c ^ 4 * (12 * ((N : ℝ) - 1) * ((N : ℝ) + 1)) = 1 := by
    have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
    have hpos : (0:ℝ) < 12 * ((N : ℝ) - 1) * ((N : ℝ) + 1) := by
      have h1 : (0:ℝ) < (N:ℝ) - 1 := by linarith
      have h2 : (0:ℝ) < (N:ℝ) + 1 := by linarith
      positivity
    rw [hc, one_div, inv_mul_cancel₀ hpos.ne']
  have key : (c * r) ^ 2 * (0 + ((N : ℝ) - 1) / r * K) = c * r / 4 := by
    have : (c * r) ^ 2 * (0 + ((N : ℝ) - 1) / r * K) = 3 * ((N:ℝ) - 1) * ((N:ℝ) + 1) * c ^ 5 * r := by
      rw [hK]; field_simp; ring
    rw [this]; linear_combination (c * r / 4) * hc'
  rw [key]; ring

end OMA
