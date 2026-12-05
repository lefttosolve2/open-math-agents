import OMAStatements.S_mo_26365
import Mathlib

namespace OMA.P_mo_26365

open OMA.S_mo_26365 Filter Topology Matrix

/-- Counterexample in dimension `n = 3`:
Take `A = I - M` where `M = ![![0, 2, 8/3], ![2, 0, -4/3], ![-2, -1, 0]]`, and `b = 0`.
Then `M ^ 3 = 0`, so ordinary Jacobi iteration `x ↦ M *ᵥ x` reaches `0` in at most 3 steps
from every starting vector `x ∈ ℝ³` and hence always converges.
However, starting from `x₀ = ![1, 1, 0] ≥ 0`, projected Jacobi iteration satisfies
`(projection ∘ jacobi A 0)^[k] ![1, 1, 0] = ![2^k, 2^k, 0]`, which diverges to `∞`. -/
theorem disproof :
    ¬ (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
        (∀ i, A i i ≠ 0) →
        (∀ x, convergesFrom (jacobi A b) x) →
        ∀ x, (∀ i, 0 ≤ x i) → convergesFrom (projection ∘ jacobi A b) x) := by
  intro h
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![0, 2, 8 / 3], ![2, 0, -(4 / 3)], ![-2, -1, 0]]
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![1, -2, -(8 / 3)], ![-2, 1, 4 / 3], ![2, 1, 1]]
  have hAdiag : ∀ i : Fin 3, A i i ≠ 0 := by
    intro i; fin_cases i <;> simp [A]
  have hjac : ∀ x : Fin 3 → ℝ, jacobi A 0 x = M *ᵥ x := by
    intro x
    ext i
    fin_cases i <;>
      simp [jacobi, A, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      ring
  have hM3 : M ^ 3 = 0 := by
    rw [pow_succ, pow_two]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [M] <;> norm_num
  have hjac_iter : ∀ (k : ℕ) (x : Fin 3 → ℝ), (jacobi A 0)^[k] x = (M ^ k) *ᵥ x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, hjac, Matrix.mulVec_mulVec, ← pow_succ']
  have hconv : ∀ x : Fin 3 → ℝ, convergesFrom (jacobi A 0) x := by
    intro x
    refine ⟨0, ?_⟩
    have hev : ∀ᶠ k in atTop, (jacobi A 0)^[k] x = 0 := by
      rw [eventually_atTop]
      refine ⟨3, fun k hk => ?_⟩
      rw [hjac_iter]
      have hMk : M ^ k = 0 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [pow_add, hM3, zero_mul]
      rw [hMk, Matrix.zero_mulVec]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  let x₀ : Fin 3 → ℝ := ![1, 1, 0]
  have hx₀ : ∀ i : Fin 3, 0 ≤ x₀ i := by
    intro i; fin_cases i <;> simp [x₀]
  obtain ⟨y, hy⟩ := h 3 A 0 hAdiag hconv x₀ hx₀
  have hstep : ∀ t : ℝ, 0 ≤ t →
      (projection ∘ jacobi A 0) ![t, t, 0] = ![2 * t, 2 * t, 0] := by
    intro t ht
    simp only [Function.comp_apply, hjac]
    ext i
    fin_cases i <;>
      simp [projection, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      linarith
  have hiter : ∀ k : ℕ, (projection ∘ jacobi A 0)^[k] x₀ = ![(2 : ℝ) ^ k, (2 : ℝ) ^ k, 0] := by
    intro k
    induction k with
    | zero => simp [x₀]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hstep ((2 : ℝ) ^ k) (by positivity)]
      ext i
      fin_cases i <;> simp [pow_succ']
  have hy0 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop (𝓝 (y 0)) := by
    have hproj := (continuous_apply (0 : Fin 3)).continuousAt.tendsto.comp hy
    refine hproj.congr fun k => ?_
    simp [Function.comp_apply, hiter k]
  have hgt : ∀ᶠ k in atTop, y 0 + 1 < (2 : ℝ) ^ k :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop (y 0 + 1)
  have hlt : ∀ᶠ k in atTop, (2 : ℝ) ^ k < y 0 + 1 :=
    (tendsto_order.mp hy0).2 (y 0 + 1) (by linarith)
  obtain ⟨k, hk1, hk2⟩ := (hgt.and hlt).exists
  linarith

end OMA.P_mo_26365

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) :=
  OMA.P_mo_26365.disproof
