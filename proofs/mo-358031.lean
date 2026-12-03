import OMAStatements.S_mo_358031
import Mathlib

-- Credit: @Oceanswave

/-!
Disproof of MathOverflow 358031. In dimension `d = 1`, take the orientation-reversing
diffeomorphism `φ x = -x` (with inverse `ψ = φ`), compact set `K = {x₀}` where `x₀ 0 = 1`,
`k = 0`, and `ε = 1`. Every `MatrixType` map satisfies `f x₀ 0 = Real.exp (M 0 0) > 0`
since any `1 × 1` real matrix `M` is diagonal and `Matrix.exp_diagonal` gives
`(NormedSpace.exp M) 0 0 = Real.exp (M 0 0)`. Hence `‖f x₀ - φ x₀‖ ≥ |Real.exp (M 0 0) + 1| > 1`,
contradicting the `C⁰`-approximation bound `< 1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358031.main) := by
  intro h
  let x₀ : Fin 1 → ℝ := fun _ => 1
  obtain ⟨f, _, ⟨n, a, b, _, hf⟩, happrox⟩ :=
    h 1 (fun x : Fin 1 → ℝ => -x) (fun x : Fin 1 → ℝ => -x)
      contDiff_neg contDiff_neg (fun x => neg_neg x) (fun x => neg_neg x)
      neg_zero {x₀} isCompact_singleton 0 1 zero_lt_one
  have h0 : ‖iteratedFDeriv ℝ 0 f x₀ - iteratedFDeriv ℝ 0 (fun x : Fin 1 → ℝ => -x) x₀‖ < 1 :=
    happrox x₀ (Set.mem_singleton x₀) 0 le_rfl
  have hdiff : ‖f x₀ - -x₀‖ < 1 := by
    have heq :
        ‖iteratedFDeriv ℝ 0 f x₀ - iteratedFDeriv ℝ 0 (fun x : Fin 1 → ℝ => -x) x₀‖ =
          ‖f x₀ - -x₀‖ := by
      let e := (continuousMultilinearCurryFin0 ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).symm
      change ‖e (f x₀) - e (-x₀)‖ = ‖f x₀ - -x₀‖
      rw [← map_sub, e.norm_map]
    linarith
  have hcoord : ‖(f x₀ - -x₀) 0‖ < 1 :=
    lt_of_le_of_lt (norm_le_pi_norm (f x₀ - -x₀) 0) hdiff
  let M : Matrix (Fin 1) (Fin 1) ℝ := ∑ i : Fin n, b i x₀ • a i
  have hM : M = Matrix.diagonal (fun _ : Fin 1 => M 0 0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hfx : f x₀ 0 = Real.exp (M 0 0) := by
    rw [hf x₀]
    change (NormedSpace.exp M).mulVec x₀ 0 = Real.exp (M 0 0)
    rw [hM, Matrix.exp_diagonal, Matrix.mulVec_diagonal, Pi.coe_exp,
      ← congr_fun Real.exp_eq_exp_ℝ (M 0 0)]
    simp [x₀]
  rw [Pi.sub_apply, Pi.neg_apply, Real.norm_eq_abs, hfx, sub_neg_eq_add] at hcoord
  have hexp : 0 < Real.exp (M 0 0) := Real.exp_pos (M 0 0)
  have hpos : 0 < Real.exp (M 0 0) + 1 := by linarith
  have hx0 : x₀ 0 = 1 := rfl
  rw [hx0, abs_of_pos hpos] at hcoord
  linarith
