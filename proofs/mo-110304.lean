import OMAStatements.S_mo_110304
import Mathlib

/-!
# Disproof of the 3D Vogt-type rigidity conjecture (`mo-110304`)

Take `L = 1` and the generalized helix whose unit tangent traces a circle of
constant latitude (`r = 3/5`, `h = 4/5`) with convex turning angle
`φ(s) = π * (s + s^2)`. Then `κ(s) = (3π/5)(1 + 2s)` and
`τ(s) = (4π/5)(1 + 2s)` are strictly positive and strictly increasing on `[0, 1]`,
the vertical component of `chord 1 T` is `4/5 ≠ 0`, and `φ(1) - φ(0) = 2π` yields
`B 1 = B 0`, so `|dot (B 0) (chord 1 T)| = |dot (B 1) (chord 1 T)|` while
`κ 1 ≠ κ 0`.
-/

namespace OMA.P_mo_110304

open OMA.S_mo_110304

private noncomputable def φ (s : ℝ) : ℝ := Real.pi * (s + s ^ 2)

private noncomputable def φ' (s : ℝ) : ℝ := Real.pi * (1 + 2 * s)

private noncomputable def r : ℝ := 3 / 5

private noncomputable def h : ℝ := 4 / 5

private noncomputable def T0 (s : ℝ) : V :=
  ![r * Real.cos (φ s), r * Real.sin (φ s), h]

private noncomputable def N0 (s : ℝ) : V :=
  ![-Real.sin (φ s), Real.cos (φ s), 0]

private noncomputable def B0 (s : ℝ) : V :=
  ![-h * Real.cos (φ s), -h * Real.sin (φ s), r]

private noncomputable def κ0 (s : ℝ) : ℝ := r * φ' s

private noncomputable def τ0 (s : ℝ) : ℝ := h * φ' s

private lemma hasDerivAt_φ (s : ℝ) : HasDerivAt φ (φ' s) s := by
  unfold φ φ'
  have hd : HasDerivAt (fun t : ℝ => t + t ^ 2) (1 + 2 * s) s :=
    ((hasDerivAt_id s).add (hasDerivAt_pow 2 s)).congr_deriv (by ring)
  exact (hd.const_mul Real.pi).congr_deriv (by ring)

private lemma frenet_counter : Frenet 1 T0 N0 B0 κ0 τ0 := by
  intro s hs
  rw [Set.mem_Icc] at hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold κ0 φ' r
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  · simp only [dot, T0, r, h, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (9 / 25 : ℝ) * Real.cos_sq_add_sin_sq (φ s)
  · simp only [dot, N0, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination Real.sin_sq_add_cos_sq (φ s)
  · simp only [dot, T0, N0, r, h, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  · ext i
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
      simp only [B0, cross, T0, N0, r, h, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    · ring
    · ring
    · linear_combination -(3 / 5 : ℝ) * Real.cos_sq_add_sin_sq (φ s)
  · intro i
    have hcos : HasDerivAt (fun t => Real.cos (φ t)) (-Real.sin (φ s) * φ' s) s :=
      ((Real.hasDerivAt_cos (φ s)).comp s (hasDerivAt_φ s)).congr_deriv (by ring)
    have hsin : HasDerivAt (fun t => Real.sin (φ t)) (Real.cos (φ s) * φ' s) s :=
      ((Real.hasDerivAt_sin (φ s)).comp s (hasDerivAt_φ s)).congr_deriv (by ring)
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · simp only [T0, κ0, N0, Fin.isValue, Matrix.cons_val_zero]
        exact (hcos.const_mul r).congr_deriv (by ring)
      · simp only [N0, κ0, T0, τ0, B0, Fin.isValue, Matrix.cons_val_zero]
        exact hsin.neg.congr_deriv (by unfold r h; ring)
      · simp only [B0, τ0, N0, Fin.isValue, Matrix.cons_val_zero]
        exact (hcos.const_mul (-h)).congr_deriv (by ring)
    · refine ⟨?_, ?_, ?_⟩
      · simp only [T0, κ0, N0, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact (hsin.const_mul r).congr_deriv (by ring)
      · simp only [N0, κ0, T0, τ0, B0, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact hcos.congr_deriv (by unfold r h; ring)
      · simp only [B0, τ0, N0, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact (hsin.const_mul (-h)).congr_deriv (by ring)
    · refine ⟨?_, ?_, ?_⟩
      · simp only [T0, κ0, N0, Fin.isValue, Matrix.cons_val]
        exact (hasDerivAt_const s h).congr_deriv (by ring)
      · simp only [N0, κ0, T0, τ0, B0, Fin.isValue, Matrix.cons_val]
        exact (hasDerivAt_const s (0 : ℝ)).congr_deriv (by unfold r h; ring)
      · simp only [B0, τ0, N0, Fin.isValue, Matrix.cons_val]
        exact (hasDerivAt_const s r).congr_deriv (by ring)

private lemma disprove_main :
    ¬ (∀ (L : ℝ) (T N B : ℝ → V) (κ τ : ℝ → ℝ),
        0 < L → Frenet L T N B κ τ → MonotoneOn κ (Set.Icc 0 L) →
        MonotoneOn τ (Set.Icc 0 L) → chord L T ≠ 0 →
        |dot (B 0) (chord L T)| ≤ |dot (B L) (chord L T)| ∧
        (|dot (B 0) (chord L T)| = |dot (B L) (chord L T)| →
          ∀ s ∈ Set.Icc 0 L, κ s = κ 0 ∧ τ s = τ 0)) := by
  intro hmain
  have hκ_mono : MonotoneOn κ0 (Set.Icc 0 1) := by
    intro a _ b _ hab
    unfold κ0 φ' r
    nlinarith [Real.pi_pos]
  have hτ_mono : MonotoneOn τ0 (Set.Icc 0 1) := by
    intro a _ b _ hab
    unfold τ0 φ' h
    nlinarith [Real.pi_pos]
  have hchord_ne : chord 1 T0 ≠ 0 := by
    intro hzero
    have hz2 : chord 1 T0 2 = 0 := congrFun hzero 2
    simp only [chord, T0, h, Fin.isValue, Matrix.cons_val, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, one_mul] at hz2
    norm_num at hz2
  have hres := hmain 1 T0 N0 B0 κ0 τ0 one_pos frenet_counter hκ_mono hτ_mono hchord_ne
  have hB_eq : B0 1 = B0 0 := by
    ext i
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ1 : φ 1 = 2 * Real.pi := by simp [φ]; ring
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
      simp [B0, hφ0, hφ1, Real.cos_two_pi, Real.sin_two_pi]
  have heq_dot : |dot (B0 0) (chord 1 T0)| = |dot (B0 1) (chord 1 T0)| := by
    rw [hB_eq]
  have hconst := hres.2 heq_dot 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hκ_eq : κ0 1 = κ0 0 := hconst.1
  unfold κ0 φ' r at hκ_eq
  linarith [Real.pi_pos]

end OMA.P_mo_110304

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110304.main) :=
  OMA.P_mo_110304.disprove_main
