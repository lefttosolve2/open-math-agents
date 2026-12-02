import OMAStatements.S_mo_270592
import Mathlib

open NormedSpace

theorem OMA.solution : type_of% @OMA.S_mo_270592.main := by
  intro 𝔸 _ _ _ A B
  letI : NormedAlgebra ℚ (𝔸 →L[ℝ] 𝔸) := NormedAlgebra.restrictScalars ℚ ℝ (𝔸 →L[ℝ] 𝔸)
  obtain ⟨Lm, hLm⟩ : ∃ Lm : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸, ∀ x y, Lm x y = x * y :=
    ⟨ContinuousLinearMap.mul ℝ 𝔸, fun x y => rfl⟩
  obtain ⟨Rm, hRm⟩ : ∃ Rm : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸, ∀ x y, Rm x y = y * x :=
    ⟨(ContinuousLinearMap.mul ℝ 𝔸).flip, fun x y => rfl⟩
  have hLpow : ∀ n : ℕ, (Lm A) ^ n = Lm (A ^ n) := by
    intro n
    induction n with
    | zero =>
      ext X
      simp [hLm]
    | succ n ih =>
      rw [pow_succ, ih]
      ext X
      rw [ContinuousLinearMap.mul_apply, hLm, hLm, hLm, pow_succ, mul_assoc]
  have hRpow : ∀ n : ℕ, (Rm A) ^ n = Rm (A ^ n) := by
    intro n
    induction n with
    | zero =>
      ext X
      simp [hRm]
    | succ n ih =>
      rw [pow_succ, ih]
      ext X
      rw [ContinuousLinearMap.mul_apply, hRm, hRm, hRm, pow_succ', mul_assoc]
  have hA := exp_series_hasSum_exp' (𝕂 := ℝ) A
  have hexpL : exp (Lm A) = Lm (exp A) := by
    have h1 := exp_series_hasSum_exp' (𝕂 := ℝ) (Lm A)
    have h2 := Lm.hasSum hA
    simp only [map_smul, ← hLpow] at h2
    exact h1.unique h2
  have hexpR : exp (Rm A) = Rm (exp A) := by
    have h1 := exp_series_hasSum_exp' (𝕂 := ℝ) (Rm A)
    have h2 := Rm.hasSum hA
    simp only [map_smul, ← hRpow] at h2
    exact h1.unique h2
  have hcomm : Commute (Rm A) (Lm A) := by
    show Rm A * Lm A = Lm A * Rm A
    ext X
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hRm, hLm, hLm, hRm,
      mul_assoc]
  have hS := exp_series_hasSum_exp' (𝕂 := ℝ) (Rm A + Lm A)
  have hSB := (ContinuousLinearMap.apply ℝ 𝔸 B).hasSum hS
  have hval : (ContinuousLinearMap.apply ℝ 𝔸 B) (exp (Rm A + Lm A)) = exp A * B * exp A := by
    rw [exp_add_of_commute hcomm, hexpL, hexpR]
    show (Rm (exp A) * Lm (exp A)) B = exp A * B * exp A
    rw [ContinuousLinearMap.mul_apply, hRm, hLm]
  rw [hval] at hSB
  have hiter : ∀ n : ℕ, ((Rm A + Lm A) ^ n) B = (fun X => X * A + A * X)^[n] B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, Function.iterate_succ_apply']
      rw [ContinuousLinearMap.add_apply, hRm, hLm]
  have heq : (fun n : ℕ => (ContinuousLinearMap.apply ℝ 𝔸 B)
      (((n.factorial : ℝ)⁻¹) • (Rm A + Lm A) ^ n))
      = fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (fun X => X * A + A * X)^[k] B := by
    funext n
    rw [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, hiter]
  rw [heq] at hSB
  exact hSB
