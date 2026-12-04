import OMAStatements.S_mo_151040

namespace OMA.X_mo_151040
open OMA.S_mo_151040 Finset

theorem split (α : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ Icc 1 (t + 1), α * (1 - α) ^ (t + 1 - k) * g k =
      (1 - α) * ∑ k ∈ Icc 1 t, α * (1 - α) ^ (t - k) * g k + α * g (t + 1) := by
  rw [sum_Icc_succ_top (by omega), mul_sum]
  congr 1
  · apply sum_congr rfl
    intro k hk
    have hk' : k ≤ t := (mem_Icc.mp hk).2
    rw [show t + 1 - k = (t - k) + 1 by omega, pow_succ]
    ring
  · simp

theorem weights (α : ℝ) (t : ℕ) : (1 - α) ^ t + ∑ k ∈ Icc 1 t, α * (1 - α) ^ (t - k) = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := split α (fun _ => 1) t
    simp only [mul_one] at h
    rw [h, pow_succ]
    linear_combination (1 - α) * ih

theorem mean (N : ℕ) (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ) (C : Matrix (Fin N) (Fin N) ℝ)
    (t : ℕ) (i : Fin N) :
    (state α x m C t).1 i = (1 - α) ^ t * m i + ∑ k ∈ Icc 1 t, α * (1 - α) ^ (t - k) * x k i := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    have h := split α (fun k => x k i) t
    show (step α (state α x m C t) (x (t + 1))).1 i = _
    simp only [step, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h, ih, pow_succ]
    ring

theorem second (N : ℕ) (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ) (C : Matrix (Fin N) (Fin N) ℝ)
    (t : ℕ) (i j : Fin N) :
    (state α x m C t).2 i j = (1 - α) ^ t * (C i j + m i * m j) +
      ∑ k ∈ Icc 1 t, α * (1 - α) ^ (t - k) * (x k i * x k j) -
      (state α x m C t).1 i * (state α x m C t).1 j := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    have h := split α (fun k => x k i * x k j) t
    show (step α (state α x m C t) (x (t + 1))).2 i j =
      _ + _ - (step α (state α x m C t) (x (t + 1))).1 i * (step α (state α x m C t) (x (t + 1))).1 j
    simp only [step, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.smul_apply,
      Matrix.add_apply, Matrix.vecMulVec_apply]
    rw [h, ih, pow_succ]
    ring

end OMA.X_mo_151040

open OMA.S_mo_151040 OMA.X_mo_151040 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_151040.main := by
  intro N α x m C hα hα1 hC t
  dsimp only
  refine ⟨weights α t, ?_, ?_, ?_⟩
  · funext i
    rw [mean]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · ext i j
    rw [second]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Pi.sub_apply]
    have hw := weights α t
    have hmi := mean N α x m C t i
    have hmj := mean N α x m C t j
    set μi := (state α x m C t).1 i
    set μj := (state α x m C t).1 j
    have e : ∑ k ∈ Icc 1 t, α * (1 - α) ^ (t - k) * ((x k i - μi) * (x k j - μj)) =
        ∑ k ∈ Icc 1 t, α * (1 - α) ^ (t - k) * (x k i * x k j)
        - μj * ∑ k ∈ Icc 1 t, α * (1 - α) ^ (t - k) * x k i
        - μi * ∑ k ∈ Icc 1 t, α * (1 - α) ^ (t - k) * x k j
        + μi * μj * ∑ k ∈ Icc 1 t, α * (1 - α) ^ (t - k) := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _; ring
    rw [e]
    have hs1 : ∑ k ∈ Icc 1 t, α * (1 - α) ^ (t - k) * x k i = μi - (1 - α) ^ t * m i := by linarith
    have hs2 : ∑ k ∈ Icc 1 t, α * (1 - α) ^ (t - k) * x k j = μj - (1 - α) ^ t * m j := by linarith
    have hs3 : ∑ k ∈ Icc 1 t, α * (1 - α) ^ (t - k) = 1 - (1 - α) ^ t := by linarith
    rw [hs1, hs2, hs3]
    ring
  · induction t with
    | zero => simpa [state] using hC
    | succ t ih =>
      show ((1 - α) • ((state α x m C t).2 + α • Matrix.vecMulVec (x (t + 1) - (state α x m C t).1)
        (x (t + 1) - (state α x m C t).1))).PosSemidef
      apply Matrix.PosSemidef.smul _ (by linarith)
      apply ih.add
      apply Matrix.PosSemidef.smul _ hα.le
      have := Matrix.posSemidef_vecMulVec_self_star (x (t + 1) - (state α x m C t).1)
      simpa using this
