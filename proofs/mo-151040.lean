import OMAStatements.S_mo_151040
import Mathlib

/-!
# mo-151040: online (exponentially weighted) estimation of mean and covariance

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/151040

Proof. Write `w0 = (1 - α)^t`, `w i = α (1 - α)^(t - i)`. Every weighted sum `∑ w i • f i`
obeys `W_{t+1} = (1 - α) • W_t + α • f (t+1)` (`wsum_succ`). By induction on `t`:
the weights sum to one, `μ_t` is the weighted mean, and
`S_t = A_t - μ_t μ_tᵀ` with `A_t = w0 • (C + m mᵀ) + ∑ w i • x_i x_iᵀ` the raw second moment
(an entrywise ring identity in the step). Expanding the scatter about `μ_t` entrywise and using
the first two facts turns `A_t - μ_t μ_tᵀ` into the stated centred form. Positive
semidefiniteness is by induction on the recursion itself: each update adds a PSD outer product
and scales by nonnegative numbers.
-/

open scoped Matrix

namespace OMA.P151040

open OMA.S_mo_151040

lemma wsum_succ {M : Type*} [AddCommGroup M] [Module ℝ M] (α : ℝ) (f : ℕ → M) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 (t + 1), (α * (1 - α) ^ (t + 1 - i)) • f i =
      (1 - α) • ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • f i + α • f (t + 1) := by
  rw [Finset.sum_Icc_succ_top (by omega), Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ t := (Finset.mem_Icc.mp hi).2
    rw [show t + 1 - i = (t - i) + 1 by omega, pow_succ, smul_smul]
    congr 1
    ring
  · simp

lemma wsum_succ_real (α : ℝ) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 (t + 1), α * (1 - α) ^ (t + 1 - i) =
      (1 - α) * ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) + α := by
  have := wsum_succ α (fun _ => (1 : ℝ)) t
  simpa using this

lemma weights (α : ℝ) (t : ℕ) :
    (1 - α) ^ t + ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [wsum_succ_real, pow_succ]
    linear_combination (1 - α) * ih

lemma mean {N : ℕ} (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (t : ℕ) :
    (state α x m C t).1 =
      (1 - α) ^ t • m + ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • x i := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    rw [wsum_succ]
    simp only [state, step]
    rw [ih]
    generalize (∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • x i) = s
    ext a
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pow_succ]
    ring

lemma raw {N : ℕ} (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (t : ℕ) :
    (state α x m C t).2 =
      ((1 - α) ^ t • (C + Matrix.vecMulVec m m) +
        ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • Matrix.vecMulVec (x i) (x i)) -
      Matrix.vecMulVec (state α x m C t).1 (state α x m C t).1 := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    rw [wsum_succ]
    simp only [state, step]
    rw [ih]
    generalize (∑ i ∈ Finset.Icc 1 t,
      (α * (1 - α) ^ (t - i)) • Matrix.vecMulVec (x i) (x i)) = s
    generalize (state α x m C t).1 = μ
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pow_succ]
    ring

lemma psd {N : ℕ} (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (h0 : 0 < α) (h1 : α ≤ 1) (hC : C.PosSemidef) (t : ℕ) :
    (state α x m C t).2.PosSemidef := by
  induction t with
  | zero => simpa [state] using hC
  | succ t ih =>
    simp only [state, step]
    have hv : ∀ v : Fin N → ℝ, (Matrix.vecMulVec v v).PosSemidef := by
      intro v
      simpa using Matrix.posSemidef_vecMulVec_self_star v
    exact (ih.add ((hv _).smul h0.le)).smul (by linarith)

end OMA.P151040

open OMA.P151040 OMA.S_mo_151040 in
theorem OMA.solution : type_of% @OMA.S_mo_151040.main := by
  intro N α x m C h0 h1 hC t
  have hw := weights α t
  have hm := mean α x m C t
  refine ⟨hw, hm, ?_, psd α x m C h0 h1 hC t⟩
  rw [raw α x m C t]
  generalize (state α x m C t).1 = μ at hm ⊢
  ext a b
  have hma := congrFun hm a
  have hmb := congrFun hm b
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hma hmb
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Pi.sub_apply, smul_eq_mul]
  have key : ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * ((x i a - μ a) * (x i b - μ b)) =
      ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * (x i a * x i b)
      - μ b * ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * x i a
      - μ a * ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * x i b
      + μ a * μ b * ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [key]
  linear_combination (-(μ a * μ b)) * hw - μ b * hma - μ a * hmb
