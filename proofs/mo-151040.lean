import OMAStatements.S_mo_151040
import Mathlib

/-!
Induction on `t`. The weights satisfy `w_{t+1,i} = (1 - α) w_{t,i}`, `w_{t+1,t+1} = α`; for the
scatter matrix one proves for every centre `z` that the weighted scatter about `z` equals
`S_t + (μ_t - z)(μ_t - z)ᵀ` (parallel axis identity). Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_151040

open OMA.S_mo_151040 Matrix

lemma wsum_succ {M : Type*} [AddCommGroup M] [Module ℝ M] (α : ℝ) (g : ℕ → M) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 (t + 1), (α * (1 - α) ^ (t + 1 - i)) • g i =
      (1 - α) • ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • g i + α • g (t + 1) := by
  rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, mul_one, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_Icc] at hi
  rw [smul_smul, show t + 1 - i = (t - i) + 1 by omega, pow_succ]
  congr 1
  ring

end OMA.P_mo_151040

open OMA.S_mo_151040 OMA.P_mo_151040 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_151040.main := by
  intro N α x m C hα0 hα1 hC
  have hw : ∀ t : ℕ, (1 - α) ^ t + ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) = 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h := wsum_succ α (fun _ => (1 : ℝ)) t
      simp only [smul_eq_mul, mul_one] at h
      rw [h, pow_succ]
      linear_combination (1 - α) * ih
  have hμ : ∀ t : ℕ, (state α x m C t).1 =
      (1 - α) ^ t • m + ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • x i := by
    intro t
    induction t with
    | zero => simp [state]
    | succ t ih =>
      simp only [state, step]
      rw [ih, wsum_succ, pow_succ]
      module
  have key : ∀ (t : ℕ) (z : Fin N → ℝ),
      (1 - α) ^ t • (C + vecMulVec (m - z) (m - z)) +
        ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • vecMulVec (x i - z) (x i - z) =
      (state α x m C t).2 + vecMulVec ((state α x m C t).1 - z) ((state α x m C t).1 - z) := by
    intro t
    induction t with
    | zero => intro z; simp [state]
    | succ t ih =>
      intro z
      rw [wsum_succ]
      have h1 : (1 - α) ^ (t + 1) • (C + vecMulVec (m - z) (m - z)) +
          ((1 - α) • ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • vecMulVec (x i - z) (x i - z)
            + α • vecMulVec (x (t + 1) - z) (x (t + 1) - z)) =
          (1 - α) • ((1 - α) ^ t • (C + vecMulVec (m - z) (m - z)) +
            ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • vecMulVec (x i - z) (x i - z)) +
          α • vecMulVec (x (t + 1) - z) (x (t + 1) - z) := by
        rw [pow_succ]
        module
      rw [h1, ih z]
      simp only [state, step]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
  have hpsd : ∀ t : ℕ, (state α x m C t).2.PosSemidef := by
    intro t
    induction t with
    | zero => simpa [state] using hC
    | succ t ih =>
      simp only [state, step]
      refine Matrix.PosSemidef.smul ?_ (by linarith)
      refine ih.add (Matrix.PosSemidef.smul ?_ hα0.le)
      have := posSemidef_vecMulVec_self_star (x (t + 1) - (state α x m C t).1)
      simpa using this
  intro t μ S
  refine ⟨hw t, hμ t, ?_, hpsd t⟩
  have h := key t (state α x m C t).1
  simp only [sub_self, zero_vecMulVec, add_zero] at h
  exact h.symm
