import OMAStatements.S_mo_151040
import Mathlib

/-!
# Proof for MathOverflow 151040

Proves all four claims of `OMA.S_mo_151040.main` by induction on `t`:
1. The forgetting-factor weights sum to `1`.
2. The online mean `μ_t` equals the exponentially weighted mean of `m` and `x 1, …, x t`.
3. The online scatter matrix `S_t` equals the exponentially weighted scatter matrix centered at `μ_t`
   (the cross terms from re-centering vanish identically because the weights sum to `1` and balance
   about `μ_t`).
4. `S_t` is positive semidefinite for every `t`.
-/

namespace OMA.P_mo_151040

open scoped BigOperators
open OMA.S_mo_151040

private lemma weights_sum (α : ℝ) :
    ∀ t : ℕ, (1 - α) ^ t + ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) = 1 := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos t), Nat.sub_self, pow_zero, mul_one]
    have hsum : ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t + 1 - i) =
        (1 - α) * ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hit : i ≤ t := (Finset.mem_Icc.mp hi).2
      have hsub : t + 1 - i = (t - i) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hsum]
    linear_combination (1 - α) * ih

private lemma state_fst_eq {N : ℕ} (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) :
    ∀ t : ℕ, (state α x m C t).1 =
      (1 - α) ^ t • m + ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • x i := by
  intro t
  induction t with
  | zero => simp [state]
  | succ t ih =>
    ext j
    have hij := congrArg (fun v => v j) ih
    simp only [state, step, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_apply] at hij ⊢
    rw [hij, Finset.sum_Icc_succ_top (Nat.succ_pos t), Nat.sub_self, pow_zero, mul_one]
    have hsum : ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t + 1 - i) * x i j =
        (1 - α) * ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * x i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hit : i ≤ t := (Finset.mem_Icc.mp hi).2
      have hsub : t + 1 - i = (t - i) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hsum]
    ring

private lemma center_balance {N : ℕ} (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (t : ℕ) (j : Fin N) :
    (1 - α) ^ t * (m j - (state α x m C t).1 j) +
      ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * (x i j - (state α x m C t).1 j) = 0 := by
  let μ := (state α x m C t).1
  have hw := weights_sum α t
  have hμ : μ j = (1 - α) ^ t * m j + ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * x i j := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using
      congrArg (fun v => v j) (state_fst_eq α x m C t)
  have hsplit : ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * (x i j - μ j) =
      (∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * x i j) -
        (∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i)) * μ j := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  change (1 - α) ^ t * (m j - μ j) +
    ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * (x i j - μ j) = 0
  have hw' : ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) = 1 - (1 - α) ^ t := by linarith
  rw [hsplit, hw', hμ]
  ring

private lemma state_snd_eq {N : ℕ} (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) :
    ∀ t : ℕ, let μ := (state α x m C t).1
      (state α x m C t).2 =
        (1 - α) ^ t • (C + Matrix.vecMulVec (m - μ) (m - μ)) +
          ∑ i ∈ Finset.Icc 1 t,
            (α * (1 - α) ^ (t - i)) • Matrix.vecMulVec (x i - μ) (x i - μ) := by
  intro t
  induction t with
  | zero =>
    ext j k
    simp [state]
  | succ t ih =>
    ext j k
    set μ := (state α x m C t).1
    set S := (state α x m C t).2
    set y := x (t + 1)
    set μ' := (state α x m C (t + 1)).1
    have hμ'_def : ∀ r : Fin N, μ' r = μ r + α * (y r - μ r) := fun r => rfl
    have hih := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M j k) ih
    have hcj : (1 - α) ^ t * (m j - μ j) +
        ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * (x i j - μ j) = 0 :=
      center_balance α x m C t j
    have hck : (1 - α) ^ t * (m k - μ k) +
        ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * (x i k - μ k) = 0 :=
      center_balance α x m C t k
    have hw := weights_sum α t
    simp only [state, step, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Pi.sub_apply] at hih ⊢
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos t), Nat.sub_self, pow_zero, mul_one]
    have hsum_split :
        ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t + 1 - i) * ((x i j - μ' j) * (x i k - μ' k)) =
          (1 - α) * ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * ((x i j - μ j) * (x i k - μ k))
          - (1 - α) * α * (y k - μ k) * ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * (x i j - μ j)
          - (1 - α) * α * (y j - μ j) * ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * (x i k - μ k)
          + (1 - α) * α ^ 2 * ((y j - μ j) * (y k - μ k)) *
            ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hit : i ≤ t := (Finset.mem_Icc.mp hi).2
      have hsub : t + 1 - i = (t - i) + 1 := by omega
      rw [hsub, pow_succ, hμ'_def j, hμ'_def k]
      ring
    rw [hsum_split, hμ'_def j, hμ'_def k]
    have hc1 : ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * (x i j - μ j) =
        -((1 - α) ^ t * (m j - μ j)) := by linarith
    have hc2 : ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) * (x i k - μ k) =
        -((1 - α) ^ t * (m k - μ k)) := by linarith
    have hw' : ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) = 1 - (1 - α) ^ t := by linarith
    have hsum_prev :
        ∑ c ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - c) * ((x c j - μ j) * (x c k - μ k)) =
          S j k - (1 - α) ^ t * (C j k + (m j - μ j) * (m k - μ k)) := by linarith
    rw [hc1, hc2, hw', hsum_prev]
    ring

private lemma vecMulVec_posSemidef {N : ℕ} (v : Fin N → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  refine ⟨?_, fun z => ?_⟩
  · ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · have hsq : (z.sum fun i xi => z.sum fun j xj => star xi * Matrix.vecMulVec v v i j * xj) =
        (∑ i ∈ z.support, z i * v i) ^ 2 := by
      simp only [Finsupp.sum, star_trivial, Matrix.vecMulVec_apply, pow_two, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsq]
    exact sq_nonneg _

private lemma state_psd {N : ℕ} (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hC : C.PosSemidef) :
    ∀ t : ℕ, (state α x m C t).2.PosSemidef := by
  intro t
  induction t with
  | zero => exact hC
  | succ t ih =>
    simp only [state, step]
    exact (ih.add ((vecMulVec_posSemidef _).smul (le_of_lt hα0))).smul (sub_nonneg.mpr hα1)

end OMA.P_mo_151040

/-- Proves `OMA.S_mo_151040.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_151040.main := by
  intro N α x m C hα0 hα1 hC t
  refine ⟨OMA.P_mo_151040.weights_sum α t, OMA.P_mo_151040.state_fst_eq α x m C t,
    OMA.P_mo_151040.state_snd_eq α x m C t, OMA.P_mo_151040.state_psd α x m C hα0 hα1 hC t⟩
