import OMAStatements.S_mo_278201
import Mathlib

-- Proof of mo-278201
-- Credit: @shingokmg
-- Method: t(M - 1) = tM + (-t)·1 with commuting summands, so exp (t(M - 1)) = e^{-t} exp (tM);
-- the exponential series of tM then gives the Poisson-weighted HasSum, which is pushed through
-- `A ↦ A *ᵥ f` and evaluated coordinatewise. Stochasticity: entries are sums of nonnegative terms,
-- and M^k *ᵥ 1 = 1 with ∑ e^{-t} t^k/k! = 1.

namespace OMA.P_mo_278201

open OMA.S_mo_278201 Matrix

theorem pow_nonneg' {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ)
    (hM : ∀ i j, 0 ≤ M i j) : ∀ k : ℕ, ∀ i j, 0 ≤ (M ^ k) i j := by
  intro k
  induction k with
  | zero => intro i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hM l j)

theorem pow_mulVec_one {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ)
    (hM : ∀ i, ∑ j, M i j = 1) : ∀ k : ℕ, (M ^ k) *ᵥ (1 : α → ℝ) = 1 := by
  have h1 : M *ᵥ (1 : α → ℝ) = 1 := by
    ext i; simp [Matrix.mulVec, dotProduct, hM i]
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, ih]

theorem main_aux {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ)
    (hM : IsStochastic M) (t : ℝ) (_ht : 0 ≤ t) :
    (∑' k : ℕ, (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) • (M ^ k) =
          NormedSpace.exp (t • (M - 1))) ∧
        (∀ f : α → ℝ,
          ∑' k : ℕ, (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) • (Matrix.mulVec (M ^ k) f) =
            Matrix.mulVec (NormedSpace.exp (t • (M - 1))) f) ∧
        IsStochastic (NormedSpace.exp (t • (M - 1))) := by
  set c : ℕ → ℝ := fun k => Real.exp (-t) * t ^ k / (k.factorial : ℝ) with hc
  set E := NormedSpace.exp (t • (M - 1)) with hEdef
  have hE : E = Real.exp (-t) • NormedSpace.exp (t • M) := by
    have hsplit : t • (M - 1) = t • M + (-t) • (1 : Matrix α α ℝ) := by
      rw [smul_sub, neg_smul, sub_eq_add_neg]
    have hcomm : Commute (t • M) ((-t) • (1 : Matrix α α ℝ)) :=
      (Commute.one_right M).smul_left t |>.smul_right (-t)
    rw [hEdef, hsplit, Matrix.exp_add_of_commute _ _ hcomm]
    have h1 : NormedSpace.exp ((-t) • (1 : Matrix α α ℝ)) =
        algebraMap ℝ (Matrix α α ℝ) (Real.exp (-t)) := by
      have hd : (-t) • (1 : Matrix α α ℝ) = Matrix.diagonal (fun _ => -t) := by
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, h]
      rw [hd, Matrix.exp_diagonal, Pi.exp_def, ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one]
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, h]
    rw [h1, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  have hs : HasSum (fun k => c k • M ^ k) E := by
    have h0 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • M) ^ k)
        (NormedSpace.exp (t • M)) := by
      open scoped Matrix.Norms.Operator in
      exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • M)
    rw [hE]
    convert h0.const_smul (Real.exp (-t)) using 1
    funext k
    rw [smul_pow, smul_smul, smul_smul, hc]
    congr 1
    field_simp
  have hv : ∀ f : α → ℝ, HasSum (fun k => c k • ((M ^ k) *ᵥ f)) (E *ᵥ f) := by
    intro f
    let L : Matrix α α ℝ →+ (α → ℝ) :=
      { toFun := fun A => A *ᵥ f
        map_zero' := Matrix.zero_mulVec f
        map_add' := fun A B => Matrix.add_mulVec A B f }
    have hL : Continuous L := Continuous.matrix_mulVec continuous_id continuous_const
    have h2 : (fun k => c k • ((M ^ k) *ᵥ f)) = L ∘ (fun k => c k • M ^ k) := by
      funext k
      simp only [Function.comp_apply, L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.smul_mulVec]
    rw [h2]
    exact hs.map L hL
  refine ⟨hs.tsum_eq, fun f => (hv f).tsum_eq, ?_, ?_⟩
  · intro i j
    have h := Pi.hasSum.1 (hv (Pi.single j 1)) i
    have hEij : (E *ᵥ Pi.single j 1) i = E i j := by
      rw [Matrix.mulVec_single_one]; rfl
    rw [← hEij]
    refine h.nonneg fun k => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    have : ((M ^ k) *ᵥ Pi.single j 1) i = (M ^ k) i j := by
      rw [Matrix.mulVec_single_one]; rfl
    rw [this]
    exact mul_nonneg (by rw [hc]; positivity) (pow_nonneg' M hM.1 k i j)
  · intro i
    have h := Pi.hasSum.1 (hv 1) i
    simp only [pow_mulVec_one M hM.2, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
    have hsum1 : HasSum c 1 := by
      have h0 : HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ)) (Real.exp t) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) t
      have := h0.mul_left (Real.exp (-t))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      have hc' : c = fun k : ℕ => Real.exp (-t) * (t ^ k / (k.factorial : ℝ)) := by
        funext k; rw [hc]; ring
      rw [hc']
      exact this
    have heq := h.unique hsum1
    have hrow : (E *ᵥ (1 : α → ℝ)) i = ∑ j, E i j := by
      simp [Matrix.mulVec, dotProduct]
    rw [← hrow, heq]

end OMA.P_mo_278201

theorem OMA.solution : type_of% @OMA.S_mo_278201.main :=
  fun {_α} _ _ M hM t ht => OMA.P_mo_278201.main_aux M hM t ht
