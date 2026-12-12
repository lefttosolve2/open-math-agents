import OMAStatements.S_mo_278201
import Mathlib

-- Problem: Poisson subordination of a finite-state Markov chain
-- Upstream: statements/mo-278201.lean (declaration OMA.S_mo_278201.main)
-- Credit: @taka12167

namespace OMA.M278201

open OMA.S_mo_278201 Matrix

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable abbrev coef (t : ℝ) (k : ℕ) : ℝ := Real.exp (-t) * t ^ k / (k.factorial : ℝ)

lemma coef_smul (M : Matrix α α ℝ) (t : ℝ) (k : ℕ) :
    coef t k • M ^ k = Real.exp (-t) • ((k.factorial : ℝ)⁻¹ • (t • M) ^ k) := by
  rw [smul_pow, smul_smul, smul_smul]
  congr 1
  simp only [coef]
  field_simp

lemma summ (M : Matrix α α ℝ) (t : ℝ) :
    Summable (fun k : ℕ => coef t k • M ^ k) := by
  simp only [coef_smul]
  letI : NormedRing (Matrix α α ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix α α ℝ) := Matrix.linftyOpNormedAlgebra
  exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • M)).const_smul (Real.exp (-t))

lemma exp_alg (t : ℝ) :
    NormedSpace.exp (algebraMap ℝ (Matrix α α ℝ) (-t)) = Real.exp (-t) • (1 : Matrix α α ℝ) := by
  rw [Matrix.algebraMap_eq_diagonal, Matrix.exp_diagonal, Pi.exp_def]
  ext i j
  by_cases h : i = j
  · subst h; simp [Matrix.diagonal_apply, Matrix.one_apply, Real.exp_eq_exp_ℝ]
  · simp [Matrix.diagonal_apply, Matrix.one_apply, h]

lemma tsum_eq (M : Matrix α α ℝ) (t : ℝ) :
    ∑' k : ℕ, coef t k • M ^ k = NormedSpace.exp (t • (M - 1)) := by
  have h1 : t • (M - 1) = t • M + algebraMap ℝ (Matrix α α ℝ) (-t) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, neg_smul, sub_eq_add_neg]
  rw [h1, Matrix.exp_add_of_commute _ _ (Algebra.commutes (-t) (t • M)).symm, exp_alg,
    mul_smul_comm, mul_one, NormedSpace.exp_eq_tsum ℝ, ← tsum_const_smul'']
  exact tsum_congr fun k => coef_smul M t k

lemma pow_nonneg' {M : Matrix α α ℝ} (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) :
    ∀ i j, 0 ≤ (M ^ k) i j := by
  induction k with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hM l j)

lemma pow_mulVec_one {M : Matrix α α ℝ} (hM : ∀ i, ∑ j, M i j = 1) (k : ℕ) :
    M ^ k *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
  have h1 : M *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
    funext i
    simp [Matrix.mulVec, dotProduct, hM i]
  induction k with
  | zero => rw [pow_zero, Matrix.one_mulVec]
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, ih]

lemma mulVec_tsum (M : Matrix α α ℝ) (t : ℝ) (f : α → ℝ) :
    ∑' k : ℕ, coef t k • (M ^ k *ᵥ f) = (∑' k : ℕ, coef t k • M ^ k) *ᵥ f := by
  let L : Matrix α α ℝ →ₗ[ℝ] (α → ℝ) :=
    { toFun := fun A => A *ᵥ f
      map_add' := fun A B => Matrix.add_mulVec A B f
      map_smul' := fun c A => Matrix.smul_mulVec c A f }
  have h := (LinearMap.toContinuousLinearMap L).map_tsum (summ M t)
  simp only [LinearMap.coe_toContinuousLinearMap', L, LinearMap.coe_mk, AddHom.coe_mk] at h
  rw [h]
  refine tsum_congr fun k => ?_
  rw [Matrix.smul_mulVec]

end OMA.M278201

open OMA.M278201 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_278201.main := by
  intro α _ _ M hM t ht
  have P1 := tsum_eq M t
  have P2 : ∀ f : α → ℝ,
      ∑' k : ℕ, (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) • (Matrix.mulVec (M ^ k) f) =
        Matrix.mulVec (NormedSpace.exp (t • (M - 1))) f := fun f => by
    rw [← P1]; exact mulVec_tsum M t f
  refine ⟨P1, P2, ?_, ?_⟩
  · intro i j
    rw [← P1]
    have h := congrFun (mulVec_tsum M t (Pi.single j 1)) i
    rw [Matrix.mulVec_single_one] at h
    change _ = (∑' k : ℕ, coef t k • M ^ k) i j at h
    rw [← h]
    refine (tsum_nonneg fun k => ?_ : (0 : α → ℝ) ≤ _) i
    intro l
    rw [Matrix.mulVec_single_one]
    show 0 ≤ coef t k * (M ^ k) l j
    exact mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ht _))
      (Nat.cast_nonneg _)) (pow_nonneg' hM.1 k l j)
  · intro i
    have h := congrFun (P2 (fun _ => 1)) i
    rw [show ∑ j, NormedSpace.exp (t • (M - 1)) i j =
        (NormedSpace.exp (t • (M - 1)) *ᵥ (fun _ => (1 : ℝ))) i by
      simp [Matrix.mulVec, dotProduct], ← h]
    simp only [pow_mulVec_one hM.2]
    have hc : Summable (fun k : ℕ => Real.exp (-t) * t ^ k / (k.factorial : ℝ)) := by
      have := (Real.summable_pow_div_factorial t).mul_left (Real.exp (-t))
      simpa [mul_div_assoc] using this
    rw [hc.tsum_smul_const]
    have hsum : ∑' k : ℕ, Real.exp (-t) * t ^ k / (k.factorial : ℝ) = 1 := by
      simp only [mul_div_assoc]
      rw [tsum_mul_left]
      have := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) t
      rw [← this, ← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hsum]
    simp
