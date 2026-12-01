import OMAStatements.S_arxiv_2504_20515
import Mathlib

open Matrix

namespace OMA.PIntegral

lemma dot_deriv {n : ℕ} {x y : ℝ → Fin n → ℝ} {x' y' : Fin n → ℝ} {I : Set ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivWithinAt (fun s => x s i) (x' i) I t)
    (hy : ∀ i, HasDerivWithinAt (fun s => y s i) (y' i) I t) :
    HasDerivWithinAt (fun s => x s ⬝ᵥ y s) (x' ⬝ᵥ y t + x t ⬝ᵥ y') I t := by
  have h : HasDerivWithinAt (fun s => ∑ i, x s i * y s i)
      (∑ i, (x' i * y t i + x t i * y' i)) I t :=
    HasDerivWithinAt.fun_sum (fun i _ => (hx i).mul (hy i))
  rw [Finset.sum_add_distrib] at h
  exact h

lemma mulVec_deriv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {x : ℝ → Fin n → ℝ}
    {x' : Fin n → ℝ} {I : Set ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivWithinAt (fun s => x s i) (x' i) I t) :
    ∀ i, HasDerivWithinAt (fun s => (A *ᵥ x s) i) ((A *ᵥ x') i) I t := by
  intro i
  have h : HasDerivWithinAt (fun s => ∑ j, A i j * x s j) (∑ j, A i j * x' j) I t :=
    HasDerivWithinAt.fun_sum (fun j _ => (hx j).const_mul (A i j))
  exact h

lemma skew_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = 0 := by
  have h : x ⬝ᵥ (A *ᵥ x) = -(x ⬝ᵥ (A *ᵥ x)) := by
    calc x ⬝ᵥ (A *ᵥ x) = (x ᵥ* A) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
      _ = (Aᵀ *ᵥ x) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
      _ = -(x ⬝ᵥ (A *ᵥ x)) := by rw [hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

end OMA.PIntegral

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_20515.main := by
  intro n m _hm A hA q p I hI hq hp qdot pdot t u ht hu
  have hD : ∀ x ∈ I, HasDerivWithinAt
      (fun s => OMA.S_arxiv_2504_20515.firstIntegral m A (q s) (p s)) 0 I x := by
    intro x hx
    have hp' : ∀ i, HasDerivWithinAt (fun s => p s i)
        ((A *ᵥ p x + OMA.S_arxiv_2504_20515.multiplier m A (q x) (p x) • q x) i) I x :=
      fun i => pdot x hx i
    have hq' : ∀ i, HasDerivWithinAt (fun s => q s i) ((m⁻¹ • p x) i) I x :=
      fun i => qdot x hx i
    have hAp := OMA.PIntegral.mulVec_deriv A hp'
    have hAq := OMA.PIntegral.mulVec_deriv A hq'
    have h1 := OMA.PIntegral.dot_deriv hAp hAp
    have h2 := OMA.PIntegral.dot_deriv hp' hAq
    have h3 := OMA.PIntegral.dot_deriv hp' hp'
    have h4 := h2.sub (h3.const_mul m⁻¹)
    have h5 := h1.sub (h4.fun_pow 2)
    refine h5.congr_deriv ?_
    simp only [OMA.S_arxiv_2504_20515.multiplier, mulVec_add, mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, Pi.sub_apply]
    norm_num
    have e1 : (A *ᵥ p x) ⬝ᵥ ((A * A) *ᵥ p x) = 0 := by
      rw [← mulVec_mulVec]
      exact OMA.PIntegral.skew_self hA _
    have e1' : ((A * A) *ᵥ p x) ⬝ᵥ (A *ᵥ p x) = 0 := by
      rw [dotProduct_comm]
      exact e1
    have e2 : q x ⬝ᵥ (A *ᵥ q x) = 0 := OMA.PIntegral.skew_self hA _
    have e3 : p x ⬝ᵥ (A *ᵥ p x) = 0 := OMA.PIntegral.skew_self hA _
    have e3' : (A *ᵥ p x) ⬝ᵥ p x = 0 := by
      rw [dotProduct_comm]
      exact e3
    have e4 : p x ⬝ᵥ q x = 0 := hp x hx
    have e4' : q x ⬝ᵥ p x = 0 := by
      rw [dotProduct_comm]
      exact e4
    have c : (A *ᵥ q x) ⬝ᵥ (A *ᵥ p x) = (A *ᵥ p x) ⬝ᵥ (A *ᵥ q x) := dotProduct_comm _ _
    simp only [e1, e1', e2, e3, e3', e4, e4', c]
    ring
  have key := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => OMA.S_arxiv_2504_20515.firstIntegral m A (q s) (p s))
    (f' := fun _ => 0) (C := 0) hD (fun _ _ => by simp) ht hu
  have h0 : OMA.S_arxiv_2504_20515.firstIntegral m A (q u) (p u)
      - OMA.S_arxiv_2504_20515.firstIntegral m A (q t) (p t) = 0 := by
    simpa using key
  linarith
