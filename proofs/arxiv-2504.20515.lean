import OMAStatements.S_arxiv_2504_20515
import Mathlib

/-!
Skew-symmetry gives `w ⬝ᵥ A *ᵥ w = 0` for every vector `w`. The product rule on the finite sums
defining dot products and `mulVec` computes the derivative of the first integral within `I`,
which vanishes by these identities and `p ⬝ᵥ q = 0`. The mean value inequality on the convex
set `I` with bound `0` then shows that the first integral is constant on `I`.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_20515.main := by
  intro n m _hm A _hA q p I _hI _hq _hp _qdot _pdot t u _ht _hu
  have L1 : ∀ (f g : ℝ → Fin n → ℝ) (f' g' : Fin n → ℝ) (x : ℝ),
      (∀ i, HasDerivWithinAt (fun s => f s i) (f' i) I x) →
      (∀ i, HasDerivWithinAt (fun s => g s i) (g' i) I x) →
      HasDerivWithinAt (fun s => f s ⬝ᵥ g s) (f' ⬝ᵥ g x + f x ⬝ᵥ g') I x := by
    intro f g f' g' x hf hg
    have h : HasDerivWithinAt (fun s => ∑ i, f s i * g s i)
        (∑ i, (f' i * g x i + f x i * g' i)) I x :=
      HasDerivWithinAt.fun_sum (A := fun i s => f s i * g s i)
        (A' := fun i => f' i * g x i + f x i * g' i) (fun i _ => (hf i).mul (hg i))
    have e : f' ⬝ᵥ g x + f x ⬝ᵥ g' = ∑ i, (f' i * g x i + f x i * g' i) := by
      simp only [dotProduct, Finset.sum_add_distrib]
    rw [e]
    exact h
  have L2 : ∀ (f : ℝ → Fin n → ℝ) (f' : Fin n → ℝ) (x : ℝ),
      (∀ i, HasDerivWithinAt (fun s => f s i) (f' i) I x) →
      ∀ i, HasDerivWithinAt (fun s => (A *ᵥ f s) i) ((A *ᵥ f') i) I x := by
    intro f f' x hf i
    have h : HasDerivWithinAt (fun s => ∑ j, A i j * f s j) (∑ j, A i j * f' j) I x :=
      HasDerivWithinAt.fun_sum (A := fun j s => A i j * f s j) (A' := fun j => A i j * f' j)
        (fun j _ => (hf j).const_mul (A i j))
    exact h
  have hskew : ∀ w : Fin n → ℝ, w ⬝ᵥ (A *ᵥ w) = 0 := by
    intro w
    have h1 : w ⬝ᵥ (A *ᵥ w) = (Aᵀ *ᵥ w) ⬝ᵥ w := by
      rw [dotProduct_mulVec, mulVec_transpose]
    rw [_hA, neg_mulVec, neg_dotProduct] at h1
    have h2 := dotProduct_comm w (A *ᵥ w)
    linarith
  have hF : ∀ x ∈ I, HasDerivWithinAt (fun s => OMA.S_arxiv_2504_20515.firstIntegral m A (q s) (p s))
      0 I x := by
    intro x hx
    obtain ⟨L, hL⟩ : ∃ L, L = OMA.S_arxiv_2504_20515.multiplier m A (q x) (p x) := ⟨_, rfl⟩
    have hq' : ∀ i, HasDerivWithinAt (fun s => q s i) ((m⁻¹ • p x) i) I x := by
      intro i
      rw [Pi.smul_apply, smul_eq_mul]
      exact _qdot x hx i
    have hp' : ∀ i, HasDerivWithinAt (fun s => p s i) ((A *ᵥ p x + L • q x) i) I x := by
      intro i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hL]
      exact _pdot x hx i
    have hAq := L2 q _ x hq'
    have hAp := L2 p _ x hp'
    have hlam : HasDerivWithinAt (fun s => OMA.S_arxiv_2504_20515.multiplier m A (q s) (p s))
        ((A *ᵥ p x + L • q x) ⬝ᵥ (A *ᵥ q x) + p x ⬝ᵥ (A *ᵥ (m⁻¹ • p x))
          - m⁻¹ * ((A *ᵥ p x + L • q x) ⬝ᵥ p x + p x ⬝ᵥ (A *ᵥ p x + L • q x))) I x :=
      (L1 p (fun s => A *ᵥ q s) _ _ x hp' hAq).sub ((L1 p p _ _ x hp' hp').const_mul m⁻¹)
    have hN : HasDerivWithinAt (fun s => (A *ᵥ p s) ⬝ᵥ (A *ᵥ p s))
        ((A *ᵥ (A *ᵥ p x + L • q x)) ⬝ᵥ (A *ᵥ p x)
          + (A *ᵥ p x) ⬝ᵥ (A *ᵥ (A *ᵥ p x + L • q x))) I x :=
      L1 (fun s => A *ᵥ p s) (fun s => A *ᵥ p s) _ _ x hAp hAp
    have hsq := hlam.fun_pow 2
    rw [← hL] at hsq
    have hD := hN.sub hsq
    have s1 := hskew (q x)
    have s2 := hskew (p x)
    have s3 : (A *ᵥ p x) ⬝ᵥ p x = 0 := by rw [dotProduct_comm]; exact s2
    have s4 : p x ⬝ᵥ q x = 0 := _hp x hx
    have s5 : q x ⬝ᵥ p x = 0 := by rw [dotProduct_comm]; exact s4
    have s6 := hskew (A *ᵥ p x)
    have s7 : (A *ᵥ (A *ᵥ p x)) ⬝ᵥ (A *ᵥ p x) = 0 := by rw [dotProduct_comm]; exact s6
    have s8 := dotProduct_comm (A *ᵥ q x) (A *ᵥ p x)
    have hzero : (A *ᵥ (A *ᵥ p x + L • q x)) ⬝ᵥ (A *ᵥ p x)
          + (A *ᵥ p x) ⬝ᵥ (A *ᵥ (A *ᵥ p x + L • q x))
        - ((2 : ℕ) : ℝ) * L ^ (2 - 1) * ((A *ᵥ p x + L • q x) ⬝ᵥ (A *ᵥ q x)
          + p x ⬝ᵥ (A *ᵥ (m⁻¹ • p x))
          - m⁻¹ * ((A *ᵥ p x + L • q x) ⬝ᵥ p x + p x ⬝ᵥ (A *ᵥ p x + L • q x))) = 0 := by
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, Nat.cast_ofNat]
      linear_combination s6 + s7 + L * s8 - 2 * L * L * s1 - 2 * L * m⁻¹ * s2
        + 2 * L * m⁻¹ * (s3 + L * s5 + s2 + L * s4)
    exact hD.congr_deriv hzero
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => OMA.S_arxiv_2504_20515.firstIntegral m A (q s) (p s))
    (f' := fun _ => (0 : ℝ)) (C := 0) hF (fun _ _ => by simp) _hI _ht _hu
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.symm
