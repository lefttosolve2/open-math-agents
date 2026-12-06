import OMAStatements.S_mo_36409
import Mathlib

/-!
# Proof of mo-36409: Finite matrix representation and error bounds for bounded operators

Verifies the Gram normal equations `G * C = J` for orthogonal compression `C`, the exact
trial-space leakage norm `‖(A - P ∘ A) ∘ P‖`, the triangle-inequality error bound
`‖A x - P (A (P x))‖ ≤ ‖A‖ * ‖x - P x‖ + ‖(A - P ∘ A) ∘ P‖ * ‖x‖`, and the global
operator-norm bound `‖A - P ∘ A ∘ P‖`.
-/

namespace OMA.P_mo_36409

open OMA.S_mo_36409

private lemma norm_starProjection_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ H) [CompleteSpace V] (x : H) :
    ‖V.starProjection x‖ ≤ ‖x‖ := by
  have horth : inner ℝ (V.starProjection x) (x - V.starProjection x) = 0 :=
    V.inner_right_of_mem_orthogonal (V.starProjection_apply_mem x) (V.sub_starProjection_mem_orthogonal x)
  have hsq : ‖V.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hsum : V.starProjection x + (x - V.starProjection x) = x := by abel
    have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [hsum] at hnorm
    linarith [sq_nonneg ‖x - V.starProjection x‖]
  nlinarith [norm_nonneg (V.starProjection x), norm_nonneg x]

theorem proof_main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (A : H →L[ℝ] H),
    let P := V.starProjection
    let G : Matrix (Fin n) (Fin n) ℝ := fun i j => inner ℝ (b i : H) (b j : H)
    let J : Matrix (Fin n) (Fin n) ℝ := fun i j => inner ℝ (b i : H) (A (b j))
    let C : Matrix (Fin n) (Fin n) ℝ := fun i j => b.repr (V.orthogonalProjectionOnto (A (b j))) i
    G * C = J ∧
    (∀ ε : ℝ, 0 ≤ ε → (‖(A - P.comp A).comp P‖ ≤ ε ↔ ∀ x ∈ V, ‖A x - P (A x)‖ ≤ ε * ‖x‖)) ∧
    (∀ x : H, ‖A x - P (A (P x))‖ ≤ ‖A‖ * ‖x - P x‖ + ‖(A - P.comp A).comp P‖ * ‖x‖) ∧
    (∀ ε : ℝ, 0 ≤ ε → (‖A - (P.comp A).comp P‖ ≤ ε ↔ ∀ x : H, ‖A x - P (A (P x))‖ ≤ ε * ‖x‖)) := by
  intro H _ _ V _ n b A
  dsimp only
  set P := V.starProjection
  set G : Matrix (Fin n) (Fin n) ℝ := fun i j => inner ℝ (b i : H) (b j : H)
  set J : Matrix (Fin n) (Fin n) ℝ := fun i j => inner ℝ (b i : H) (A (b j))
  set C : Matrix (Fin n) (Fin n) ℝ := fun i j => b.repr (V.orthogonalProjectionOnto (A (b j))) i
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    simp only [G, C, J]
    have hsum :
        (∑ k : Fin n, inner ℝ (b i : H) (b k : H) *
          b.repr (V.orthogonalProjectionOnto (A (b j))) k) =
        inner ℝ (b i : H)
          (∑ k : Fin n, b.repr (V.orthogonalProjectionOnto (A (b j))) k • (b k : H)) := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right, mul_comm]
    rw [hsum]
    have hcoe :
        (∑ k : Fin n, b.repr (V.orthogonalProjectionOnto (A (b j))) k • (b k : H)) =
        (V.orthogonalProjectionOnto (A (b j)) : H) := by
      have hrep := congrArg (fun v : V => (v : H)) (b.sum_repr (V.orthogonalProjectionOnto (A (b j))))
      simpa only [Submodule.coe_sum, SetLike.val_smul] using hrep
    have hstar : (V.orthogonalProjectionOnto (A (b j)) : H) = V.starProjection (A (b j)) := by simp
    have horth : inner ℝ (b i : H) (A (b j) - V.starProjection (A (b j))) = 0 :=
      V.inner_right_of_mem_orthogonal (b i).2 (V.sub_starProjection_mem_orthogonal (A (b j)))
    rw [inner_sub_right, sub_eq_zero] at horth
    rw [hcoe, hstar, horth]
  · intro ε hε
    constructor
    · intro hle x hx
      have hPx : P x = x := Submodule.starProjection_eq_self_iff.mpr hx
      have hsub : A x - P (A x) = ((A - P.comp A).comp P) x := by
        simp [ContinuousLinearMap.comp_apply, hPx]
      rw [hsub]
      exact (((A - P.comp A).comp P).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hle (norm_nonneg x))
    · intro hbound
      refine ContinuousLinearMap.opNorm_le_bound _ hε fun x => ?_
      have hmem : P x ∈ V := V.starProjection_apply_mem x
      have h1 : ‖A (P x) - P (A (P x))‖ ≤ ε * ‖P x‖ := hbound (P x) hmem
      have h2 : ε * ‖P x‖ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_left (norm_starProjection_le V x) hε
      have hsub : ((A - P.comp A).comp P) x = A (P x) - P (A (P x)) := by
        simp [ContinuousLinearMap.comp_apply]
      rw [hsub]
      exact h1.trans h2
  · intro x
    have hsplit : A x - P (A (P x)) = A (x - P x) + ((A - P.comp A).comp P) x := by
      simp [map_sub, ContinuousLinearMap.comp_apply]
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) (((A - P.comp A).comp P).le_opNorm x))
  · intro ε hε
    have hfun : ∀ x : H, (A - (P.comp A).comp P) x = A x - P (A (P x)) := by
      intro x
      simp [ContinuousLinearMap.comp_apply]
    simp_rw [← hfun]
    exact ContinuousLinearMap.opNorm_le_iff hε

end OMA.P_mo_36409

theorem OMA.solution : type_of% @OMA.S_mo_36409.main := OMA.P_mo_36409.proof_main
