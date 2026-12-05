import OMAStatements.S_arxiv_2610_25780
import Mathlib

/-! The conservation identities of Kim, Lee and Son, Proposition 5.2. -/
open Finset Set OMA.S_arxiv_2610_25780
open scoped InnerProductSpace

private theorem cancelPairs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (v : Fin N → Fin N → E) (h : ∀ i j, v i j + v j i = 0) :
    ∑ i, ∑ j, v i j = 0 := by
  have hzero : (2 : ℝ) • (∑ i, ∑ j, v i j) = 0 := calc
    _ = (∑ i, ∑ j, v i j) + ∑ i, ∑ j, v j i := by rw [two_smul, Finset.sum_comm (f := fun i j => v j i)]
    _ = ∑ i, ∑ j, (v i j + v j i) := by simp only [Finset.sum_add_distrib]
    _ = 0 := by simp [h]
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

private theorem conserved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {T : ℝ} (hT : 0 < T) (hf : ∀ u ∈ Icc 0 T, HasDerivWithinAt f 0 (Icc 0 T) u) :
    ∀ t ∈ Icc 0 T, f t = f 0 :=
  constant_of_derivWithin_zero (fun u hu => (hf u hu).differentiableWithinAt)
    (fun u hu => (hf u (mem_Icc_of_Ico hu)).derivWithin
      (uniqueDiffOn_Icc hT u (mem_Icc_of_Ico hu)))

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25780.main := by
  intro d N _ T hT A _ _ even symm radial s _ _ z ode t ht
  have sums (u : ℝ) :
      (∑ i, force A (s u) (z u) i) = 0 ∧
      (∑ i, 2 * ⟪z u i, force A (s u) (z u) i⟫_ℝ) = 0 := by
    let v (i j : Fin N) := A (z u i-z u j) (s u (z u i)-s u (z u j))
    have flip (i j : Fin N) : v j i = -v i j := by
      dsimp [v]
      rw [← neg_sub (z u i) (z u j), even, ← neg_sub (s u (z u i)) (s u (z u j)), map_neg]
    have hm := cancelPairs v (fun i j => by rw [flip i j]; exact add_neg_cancel _)
    have he := cancelPairs (fun i j => ⟪z u i, v i j⟫_ℝ) (fun i j => by
      rw [flip i j, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
      dsimp [v]
      rw [symm, radial, inner_zero_left])
    constructor
    · simpa only [force, ← Finset.smul_sum, v, hm, smul_zero] using
        congrArg (fun w : Velocity d => (-(N : ℝ)⁻¹) • w) hm
    · simp only [force, real_inner_smul_right, inner_sum, ← Finset.mul_sum]
      change 2 * (-(N:ℝ)⁻¹ * ∑ i, ∑ j, ⟪z u i, v i j⟫_ℝ) = 0
      rw [he]; ring
  constructor
  · congr 1
    apply conserved (fun u => ∑ i, z u i) hT _ t ht
    intro u hu
    exact (sums u).1 ▸ HasDerivWithinAt.fun_sum (fun i _ => ode u hu i)
  · congr 1
    apply conserved (fun u => ∑ i, ‖z u i‖ ^ 2) hT _ t ht
    intro u hu
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => (ode u hu i).norm_sq)
    rw [(sums u).2] at h
    exact h
