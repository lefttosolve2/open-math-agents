import OMAStatements.S_mo_91925
import Mathlib

/-!
Part 1 is cyclicity of the trace together with B * H = H * B.
Part 2 is an index computation: the entries of (A ⊗ 1) * last R are sums over the middle index,
and after expanding the trace the hypothesis on h and R collapses the sum over that index,
leaving τ times the diagonal entries of H * A.
-/

open Matrix Kronecker in
theorem OMA.solution : type_of% @OMA.S_mo_91925.main := by
  intro K P I _ _ _ _ _ h R τ hh H A B hBH
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hBH, Matrix.mul_assoc]
  obtain ⟨N, hNdef⟩ : ∃ N : Matrix ((P × I) × I) ((P × I) × I) K,
      N = (A ⊗ₖ (1 : Matrix I I K)) * OMA.S_mo_91925.last R := ⟨_, rfl⟩
  rw [← hNdef]
  have hN : ∀ q j b p i a, N ((q, j), b) ((p, i), a) = ∑ l, A (q, j) (p, l) * R (l, b) (i, a) := by
    intro q j b p i a
    rw [hNdef, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single b]
      · simp [OMA.S_mo_91925.last]
      · intro c _ hc
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hc), mul_zero, zero_mul]
      · intro hb
        exact absurd (Finset.mem_univ b) hb
    · intro r _ hr
      simp [OMA.S_mo_91925.last, hr]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  have hG : ∀ q j p i, ∑ a, ∑ b, h a b * ∑ l, A (q, j) (p, l) * R (l, b) (i, a)
      = A (q, j) (p, i) * τ := by
    intro q j p i
    have hsw : ∑ a, ∑ b, h a b * ∑ l, A (q, j) (p, l) * R (l, b) (i, a)
        = ∑ l, A (q, j) (p, l) * ∑ a, ∑ b, h a b * R (l, b) (i, a) := by
      simp only [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hsw]
    simp only [hh, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc ((H ⊗ₖ h) * N).trace
      = ∑ p, ∑ i, ∑ q, ∑ j, H (p, i) (q, j) * (A (q, j) (p, i) * τ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          Matrix.kroneckerMap_apply, hN]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hG q j p i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = τ * (H * A).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => ?_
        ring
