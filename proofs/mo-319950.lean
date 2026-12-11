import OMAStatements.S_mo_319950
import Mathlib

/-!
Pure reindexing: substitute `y = x⁻¹ * t` on the left, using that the norm and `ν` are
multiplicative. On the right, unfold `j`, swap the two sums, and note that for fixed `t`
only `u = (N x)⁻¹ * N t` contributes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_319950.main := by
  intro K L _ _ _ _ _ _ _ _ ψ ν f x
  have key : ∀ t : Lˣ, ∑ u : Kˣ, (if Units.map (Algebra.norm K) t =
      Units.map (Algebra.norm K) x * u then ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) else 0) *
      f u = ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) *
      f ((Units.map (Algebra.norm K) x)⁻¹ * Units.map (Algebra.norm K) t) := by
    intro t
    rw [Finset.sum_eq_single ((Units.map (Algebra.norm K) x)⁻¹ * Units.map (Algebra.norm K) t)]
    · rw [if_pos (mul_inv_cancel_left _ _).symm]
    · intro b _ hb
      rw [if_neg, zero_mul]
      intro h
      apply hb
      rw [h, inv_mul_cancel_left]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have lhs : ∑ y : Lˣ, ψ (Algebra.trace K L ((x : L) * y)) * (ν y : ℂ) *
      f (Units.map (Algebra.norm K) y) = ∑ t : Lˣ, (ν x : ℂ)⁻¹ *
      (ψ (Algebra.trace K L (t : L)) * (ν t : ℂ) *
      f ((Units.map (Algebra.norm K) x)⁻¹ * Units.map (Algebra.norm K) t)) := by
    refine Eq.symm (Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun t => ?_)
    simp only [Equiv.coe_mulLeft, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      mul_inv_cancel_left₀ x.ne_zero]
    ring
  rw [lhs]
  simp_rw [← key]
  unfold OMA.S_mo_319950.j
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
  ring
