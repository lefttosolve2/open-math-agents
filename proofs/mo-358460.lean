import OMAStatements.S_mo_358460
import Mathlib

/-!
The Laplacian is `(∑ g, w g) * f x - conv w f x`, the Fourier transform is linear in the function,
and the Fourier transform of a convolution is the product of the transforms (reindex the inner sum
by `x = g * y` and use that `ρ` is multiplicative).
-/

theorem OMA.solution : type_of% @OMA.S_mo_358460.main := by
  intro G _ _ n _ _ ρ w f
  have hρ : ∀ g y : G, ((ρ g : Matrix n n ℂ) * (ρ y : Matrix n n ℂ)) = (ρ (g * y) : Matrix n n ℂ) := by
    intro g y
    rw [map_mul, Units.val_mul]
  have hconv : OMA.S_mo_358460.fourier w ρ * OMA.S_mo_358460.fourier f ρ
      = ∑ x, (∑ g, w g * f (g⁻¹ * x)) • (ρ x : Matrix n n ℂ) := by
    unfold OMA.S_mo_358460.fourier
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun y => ?_
    rw [smul_mul_smul_comm, hρ]
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left]
  rw [sub_mul, smul_mul_assoc, one_mul, hconv]
  simp only [OMA.S_mo_358460.fourier, OMA.S_mo_358460.laplacian]
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul, ← sub_smul]
  congr 1
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_mul]
