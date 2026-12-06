import OMAStatements.S_mo_103107
import Mathlib.Tactic

/-!
# Proof of mo-103107

Proves `Tlin T (ad h x) = eps h * Tlin T x` for every right integral `T` of `(kG)*`.
Testing `IsRightIntegral T` against the indicator of `1` shows `T g = 0` for all `g ≠ 1`.
Hence `Tlin T y = y.coeff 1 * T 1`, and expanding `MonoidAlgebra.mul_apply` shows
`(single g 1 * x * single g⁻¹ 1).coeff 1 = x.coeff 1`. Summing over `g` yields the result.
-/

namespace OMA.Proof.mo_103107

open OMA.S_mo_103107

private lemma right_integral_eq_zero {k G : Type} [Field k] [Group G]
    {T : G → k} (hT : IsRightIntegral T) {g : G} (hg : g ≠ 1) : T g = 0 := by
  classical
  have h := hT (fun y => if y = 1 then (1 : k) else 0) g
  simpa [hg] using h.symm

private lemma Tlin_eq_coeff_one {k G : Type} [Field k] [Group G] [Fintype G]
    {T : G → k} (hT : IsRightIntegral T) (y : MonoidAlgebra k G) :
    Tlin T y = y.coeff 1 * T 1 := by
  classical
  unfold Tlin
  refine Finset.sum_eq_single 1 ?_ ?_
  · intro g _ hg
    simp [right_integral_eq_zero hT hg]
  · intro hmem
    exact absurd (Finset.mem_univ 1) hmem

private lemma single_mul_coeff {k G : Type} [Field k] [Group G]
    (g z : G) (x : MonoidAlgebra k G) :
    (MonoidAlgebra.single g (1 : k) * x).coeff z = x.coeff (g⁻¹ * z) := by
  classical
  rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  have hiff : ∀ y : G, (g * y = z) ↔ (y = g⁻¹ * z) := fun y => eq_inv_mul_iff_mul_eq.symm
  simp only [one_mul, hiff, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

private lemma mul_single_coeff {k G : Type} [Field k] [Group G]
    (g z : G) (y : MonoidAlgebra k G) :
    (y * MonoidAlgebra.single g (1 : k)).coeff z = y.coeff (z * g⁻¹) := by
  classical
  rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single]
  have hiff : ∀ a : G, (a * g = z) ↔ (a = z * g⁻¹) := fun a => eq_mul_inv_iff_mul_eq.symm
  have hinner : ∀ (a : G) (r : k),
      ((Finsupp.single g (1 : k)).sum fun m₂ r₂ => if a * m₂ = z then r * r₂ else 0) =
        if a * g = z then r else 0 := fun a r => by
    rw [Finsupp.sum_single_index (by simp), mul_one]
  simp_rw [hinner, hiff, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

private lemma conj_coeff_one {k G : Type} [Field k] [Group G]
    (g : G) (x : MonoidAlgebra k G) :
    (MonoidAlgebra.single g (1 : k) * x * MonoidAlgebra.single g⁻¹ (1 : k)).coeff 1 =
      x.coeff 1 := by
  rw [mul_single_coeff, single_mul_coeff]
  simp

end OMA.Proof.mo_103107

open OMA.Proof.mo_103107 in
theorem OMA.solution : type_of% @OMA.S_mo_103107.main := by
  intro k G _ _ _ T hT h x
  rw [Tlin_eq_coeff_one hT, Tlin_eq_coeff_one hT]
  unfold OMA.S_mo_103107.ad OMA.S_mo_103107.eps
  have hcoeff :
      (∑ g : G, h.coeff g • (MonoidAlgebra.single g (1 : k) * x * MonoidAlgebra.single g⁻¹ (1 : k))).coeff 1 =
      ∑ g : G, h.coeff g * x.coeff 1 := by
    simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, conj_coeff_one]
  rw [hcoeff, ← Finset.sum_mul, mul_assoc]
