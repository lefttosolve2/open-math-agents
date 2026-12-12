import OMAStatements.S_mo_275343
import Mathlib

/-!
# Even column sums obstruct unimodularity (MathOverflow 275343)

Reduces `A` modulo `2` to `B : Matrix (Fin n) (Fin n) (ZMod 2)`. Since every column sum
of `A` is even, the all-ones vector `v ≠ 0` lies in `ker Bᵀ`, forcing `B.det = 0` via
`Matrix.exists_mulVec_eq_zero_iff`, hence `2 ∣ A.det` and `A.det ≠ ±1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A hcol
  let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := A.map f
  let v : Fin n → ZMod 2 := fun _ => 1
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, hn⟩
    simp [v] at h0
  have hv_zero : Matrix.mulVec B.transpose v = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, v, mul_one, Pi.zero_apply]
    change (∑ i : Fin n, f (A i j)) = 0
    rw [← map_sum]
    obtain ⟨k, hk⟩ := hcol j
    rw [hk, show k + k = 2 * k by ring, map_mul]
    have h2 : f 2 = 0 := by decide
    rw [h2, zero_mul]
  have hB_det : B.det = 0 := by
    rw [← Matrix.det_transpose]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_zero⟩
  have hdet_mod : (A.det : ZMod 2) = 0 := by
    change f A.det = 0
    rw [RingHom.map_det]
    exact hB_det
  have hdvd : (2 : ℤ) ∣ A.det := (ZMod.intCast_zmod_eq_zero_iff_dvd A.det 2).mp hdet_mod
  obtain ⟨m, hm⟩ := hdvd
  constructor <;> omega
