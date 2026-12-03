import OMAStatements.S_mo_295243
import Mathlib

-- Credit: @Oceanswave

/-!
Proof that a square `n × n` integer matrix (`n > 0`) with all row sums equal to `k` satisfies
`k ∣ det A`, and hence `k ≤ |det A|` whenever `det A ≠ 0` (`mo-295243`).

Let `v` be the all-ones column vector. Then `A *ᵥ v = k • v`, so multiplying on the left by
`A.adjugate` gives `A.det • v = k • (A.adjugate *ᵥ v)`. Evaluating at index `⟨0, hn⟩` yields
`A.det = k * (A.adjugate *ᵥ v) ⟨0, hn⟩`, establishing `(k : ℤ) ∣ A.det`.
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_295243.main := by
  intro n k A hn _ hrow
  let v : Fin n → ℤ := fun _ => 1
  have hv : A *ᵥ v = (k : ℤ) • v := by
    ext i
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [Pi.smul_apply, smul_eq_mul, v, mul_one]
    exact hrow i
  have hadj : A.det • v = (k : ℤ) • (A.adjugate *ᵥ v) := by
    calc
      A.det • v = (A.det • (1 : Matrix (Fin n) (Fin n) ℤ)) *ᵥ v := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (A.adjugate * A) *ᵥ v := by rw [Matrix.adjugate_mul]
      _ = A.adjugate *ᵥ (A *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = A.adjugate *ᵥ ((k : ℤ) • v) := by rw [hv]
      _ = (k : ℤ) • (A.adjugate *ᵥ v) := by rw [Matrix.mulVec_smul]
  have hdvd : (k : ℤ) ∣ A.det := by
    refine ⟨(A.adjugate *ᵥ v) ⟨0, hn⟩, ?_⟩
    have h0 := congrFun hadj ⟨0, hn⟩
    simpa only [Pi.smul_apply, smul_eq_mul, v, mul_one] using h0
  refine ⟨hdvd, fun hdet => ?_⟩
  have hle : k ≤ A.det.natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_le_of_dvd_ne_zero hdvd hdet
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr hle
