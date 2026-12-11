import OMAStatements.S_mse_795273
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_795273.main := by
  intro p a b m k _ hb hab
  have hx : a * (m * ∑ i ∈ Finset.range k, b ^ i) ≡ 1 [ZMOD (p : ℤ) ^ k] := by
    have e : a * (m * ∑ i ∈ Finset.range k, b ^ i) = 1 - b ^ k := by
      rw [← mul_assoc, show a * m = 1 - b by linarith, mul_neg_geom_sum]
    rw [e]
    apply Int.modEq_iff_dvd.mpr
    rw [show (1 : ℤ) - (1 - b ^ k) = b ^ k by ring]
    exact pow_dvd_pow_of_dvd hb k
  refine ⟨hx, fun y hy => ?_⟩
  calc y = 1 * y := by ring
    _ ≡ (a * (m * ∑ i ∈ Finset.range k, b ^ i)) * y [ZMOD (p : ℤ) ^ k] := hx.symm.mul_right y
    _ = (m * ∑ i ∈ Finset.range k, b ^ i) * (a * y) := by ring
    _ ≡ (m * ∑ i ∈ Finset.range k, b ^ i) * 1 [ZMOD (p : ℤ) ^ k] := hy.mul_left _
    _ = m * ∑ i ∈ Finset.range k, b ^ i := by ring
