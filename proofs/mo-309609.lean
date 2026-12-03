import OMAStatements.S_mo_309609
import Mathlib

open scoped BigOperators

namespace OMA.S_mo_309609

private def sqrtCoeff {k : Type} [Field k] (w : PowerSeries k) : ℕ → k
  | 0 => 1
  | n + 1 =>
      (2 : k)⁻¹ * (PowerSeries.coeff (n + 1) w -
        ∑ i ∈ Finset.Ioo 0 (n + 1),
          sqrtCoeff w i * sqrtCoeff w (n + 1 - i))

private lemma sqrtCoeff_zero {k : Type} [Field k] (w : PowerSeries k) :
    sqrtCoeff w 0 = 1 := by
  rw [sqrtCoeff]

private lemma sqrtCoeff_succ {k : Type} [Field k] (w : PowerSeries k) (n : ℕ) :
    sqrtCoeff w (n + 1) =
      (2 : k)⁻¹ * (PowerSeries.coeff (n + 1) w -
        ∑ i ∈ Finset.Ioo 0 (n + 1),
          sqrtCoeff w i * sqrtCoeff w (n + 1 - i)) := by
  rw [sqrtCoeff]

private lemma sum_antidiagonal_eq_endpoints_add_Ioo {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal (n + 1), f p.1 p.2 =
      f 0 (n + 1) + f (n + 1) 0 + ∑ i ∈ Finset.Ioo 0 (n + 1), f i (n + 1 - i) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i j) (n + 1)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero]
  have hIoo : ∑ i ∈ Finset.range n, f (i + 1) (n + 1 - (i + 1)) =
      ∑ i ∈ Finset.Ioo 0 (n + 1), f i (n + 1 - i) := by
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ioo]
      have := Finset.mem_range.1 hi
      omega
    · intro i₁ _ i₂ _ h
      omega
    · intro j hj
      rw [Finset.mem_Ioo] at hj
      refine ⟨j - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro _ _
      rfl
  rw [hIoo]
  abel

private theorem w_main :
    ∀ (k : Type) [Field k], (2 : k) ≠ 0 → ∀ u : PowerSeries k,
      PowerSeries.constantCoeff u ≠ 0 →
        ∃ v : PowerSeries k, PowerSeries.constantCoeff v = 1 ∧
          u = PowerSeries.C (PowerSeries.constantCoeff u) * v ^ 2 := by
  intro k _ h2 u hu0
  let w : PowerSeries k := PowerSeries.C (PowerSeries.constantCoeff u)⁻¹ * u
  have hw0 : PowerSeries.constantCoeff w = 1 := by
    simp [w, inv_mul_cancel₀ hu0]
  let v : PowerSeries k := PowerSeries.mk (sqrtCoeff w)
  have hv0 : PowerSeries.constantCoeff v = 1 := by
    simp [v, sqrtCoeff_zero]
  have hv2 : v ^ 2 = w := by
    ext n
    rw [sq, PowerSeries.coeff_mul]
    cases n with
    | zero =>
      simp [v, sqrtCoeff_zero, hw0]
    | succ n =>
      rw [sum_antidiagonal_eq_endpoints_add_Ioo]
      simp only [v, PowerSeries.coeff_mk, sqrtCoeff_zero, one_mul, mul_one]
      rw [sqrtCoeff_succ]
      have hmul : (2 : k) * ((2 : k)⁻¹ * (PowerSeries.coeff (n + 1) w -
          ∑ i ∈ Finset.Ioo 0 (n + 1), sqrtCoeff w i * sqrtCoeff w (n + 1 - i))) =
          PowerSeries.coeff (n + 1) w -
          ∑ i ∈ Finset.Ioo 0 (n + 1), sqrtCoeff w i * sqrtCoeff w (n + 1 - i) := by
        rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
      have h2x : ∀ x : k, x + x = (2 : k) * x := fun x => by ring
      rw [h2x, hmul, sub_add_cancel]
  refine ⟨v, hv0, ?_⟩
  rw [hv2]
  simp only [w, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu0, map_one, one_mul]

end OMA.S_mo_309609

theorem OMA.solution : type_of% @OMA.S_mo_309609.main := OMA.S_mo_309609.w_main
