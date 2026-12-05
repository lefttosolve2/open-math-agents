import OMAStatements.S_mo_309609
import Mathlib

namespace OMA.P_mo_309609

open OMA.S_mo_309609 PowerSeries

private noncomputable def sqrtCoeffs {k : Type} [Field k] (w : PowerSeries k) : ℕ → k
  | 0 => 1
  | n + 1 =>
    (2 : k)⁻¹ * (coeff (n + 1) w -
      ∑ i ∈ (Finset.Icc 1 n).attach,
        sqrtCoeffs w i.1 * sqrtCoeffs w (n + 1 - i.1))
termination_by n => n
decreasing_by
  all_goals
    have hmem := Finset.mem_Icc.mp i.2
    omega

private lemma sqrtCoeffs_succ {k : Type} [Field k] (w : PowerSeries k) (n : ℕ) :
    sqrtCoeffs w (n + 1) =
      (2 : k)⁻¹ * (coeff (n + 1) w -
        ∑ i ∈ Finset.Icc 1 n, sqrtCoeffs w i * sqrtCoeffs w (n + 1 - i)) := by
  rw [sqrtCoeffs]
  congr 2
  exact Finset.sum_attach (Finset.Icc 1 n) (fun i => sqrtCoeffs w i * sqrtCoeffs w (n + 1 - i))

theorem solution : type_of% @OMA.S_mo_309609.main := by
  intro k _ h2 u hu0
  let c : k := constantCoeff u
  let w : PowerSeries k := C c⁻¹ * u
  have hw0 : constantCoeff w = 1 := by
    simp [w, c, inv_mul_cancel₀ hu0]
  let v : PowerSeries k := PowerSeries.mk (sqrtCoeffs w)
  have hv0 : constantCoeff v = 1 := by
    simp [v, sqrtCoeffs]
  refine ⟨v, hv0, ?_⟩
  have hsq : v ^ 2 = w := by
    ext n
    rw [sq, coeff_mul]
    rcases n with _ | n
    · simp [v, sqrtCoeffs, hw0]
    · have hsplit : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), coeff p.1 v * coeff p.2 v) =
          coeff 0 v * coeff (n + 1) v + coeff (n + 1) v * coeff 0 v +
            ∑ i ∈ Finset.Icc 1 n, coeff i v * coeff (n + 1 - i) v := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i v * coeff j v) (n + 1)]
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hIcc : ∑ i ∈ Finset.range n, coeff (i + 1) v * coeff (n + 1 - (i + 1)) v =
            ∑ i ∈ Finset.Icc 1 n, coeff i v * coeff (n + 1 - i) v := by
          refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_range] at hi
            rw [Finset.mem_Icc]
            omega
          · intro i₁ _ i₂ _ h; omega
          · intro j hj
            rw [Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro i _; rfl
        rw [hIcc, Nat.sub_zero, Nat.sub_self]
        ring
      rw [hsplit]
      have hc : ∀ m, coeff m v = sqrtCoeffs w m := fun m => coeff_mk m _
      simp only [hc, sqrtCoeffs_succ]
      have h0 : sqrtCoeffs w 0 = 1 := by rw [sqrtCoeffs]
      rw [h0]
      have hsub : 1 * ((2 : k)⁻¹ * (coeff (n + 1) w -
          ∑ i ∈ Finset.Icc 1 n, sqrtCoeffs w i * sqrtCoeffs w (n + 1 - i))) +
          ((2 : k)⁻¹ * (coeff (n + 1) w -
          ∑ i ∈ Finset.Icc 1 n, sqrtCoeffs w i * sqrtCoeffs w (n + 1 - i))) * 1 +
          ∑ i ∈ Finset.Icc 1 n, sqrtCoeffs w i * sqrtCoeffs w (n + 1 - i) =
          coeff (n + 1) w := by
        field_simp [h2]
        ring
      exact hsub
  rw [hsq]
  dsimp only [w]
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hu0, map_one, one_mul]

end OMA.P_mo_309609

theorem OMA.solution : type_of% @OMA.S_mo_309609.main :=
  OMA.P_mo_309609.solution
