import OMAStatements.S_oeis_a192382
import Mathlib

def OMA.u : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (0, 0, 1, 0)
  | n+1 => ((u n).2.2.1, (u n).2.2.2, 4*(u n).2.2.2, 2*((u n).2.2.2 + (u n).2.2.1))

open Polynomial OMA OMA.S_oeis_a192382 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192382.main := by
  have m : (X^2 - X - 2 : ℤ[X]).Monic := by monicity!
  have A (n : ℕ) : a n = (u n).2.1 := by
    have ⟨s, t, hs, ht⟩ : ∃ s t, p n = (X^2-X-2)*s + (C (u n).1 + C (u n).2.1 * X) ∧
        p (n+1) = (X^2-X-2)*t + (C (u n).2.2.1 + C (u n).2.2.2 * X) := by
      induction n with
      | zero => exact ⟨0, 0, by simp [p, u], by simp [p, u]⟩
      | succ n ih =>
        obtain ⟨s, t, hs, ht⟩ := ih
        exact ⟨t, 2*X*t + C (2*(u n).2.2.2) - p n, ht, by simp [p, u, hs, ht]; ring⟩
    rw [a, reduce, hs, add_modByMonic, self_mul_modByMonic m, (modByMonic_eq_self_iff m).2
      ((show degree _ ≤ 1 by compute_degree).trans_lt (by
        rw [show (X^2-X-2 : ℤ[X]).degree = 2 by compute_degree!]
        norm_num))]
    simp [-eq_intCast, coeff_C]
  have K (j : ℕ) : ((u (j+1)).2.1 : ℚ) = (-((-1)^j*2^j) + 2^j*2^j)/3 ∧
      ((u (j+1)).2.2.1 : ℚ) = (-(4*((-1)^j*2^j)) + 4*(2^j*2^j))/3 ∧
      ((u (j+1)).2.2.2 : ℚ) = (2*((-1)^j*2^j) + 4*(2^j*2^j))/3 := by
    induction j with
    | zero => norm_num [u]
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      simp only [u, pow_succ] at *
      push_cast at *
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  have z (j : ℕ) : (2:ℚ)^((j:ℤ)-1) = 2^j/2 := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one]
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [A, (K j).1, show (((j+1:ℕ):ℤ)-2) = (j:ℤ)-1 by push_cast; ring, z, pow_succ, pow_succ]
    ring
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [A, (K j).1, Nat.add_sub_cancel, A003683, z]
    ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [A, u]
    ring
  · rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    ext (_ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, add_mul, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_X, PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _), A, u]
      <;> ring
