import OMAStatements.S_mo_332864
import Mathlib

namespace OMA.S_mo_332864.Aux

open Polynomial

lemma key (m p : ℕ) :
    (Polynomial.bernoulli (p + 1)).eval ((m + 1 : ℕ) : ℚ) - bernoulli' (p + 1) =
      ((p : ℚ) + 1) * ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℚ) ^ p := by
  have h := Polynomial.sum_range_pow_eq_bernoulli_sub (m + 1) p
  rw [Finset.sum_range_succ'] at h
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel] at h ⊢
  have e : ∀ k : ℕ, ((1 + k : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) := fun k => by
    rw [Nat.add_comm]
  simp only [e]
  rcases p with _ | p
  · simp only [pow_zero, Nat.cast_zero, zero_add, Nat.succ_eq_add_one, one_mul] at h ⊢
    rw [bernoulli'_one]
    rw [_root_.bernoulli_one] at h
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h ⊢
    linarith
  · have hne : p + 1 + 1 ≠ 1 := by omega
    rw [← bernoulli_eq_bernoulli'_of_ne_one hne]
    simp only [Nat.succ_eq_add_one, Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, not_false_eq_true, zero_pow, add_zero] at h
    push_cast at h ⊢
    linarith

end OMA.S_mo_332864.Aux

theorem OMA.solution : type_of% @OMA.S_mo_332864.main := by
  intro p q hq
  set r : Polynomial ℝ :=
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (p + 1)) -
      Polynomial.C ((bernoulli' (p + 1) : ℚ) : ℝ)) * Polynomial.C (1 / ((p : ℝ) + 1)) with hr
  have hp : ((p : ℝ) + 1) ≠ 0 := by positivity
  have hval : ∀ m : ℕ, r.eval ((m + 1 : ℕ) : ℝ) = q.eval ((m + 1 : ℕ) : ℝ) := by
    intro m
    rw [hq (m + 1) (by omega), hr]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_natCast_map]
    have h := OMA.S_mo_332864.Aux.key m p
    rw [eq_ratCast, ← Rat.cast_sub, h]
    push_cast
    field_simp
  have hqr : q = r := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono (s := Set.range (fun m : ℕ => ((m + 1 : ℕ) : ℝ)))
    · rintro _ ⟨m, rfl⟩
      exact (hval m).symm
    · apply Set.infinite_range_of_injective
      intro a b hab
      simp only [Nat.cast_inj] at hab
      omega
  rw [hqr]
  have hev : ∀ x : ℝ, r.eval x =
      (bernoulliFun (p + 1) x - ((bernoulli' (p + 1) : ℚ) : ℝ)) * (1 / ((p : ℝ) + 1)) := by
    intro x
    rw [hr, bernoulliFun]
    simp
  simp_rw [hev]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
    (intervalIntegrable_bernoulliFun _ _ _) intervalIntegrable_const,
    integral_bernoulliFun_eq_zero (by omega)]
  simp
  field_simp
