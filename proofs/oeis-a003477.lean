import OMAStatements.S_oeis_a003477
import Mathlib

/-!
Arie Bos proposed an identity relating OEIS A003477 and A077854. The printed
sum omits the constant coefficient. James from Slash Digital Lab proved the
counterexample at index four in PR #9378, and Ionuț-Raul Bujor shortened the
proof in PR #31120. The contributor physbuzz derived the corrected identity
for this sequence pair in PR #9452.

OpenAI Codex (gpt-6.1-sol) developed the general coefficient theorem below
for follperson. OpenAI Codex (gpt-6.2-astra) reviewed the argument and prepared
the submission. The theorem allows any commutative coefficient ring, common
denominator factor, scalar and monomial degree.
-/

open PowerSeries Finset

/-- Perturbing the second denominator factor by a monomial adds a shifted
prefix sum of the coefficients of the first series. -/
theorem coeff_common_inverse {R : Type*} [CommRing R]
    (common A B : PowerSeries R) (c : R) (r n : ℕ)
    (hA : A * (common * (1 - X - C c * X ^ r)) = 1)
    (hB : B * (common * (1 - X)) = 1) :
    coeff (n + r) A = coeff (n + r) B + c * ∑ i ∈ range (n + 1), coeff i A := by
  have h : (1 - X) * (A - B) = C c * X ^ r * A := by
    linear_combination (B * (1 - X)) * hA - (A * (1 - X - C c * X ^ r)) * hB
  have hs : A - B = C c * (X ^ r * (A * PowerSeries.mk 1)) := by
    calc
      A - B = PowerSeries.mk 1 * ((1 - X) * (A - B)) := by
        rw [← mul_assoc, mk_one_mul_one_sub_eq_one]
        simp
      _ = _ := by rw [h]; ring
  have hc := congrArg (coeff (n + r)) hs
  rw [map_sub, coeff_C_mul, coeff_X_pow_mul, coeff_mul] at hc
  simp only [coeff_mk, Pi.one_apply, mul_one] at hc
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => coeff i A)] at hc
  linear_combination hc

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003477.main) := by
  intro h
  let common : ℤ⟦X⟧ := (1 - C 2 * X) * (1 + X ^ 2)
  let A := invOfUnit (common * (1 - X - C 2 * X ^ 3)) 1
  let B := invOfUnit (common * (1 - X)) 1
  have hc := coeff_common_inverse common A B (2 : ℤ) 3 1
    (by apply invOfUnit_mul; simp [common]) (by apply invOfUnit_mul; simp [common])
  have h0 : coeff 0 A = 1 := by simp [A]
  have h4 := h 4 le_rfl
  simp at h4
  change coeff 4 A = coeff 4 B + 2 * coeff 1 A at h4
  norm_num [sum_range_succ, h0] at hc
  omega
