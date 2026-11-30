import OMAStatements.S_mo_403787
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic.LinearCombination

-- Problem: polynomial maps from affine space to SO(2) (MathOverflow 403787)
-- Upstream: statements/mo-403787.lean (declaration OMA.S_mo_403787.main)
-- (p + i q)(p - i q) = 1, units of a polynomial ring over a field are constants;
-- the real case maps to the complex case.

namespace OMA.P403787

open MvPolynomial

theorem const_of {σ K : Type} [Field K] (i : K) (hi : i * i = -1) (h2ne : (2 : K) ≠ 0)
    (p q : MvPolynomial σ K) (h : p ^ 2 + q ^ 2 = 1) :
    (∃ r, p = C r) ∧ ∃ s, q = C s := by
  have hci : C i * C i = (-1 : MvPolynomial σ K) := by rw [← map_mul, hi, map_neg, map_one]
  have h2 : C (2⁻¹ : K) * 2 = (1 : MvPolynomial σ K) := by
    rw [show (2 : MvPolynomial σ K) = C 2 from (map_ofNat C 2).symm, ← map_mul,
      inv_mul_cancel₀ h2ne, map_one]
  have huw : (p + C i * q) * (p - C i * q) = 1 := by
    linear_combination h - q ^ 2 * hci
  have hu : IsUnit (p + C i * q) := IsUnit.of_mul_eq_one _ huw
  have hw : IsUnit (p - C i * q) := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact huw)
  obtain ⟨a, -, ha⟩ := (isUnit_iff_eq_C_of_isReduced).1 hu
  obtain ⟨b, -, hb⟩ := (isUnit_iff_eq_C_of_isReduced).1 hw
  have e1 : p = C (2⁻¹ : K) * ((p + C i * q) + (p - C i * q)) := by
    linear_combination (-p) * h2
  have e2 : q = (-(C (2⁻¹ : K) * C i)) * ((p + C i * q) - (p - C i * q)) := by
    linear_combination (2 * C (2⁻¹ : K) * q) * hci - q * h2
  refine ⟨⟨2⁻¹ * (a + b), ?_⟩, ⟨-(2⁻¹ * i) * (a - b), ?_⟩⟩
  · rw [e1, ha, hb, map_mul, map_add]
  · rw [e2, ha, hb, map_mul, map_neg, map_mul, map_sub]

theorem complex_case (n : ℕ) (p q : MvPolynomial (Fin n) ℂ) (h : p ^ 2 + q ^ 2 = 1) :
    p = C (p.coeff 0) ∧ q = C (q.coeff 0) := by
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ :=
    const_of Complex.I (by simp) (by norm_num) p q h
  subst hr; subst hs
  simp

theorem real_case (n : ℕ) (p q : MvPolynomial (Fin n) ℝ) (h : p ^ 2 + q ^ 2 = 1) :
    p = C (p.coeff 0) ∧ q = C (q.coeff 0) := by
  let φ := MvPolynomial.map (σ := Fin n) (algebraMap ℝ ℂ)
  have hφ : φ p ^ 2 + φ q ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, h, map_one]
  obtain ⟨hp, hq⟩ := complex_case n (φ p) (φ q) hφ
  have key : ∀ f : MvPolynomial (Fin n) ℝ, φ f = C ((φ f).coeff 0) → f = C (f.coeff 0) := by
    intro f hf
    ext m
    rw [coeff_C]
    split_ifs with hm
    · rw [hm]
    · have := congrArg (coeff m) hf
      rw [coeff_C, if_neg hm] at this
      simp only [φ, coeff_map] at this
      exact (Complex.ofReal_eq_zero).1 this
  exact ⟨key p hp, key q hq⟩

end OMA.P403787

open OMA.P403787 in
theorem OMA.solution : type_of% @OMA.S_mo_403787.main := ⟨complex_case, real_case⟩
