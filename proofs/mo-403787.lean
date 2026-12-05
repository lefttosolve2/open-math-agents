import OMAStatements.S_mo_403787
import Mathlib
open OMA.S_mo_403787
namespace OMAAux_S_mo_403787

theorem main_aux :
    (∀ (n : ℕ) (p q : MvPolynomial (Fin n) ℂ), p ^ 2 + q ^ 2 = 1 →
        p = MvPolynomial.C (p.coeff 0) ∧ q = MvPolynomial.C (q.coeff 0)) ∧
      (∀ (n : ℕ) (p q : MvPolynomial (Fin n) ℝ), p ^ 2 + q ^ 2 = 1 →
        p = MvPolynomial.C (p.coeff 0) ∧ q = MvPolynomial.C (q.coeff 0))  := by
  have cx : ∀ (n : ℕ) (p q : MvPolynomial (Fin n) ℂ), p ^ 2 + q ^ 2 = 1 →
      p = MvPolynomial.C (p.coeff 0) ∧ q = MvPolynomial.C (q.coeff 0) := by
    intro n p q h
    set i : MvPolynomial (Fin n) ℂ := MvPolynomial.C Complex.I with hi
    have i2 : i ^ 2 = -1 := by rw [hi, ← map_pow, Complex.I_sq, map_neg, map_one]
    have prod : (p + i * q) * (p - i * q) = 1 := by linear_combination h - q ^ 2 * i2
    have const : ∀ u : MvPolynomial (Fin n) ℂ, IsUnit u → u = MvPolynomial.C (u.coeff 0) := fun u hu =>
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have a := const _ (IsUnit.of_mul_eq_one _ prod)
    have b := const _ (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact prod : (p - i * q) * (p + i * q) = 1))
    set α := (p + i * q).coeff 0 with hα
    set β := (p - i * q).coeff 0 with hβ
    have half : (MvPolynomial.C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) * 2 = 1 := by
      rw [show (2 : MvPolynomial (Fin n) ℂ) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm, ← map_mul]
      norm_num
    have pc : p = MvPolynomial.C (1 / 2 * (α + β)) := by
      rw [map_mul, map_add, ← a, ← b]
      linear_combination -p * half
    have qc : q = MvPolynomial.C (1 / 2 * (-Complex.I) * (α - β)) := by
      rw [map_mul, map_mul, map_sub, map_neg, ← a, ← b, ← hi]
      linear_combination -q * half + MvPolynomial.C (1 / 2 : ℂ) * 2 * q * i2
    have fin : ∀ (r : MvPolynomial (Fin n) ℂ) (z : ℂ), r = MvPolynomial.C z → r = MvPolynomial.C (r.coeff 0) := by
      intro r z h
      rw [h, MvPolynomial.coeff_zero_C]
    exact ⟨fin p _ pc, fin q _ qc⟩
  refine ⟨cx, fun n p q h => ?_⟩
  let f : ℝ →+* ℂ := Complex.ofRealHom
  have h' : (MvPolynomial.map f p) ^ 2 + (MvPolynomial.map f q) ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, h, map_one]
  have inj : Function.Injective (MvPolynomial.map f : MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℂ) :=
    MvPolynomial.map_injective f f.injective
  obtain ⟨a, b⟩ := cx n _ _ h'
  constructor
  · apply inj
    rw [MvPolynomial.map_C, ← MvPolynomial.coeff_map]
    exact a
  · apply inj
    rw [MvPolynomial.map_C, ← MvPolynomial.coeff_map]
    exact b
end OMAAux_S_mo_403787

theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by exact @OMAAux_S_mo_403787.main_aux
