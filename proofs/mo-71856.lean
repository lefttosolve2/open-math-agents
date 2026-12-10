import OMAStatements.S_mo_71856
import Mathlib

open Finset Filter Topology

theorem OMA.mo71856.bernoulli'_five : bernoulli' 5 = 0 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, Nat.choose]

theorem OMA.mo71856.bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, sum_range_zero, Nat.choose, OMA.mo71856.bernoulli'_five]

theorem OMA.mo71856.zeta_six : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  have hb : bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), OMA.mo71856.bernoulli'_six]
  norm_num [hb, Nat.factorial] at h
  rw [h]; ring

theorem OMA.mo71856.cpow_neg_nat (n : ℕ) (k : ℕ) :
    (n : ℂ) ^ (-(k : ℂ)) = ((n : ℂ) ^ k)⁻¹ := by
  rw [Complex.cpow_neg, Complex.cpow_natCast]

theorem OMA.mo71856.factor (n : ℕ) (hn : 2 ≤ n) :
    (1 - ((n : ℂ) ^ 2)⁻¹)⁻¹ * (1 - ((n : ℂ) ^ 3)⁻¹)⁻¹ * (1 - ((n : ℂ) ^ 6)⁻¹) =
      1 - 1 / ((n : ℂ) - (n : ℂ) ^ 2) := by
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h1 : (n : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (show n ≠ 1 by omega)
  have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  have h3 : (n : ℂ) ^ 2 + (n : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show n ^ 2 + n + 1 ≠ 0 by omega)
  have e2 : 1 - ((n : ℂ) ^ 2)⁻¹ = ((n : ℂ) - 1) * ((n : ℂ) + 1) / (n : ℂ) ^ 2 := by
    field_simp; ring
  have e3 : 1 - ((n : ℂ) ^ 3)⁻¹ = ((n : ℂ) - 1) * ((n : ℂ) ^ 2 + (n : ℂ) + 1) / (n : ℂ) ^ 3 := by
    field_simp; ring
  have e6 : 1 - ((n : ℂ) ^ 6)⁻¹ = ((n : ℂ) ^ 3 - 1) * ((n : ℂ) ^ 3 + 1) / (n : ℂ) ^ 6 := by
    field_simp; ring
  have h3' : 1 + (n : ℂ) + (n : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show 1 + n + n ^ 2 ≠ 0 by omega)
  have e1 : (n : ℂ) - (n : ℂ) ^ 2 = -((n : ℂ) * ((n : ℂ) - 1)) := by ring
  have hE : (n : ℂ) * ((n : ℂ) - 1) ≠ 0 := mul_ne_zero h0 h1
  have hD : (n : ℂ) ^ 2 * (n : ℂ) ^ 3 * (n : ℂ) ^ 6 ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0)) (pow_ne_zero _ h0)
  have hA : ((n : ℂ) - 1) * ((n : ℂ) + 1) * (((n : ℂ) - 1) * ((n : ℂ) ^ 2 + (n : ℂ) + 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h1 h3)
  have L : (1 - ((n : ℂ) ^ 2)⁻¹)⁻¹ * (1 - ((n : ℂ) ^ 3)⁻¹)⁻¹ * (1 - ((n : ℂ) ^ 6)⁻¹) =
      ((n : ℂ) ^ 2 - (n : ℂ) + 1) / ((n : ℂ) * ((n : ℂ) - 1)) := by
    rw [e2, e3, e6, inv_div, inv_div, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hA (pow_ne_zero _ h0)) hE]
    ring
  have R : 1 - 1 / ((n : ℂ) - (n : ℂ) ^ 2) =
      ((n : ℂ) ^ 2 - (n : ℂ) + 1) / ((n : ℂ) * ((n : ℂ) - 1)) := by
    rw [e1, eq_div_iff hE]
    field_simp
    ring
  rw [L, R]

theorem OMA.solution : type_of% @OMA.S_mo_71856.main := by
  have H2 := riemannZeta_eulerProduct_hasProd (s := (2 : ℕ)) (by norm_num)
  have H3 := riemannZeta_eulerProduct_hasProd (s := (3 : ℕ)) (by norm_num)
  have H6 := riemannZeta_eulerProduct_hasProd (s := (6 : ℕ)) (by norm_num)
  have hz6 : riemannZeta ((6 : ℕ) : ℂ) ≠ 0 := by
    rw [Nat.cast_ofNat, OMA.mo71856.zeta_six]
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact div_ne_zero (pow_ne_zero _ this) (by norm_num)
  have H6' : HasProd (fun p : Nat.Primes => 1 - (p : ℂ) ^ (-((6 : ℕ) : ℂ)))
      (riemannZeta ((6 : ℕ) : ℂ))⁻¹ := by
    have := H6.inv₀ hz6
    unfold HasProd at this ⊢
    refine this.congr ?_
    intro s
    simp
  have H := (H2.mul H3).mul H6'
  have H' : HasProd (fun p : Nat.Primes => 1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2))
      (riemannZeta ((2 : ℕ) : ℂ) * riemannZeta ((3 : ℕ) : ℂ) * (riemannZeta ((6 : ℕ) : ℂ))⁻¹) := by
    convert H using 1
    funext p
    simp only [OMA.mo71856.cpow_neg_nat]
    exact (OMA.mo71856.factor p p.2.two_le).symm
  rw [H'.tprod_eq]
  simp only [Nat.cast_ofNat] at *
  rw [riemannZeta_two, OMA.mo71856.zeta_six]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring
