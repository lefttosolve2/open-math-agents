import OMAStatements.S_mo_359679
import Mathlib
open OMA.S_mo_359679 in
theorem OMA.solution : type_of% @OMA.S_mo_359679.main := by
  intro p hp
  have := Fact.mk hp
  have hp0 : (p : ℚ≥0) ≠ 0 := by exact_mod_cast hp.ne_zero
  have key : rootMonomial p 1 ^ p = rootMonomial p 0 := by
    unfold rootMonomial
    rw [AddMonoidAlgebra.single_pow, one_pow]
    congr 1
    apply Subtype.ext
    simp [rootExponent, hp0]
  set x : RootPolynomialRing p := rootMonomial p 1 ^ (p - 1) with hxdef
  have hxp : x ^ p ∈ quotientIdeal p := by
    rw [hxdef, ← pow_mul, mul_comm, pow_mul, key]
    exact Ideal.subset_span rfl
  have hxn : x ∉ quotientIdeal p := by
    intro hmem
    rcases Ideal.mem_span_singleton'.1 hmem with ⟨a, ha⟩
    have hx1 : x = AddMonoidAlgebra.single ((p - 1) • rootExponent p 1) 1 := by
      rw [hxdef, rootMonomial, AddMonoidAlgebra.single_pow, one_pow]
    have ht : rootMonomial p 0 ^ (p - 1) = AddMonoidAlgebra.single ((p - 1) • rootExponent p 0) 1 := by
      rw [rootMonomial, AddMonoidAlgebra.single_pow, one_pow]
    have h1 : x.coeff ((p - 1) • rootExponent p 1) = 1 := by
      rw [hx1]; simp
    have h2 : (a * rootMonomial p 0 ^ (p - 1)).coeff ((p - 1) • rootExponent p 1) = 0 := by
      rw [ht]
      apply AddMonoidAlgebra.coeff_mul_single_of_forall_add_ne
      intro d hd
      have hv0 := congrArg (fun z : exponents p => (z : ℚ≥0)) hd
      simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul, rootExponent,
        pow_zero, pow_one, div_one] at hv0
      have hv := congrArg (fun z : ℚ≥0 => (z : ℚ)) hv0
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
      have hq : (1 : ℚ) ≤ q := by exact_mod_cast (show 1 ≤ q by have := hp.two_le; omega)
      simp only [Nat.add_sub_cancel] at hv
      push_cast at hv
      simp only [nsmul_eq_mul, mul_one] at hv
      have hd0 : (0 : ℚ) ≤ ((d : ℚ≥0) : ℚ) := NNRat.cast_nonneg _
      have hpq : (0 : ℚ) < (q : ℚ) + 1 := by linarith
      field_simp at hv
      nlinarith
    rw [← ha, h2] at h1
    exact zero_ne_one h1
  intro hinj
  apply hxn
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply hinj
  simp only
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 hxp, zero_pow hp.ne_zero]

