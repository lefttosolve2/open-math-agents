import OMAStatements.S_mo_312627
import Mathlib

open OMA.S_mo_312627 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_312627.main := by
  intro K inst
  dsimp
  let I : Ideal (Polynomial K) := Ideal.span {Polynomial.X^3}
  have hnot : ¬ (Polynomial.X : Polynomial K)^3 ∣ Polynomial.X^2 := by
    intro h
    have hc := (Polynomial.X_pow_dvd_iff.mp h) 2 (by omega)
    norm_num at hc
  have h2 : Ideal.Quotient.mk I ((Polynomial.X : Polynomial K)^2) ≠ 0 := by
    intro h
    apply hnot
    have hm := (Ideal.Quotient.eq_zero_iff_mem.mp h)
    simpa [I, Ideal.mem_span_singleton] using hm
  have hm : (Polynomial.X : Polynomial K)^3 ∈ I := Ideal.subset_span (by simp)
  have h3 : Ideal.Quotient.mk I ((Polynomial.X : Polynomial K)^3) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hm
  constructor
  · simpa [I, map_pow] using h2
  · change Ideal.Quotient.mk I Polynomial.X * (Ideal.Quotient.mk I Polynomial.X)^2 = 0
    calc
      _ = Ideal.Quotient.mk I ((Polynomial.X : Polynomial K) * Polynomial.X^2) := by simp only [map_mul, map_pow]
      _ = Ideal.Quotient.mk I ((Polynomial.X : Polynomial K)^3) := by congr 1 <;> ring
      _ = 0 := h3