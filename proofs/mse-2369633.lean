import OMAStatements.S_mse_2369633
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2369633.main := by
  rw [← Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  intro hmax
  have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (Polynomial (ZMod 3)) 3
  have e : (Polynomial.X + 2) * (Polynomial.X + 2) = (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 3)) := by
    linear_combination (Polynomial.X + 1) * h3
  have hmem : (Polynomial.X + 2) * (Polynomial.X + 2) ∈ (Ideal.span {Polynomial.X ^ 2 + Polynomial.X + 1} : Ideal (Polynomial (ZMod 3))) := by
    rw [e]
    exact Ideal.mem_span_singleton_self _
  have hX : Polynomial.X + 2 ∈ (Ideal.span {Polynomial.X ^ 2 + Polynomial.X + 1} : Ideal (Polynomial (ZMod 3))) :=
    (hmax.isPrime.mem_or_mem hmem).elim id id
  rw [Ideal.mem_span_singleton] at hX
  have h1 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 3)).natDegree = 2 := by compute_degree!
  have h2 : (Polynomial.X + 2 : Polynomial (ZMod 3)).natDegree = 1 := by compute_degree!
  have hne : (Polynomial.X + 2 : Polynomial (ZMod 3)) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at h2
    exact absurd h2 (by norm_num)
  have hd := Polynomial.natDegree_le_of_dvd hX hne
  omega
