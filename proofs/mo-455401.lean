import OMAStatements.S_mo_455401

-- Problem: invariants of T ↦ T⁻¹ in ℂ[T, T⁻¹] (MathOverflow 455401)
-- Proof: the fixed points form a subalgebra containing T + T⁻¹. Conversely
-- P n = T n + T (-n) lies in ℂ[T + T⁻¹] by P (n+2) = (T + T⁻¹) P (n+1) - P n, and for every
-- Laurent polynomial g, g + invert g is a combination of the P n (induction on monomials); for
-- a fixed f this is 2 f.

namespace OMA.P455401

open LaurentPolynomial

noncomputable abbrev A : Subalgebra ℂ ℂ[T;T⁻¹] := Algebra.adjoin ℂ {(T 1 + T (-1) : ℂ[T;T⁻¹])}

theorem gen_mem : (T 1 + T (-1) : ℂ[T;T⁻¹]) ∈ A := Algebra.subset_adjoin rfl

theorem P_rec (n : ℤ) : (T 1 + T (-1) : ℂ[T;T⁻¹]) * (T (n + 1) + T (-(n + 1))) =
    (T (n + 2) + T (-(n + 2))) + (T n + T (-n)) := by
  rw [mul_add, add_mul, add_mul, ← T_add, ← T_add, ← T_add, ← T_add]
  have e1 : (1 : ℤ) + (n + 1) = n + 2 := by ring
  have e2 : (1 : ℤ) + -(n + 1) = -n := by ring
  have e3 : (-1 : ℤ) + (n + 1) = n := by ring
  have e4 : (-1 : ℤ) + -(n + 1) = -(n + 2) := by ring
  rw [e1, e2, e3, e4]
  abel

theorem P_mem_nat : ∀ n : ℕ, (T (n : ℤ) + T (-(n : ℤ)) : ℂ[T;T⁻¹]) ∈ A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      have : (T ((0 : ℕ) : ℤ) + T (-((0 : ℕ) : ℤ)) : ℂ[T;T⁻¹]) = algebraMap ℂ _ 2 := by
        rw [← C_eq_algebraMap]
        simp [T_zero]
        rw [one_add_one_eq_two]
        exact (map_ofNat (C : ℂ →+* ℂ[T;T⁻¹]) 2).symm
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    | 1, _ => simp
    | k + 2, ih =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have e := P_rec (k : ℤ)
      have hmem : (T 1 + T (-1) : ℂ[T;T⁻¹]) * (T ((k : ℤ) + 1) + T (-((k : ℤ) + 1))) ∈ A := by
        refine Subalgebra.mul_mem _ gen_mem ?_
        simpa using h1
      rw [e] at hmem
      have h2 := Subalgebra.sub_mem _ hmem h0
      rw [add_sub_cancel_right] at h2
      simpa [Nat.cast_add] using h2

theorem P_mem (n : ℤ) : (T n + T (-n) : ℂ[T;T⁻¹]) ∈ A := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact P_mem_nat m
  · rw [neg_neg, add_comm]
    exact P_mem_nat m

theorem sym_mem (g : ℂ[T;T⁻¹]) : g + invert g ∈ A := by
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_add_add_comm]
    exact Subalgebra.add_mem _ hp hq
  | C_mul_T n a =>
    rw [map_mul, invert_C, invert_T, ← mul_add]
    refine Subalgebra.mul_mem _ ?_ (P_mem n)
    rw [C_eq_algebraMap]
    exact Subalgebra.algebraMap_mem _ _

end OMA.P455401

open LaurentPolynomial OMA.P455401 in
theorem OMA.solution : type_of% @OMA.S_mo_455401.main := by
  ext f
  constructor
  · intro hf
    have h := sym_mem f
    rw [show invert f = f from hf] at h
    have h2 : C (1 / 2 : ℂ) * (f + f) ∈ A := by
      refine Subalgebra.mul_mem _ ?_ h
      rw [C_eq_algebraMap]
      exact Subalgebra.algebraMap_mem _ _
    have e : C (1 / 2 : ℂ) * (f + f) = f := by
      rw [← two_mul, ← mul_assoc, show (2 : ℂ[T;T⁻¹]) = C 2 from (map_ofNat C 2).symm, ← map_mul]
      norm_num
    rw [e] at h2
    exact h2
  · intro hf
    have hle : A ≤ AlgHom.equalizer (invert : ℂ[T;T⁻¹] ≃ₐ[ℂ] ℂ[T;T⁻¹]).toAlgHom (AlgHom.id ℂ _) := by
      rw [Algebra.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      show invert (T 1 + T (-1) : ℂ[T;T⁻¹]) = T 1 + T (-1)
      rw [map_add, invert_T, invert_T, neg_neg, add_comm]
    exact hle hf
