import OMAStatements.S_mo_240076

/-!
Proof of `OMA.S_mo_240076.main`:
For each natural number `n`, the quartic polynomial `X^4 + C (4 * n + 2)` in `ℤ[X]`
satisfies Eisenstein's criterion at the prime ideal `Ideal.span {(2 : ℤ)}`, hence is
irreducible in `ℤ[X]`. Its invariants `(I, J)` are `(48 * n + 24, 0)`, which are
pairwise distinct across `n : ℕ`.
-/

open Polynomial

private theorem quartic_eisenstein_irreducible (n : ℕ) :
    Irreducible (X ^ 4 + C (4 * (n : ℤ) + 2) : Polynomial ℤ) := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have h2prime : Prime (2 : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by decide)
  have hPprime : P.IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr h2prime
  let g : Polynomial ℤ := X ^ 4 + C (4 * (n : ℤ) + 2)
  have hdeg_lt : (C (4 * (n : ℤ) + 2) : Polynomial ℤ).natDegree < (X ^ 4 : Polynomial ℤ).natDegree := by
    rw [natDegree_C, natDegree_X_pow]
    decide
  have hg_monic : g.Monic := (monic_X_pow 4).add_of_left (degree_lt_degree hdeg_lt)
  have hg_deg : g.natDegree = 4 := by
    dsimp [g]
    rw [natDegree_add_eq_left_of_natDegree_lt hdeg_lt, natDegree_X_pow]
  have hg_eis : g.IsEisensteinAt P := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hg_monic.leadingCoeff]
      intro hmem
      rw [Ideal.mem_span_singleton] at hmem
      omega
    · intro k hk
      rw [hg_deg] at hk
      dsimp [g]
      rw [coeff_add, coeff_X_pow, coeff_C, if_neg (by omega), zero_add]
      interval_cases k
      · simp only [↓reduceIte]
        rw [Ideal.mem_span_singleton]
        exact ⟨2 * (n : ℤ) + 1, by ring⟩
      · simp only [one_ne_zero, ↓reduceIte]; exact P.zero_mem
      · simp only [OfNat.ofNat_ne_zero, ↓reduceIte]; exact P.zero_mem
      · simp only [OfNat.ofNat_ne_zero, ↓reduceIte]; exact P.zero_mem
    · rw [show P ^ 2 = Ideal.span {(2 : ℤ) ^ 2} from Ideal.span_singleton_pow (2 : ℤ) 2]
      intro hmem
      have h0 : g.coeff 0 = 4 * (n : ℤ) + 2 := by
        dsimp [g]
        rw [coeff_add, coeff_X_pow, coeff_C]
        simp
      rw [h0, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨k, hk⟩
      omega
  exact hg_eis.irreducible hPprime hg_monic.isPrimitive (by rw [hg_deg]; decide)

theorem OMA.solution : type_of% @OMA.S_mo_240076.main := by
  let f : ℕ → ℤ × ℤ := fun n => (48 * (n : ℤ) + 24, 0)
  have hinj : Function.Injective f := by
    intro m n h
    dsimp [f] at h
    have h1 := congrArg Prod.fst h
    dsimp at h1
    omega
  refine Set.infinite_of_injective_forall_mem hinj fun n => ?_
  refine ⟨1, 0, 0, 0, 4 * (n : ℤ) + 2, one_ne_zero, ?_, by ring, by ring⟩
  simpa only [map_one, one_mul, map_zero, zero_mul, add_zero, zero_add] using
    quartic_eisenstein_irreducible n
