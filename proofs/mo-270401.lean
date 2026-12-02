import OMAStatements.S_mo_270401

/-!
Disproof. Take `p = q = 1` (both equal `1` at the origin). Then `pq = 1` and
`ℝ[x,y]/(pq)` is the zero ring. An isomorphism with `ℝ[x,y]/(r)` would make that ring zero too,
so the image of `r` would divide `1` in `ℝ[x,y]`, hence be a constant; then `r` itself is a
constant (its non-constant coefficients map to `0`), and a constant is never irreducible.
-/

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270401.main) := by
  intro h
  obtain ⟨r, hr, ⟨e⟩⟩ := h 1 1 rfl
  set m := MvPolynomial.map (algebraMap ℚ ℝ) r with hm
  have htop : Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) ((1 : MvPolynomial (Fin 2) ℚ) * 1)} =
      (⊤ : Ideal (MvPolynomial (Fin 2) ℝ)) := by
    simp
  have hsub : Subsingleton (MvPolynomial (Fin 2) ℝ ⧸
      Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) ((1 : MvPolynomial (Fin 2) ℚ) * 1)}) := by
    rw [htop]; exact Ideal.Quotient.subsingleton_iff.2 rfl
  have h10 : (1 : MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {m}) = 0 :=
    e.injective (Subsingleton.elim _ _)
  have hdvd : m ∣ 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_one]
    exact h10
  have hC : m ∣ C (1 : ℝ) := by simpa using hdvd
  obtain ⟨b, -, hb⟩ := (dvd_C_iff_exists one_ne_zero).1 hC
  have hrC : r = C (r.coeff 0) := by
    apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
    ext n
    rw [coeff_map, map_C, coeff_C]
    by_cases hn : n = 0
    · subst hn; simp
    · have := congrArg (coeff n) hb
      rw [hm, coeff_map, coeff_C, if_neg (Ne.symm hn)] at this
      rw [this, if_neg (Ne.symm hn)]
  by_cases hc : r.coeff 0 = 0
  · exact hr.ne_zero (by rw [hrC, hc, C_0])
  · apply hr.not_isUnit
    rw [hrC]
    exact (isUnit_iff_ne_zero.2 hc).map C
