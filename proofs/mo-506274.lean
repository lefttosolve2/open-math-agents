import OMAStatements.S_mo_506274

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_506274.main := by
  intro k _ P₁ P₂ n h1 h2 hn ⟨e⟩
  have hmax1 : (Ideal.span {P₁}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible h1
  have hmax2 : (Ideal.span {P₂}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible h2
  have hprime2 : (Ideal.span {P₂}).IsPrime := hmax2.isPrime
  have hle : Ideal.span {P₂ ^ n} ≤ Ideal.span {P₂} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact dvd_pow_self P₂ (by omega)
  let φ : k[X] →+* (k[X] ⧸ Ideal.span {P₂}) :=
    (Ideal.Quotient.factor hle).comp
      ((e : (k[X] ⧸ Ideal.span {P₁ ^ n}) →+* (k[X] ⧸ Ideal.span {P₂ ^ n})).comp
        (Ideal.Quotient.mk (Ideal.span {P₁ ^ n})))
  have hsurj : Function.Surjective φ := by
    have hs1 : Function.Surjective (Ideal.Quotient.factor hle) :=
      Ideal.Quotient.factor_surjective hle
    exact hs1.comp (e.surjective.comp Ideal.Quotient.mk_surjective)
  have hP : φ P₁ = 0 := by
    have hpow : φ P₁ ^ n = 0 := by
      rw [← map_pow]
      have h0 : Ideal.Quotient.mk (Ideal.span {P₁ ^ n}) (P₁ ^ n) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      show (Ideal.Quotient.factor hle) (e (Ideal.Quotient.mk (Ideal.span {P₁ ^ n}) (P₁ ^ n))) = 0
      rw [h0, map_zero, map_zero]
    exact (pow_eq_zero_iff (by omega)).1 hpow
  have hker : Ideal.span {P₁} = RingHom.ker φ := by
    apply hmax1.eq_of_le
    · exact RingHom.ker_ne_top φ
    · rw [Ideal.span_singleton_le_iff_mem]
      exact hP
  exact ⟨(Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩
