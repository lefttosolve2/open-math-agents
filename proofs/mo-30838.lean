import OMAStatements.S_mo_30838
import Mathlib

/-!
PrimeSpectrum R is irreducible iff the nilradical is prime. (1) If zero divisors are nilpotent,
the nilradical is prime: from (ab)^n = a^n b^n = 0, either b^n = 0 or a^n is a zero divisor.
(2) In the ring Z[e] with 2e = 0, e^2 = 0 (the trivial square-zero extension of Z by Z/2), the
nilpotents are the elements with first coordinate 0, a prime ideal, but 2 is a zero divisor
(2e = 0) which is not nilpotent.
-/

theorem OMA.solution : type_of% @OMA.S_mo_30838.main := by
  refine ⟨?_, ?_⟩
  · intro R _ _ h
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical, Ideal.isPrime_iff]
    refine ⟨(Ideal.ne_top_iff_one _).2 ?_, ?_⟩
    · intro h1
      obtain ⟨n, hn⟩ := mem_nilradical.1 h1
      rw [one_pow] at hn
      exact one_ne_zero hn
    · intro x y hxy
      obtain ⟨n, hn⟩ := mem_nilradical.1 hxy
      rw [mul_pow] at hn
      by_cases hb : y ^ n = 0
      · exact Or.inr (mem_nilradical.2 ⟨n, hb⟩)
      · obtain ⟨m, hm⟩ := h (x ^ n) ⟨y ^ n, hb, hn⟩
        exact Or.inl (mem_nilradical.2 ⟨n * m, by rw [pow_mul, hm]⟩)
  · intro H
    let _ : Module ℤᵐᵒᵖ (ZMod 2) :=
      Module.compHom (ZMod 2) (RingEquiv.toOpposite ℤ).symm.toRingHom
    have _ : IsCentralScalar ℤ (ZMod 2) := ⟨fun _ _ => rfl⟩
    have hnil : ∀ x : TrivSqZeroExt ℤ (ZMod 2), IsNilpotent x ↔ x.fst = 0 := by
      intro x
      constructor
      · rintro ⟨n, hn⟩
        have h2 := congrArg TrivSqZeroExt.fst hn
        rw [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_zero] at h2
        exact IsNilpotent.eq_zero (⟨n, h2⟩ : IsNilpotent x.fst)
      · intro h
        have hx : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext h rfl
        exact ⟨2, by rw [hx, pow_two, TrivSqZeroExt.inr_mul_inr]⟩
    have hirr : IrreducibleSpace (PrimeSpectrum (TrivSqZeroExt ℤ (ZMod 2))) := by
      rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical, Ideal.isPrime_iff]
      refine ⟨(Ideal.ne_top_iff_one _).2 ?_, ?_⟩
      · intro h1
        have h2 := (hnil 1).1 (mem_nilradical.1 h1)
        rw [TrivSqZeroExt.fst_one] at h2
        exact one_ne_zero h2
      · intro x y hxy
        have h2 := (hnil _).1 (mem_nilradical.1 hxy)
        rw [TrivSqZeroExt.fst_mul, mul_eq_zero] at h2
        rcases h2 with h2 | h2
        · exact Or.inl (mem_nilradical.2 ((hnil x).2 h2))
        · exact Or.inr (mem_nilradical.2 ((hnil y).2 h2))
    have hz : (TrivSqZeroExt.inl (2 : ℤ) : TrivSqZeroExt ℤ (ZMod 2)) * TrivSqZeroExt.inr 1 = 0 := by
      rw [TrivSqZeroExt.inl_mul_inr]
      have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
      rw [h2, TrivSqZeroExt.inr_zero]
    have hne : (TrivSqZeroExt.inr 1 : TrivSqZeroExt ℤ (ZMod 2)) ≠ 0 := by
      intro h
      have h2 := congrArg TrivSqZeroExt.snd h
      rw [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at h2
      exact one_ne_zero h2
    have hn := H (TrivSqZeroExt ℤ (ZMod 2)) inferInstance hirr _ ⟨_, hne, hz⟩
    have h2 := (hnil _).1 hn
    rw [TrivSqZeroExt.fst_inl] at h2
    exact two_ne_zero h2
