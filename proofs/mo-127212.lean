import OMAStatements.S_mo_127212
import Mathlib

namespace OMA.S_mo_127212.Proof

open MvPolynomial OMA.S_mo_127212

theorem toFiber_surj (p : ℕ) : Function.Surjective (toFiber p) :=
  MvPolynomial.map_surjective _ (ZMod.intCast_surjective)

theorem ker_le (p : ℕ) (P : Ideal ZXY) (h : C (p : ℤ) ∈ P) : RingHom.ker (toFiber p) ≤ P := by
  rw [toFiber, MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span,
    Ideal.span_le]
  rintro _ ⟨x, hx, rfl⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact h

theorem fiber_prime (p : ℕ) (P : Ideal ZXY) [hP : P.IsPrime] (h : C (p : ℤ) ∈ P) :
    (P.map (toFiber p)).IsPrime ∧ (P.map (toFiber p)).comap (toFiber p) = P := by
  refine ⟨Ideal.map_isPrime_of_surjective (toFiber_surj p) (ker_le p P h), ?_⟩
  rw [Ideal.comap_map_of_surjective _ (toFiber_surj p), ← RingHom.ker_eq_comap_bot]
  exact sup_eq_left.mpr (ker_le p P h)

theorem exists_prime (P : Ideal ZXY) [hP : P.IsPrime] (n : ℤ) (hn : n ≠ 0) (h : C n ∈ P) :
    ∃ p : ℕ, p.Prime ∧ C (p : ℤ) ∈ P := by
  let Q : Ideal ℤ := P.comap (C : ℤ →+* ZXY)
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  have hm : ((n.natAbs : ℕ) : ℤ) ∈ Q := by
    rcases Int.natAbs_eq n with h1 | h1
    · rw [h1] at h; exact h
    · rw [h1, map_neg] at h; exact (Ideal.neg_mem_iff P).mp h
  suffices H : ∀ m : ℕ, m ≠ 0 → (m : ℤ) ∈ Q → ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∈ Q by
    obtain ⟨p, hp, hpQ⟩ := H _ (Int.natAbs_ne_zero.mpr hn) hm
    exact ⟨p, hp, hpQ⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm0 hmQ
    by_cases h1 : m = 1
    · subst h1
      exact absurd ((Ideal.eq_top_iff_one Q).mpr (by simpa using hmQ)) hQ.ne_top
    · have hq := Nat.minFac_prime h1
      have hdvd := Nat.minFac_dvd m
      have hmeq : (m : ℤ) = (m.minFac : ℤ) * ((m / m.minFac : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
      rw [hmeq] at hmQ
      rcases hQ.mem_or_mem hmQ with h2 | h2
      · exact ⟨_, hq, h2⟩
      · have hlt : m / m.minFac < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hq.one_lt
        have hne : m / m.minFac ≠ 0 := by
          intro h0
          rw [Nat.div_eq_zero_iff] at h0
          rcases h0 with h0 | h0
          · exact hq.ne_zero h0
          · exact absurd (Nat.minFac_le (Nat.pos_of_ne_zero hm0)) (not_le.mpr h0)
        exact ih _ hlt hne h2

theorem generic_prime (P : Ideal ZXY) [hP : P.IsPrime] (h : ∀ n : ℤ, n ≠ 0 → C n ∉ P) :
    (P.map toGeneric).IsPrime ∧ (P.map toGeneric).comap toGeneric = P := by
  letI : Algebra ZXY (MvPolynomial (Fin 2) ℚ) := MvPolynomial.algebraMvPolynomial
  let M : Submonoid ZXY := (nonZeroDivisors ℤ).map (C : ℤ →+* ZXY)
  have hd : Disjoint (M : Set ZXY) P := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, hn, rfl⟩ hP'
    exact h n (nonZeroDivisors.ne_zero hn) hP'
  have hloc : IsLocalization M (MvPolynomial (Fin 2) ℚ) :=
    MvPolynomial.isLocalization (nonZeroDivisors ℤ) ℚ
  exact ⟨IsLocalization.isPrime_of_isPrime_disjoint M _ P hP hd,
    IsLocalization.under_map_of_isPrime_disjoint M _ hP hd⟩

end OMA.S_mo_127212.Proof

open MvPolynomial OMA.S_mo_127212 OMA.S_mo_127212.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_127212.main := by
  refine ⟨fun P => ⟨fun hP => ?_, ?_⟩, fun I _ P => ⟨?_, ?_⟩⟩
  · by_cases h : ∃ n : ℤ, n ≠ 0 ∧ C n ∈ P
    · obtain ⟨n, hn, hnP⟩ := h
      obtain ⟨p, hp, hpP⟩ := exists_prime P n hn hnP
      haveI := Fact.mk hp
      exact Or.inr ⟨p, hp, _, (fiber_prime p P hpP).1, (fiber_prime p P hpP).2⟩
    · push Not at h
      exact Or.inl ⟨_, (generic_prime P h).1, (generic_prime P h).2⟩
  · rintro (⟨J, hJ, rfl⟩ | ⟨p, hp, J, hJ, rfl⟩)
    · exact Ideal.comap_isPrime _ _
    · exact Ideal.comap_isPrime _ _
  · rintro ⟨hIP, hPmax⟩
    have hP : P.IsPrime := hPmax.isPrime
    have hex : ∃ n : ℤ, n ≠ 0 ∧ C n ∈ P := by
      by_contra hcon
      push Not at hcon
      have hinj : Function.Injective (algebraMap ℤ (ZXY ⧸ P)) := by
        rw [injective_iff_map_eq_zero]
        intro n hn
        rw [IsScalarTower.algebraMap_apply ℤ ZXY (ZXY ⧸ P), Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem] at hn
        by_contra hn0
        exact hcon n hn0 (by simpa [MvPolynomial.algebraMap_eq] using hn)
      have hfin : Module.Finite ℤ (ZXY ⧸ P) :=
        Module.Finite.of_surjective (Ideal.Quotient.factorₐ ℤ hIP).toLinearMap
          (Ideal.Quotient.factor_surjective hIP)
      haveI : Algebra.IsIntegral ℤ (ZXY ⧸ P) := Algebra.IsIntegral.of_finite ℤ _
      have hfield : IsField (ZXY ⧸ P) := (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mp hPmax
      exact Int.not_isField (isField_of_isIntegral_of_isField hinj hfield)
    obtain ⟨n, hn, hnP⟩ := hex
    obtain ⟨p, hp, hpP⟩ := exists_prime P n hn hnP
    haveI := Fact.mk hp
    obtain ⟨-, hcomap⟩ := fiber_prime p P hpP
    refine ⟨p, hp, P.map (toFiber p), ?_, Ideal.map_mono hIP, hcomap⟩
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective _ (toFiber_surj p) hPmax with h | h
    · exfalso
      rw [h, Ideal.comap_top] at hcomap
      exact hPmax.ne_top hcomap.symm
    · exact h
  · rintro ⟨p, hp, J, hJ, hIJ, rfl⟩
    exact ⟨Ideal.map_le_iff_le_comap.mp hIJ, Ideal.comap_isMaximal_of_surjective _ (toFiber_surj p)⟩
