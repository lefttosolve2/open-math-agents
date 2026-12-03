import OMAStatements.S_mo_127212
import Mathlib

open OMA.S_mo_127212 MvPolynomial

/-- A prime ideal containing a nonzero integer constant contains a prime constant. -/
theorem OMA.primeconst127212 (P : Ideal ZXY) (hP : P.IsPrime) :
    ∀ m : ℕ, m ≠ 0 → (C (m : ℤ) : ZXY) ∈ P → ∃ p : ℕ, p.Prime ∧ (C (p : ℤ) : ZXY) ∈ P := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm0 hm
    by_cases h1 : m = 1
    · exfalso
      apply hP.ne_top
      rw [Ideal.eq_top_iff_one]
      rw [h1] at hm
      simpa using hm
    · have hp := Nat.minFac_prime h1
      have hdvd := Nat.minFac_dvd m
      have hmul : m = m.minFac * (m / m.minFac) := (Nat.mul_div_cancel' hdvd).symm
      have hC : (C (m : ℤ) : ZXY) = C ((m.minFac : ℕ) : ℤ) * C (((m / m.minFac : ℕ)) : ℤ) := by
        rw [← map_mul]
        congr 1
        exact_mod_cast hmul
      rw [hC] at hm
      rcases hP.mem_or_mem hm with h | h
      · exact ⟨_, hp, h⟩
      · refine ih (m / m.minFac) (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp.one_lt) ?_ h
        intro h0
        rw [h0, Nat.mul_zero] at hmul
        exact hm0 hmul

theorem OMA.intconst127212 (P : Ideal ZXY) (hP : P.IsPrime) (n : ℤ) (hn : n ≠ 0)
    (h : (C n : ZXY) ∈ P) : ∃ p : ℕ, p.Prime ∧ (C (p : ℤ) : ZXY) ∈ P := by
  refine OMA.primeconst127212 P hP n.natAbs (Int.natAbs_ne_zero.2 hn) ?_
  rcases Int.natAbs_eq n with h1 | h1
  · rw [← h1]
    exact h
  · have h2 : ((n.natAbs : ℕ) : ℤ) = -n := by omega
    rw [h2, map_neg]
    exact P.neg_mem h

theorem OMA.surj127212 (p : ℕ) : Function.Surjective (toFiber p) :=
  MvPolynomial.map_surjective _ (ZMod.intCast_surjective)

theorem OMA.ker127212 (p : ℕ) (P : Ideal ZXY) (h : (C (p : ℤ) : ZXY) ∈ P) :
    RingHom.ker (toFiber p) ≤ P := by
  unfold toFiber
  rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton,
    Ideal.span_le, Set.singleton_subset_iff]
  exact h

theorem OMA.comap127212 (p : ℕ) (P : Ideal ZXY) (h : (C (p : ℤ) : ZXY) ∈ P) :
    (P.map (toFiber p)).comap (toFiber p) = P := by
  rw [Ideal.comap_map_of_surjective _ (OMA.surj127212 p)]
  exact sup_eq_left.2 (OMA.ker127212 p P h)

theorem OMA.solution : type_of% @OMA.S_mo_127212.main := by
  constructor
  · intro P
    constructor
    · intro hP
      by_cases hex : ∃ p : ℕ, p.Prime ∧ (C (p : ℤ) : ZXY) ∈ P
      · obtain ⟨p, hp, hpP⟩ := hex
        refine Or.inr ⟨p, hp, P.map (toFiber p), ?_, OMA.comap127212 p P hpP⟩
        exact Ideal.map_isPrime_of_surjective (OMA.surj127212 p) (OMA.ker127212 p P hpP)
      · left
        letI : Algebra (MvPolynomial (Fin 2) ℤ) (MvPolynomial (Fin 2) ℚ) :=
          MvPolynomial.algebraMvPolynomial
        haveI hloc : IsLocalization ((nonZeroDivisors ℤ).map (C (σ := Fin 2)))
            (MvPolynomial (Fin 2) ℚ) := MvPolynomial.isLocalization (nonZeroDivisors ℤ) ℚ
        have hdisj : Disjoint (((nonZeroDivisors ℤ).map (C (σ := Fin 2)) :
            Submonoid (MvPolynomial (Fin 2) ℤ)) : Set (MvPolynomial (Fin 2) ℤ)) (P : Set ZXY) := by
          rw [Set.disjoint_left]
          rintro x ⟨n, hn, rfl⟩ hx
          exact hex (OMA.intconst127212 P hP n (nonZeroDivisors.ne_zero hn) hx)
        refine ⟨P.map (algebraMap (MvPolynomial (Fin 2) ℤ) (MvPolynomial (Fin 2) ℚ)),
          IsLocalization.isPrime_of_isPrime_disjoint _ _ P hP hdisj, ?_⟩
        exact IsLocalization.under_map_of_isPrime_disjoint _ _ hP hdisj
    · rintro (⟨J, hJ, rfl⟩ | ⟨p, hp, J, hJ, rfl⟩)
      · exact Ideal.comap_isPrime _ _
      · exact Ideal.comap_isPrime _ _
  · intro I _ P
    constructor
    · rintro ⟨hIP, hmax⟩
      have hP : P.IsPrime := hmax.isPrime
      have hex : ∃ p : ℕ, p.Prime ∧ (C (p : ℤ) : ZXY) ∈ P := by
        by_contra hno
        have hinj : Function.Injective (algebraMap ℤ (ZXY ⧸ P)) := by
          rw [injective_iff_map_eq_zero]
          intro n hn
          by_contra hn0
          apply hno
          refine OMA.intconst127212 P hP n hn0 ?_
          rw [eq_intCast (algebraMap ℤ (ZXY ⧸ P)) n, ← map_intCast (Ideal.Quotient.mk P) n,
            Ideal.Quotient.eq_zero_iff_mem] at hn
          rw [eq_intCast (C : ℤ →+* ZXY) n]
          exact hn
        haveI : Module.Finite ℤ (ZXY ⧸ P) :=
          Module.Finite.of_surjective (Ideal.Quotient.factorₐ ℤ hIP).toLinearMap
            (Ideal.Quotient.factor_surjective hIP)
        have hfield : IsField (ZXY ⧸ P) :=
          (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).1 hmax
        exact Int.not_isField (isField_of_isIntegral_of_isField hinj hfield)
      obtain ⟨p, hp, hpP⟩ := hex
      refine ⟨p, hp, P.map (toFiber p), ?_, Ideal.map_mono hIP, OMA.comap127212 p P hpP⟩
      refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ (OMA.surj127212 p) hmax).resolve_left ?_
      intro htop
      have h2 := OMA.comap127212 p P hpP
      rw [htop, Ideal.comap_top] at h2
      exact hmax.ne_top h2.symm
    · rintro ⟨p, hp, J, hJ, hIJ, rfl⟩
      refine ⟨?_, Ideal.comap_isMaximal_of_surjective _ (OMA.surj127212 p)⟩
      exact Ideal.le_comap_map.trans (Ideal.comap_mono hIJ)
