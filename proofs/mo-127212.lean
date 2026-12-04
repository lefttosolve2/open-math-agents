import OMAStatements.S_mo_127212

namespace OMA.X_mo_127212
open MvPolynomial OMA.S_mo_127212

noncomputable abbrev inst : Algebra ZXY (MvPolynomial (Fin 2) ℚ) := MvPolynomial.algebraMvPolynomial

theorem gen_eq : (@algebraMap ZXY (MvPolynomial (Fin 2) ℚ) _ _ inst) = toGeneric := rfl

theorem fiber_surj (p : ℕ) : Function.Surjective (toFiber p) :=
  MvPolynomial.map_surjective _ (ZMod.intCast_surjective)

theorem int_prime (Q : Ideal ℤ) [hQ : Q.IsPrime] (hne : Q ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∈ Q := by
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have key : ∀ m : ℕ, 1 ≤ m → (m : ℤ) ∈ Q → ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∈ Q := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hmQ
      by_cases h1 : m = 1
      · subst h1; exact absurd ((Ideal.eq_top_iff_one _).mpr (by simpa using hmQ)) hQ.ne_top
      · have hp := Nat.minFac_prime h1
        have hdvd := Nat.minFac_dvd m
        obtain ⟨k, hk⟩ := hdvd
        have hmk : ((m : ℕ) : ℤ) = (m.minFac : ℤ) * (k : ℤ) := by exact_mod_cast hk
        rw [hmk] at hmQ
        rcases hQ.mem_or_mem hmQ with h | h
        · exact ⟨_, hp, h⟩
        · have hk0 : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with h0 | h0
            · subst h0; omega
            · exact h0
          have hklt : k < m := by
            have := hp.two_le; have hk' : m.minFac * k = m := hk.symm; nlinarith
          exact ih k hklt hk0 h
  have hm : ((n.natAbs : ℕ) : ℤ) ∈ Q := by
    rcases Int.natAbs_eq n with h | h
    · rw [← h]; exact hn
    · have : ((n.natAbs : ℕ) : ℤ) = -n := by omega
      rw [this]; exact Q.neg_mem hn
  exact key _ (Int.natAbs_pos.mpr hn0) hm

theorem ker_le (p : ℕ) (P : Ideal ZXY) (hp : (p : ℤ) ∈ P.comap (algebraMap ℤ ZXY)) :
    RingHom.ker (toFiber p) ≤ P := by
  unfold toFiber
  rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton,
    Ideal.span_le, Set.singleton_subset_iff]
  simpa using hp

theorem comap_map_eq (p : ℕ) (P : Ideal ZXY) (hk : RingHom.ker (toFiber p) ≤ P) :
    (P.map (toFiber p)).comap (toFiber p) = P := by
  rw [Ideal.comap_map_of_surjective _ (fiber_surj p)]
  exact sup_eq_left.mpr (by rw [← RingHom.ker_eq_comap_bot]; exact hk)

end OMA.X_mo_127212

open OMA.X_mo_127212 OMA.S_mo_127212 in
theorem OMA.solution : type_of% @OMA.S_mo_127212.main := by
  refine ⟨fun P => ⟨fun hP => ?_, fun h => ?_⟩, fun I _ P => ⟨fun ⟨hIP, hP⟩ => ?_, fun h => ?_⟩⟩
  · by_cases h0 : P.comap (algebraMap ℤ ZXY) = ⊥
    · left
      have hd : Disjoint (((nonZeroDivisors ℤ).map (MvPolynomial.C (σ := Fin 2))) : Set ZXY)
          (P : Set ZXY) := by
        rw [Set.disjoint_left]
        rintro _ ⟨n, hn, rfl⟩ hnP
        have : n ∈ P.comap (algebraMap ℤ ZXY) := by simpa using hnP
        rw [h0, Ideal.mem_bot] at this
        exact nonZeroDivisors.ne_zero hn this
      let _ := inst
      refine ⟨P.map (algebraMap ZXY (MvPolynomial (Fin 2) ℚ)), ?_, ?_⟩
      · exact IsLocalization.isPrime_of_isPrime_disjoint _ _ P hP hd
      · rw [← gen_eq]
        exact IsLocalization.under_map_of_isPrime_disjoint _ _ hP hd
    · right
      obtain ⟨p, hp, hpP⟩ := int_prime _ h0
      have hk := ker_le p P hpP
      exact ⟨p, hp, P.map (toFiber p), Ideal.map_isPrime_of_surjective (fiber_surj p) hk,
        comap_map_eq p P hk⟩
  · rcases h with ⟨J, hJ, rfl⟩ | ⟨p, hp, J, hJ, rfl⟩
    · exact Ideal.comap_isPrime _ _
    · exact Ideal.comap_isPrime _ _
  · have h0 : P.comap (algebraMap ℤ ZXY) ≠ ⊥ := by
      intro h0
      have hfin : Module.Finite ℤ (ZXY ⧸ P) :=
        Module.Finite.of_surjective (Ideal.Quotient.factor hIP).toIntAlgHom.toLinearMap
          (Ideal.Quotient.factor_surjective hIP)
      have hint : Algebra.IsIntegral ℤ (ZXY ⧸ P) := Algebra.IsIntegral.of_finite ℤ _
      have hinj : Function.Injective (algebraMap ℤ (ZXY ⧸ P)) := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        have : x ∈ P.comap (algebraMap ℤ ZXY) := by
          rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
          rw [← hx]; rfl
        rw [h0, Ideal.mem_bot] at this
        exact this
      exact Int.not_isField (isField_of_isIntegral_of_isField hinj
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mp hP))
    obtain ⟨p, hp, hpP⟩ := int_prime _ h0
    have hk := ker_le p P hpP
    have hmax : (P.map (toFiber p)).IsMaximal := by
      rcases Ideal.map_eq_top_or_isMaximal_of_surjective _ (fiber_surj p) hP with h | h
      · exfalso
        have := comap_map_eq p P hk
        rw [h, Ideal.comap_top] at this
        exact hP.ne_top this.symm
      · exact h
    exact ⟨p, hp, P.map (toFiber p), hmax, Ideal.map_mono hIP, comap_map_eq p P hk⟩
  · obtain ⟨p, hp, J, hJ, hIJ, rfl⟩ := h
    refine ⟨?_, Ideal.comap_isMaximal_of_surjective _ (fiber_surj p)⟩
    exact le_trans (Ideal.le_comap_map) (Ideal.comap_mono hIJ)
