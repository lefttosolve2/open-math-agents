import OMAStatements.S_mo_127212
open OMA.S_mo_127212
open MvPolynomial
namespace OMAAux_S_mo_127212
open MvPolynomial
theorem main_aux :
    (∀ P : Ideal ZXY, P.IsPrime ↔
      (∃ J : Ideal (MvPolynomial (Fin 2) ℚ), J.IsPrime ∧ J.comap toGeneric = P) ∨
      (∃ p : ℕ, p.Prime ∧ ∃ J : Ideal (MvPolynomial (Fin 2) (ZMod p)),
        J.IsPrime ∧ J.comap (toFiber p) = P)) ∧
    (∀ (I : Ideal ZXY) [Module.Finite ℤ (ZXY ⧸ I)] (P : Ideal ZXY),
      (I ≤ P ∧ P.IsMaximal) ↔
      (∃ p : ℕ, p.Prime ∧ ∃ J : Ideal (MvPolynomial (Fin 2) (ZMod p)),
        J.IsMaximal ∧ I.map (toFiber p) ≤ J ∧ J.comap (toFiber p) = P))  := by
  have hsurj : ∀ p : ℕ, Function.Surjective (OMA.S_mo_127212.toFiber p) := fun p =>
    MvPolynomial.map_surjective _ ZMod.intCast_surjective
  have hker : ∀ (p : ℕ) (P : Ideal OMA.S_mo_127212.ZXY), (p : OMA.S_mo_127212.ZXY) ∈ P →
      RingHom.ker (OMA.S_mo_127212.toFiber p) ≤ P := by
    intro p P hp f hf
    obtain ⟨g, hg⟩ := (MvPolynomial.C_dvd_iff_zmod p f).2 hf
    rw [hg, map_natCast]
    exact P.mul_mem_right g hp
  have hfib : ∀ (p : ℕ) (P : Ideal OMA.S_mo_127212.ZXY), (p : OMA.S_mo_127212.ZXY) ∈ P →
      (P.map (OMA.S_mo_127212.toFiber p)).comap (OMA.S_mo_127212.toFiber p) = P := by
    intro p P hp
    rw [Ideal.comap_map_of_surjective _ (hsurj p), ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 (hker p P hp)
  have hint : ∀ (P : Ideal OMA.S_mo_127212.ZXY), P.IsPrime →
      (∀ p : ℕ, p.Prime → (p : OMA.S_mo_127212.ZXY) ∉ P) →
      ∀ n : ℤ, n ≠ 0 → (n : OMA.S_mo_127212.ZXY) ∉ P := by
    intro P hP hno n hn hmem
    have key : ∀ m : ℕ, m ≠ 0 → (m : OMA.S_mo_127212.ZXY) ∉ P := by
      intro m
      induction m using Nat.recOnMul with
      | zero => exact fun h => (h rfl).elim
      | one =>
        intro _ h
        rw [Nat.cast_one] at h
        exact hP.ne_top (P.eq_top_iff_one.2 h)
      | prime p hp => exact fun _ => hno p hp
      | mul a b iha ihb =>
        intro h0 h
        rw [Nat.cast_mul] at h
        rcases hP.mem_or_mem h with h | h
        · exact iha (left_ne_zero_of_mul h0) h
        · exact ihb (right_ne_zero_of_mul h0) h
    apply key n.natAbs (by omega)
    rcases Int.natAbs_eq n with e | e
    · rw [e, Int.cast_natCast] at hmem
      exact hmem
    · rw [e, Int.cast_neg, Int.cast_natCast, neg_mem_iff] at hmem
      exact hmem
  constructor
  · intro P
    constructor
    · intro hP
      by_cases h : ∃ p : ℕ, p.Prime ∧ (p : OMA.S_mo_127212.ZXY) ∈ P
      · obtain ⟨p, hp, hmem⟩ := h
        refine Or.inr ⟨p, hp, P.map (OMA.S_mo_127212.toFiber p), ?_, hfib p P hmem⟩
        exact Ideal.map_isPrime_of_surjective (hsurj p) (hker p P hmem)
      · refine Or.inl ?_
        have hno : ∀ p : ℕ, p.Prime → (p : OMA.S_mo_127212.ZXY) ∉ P :=
          fun p hp hm => h ⟨p, hp, hm⟩
        letI : Algebra OMA.S_mo_127212.ZXY (MvPolynomial (Fin 2) ℚ) :=
          OMA.S_mo_127212.toGeneric.toAlgebra
        have hloc : IsLocalization ((nonZeroDivisors ℤ).map (C (σ := Fin 2)))
            (MvPolynomial (Fin 2) ℚ) := MvPolynomial.isLocalization (nonZeroDivisors ℤ) ℚ
        have hdis : Disjoint (((nonZeroDivisors ℤ).map (C (σ := Fin 2)) : Submonoid _) :
            Set OMA.S_mo_127212.ZXY) (P : Set OMA.S_mo_127212.ZXY) := by
          rw [Set.disjoint_left]
          rintro x ⟨n, hn, rfl⟩ hx
          have e : (C n : OMA.S_mo_127212.ZXY) = (n : OMA.S_mo_127212.ZXY) := map_intCast C n
          change (C n : OMA.S_mo_127212.ZXY) ∈ P at hx
          rw [e] at hx
          exact hint P hP hno n (nonZeroDivisors.ne_zero hn) hx
        refine ⟨P.map (algebraMap OMA.S_mo_127212.ZXY (MvPolynomial (Fin 2) ℚ)), ?_, ?_⟩
        · exact IsLocalization.isPrime_of_isPrime_disjoint ((nonZeroDivisors ℤ).map (C (σ := Fin 2)))
            _ P hP hdis
        · exact IsLocalization.under_map_of_isPrime_disjoint ((nonZeroDivisors ℤ).map (C (σ := Fin 2)))
            (MvPolynomial (Fin 2) ℚ) hP hdis
    · rintro (⟨J, hJ, rfl⟩ | ⟨p, _, J, hJ, rfl⟩)
      · exact Ideal.comap_isPrime _ J
      · exact Ideal.comap_isPrime _ J
  · intro I _ P
    constructor
    · rintro ⟨hIP, hP⟩
      have h : ∃ p : ℕ, p.Prime ∧ (p : OMA.S_mo_127212.ZXY) ∈ P := by
        by_contra hcon
        have hno : ∀ p : ℕ, p.Prime → (p : OMA.S_mo_127212.ZXY) ∉ P :=
          fun p hp hm => hcon ⟨p, hp, hm⟩
        have : Module.Finite ℤ (OMA.S_mo_127212.ZXY ⧸ P) :=
          Module.Finite.of_surjective (Ideal.Quotient.factorₐ ℤ hIP).toLinearMap
            (Ideal.Quotient.factor_surjective hIP)
        have hf : IsField (OMA.S_mo_127212.ZXY ⧸ P) :=
          (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).1 hP
        have : P.IsPrime := hP.isPrime
        have hinj : Function.Injective (algebraMap ℤ (OMA.S_mo_127212.ZXY ⧸ P)) := by
          rw [injective_iff_map_eq_zero]
          intro n hn
          by_contra h0
          apply hint P hP.isPrime hno n h0
          rw [eq_intCast, ← map_intCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem] at hn
          exact hn
        exact Int.not_isField (isField_of_isIntegral_of_isField hinj hf)
      obtain ⟨p, hp, hmem⟩ := h
      refine ⟨p, hp, P.map (OMA.S_mo_127212.toFiber p), ?_, Ideal.map_mono hIP, hfib p P hmem⟩
      refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ (hsurj p) hP).resolve_left fun htop => ?_
      have := hfib p P hmem
      rw [htop, Ideal.comap_top] at this
      exact hP.ne_top this.symm
    · rintro ⟨p, _, J, hJ, hIJ, rfl⟩
      exact ⟨Ideal.map_le_iff_le_comap.1 hIJ, Ideal.comap_isMaximal_of_surjective _ (hsurj p)⟩
end OMAAux_S_mo_127212

theorem OMA.solution : type_of% @OMA.S_mo_127212.main := by exact @OMAAux_S_mo_127212.main_aux
