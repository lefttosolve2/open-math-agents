import OMAReductions.R_arxiv_1804_09847_R1_H1_R1
import Mathlib

/-! Quadratic reciprocity in `𝔽_q[T]` for `q ≡ 1 (mod 4)`.

For a monic irreducible `P`, the norm from `𝔽_q[T]/(P)` to `𝔽_q` of the class of `B` is the
resultant `Res(P, B)` (the conjugates of the root are its Galois images), and an element of a
finite field of odd order is a square iff its norm is a square (Euler's criterion and
`N(x) = x^((q^d - 1)/(q - 1))`). Hence `(B / P) = 1` iff `Res(P, B)` is a square in `𝔽_q`.
Since `Res(P, Q) = ± Res(Q, P)` and `-1` is a square when `q ≡ 1 (mod 4)`, the symbol is
symmetric on monic irreducibles; multiplicativity in the upper argument extends this to all
monic polynomials. -/

namespace OMASolQR

open Polynomial OMA.S_arxiv_1804_09847 UniqueFactorizationMonoid

open scoped Classical

lemma isSquare_iff_norm (K F : Type) [Field K] [Field F] [Fintype K] [Fintype F] [Algebra K F]
    (hK : Fintype.card K % 2 = 1) {x : F} (hx : x ≠ 0) :
    IsSquare x ↔ IsSquare (Algebra.norm K x) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨Algebra.norm K y, map_mul _ _ _⟩
  · intro h
    have hnx : Algebra.norm K x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx
    have hKc : ringChar K ≠ 2 := fun h2 => by
      have := FiniteField.even_card_iff_char_two.1 h2
      omega
    have hcard : Fintype.card F = Fintype.card K ^ Module.finrank K F := Module.card_eq_pow_finrank
    have hFodd : Fintype.card F % 2 = 1 := by
      rw [hcard, Nat.pow_mod, hK]; simp
    have hFc : ringChar F ≠ 2 := fun h2 => by
      have := FiniteField.even_card_iff_char_two.1 h2
      omega
    rw [FiniteField.isSquare_iff hFc hx]
    have h1 := (FiniteField.isSquare_iff hKc hnx).1 h
    have h2 := congrArg (algebraMap K F) h1
    rw [map_pow, FiniteField.algebraMap_norm_eq_pow, map_one, ← pow_mul] at h2
    have hexp : Fintype.card F / 2 =
        (Nat.card F - 1) / (Nat.card K - 1) * (Fintype.card K / 2) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hdvd : Fintype.card K - 1 ∣ Fintype.card F - 1 := by
        rw [hcard]
        simpa using Nat.sub_dvd_pow_sub_pow (Fintype.card K) 1 (Module.finrank K F)
      obtain ⟨M, hM⟩ := hdvd
      have hK1 : 1 < Fintype.card K := Fintype.one_lt_card
      have hKpos : 0 < Fintype.card K - 1 := by omega
      rw [hM, Nat.mul_div_cancel_left _ hKpos]
      obtain ⟨t, ht⟩ : ∃ t, Fintype.card K = 2 * t + 1 := ⟨Fintype.card K / 2, by omega⟩
      rw [ht] at hM ⊢
      have e : (2 * t + 1) / 2 = t := by omega
      rw [e]
      have h3 : Fintype.card F - 1 = 2 * (M * t) := by rw [hM, Nat.add_sub_cancel]; ring
      omega
    rw [hexp]
    exact h2

lemma norm_mk_eq_resultant (K : Type) [Field K] [Finite K] (P : K[X]) [Fact (Irreducible P)]
    (hP : P.Monic) (B : K[X]) :
    Algebra.norm K (AdjoinRoot.mk P B) = resultant P B := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have : Module.Finite K (AdjoinRoot P) := (AdjoinRoot.powerBasis hP0).finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite K
  apply (algebraMap K (AdjoinRoot P)).injective
  rw [Algebra.norm_eq_prod_automorphisms]
  have hroot : ∀ σ : (AdjoinRoot P ≃ₐ[K] AdjoinRoot P),
      (P.map (algebraMap K (AdjoinRoot P))).IsRoot (σ (AdjoinRoot.root P)) := by
    intro σ
    rw [IsRoot.def, eval_map, ← aeval_def]
    have := Polynomial.aeval_algHom_apply (σ : AdjoinRoot P →ₐ[K] AdjoinRoot P)
      (AdjoinRoot.root P) P
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero] at this
    exact this
  have hinj : Function.Injective
      (fun σ : (AdjoinRoot P ≃ₐ[K] AdjoinRoot P) => σ (AdjoinRoot.root P)) := by
    intro σ τ h
    apply AlgEquiv.coe_toAlgHom_injective
    exact AdjoinRoot.algHom_ext h
  have hPm : (P.map (algebraMap K (AdjoinRoot P))).Monic := hP.map _
  have hfact : P.map (algebraMap K (AdjoinRoot P)) =
      ∏ σ : (AdjoinRoot P ≃ₐ[K] AdjoinRoot P), (X - C (σ (AdjoinRoot.root P))) := by
    have hs : (Finset.univ : Finset (AdjoinRoot P ≃ₐ[K] AdjoinRoot P)).val.map
        (fun σ => σ (AdjoinRoot.root P)) ≤ (P.map (algebraMap K (AdjoinRoot P))).roots := by
      rw [Multiset.le_iff_subset (Finset.univ.nodup.map hinj)]
      intro a ha
      obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 ha
      exact (mem_roots hPm.ne_zero).2 (hroot σ)
    have hdvd := (Multiset.prod_X_sub_C_dvd_iff_le_roots hPm.ne_zero _).2 hs
    rw [Multiset.map_map] at hdvd
    have hdvd' : (∏ σ : (AdjoinRoot P ≃ₐ[K] AdjoinRoot P), (X - C (σ (AdjoinRoot.root P))))
        ∣ P.map (algebraMap K (AdjoinRoot P)) := hdvd
    have hmonic : (∏ σ : (AdjoinRoot P ≃ₐ[K] AdjoinRoot P),
        (X - C (σ (AdjoinRoot.root P)))).Monic :=
      monic_prod_of_monic _ _ (fun σ _ => monic_X_sub_C _)
    have hcard : Fintype.card (AdjoinRoot P ≃ₐ[K] AdjoinRoot P) = P.natDegree := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
        (AdjoinRoot.powerBasis hP0).finrank, AdjoinRoot.powerBasis_dim]
    have hdeg : (P.map (algebraMap K (AdjoinRoot P))).natDegree ≤
        (∏ σ : (AdjoinRoot P ≃ₐ[K] AdjoinRoot P), (X - C (σ (AdjoinRoot.root P)))).natDegree := by
      rw [natDegree_prod_of_monic _ _ (fun σ _ => monic_X_sub_C _)]
      simp [natDegree_map, hcard]
    exact eq_of_monic_of_dvd_of_natDegree_le hmonic hPm hdvd' hdeg
  have hres : algebraMap K (AdjoinRoot P) (resultant P B) =
      resultant (P.map (algebraMap K (AdjoinRoot P))) (B.map (algebraMap K (AdjoinRoot P)))
        P.natDegree B.natDegree := (resultant_map_map _ _ _ _ _).symm
  have hdegeq : P.natDegree = (∏ σ : (AdjoinRoot P ≃ₐ[K] AdjoinRoot P),
      (X - C (σ (AdjoinRoot.root P)))).natDegree := by
    rw [← hfact, natDegree_map]
  rw [hres, hdegeq, hfact,
    resultant_prod_left _ _ _ _ (by simp) (natDegree_map_le)]
  refine Finset.prod_congr rfl (fun σ _ => ?_)
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ natDegree_map_le, eval_map, ← aeval_def]
  have := Polynomial.aeval_algHom_apply (σ : AdjoinRoot P →ₐ[K] AdjoinRoot P)
    (AdjoinRoot.root P) B
  rw [AdjoinRoot.aeval_eq] at this
  exact this.symm

lemma exists_iff_isSquare_mk (K : Type) [Field K] (P B : K[X]) :
    (∃ g : K[X], P ∣ g ^ 2 - B) ↔ IsSquare (AdjoinRoot.mk P B) := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨AdjoinRoot.mk P g, ?_⟩
    rw [← map_mul, AdjoinRoot.mk_eq_mk]
    have : B - g * g = -(g ^ 2 - B) := by ring
    rw [this]
    exact (dvd_neg).2 hg
  · rintro ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨g, ?_⟩
    rw [← map_mul, AdjoinRoot.mk_eq_mk] at hy
    have : g ^ 2 - B = -(B - g * g) := by ring
    rw [this]
    exact (dvd_neg).2 hy

lemma exists_square_iff (K : Type) [Field K] [Fintype K] (hK : Fintype.card K % 2 = 1)
    (P : K[X]) (hP : P.Monic) (hPi : Irreducible P) (B : K[X]) (hB : ¬ P ∣ B) :
    (∃ g : K[X], P ∣ g ^ 2 - B) ↔ IsSquare (resultant P B) := by
  have : Fact (Irreducible P) := ⟨hPi⟩
  have : Module.Finite K (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite K
  let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have hx : AdjoinRoot.mk P B ≠ 0 := fun h => hB (AdjoinRoot.mk_eq_zero.1 h)
  rw [← norm_mk_eq_resultant K P hP B, ← isSquare_iff_norm K (AdjoinRoot P) hK hx]
  exact exists_iff_isSquare_mk K P B

lemma rs_symm (K : Type) [Field K] [Fintype K] (hK : Fintype.card K % 4 = 1)
    (P Q : K[X]) (hP : P.Monic) (hQ : Q.Monic) (hPi : Irreducible P) (hQi : Irreducible Q) :
    residueSymbol Q P = residueSymbol P Q := by
  by_cases hPQ : P = Q
  · subst hPQ; rfl
  have h1 : ¬ P ∣ Q := fun h =>
    hPQ (eq_of_monic_of_associated hP hQ (hPi.associated_of_dvd hQi h))
  have h2 : ¬ Q ∣ P := fun h =>
    hPQ (eq_of_monic_of_associated hQ hP (hQi.associated_of_dvd hPi h)).symm
  have hK2 : Fintype.card K % 2 = 1 := by omega
  have hiff : (∃ g : K[X], P ∣ g ^ 2 - Q) ↔ (∃ g : K[X], Q ∣ g ^ 2 - P) := by
    rw [exists_square_iff K hK2 P hP hPi Q h1, exists_square_iff K hK2 Q hQ hQi P h2,
      resultant_comm]
    obtain ⟨i, hi⟩ : IsSquare (-1 : K) := FiniteField.isSquare_neg_one_iff.2 (by omega)
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
    have hu : (-1 : K) ^ (P.natDegree * Q.natDegree) =
        i ^ (P.natDegree * Q.natDegree) * i ^ (P.natDegree * Q.natDegree) := by
      rw [hi, mul_pow]
    have hu0 : i ^ (P.natDegree * Q.natDegree) ≠ 0 := pow_ne_zero _ hi0
    rw [hu]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y / i ^ (P.natDegree * Q.natDegree), ?_⟩
      field_simp
      linear_combination hy
    · rintro ⟨y, hy⟩
      exact ⟨i ^ (P.natDegree * Q.natDegree) * y, by rw [hy]; ring⟩
  unfold residueSymbol
  rw [if_neg h1, if_neg h2]
  by_cases h : ∃ g : K[X], P ∣ g ^ 2 - Q
  · rw [if_pos h, if_pos (hiff.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

lemma exists_hom (K : Type) [Field K] [Fintype K] (P : K[X]) (hP : P.Monic)
    (hPi : Irreducible P) :
    ∃ χ : AdjoinRoot P →* ℤ, ∀ D : K[X], residueSymbol D P = χ (AdjoinRoot.mk P D) := by
  have : Fact (Irreducible P) := ⟨hPi⟩
  have : Module.Finite K (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite K
  let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  refine ⟨(quadraticChar (AdjoinRoot P)).toMonoidHom, fun D => ?_⟩
  show residueSymbol D P = quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P D)
  unfold residueSymbol
  by_cases h : P ∣ D
  · rw [if_pos h, AdjoinRoot.mk_eq_zero.2 h, quadraticChar_zero]
  · rw [if_neg h]
    have hx : AdjoinRoot.mk P D ≠ 0 := fun h' => h (AdjoinRoot.mk_eq_zero.1 h')
    by_cases hs : ∃ g : K[X], P ∣ g ^ 2 - D
    · rw [if_pos hs]
      exact ((quadraticChar_one_iff_isSquare hx).2 ((exists_iff_isSquare_mk K P D).1 hs)).symm
    · rw [if_neg hs]
      exact (quadraticChar_neg_one_iff_not_isSquare.2
        (fun hsq => hs ((exists_iff_isSquare_mk K P D).2 hsq))).symm

end OMASolQR

open OMASolQR Polynomial OMA.S_arxiv_1804_09847 UniqueFactorizationMonoid in
open scoped Classical in
theorem OMA.solution : OMA.R_arxiv_1804_09847_R1_H1_R1.H3 := by
  intro K _ _ hK A B hA hB
  have hfac : ∀ A : K[X], ∀ P ∈ normalizedFactors A, P.Monic ∧ Irreducible P := by
    intro A P hP
    refine ⟨?_, irreducible_of_normalized_factor P hP⟩
    rw [← normalize_normalized_factor P hP]
    exact monic_normalize (irreducible_of_normalized_factor P hP).ne_zero
  have hprod : ∀ A : K[X], A.Monic → (normalizedFactors A).prod = A := by
    intro A hA
    refine eq_of_monic_of_associated ?_ hA (prod_normalizedFactors hA.ne_zero)
    have := monic_multiset_prod_of_monic (normalizedFactors A) id (fun P hP => (hfac A P hP).1)
    simpa using this
  have hexp : ∀ A : K[X], A.Monic → ∀ P : K[X], P.Monic → Irreducible P →
      residueSymbol A P = ((normalizedFactors A).map (fun Q => residueSymbol Q P)).prod := by
    intro A hA P hP hPi
    obtain ⟨χ, hχ⟩ := exists_hom K P hP hPi
    calc residueSymbol A P = χ (AdjoinRoot.mk P (normalizedFactors A).prod) := by
          rw [hprod A hA, hχ]
      _ = ((normalizedFactors A).map (fun Q => χ (AdjoinRoot.mk P Q))).prod := by
          rw [map_multiset_prod, map_multiset_prod, Multiset.map_map]
          rfl
      _ = _ := by
          congr 1
          exact Multiset.map_congr rfl (fun Q _ => (hχ Q).symm)
  have e1 : (normalizedFactors B).map (residueSymbol A) = (normalizedFactors B).map
      (fun P => ((normalizedFactors A).map (fun Q => residueSymbol Q P)).prod) :=
    Multiset.map_congr rfl (fun P hP => hexp A hA P (hfac B P hP).1 (hfac B P hP).2)
  have e2 : (normalizedFactors A).map (residueSymbol B) = (normalizedFactors A).map
      (fun Q => ((normalizedFactors B).map (fun P => residueSymbol Q P)).prod) := by
    refine Multiset.map_congr rfl (fun Q hQ => ?_)
    rw [hexp B hB Q (hfac A Q hQ).1 (hfac A Q hQ).2]
    congr 1
    refine Multiset.map_congr rfl (fun P hP => ?_)
    exact (rs_symm K hK P Q (hfac B P hP).1 (hfac A Q hQ).1 (hfac B P hP).2 (hfac A Q hQ).2).symm
  unfold chi
  rw [e1, e2, Multiset.prod_map_prod_map]
