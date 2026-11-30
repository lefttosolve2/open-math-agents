import OMAStatements.S_arxiv_2407_16000

open Polynomial

namespace OMA.Nil

theorem ident {R : Type} [CommRing R] (a : R) (d : ℕ) (ha : a ^ d = 0) :
    (X + C a) * OMA.S_arxiv_2407_16000.geometricFactor a d = (X : Polynomial R) ^ d := by
  unfold OMA.S_arxiv_2407_16000.geometricFactor
  have h := Commute.geom_sum₂_mul (Commute.all (X : Polynomial R) (C (-a))) d
  have h2 : (C (-a) : Polynomial R) ^ d = 0 := by
    rw [← C_pow, neg_pow, ha, mul_zero, C_0]
  rw [h2, sub_zero] at h
  rw [mul_comm, ← h]
  congr 1
  rw [C_neg, sub_neg_eq_add]

theorem helper (R : Type) [CommRing R] [Nontrivial R] (a : R) (d : ℕ) (hd : 2 ≤ d) (ha : a ^ d = 0) :
    (Ideal.Quotient.mk (Ideal.span ({(X : Polynomial R) ^ d} : Set (Polynomial R)))) (X + C a) ≠ 0 ∧
    (Ideal.Quotient.mk (Ideal.span ({(X : Polynomial R) ^ d} : Set (Polynomial R))))
      (OMA.S_arxiv_2407_16000.geometricFactor a d) ≠ 0 ∧
    (∀ u, (Ideal.Quotient.mk (Ideal.span ({(X : Polynomial R) ^ d} : Set (Polynomial R)))) (X + C a) * u = 0 ↔
      (Ideal.Quotient.mk (Ideal.span ({(X : Polynomial R) ^ d} : Set (Polynomial R))))
        (OMA.S_arxiv_2407_16000.geometricFactor a d) ∣ u) ∧
    (∀ u, (Ideal.Quotient.mk (Ideal.span ({(X : Polynomial R) ^ d} : Set (Polynomial R))))
        (OMA.S_arxiv_2407_16000.geometricFactor a d) * u = 0 ↔
      (Ideal.Quotient.mk (Ideal.span ({(X : Polynomial R) ^ d} : Set (Polynomial R)))) (X + C a) ∣ u) := by
  have hid := ident a d ha
  have hLm : (X + C a : Polynomial R).Monic := monic_X_add_C a
  have hQm : (OMA.S_arxiv_2407_16000.geometricFactor a d).Monic := by
    apply Monic.of_mul_monic_left hLm
    rw [hid]
    exact monic_X_pow d
  have hdeg : (OMA.S_arxiv_2407_16000.geometricFactor a d).natDegree + 1 = d := by
    have h1 := congrArg natDegree hid
    rw [hLm.natDegree_mul hQm, natDegree_X_add_C, natDegree_X_pow] at h1
    omega
  have hzero : ∀ U : Polynomial R,
      (Ideal.Quotient.mk (Ideal.span ({(X : Polynomial R) ^ d} : Set (Polynomial R)))) U = 0 ↔
        (X : Polynomial R) ^ d ∣ U := by
    intro U
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hLQ : (Ideal.Quotient.mk (Ideal.span ({(X : Polynomial R) ^ d} : Set (Polynomial R)))) (X + C a) *
      (Ideal.Quotient.mk (Ideal.span ({(X : Polynomial R) ^ d} : Set (Polynomial R))))
        (OMA.S_arxiv_2407_16000.geometricFactor a d) = 0 := by
    rw [← map_mul, hid, hzero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ne, hzero]
    apply (monic_X_pow d).not_dvd_of_natDegree_lt hLm.ne_zero
    rw [natDegree_X_add_C, natDegree_X_pow]
    omega
  · rw [Ne, hzero]
    apply (monic_X_pow d).not_dvd_of_natDegree_lt hQm.ne_zero
    rw [natDegree_X_pow]
    omega
  · intro u
    obtain ⟨U, rfl⟩ := Ideal.Quotient.mk_surjective u
    constructor
    · intro h
      rw [← map_mul, hzero] at h
      obtain ⟨V, hV⟩ := h
      rw [← hid, mul_assoc] at hV
      have hU := hLm.isRegular.left hV
      rw [hU, map_mul]
      exact Dvd.intro _ rfl
    · rintro ⟨w, hw⟩
      rw [hw, ← mul_assoc, hLQ, zero_mul]
  · intro u
    obtain ⟨U, rfl⟩ := Ideal.Quotient.mk_surjective u
    constructor
    · intro h
      rw [← map_mul, hzero] at h
      obtain ⟨V, hV⟩ := h
      rw [← hid, mul_comm (X + C a), mul_assoc] at hV
      have hU := hQm.isRegular.left hV
      rw [hU, map_mul]
      exact Dvd.intro _ rfl
    · rintro ⟨w, hw⟩
      rw [hw, ← mul_assoc, mul_comm _ ((Ideal.Quotient.mk _) (X + C a)), hLQ, zero_mul]

end OMA.Nil

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_16000.main := by
  intro R _ _ a d hd ha
  exact OMA.Nil.helper R a d hd ha
