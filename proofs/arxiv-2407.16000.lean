import OMAStatements.S_arxiv_2407_16000

open Polynomial OMA.S_arxiv_2407_16000

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_16000.main := by
  intro R _ _ a d hd ha
  let P : Polynomial R := X + C a
  let Q := geometricFactor a d
  let I := Ideal.span ({(X : Polynomial R) ^ d} : Set (Polynomial R))
  let q := Ideal.Quotient.mk I
  change q P ≠ 0 ∧ q Q ≠ 0 ∧ (∀ u, q P * u = 0 ↔ q Q ∣ u) ∧
    (∀ u, q Q * u = 0 ↔ q P ∣ u)
  have hmult : P * Q = X ^ d := by
    have h := (Commute.all (X : Polynomial R) (C (-a))).mul_geom_sum₂ d
    have hz : (-C a) ^ d = (0 : R[X]) := by
      rw [← map_neg, ← map_pow, neg_pow, ha, mul_zero, map_zero]
    simpa only [P, Q, geometricFactor, map_neg, sub_neg_eq_add, hz, sub_zero] using h
  have hP : P.Monic := monic_X_add_C a
  have hX : ((X : Polynomial R) ^ d).Monic := monic_X.pow d
  have hQ : Q.Monic := hP.of_mul_monic_left (hmult ▸ hX)
  have dP : P.natDegree = 1 := natDegree_X_add_C a
  have dQ : Q.natDegree < d := by
    have h := hP.natDegree_mul' hQ.ne_zero
    rw [hmult, natDegree_X_pow, dP] at h
    omega
  have nonzero (f : Polynomial R) (hf : f.Monic) (hfd : f.natDegree < d) : q f ≠ 0 := by
    intro hz
    have hm : f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hz
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hm
    have hn : r ≠ 0 := by
      rintro rfl
      exact hf.ne_zero (by simpa using hr)
    rw [hr, hX.natDegree_mul' hn, natDegree_X_pow] at hfd
    omega
  have annihilator (f g : Polynomial R) (hf : f.Monic) (hfg : f * g = X ^ d) (u : R[X] ⧸ I) :
      q f * u = 0 ↔ q g ∣ u := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective u
    constructor
    · intro hz
      have hm : f * b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rwa [map_mul])
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hm
      have he : b = g * r := by
        apply hf.isRegular.1
        change f * b = f * (g * r)
        rwa [← mul_assoc, hfg]
      exact ⟨q r, by rw [he, map_mul]⟩
    · rintro ⟨c, hc⟩
      rw [hc, ← mul_assoc, ← map_mul, hfg]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_mul]
  exact ⟨nonzero P hP (by omega), nonzero Q hQ dQ,
    annihilator P Q hP hmult, annihilator Q P hQ ((mul_comm Q P).trans hmult)⟩
