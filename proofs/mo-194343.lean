import OMAStatements.S_mo_194343

open OMA.S_mo_194343 Ideal
open scoped NumberField

private theorem prime_dvd_norm {K : Type} [Field K] [NumberField K]
    {l : ℕ} (hl : l.Prime) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
    (hunder : P.under ℤ = Ideal.span ({(l : ℤ)} : Set ℤ)) {a : 𝓞 K} (ha : a ∈ P) :
    l ∣ (Algebra.norm ℤ a).natAbs := by
  have hlP : (l : 𝓞 K) ∈ P := by
    have h : (l : ℤ) ∈ P.under ℤ := hunder ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa [Ideal.mem_under] using h
  have hP₀ : P ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hlP
    exact hl.ne_zero hlP
  let : P.IsMaximal := hP.isMaximal hP₀
  obtain ⟨q, n, hn, hq, _, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hq' : (q : ℤ) ∈ P.under ℤ := by simpa [Ideal.mem_under] using hq
  rw [hunder, Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at hq'
  rw [← Ideal.absNorm_span_singleton]
  exact (hnorm ▸ hq'.pow hn.ne').trans
    (Ideal.absNorm_dvd_absNorm_of_le ((P.span_singleton_le_iff_mem).mpr ha))

theorem OMA.solution : type_of% @OMA.S_mo_194343.main := by
  classical
  intro p hp _ K _ _ _ z hz
  constructor
  · intro l hl
    have hprime : Prime l := Nat.prime_iff.mp hl
    unfold Occurs normProduct
    rw [hprime.dvd_finsetProd_iff]
    constructor
    · rintro ⟨I, hI, P, hP, hunder, hmem⟩
      exact ⟨I, by simpa, prime_dvd_norm hl hP hunder hmem⟩
    · rintro ⟨I, hI, hdiv⟩
      have hd : l ∣ (Ideal.span {rootSum z I}).absNorm := by simpa using hdiv
      obtain ⟨P, hP, hunder, hPdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hl _ hd
      exact ⟨I, by simpa using hI, P, hP.isPrime, hunder,
        (P.span_singleton_le_iff_mem).mp (Ideal.dvd_iff_le.mp hPdiv)⟩
  · rintro ⟨I, hI, P, hP, hunder, hmem⟩
    let : P.IsPrime := hP
    let S := 𝓞 K ⧸ P
    let f : 𝓞 K →+* S := Ideal.Quotient.mk P
    let : Fact p.Prime := ⟨hp⟩
    let : CharP S p := ⟨fun n => by
      rw [← map_natCast f, Ideal.Quotient.eq_zero_iff_mem]
      have hmem : (n : ℤ) ∈ P.under ℤ ↔ (n : 𝓞 K) ∈ P := by
        rw [Ideal.mem_under, map_natCast]
      rw [← hmem, hunder, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]⟩
    have hz1 : f z = 1 := by
      have he : (f z - 1) ^ p = 0 := by
        rw [sub_pow_char, one_pow, ← map_pow, hz.pow_eq_one, map_one, sub_self]
      exact sub_eq_zero.mp ((pow_eq_zero_iff'.mp he).1)
    have hcard : (I.card : S) = 0 := by
      have he : f (rootSum z I) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      simpa [rootSum, map_sum, map_pow, hz1] using he
    have hpos : 0 < I.card := by
      by_contra! h
      have hz : I = ∅ := Finset.card_eq_zero.mp (by omega)
      exact hI (by simp [rootSum, hz])
    have hlt : I.card < p := by
      have hle := Finset.card_le_univ I
      simp only [Fintype.card_fin] at hle
      omega
    exact (not_le.mpr hlt) (Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff S p I.card).mp hcard))
