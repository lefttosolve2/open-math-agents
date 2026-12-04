import OMAStatements.S_mo_194343
import Mathlib

open scoped NumberField

namespace OMA.S_mo_194343.Pf

theorem occ_iff {K : Type} [Field K] [NumberField K] (a : 𝓞 K) (l : ℕ) (hl : l.Prime) :
    (∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.under ℤ = Ideal.span ({(l : ℤ)} : Set ℤ) ∧ a ∈ P) ↔
      l ∣ (Algebra.norm ℤ a).natAbs := by
  constructor
  · rintro ⟨P, hP, hund, haP⟩
    have hlP : ((l : ℤ) : 𝓞 K) ∈ P := by
      have : (l : ℤ) ∈ P.under ℤ := by rw [hund]; exact Ideal.mem_span_singleton_self _
      simpa [Ideal.under, Ideal.mem_comap] using this
    have hPne : P ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot] at hlP
      have : ((l : ℤ) : 𝓞 K) ≠ 0 := by
        simp only [Int.cast_natCast, ne_eq, Nat.cast_eq_zero]; exact hl.ne_zero
      exact this hlP
    have : P.IsMaximal := hP.isMaximal hPne
    obtain ⟨q, n, hn, hqP, hq, H⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have hq_under : (q : ℤ) ∈ P.under ℤ := by
      simpa [Ideal.under, Ideal.mem_comap] using hqP
    rw [hund, Ideal.mem_span_singleton] at hq_under
    have hlq : l ∣ q := by exact_mod_cast hq_under
    have hlq' : l = q := (Nat.prime_dvd_prime_iff_eq hl hq).mp hlq
    have h1 : Ideal.absNorm P ∣ Ideal.absNorm (Ideal.span ({a} : Set (𝓞 K))) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr haP)
    rw [Ideal.absNorm_span_singleton, H] at h1
    rw [hlq']
    exact (dvd_pow_self q hn.ne').trans h1
  · intro h
    rw [← Ideal.absNorm_span_singleton] at h
    obtain ⟨P, hPm, hund, hdvd⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hl _ h
    refine ⟨P, hPm.isPrime, hund, ?_⟩
    exact (Ideal.span_singleton_le_iff_mem P).mp (Ideal.le_of_dvd hdvd)

theorem not_occ_p {K : Type} [Field K] [NumberField K] (p : ℕ) (hp : p.Prime)
    (z : 𝓞 K) (hz : IsPrimitiveRoot z p) : ¬ Occurs (p := p) z p := by
  rintro ⟨I, hI, P, hP, hund, hmem⟩
  have hpP : ((p : ℤ) : 𝓞 K) ∈ P := by
    have : (p : ℤ) ∈ P.under ℤ := by rw [hund]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using this
  have : Nontrivial (𝓞 K ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
  have hp0 : ((p : ℕ) : 𝓞 K ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    simpa using hpP
  have : CharP (𝓞 K ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
  have : Fact p.Prime := ⟨hp⟩
  set w := Ideal.Quotient.mk P z with hw
  have hw1 : w = 1 := by
    have h1 : (w - 1) ^ p = 0 := by
      rw [sub_pow_char, one_pow, hw, ← map_pow, hz.pow_eq_one, map_one, sub_self]
    have := pow_eq_zero_iff (n := p) hp.ne_zero |>.mp h1
    exact sub_eq_zero.mp this
  have hsum : Ideal.Quotient.mk P (rootSum z I) = (I.card : 𝓞 K ⧸ P) := by
    simp [rootSum, map_sum, ← hw, hw1]
  have hcard0 : ((I.card : ℕ) : 𝓞 K ⧸ P) = 0 := by
    rw [← hsum, Ideal.Quotient.eq_zero_iff_mem]; exact hmem
  have hIne : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hI (by simp [rootSum])
  have hdvd : p ∣ I.card := (CharP.cast_eq_zero_iff (𝓞 K ⧸ P) p _).mp hcard0
  have hle : I.card ≤ p - 1 := by
    simpa using Finset.card_le_univ I
  have hpos : 0 < I.card := Finset.card_pos.mpr hIne
  have := Nat.le_of_dvd hpos hdvd
  omega

end OMA.S_mo_194343.Pf

open OMA.S_mo_194343 OMA.S_mo_194343.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_194343.main := by
  intro p hp _ K _ _ _ z hz
  refine ⟨?_, not_occ_p p hp z hz⟩
  intro l hl
  classical
  unfold Occurs normProduct
  rw [Prime.dvd_finsetProd_iff hl.prime]
  constructor
  · rintro ⟨I, hI, P, hP, hund, hmem⟩
    exact ⟨I, by simpa using hI, (occ_iff _ l hl).mp ⟨P, hP, hund, hmem⟩⟩
  · rintro ⟨I, hI, hdvd⟩
    have hI' : rootSum z I ≠ 0 := by simpa using hI
    obtain ⟨P, hP, hund, hmem⟩ := (occ_iff _ l hl).mpr hdvd
    exact ⟨I, hI', P, hP, hund, hmem⟩
