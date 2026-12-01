import OMAStatements.S_mo_121509
import Mathlib

namespace OMA.MO121509
open OMA.S_mo_121509 Topology

/-- open sets of the flat topology are stable under specialization -/
lemma up' {R : Type} [CommRing R] (O : Set (PrimeSpectrum R))
    (hO' : TopologicalSpace.GenerateOpen {s | ∃ f : R, s = PrimeSpectrum.zeroLocus {f}} O) :
    ∀ p q : PrimeSpectrum R, p ≤ q → p ∈ O → q ∈ O := by
  induction hO' with
  | basic s hs =>
    obtain ⟨f, rfl⟩ := hs
    intro p q hpq hp
    rw [PrimeSpectrum.mem_zeroLocus] at hp ⊢
    exact hp.trans hpq
  | univ => intro p q _ _; exact Set.mem_univ q
  | inter s t _ _ ihs iht =>
    intro p q hpq hp
    exact ⟨ihs p q hpq hp.1, iht p q hpq hp.2⟩
  | sUnion F _ ih =>
    intro p q hpq hp
    obtain ⟨s, hs, hps⟩ := hp
    exact ⟨s, hs, ih s hs p q hpq hps⟩

lemma up {R : Type} [CommRing R] (O : Set (PrimeSpectrum R)) (hO : IsOpen[flatTopology R] O) :
    ∀ p q : PrimeSpectrum R, p ≤ q → p ∈ O → q ∈ O := up' O hO

/-- the generic point of `Spec ℤ` -/
def b : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩

/-- the point `(2)` of `Spec ℤ` -/
def two : PrimeSpectrum ℤ :=
  ⟨Ideal.span {2}, (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two⟩

end OMA.MO121509

open OMA.MO121509 OMA.S_mo_121509 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121509.main) := by
  intro h
  have hopen := h ℤ {b} (by
    intro P hP
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
    rintro _ ⟨Q, -, rfl⟩
    rw [Set.mem_singleton_iff] at hP ⊢
    apply PrimeSpectrum.ext
    have h1 : (PrimeSpectrum.comap (algebraMap ℤ (Localization.AtPrime P.asIdeal)) Q).asIdeal
        ≤ P.asIdeal := by
      rw [PrimeSpectrum.comap_asIdeal]
      calc Ideal.comap (algebraMap ℤ (Localization.AtPrime P.asIdeal)) Q.asIdeal
          ≤ Ideal.comap (algebraMap ℤ (Localization.AtPrime P.asIdeal))
              (IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal)) :=
            Ideal.comap_mono (IsLocalRing.le_maximalIdeal Q.2.ne_top)
        _ = P.asIdeal := Localization.AtPrime.comap_maximalIdeal
    have h2 : P.asIdeal ≤ (⊥ : Ideal ℤ) := by rw [hP]; exact le_rfl
    show _ = (⊥ : Ideal ℤ)
    exact le_antisymm (h1.trans h2) bot_le)
  have h2 : two ∈ ({b} : Set (PrimeSpectrum ℤ)) :=
    up {b} hopen b two (by show (⊥ : Ideal ℤ) ≤ _; exact bot_le) rfl
  have h3 : Ideal.span {(2 : ℤ)} = ⊥ := congrArg PrimeSpectrum.asIdeal h2
  rw [Ideal.span_singleton_eq_bot] at h3
  norm_num at h3
