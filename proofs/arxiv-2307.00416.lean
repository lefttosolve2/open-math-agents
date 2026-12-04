import OMAStatements.S_arxiv_2307_00416
import Mathlib

open OMA.S_arxiv_2307_00416

theorem thick_spec {S : Type*} [CommRing S] [IsNoetherianRing S] (J : Ideal S) :
    J.radical ^ thickness J ≤ J := by
  unfold thickness
  classical
  exact Nat.find_spec (J.exists_radical_pow_le_of_fg J.radical.fg_of_isNoetherianRing)

theorem thick_min {S : Type*} [CommRing S] [IsNoetherianRing S] (J : Ideal S) (m : ℕ)
    (h : J.radical ^ m ≤ J) : thickness J ≤ m := by
  unfold thickness
  classical
  exact Nat.find_min' (J.exists_radical_pow_le_of_fg J.radical.fg_of_isNoetherianRing) h

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00416.main := by
  intro R _ _ I
  have hloc : ∀ P : {P : Ideal R // P.IsMaximal}, localThickness I P ≤ thickness I := by
    intro P
    haveI : P.val.IsPrime := P.property.isPrime
    unfold localThickness
    apply thick_min
    rw [← IsLocalization.map_radical P.val.primeCompl (Localization.AtPrime P.val) I,
      ← Ideal.map_pow]
    exact Ideal.map_mono (thick_spec I)
  have hbdd : BddAbove (Set.range (localThickness I)) := by
    refine ⟨thickness I, ?_⟩
    rintro _ ⟨Q, rfl⟩
    exact hloc Q
  apply le_antisymm
  · apply thick_min
    apply Ideal.le_of_localization_maximal
    intro P hP
    have hle : localThickness I ⟨P, hP⟩ ≤ ⨆ Q, localThickness I Q := le_ciSup hbdd ⟨P, hP⟩
    have hs : (I.map (algebraMap R (Localization.AtPrime P))).radical ^
        localThickness I ⟨P, hP⟩ ≤ I.map (algebraMap R (Localization.AtPrime P)) := by
      unfold localThickness
      exact thick_spec _
    rw [Ideal.map_pow, IsLocalization.map_radical P.primeCompl (Localization.AtPrime P) I]
    exact (Ideal.pow_le_pow_right hle).trans hs
  · exact ciSup_le' hloc
