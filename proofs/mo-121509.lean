import OMAStatements.S_mo_121509
import Mathlib

namespace D8Flat
open Topology
open OMA.S_mo_121509
noncomputable section
lemma generic_transfer {R : Type} [CommRing R] (p q : PrimeSpectrum R)
    (hp : p.asIdeal=⊥) (s : Set (PrimeSpectrum R)) (hs : IsOpen[flatTopology R] s) :
    p ∈ s → q ∈ s := by
  change TopologicalSpace.GenerateOpen {s | ∃ f : R,s=PrimeSpectrum.zeroLocus {f}} s at hs
  induction hs with
  | basic s hs =>
    obtain ⟨f,rfl⟩ := hs
    intro hf
    have hz : f=0 := by
      have hh : f ∈ p.asIdeal := hf (by simp)
      simpa [hp] using hh
    subst f
    simp [PrimeSpectrum.zeroLocus_singleton_zero]
  | univ => simp
  | inter s t hs ht ihs iht =>
    rintro ⟨hps,hpt⟩
    exact ⟨ihs hps,iht hpt⟩
  | sUnion S hS ih =>
    rintro ⟨s,hs,hps⟩
    exact ⟨s,hs,ih s hs hps⟩
noncomputable def genericPt : PrimeSpectrum ℤ := ⟨⊥,inferInstance⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
noncomputable def twoPt : PrimeSpectrum ℤ :=
  PrimeSpectrum.comap (Int.castRingHom (ZMod 2)) ⟨⊥,inferInstance⟩
lemma two_ne : twoPt ≠ genericPt := by
  intro he
  have hm : (2 : ℤ) ∈ twoPt.asIdeal := by
    change (Int.castRingHom (ZMod 2)) 2 ∈ (⊥ : Ideal (ZMod 2))
    change (2 : ZMod 2)=0
    decide +kernel
  rw [he] at hm
  norm_num [genericPt] at hm
lemma local_image (Q : PrimeSpectrum (Localization.AtPrime genericPt.asIdeal)) :
    PrimeSpectrum.comap (algebraMap ℤ (Localization.AtPrime genericPt.asIdeal)) Q=genericPt := by
  apply PrimeSpectrum.ext
  apply le_antisymm
  · change Q.asIdeal.under ℤ ≤ genericPt.asIdeal
    calc
      Q.asIdeal.under ℤ ≤ (IsLocalRing.maximalIdeal
          (Localization.AtPrime genericPt.asIdeal)).under ℤ :=
        Ideal.comap_mono (IsLocalRing.le_maximalIdeal Q.isPrime.ne_top)
      _=genericPt.asIdeal := Localization.AtPrime.under_maximalIdeal
  · exact bot_le
lemma full : ¬ (type_of% @OMA.S_mo_121509.main) := by
  intro h
  have ho := h ℤ ({genericPt} : Set (PrimeSpectrum ℤ)) (by
    intro P hP
    obtain rfl : P=genericPt := Set.mem_singleton_iff.mp hP
    refine ⟨Set.univ,isOpen_univ,Set.mem_univ _,?_⟩
    rintro x ⟨Q,_,rfl⟩
    exact Set.mem_singleton_iff.mpr (local_image Q))
  have hh := generic_transfer genericPt twoPt rfl {genericPt} ho (Set.mem_singleton _)
  exact two_ne (Set.mem_singleton_iff.mp hh)
end
end D8Flat


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121509.main) := D8Flat.full
