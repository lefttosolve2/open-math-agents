import OMAStatements.S_mo_294964
import Mathlib

-- Problem: mo-294964
-- Upstream: https://mathoverflow.net/questions/294964
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_294964

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_294964

universe u

lemma bot_cover_iff {X : Scheme.{u}} (W : X.Etale) :
    (⊥ : Sieve W) ∈ X.smallEtaleTopology W ↔ IsEmpty W.left := by
  let Z : Empty → X.Etale := Empty.elim
  let g : ∀ i, Z i ⟶ W := fun i => i.elim
  have h : Sieve.ofArrows Z g = ⊥ := by
    apply le_antisymm _ bot_le
    intro Y f hf
    obtain ⟨i, _, _⟩ := Sieve.ofArrows.exists hf
    exact i.elim
  rw [← h, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  simp only [Set.iUnion_of_empty]
  constructor
  · intro e
    exact ⟨fun x => Set.notMem_empty x (e.symm ▸ Set.mem_univ x)⟩
  · intro e
    exact Set.eq_univ_of_forall fun x => e.elim x

lemma empty_ample (Y : Scheme.{u}) [IsEmpty Y] : HasAmpleLineBundle Y := by
  refine ⟨inferInstance, structureModule Y, ?_, ?_⟩
  · intro x
    exact isEmptyElim x
  · intro x
    exact isEmptyElim x

lemma counterexample
    (h : ∀ (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) (f : X ⟶ padicBase p)
      [LocallyOfFiniteType f] [QuasiCompact f],
    FlatCompletion f → HasAmpleLineBundle (specialFiber f) →
    (completionOnEtale f).IsEquivalence ∧
      ∀ (U : X.Etale) (S : Sieve U),
        S ∈ X.smallEtaleTopology U ↔
          S.functorPushforward (completionOnEtale f) ∈
            (specialFiber f).smallEtaleTopology ((completionOnEtale f).obj U)) : False := by
  let hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ_[2])
  let a : R := 2
  let V : (padicBase 2 : Scheme.{u}).Opens := PrimeSpectrum.basicOpen a
  let X : Scheme.{u} := V.toScheme
  let f : X ⟶ padicBase 2 := V.ι
  have : LocallyOfFiniteType f := inferInstanceAs (LocallyOfFiniteType V.ι)
  have : IsAffine X := IsAffineOpen.Spec_basicOpen a
  have : IsAffine (padicBase 2 : Scheme.{u}) := inferInstanceAs (IsAffine (Spec R))
  have : QuasiCompact f := inferInstance
  have : Flat f := inferInstanceAs (Flat V.ι)
  have hf : FlatCompletion f := fun n => inferInstance
  have he : IsEmpty (specialFiber f) := by
    apply Scheme.isEmpty_pullback
    rw [show Set.range f = (V : Set (padicBase 2)) from V.range_ι]
    rw [Set.disjoint_right]
    rintro _ ⟨x, rfl⟩ hx
    change a ∉ (PrimeSpectrum.comap (PadicInt.toZMod (p := 2)).ulift x).asIdeal at hx
    apply hx
    change (PadicInt.toZMod (p := 2)).ulift a ∈ x.asIdeal
    have hz : (PadicInt.toZMod (p := 2)).ulift a = 0 := by
      change ULift.up (PadicInt.toZMod (p := 2) (2 : ℤ_[2])) = _
      exact congrArg ULift.up ((map_natCast (PadicInt.toZMod (p := 2)) 2).trans (ZMod.natCast_self 2))
    rw [hz]
    exact x.asIdeal.zero_mem
  let U : X.Etale := Scheme.Etale.mk (𝟙 X)
  have : IsEmpty (((completionOnEtale f).obj U).left) :=
    ⟨fun x => he.elim (((completionOnEtale f).obj U).hom x)⟩
  have hb := (h 2 X f hf (empty_ample _)).2 U ⊥
  rw [Sieve.functorPushforward_bot] at hb
  have hempty : IsEmpty U.left := (bot_cover_iff U).mp
    (hb.mpr ((bot_cover_iff _).mpr inferInstance))
  let x : PrimeSpectrum R :=
    PrimeSpectrum.comap (ULift.ringEquiv : ULift.{u} ℤ_[2] ≃+* ℤ_[2]).toRingHom
      ⟨⊥, inferInstance⟩
  have hx : x ∈ V := by
    change (2 : ℤ_[2]) ∉ (⊥ : Ideal ℤ_[2])
    rw [Ideal.mem_bot]
    exact two_ne_zero
  exact hempty.elim (⟨x, hx⟩ : V)

end OMA.Aux_mo_294964

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294964.main) := by
  intro h
  exact OMA.Aux_mo_294964.counterexample h
