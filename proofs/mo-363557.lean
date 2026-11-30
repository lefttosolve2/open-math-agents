import OMAStatements.S_mo_363557
import Mathlib

namespace OMA.Sol363557
open AlgebraicGeometry CategoryTheory OMA.S_mo_363557

universe u

noncomputable def pb (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] :
    Subring (PowerSeries k × WittVector p k) :=
  RingHom.eqLocus
    ((PowerSeries.constantCoeff (R := k)).comp (RingHom.fst (PowerSeries k) (WittVector p k)))
    ((WittVector.constantCoeff (p := p) (R := k)).comp (RingHom.snd (PowerSeries k) (WittVector p k)))

theorem main_aux :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [IsAlgClosed k],
    ¬ ∀ (M : Scheme.{u}) (B : point (PowerSeries k) M) (C : point (WittVector p k) M),
      specialize PowerSeries.constantCoeff B = specialize WittVector.constantCoeff C →
      ∃ D : point (PowerSeries (WittVector p k)) M,
        specialize (PowerSeries.map WittVector.constantCoeff) D = B ∧
        specialize PowerSeries.constantCoeff D = C := by
  intro p hp k _ _ _ H
  let f1 : pb p k →+* PowerSeries k := (RingHom.fst _ _).comp (pb p k).subtype
  let f2 : pb p k →+* WittVector p k := (RingHom.snd _ _).comp (pb p k).subtype
  have hc : ∀ x : pb p k, PowerSeries.constantCoeff (f1 x) = WittVector.constantCoeff (f2 x) :=
    fun x => x.2
  obtain ⟨D, hD1, hD2⟩ := H (Spec (CommRingCat.of (pb p k)))
    (Spec.map (CommRingCat.ofHom f1)) (Spec.map (CommRingCat.ofHom f2)) (by
      simp only [specialize, ← Spec.map_comp]
      congr 1
      ext x
      exact hc x)
  obtain ⟨φ, rfl⟩ := Spec.map_surjective D
  simp only [specialize, ← Spec.map_comp] at hD1 hD2
  have e1 := Spec.map_injective hD1
  have e2 := Spec.map_injective hD2
  have e1' : ∀ x, PowerSeries.map WittVector.constantCoeff (φ.hom x) = f1 x := by
    intro x
    have := congrArg (fun g => g.hom x) e1
    simpa using this
  have e2' : ∀ x, PowerSeries.constantCoeff (φ.hom x) = f2 x := by
    intro x
    have := congrArg (fun g => g.hom x) e2
    simpa using this
  let a : pb p k := ⟨(PowerSeries.X, 0), by
    show PowerSeries.constantCoeff (PowerSeries.X : PowerSeries k) = WittVector.constantCoeff (0 : WittVector p k)
    simp⟩
  let b : pb p k := ⟨(0, WittVector.verschiebung (1 : WittVector p k)), by
    show PowerSeries.constantCoeff (0 : PowerSeries k) = WittVector.constantCoeff (WittVector.verschiebung (1 : WittVector p k))
    simp [WittVector.verschiebung_coeff_zero]⟩
  have hab : a * b = 0 := by
    ext <;> simp [a, b]
  have hprod : φ.hom a * φ.hom b = 0 := by
    rw [← map_mul, hab, map_zero]
  have ha : φ.hom a ≠ 0 := by
    intro h
    have := e1' a
    rw [h, map_zero] at this
    have h2 : f1 a = PowerSeries.X := rfl
    rw [h2] at this
    exact PowerSeries.X_ne_zero this.symm
  have hb : φ.hom b ≠ 0 := by
    intro h
    have := e2' b
    rw [h, map_zero] at this
    have h2 : f2 b = WittVector.verschiebung (1 : WittVector p k) := rfl
    rw [h2] at this
    have h3 := congrArg (fun w => w.coeff 1) this
    simp [WittVector.verschiebung_coeff_succ] at h3
  rcases mul_eq_zero.mp hprod with h | h
  · exact ha h
  · exact hb h

end OMA.Sol363557

theorem OMA.solution : type_of% @OMA.S_mo_363557.main := @OMA.Sol363557.main_aux
