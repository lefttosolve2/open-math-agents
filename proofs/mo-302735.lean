import OMAStatements.S_mo_302735
import Mathlib

namespace OMA.S_mo_302735

universe v

noncomputable def phi {ι : Type v} (N : Submodule ℤ (Free ι)) :
    stabilizer N →+* Module.End ℤ (Free ι ⧸ N) where
  toFun f := N.mapQ N (f : Module.End ℤ (Free ι)) (fun x hx => f.2 x hx)
  map_one' := by
    ext x
    simp
  map_mul' f g := by
    ext x
    simp
  map_zero' := by
    ext x
    simp
  map_add' f g := by
    ext x
    simp

theorem phi_mk {ι : Type v} (N : Submodule ℤ (Free ι)) (f : stabilizer N) (x : Free ι) :
    phi N f (Submodule.Quotient.mk x) = Submodule.Quotient.mk ((f : Module.End ℤ (Free ι)) x) :=
  rfl

theorem phi_eq_zero_iff {ι : Type v} (N : Submodule ℤ (Free ι)) (f : stabilizer N) :
    phi N f = 0 ↔ ∀ x, (f : Module.End ℤ (Free ι)) x ∈ N := by
  constructor
  · intro h x
    have h1 := phi_mk N f x
    rw [h] at h1
    have h2 : (Submodule.Quotient.mk ((f : Module.End ℤ (Free ι)) x) : Free ι ⧸ N) = 0 := by
      rw [← h1]; rfl
    exact (Submodule.Quotient.mk_eq_zero N).1 h2
  · intro h
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N y
    rw [phi_mk]
    exact (Submodule.Quotient.mk_eq_zero N).2 (h x)

theorem phi_surjective {ι : Type v} (N : Submodule ℤ (Free ι)) :
    Function.Surjective (phi N) := by
  intro g
  obtain ⟨h, hh⟩ := Module.projective_lifting_property N.mkQ (g ∘ₗ N.mkQ)
    (Submodule.mkQ_surjective N)
  have hmem : h ∈ stabilizer N := by
    intro x hx
    have h1 : N.mkQ (h x) = g (N.mkQ x) := by
      have := congrArg (fun k => k x) hh
      simpa using this
    have h2 : N.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N).2 hx
    rw [h2, map_zero] at h1
    exact (Submodule.Quotient.mk_eq_zero N).1 h1
  refine ⟨⟨h, hmem⟩, ?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N y
  rw [phi_mk]
  have := congrArg (fun k => k x) hh
  simpa using this

theorem core {ι : Type v} (N : Submodule ℤ (Free ι)) (I : Ideal (stabilizer N))
    [I.IsTwoSided] (hI : ∀ f : stabilizer N, f ∈ I ↔ ∀ x, (f : Module.End ℤ (Free ι)) x ∈ N) :
    Nonempty ((stabilizer N ⧸ I) ≃+* AddMonoid.End (Free ι ⧸ N)) := by
  have hker : I = RingHom.ker (phi N) := by
    ext f
    rw [hI, RingHom.mem_ker, phi_eq_zero_iff]
  exact ⟨(Ideal.quotEquivOfEq hker).trans
    ((RingHom.quotientKerEquivOfSurjective (phi_surjective N)).trans
      (addMonoidEndRingEquivInt (Free ι ⧸ N)).symm)⟩

end OMA.S_mo_302735

theorem OMA.solution : type_of% @OMA.S_mo_302735.main := by
  intro R _
  constructor
  · rintro ⟨A, _, ⟨e⟩⟩
    let p : OMA.S_mo_302735.Free A →ₗ[ℤ] A := Finsupp.linearCombination ℤ (id : A → A)
    have hp : Function.Surjective p := Finsupp.linearCombination_id_surjective ℤ A
    let N : Submodule ℤ (OMA.S_mo_302735.Free A) := LinearMap.ker p
    let q : (OMA.S_mo_302735.Free A ⧸ N) ≃ₗ[ℤ] A := LinearMap.quotKerEquivOfSurjective p hp
    refine ⟨A, N, RingHom.ker (OMA.S_mo_302735.phi N), inferInstance, ?_, ?_⟩
    · intro f
      rw [RingHom.mem_ker, OMA.S_mo_302735.phi_eq_zero_iff]
    · obtain ⟨c⟩ := OMA.S_mo_302735.core N (RingHom.ker (OMA.S_mo_302735.phi N))
        (fun f => by rw [RingHom.mem_ker, OMA.S_mo_302735.phi_eq_zero_iff])
      refine ⟨e.trans (((addMonoidEndRingEquivInt A).trans
        ((LinearEquiv.conjRingEquiv q).symm.trans
          (addMonoidEndRingEquivInt _).symm)).trans c.symm)⟩
  · rintro ⟨ι, N, I, hI2, hI, ⟨e⟩⟩
    obtain ⟨c⟩ := OMA.S_mo_302735.core N I hI
    exact ⟨OMA.S_mo_302735.Free ι ⧸ N, inferInstance, ⟨e.trans c⟩⟩
