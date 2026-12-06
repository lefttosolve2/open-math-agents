import OMAStatements.S_mo_190931
import Mathlib

open scoped TensorProduct

namespace OMA.Aux190931

open OMA.S_mo_190931

universe u

variable {A : Type u} [CommRing A]

theorem ker_comp {K L : Type u} [Field K] [Field L] (i : K →+* L) (f : A →+* K) :
    RingHom.ker (i.comp f) = RingHom.ker f := by
  ext a
  simp only [RingHom.mem_ker, RingHom.comp_apply]
  exact map_eq_zero_iff i i.injective

set_option maxHeartbeats 1600000 in
theorem source_of_ker (x y : Point A) (h : RingHom.ker x.map = RingHom.ker y.map) :
    commonSource x y := by
  haveI : (RingHom.ker x.map).IsPrime := RingHom.ker_isPrime x.map
  have hx : Function.Injective
      (Ideal.Quotient.lift (RingHom.ker x.map) x.map (fun a ha => RingHom.mem_ker.mp ha)) :=
    RingHom.lift_injective_of_ker_le_ideal (RingHom.ker x.map)
      (fun a ha => RingHom.mem_ker.mp ha) le_rfl
  have hy : Function.Injective
      (Ideal.Quotient.lift (RingHom.ker x.map) y.map
        (fun a ha => RingHom.mem_ker.mp (h ▸ ha))) :=
    RingHom.lift_injective_of_ker_le_ideal (RingHom.ker x.map)
      (fun a ha => RingHom.mem_ker.mp (h ▸ ha)) h.symm.le
  refine ⟨⟨FractionRing (A ⧸ RingHom.ker x.map),
    (algebraMap (A ⧸ RingHom.ker x.map) (FractionRing (A ⧸ RingHom.ker x.map))).comp
      (Ideal.Quotient.mk (RingHom.ker x.map))⟩, IsFractionRing.lift hx, IsFractionRing.lift hy,
    RingHom.ext fun a => ?_, RingHom.ext fun a => ?_⟩
  · exact (IsFractionRing.lift_algebraMap hx (Ideal.Quotient.mk (RingHom.ker x.map) a)).trans
      (Ideal.Quotient.lift_mk _ _ _)
  · exact (IsFractionRing.lift_algebraMap hy (Ideal.Quotient.mk (RingHom.ker x.map) a)).trans
      (Ideal.Quotient.lift_mk _ _ _)

set_option maxHeartbeats 1600000 in
theorem target_of_ker (x y : Point A) (h : RingHom.ker x.map = RingHom.ker y.map) :
    commonTarget x y := by
  obtain ⟨z, i, j, hi, hj⟩ := source_of_ker x y h
  letI : Algebra z.K x.K := i.toAlgebra
  letI : Algebra z.K y.K := j.toAlgebra
  haveI : Nontrivial (x.K ⊗[z.K] y.K) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left z.K x.K y.K
      (algebraMap z.K y.K).injective
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (x.K ⊗[z.K] y.K)
  letI := Ideal.Quotient.field M
  have hxa : ∀ a, x.map a = (z.map a) • (1 : x.K) := by
    intro a
    rw [Algebra.smul_def, mul_one, ← hi]
    rfl
  have hya : ∀ a, y.map a = (z.map a) • (1 : y.K) := by
    intro a
    rw [Algebra.smul_def, mul_one, ← hj]
    rfl
  refine ⟨⟨(x.K ⊗[z.K] y.K) ⧸ M,
    ((Ideal.Quotient.mk M).comp
      (Algebra.TensorProduct.includeLeft : x.K →ₐ[z.K] x.K ⊗[z.K] y.K).toRingHom).comp x.map⟩,
    (Ideal.Quotient.mk M).comp
      (Algebra.TensorProduct.includeLeft : x.K →ₐ[z.K] x.K ⊗[z.K] y.K).toRingHom,
    (Ideal.Quotient.mk M).comp
      (Algebra.TensorProduct.includeRight : y.K →ₐ[z.K] x.K ⊗[z.K] y.K).toRingHom, rfl, ?_⟩
  refine RingHom.ext fun a => ?_
  show Ideal.Quotient.mk M ((1 : x.K) ⊗ₜ[z.K] y.map a) =
    Ideal.Quotient.mk M (x.map a ⊗ₜ[z.K] (1 : y.K))
  rw [hxa a, hya a, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

set_option maxHeartbeats 1600000 in
theorem equiv_part : ∃ e : Quotient (kernelSetoid A) ≃ PrimeSpectrum A,
    ∀ x : Point A, (e (Quotient.mk _ x)).asIdeal = RingHom.ker x.map := by
  let f : Quotient (kernelSetoid A) → PrimeSpectrum A :=
    Quotient.lift (fun x : Point A =>
      (⟨RingHom.ker x.map, RingHom.ker_isPrime x.map⟩ : PrimeSpectrum A))
      (fun x y hxy => PrimeSpectrum.ext hxy)
  have hinj : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y hxy
    apply Quotient.sound
    exact congrArg PrimeSpectrum.asIdeal hxy
  have hsurj : Function.Surjective f := by
    intro p
    haveI := p.isPrime
    refine ⟨Quotient.mk _ ⟨FractionRing (A ⧸ p.asIdeal),
      (algebraMap (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal))).comp
        (Ideal.Quotient.mk _)⟩, ?_⟩
    apply PrimeSpectrum.ext
    show RingHom.ker ((algebraMap (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal))).comp
      (Ideal.Quotient.mk p.asIdeal)) = p.asIdeal
    ext a
    rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _
      (IsFractionRing.injective (A ⧸ p.asIdeal) (FractionRing (A ⧸ p.asIdeal))),
      Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun x => rfl⟩

end OMA.Aux190931

open OMA.S_mo_190931 OMA.Aux190931 in
theorem OMA.solution : type_of% @OMA.S_mo_190931.main := by
  intro A _
  refine ⟨fun x y => ⟨⟨?_, source_of_ker x y⟩, ⟨?_, target_of_ker x y⟩⟩, equiv_part⟩
  · rintro ⟨z, i, j, hi, hj⟩
    rw [← hi, ← hj, ker_comp, ker_comp]
  · rintro ⟨z, i, j, hi, hj⟩
    have h1 := ker_comp i x.map
    have h2 := ker_comp j y.map
    rw [hi] at h1
    rw [hj] at h2
    exact h1.symm.trans h2
