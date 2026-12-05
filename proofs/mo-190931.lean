import OMAStatements.S_mo_190931
import Mathlib

open OMA.S_mo_190931 TensorProduct

universe u

theorem mo190931_ker_eq_of_comp {A : Type u} [CommRing A] {x z : Point A} (i : z.K →+* x.K)
    (h : i.comp z.map = x.map) : RingHom.ker x.map = RingHom.ker z.map := by
  ext a
  rw [RingHom.mem_ker, RingHom.mem_ker, ← h, RingHom.comp_apply, map_eq_zero]

noncomputable def mo190931_resPoint {A : Type u} [CommRing A] (p : Ideal A) [p.IsPrime] :
    Point A where
  K := FractionRing (A ⧸ p)
  map := (algebraMap (A ⧸ p) (FractionRing (A ⧸ p))).comp (Ideal.Quotient.mk p)

theorem mo190931_ker_resPoint {A : Type u} [CommRing A] (p : Ideal A) [p.IsPrime] :
    RingHom.ker (mo190931_resPoint p).map = p := by
  ext a
  rw [RingHom.mem_ker]
  show algebraMap (A ⧸ p) (FractionRing (A ⧸ p)) (Ideal.Quotient.mk p a) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

theorem mo190931_exists_lift {A : Type u} [CommRing A] (p : Ideal A) [p.IsPrime] (x : Point A)
    (h : RingHom.ker x.map = p) :
    ∃ i : (mo190931_resPoint p).K →+* x.K, i.comp (mo190931_resPoint p).map = x.map := by
  subst h
  refine ⟨(IsFractionRing.lift (RingHom.kerLift_injective x.map) :
    FractionRing (A ⧸ RingHom.ker x.map) →+* x.K), ?_⟩
  ext a
  have key := IsFractionRing.lift_algebraMap (K := FractionRing (A ⧸ RingHom.ker x.map))
    (RingHom.kerLift_injective x.map) (Ideal.Quotient.mk (RingHom.ker x.map) a)
  exact key

theorem mo190931_exists_target {A : Type u} [CommRing A] (x y : Point A)
    (h : RingHom.ker x.map = RingHom.ker y.map) : commonTarget x y := by
  have : (RingHom.ker x.map).IsPrime := RingHom.ker_isPrime x.map
  obtain ⟨i, hi⟩ := mo190931_exists_lift (RingHom.ker x.map) x rfl
  obtain ⟨j, hj⟩ := mo190931_exists_lift (RingHom.ker x.map) y h.symm
  let : Algebra (mo190931_resPoint (RingHom.ker x.map)).K x.K := i.toAlgebra
  let : Algebra (mo190931_resPoint (RingHom.ker x.map)).K y.K := j.toAlgebra
  have : Nontrivial (x.K ⊗[(mo190931_resPoint (RingHom.ker x.map)).K] y.K) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left _ _ _ j.injective
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (x.K ⊗[(mo190931_resPoint (RingHom.ker x.map)).K] y.K)
  let : Field ((x.K ⊗[(mo190931_resPoint (RingHom.ker x.map)).K] y.K) ⧸ m) :=
    Ideal.Quotient.field m
  refine ⟨⟨(x.K ⊗[(mo190931_resPoint (RingHom.ker x.map)).K] y.K) ⧸ m,
    ((Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom).comp x.map⟩,
    (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom,
    (Ideal.Quotient.mk m).comp
      (Algebra.TensorProduct.includeRight :
        y.K →ₐ[(mo190931_resPoint (RingHom.ker x.map)).K] _).toRingHom, rfl, ?_⟩
  ext a
  show Ideal.Quotient.mk m ((1 : x.K) ⊗ₜ[(mo190931_resPoint (RingHom.ker x.map)).K] (y.map a))
    = Ideal.Quotient.mk m ((x.map a) ⊗ₜ[(mo190931_resPoint (RingHom.ker x.map)).K] (1 : y.K))
  congr 1
  have h1 : y.map a = ((mo190931_resPoint (RingHom.ker x.map)).map a) • (1 : y.K) := by
    rw [Algebra.smul_def, mul_one]; exact (RingHom.congr_fun hj a).symm
  have h2 : x.map a = ((mo190931_resPoint (RingHom.ker x.map)).map a) • (1 : x.K) := by
    rw [Algebra.smul_def, mul_one]; exact (RingHom.congr_fun hi a).symm
  rw [h1, h2, TensorProduct.smul_tmul]

theorem OMA.solution : type_of% @OMA.S_mo_190931.main := by
  intro A _
  refine ⟨fun x y => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · rintro ⟨z, i, j, hi, hj⟩
    exact (mo190931_ker_eq_of_comp i hi).trans (mo190931_ker_eq_of_comp j hj).symm
  · intro h
    have := RingHom.ker_isPrime x.map
    obtain ⟨i, hi⟩ := mo190931_exists_lift _ x rfl
    obtain ⟨j, hj⟩ := mo190931_exists_lift _ y h.symm
    exact ⟨_, i, j, hi, hj⟩
  · rintro ⟨z, i, j, hi, hj⟩
    exact (mo190931_ker_eq_of_comp i hi).symm.trans (mo190931_ker_eq_of_comp j hj)
  · exact mo190931_exists_target x y
  · let f : Quotient (kernelSetoid A) → PrimeSpectrum A :=
      Quotient.lift
        (fun x : Point A => (⟨RingHom.ker x.map, RingHom.ker_isPrime x.map⟩ : PrimeSpectrum A))
        (fun x y h => PrimeSpectrum.ext h)
    have hf : Function.Bijective f := by
      constructor
      · intro a b
        induction a using Quotient.inductionOn
        induction b using Quotient.inductionOn
        intro hab
        exact Quotient.sound (congrArg PrimeSpectrum.asIdeal hab)
      · intro p
        have := p.isPrime
        exact ⟨Quotient.mk _ (mo190931_resPoint p.asIdeal),
          PrimeSpectrum.ext (mo190931_ker_resPoint p.asIdeal)⟩
    exact ⟨Equiv.ofBijective f hf, fun x => rfl⟩
