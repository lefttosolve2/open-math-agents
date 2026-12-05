import OMAStatements.S_mo_190931

namespace OMA.P_mo_190931

open OMA.S_mo_190931

universe u

private lemma ker_isPrime {A : Type u} [CommRing A] (x : Point A) :
    (RingHom.ker x.map).IsPrime :=
  RingHom.ker_isPrime x.map

private noncomputable def residueField {A : Type u} [CommRing A] (P : PrimeSpectrum A) :
    Point A :=
  { K := FractionRing (A ⧸ P.asIdeal)
    field := inferInstance
    map := (algebraMap (A ⧸ P.asIdeal) (FractionRing (A ⧸ P.asIdeal))).comp (Ideal.Quotient.mk P.asIdeal) }

private lemma ker_residueField {A : Type u} [CommRing A] (P : PrimeSpectrum A) :
    RingHom.ker (residueField P).map = P.asIdeal := by
  ext a
  change (algebraMap (A ⧸ P.asIdeal) (FractionRing (A ⧸ P.asIdeal))) (Ideal.Quotient.mk P.asIdeal a) = 0 ↔ a ∈ P.asIdeal
  have hinj : Function.Injective (algebraMap (A ⧸ P.asIdeal) (FractionRing (A ⧸ P.asIdeal))) :=
    IsFractionRing.injective (A ⧸ P.asIdeal) (FractionRing (A ⧸ P.asIdeal))
  rw [← map_zero (algebraMap (A ⧸ P.asIdeal) (FractionRing (A ⧸ P.asIdeal))), hinj.eq_iff,
    Ideal.Quotient.eq_zero_iff_mem]

private noncomputable def kerPrime {A : Type u} [CommRing A] (x : Point A) : PrimeSpectrum A :=
  ⟨RingHom.ker x.map, ker_isPrime x⟩

private noncomputable def residueCast {A : Type u} [CommRing A] {P Q : PrimeSpectrum A}
    (h : P = Q) : (residueField P).K →+* (residueField Q).K := by
  subst h
  exact RingHom.id _

private lemma residueCast_apply {A : Type u} [CommRing A] {P Q : PrimeSpectrum A}
    (h : P = Q) (a : A) :
    residueCast h ((residueField P).map a) = (residueField Q).map a := by
  subst h
  rfl

private noncomputable def liftFromResidue {A : Type u} [CommRing A] (x : Point A) :
    FractionRing (A ⧸ (kerPrime x).asIdeal) →+* x.K := by
  let f : A ⧸ (kerPrime x).asIdeal →+* x.K :=
    Ideal.Quotient.lift (kerPrime x).asIdeal x.map (fun _ h => h)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hq
  exact IsLocalization.lift (M := nonZeroDivisors (A ⧸ (kerPrime x).asIdeal))
    (S := FractionRing (A ⧸ (kerPrime x).asIdeal)) (g := f) fun y => by
    have hy0 : (y : A ⧸ (kerPrime x).asIdeal) ≠ 0 := nonZeroDivisors.ne_zero y.2
    have hfy : f y ≠ 0 := fun h => hy0 (hf_inj (h.trans (map_zero f).symm))
    exact isUnit_iff_ne_zero.mpr hfy

private lemma liftFromResidue_comp {A : Type u} [CommRing A] (x : Point A) :
    (liftFromResidue x).comp (residueField (kerPrime x)).map = x.map := by
  ext a
  change liftFromResidue x (algebraMap (A ⧸ (kerPrime x).asIdeal)
    (FractionRing (A ⧸ (kerPrime x).asIdeal)) (Ideal.Quotient.mk (kerPrime x).asIdeal a)) = x.map a
  unfold liftFromResidue
  rw [IsLocalization.lift_eq]
  rfl

theorem solution : type_of% @OMA.S_mo_190931.main := by
  intro A _
  constructor
  · intro x y
    constructor
    · constructor
      · rintro ⟨z, i, j, hi, hj⟩
        have h1 : RingHom.ker x.map = RingHom.ker z.map := by
          rw [← hi]
          ext a
          simp only [RingHom.mem_ker, RingHom.comp_apply]
          exact ⟨fun h => i.injective (h.trans (map_zero i).symm), fun h => by rw [h, map_zero]⟩
        have h2 : RingHom.ker y.map = RingHom.ker z.map := by
          rw [← hj]
          ext a
          simp only [RingHom.mem_ker, RingHom.comp_apply]
          exact ⟨fun h => j.injective (h.trans (map_zero j).symm), fun h => by rw [h, map_zero]⟩
        exact h1.trans h2.symm
      · intro hker
        have hP : kerPrime x = kerPrime y := PrimeSpectrum.ext hker
        let z : Point A := residueField (kerPrime x)
        let i : z.K →+* x.K := liftFromResidue x
        let j : z.K →+* y.K := (liftFromResidue y).comp (residueCast hP)
        refine ⟨z, i, j, liftFromResidue_comp x, ?_⟩
        ext a
        change liftFromResidue y (residueCast hP ((residueField (kerPrime x)).map a)) = y.map a
        rw [residueCast_apply hP a]
        exact RingHom.congr_fun (liftFromResidue_comp y) a
    · constructor
      · rintro ⟨z, i, j, hi, hj⟩
        have h1 : RingHom.ker x.map = RingHom.ker z.map := by
          rw [← hi]
          ext a
          simp only [RingHom.mem_ker, RingHom.comp_apply]
          exact ⟨fun h => by rw [h, map_zero], fun h => i.injective (h.trans (map_zero i).symm)⟩
        have h2 : RingHom.ker y.map = RingHom.ker z.map := by
          rw [← hj]
          ext a
          simp only [RingHom.mem_ker, RingHom.comp_apply]
          exact ⟨fun h => by rw [h, map_zero], fun h => j.injective (h.trans (map_zero j).symm)⟩
        exact h1.trans h2.symm
      · intro hker
        have hP : kerPrime x = kerPrime y := PrimeSpectrum.ext hker
        let z0 : Point A := residueField (kerPrime x)
        let ix : z0.K →+* x.K := liftFromResidue x
        let iy : z0.K →+* y.K := (liftFromResidue y).comp (residueCast hP)
        have hix_comp : ix.comp z0.map = x.map := liftFromResidue_comp x
        have hiy_comp : iy.comp z0.map = y.map := by
          ext a
          change liftFromResidue y (residueCast hP ((residueField (kerPrime x)).map a)) = y.map a
          rw [residueCast_apply hP a]
          exact RingHom.congr_fun (liftFromResidue_comp y) a
        let _ : Algebra z0.K x.K := ix.toAlgebra
        let _ : Algebra z0.K y.K := iy.toAlgebra
        let R := TensorProduct z0.K x.K y.K
        have hnt : Nontrivial R := by
          let bx := Module.Basis.ofVectorSpace z0.K x.K
          let by_ := Module.Basis.ofVectorSpace z0.K y.K
          let b := bx.tensorProduct by_
          have hne_x : Nonempty (Module.Basis.ofVectorSpaceIndex z0.K x.K) := by
            by_contra h
            rw [not_nonempty_iff] at h
            have h0 : bx.repr (1 : x.K) = 0 := Subsingleton.elim _ _
            have : (1 : x.K) = 0 := by
              have hrepr := bx.linearCombination_repr (1 : x.K)
              rw [h0, map_zero] at hrepr
              exact hrepr.symm
            exact one_ne_zero this
          have hne_y : Nonempty (Module.Basis.ofVectorSpaceIndex z0.K y.K) := by
            by_contra h
            rw [not_nonempty_iff] at h
            have h0 : by_.repr (1 : y.K) = 0 := Subsingleton.elim _ _
            have : (1 : y.K) = 0 := by
              have hrepr := by_.linearCombination_repr (1 : y.K)
              rw [h0, map_zero] at hrepr
              exact hrepr.symm
            exact one_ne_zero this
          exact ⟨⟨b (Classical.arbitrary _, Classical.arbitrary _), 0, b.ne_zero _⟩⟩
        obtain ⟨M, hM⟩ := Ideal.exists_maximal R
        let _ : M.IsMaximal := hM
        let K := R ⧸ M
        let _ : Field K := Ideal.Quotient.field M
        let q : R →+* K := Ideal.Quotient.mk M
        let i : x.K →+* K := q.comp Algebra.TensorProduct.includeLeftRingHom
        let j : y.K →+* K := q.comp Algebra.TensorProduct.includeRight.toRingHom
        refine ⟨{ K := K, field := Ideal.Quotient.field M, map := i.comp x.map }, i, j, rfl, ?_⟩
        ext a
        rw [← hix_comp, ← hiy_comp]
        simp only [RingHom.comp_apply, i, j]
        congr 1
        change (1 : x.K) ⊗ₜ[z0.K] iy (z0.map a) = ix (z0.map a) ⊗ₜ[z0.K] (1 : y.K)
        have h1 : iy (z0.map a) = (z0.map a) • (1 : y.K) := by
          change iy (z0.map a) = iy (z0.map a) * 1
          rw [mul_one]
        have h2 : ix (z0.map a) = (z0.map a) • (1 : x.K) := by
          change ix (z0.map a) = ix (z0.map a) * 1
          rw [mul_one]
        rw [h1, h2, TensorProduct.smul_tmul]
  · refine ⟨{
      toFun := Quotient.lift (fun x : Point A => ⟨RingHom.ker x.map, ker_isPrime x⟩)
        (fun _ _ h => PrimeSpectrum.ext h)
      invFun := fun P => Quotient.mk (kernelSetoid A) (residueField P)
      left_inv := fun q => by
        refine Quotient.inductionOn q fun x => ?_
        apply Quotient.sound
        exact ker_residueField (kerPrime x)
      right_inv := fun P => by
        apply PrimeSpectrum.ext
        exact ker_residueField P
    }, fun x => rfl⟩

end OMA.P_mo_190931

theorem OMA.solution : type_of% @OMA.S_mo_190931.main :=
  OMA.P_mo_190931.solution
