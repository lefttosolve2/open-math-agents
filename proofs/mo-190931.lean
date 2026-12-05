import OMAStatements.S_mo_190931
import Mathlib
open OMA.S_mo_190931
universe u
variable {A : Type u} [CommRing A]
private theorem src (x y : Point A) (h : RingHom.ker x.map = RingHom.ker y.map) : commonSource x y := by
  let I := RingHom.ker x.map
  haveI : I.IsPrime := RingHom.ker_isPrime x.map
  let Q := A ⧸ I
  let F := FractionRing Q
  let p := (algebraMap Q F).comp (Ideal.Quotient.mk I)
  have aux (w : Point A) (hw : RingHom.ker w.map = I) : ∃ i : F →+* w.K, i.comp p = w.map := by
    have hz : ∀ a ∈ I, w.map a = 0 := by rw [← hw]; exact fun _ ha => ha
    let f := Ideal.Quotient.lift I w.map hz
    have hf : Function.Injective f := (Ideal.injective_lift_iff hz).2 hw
    refine ⟨IsFractionRing.lift (K := F) (g := f) hf, ?_⟩
    ext a
    exact IsFractionRing.lift_algebraMap (K := F) hf ((Ideal.Quotient.mk I) a)
  obtain ⟨i, hi⟩ := aux x rfl
  obtain ⟨j, hj⟩ := aux y h.symm
  exact ⟨⟨F, p⟩, i, j, hi, hj⟩
private theorem tgt (x y : Point A) (h : commonSource x y) : commonTarget x y := by
  obtain ⟨z,i,j,hi,hj⟩ := h
  letI := i.toAlgebra
  letI := j.toAlgebra
  let T := TensorProduct z.K x.K y.K
  obtain ⟨M,hM⟩ := Ideal.exists_maximal T
  letI := Ideal.Quotient.field M
  let l : x.K →+* T := (Algebra.TensorProduct.includeLeft (R := z.K) (S := z.K)).toRingHom
  let r : y.K →+* T := Algebra.TensorProduct.includeRight.toRingHom
  let q := Ideal.Quotient.mk M
  refine ⟨⟨T ⧸ M,(q.comp l).comp x.map⟩,q.comp l,q.comp r,rfl,?_⟩
  change (q.comp r).comp y.map = (q.comp l).comp x.map
  rw [← hi, ← hj]
  ext a
  exact congrArg q (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := x.K) (B := y.K) (z.map a)).symm
private def ptPrime (x : Point A) : PrimeSpectrum A := ⟨RingHom.ker x.map, RingHom.ker_isPrime x.map⟩
theorem OMA.solution : type_of% @OMA.S_mo_190931.main := by
  classical
  intro A _
  constructor
  · intro x y
    constructor
    · refine ⟨?_, src x y⟩
      rintro ⟨z,i,j,hi,hj⟩
      rw [← hi, ← hj, RingHom.ker_comp_of_injective z.map i.injective, RingHom.ker_comp_of_injective z.map j.injective]
    · refine ⟨?_, fun h => tgt x y (src x y h)⟩
      rintro ⟨z,i,j,hi,hj⟩
      rw [← RingHom.ker_comp_of_injective x.map i.injective, ← RingHom.ker_comp_of_injective y.map j.injective, hi,hj]
  · let f : Quotient (kernelSetoid A) → PrimeSpectrum A := Quotient.lift ptPrime (fun _ _ h => PrimeSpectrum.ext h)
    have inj : Function.Injective f := by
      intro a b
      induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
          exact fun h => Quotient.sound (congrArg PrimeSpectrum.asIdeal h)
    have sur : Function.Surjective f := by
      intro P
      let Q := A ⧸ P.asIdeal
      let F := FractionRing Q
      let g := (algebraMap Q F).comp (Ideal.Quotient.mk P.asIdeal)
      refine ⟨Quotient.mk _ (⟨F,g⟩ : Point A), PrimeSpectrum.ext ?_⟩
      change RingHom.ker g = P.asIdeal
      exact (RingHom.ker_comp_of_injective _ (IsFractionRing.injective Q F)).trans Ideal.mk_ker
    exact ⟨Equiv.ofBijective f ⟨inj,sur⟩, fun _ => rfl⟩
