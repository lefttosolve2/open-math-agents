import OMAStatements.S_mo_313633

open scoped TensorProduct
open Algebra.TensorProduct
open OMA.S_mo_313633

universe u

private theorem discComplete (B : Type u) [CommRing B] :
    IsAdicComplete (RingHom.ker (PowerSeries.constantCoeff (R := B))) (PowerSeries B) := by
  have hk : RingHom.ker (PowerSeries.constantCoeff (R := B)) =
      Ideal.span {PowerSeries.X (R := B)} := by
    ext f
    exact (RingHom.mem_ker).trans (PowerSeries.X_dvd_iff.symm.trans Ideal.mem_span_singleton.symm)
  rw [hk]
  have hcoeff (f g : PowerSeries B) (n : ℕ) :
      f ≡ g [SMOD ((Ideal.span {PowerSeries.X (R := B)}) ^ n • ⊤ :
        Submodule (PowerSeries B) (PowerSeries B))] ↔
        ∀ j < n, PowerSeries.coeff j f = PowerSeries.coeff j g := by
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
      Ideal.span_singleton_pow,
      Submodule.restrictScalars_mem, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    simp only [map_sub, sub_eq_zero]
  refine { toIsHausdorff := ⟨?_⟩, toIsPrecomplete := ⟨?_⟩ }
  · intro f hf
    ext j
    exact (hcoeff f 0 (j + 1)).mp (hf (j + 1)) j (Nat.lt_succ_self j)
  · intro f hf
    refine ⟨PowerSeries.mk (fun j => PowerSeries.coeff j (f (j + 1))), ?_⟩
    intro n
    apply (hcoeff _ _ n).mpr
    intro j hj
    rw [PowerSeries.coeff_mk]
    exact ((hcoeff _ _ (j + 1)).mp (hf (Nat.succ_le_of_lt hj)) j (Nat.lt_succ_self j)).symm

/-- Pull the torsor isomorphism back along the section in the first factor. -/
private theorem trivializesOfSection {S A H B T : Type u}
    [CommRing S] [CommRing A] [CommRing H] [CommRing B] [CommRing T]
    [Algebra S A] [Algebra S H] [Algebra S T]
    (r : T →+* B) (c : A →+* B)
    (e : (A ⊗[S] A) ≃ₐ[A] (A ⊗[S] H))
    (p : A →ₐ[S] T) (hp : ∀ a, r (p a) = c a) :
    Trivializes r c e := by
  let _ : Algebra A T := p.toRingHom.toAlgebra
  let _ : IsScalarTower S A T := IsScalarTower.of_algebraMap_eq (fun s => (p.commutes s).symm)
  let eA := Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) e
  let cA := Algebra.TensorProduct.cancelBaseChange S A T T A
  let cH := Algebra.TensorProduct.cancelBaseChange S A T T H
  refine ⟨p, (cA.symm.trans eA).trans cH, hp, ?_⟩
  intro a
  change cH (eA (cA.symm (1 ⊗ₜ[S] a))) = _
  rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul]
  change cH (1 ⊗ₜ[A] e (1 ⊗ₜ[S] a)) = _
  generalize e (1 ⊗ₜ[S] a) = v
  induction v with
  | zero => simp [cH]
  | tmul x h =>
    simp [cH, Algebra.smul_def]
    rfl
  | add x y hx hy =>
    simpa only [TensorProduct.tmul_add, map_add] using congrArg₂ (· + ·) hx hy

theorem OMA.solution : type_of% @OMA.S_mo_313633.main := by
  intro R A H _ _ _ _ _ _ _ e
  let S := PowerSeries R
  let _ : Algebra S R := centerAlgebra R
  let B := R ⊗[S] A
  let T := PowerSeries B
  let _ : Algebra S T := discAlgebra R B
  change Module.FaithfullyFlat R B ∧ Trivializes _ _ e
  refine ⟨inferInstance, ?_⟩
  let r : T →ₐ[S] B :=
    { toRingHom := PowerSeries.constantCoeff
      commutes' := by
        intro f
        change PowerSeries.constantCoeff (PowerSeries.map (algebraMap R B) f) = _
        rw [IsScalarTower.algebraMap_apply S R B]
        rfl }
  have hr : Function.Surjective r := PowerSeries.constantCoeff_surj
  have _ : IsAdicComplete (RingHom.ker r.toRingHom) T := discComplete B
  let c : A →ₐ[S] B := includeRight
  let q := Ideal.quotientKerAlgEquivOfSurjective hr
  obtain ⟨p, hp⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := RingHom.ker r.toRingHom) (q.symm.toAlgHom.comp c)
  have hpc (a : A) : r (p a) = c a := by
    have h := DFunLike.congr_fun hp a
    change Ideal.Quotient.mk _ (p a) = q.symm (c a) at h
    calc
      r (p a) = q (Ideal.Quotient.mk _ (p a)) := rfl
      _ = c a := (congrArg q h).trans (q.apply_symm_apply _)
  exact trivializesOfSection r.toRingHom c.toRingHom e p hpc
