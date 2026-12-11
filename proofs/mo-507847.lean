import OMAStatements.S_mo_507847

/-
Crux
  ∀ (R : Type u) [CommRing R] (s : DualNumber R),
    Nonempty (Localization.Away s ≃ₐ[DualNumber R]
      Localization.Away (algebraMap R (DualNumber R) s.fst))
-/

open OMA.S_mo_507847
open scoped TensorProduct

universe u v w

private noncomputable def awayEquivOfDvdSquare {D : Type u} [CommRing D] (s t : D)
    (hs : t ∣ s ^ 2) (ht : s ∣ t ^ 2) :
    Localization.Away s ≃ₐ[D] Localization.Away t := by
  let f : Localization.Away s →ₐ[D] Localization.Away t :=
    IsLocalization.Away.liftAlgHom s (f := Algebra.ofId D (Localization.Away t)) <|
      isUnit_of_dvd_unit (map_dvd (algebraMap D (Localization.Away t)) ht) <|
        by simpa only [map_pow] using
          (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).pow 2
  let g : Localization.Away t →ₐ[D] Localization.Away s :=
    IsLocalization.Away.liftAlgHom t (f := Algebra.ofId D (Localization.Away s)) <|
      isUnit_of_dvd_unit (map_dvd (algebraMap D (Localization.Away s)) hs) <|
        by simpa only [map_pow] using
          (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s).pow 2
  exact AlgEquiv.ofAlgHom f g
    (IsLocalization.algHom_ext (Submonoid.powers t) (by ext))
    (IsLocalization.algHom_ext (Submonoid.powers s) (by ext))

private noncomputable def awayConstant {R : Type u} [CommRing R] (s : DualNumber R) :
    Localization.Away s ≃ₐ[DualNumber R]
      Localization.Away (algebraMap R (DualNumber R) s.fst) := by
  let t : DualNumber R := algebraMap R (DualNumber R) s.fst
  change Localization.Away s ≃ₐ[DualNumber R] Localization.Away t
  have hs : t ∣ s ^ 2 := by
    refine ⟨⟨s.fst, s.snd + s.snd⟩, ?_⟩
    rw [pow_two]
    apply TrivSqZeroExt.ext
    · rfl
    · change s.fst * s.snd + s.snd * s.fst = s.fst * (s.snd + s.snd) + 0 * s.fst
      ring
  have ht : s ∣ t ^ 2 := by
    refine ⟨⟨s.fst, -s.snd⟩, ?_⟩
    rw [pow_two]
    apply TrivSqZeroExt.ext
    · rfl
    · change s.fst * 0 + 0 * s.fst = s.fst * (-s.snd) + s.snd * s.fst
      ring
  exact awayEquivOfDvdSquare s t hs ht

private theorem matrixArrows {S : Type u} [CommRing S] (m n : Mat₂ S) :
    Function.Bijective (matrixToBundleArrow (m := m) (n := n)) := by
  let iso : GL₂ S ≃* ((Fin 2 → S) ≃ₗ[S] (Fin 2 → S)) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv S _)
  constructor
  · intro g h eq
    apply Subtype.ext
    apply iso.injective
    exact congrArg Subtype.val eq
  · intro e
    let g : GL₂ S := iso.symm e.val
    have hg : iso g = e.val := iso.apply_symm_apply e.val
    have hm : (g : Mat₂ S) * m = n := by
      apply Matrix.ext
      intro i j
      have hcol : iso g (m.col j) = n.col j := hg.symm ▸ e.property j
      change (Matrix.GeneralLinearGroup.toLin g).val (m.col j) = n.col j at hcol
      rw [Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply,
        ← Matrix.mulVec_single_one m j, Matrix.mulVec_mulVec,
        Matrix.mulVec_single_one] at hcol
      exact congrFun hcol i
    refine ⟨⟨g, hm⟩, Subtype.ext ?_⟩
    exact hg

private noncomputable def tensorChange {D : Type u} [CommRing D]
    {A B : Type w} [CommRing A] [CommRing B] [Algebra D A] [Algebra D B]
    {E : Type v} [AddCommGroup E] [Module D E] (f : A ≃ₐ[D] B) :
    haveI := RingHomInvPair.of_ringEquiv f.toRingEquiv
    haveI := RingHomInvPair.of_ringEquiv f.toRingEquiv.symm
    (A ⊗[D] E) ≃ₛₗ[(f.toRingEquiv : A →+* B)] (B ⊗[D] E) := by
  letI := RingHomInvPair.of_ringEquiv f.toRingEquiv
  letI := RingHomInvPair.of_ringEquiv f.toRingEquiv.symm
  let g : (A ⊗[D] E) ≃ₗ[D] (B ⊗[D] E) :=
    TensorProduct.congr f.toLinearEquiv (LinearEquiv.refl D E)
  refine { toEquiv := g.toEquiv, map_add' := g.map_add, map_smul' := ?_ }
  intro a x
  change g (a • x) = f a • g x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b e =>
    simp [g, TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy => simp [smul_add, hx, hy]

private noncomputable def piChange {D : Type u} [CommRing D]
    {A B : Type w} [CommRing A] [CommRing B] [Algebra D A] [Algebra D B]
    (f : A ≃ₐ[D] B) :
    haveI := RingHomInvPair.of_ringEquiv f.toRingEquiv
    haveI := RingHomInvPair.of_ringEquiv f.toRingEquiv.symm
    (Fin 2 → A) ≃ₛₗ[(f.toRingEquiv : A →+* B)] (Fin 2 → B) := by
  letI := RingHomInvPair.of_ringEquiv f.toRingEquiv
  letI := RingHomInvPair.of_ringEquiv f.toRingEquiv.symm
  exact
    { toEquiv := Equiv.piCongrRight (fun _ => f.toEquiv)
      map_add' := fun x y => funext fun i => f.map_add (x i) (y i)
      map_smul' := fun a x => funext fun i => f.map_mul a (x i) }

theorem OMA.solution : type_of% @OMA.S_mo_507847.main := by
  intro R _ _
  constructor
  · exact matrixArrows
  · intro E _ _ hE sections p
    let q := PrimeSpectrum.comap (TrivSqZeroExt.fstHom R R R).toRingHom p
    obtain ⟨s, hs, ⟨h⟩⟩ := hE q
    refine ⟨s.fst, hs, ?_⟩
    let S := Localization.Away (algebraMap R (DualNumber R) s.fst)
    let f := awayConstant s
    letI := RingHomInvPair.of_ringEquiv f.toRingEquiv
    letI := RingHomInvPair.of_ringEquiv f.toRingEquiv.symm
    let e : (Fin 2 → S) ≃ₗ[S] (S ⊗[DualNumber R] E) :=
      (piChange (D := DualNumber R) (A := Localization.Away s) (B := S) f).symm.trans
        (h.symm.trans (tensorChange (D := DualNumber R) (A := Localization.Away s) (B := S) f))
    refine ⟨Matrix.of (fun i j => e.symm ((1 : S) ⊗ₜ[DualNumber R] sections j) i), e, ?_⟩
    intro j
    exact e.apply_symm_apply _
