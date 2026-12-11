import OMAStatements.S_mo_507847

open OMA.S_mo_507847
open scoped TensorProduct

namespace OMA.P_mo_507847

theorem arrows (S : Type*) [CommRing S] (m n : Mat₂ S) :
    Function.Bijective (matrixToBundleArrow (m := m) (n := n)) := by
  classical
  let f : GL₂ S ≃* ((Fin 2 → S) ≃ₗ[S] (Fin 2 → S)) :=
    Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv S (Fin 2 → S))
  constructor
  · intro g h he
    apply Subtype.ext
    exact f.injective (congrArg Subtype.val he)
  · intro e
    obtain ⟨g, hg⟩ := f.surjective e.val
    have hh : (g : Mat₂ S) * m = n := by
      ext i j
      have hj := e.property j
      rw [← hg] at hj
      change Matrix.mulVec (g : Mat₂ S) (m.col j) = n.col j at hj
      rw [← Matrix.mulVec_single_one m j, Matrix.mulVec_mulVec,
        Matrix.mulVec_single_one] at hj
      exact congrFun hj i
    refine ⟨⟨g, hh⟩, ?_⟩
    apply Subtype.ext
    exact hg

theorem locBoth {D T : Type*} [CommRing D] [CommRing T] [Algebra D T]
    (x y : D) [IsLocalization.Away x T] (hy : IsUnit (algebraMap D T y)) :
    IsLocalization (Submonoid.powers x ⊔ Submonoid.powers y) T := by
  apply IsLocalization.of_le (M := Submonoid.powers x) _ le_sup_left
  have hh : Submonoid.powers x ⊔ Submonoid.powers y ≤
      (IsUnit.submonoid T).comap (algebraMap D T) := by
    apply sup_le
    · exact Submonoid.powers_le.mpr (IsLocalization.Away.algebraMap_isUnit x)
    · exact Submonoid.powers_le.mpr hy
  exact fun r hr => hh hr

theorem transport {D S T E : Type*} [CommRing D] [CommRing S] [CommRing T]
    [Algebra D S] [Algebra D T] [AddCommGroup E] [Module D E]
    (f : S ≃ₐ[D] T) (e : T ⊗[D] E ≃ₗ[T] (Fin 2 → T)) :
    Nonempty (S ⊗[D] E ≃ₗ[S] (Fin 2 → S)) := by
  let e₁ : S ⊗[D] E ≃ₗ[D] T ⊗[D] E :=
    TensorProduct.congr f.toLinearEquiv (LinearEquiv.refl D E)
  let e₂ : S ⊗[D] E ≃+ (Fin 2 → S) :=
    (e₁.toAddEquiv.trans e.toAddEquiv).trans
      (LinearEquiv.piCongrRight fun _ : Fin 2 => f.symm.toLinearEquiv).toAddEquiv
  refine ⟨e₂.toLinearEquiv ?_⟩
  intro c z
  have h : e₁ (c • z) = f c • e₁ z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [e₁, TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => simp [smul_add, hx, hy]
  funext i
  change f.symm (e (e₁ (c • z)) i) = c * f.symm (e (e₁ z) i)
  rw [h, map_smul]
  change f.symm (f c * e (e₁ z) i) = _
  rw [map_mul, AlgEquiv.symm_apply_apply]

theorem localRep {R E : Type*} [CommRing R] [AddCommGroup E] [Module (DualNumber R) E]
    (h : LocallyFreeRankTwo (DualNumber R) E) (sections : Fin 2 → E) :
    IsLocallyRepresented (R := R) E sections := by
  classical
  intro p
  let q := PrimeSpectrum.comap (TrivSqZeroExt.fstHom R R R).toRingHom p
  obtain ⟨s, hs, ⟨e⟩⟩ := h q
  let r : R := s.fst
  let a := algebraMap R (DualNumber R) r
  have hr : r ∉ p.asIdeal := hs
  refine ⟨r, hr, ?_⟩
  let S := Localization.Away a
  let T := Localization.Away s
  have hnil : IsNilpotent (s - a) := by
    refine ⟨2, ?_⟩
    ext <;> simp [a, r, pow_two, TrivSqZeroExt.algebraMap_eq_inl]
  have ha : IsUnit (algebraMap (DualNumber R) T a) := by
    have hh := (hnil.neg.map (algebraMap (DualNumber R) T)).isUnit_add_left_of_commute
      (IsLocalization.Away.algebraMap_isUnit (S := T) s) (Commute.all _ _)
    simpa using hh
  have hb : IsUnit (algebraMap (DualNumber R) S s) := by
    have hh := (hnil.map (algebraMap (DualNumber R) S)).isUnit_add_left_of_commute
      (IsLocalization.Away.algebraMap_isUnit (S := S) a) (Commute.all _ _)
    simpa using hh
  letI hS : IsLocalization (Submonoid.powers a ⊔ Submonoid.powers s) S :=
    locBoth (T := S) a s hb
  letI hT : IsLocalization (Submonoid.powers a ⊔ Submonoid.powers s) T := by
    rw [sup_comm]
    exact locBoth (T := T) s a ha
  let f := IsLocalization.algEquiv (Submonoid.powers a ⊔ Submonoid.powers s) S T
  obtain ⟨g⟩ := transport (D := DualNumber R) (S := S) (T := T) (E := E) f e
  refine ⟨fun i j => g ((1 : S) ⊗ₜ[DualNumber R] sections j) i, g.symm, ?_⟩
  intro j
  exact g.symm_apply_apply _

end OMA.P_mo_507847

theorem OMA.solution : type_of% @OMA.S_mo_507847.main := by
  intro R _ _
  exact ⟨OMA.P_mo_507847.arrows (DualNumber R), fun E _ _ h sections =>
    OMA.P_mo_507847.localRep h sections⟩
