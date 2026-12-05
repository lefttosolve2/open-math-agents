import OMAStatements.S_mo_253581

/-!
# Proof for MathOverflow 253581

Proves `OMA.S_mo_253581.main` by exhibiting `G = (ZMod 5)^2` together with the
`Aut(F_2)`-equivariant involution on `Surj(F_2, G)` that acts as inversion where
`det(f)^2 ≠ 1` and as the identity where `det(f)^2 = 1`.
-/

private abbrev G5 := Multiplicative (ZMod 5 × ZMod 5)

private def invAut : MulAut G5 where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv x := inv_inv x
  right_inv x := inv_inv x
  map_mul' x y := mul_inv x y

private def piZ : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift fun i =>
    if i = 0 then Multiplicative.ofAdd (1, 0) else Multiplicative.ofAdd (0, 1)

private def pairHom {A : Type*} [CommGroup A] (a₀ a₁ : A) :
    Multiplicative (ℤ × ℤ) →* A where
  toFun v := a₀ ^ (Multiplicative.toAdd v).1 * a₁ ^ (Multiplicative.toAdd v).2
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, mul_mul_mul_comm]

private lemma hom_eq_pairHom_comp_piZ {A : Type*} [CommGroup A]
    (f : FreeGroup (Fin 2) →* A) (x : FreeGroup (Fin 2)) :
    f x = pairHom (f (FreeGroup.of 0)) (f (FreeGroup.of 1)) (piZ x) := by
  have h : (pairHom (f (FreeGroup.of 0)) (f (FreeGroup.of 1))).comp piZ = f := by
    apply FreeGroup.lift.symm.injective
    ext i
    fin_cases i <;> simp [piZ, pairHom]
  exact (DFunLike.congr_fun h x).symm

private def detZ (σ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) : ℤ :=
  let v₀ := Multiplicative.toAdd (piZ (σ (FreeGroup.of 0)))
  let v₁ := Multiplicative.toAdd (piZ (σ (FreeGroup.of 1)))
  v₀.1 * v₁.2 - v₀.2 * v₁.1

private lemma detZ_id : detZ (MonoidHom.id (FreeGroup (Fin 2))) = 1 := by
  simp [detZ, piZ]

private lemma detZ_comp (σ τ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    detZ (σ.comp τ) = detZ σ * detZ τ := by
  dsimp [detZ]
  have h0 := hom_eq_pairHom_comp_piZ (piZ.comp σ) (τ (FreeGroup.of 0))
  have h1 := hom_eq_pairHom_comp_piZ (piZ.comp σ) (τ (FreeGroup.of 1))
  simp only [MonoidHom.comp_apply, pairHom, MonoidHom.coe_mk, OneHom.coe_mk] at h0 h1
  have hv0_1 := congrArg (fun p => (Multiplicative.toAdd p).1) h0
  have hv0_2 := congrArg (fun p => (Multiplicative.toAdd p).2) h0
  have hv1_1 := congrArg (fun p => (Multiplicative.toAdd p).1) h1
  have hv1_2 := congrArg (fun p => (Multiplicative.toAdd p).2) h1
  have hfst_smul : ∀ (z : ℤ) (v : ℤ × ℤ), (z • v).1 = z * v.1 := fun _ _ => zsmul_eq_mul _ _
  have hsnd_smul : ∀ (z : ℤ) (v : ℤ × ℤ), (z • v).2 = z * v.2 := fun _ _ => zsmul_eq_mul _ _
  simp only [toAdd_mul, toAdd_zpow, Prod.fst_add, Prod.snd_add, hfst_smul,
    hsnd_smul] at hv0_1 hv0_2 hv1_1 hv1_2
  rw [hv0_1, hv0_2, hv1_1, hv1_2]
  ring

private lemma detZ_aut_sq (σ : MulAut (FreeGroup (Fin 2))) :
    detZ (σ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) = 1 ∨
      detZ (σ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) = -1 := by
  have h : detZ (σ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) *
      detZ (σ.symm : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) = 1 := by
    rw [← detZ_comp, ← detZ_id]
    congr 1
    ext x
    simp
  exact Int.mul_eq_one_iff_eq_one_or_neg_one.mp h |>.imp And.left And.left

private def det5 (f : FreeGroup (Fin 2) →* G5) : ZMod 5 :=
  let a := Multiplicative.toAdd (f (FreeGroup.of 0))
  let b := Multiplicative.toAdd (f (FreeGroup.of 1))
  a.1 * b.2 - a.2 * b.1

private lemma det5_comp (f : FreeGroup (Fin 2) →* G5)
    (σ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) :
    det5 (f.comp σ) = det5 f * (detZ σ : ZMod 5) := by
  dsimp [det5, detZ]
  have h0 := hom_eq_pairHom_comp_piZ f (σ (FreeGroup.of 0))
  have h1 := hom_eq_pairHom_comp_piZ f (σ (FreeGroup.of 1))
  simp only [pairHom, MonoidHom.coe_mk, OneHom.coe_mk] at h0 h1
  have ha1 := congrArg (fun p => (Multiplicative.toAdd p).1) h0
  have ha2 := congrArg (fun p => (Multiplicative.toAdd p).2) h0
  have hb1 := congrArg (fun p => (Multiplicative.toAdd p).1) h1
  have hb2 := congrArg (fun p => (Multiplicative.toAdd p).2) h1
  have hfst_smul : ∀ (z : ℤ) (v : ZMod 5 × ZMod 5), (z • v).1 = (z : ZMod 5) * v.1 :=
    fun _ _ => zsmul_eq_mul _ _
  have hsnd_smul : ∀ (z : ℤ) (v : ZMod 5 × ZMod 5), (z • v).2 = (z : ZMod 5) * v.2 :=
    fun _ _ => zsmul_eq_mul _ _
  simp only [toAdd_mul, toAdd_zpow, Prod.fst_add, Prod.snd_add, hfst_smul,
    hsnd_smul] at ha1 ha2 hb1 hb2
  simp only [ha1, ha2, hb1, hb2]
  push_cast
  ring

private lemma det5_sq_comp (f : FreeGroup (Fin 2) →* G5)
    (σ : MulAut (FreeGroup (Fin 2))) :
    det5 (f.comp σ.toMonoidHom) ^ 2 = det5 f ^ 2 := by
  rw [det5_comp, mul_pow]
  rcases detZ_aut_sq σ with h | h
  · rw [show detZ σ.toMonoidHom = detZ (σ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) from rfl, h]
    norm_num
  · rw [show detZ σ.toMonoidHom = detZ (σ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) from rfl, h]
    norm_num

private lemma det5_inv (f : FreeGroup (Fin 2) →* G5) :
    det5 (invAut.toMonoidHom.comp f) = det5 f := by
  have hinv : ∀ y : G5, invAut.toMonoidHom y = y⁻¹ := fun _ => rfl
  simp only [det5, MonoidHom.comp_apply, hinv, toAdd_inv, Prod.fst_neg, Prod.snd_neg]
  ring

private def phiFun (f : {f : FreeGroup (Fin 2) →* G5 // Function.Surjective f}) :
    {f : FreeGroup (Fin 2) →* G5 // Function.Surjective f} :=
  if det5 f.1 ^ 2 = 1 then f else ⟨invAut.toMonoidHom.comp f.1, invAut.surjective.comp f.2⟩

private lemma phiFun_involutive : Function.Involutive phiFun := by
  intro f
  by_cases h : det5 f.1 ^ 2 = 1
  · simp [phiFun, h]
  · simp only [phiFun, h, ↓reduceIte, det5_inv]
    exact Subtype.ext (MonoidHom.ext fun x => inv_inv (f.1 x))

/-- Refutes the `Aut(F_2)`-equivariant Yoneda property via `G = (ZMod 5)^2`. -/
theorem OMA.solution : type_of% @OMA.S_mo_253581.main := by
  let φ : Equiv.Perm {f : FreeGroup (Fin 2) →* G5 // Function.Surjective f} :=
    phiFun_involutive.toPerm phiFun
  refine ⟨G5, inferInstance, inferInstance, φ, ?_, ?_⟩
  · intro σ f g hg
    change (phiFun g).1 = (phiFun f).1.comp σ.toMonoidHom
    simp only [phiFun, hg, det5_sq_comp]
    split_ifs
    · exact hg
    · simp only [MonoidHom.comp_assoc]
  · rintro ⟨α, hα⟩
    let f₁ : FreeGroup (Fin 2) →* G5 :=
      FreeGroup.lift fun i =>
        if i = 0 then Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5))
        else Multiplicative.ofAdd ((0 : ZMod 5), (1 : ZMod 5))
    have hf₁_surj : Function.Surjective f₁ := by
      intro y
      let x := Multiplicative.toAdd y
      refine ⟨FreeGroup.of 0 ^ x.1.val * FreeGroup.of 1 ^ x.2.val, ?_⟩
      apply Multiplicative.toAdd.injective
      simp only [map_mul, map_pow, f₁, FreeGroup.lift_apply_of, ↓reduceIte,
        Fin.isValue, one_ne_zero, toAdd_mul, toAdd_pow, toAdd_ofAdd,
        Prod.smul_mk, nsmul_eq_mul, mul_one, mul_zero,
        ZMod.natCast_zmod_val, Prod.mk_add_mk, add_zero, zero_add]
      rfl
    let f₂ : FreeGroup (Fin 2) →* G5 :=
      FreeGroup.lift fun i =>
        if i = 0 then Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5))
        else Multiplicative.ofAdd ((0 : ZMod 5), (1 : ZMod 5))
    have hf₂_surj : Function.Surjective f₂ := by
      intro y
      let x := Multiplicative.toAdd y
      refine ⟨FreeGroup.of 0 ^ (3 * x.1).val * FreeGroup.of 1 ^ x.2.val, ?_⟩
      apply Multiplicative.toAdd.injective
      simp only [map_mul, map_pow, f₂, FreeGroup.lift_apply_of, ↓reduceIte,
        Fin.isValue, one_ne_zero, toAdd_mul, toAdd_pow, toAdd_ofAdd,
        Prod.smul_mk, nsmul_eq_mul, mul_one, mul_zero,
        ZMod.natCast_zmod_val, Prod.mk_add_mk, add_zero, zero_add]
      ext
      · have h : (3 : ZMod 5) * 2 = 1 := by decide
        calc
          3 * x.1 * 2 = 3 * 2 * x.1 := by ring
          _ = 1 * x.1 := by rw [h]
          _ = x.1 := one_mul _
      · rfl
    have hdet1 : det5 f₁ ^ 2 = 1 := by
      simp [det5, f₁]
    have hdet2 : det5 f₂ ^ 2 ≠ 1 := by
      have h : det5 f₂ = 2 := by
        simp [det5, f₂]
      rw [h]
      decide
    have hφ1 := DFunLike.congr_fun (hα ⟨f₁, hf₁_surj⟩) (FreeGroup.of 0)
    have hφ2 := DFunLike.congr_fun (hα ⟨f₂, hf₂_surj⟩) (FreeGroup.of 0)
    change (phiFun ⟨f₁, hf₁_surj⟩).1 (FreeGroup.of 0) = α (f₁ (FreeGroup.of 0)) at hφ1
    change (phiFun ⟨f₂, hf₂_surj⟩).1 (FreeGroup.of 0) = α (f₂ (FreeGroup.of 0)) at hφ2
    simp only [phiFun, hdet1, ↓reduceIte, hdet2, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, f₁, f₂, FreeGroup.lift_apply_of] at hφ1 hφ2
    have he10 : α (Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5))) =
        Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5)) := hφ1.symm
    have h20 : Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5)) =
        Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5)) *
          Multiplicative.ofAdd ((1 : ZMod 5), (0 : ZMod 5)) := by
      apply Multiplicative.toAdd.injective
      decide
    have hα20 : α (Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5))) =
        Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5)) := by
      rw [h20, map_mul, he10, ← h20]
    have hbad : (Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5)))⁻¹ =
        Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5)) := by
      calc
        (Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5)))⁻¹ =
            invAut (Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5))) := rfl
        _ = α (Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5))) := hφ2
        _ = Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5)) := hα20
    have hbad' : Multiplicative.toAdd ((Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5)))⁻¹) =
        Multiplicative.toAdd (Multiplicative.ofAdd ((2 : ZMod 5), (0 : ZMod 5))) :=
      congrArg Multiplicative.toAdd hbad
    revert hbad'
    decide
