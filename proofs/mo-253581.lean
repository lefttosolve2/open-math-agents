import OMAStatements.S_mo_253581

namespace OMA.X_mo_253581

abbrev F2 := FreeGroup (Fin 2)
abbrev G := Multiplicative (Fin 2 → ZMod 5)

def ex (k : Fin 2) : F2 →* Multiplicative ℤ :=
  FreeGroup.lift (fun j => if j = k then Multiplicative.ofAdd 1 else 1)

lemma ex_of (k j : Fin 2) : ex k (FreeGroup.of j) = if j = k then Multiplicative.ofAdd 1 else 1 := by
  simp [ex]

lemma decomp {H : Type} [CommGroup H] (f : F2 →* H) (w : F2) :
    f w = ∏ k : Fin 2, f (FreeGroup.of k) ^ (Multiplicative.toAdd (ex k w)) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x =>
    rw [Finset.prod_eq_single x]
    · simp [ex_of]
    · intro b _ hb
      rw [ex_of, if_neg (Ne.symm hb)]
      simp
    · simp
  | inv_of x ih =>
    rw [map_inv, ih]
    simp only [map_inv, toAdd_inv, zpow_neg]
    rw [Finset.prod_inv_distrib]
  | mul x y hx hy =>
    rw [map_mul, hx, hy, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    rw [map_mul, toAdd_mul, zpow_add]

def Mσ (σ : MulAut F2) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun k j => Multiplicative.toAdd (ex k (σ (FreeGroup.of j)))

lemma Mσ_mul_inv (σ : MulAut F2) : Mσ σ * Mσ σ⁻¹ = 1 := by
  ext k j
  have h := decomp ((ex k).comp σ.toMonoidHom) (σ⁻¹ (FreeGroup.of j))
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom] at h
  have h2 : σ (σ⁻¹ (FreeGroup.of j)) = FreeGroup.of j := by
    rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
  rw [h2] at h
  have h3 := congrArg Multiplicative.toAdd h
  rw [toAdd_prod] at h3
  simp only [toAdd_zpow, smul_eq_mul] at h3
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Mσ, Matrix.of_apply]
  rw [ex_of] at h3
  have h4 : ∑ x, Multiplicative.toAdd ((ex k) (σ (FreeGroup.of x))) *
      Multiplicative.toAdd ((ex x) (σ⁻¹ (FreeGroup.of j))) =
      Multiplicative.toAdd (if j = k then Multiplicative.ofAdd (1 : ℤ) else 1) := by
    rw [h3]
    exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  rw [h4]
  split_ifs with h5 h6 h6
  · rfl
  · exact absurd h5.symm h6
  · exact absurd h6.symm h5
  · rfl

lemma det_Mσ (σ : MulAut F2) : (Mσ σ).det = 1 ∨ (Mσ σ).det = -1 := by
  have h := congrArg Matrix.det (Mσ_mul_inv σ)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact Int.eq_one_or_neg_one_of_mul_eq_one h

def Amat (f : F2 →* G) : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun i j => Multiplicative.toAdd (f (FreeGroup.of j)) i

lemma Amat_comp (f : F2 →* G) (σ : MulAut F2) :
    Amat (f.comp σ.toMonoidHom) = Amat f * (Mσ σ).map (Int.cast : ℤ → ZMod 5) := by
  ext i j
  simp only [Amat, Matrix.of_apply, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, Matrix.mul_apply, Matrix.map_apply, Mσ]
  rw [decomp f (σ (FreeGroup.of j)), toAdd_prod, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [toAdd_zpow, Pi.smul_apply, zsmul_eq_mul, mul_comm]

lemma det_sq_comp (f : F2 →* G) (σ : MulAut F2) :
    (Amat (f.comp σ.toMonoidHom)).det ^ 2 = (Amat f).det ^ 2 := by
  rw [Amat_comp, Matrix.det_mul]
  have : ((Mσ σ).map (Int.cast : ℤ → ZMod 5)).det = (((Mσ σ).det : ℤ) : ZMod 5) := by
    have := RingHom.map_det (Int.castRingHom (ZMod 5)) (Mσ σ)
    simpa using this.symm
  rw [this, mul_pow]
  rcases det_Mσ σ with h | h <;> rw [h] <;> simp


abbrev Surj := {f : F2 →* G // Function.Surjective f}

lemma inv_surj (f : Surj) : Function.Surjective (f.1⁻¹) := by
  intro y
  obtain ⟨w, hw⟩ := f.2 y⁻¹
  exact ⟨w, by show (f.1 w)⁻¹ = y; rw [hw, inv_inv]⟩

def finv (f : Surj) : Surj := ⟨f.1⁻¹, inv_surj f⟩

lemma Amat_inv (f : F2 →* G) : (Amat f⁻¹).det = (Amat f).det := by
  have : Amat f⁻¹ = - Amat f := by
    ext i j
    simp [Amat]
  rw [this, Matrix.det_neg]
  simp

def phiFun (f : Surj) : Surj := if (Amat f.1).det ^ 2 = 1 then f else finv f

lemma phi_invol : Function.Involutive phiFun := by
  intro f
  unfold phiFun
  by_cases h : (Amat f.1).det ^ 2 = 1
  · rw [if_pos h, if_pos h]
  · rw [if_neg h]
    have h' : ¬ (Amat (finv f).1).det ^ 2 = 1 := by
      simp only [finv]
      rw [Amat_inv]
      exact h
    rw [if_neg h']
    apply Subtype.ext
    simp [finv]

def fc (c : Fin 2 → ZMod 5) : F2 →* G :=
  FreeGroup.lift (fun j => Multiplicative.ofAdd (Pi.single j (c j)))

lemma fc_of (c : Fin 2 → ZMod 5) (j : Fin 2) :
    fc c (FreeGroup.of j) = Multiplicative.ofAdd (Pi.single j (c j)) := by
  simp [fc]

lemma fc_surj (c : Fin 2 → ZMod 5) (d : Fin 2 → ZMod 5) (hcd : ∀ j, c j * d j = 1) :
    Function.Surjective (fc c) := by
  intro y
  refine ⟨FreeGroup.of 0 ^ ((Multiplicative.toAdd y 0 * d 0).val : ℤ) *
    FreeGroup.of 1 ^ ((Multiplicative.toAdd y 1 * d 1).val : ℤ), ?_⟩
  rw [map_mul, map_zpow, map_zpow, fc_of, fc_of]
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul, toAdd_zpow, toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd]
  funext i
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_val, ZMod.intCast_cast, ZMod.cast_id', id_eq]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.single_eq_same]
    rw [Pi.single_eq_of_ne (by decide), mul_zero, add_zero]
    have := hcd 0
    linear_combination (Multiplicative.toAdd y 0) * this
  · simp only [Fin.mk_one, Fin.isValue, Pi.single_eq_same]
    rw [Pi.single_eq_of_ne (by decide), mul_zero, zero_add]
    have := hcd 1
    linear_combination (Multiplicative.toAdd y 1) * this

lemma Amat_fc (c : Fin 2 → ZMod 5) : (Amat (fc c)).det = c 0 * c 1 := by
  rw [Matrix.det_fin_two]
  simp [Amat, fc_of]

theorem X_main :
    ∃ (G : Type) (_ : Group G) (_ : Finite G)
      (φ : Equiv.Perm {f : FreeGroup (Fin 2) →* G // Function.Surjective f}),
      (∀ (σ : MulAut (FreeGroup (Fin 2)))
          (f g : {f : FreeGroup (Fin 2) →* G // Function.Surjective f}),
          g.1 = f.1.comp σ.toMonoidHom → (φ g).1 = (φ f).1.comp σ.toMonoidHom) ∧
      ¬ ∃ α : MulAut G, ∀ f, (φ f).1 = α.toMonoidHom.comp f.1 := by
  refine ⟨G, inferInstance, inferInstance, phi_invol.toPerm _, ?_, ?_⟩
  · intro σ f g hg
    simp only [Function.Involutive.coe_toPerm]
    have hdet : (Amat g.1).det ^ 2 = (Amat f.1).det ^ 2 := by rw [hg, det_sq_comp]
    unfold phiFun
    by_cases h : (Amat f.1).det ^ 2 = 1
    · rw [if_pos (hdet.trans h), if_pos h]
      exact hg
    · rw [if_neg (by rw [hdet]; exact h), if_neg h]
      simp only [finv]
      rw [hg]
      ext w
      simp
  · rintro ⟨α, hα⟩
    let f1 : Surj := ⟨fc (fun _ => 1), fc_surj _ (fun _ => 1) (fun _ => by simp)⟩
    let f2 : Surj := ⟨fc (fun j => if j = 0 then 2 else 1),
      fc_surj _ (fun j => if j = 0 then 3 else 1) (fun j => by split_ifs <;> decide)⟩
    have h1 : phiFun f1 = f1 := by
      unfold phiFun
      rw [if_pos]
      show (Amat (fc (fun _ => 1))).det ^ 2 = 1
      rw [Amat_fc]
      decide
    have h2 : phiFun f2 = finv f2 := by
      unfold phiFun
      rw [if_neg]
      show ¬ (Amat (fc (fun j => if j = 0 then 2 else 1))).det ^ 2 = 1
      rw [Amat_fc]
      decide
    have e1 := hα f1
    have e2 := hα f2
    simp only [Function.Involutive.coe_toPerm] at e1 e2
    rw [h1] at e1
    rw [h2] at e2
    have a1 := DFunLike.congr_fun e1 (FreeGroup.of 0)
    have a2 := DFunLike.congr_fun e2 (FreeGroup.of 0)
    simp only [f1, f2, finv, MonoidHom.comp_apply, MonoidHom.inv_apply, fc_of,
      MulEquiv.coe_toMonoidHom] at a1 a2
    have k : (Multiplicative.ofAdd (Pi.single (0 : Fin 2) (2 : ZMod 5)) : G) =
        Multiplicative.ofAdd (Pi.single (0 : Fin 2) (1 : ZMod 5)) ^ 2 := by decide
    simp only [Fin.isValue, if_pos] at a2
    rw [k, map_pow, ← a1, ← k] at a2
    revert a2
    decide

end OMA.X_mo_253581

theorem OMA.solution : type_of% @OMA.S_mo_253581.main := OMA.X_mo_253581.X_main
