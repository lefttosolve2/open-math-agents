import OMAStatements.S_mo_206946

open OMA.S_mo_206946

namespace MO206946

private abbrev R := ZMod 7

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

section Cocycles

variable {G : Type*} [Group G]

private def Crossed (χ : G →* Rˣ) (f : G → R) : Prop :=
  ∀ a b, f (a * b) = f a + (χ a : R) * f b

private def CommonKernel (χ : G →* Rˣ) (m : G) : Prop :=
  ∀ f : G → R, Crossed χ f → f m = 0

private theorem crossed_one {χ : G →* Rˣ} {f : G → R} (hf : Crossed χ f) :
    f 1 = 0 := by
  have h := hf 1 1
  simp only [one_mul, map_one, Units.val_one] at h
  linear_combination -h

private theorem common_inv {χ : G →* Rˣ} {m : G} (hm : CommonKernel χ m) :
    CommonKernel χ m⁻¹ := by
  intro f hf
  have h := hf m⁻¹ m
  rw [inv_mul_cancel, crossed_one hf, hm f hf, mul_zero, add_zero] at h
  exact h.symm

-- The principal cocycle forces the character to be trivial on the common kernel.
private theorem common_char {χ : G →* Rˣ} {m : G} (hm : CommonKernel χ m) :
    χ m = 1 := by
  have h := hm (fun a => 1 - (χ a : R)) (by
    intro a b
    simp only [map_mul, Units.val_mul]
    ring)
  exact Units.ext (by simpa using (sub_eq_zero.mp h).symm)

private theorem crossed_conj {χ : G →* Rˣ} {f : G → R} (hf : Crossed χ f)
    (g r : G) (hr : χ r = 1) :
    f (g * r * g⁻¹) = (χ g : R) * f r := by
  have h := hf g g⁻¹
  rw [mul_inv_cancel, crossed_one hf] at h
  rw [hf, hf, map_mul, hr, mul_one]
  linear_combination -h

private theorem common_conj {χ : G →* Rˣ} {m : G} (hm : CommonKernel χ m) (g : G) :
    CommonKernel χ (g * m * g⁻¹) := by
  intro f hf
  rw [crossed_conj hf g m (common_char hm), hm f hf, mul_zero]

private theorem common_transport {χ : G →* Rˣ} (c : G ≃* G) {m : G}
    (hm : CommonKernel χ m) :
    CommonKernel (χ.comp c.symm.toMonoidHom) (c m) := by
  intro f hf
  apply hm (fun a => f (c a))
  intro a b
  simpa [MonoidHom.comp_apply] using hf (c a) (c b)

-- The three terms in the word contribute -f r, -f r, and 2 * f r.
private theorem common_word {χ : G →* Rˣ} {r g : G} (hr : χ r = 1)
    (hg : (χ g : R) = 2) :
    CommonKernel χ (r⁻¹ * r⁻¹ * (g * r * g⁻¹)) := by
  intro f hf
  have h := hf r r⁻¹
  rw [mul_inv_cancel, crossed_one hf, hr, Units.val_one, one_mul] at h
  rw [hf, hf r⁻¹ r⁻¹, crossed_conj hf g r hr, hg]
  simp only [map_mul, map_inv, hr, inv_one, mul_one, Units.val_one, one_mul]
  linear_combination -2 * h

end Cocycles

private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev C₃ := Multiplicative (ZMod 3)

private def swapBit : C₂ := Multiplicative.ofAdd 1

private theorem swapBit_sq : swapBit * swapBit = 1 := by decide

private theorem bit_cases (a : C₂) : a = 1 ∨ a = swapBit := by
  have h : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  exact h a.toAdd

private def swapAction : C₂ →* MulAut (C₃ × C₃) where
  toFun a := if a = 1 then 1 else MulEquiv.prodComm
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases bit_cases a with rfl | rfl
    · simp
    · rcases bit_cases b with rfl | rfl
      · simp
      · have h : swapBit ≠ 1 := by decide
        rw [swapBit_sq]
        simp only [if_neg h]
        ext x <;> rfl

private abbrev Q := SemidirectProduct (C₃ × C₃) C₂ swapAction

private def cubeGen : C₃ := Multiplicative.ofAdd 1

private def twoUnit : Rˣ := ⟨2, 4, by decide, by decide⟩

private def cubeChar : C₃ →* Rˣ where
  toFun a := twoUnit ^ a.toAdd.val
  map_one' := by decide
  map_mul' a b := by
    rw [← pow_add]
    apply pow_eq_pow_of_modEq _ (show twoUnit ^ 3 = 1 by decide)
    change (a.toAdd + b.toAdd).val ≡ a.toAdd.val + b.toAdd.val [MOD 3]
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ _

private theorem cubeChar_values (a : C₃) :
    (cubeChar a : R) = 1 ∨ (cubeChar a : R) = 2 ∨ (cubeChar a : R) = 4 := by
  have h : ∀ b : ZMod 3, (2 : R) ^ b.val = 1 ∨ (2 : R) ^ b.val = 2 ∨
      (2 : R) ^ b.val = 4 := by decide
  simpa [cubeChar, twoUnit] using h a.toAdd

private def x : F := FreeGroup.of 0
private def y : F := FreeGroup.of 1

private def quotient : F →* Q :=
  FreeGroup.lift fun n =>
    if n = 0 then SemidirectProduct.inr swapBit
    else if n = 1 then SemidirectProduct.inl (1, cubeGen)
    else 1

private theorem quotient_x : quotient x = SemidirectProduct.inr swapBit := by
  simp [x, quotient]

private theorem quotient_y : quotient y = SemidirectProduct.inl (1, cubeGen) := by
  simp [y, quotient]

private def parity : F →* C₂ := SemidirectProduct.rightHom.comp quotient
private abbrev L : Subgroup F := parity.ker

private theorem parity_x : parity x = swapBit := by simp [parity, quotient_x]

private def yL : L := ⟨y, by simp [L, parity, quotient_y]⟩

private def firstCoord : L →* C₃ where
  toFun a := (quotient a).left.1
  map_one' := by simp
  map_mul' a b := by
    have ha : (quotient a).right = 1 := a.property
    change (quotient ((a : F) * (b : F))).left.1 =
      (quotient a).left.1 * (quotient b).left.1
    simp [map_mul, SemidirectProduct.mul_left, ha]

private def χ : L →* Rˣ := cubeChar.comp firstCoord

private def conjugate : L ≃* L := MulAut.conjNormal x
private def χ' : L →* Rˣ := χ.comp conjugate.symm.toMonoidHom

private theorem χ_y : χ yL = 1 := by
  change cubeChar (quotient y).left.1 = 1
  rw [quotient_y]
  exact map_one cubeChar

private theorem swap_y (e : C₂) (he : e = swapBit) :
    (SemidirectProduct.inr e * (SemidirectProduct.inl (1, cubeGen) : Q) *
        SemidirectProduct.inr e⁻¹).left.1 = cubeGen := by
  rw [← SemidirectProduct.inl_aut]
  subst e
  have h : swapBit ≠ 1 := by decide
  simp [swapAction, h]
  rfl

private theorem χ_conj_y : (χ (conjugate yL) : R) = 2 := by
  change (cubeChar (quotient (↑(MulAut.conjNormal x yL) : F)).left.1 : R) = 2
  rw [MulAut.conjNormal_apply, map_mul, map_mul, map_inv]
  change (cubeChar (quotient x * quotient y * (quotient x)⁻¹).left.1 : R) = 2
  rw [quotient_x, quotient_y, ← map_inv, swap_y _ rfl]
  decide

private theorem χ'_y : (χ' yL : R) = 2 := by
  change (cubeChar (quotient (↑((MulAut.conjNormal x).symm yL) : F)).left.1 : R) = 2
  rw [MulAut.conjNormal_symm_apply, map_mul, map_mul, map_inv]
  change (cubeChar ((quotient x)⁻¹ * quotient y * quotient x).left.1 : R) = 2
  rw [quotient_x, quotient_y, ← map_inv]
  have hx : swapBit⁻¹ = swapBit := by decide
  have h := swap_y _ hx
  simp only [inv_inv] at h
  rw [h]
  decide

private theorem χ'_conj_y : χ' (conjugate yL) = 1 := by
  simpa [χ', MonoidHom.comp_apply] using χ_y

private def t : L := (yL⁻¹ * yL⁻¹ * (conjugate yL * yL * (conjugate yL)⁻¹))⁻¹

private theorem t_common : CommonKernel χ t :=
  common_inv (common_word χ_y χ_conj_y)

private theorem χ'_t : (χ' t : R) = 2 := by
  have hy : χ' yL = twoUnit := Units.ext χ'_y
  simp only [t, map_inv, map_mul, χ'_conj_y, hy, inv_one]
  decide

private def representation : L →* Matrix.GeneralLinearGroup (Fin 1) R :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp χ

private theorem act_representation (a : L) (v : Fin 1 → R) (i : Fin 1) :
    act representation a v i = (χ a : R) * v i := by
  change ((Matrix.scalar (Fin 1) (χ a : R)).mulVec v) i = _
  simp [Matrix.scalar_apply]

private theorem representation_irred : IsIrred representation := by
  refine ⟨by decide, fun W _ => ?_⟩
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  have hx : ∃ v ∈ W, v ≠ 0 := by
    rw [Submodule.eq_bot_iff] at hW
    push Not at hW
    exact hW
  obtain ⟨v, hv, hne⟩ := hx
  have h0 : v 0 ≠ 0 := by
    intro hz
    apply hne
    funext i
    fin_cases i
    exact hz
  apply top_unique
  intro u _
  have hu := W.smul_mem (u 0 / v 0) hv
  convert hu using 1
  funext i
  fin_cases i
  exact (div_mul_cancel₀ (u 0) h0).symm

private def generated : Subgroup F := Subgroup.closure (M representation ∪ {x})

private theorem x_mem : x ∈ generated :=
  Subgroup.subset_closure (Or.inr rfl)

private theorem common_mem {a : L} (ha : CommonKernel χ a) : (a : F) ∈ generated := by
  apply Subgroup.subset_closure
  left
  refine ⟨a.property, ?_⟩
  intro f hf
  have hscalar : Crossed χ (fun b => f b 0) := by
    intro b c
    have h := congrFun (hf b c) (0 : Fin 1)
    simpa only [Pi.add_apply, act_representation] using h
  funext i
  fin_cases i
  exact ha _ hscalar

private theorem common'_mem {a : L} (ha : CommonKernel χ' a) : (a : F) ∈ generated := by
  have h : CommonKernel χ (conjugate.symm a) := by
    have hh := common_transport conjugate.symm ha
    have hc : χ'.comp conjugate.symm.symm.toMonoidHom = χ := by
      apply MonoidHom.ext
      intro b
      simp [χ', MonoidHom.comp_apply]
    rwa [hc] at hh
  have hh := common_mem h
  rw [show (a : F) = x * (conjugate.symm a : F) * x⁻¹ by
    rw [← MulAut.conjNormal_apply]
    exact congrArg Subtype.val (conjugate.apply_symm_apply a).symm]
  exact generated.mul_mem (generated.mul_mem x_mem hh) (generated.inv_mem x_mem)

private theorem t_mem : (t : F) ∈ generated := common_mem t_common

-- A word in the second common kernel and a conjugate of t in the first
-- give the inverse of any element on which the second character is trivial.
private theorem ker_χ'_mem (r : L) (hr : χ' r = 1) : (r : F) ∈ generated := by
  have hw := common'_mem (common_word hr χ'_t)
  have hv := common_mem (common_conj t_common r⁻¹)
  have hprod := generated.mul_mem (generated.mul_mem hw t_mem) (generated.inv_mem hv)
  have heq :
      (r⁻¹ * r⁻¹ * (t * r * t⁻¹)) * t * (r⁻¹ * t * (r⁻¹)⁻¹)⁻¹ = r⁻¹ := by group
  rw [← Subgroup.coe_mul, ← Subgroup.coe_inv, ← Subgroup.coe_mul, heq] at hprod
  exact generated.inv_mem_iff.mp (by simpa using hprod)

private theorem mem_of_same_char (a b : L) (hb : (b : F) ∈ generated)
    (h : (χ' a : R) = (χ' b : R)) : (a : F) ∈ generated := by
  have hchar : χ' a = χ' b := Units.ext h
  have hab := ker_χ'_mem (a * b⁻¹) (by simp [hchar])
  have hm := generated.mul_mem hab hb
  simpa using hm

private theorem L_mem (a : L) : (a : F) ∈ generated := by
  have h := cubeChar_values (firstCoord (conjugate.symm a))
  change (χ' a : R) = 1 ∨ (χ' a : R) = 2 ∨ (χ' a : R) = 4 at h
  rcases h with h | h | h
  · exact ker_χ'_mem a (Units.ext (by simpa using h))
  · exact mem_of_same_char a t t_mem (h.trans χ'_t.symm)
  · refine mem_of_same_char a (t ^ 2) (by simpa using generated.pow_mem t_mem 2) ?_
    rw [h, map_pow, Units.val_pow_eq_pow_val, χ'_t]
    decide

private theorem generated_top : generated = ⊤ := by
  apply (Subgroup.eq_top_iff' _).mpr
  intro a
  rcases bit_cases (parity a) with h | h
  · exact L_mem ⟨a, h⟩
  · have hax : a * x⁻¹ ∈ L := by
      change parity (a * x⁻¹) = 1
      rw [map_mul, map_inv, h, parity_x, mul_inv_cancel]
    simpa using generated.mul_mem (L_mem ⟨a * x⁻¹, hax⟩) x_mem

end MO206946

open MO206946 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206946.main) := by
  intro h
  have hL : L.FiniteIndex := by infer_instance
  exact h 7 1 L representation (by decide) hL representation_irred ⟨x, generated_top⟩
