import OMAStatements.S_mo_130667

namespace ZetaAux
open OMA.S_mo_130667
open scoped commutatorElement

structure Heisenberg where
  x : ZMod 3
  y : ZMod 3
  z : ZMod 3
  deriving DecidableEq

def coordinates : (ZMod 3 × ZMod 3 × ZMod 3) ≃ Heisenberg where
  toFun v := ⟨v.1, v.2.1, v.2.2⟩
  invFun v := (v.x, v.y, v.z)
  left_inv := by rintro ⟨x, y, z⟩; rfl
  right_inv := by rintro ⟨x, y, z⟩; rfl

instance : Fintype Heisenberg := Fintype.ofEquiv _ coordinates

instance : Group Heisenberg where
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩
  one := ⟨0, 0, 0⟩
  inv a := ⟨-a.x, -a.y, -a.z + a.x * a.y⟩
  mul_assoc := by
    rintro ⟨x, y, z⟩ ⟨a, b, c⟩ ⟨u, v, w⟩
    change Heisenberg.mk (x + a + u) (y + b + v) (z + c + x * b + w + (x + a) * v) =
      Heisenberg.mk (x + (a + u)) (y + (b + v)) (z + (c + w + a * v) + x * (b + v))
    congr 1 <;> ring
  one_mul := by
    rintro ⟨x, y, z⟩
    change Heisenberg.mk (0 + x) (0 + y) (0 + z + 0 * y) = _
    simp
  mul_one := by
    rintro ⟨x, y, z⟩
    change Heisenberg.mk (x + 0) (y + 0) (z + 0 + x * 0) = _
    simp
  inv_mul_cancel := by
    rintro ⟨x, y, z⟩
    change Heisenberg.mk (-x + x) (-y + y) (-z + x*y + z + (-x)*y) =
      Heisenberg.mk 0 0 0
    congr 1 <;> ring

lemma order_heisenberg : Nat.card Heisenberg = 27 := by
  rw [← Nat.card_congr coordinates]
  simp

lemma center_coords (a : Heisenberg) : a ∈ Subgroup.center Heisenberg ↔ a.x = 0 ∧ a.y = 0 := by
  rw [Subgroup.mem_center_iff]
  revert a
  decide

lemma center_order : Nat.card (Subgroup.center Heisenberg) = 3 := by
  let e : (Subgroup.center Heisenberg) ≃ ZMod 3 :=
    { toFun := fun a => a.val.z
      invFun := fun z => ⟨⟨0, 0, z⟩, (center_coords _).2 ⟨rfl, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨x, y, z⟩, h⟩
        obtain ⟨hx, hy⟩ := (center_coords _).1 h
        change x = 0 at hx
        change y = 0 at hy
        subst x
        subst y
        rfl
      right_inv := fun _ => rfl }
  simpa using Nat.card_congr e

lemma comm_eq_center : commutator Heisenberg = Subgroup.center Heisenberg := by
  apply le_antisymm
  · rw [commutator_def, Subgroup.commutator_le]
    have h : ∀ a b : Heisenberg, (⁅a,b⁆ : Heisenberg).x = 0 ∧
        (⁅a,b⁆ : Heisenberg).y = 0 := by decide
    exact fun a _ b _ => (center_coords _).2 (h a b)
  · rintro ⟨x, y, z⟩ hz
    obtain ⟨hx, hy⟩ := (center_coords _).1 hz
    change x = 0 at hx
    change y = 0 at hy
    subst x
    subst y
    have h : ∀ z : ZMod 3, ⁅(⟨1, 0, 0⟩ : Heisenberg), (⟨0, z, 0⟩ : Heisenberg)⁆ =
        (⟨0, 0, z⟩ : Heisenberg) := by decide
    rw [← h z, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

def projX : Heisenberg →* Multiplicative (ZMod 3) where
  toFun a := Multiplicative.ofAdd a.x
  map_one' := rfl
  map_mul' _ _ := rfl

def projY : Heisenberg →* Multiplicative (ZMod 3) where
  toFun a := Multiplicative.ofAdd a.y
  map_one' := rfl
  map_mul' _ _ := rfl

lemma frattini_eq_center : frattini Heisenberg = Subgroup.center Heisenberg := by
  apply le_antisymm
  · have hc : IsCoatom (⊥ : Subgroup (Multiplicative (ZMod 3))) := by
      have hp : (Nat.card (Multiplicative (ZMod 3))).Prime := by simpa using Nat.prime_three
      let : Fact (Nat.card (Multiplicative (ZMod 3))).Prime := ⟨hp⟩
      refine ⟨bot_ne_top, fun H hH => ?_⟩
      exact H.eq_bot_or_eq_top_of_prime_card.resolve_left (ne_of_gt hH)
    have hx := frattini_le_coatom
      (Subgroup.isCoatom_comap_of_surjective
        (φ := projX) (fun u => ⟨⟨u.toAdd, 0, 0⟩, rfl⟩) hc)
    have hy := frattini_le_coatom
      (Subgroup.isCoatom_comap_of_surjective
        (φ := projY) (fun u => ⟨⟨0, u.toAdd, 0⟩, rfl⟩) hc)
    exact fun a ha => (center_coords a).2
      ⟨Subgroup.mem_bot.mp (hx ha), Subgroup.mem_bot.mp (hy ha)⟩
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hp : IsPGroup 3 Heisenberg := IsPGroup.iff_card.mpr ⟨3, order_heisenberg⟩
    let : Group.IsNilpotent Heisenberg := hp.isNilpotent
    unfold frattini Order.radical
    apply le_iInf
    intro M
    apply le_iInf
    intro hM
    by_contra h
    have ht : M ⊔ Subgroup.center Heisenberg = ⊤ :=
      hM.2 _ (lt_of_le_of_ne le_sup_left (fun he => h (by
        rw [he]
        exact le_sup_right)))
    let : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
    rw [← comm_eq_center] at h
    exact h (Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top ht inferInstance)

def rotate : Heisenberg ≃* Heisenberg where
  toFun a := ⟨a.y, -a.x, a.z - a.x * a.y⟩
  invFun a := ⟨-a.y, a.x, a.z - a.x * a.y⟩
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

lemma rotate_fixes_center : FixesCenter rotate := by
  intro a ha
  have h : ∀ a : Heisenberg, a.x = 0 ∧ a.y = 0 → rotate a = a := by decide
  exact h a ((center_coords a).1 ha)

abbrev BasisIndex := Heisenberg ⊕ ZMod 3

def actionPerm (a : Heisenberg) : Equiv.Perm BasisIndex :=
  Equiv.sumCongr (Equiv.mulLeft a) (Equiv.addLeft a.x)

def permRep : Heisenberg →* Equiv.Perm BasisIndex where
  toFun := actionPerm
  map_one' := by
    ext (i | j)
    · exact congrArg Sum.inl (one_mul i)
    · exact congrArg Sum.inr (zero_add j)
  map_mul' a b := by
    ext (i | j)
    · exact congrArg Sum.inl (mul_assoc a b i)
    · exact congrArg Sum.inr (add_assoc a.x b.x j)

def rep : Heisenberg →* Matrix.GeneralLinearGroup BasisIndex ℂ :=
  (Matrix.permMatrixHom.comp permRep).toHomUnits

lemma permRep_injective : Function.Injective permRep := by
  intro a b hab
  have h : Sum.inl (a * 1) = (Sum.inl (b * 1) : BasisIndex) :=
    DFunLike.congr_fun hab (Sum.inl 1)
  simpa using h

lemma rep_injective : Function.Injective rep := by
  intro a b h
  have he : (permRep a)⁻¹ = (permRep b)⁻¹ := by
    ext i
    have hm : (↑(rep a) : Matrix BasisIndex BasisIndex ℂ) i ((permRep a)⁻¹ i) =
        (↑(rep b) : Matrix BasisIndex BasisIndex ℂ) i ((permRep a)⁻¹ i) := by rw [h]
    by_contra hn
    have hn' : (permRep b)⁻¹ i ≠ (permRep a)⁻¹ i := Ne.symm hn
    change ((permRep a)⁻¹).permMatrix ℂ i ((permRep a)⁻¹ i) =
      ((permRep b)⁻¹).permMatrix ℂ i ((permRep a)⁻¹ i) at hm
    apply hn'
    simpa [Equiv.toPEquiv_apply, PEquiv.toMatrix] using hm
  exact permRep_injective (inv_injective he)

def witness : Heisenberg := ⟨0, 1, 0⟩

lemma trace_witness : Matrix.trace (↑(rep witness) : Matrix BasisIndex BasisIndex ℂ) = 3 := by
  change Matrix.trace (((permRep witness)⁻¹).permMatrix ℂ) = 3
  rw [Matrix.trace_permutation (R := ℂ) ((permRep witness)⁻¹)]
  have h : Function.fixedPoints (⇑((permRep witness)⁻¹)) =
      Set.range (Sum.inr : ZMod 3 → BasisIndex) := by
    ext (i | j)
    · have hl : ∀ i : Heisenberg, (permRep witness)⁻¹ (Sum.inl i) ≠ Sum.inl i := by decide
      simpa [Function.fixedPoints, Function.IsFixedPt] using hl i
    · have hr : ∀ j : ZMod 3, (permRep witness)⁻¹ (Sum.inr j) = Sum.inr j := by decide
      change ((permRep witness)⁻¹ (Sum.inr j) = Sum.inr j) ↔
        Sum.inr j ∈ Set.range (Sum.inr : ZMod 3 → BasisIndex)
      exact ⟨fun _ => ⟨j, rfl⟩, fun _ => hr j⟩
  rw [h, Set.ncard_range_of_injective Sum.inr_injective]
  simp

lemma trace_rotate : Matrix.trace (↑(rep (rotate witness)) : Matrix BasisIndex BasisIndex ℂ) = 0 := by
  change Matrix.trace (((permRep (rotate witness))⁻¹).permMatrix ℂ) = 0
  rw [Matrix.trace_permutation (R := ℂ) ((permRep (rotate witness))⁻¹)]
  have h : Function.fixedPoints (⇑((permRep (rotate witness))⁻¹)) = ∅ := by
    ext i
    have hd : ∀ i : BasisIndex, (permRep (rotate witness))⁻¹ i ≠ i := by decide
    change ((permRep (rotate witness))⁻¹ i = i) ↔ i ∈ (∅ : Set BasisIndex)
    simp only [Set.mem_empty_iff_false, iff_false]
    exact hd i
  rw [h]
  simp

end ZetaAux

open OMA.S_mo_130667 ZetaAux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130667.main) := by
  intro h
  have he : Extraspecial Heisenberg 3 := ⟨center_order, comm_eq_center, frattini_eq_center⟩
  obtain ⟨s, hs⟩ := (h Heisenberg 3 1 (by decide) (by decide) order_heisenberg he
    ℂ BasisIndex rep rep_injective).1 rotate rotate_fixes_center
  let u := Matrix.SpecialLinearGroup.toGL s
  have hh : rep (rotate witness) = u * rep witness * u⁻¹ := hs witness
  have ht : Matrix.trace (↑(rep (rotate witness)) : Matrix BasisIndex BasisIndex ℂ) =
      Matrix.trace (↑(rep witness) : Matrix BasisIndex BasisIndex ℂ) := by
    rw [hh, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [trace_rotate, trace_witness] at ht
  norm_num at ht
