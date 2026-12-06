import OMAStatements.S_mo_196018

open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped Classical

noncomputable section

namespace OMA.P_mo_196018

open OMA.S_mo_196018

variable {K : Type*} [Field K]

private theorem root_affine_pow {K : Type*} [Field K] [IsAlgClosed K] {q : ℕ}
    (hq : 1 < q) (a b : K) : ∃ z : K, z ^ q = z * a + b := by
  let P : K[X] := X ^ q - (C a * X + C b)
  have hdegree : (C a * X + C b : K[X]).natDegree < (X ^ q : K[X]).natDegree := by
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt (by
      apply natDegree_add_le_of_degree_le
      · exact (natDegree_mul_le).trans (by simp)
      · simp) hq
  have hP : P.natDegree = q := by
    rw [show P = X ^ q - (C a * X + C b) by rfl,
      natDegree_sub_eq_left_of_natDegree_lt hdegree, natDegree_X_pow]
  have hn : P.degree ≠ 0 := by
    have hne : P ≠ 0 := fun he => (Nat.ne_of_gt (zero_lt_one.trans hq)) (by simpa [he] using hP.symm)
    rw [degree_eq_natDegree hne, hP]
    exact ne_of_gt (WithBot.coe_lt_coe.mpr (zero_lt_one.trans hq))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P hn
  exact ⟨z, sub_eq_zero.mp (by simpa [P, IsRoot.def, mul_comm a z] using hz)⟩

private theorem lang_change {K : Type*} [Field K] [IsAlgClosed K] (p n : ℕ) [ExpChar K p]
    (hq : 1 < p ^ n) (A : VariableChange K) :
    ∃ B : VariableChange K, B.map (iterateFrobenius K p n) = B * A := by
  let q := p ^ n
  let σ := iterateFrobenius K p n
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (A.u : K)
    (show 0 < q - 1 by exact Nat.sub_pos_of_lt hq)
  have hun : u ≠ 0 := by
    intro hu0
    have hpos : q - 1 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hq)
    exact A.u.ne_zero (by simpa [hu0, hpos] using hu.symm)
  have uF : σ u = u * (A.u : K) := by
    change u ^ q = _
    have hstep : q = (q - 1) + 1 := (Nat.sub_add_cancel hq.le).symm
    calc
      u ^ q = u ^ (q - 1) * u := by rw [← pow_succ, ← hstep]
      _ = _ := by rw [hu, mul_comm]
  obtain ⟨r, hr⟩ := root_affine_pow hq ((A.u : K) ^ 2) A.r
  obtain ⟨s, hs⟩ := root_affine_pow hq (A.u : K) A.s
  obtain ⟨t, ht⟩ := root_affine_pow hq ((A.u : K) ^ 3)
    (r * A.s * (A.u : K) ^ 2 + A.t)
  let B : VariableChange K := ⟨Units.mk0 u hun, r, s, t⟩
  refine ⟨B, ?_⟩
  apply VariableChange.ext
  · apply Units.ext
    simpa [B, VariableChange.map, VariableChange.mul_def] using uF
  · simpa [B, VariableChange.map, VariableChange.mul_def, iterateFrobenius_def] using hr
  · simpa [B, VariableChange.map, VariableChange.mul_def, iterateFrobenius_def, mul_comm] using hs
  · simpa [B, VariableChange.map, VariableChange.mul_def, iterateFrobenius_def, add_assoc] using ht

private theorem point_some_equal {V : WeierstrassCurve K} {x y x' y' : K}
    {h : V.toAffine.Nonsingular x y} {h' : V.toAffine.Nonsingular x' y'}
    (hx : x = x') (hy : y = y') : Point.some x y h = Point.some x' y' h' := by
  subst x'; subst y'; rfl

private theorem equation_change (W : WeierstrassCurve K) (C : VariableChange K) (x y : K) :
    (C • W).toAffine.Equation x y ↔ W.toAffine.Equation (CX C x) (CY C x y) := by
  rw [equation_iff', equation_iff']
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have h : (CY C x y ^ 2 + W.a₁ * CX C x * CY C x y + W.a₃ * CY C x y -
      (CX C x ^ 3 + W.a₂ * CX C x ^ 2 + W.a₄ * CX C x + W.a₆)) =
      (C.u : K) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
        (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [CX, CY, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
    field_simp; ring
  change _ ↔ _ = 0
  rw [h, mul_eq_zero]
  simp [hu]

private theorem negY_change (W : WeierstrassCurve K) (C : VariableChange K) (x y : K) :
    W.toAffine.negY (CX C x) (CY C x y) = CY C x ((C • W).toAffine.negY x y) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [CX, CY, negY, WeierstrassCurve.toAffine, variableChange_a₁,
    variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp; ring

private theorem pointX_injective (C : VariableChange K) : Function.Injective (CX C) := by
  intro x y h
  exact mul_left_cancel₀ (pow_ne_zero 2 C.u.ne_zero) (add_right_cancel h)

private theorem pointY_injective (C : VariableChange K) (x : K) : Function.Injective (CY C x) := by
  intro y z h
  exact mul_left_cancel₀ (pow_ne_zero 3 C.u.ne_zero) (add_right_cancel (add_right_cancel h))

private theorem polyX_change (W : WeierstrassCurve K) (C : VariableChange K) (x y : K) :
    W.toAffine.polynomialX.evalEval (CX C x) (CY C x y) =
      (C.u : K)^4 * (C • W).toAffine.polynomialX.evalEval x y -
        (C.u : K)^3 * C.s * (C • W).toAffine.polynomialY.evalEval x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [CX, CY, evalEval_polynomialX, evalEval_polynomialY, WeierstrassCurve.toAffine,
    variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    Units.val_inv_eq_inv_val]
  field_simp; ring

private theorem polyY_change (W : WeierstrassCurve K) (C : VariableChange K) (x y : K) :
    W.toAffine.polynomialY.evalEval (CX C x) (CY C x y) =
      (C.u : K)^3 * (C • W).toAffine.polynomialY.evalEval x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [CX, CY, evalEval_polynomialY, WeierstrassCurve.toAffine,
    variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp; ring

private theorem nonsingular_change (W : WeierstrassCurve K) (C : VariableChange K) (x y : K) :
    (C • W).toAffine.Nonsingular x y ↔ W.toAffine.Nonsingular (CX C x) (CY C x y) := by
  rw [Nonsingular, Nonsingular, equation_change W C, polyX_change, polyY_change]
  have h₃ : (C.u : K)^3 ≠ 0 := pow_ne_zero _ C.u.ne_zero
  have h₄ : (C.u : K)^4 ≠ 0 := pow_ne_zero _ C.u.ne_zero
  by_cases hY : (C • W).toAffine.polynomialY.evalEval x y = 0 <;> simp [hY, h₃, h₄]

private theorem slope_change (W : WeierstrassCurve K) (C : VariableChange K)
    [DecidableEq K] {x₁ x₂ y₁ y₂ : K}
    (hy : ¬ (x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂))
    (h₁ : (C • W).toAffine.Equation x₁ y₁)
    (h₂ : (C • W).toAffine.Equation x₂ y₂) :
    W.toAffine.slope (CX C x₁) (CX C x₂) (CY C x₁ y₁) (CY C x₂ y₂) =
      (C.u : K) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst x₂
    have hy' : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h => hy ⟨rfl, h⟩
    have he : y₁ = y₂ := Y_eq_of_Y_ne h₁ h₂ rfl hy'
    subst y₂
    have hyold : CY C x₁ y₁ ≠ W.toAffine.negY (CX C x₁) (CY C x₁ y₁) := by
      rw [negY_change]
      exact fun h => hy' (pointY_injective C x₁ h)
    rw [slope_of_Y_ne_eq_evalEval rfl hyold, slope_of_Y_ne_eq_evalEval rfl hy',
      polyX_change, polyY_change]
    have hn : (C • W).toAffine.polynomialY.evalEval x₁ y₁ ≠ 0 := by
      rw [evalEval_polynomialY]
      intro h
      apply hy'
      rw [negY]
      linear_combination h
    field_simp; ring
  · rw [slope_of_X_ne (fun h => hx (pointX_injective C h)), slope_of_X_ne hx]
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    change ((C.u : K)^3 * y₁ + (C.u : K)^2*C.s*x₁ + C.t -
        ((C.u : K)^3*y₂ + (C.u : K)^2*C.s*x₂ + C.t)) /
        ((C.u : K)^2*x₁ + C.r - ((C.u : K)^2*x₂ + C.r)) = _
    rw [show (C.u : K)^2*x₁ + C.r - ((C.u : K)^2*x₂ + C.r) =
      (C.u : K)^2*(x₁-x₂) by ring]
    field_simp; ring

private theorem addX_change (W : WeierstrassCurve K) (C : VariableChange K) (x₁ x₂ l : K) :
    W.toAffine.addX (CX C x₁) (CX C x₂) ((C.u : K) * l + C.s) =
      CX C ((C • W).toAffine.addX x₁ x₂ l) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [addX, CX, WeierstrassCurve.toAffine, variableChange_a₁,
    variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp; ring

private theorem addY_change (W : WeierstrassCurve K) (C : VariableChange K) (x₁ x₂ y₁ l : K) :
    W.toAffine.addY (CX C x₁) (CX C x₂) (CY C x₁ y₁) ((C.u : K) * l + C.s) =
      CY C ((C • W).toAffine.addX x₁ x₂ l) ((C • W).toAffine.addY x₁ x₂ y₁ l) := by
  simp only [addY, negAddY, addX_change, ← negY_change]
  congr 1
  simp only [CX, CY]
  ring

private def pointChange (W : WeierstrassCurve K) (C : VariableChange K)
    (P : (C • W).toAffine.Point) : W.toAffine.Point :=
  match P with
  | .zero => .zero
  | .some x y h => .some (CX C x) (CY C x y) ((nonsingular_change W C x y).mp h)

private def pointChangeHom [DecidableEq K] (W : WeierstrassCurve K) (C : VariableChange K) :
    (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := pointChange W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    have hor :
        (CX C x₁ = CX C x₂ ∧ CY C x₁ y₁ = W.toAffine.negY (CX C x₂) (CY C x₂ y₂)) ↔
        (x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂) := by
      constructor
      · rintro ⟨hx, hy⟩
        have he := pointX_injective C hx
        subst x₂
        rw [negY_change] at hy
        exact ⟨rfl, pointY_injective C _ hy⟩
      · rintro ⟨rfl, hy⟩
        rw [negY_change, hy]
        exact ⟨rfl, rfl⟩
    by_cases h : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · have hold := hor.mpr h
      simp only [add_of_Y_eq h.1 h.2, pointChange]
      exact (add_of_Y_eq hold.1 hold.2).symm
    · have hold := fun hold => h (hor.mp hold)
      rw [add_some h]
      change _ = Point.some _ _ _ + Point.some _ _ _
      rw [add_some hold]
      apply point_some_equal <;> simp only [slope_change W C h h₁.1 h₂.1, addX_change, addY_change]

private theorem pointChange_bijective [DecidableEq K] (W : WeierstrassCurve K) (C : VariableChange K) :
    Function.Bijective (pointChangeHom W C) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    any_goals contradiction
    · rfl
    · change Point.some _ _ _ = Point.some _ _ _ at h
      obtain ⟨hx, hy⟩ := Point.some.inj h
      have he := pointX_injective C hx
      subst x₂
      exact point_some_equal rfl (pointY_injective C x₁ hy)
  · rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, rfl⟩
    · let x' := (x - C.r) / (C.u : K)^2
      let y' := (y - (C.u : K)^2 * C.s * x' - C.t) / (C.u : K)^3
      have hu : (C.u : K) ≠ 0 := C.u.ne_zero
      have hx : CX C x' = x := by
        simp only [CX, x']; field_simp; ring
      have hy : CY C x' y' = y := by
        simp only [CY, y']; field_simp; ring
      have h' : (C • W).toAffine.Nonsingular x' y' :=
        (nonsingular_change W C x' y').mpr (by rwa [hx, hy])
      exact ⟨.some _ _ h', point_some_equal hx hy⟩

private theorem convert_injective (C : VariableChange K) :
    Function.Injective (convertCoords C) := by
  rintro (_ | ⟨x₁, y₁⟩) (_ | ⟨x₂, y₂⟩) h
  any_goals contradiction
  · rfl
  · have hp := Prod.mk.inj (Option.some.inj h)
    have he : x₁ = x₂ := pointX_injective C hp.1
    subst x₂
    exact congrArg Option.some (Prod.ext rfl (pointY_injective C x₁ hp.2))

private theorem pointChange_coords (W : WeierstrassCurve K) (C : VariableChange K)
    (P : (C • W).toAffine.Point) :
    pointCoords (pointChangeHom W C P) = convertCoords C (pointCoords P) := by
  cases P <;> rfl

private theorem convert_mul (B A : VariableChange K) (P : Option (K × K)) :
    convertCoords (B * A) P = convertCoords A (convertCoords B P) := by
  cases P with
  | none => rfl
  | some xy =>
    apply congrArg Option.some
    apply Prod.ext
    · simp only [CX, VariableChange.mul_def, Units.val_mul]
      ring
    · simp only [CX, CY, VariableChange.mul_def, Units.val_mul]
      ring

private theorem map_convert {L : Type*} [Field L] (f : K →+* L) (B : VariableChange K)
    (P : Option (K × K)) :
    mapCoords f (convertCoords B P) = convertCoords (B.map f) (mapCoords f P) := by
  cases P <;> simp [mapCoords, convertCoords, CX, CY, VariableChange.map, Units.coe_map]

private theorem fixedField_card [IsAlgClosed K] (p n : ℕ) [CharP K p] [ExpChar K p]
    (hn : n ≠ 0) (hq : 1 < p ^ n) :
    Nat.card (fixedField (iterateFrobenius K p n)) = p ^ n := by
  let q := p ^ n
  let P : K[X] := X ^ q - X
  have hP : P.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq K hq
  have hne : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  have hsep : P.Separable := galois_poly_separable p q (dvd_pow (dvd_refl p) hn)
  let e : fixedField (iterateFrobenius K p n) ≃ P.rootSet K :=
    Equiv.subtypeEquivRight fun x => by
      change x ^ q = x ↔ x ∈ P.rootSet K
      rw [mem_rootSet_of_ne hne]
      simp [P, sub_eq_zero]
  change Nat.card (fixedField (iterateFrobenius K p n)) = q
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ← hP]
  apply card_rootSet_eq_natDegree hsep
  simpa using IsAlgClosed.splits P

private def mapPoint {L : Type*} [Field L] [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve K) (f : K →+* L) :
    W.toAffine.Point →+ (W.map f).toAffine.Point where
  toFun P := match P with
    | .zero => .zero
    | .some x y h => .some (f x) (f y) ((map_nonsingular W.toAffine f.injective x y).mpr h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    have hor :
        (f x₁ = f x₂ ∧ f y₁ = (W.map f).toAffine.negY (f x₂) (f y₂)) ↔
        (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
      rw [show (W.map f).toAffine.negY (f x₂) (f y₂) = f (W.toAffine.negY x₂ y₂) from
        map_negY f x₂ y₂]
      exact and_congr (f.injective.eq_iff) (f.injective.eq_iff)
    by_cases h : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
    · have hm := hor.mpr h
      rw [add_of_Y_eq h.1 h.2]
      change (0 : (W.map f).toAffine.Point) = Point.some _ _ _ + Point.some _ _ _
      exact (add_of_Y_eq hm.1 hm.2).symm
    · have hm := fun hm => h (hor.mp hm)
      rw [add_some h]
      change _ = Point.some _ _ _ + Point.some _ _ _
      rw [add_some hm]
      apply point_some_equal <;> simp only [← map_slope f x₁ x₂ y₁ y₂, ← map_addX f, ← map_addY f]

private theorem mapPoint_coords {L : Type*} [Field L] [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve K)
    (f : K →+* L) (P : W.toAffine.Point) :
    pointCoords (mapPoint W f P) = mapCoords f (pointCoords P) := by cases P <;> rfl

private theorem mapPoint_injective {L : Type*} [Field L] [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve K)
    (f : K →+* L) : Function.Injective (mapPoint W f) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  any_goals contradiction
  · rfl
  · change Point.some _ _ _ = Point.some _ _ _ at h
    obtain ⟨hx, hy⟩ := Point.some.inj h
    exact point_some_equal (f.injective hx) (f.injective hy)

private theorem model_over_fixed (σ : K →+* K) {W : WeierstrassCurve K}
    [W.IsElliptic] (hf : W.map σ = W) :
    ∃ W₀ : WeierstrassCurve (fixedField σ), W₀.IsElliptic ∧
      W₀.map (fixedField σ).subtype = W := by
  let W₀ : WeierstrassCurve (fixedField σ) :=
    ⟨⟨W.a₁, congrArg a₁ hf⟩, ⟨W.a₂, congrArg a₂ hf⟩, ⟨W.a₃, congrArg a₃ hf⟩,
      ⟨W.a₄, congrArg a₄ hf⟩, ⟨W.a₆, congrArg a₆ hf⟩⟩
  have hmap : W₀.map (fixedField σ).subtype = W := by ext <;> rfl
  refine ⟨W₀, ⟨isUnit_iff_ne_zero.mpr ?_⟩, hmap⟩
  intro h
  have hne : W.Δ ≠ 0 := W.Δ'.ne_zero
  rw [← hmap, map_Δ, h, _root_.map_zero] at hne
  exact hne rfl

private theorem lift_fixed_point (σ : K →+* K) (W : WeierstrassCurve (fixedField σ))
    (P : (W.map (fixedField σ).subtype).toAffine.Point)
    (hP : mapCoords σ (pointCoords P) = pointCoords P) :
    ∃ Q : W.toAffine.Point, mapPoint W (fixedField σ).subtype Q = P := by
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some x y h =>
    have he := Prod.mk.inj (Option.some.inj hP)
    let x₀ : fixedField σ := ⟨x, he.1⟩
    let y₀ : fixedField σ := ⟨y, he.2⟩
    have h₀ : W.toAffine.Nonsingular x₀ y₀ :=
      (map_nonsingular W.toAffine Subtype.val_injective x₀ y₀).mp h
    exact ⟨.some x₀ y₀ h₀, rfl⟩

private theorem level_over_fixed (σ : K →+* K) (W : WeierstrassCurve (fixedField σ)) {N : ℕ}
    (φ : (ZMod N × ZMod N) →+ (W.map (fixedField σ).subtype).toAffine.Point)
    (hφ : FullLevel φ)
    (hf : ∀ i, mapCoords σ (pointCoords (φ i)) = pointCoords (φ i)) :
    ∃ ψ : (ZMod N × ZMod N) →+ W.toAffine.Point, FullLevel (W := W) (N := N) ψ ∧
      ∀ i, mapPoint W (fixedField σ).subtype (ψ i) = φ i := by
  let j := mapPoint W (fixedField σ).subtype
  have hj : Function.Injective j := mapPoint_injective _ _
  have he : ∀ i, ∃ Q : W.toAffine.Point, j Q = φ i :=
    fun i => lift_fixed_point σ W (φ i) (hf i)
  choose g hg using he
  let ψ : (ZMod N × ZMod N) →+ W.toAffine.Point := {
    toFun := g
    map_zero' := hj (by rw [hg, _root_.map_zero, _root_.map_zero])
    map_add' := fun i k => hj (by rw [hg, map_add, map_add, hg, hg]) }
  have hψ (i) : j (ψ i) = φ i := hg i
  refine ⟨ψ, ⟨fun i k heq => hφ.1 ((hψ i).symm.trans ((congrArg j heq).trans (hψ k))), ?_⟩, hψ⟩
  intro P
  have hn : N • P = 0 ↔ N • j P = 0 := by rw [← map_nsmul, ← _root_.map_zero j, hj.eq_iff]
  rw [hn, hφ.2]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, hj ((hψ i).trans hi)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, (hψ i).symm⟩

private theorem full_after_change {W : WeierstrassCurve K} {N : ℕ}
    (φ : (ZMod N × ZMod N) →+ W.toAffine.Point) (hφ : FullLevel φ)
    (B : VariableChange K) :
    ∃ φB : (ZMod N × ZMod N) →+ (B • W).toAffine.Point, FullLevel φB ∧
      ∀ i, pointCoords (φ i) = convertCoords B (pointCoords (φB i)) := by
  let e := AddEquiv.ofBijective (pointChangeHom W B) (pointChange_bijective W B)
  let φB := e.symm.toAddMonoidHom.comp φ
  have hpoint (i) : e (φB i) = φ i := e.apply_symm_apply _
  refine ⟨φB, ⟨e.symm.injective.comp hφ.1, ?_⟩, ?_⟩
  · intro P
    have hn : N • P = 0 ↔ N • e P = 0 := by rw [← map_nsmul, ← _root_.map_zero e, e.injective.eq_iff]
    rw [hn, hφ.2]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, e.injective ((hpoint i).trans hi)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, (hpoint i).symm⟩
  · intro i
    rw [← hpoint i]
    generalize φB i = Q
    cases Q <;> rfl

private theorem fixed_model_and_level (σ : K →+* K) (V : WeierstrassCurve K)
    [V.IsElliptic] {N : ℕ}
    (φ : (ZMod N × ZMod N) →+ V.toAffine.Point) (hφ : FullLevel φ)
    (hV : V.map σ = V) (hf : ∀ i, mapCoords σ (pointCoords (φ i)) = pointCoords (φ i)) :
    ∃ W₀ : WeierstrassCurve (fixedField σ), W₀.IsElliptic ∧
    ∃ ψ : (ZMod N × ZMod N) →+ W₀.toAffine.Point, FullLevel (W := W₀) (N := N) ψ ∧
      W₀.map (fixedField σ).subtype = V ∧
      ∀ i, pointCoords (φ i) = mapCoords (fixedField σ).subtype (pointCoords (ψ i)) := by
  obtain ⟨W₀, he, hmap⟩ := model_over_fixed σ hV
  subst V
  obtain ⟨ψ, hψ, hex⟩ := level_over_fixed σ W₀ φ hφ hf
  exact ⟨W₀, he, ψ, hψ, rfl, fun i => (congrArg pointCoords (hex i)).symm.trans
    (mapPoint_coords W₀ (fixedField σ).subtype (ψ i))⟩

private theorem descend {K : Type*} [Field K] [IsAlgClosed K] (p m N : ℕ)
    [CharP K p] [ExpChar K p] (hm : m ≠ 0) (hq : 1 < p ^ m)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (φ : (ZMod N × ZMod N) →+ W.toAffine.Point) (hφ : FullLevel φ)
    (A : VariableChange K) (hAW : A • W = W.map (iterateFrobenius K p m))
    (hAφ : ∀ i, pointCoords (φ i) = convertCoords A
        (mapCoords (iterateFrobenius K p m) (pointCoords (φ i)))) :
    let σ := iterateFrobenius K p m
    Nat.card (fixedField σ) = p ^ m ∧
      ∃ W₀ : WeierstrassCurve (fixedField σ), W₀.IsElliptic ∧
      ∃ ψ : (ZMod N × ZMod N) →+ W₀.toAffine.Point, FullLevel (W := W₀) (N := N) ψ ∧
      ∃ B : VariableChange K, B • W = W₀.map (fixedField σ).subtype ∧
        B.map σ * A = B ∧ ∀ i, pointCoords (φ i) =
          convertCoords B (mapCoords (fixedField σ).subtype (pointCoords (ψ i))) := by
  let σ := iterateFrobenius K p m
  change _ ∧ _
  refine ⟨fixedField_card p m hm hq, ?_⟩
  obtain ⟨B, hB⟩ := lang_change p m hq A⁻¹
  have hBA : B.map σ * A = B := by
    rw [hB, mul_assoc, inv_mul_cancel, mul_one]
  have hV : (B • W).map σ = B • W := by
    rw [← map_variableChange, ← hAW, ← mul_smul, hBA]
  obtain ⟨φB, hφB, hBφ⟩ := full_after_change φ hφ B
  have hfixed (i) : mapCoords σ (pointCoords (φB i)) = pointCoords (φB i) := by
    apply convert_injective B
    calc
      convertCoords B (mapCoords σ (pointCoords (φB i))) =
          convertCoords (B.map σ * A) (mapCoords σ (pointCoords (φB i))) :=
        congrArg (fun C => convertCoords C (mapCoords σ (pointCoords (φB i)))) hBA.symm
      _ = convertCoords A (mapCoords σ (pointCoords (φ i))) := by
        rw [convert_mul, ← map_convert, ← hBφ]
      _ = convertCoords B (pointCoords (φB i)) := (hAφ i).symm.trans (hBφ i)
  obtain ⟨W₀, hWe, ψ, hψ, hW₀, hcoords⟩ :=
    fixed_model_and_level σ (B • W) φB hφB hV hfixed
  exact ⟨W₀, hWe, ψ, hψ, B, hW₀.symm, hBA, fun i => (hBφ i).trans (congrArg (convertCoords B) (hcoords i))⟩

end OMA.P_mo_196018

theorem OMA.solution : type_of% @OMA.S_mo_196018.main := by
  intro K _ _ p n N hp _ hn _ _ W _ φ hφ
  dsimp only
  intro A hAW hAφ
  have hm : 2 * n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) hn)
  exact OMA.P_mo_196018.descend p (2 * n) N hm (Nat.one_lt_pow hm hp.out.one_lt)
    W φ hφ A hAW hAφ
