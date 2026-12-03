import OMAStatements.S_mo_361253

open WeierstrassCurve WeierstrassCurve.Affine

namespace OMA.X_mo_361253


def Cv (r s t : ℚ) : VariableChange ℚ := ⟨1, r, s, t⟩

section transport
variable (W : WeierstrassCurve ℚ) (r s t : ℚ)

lemma a1' : (Cv r s t • W).a₁ = W.a₁ + 2 * s := by simp [Cv, variableChange_a₁]
lemma a2' : (Cv r s t • W).a₂ = W.a₂ - s * W.a₁ + 3 * r - s ^ 2 := by
  simp [Cv, variableChange_a₂]
lemma a3' : (Cv r s t • W).a₃ = W.a₃ + r * W.a₁ + 2 * t := by simp [Cv, variableChange_a₃]
lemma a4' : (Cv r s t • W).a₄ = W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2
    - 2 * s * t := by simp [Cv, variableChange_a₄]
lemma a6' : (Cv r s t • W).a₆ = W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2
    - r * t * W.a₁ := by simp [Cv, variableChange_a₆]

lemma eqn (x y : ℚ) : (Cv r s t • W).toAffine.Equation (x - r) (y - s * (x - r) - t) ↔
    W.toAffine.Equation x y := by
  rw [equation_iff', equation_iff', a1', a2', a3', a4', a6']
  constructor <;> intro h <;> linear_combination h

lemma ns (x y : ℚ) : (Cv r s t • W).toAffine.Nonsingular (x - r) (y - s * (x - r) - t) ↔
    W.toAffine.Nonsingular x y := by
  rw [nonsingular_iff', nonsingular_iff', eqn, a1', a2', a3', a4']
  have h1 : (W.a₁ + 2 * s) * (y - s * (x - r) - t) - (3 * (x - r) ^ 2 + 2 * (W.a₂ - s * W.a₁
      + 3 * r - s ^ 2) * (x - r) + (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁
      + 3 * r ^ 2 - 2 * s * t)) = (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) +
      s * (2 * y + W.a₁ * x + W.a₃) := by ring
  have h2 : 2 * (y - s * (x - r) - t) + (W.a₁ + 2 * s) * (x - r) + (W.a₃ + r * W.a₁ + 2 * t)
      = 2 * y + W.a₁ * x + W.a₃ := by ring
  rw [h1, h2]
  constructor
  · rintro ⟨he, hh⟩
    refine ⟨he, ?_⟩
    by_cases hY : 2 * y + W.a₁ * x + W.a₃ = 0
    · rw [hY, mul_zero, add_zero] at hh
      exact Or.inl (hh.resolve_right (fun h => h rfl))
    · exact Or.inr hY
  · rintro ⟨he, hh⟩
    refine ⟨he, ?_⟩
    by_cases hY : 2 * y + W.a₁ * x + W.a₃ = 0
    · rw [hY, mul_zero, add_zero]
      exact Or.inl (hh.resolve_right (fun h => h hY))
    · exact Or.inr hY

lemma negY' (x y : ℚ) : (Cv r s t • W).toAffine.negY (x - r) (y - s * (x - r) - t) =
    W.toAffine.negY x y - s * (x - r) - t := by
  simp only [negY, a1', a3']; ring

lemma slope' (x₁ x₂ y₁ y₂ : ℚ) (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (Cv r s t • W).toAffine.slope (x₁ - r) (x₂ - r) (y₁ - s * (x₁ - r) - t)
      (y₂ - s * (x₂ - r) - t) = W.toAffine.slope x₁ x₂ y₁ y₂ - s := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    have hyy := Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx; subst hyy
    have hy' : y₁ - s * (x₁ - r) - t ≠ (Cv r s t • W).toAffine.negY (x₁ - r)
        (y₁ - s * (x₁ - r) - t) := by
      rw [negY']; intro h; exact hy (by linarith)
    rw [slope_of_Y_ne rfl hy, slope_of_Y_ne rfl hy', negY', a1', a2', a4']
    have hd : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hd' : y₁ - s * (x₁ - r) - t - (W.toAffine.negY x₁ y₁ - s * (x₁ - r) - t) ≠ 0 := by
      intro h; apply hd; linarith
    rw [eq_sub_iff_add_eq, div_add' _ _ _ hd', div_eq_div_iff hd' hd]
    simp only [negY]; ring
  · have hx' : x₁ - r ≠ x₂ - r := fun h => hx (by linarith)
    rw [slope_of_X_ne hx, slope_of_X_ne hx']
    have : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    field_simp
    ring

lemma addX' (x₁ x₂ l : ℚ) : (Cv r s t • W).toAffine.addX (x₁ - r) (x₂ - r) (l - s) =
    W.toAffine.addX x₁ x₂ l - r := by
  simp only [addX, a1', a2']; ring

lemma addY' (x₁ x₂ y₁ l : ℚ) : (Cv r s t • W).toAffine.addY (x₁ - r) (x₂ - r)
    (y₁ - s * (x₁ - r) - t) (l - s) =
    W.toAffine.addY x₁ x₂ y₁ l - s * (W.toAffine.addX x₁ x₂ l - r) - t := by
  simp only [addY, negAddY, negY, addX, a1', a2', a3']; ring

/-- Transport of points along the translation change of variables `Cv r s t`. -/
noncomputable def T : W.toAffine.Point → (Cv r s t • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (x - r) (y - s * (x - r) - t) ((ns W r s t x y).mpr h)

lemma T_zero : T W r s t 0 = 0 := rfl

lemma T_add (P Q : W.toAffine.Point) : T W r s t (P + Q) = T W r s t P + T W r s t Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rfl
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    have h1 : x₁ - r = x₂ - r := by rw [hxy.1]
    have h2 : y₁ - s * (x₁ - r) - t = (Cv r s t • W).toAffine.negY (x₂ - r)
        (y₂ - s * (x₂ - r) - t) := by rw [negY', ← hxy.2, hxy.1]
    exact (Point.add_of_Y_eq (h₁ := (ns W r s t x₁ y₁).mpr h₁) (h₂ := (ns W r s t x₂ y₂).mpr h₂)
      h1 h2).symm
  · rw [Point.add_some hxy]
    have hxy' : ¬(x₁ - r = x₂ - r ∧ y₁ - s * (x₁ - r) - t = (Cv r s t • W).toAffine.negY (x₂ - r)
        (y₂ - s * (x₂ - r) - t)) := by
      rintro ⟨e1, e2⟩
      apply hxy
      have ex : x₁ = x₂ := by linarith
      refine ⟨ex, ?_⟩
      rw [negY'] at e2; subst ex; linarith
    show _ = Point.some _ _ ((ns W r s t x₁ y₁).mpr h₁) + Point.some _ _ ((ns W r s t x₂ y₂).mpr h₂)
    rw [Point.add_some hxy']
    simp only [T, Point.some.injEq]
    rw [slope' W r s t x₁ x₂ y₁ y₂ h₁.1 h₂.1 hxy, addX', addY']
    exact ⟨rfl, rfl⟩

noncomputable def Thom : W.toAffine.Point →+ (Cv r s t • W).toAffine.Point where
  toFun := T W r s t
  map_zero' := rfl
  map_add' := T_add W r s t

lemma T_inj : Function.Injective (T W r s t) := by
  intro P Q h
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · cases h
  · cases h
  · simp only [T, Point.some.injEq] at h
    obtain ⟨e1, e2⟩ := h
    have ex : x₁ = x₂ := by linarith
    subst ex
    have ey : y₁ = y₂ := by linarith
    subst ey
    rfl

lemma addOrderOf_T (P : W.toAffine.Point) : addOrderOf (T W r s t P) = addOrderOf P :=
  addOrderOf_injective (Thom W r s t) (T_inj W r s t) P

end transport
section torsion
variable (W : WeierstrassCurve ℚ)

lemma not_lt_order {P : W.toAffine.Point} {ℓ n : ℕ} (hP : addOrderOf P = ℓ) (hn : 0 < n)
    (hnl : n < ℓ) : n • P ≠ 0 := by
  intro h
  have := addOrderOf_le_of_nsmul_eq_zero hn h
  omega

/-- doubling a point with nonvertical tangent, read off in coordinates -/
lemma dbl_coords {x y x' y' : ℚ} {h : W.toAffine.Nonsingular x y} {h' : W.toAffine.Nonsingular x' y'}
    (hy : y ≠ W.toAffine.negY x y)
    (H : Point.some x y h + Point.some x y h = Point.some x' y' h') :
    W.toAffine.addX x x (W.toAffine.slope x x y y) = x' ∧
      W.toAffine.addY x x y (W.toAffine.slope x x y y) = y' := by
  rw [Point.add_self_of_Y_ne hy, Point.some.injEq] at H
  exact H

lemma add_coords {x₁ y₁ x₂ y₂ x' y' : ℚ} {h₁ : W.toAffine.Nonsingular x₁ y₁}
    {h₂ : W.toAffine.Nonsingular x₂ y₂} {h' : W.toAffine.Nonsingular x' y'} (hx : x₁ ≠ x₂)
    (H : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some x' y' h') :
    W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) = x' ∧
      W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) = y' := by
  rw [Point.add_of_X_ne hx, Point.some.injEq] at H
  exact H

/-- Every point is `0` or `some`. -/
lemma exists_some (P : W.toAffine.Point) (hP : P ≠ 0) :
    ∃ x y h, P = Point.some x y h := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  · exact ⟨x, y, h, rfl⟩

/-- Doubling the point `(0,0)` on a curve with `a₄ = a₆ = 0`, `a₃ ≠ 0`. -/
lemma two_P (h : W.toAffine.Nonsingular 0 0) (ha4 : W.a₄ = 0) (ha3 : W.a₃ ≠ 0) :
    ∃ hQ : W.toAffine.Nonsingular (-W.a₂) 0,
      Point.some 0 0 h + Point.some 0 0 h = -Point.some (-W.a₂) 0 hQ := by
  have hy : (0:ℚ) ≠ W.toAffine.negY 0 0 := by
    simp only [negY]; intro h0; apply ha3; linarith
  have hsl : W.toAffine.slope 0 0 0 0 = 0 := by
    rw [slope_of_Y_ne rfl hy]; simp [ha4]
  have e1 : W.toAffine.addX 0 0 (W.toAffine.slope 0 0 0 0) = -W.a₂ := by
    rw [hsl]; simp [addX]
  have e2 : W.toAffine.negAddY 0 0 0 (W.toAffine.slope 0 0 0 0) = 0 := by
    rw [hsl]; simp [negAddY]
  have hN := nonsingular_negAdd h h (fun hxy => hy hxy.2)
  rw [e1, e2] at hN
  refine ⟨hN, ?_⟩
  rw [Point.add_self_of_Y_ne' hy]
  congr 1
  simp only [Point.some.injEq]
  exact ⟨e1, e2⟩

/-- slope relation for a nonvertical tangent -/
lemma slope_rel {x y : ℚ} (hy : y ≠ W.toAffine.negY x y) :
    W.toAffine.slope x x y y * (2 * y + W.a₁ * x + W.a₃) =
      3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
  rw [slope_of_Y_ne rfl hy]
  have hd : y - W.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have : 2 * y + W.a₁ * x + W.a₃ = y - W.toAffine.negY x y := by simp only [negY]; ring
  rw [this, div_mul_cancel₀ _ hd]

lemma five (h : W.toAffine.Nonsingular 0 0) (ha4 : W.a₄ = 0) (ha3 : W.a₃ ≠ 0)
    (hP : addOrderOf (Point.some 0 0 h) = 5) :
    W.a₂ ≠ 0 ∧ W.a₃ - W.a₁ * W.a₂ ≠ 0 ∧ W.a₂ ^ 3 = -W.a₃ * (W.a₃ - W.a₁ * W.a₂) := by
  set P : W.toAffine.Point := Point.some 0 0 h with hPdef
  obtain ⟨hQ, h2⟩ := two_P W h ha4 ha3
  set Q : W.toAffine.Point := Point.some (-W.a₂) 0 hQ with hQdef
  have h5 : 5 • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  have hQQ : Q + Q = P := by
    have e : Q = -(P + P) := by rw [h2, neg_neg]
    rw [e]
    calc -(P + P) + -(P + P) = P - 5 • P := by abel
      _ = P := by rw [h5, sub_zero]
  have ha2 : W.a₂ ≠ 0 := by
    intro ha2
    have eQ : Q = P := by simp only [hQdef, hPdef, ha2, neg_zero]
    apply not_lt_order W hP (n := 3) (by norm_num) (by norm_num)
    calc 3 • P = (P + P) + P := by abel
      _ = 0 := by rw [h2, eQ, neg_add_cancel]
  have hyQ : (0:ℚ) ≠ W.toAffine.negY (-W.a₂) 0 := by
    intro hy
    apply not_lt_order W hP (n := 1) (by norm_num) (by norm_num)
    rw [one_nsmul, ← hQQ]
    exact Point.add_self_of_Y_eq hy
  have hd := dbl_coords W hyQ hQQ
  have hrel := slope_rel W hyQ
  generalize W.toAffine.slope (-W.a₂) (-W.a₂) 0 0 = μ at hd hrel
  simp only [addX, addY, negAddY, negY] at hd hyQ
  rw [ha4] at hrel
  refine ⟨ha2, ?_, ?_⟩
  · intro h0; apply hyQ; linear_combination h0
  · obtain ⟨hx, hy⟩ := hd
    have hm : μ * W.a₂ = -W.a₃ := by linear_combination -hy + (-μ - W.a₁) * hx
    linear_combination (-W.a₂) * hrel + (2 * 0 + W.a₁ * (-W.a₂) + W.a₃) * hm

lemma seven (h : W.toAffine.Nonsingular 0 0) (ha4 : W.a₄ = 0) (ha3 : W.a₃ ≠ 0)
    (hP : addOrderOf (Point.some 0 0 h) = 7) :
    W.a₂ ≠ 0 ∧ ∃ m : ℚ, m * W.a₂ = W.a₃ - W.a₁ * W.a₂ ∧
      (m ^ 2 + W.a₁ * m) ^ 3 = W.a₃ * (m * (m ^ 2 + W.a₁ * m) + W.a₁ * (m ^ 2 + W.a₁ * m) + W.a₃) := by
  set P : W.toAffine.Point := Point.some 0 0 h with hPdef
  obtain ⟨hQ, h2⟩ := two_P W h ha4 ha3
  set Q : W.toAffine.Point := Point.some (-W.a₂) 0 hQ with hQdef
  have h7 : 7 • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  have ha2 : W.a₂ ≠ 0 := by
    intro ha2
    have eQ : Q = P := by simp only [hQdef, hPdef, ha2, neg_zero]
    apply not_lt_order W hP (n := 3) (by norm_num) (by norm_num)
    calc 3 • P = (P + P) + P := by abel
      _ = 0 := by rw [h2, eQ, neg_add_cancel]
  have hx : (0:ℚ) ≠ -W.a₂ := by intro e; apply ha2; linarith
  have h2' : P + P = Point.some (-W.a₂) (W.toAffine.negY (-W.a₂) 0)
      ((nonsingular_neg _ _).mpr hQ) := by rw [h2, hQdef, Point.neg_some]
  have hsl : W.toAffine.slope 0 (-W.a₂) 0 (W.toAffine.negY (-W.a₂) 0) * W.a₂ =
      W.a₃ - W.a₁ * W.a₂ := by
    rw [slope_of_X_ne hx]
    have : (0:ℚ) - -W.a₂ = W.a₂ := by ring
    rw [this, div_mul_cancel₀ _ ha2]; simp only [negY]; ring
  obtain ⟨X, Y, hR, h3, hX, hY⟩ : ∃ X Y, ∃ hR : W.toAffine.Nonsingular X Y,
      P + Point.some (-W.a₂) (W.toAffine.negY (-W.a₂) 0) ((nonsingular_neg _ _).mpr hQ) =
        -Point.some X Y hR ∧
      X = W.toAffine.addX 0 (-W.a₂) (W.toAffine.slope 0 (-W.a₂) 0 (W.toAffine.negY (-W.a₂) 0)) ∧
      Y = W.toAffine.negAddY 0 (-W.a₂) 0
        (W.toAffine.slope 0 (-W.a₂) 0 (W.toAffine.negY (-W.a₂) 0)) :=
    ⟨_, _, _, Point.add_of_X_ne' hx, rfl, rfl⟩
  generalize W.toAffine.slope 0 (-W.a₂) 0 (W.toAffine.negY (-W.a₂) 0) = m at hsl hX hY
  refine ⟨ha2, m, hsl, ?_⟩
  have hRR : Point.some X Y hR + Point.some X Y hR = P := by
    have e : Point.some X Y hR = -(P + (P + P)) := by rw [h2', h3, neg_neg]
    rw [e]
    calc -(P + (P + P)) + -(P + (P + P)) = P - 7 • P := by abel
      _ = P := by rw [h7, sub_zero]
  have hyR : Y ≠ W.toAffine.negY X Y := by
    intro hy
    apply not_lt_order W hP (n := 1) (by norm_num) (by norm_num)
    rw [one_nsmul, ← hRR]
    exact Point.add_self_of_Y_eq hy
  have hd := dbl_coords W hyR hRR
  have hrel := slope_rel W hyR
  have hE := hR.1
  rw [equation_iff] at hE
  generalize W.toAffine.slope X X Y Y = μ at hd hrel
  simp only [addX] at hX
  simp only [negAddY, addX] at hY
  simp only [addX, addY, negAddY, negY] at hd
  rw [ha4] at hrel hE
  obtain ⟨hdx, hdy⟩ := hd
  have hN : μ * X = Y + W.a₃ := by linear_combination hdy + (μ + W.a₁) * hdx
  have ha6 : W.a₆ = 0 := (nonsingular_zero.mp h).1
  rw [ha6] at hE
  have key : X ^ 3 = W.a₃ * (Y + W.a₁ * X + W.a₃) := by
    linear_combination (2 * Y + W.a₁ * X + W.a₃) * hN - X * hrel + 2 * hE
  have hX' : X = m ^ 2 + W.a₁ * m := by rw [hX]; ring
  have hY' : Y = m * X := by rw [hY, hX]; ring
  rw [hY', hX'] at key
  exact key

end torsion

lemma some_zero {W : WeierstrassCurve ℚ} {x y : ℚ} (h : W.toAffine.Nonsingular x y) (hx : x = 0)
    (hy : y = 0) : ∃ h0 : W.toAffine.Nonsingular 0 0, Point.some x y h = Point.some 0 0 h0 := by
  subst hx; subst hy; exact ⟨h, rfl⟩

lemma reduce (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point) (ℓ : ℕ)
    (hP : addOrderOf P = ℓ) (hl : 2 < ℓ) :
    ∃ W : WeierstrassCurve ℚ, ∃ h : W.toAffine.Nonsingular 0 0, W.a₄ = 0 ∧ W.a₆ = 0 ∧
      W.a₃ ≠ 0 ∧ addOrderOf (Point.some 0 0 h) = ℓ ∧ E.j = W.c₄ ^ 3 / W.Δ ∧ W.Δ ≠ 0 := by
  have hP0 : P ≠ 0 := by
    intro e; rw [e, addOrderOf_zero] at hP; omega
  obtain ⟨x₀, y₀, h₀, rfl⟩ := exists_some E P hP0
  have hy : y₀ ≠ E.toAffine.negY x₀ y₀ := by
    intro hy
    apply not_lt_order E hP (n := 2) (by norm_num) hl
    rw [two_nsmul]; exact Point.add_self_of_Y_eq hy
  set s := E.toAffine.slope x₀ x₀ y₀ y₀ with hs
  have hrel := slope_rel E hy
  rw [← hs] at hrel
  set W := Cv x₀ s y₀ • E with hW
  have hord := addOrderOf_T E x₀ s y₀ (Point.some x₀ y₀ h₀)
  rw [hP] at hord
  obtain ⟨h0, e0⟩ := some_zero ((ns E x₀ s y₀ x₀ y₀).mpr h₀) (sub_self x₀)
    (by ring : y₀ - s * (x₀ - x₀) - y₀ = 0)
  have hT : T E x₀ s y₀ (Point.some x₀ y₀ h₀) = Point.some (x₀ - x₀) (y₀ - s * (x₀ - x₀) - y₀)
    ((ns E x₀ s y₀ x₀ y₀).mpr h₀) := rfl
  rw [hT, e0] at hord
  have hE := h₀.1
  rw [equation_iff] at hE
  refine ⟨W, h0, ?_, ?_, ?_, hord, ?_, ?_⟩
  · rw [hW, a4']; linear_combination -hrel
  · rw [hW, a6']; linear_combination -hE
  · rw [hW, a3']; intro e; apply hy; simp only [negY]; linear_combination e
  · rw [← variableChange_j E (Cv x₀ s y₀), j]
    rw [Units.val_inv_eq_inv_val, coe_Δ', inv_mul_eq_div]
  · rw [← coe_Δ']; exact Units.ne_zero _

lemma inv_tate (W : WeierstrassCurve ℚ) (ha4 : W.a₄ = 0) (ha6 : W.a₆ = 0) (u b c : ℚ)
    (e1 : W.a₁ = (1 - c) * u) (e2 : W.a₂ = -b * u ^ 2) (e3 : W.a₃ = -b * u ^ 3) :
    W.c₄ = u ^ 4 * (((1 - c) ^ 2 - 4 * b) ^ 2 + 24 * b * (1 - c)) ∧
    W.Δ = u ^ 12 * (-((1 - c) ^ 2 - 4 * b) ^ 2 * (-b * b ^ 2) - 8 * (-(1 - c) * b) ^ 3
      - 27 * (b ^ 2) ^ 2 + 9 * ((1 - c) ^ 2 - 4 * b) * (-(1 - c) * b) * b ^ 2) := by
  constructor
  · simp only [c₄, b₂, b₄, e1, e2, e3, ha4]; ring
  · simp only [Δ, b₂, b₄, b₆, b₈, e1, e2, e3, ha4, ha6]; ring

theorem tate5 (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (hP : addOrderOf P = 5) : ∃ b : ℚ, b ^ 5 * (b ^ 2 - 11 * b - 1) ≠ 0 ∧
      E.j = (b ^ 4 - 12 * b ^ 3 + 14 * b ^ 2 + 12 * b + 1) ^ 3 / (b ^ 5 * (b ^ 2 - 11 * b - 1)) := by
  obtain ⟨W, h, ha4, ha6, ha3, hord, hj, hΔ⟩ := reduce E P 5 hP (by norm_num)
  obtain ⟨ha2, hd, hrel⟩ := five W h ha4 ha3 hord
  set u := W.a₃ / W.a₂ with hu
  set b := -W.a₂ ^ 3 / W.a₃ ^ 2 with hb
  have hu0 : u ≠ 0 := div_ne_zero ha3 ha2
  have e2 : W.a₂ = -b * u ^ 2 := by rw [hu, hb]; field_simp
  have e3 : W.a₃ = -b * u ^ 3 := by rw [hu, hb]; field_simp
  have e1 : W.a₁ = (1 - b) * u := by
    rw [hu, hb]; field_simp; linear_combination -hrel
  obtain ⟨hc4, hΔ'⟩ := inv_tate W ha4 ha6 u b b e1 e2 e3
  have hc4' : W.c₄ = u ^ 4 * (b ^ 4 - 12 * b ^ 3 + 14 * b ^ 2 + 12 * b + 1) := by
    rw [hc4]; ring
  have hΔ'' : W.Δ = u ^ 12 * (b ^ 5 * (b ^ 2 - 11 * b - 1)) := by rw [hΔ']; ring
  have hD : b ^ 5 * (b ^ 2 - 11 * b - 1) ≠ 0 := by
    intro e; apply hΔ; rw [hΔ'', e, mul_zero]
  refine ⟨b, hD, ?_⟩
  rw [hj, hc4', hΔ'']
  field_simp

theorem tate7 (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (hP : addOrderOf P = 7) : ∃ d : ℚ, d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1) ≠ 0 ∧
      E.j = ((d ^ 2 - d + 1) * (d ^ 6 - 11 * d ^ 5 + 30 * d ^ 4 - 15 * d ^ 3 - 10 * d ^ 2
        + 5 * d + 1)) ^ 3 / (d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) := by
  obtain ⟨W, h, ha4, ha6, ha3, hord, hj, hΔ⟩ := reduce E P 7 hP (by norm_num)
  obtain ⟨ha2, m, hm, key⟩ := seven W h ha4 ha3 hord
  set u := W.a₃ / W.a₂ with hu
  set b := -W.a₂ ^ 3 / W.a₃ ^ 2 with hb
  set c := m / u with hc
  have hu0 : u ≠ 0 := div_ne_zero ha3 ha2
  have hb0 : b ≠ 0 := by
    rw [hb]; exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ha2)) (pow_ne_zero _ ha3)
  have e2 : W.a₂ = -b * u ^ 2 := by rw [hu, hb]; field_simp
  have e3 : W.a₃ = -b * u ^ 3 := by rw [hu, hb]; field_simp
  have em : m = c * u := by rw [hc]; field_simp
  have e1 : W.a₁ = (1 - c) * u := by
    have : W.a₁ = u - m := by
      rw [hu]; field_simp; linear_combination hm
    rw [this, em]; ring
  rw [em, e1, e3] at key
  have key' : c ^ 3 = b ^ 2 - b * c := by
    have h6 : u ^ 6 ≠ 0 := pow_ne_zero _ hu0
    apply mul_left_cancel₀ h6
    linear_combination key
  have hc0 : c ≠ 0 := by
    intro e; rw [e] at key'; apply hb0; nlinarith [sq_nonneg b]
  set d := b / c with hd
  have eb : b = d * c := by rw [hd]; field_simp
  have ec : c = d ^ 2 - d := by
    have h2 : c ^ 2 ≠ 0 := pow_ne_zero _ hc0
    apply mul_left_cancel₀ h2
    rw [eb] at key'; linear_combination key'
  have eb' : b = d ^ 3 - d ^ 2 := by rw [eb, ec]; ring
  obtain ⟨hc4, hΔ'⟩ := inv_tate W ha4 ha6 u b c e1 e2 e3
  have hc4' : W.c₄ = u ^ 4 * ((d ^ 2 - d + 1) * (d ^ 6 - 11 * d ^ 5 + 30 * d ^ 4 - 15 * d ^ 3
      - 10 * d ^ 2 + 5 * d + 1)) := by
    rw [hc4, eb', ec]; ring
  have hΔ'' : W.Δ = u ^ 12 * (d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) := by
    rw [hΔ', eb', ec]; ring
  have hD : d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1) ≠ 0 := by
    intro e; apply hΔ; rw [hΔ'', e, mul_zero]
  refine ⟨d, hD, ?_⟩
  rw [hj, hc4', hΔ'']
  field_simp



open Polynomial in
lemma frob (p : ℕ) [hp : Fact p.Prime] (ℓ : ℕ) (hℓ : ℓ.Prime) (τ : ZMod p)
    (hcyc : ∀ z : AlgebraicClosure (ZMod p),
      z ^ 2 - algebraMap (ZMod p) _ τ * z + 1 = 0 → z ^ ℓ = 1)
    (h2 : τ ≠ 2) : ℓ ∣ p - 1 ∨ ℓ ∣ p + 1 := by
  set K := AlgebraicClosure (ZMod p)
  set t : K := algebraMap (ZMod p) K τ with ht
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (C (1:K) * X ^ 2 + C (-t) * X + C 1)
    (by rw [degree_quadratic one_ne_zero]; decide)
  have e : z ^ 2 - t * z + 1 = 0 := by
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hz
    linear_combination hz
  have hz0 : z ≠ 0 := by intro h0; rw [h0] at e; simp at e
  have hzl : z ^ ℓ = 1 := hcyc z e
  have hz1 : z ≠ 1 := by
    intro h1; rw [h1] at e
    apply h2
    apply (algebraMap (ZMod p) K).injective
    rw [← ht, map_ofNat]; linear_combination -e
  have hord : orderOf z = ℓ := by
    have := Fact.mk hℓ
    exact orderOf_eq_prime hzl hz1
  have hsum : z + z⁻¹ = t := by
    have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    have h := congrArg (· * z⁻¹) e
    simp only [zero_mul] at h
    linear_combination h + (t - z) * hw
  have hfrob : (z ^ p) ^ 2 - t * z ^ p + 1 = 0 := by
    have := congrArg (frobenius K p) e
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, frobenius_def] at this
    have htp : t ^ p = t := by rw [ht, ← map_pow, ZMod.pow_card]
    rw [htp] at this
    linear_combination this
  have hfac : (z ^ p - z) * (z ^ p - z⁻¹) = 0 := by
    have : (z ^ p - z) * (z ^ p - z⁻¹) = (z ^ p) ^ 2 - (z + z⁻¹) * z ^ p + z * z⁻¹ := by ring
    rw [this, hsum, mul_inv_cancel₀ hz0]; exact hfrob
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  rcases mul_eq_zero.mp hfac with h | h
  · left
    rw [← hord]
    apply orderOf_dvd_of_pow_eq_one
    have : z ^ p = z := sub_eq_zero.mp h
    have h' : z ^ (p - 1) * z = 1 * z := by rw [← pow_succ, Nat.sub_add_cancel hp1, this, one_mul]
    exact mul_right_cancel₀ hz0 h'
  · right
    rw [← hord]
    apply orderOf_dvd_of_pow_eq_one
    have : z ^ p = z⁻¹ := sub_eq_zero.mp h
    rw [pow_succ, this, inv_mul_cancel₀ hz0]

lemma ne_zero_of_prime (p : ℕ) [hp : Fact p.Prime] (q : ℕ) (hq : q.Prime) (hpq : p ≠ q) :
    (q : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp h)

lemma root5 (p : ℕ) [Fact p.Prime] (hp : p ≠ 5) (r : ZMod p) (hr : r ^ 2 - 11 * r - 1 = 0) :
    p % 5 = 1 ∨ p % 5 = 4 := by
  have h5 : (5 : ZMod p) ≠ 0 := by
    have := ne_zero_of_prime p 5 (by norm_num) hp; exact_mod_cast this
  set τ : ZMod p := (r - 8) * 5⁻¹ with hτ
  have h5τ : 5 * τ = r - 8 := by rw [hτ]; field_simp
  have hτ' : τ ^ 2 + τ - 1 = 0 := by
    have h25 : (25 : ZMod p) * (τ ^ 2 + τ - 1) = 0 := by
      linear_combination hr + (5 * τ + (r - 8) + 5) * h5τ
    have h25' : (25 : ZMod p) ≠ 0 := by
      have : (25 : ZMod p) = 5 * 5 := by norm_num
      rw [this]; exact mul_ne_zero h5 h5
    exact (mul_eq_zero.mp h25).resolve_left h25'
  have hd := frob p 5 (by norm_num) τ (fun z e => by
    have hK : (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) τ) ^ 2 +
        algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) τ - 1 = 0 := by
      have := congrArg (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) hτ'
      simpa only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, map_zero] using this
    set t := algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) τ
    linear_combination (z - 1) * ((1 + z + z * t + z ^ 2) * e + z ^ 2 * hK))
    (by intro e; rw [e] at hτ'; apply h5; linear_combination hτ')
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases hd with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega

lemma root7 (p : ℕ) [Fact p.Prime] (hp : p ≠ 7) (r : ZMod p)
    (hr : r ^ 3 - 8 * r ^ 2 + 5 * r + 1 = 0) : p % 7 = 1 ∨ p % 7 = 6 := by
  have h7 : (7 : ZMod p) ≠ 0 := by
    have := ne_zero_of_prime p 7 (by norm_num) hp; exact_mod_cast this
  set τ : ZMod p := (-1 + 13 * r - 2 * r ^ 2) * 7⁻¹ with hτ
  have h7τ : 7 * τ = -1 + 13 * r - 2 * r ^ 2 := by rw [hτ]; field_simp
  have hτ' : τ ^ 3 + τ ^ 2 - 2 * τ - 1 = 0 := by
    have h343 : (343 : ZMod p) * (τ ^ 3 + τ ^ 2 - 2 * τ - 1) = 0 := by
      linear_combination (-239 - 222 * r + 92 * r ^ 2 - 8 * r ^ 3) * hr +
        ((7 * τ) ^ 2 + (7 * τ) * (-1 + 13 * r - 2 * r ^ 2) + (-1 + 13 * r - 2 * r ^ 2) ^ 2
          + 7 * (7 * τ + (-1 + 13 * r - 2 * r ^ 2)) - 98) * h7τ
    have h343' : (343 : ZMod p) ≠ 0 := by
      have : (343 : ZMod p) = 7 * 7 * 7 := by norm_num
      rw [this]; exact mul_ne_zero (mul_ne_zero h7 h7) h7
    exact (mul_eq_zero.mp h343).resolve_left h343'
  have hd := frob p 7 (by norm_num) τ (fun z e => by
    have hK : (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) τ) ^ 3 +
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) τ) ^ 2 -
        2 * algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) τ - 1 = 0 := by
      have := congrArg (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) hτ'
      simpa only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_one, map_zero] using this
    set t := algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) τ
    linear_combination (z - 1) * ((1 + z + z * t + z ^ 2 * t + z ^ 2 * t ^ 2 + z ^ 3 + z ^ 3 * t
      + z ^ 4) * e + z ^ 3 * hK))
    (by intro e; rw [e] at hτ'; apply h7; linear_combination hτ')
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases hd with ⟨k, hk⟩ | ⟨k, hk⟩ <;> omega

lemma den_val (j : ℚ) (p : ℕ) [hp : Fact p.Prime] (h : 0 < j.den.factorization p) :
    padicValRat p j = -(j.den.factorization p : ℤ) := by
  rw [padicValRat_def, Nat.factorization_def _ hp.out]
  have hpd : p ∣ j.den := Nat.dvd_of_factorization_pos h.ne'
  have hpn : ¬ (p : ℤ) ∣ j.num := by
    intro hn
    rw [Int.natCast_dvd] at hn
    have := Nat.dvd_gcd hn hpd
    rw [Nat.Coprime.gcd_eq_one j.reduced] at this
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
  rw [padicValInt.eq_zero_of_not_dvd hpn]
  simp

lemma vp_zero (p : ℕ) [Fact p.Prime] (z : ℤ) (h : (z : ZMod p) ≠ 0) : padicValInt p z = 0 :=
  padicValInt.eq_zero_of_not_dvd (fun hd => h ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr hd))

lemma vr (p : ℕ) [Fact p.Prime] (z : ℤ) (k : ℕ) :
    padicValRat p ((z : ℚ) ^ k) = k * (padicValInt p z : ℤ) := by
  rw [padicValRat.pow, padicValRat.of_int]

lemma coprime_zmod (b : ℚ) (p : ℕ) [hp : Fact p.Prime] (s t : ℤ) (hsd : s = b.num)
    (htd : t = (b.den : ℤ)) (hs : ((s : ℤ) : ZMod p) = 0) : ((t : ℤ) : ZMod p) ≠ 0 := by
  intro ht
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hs ht
  rw [hsd, Int.natCast_dvd] at hs
  rw [htd, Int.natCast_dvd_natCast] at ht
  have := Nat.dvd_gcd hs ht
  rw [Nat.Coprime.gcd_eq_one b.reduced] at this
  exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)

theorem nt5 (b : ℚ) (hD : b ^ 5 * (b ^ 2 - 11 * b - 1) ≠ 0) (p : ℕ) [hp : Fact p.Prime]
    (hp5 : p ≠ 5)
    (hv : ¬ 5 ∣ ((b ^ 4 - 12 * b ^ 3 + 14 * b ^ 2 + 12 * b + 1) ^ 3 /
      (b ^ 5 * (b ^ 2 - 11 * b - 1))).den.factorization p) : p % 5 = 1 ∨ p % 5 = 4 := by
  set j := (b ^ 4 - 12 * b ^ 3 + 14 * b ^ 2 + 12 * b + 1) ^ 3 / (b ^ 5 * (b ^ 2 - 11 * b - 1))
    with hjdef
  have hvpos : 0 < j.den.factorization p := Nat.pos_of_ne_zero (fun h => hv (h ▸ dvd_zero 5))
  have hval := den_val j p hvpos
  obtain ⟨s, hsd⟩ : ∃ s : ℤ, s = b.num := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t : ℤ, t = (b.den : ℤ) := ⟨_, rfl⟩
  have hb : b = (s : ℚ) / (t : ℚ) := by rw [hsd, htd]; push_cast; exact (Rat.num_div_den b).symm
  have hb0 : b ≠ 0 := by intro h0; apply hD; rw [h0]; ring
  have ht0 : (t : ℚ) ≠ 0 := by rw [htd]; push_cast; exact_mod_cast b.den_ne_zero
  have hs0 : (s : ℚ) ≠ 0 := by
    intro h0; apply hb0; rw [hb, h0, zero_div]
  set F : ℤ := s ^ 4 - 12 * s ^ 3 * t + 14 * s ^ 2 * t ^ 2 + 12 * s * t ^ 3 + t ^ 4 with hF
  set Q : ℤ := s ^ 2 - 11 * s * t - t ^ 2 with hQ
  have hQ0 : (Q : ℚ) ≠ 0 := by
    intro h0; apply hD
    have : b ^ 2 - 11 * b - 1 = (Q : ℚ) / t ^ 2 := by
      rw [hb, hQ]; push_cast; field_simp
    rw [this, h0]; simp
  have hj : j = (F : ℚ) ^ 3 / ((s : ℚ) ^ 5 * (t : ℚ) ^ 5 * (Q : ℚ)) := by
    rw [hjdef, hb, hF, hQ]; push_cast; field_simp
  have hF0 : (F : ℚ) ≠ 0 := by
    intro h0
    rw [hj, h0] at hvpos
    simp at hvpos
  have hvj : padicValRat p j = 3 * (padicValInt p F : ℤ) - 5 * (padicValInt p s : ℤ)
      - 5 * (padicValInt p t : ℤ) - (padicValInt p Q : ℤ) := by
    rw [hj, padicValRat.div (pow_ne_zero _ hF0) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hs0)
      (pow_ne_zero _ ht0)) hQ0), padicValRat.mul (mul_ne_zero (pow_ne_zero _ hs0)
      (pow_ne_zero _ ht0)) hQ0, padicValRat.mul (pow_ne_zero _ hs0) (pow_ne_zero _ ht0),
      vr p F, vr p s,
      vr p t, padicValRat.of_int]
    push_cast; ring
  rw [hval] at hvj
  -- p divides Q
  have hpQ : ((Q : ℤ) : ZMod p) = 0 := by
    by_contra hQp
    have hQv := vp_zero p Q hQp
    by_cases hs : ((s : ℤ) : ZMod p) = 0
    · have ht := coprime_zmod b p s t hsd htd hs
      have hFv : padicValInt p F = 0 := vp_zero p F (by
        rw [hF]; push_cast; rw [hs]; simpa using ht)
      rw [hQv, hFv, vp_zero p t ht] at hvj
      exact hv ⟨padicValInt p s, by omega⟩
    · by_cases ht : ((t : ℤ) : ZMod p) = 0
      · have hFv : padicValInt p F = 0 := vp_zero p F (by
          rw [hF]; push_cast; rw [ht]; simpa using hs)
        rw [hQv, hFv, vp_zero p s hs] at hvj
        exact hv ⟨padicValInt p t, by omega⟩
      · rw [hQv, vp_zero p s hs, vp_zero p t ht] at hvj
        omega
  have ht : ((t : ℤ) : ZMod p) ≠ 0 := by
    intro ht
    have hs : ((s : ℤ) : ZMod p) = 0 := by
      have := hpQ; rw [hQ] at this; push_cast at this; rw [ht] at this
      simpa using this
    exact coprime_zmod b p s t hsd htd hs ht
  apply root5 p hp5 ((s : ZMod p) * (t : ZMod p)⁻¹)
  rw [hQ] at hpQ; push_cast at hpQ
  field_simp
  linear_combination hpQ

theorem nt7 (d : ℚ) (hD : d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1) ≠ 0) (p : ℕ)
    [hp : Fact p.Prime] (hp7 : p ≠ 7)
    (hv : ¬ 7 ∣ (((d ^ 2 - d + 1) * (d ^ 6 - 11 * d ^ 5 + 30 * d ^ 4 - 15 * d ^ 3 - 10 * d ^ 2
        + 5 * d + 1)) ^ 3 / (d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1))).den.factorization p) :
    p % 7 = 1 ∨ p % 7 = 6 := by
  set j := ((d ^ 2 - d + 1) * (d ^ 6 - 11 * d ^ 5 + 30 * d ^ 4 - 15 * d ^ 3 - 10 * d ^ 2
        + 5 * d + 1)) ^ 3 / (d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1)) with hjdef
  have hvpos : 0 < j.den.factorization p := Nat.pos_of_ne_zero (fun h => hv (h ▸ dvd_zero 7))
  have hval := den_val j p hvpos
  obtain ⟨s, hsd⟩ : ∃ s : ℤ, s = d.num := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t : ℤ, t = (d.den : ℤ) := ⟨_, rfl⟩
  have hb : d = (s : ℚ) / (t : ℚ) := by rw [hsd, htd]; push_cast; exact (Rat.num_div_den d).symm
  have hd0 : d ≠ 0 := by intro h0; apply hD; rw [h0]; ring
  have hd1 : d - 1 ≠ 0 := by intro h0; apply hD; rw [h0]; ring
  have ht0 : (t : ℚ) ≠ 0 := by rw [htd]; push_cast; exact_mod_cast d.den_ne_zero
  have hs0 : (s : ℚ) ≠ 0 := by
    intro h0; apply hd0; rw [hb, h0, zero_div]
  set u : ℤ := s - t with hu
  have hu0 : (u : ℚ) ≠ 0 := by
    intro h0; apply hd1; rw [hb]; rw [hu] at h0; push_cast at h0
    field_simp; linarith
  set N : ℤ := (s ^ 2 - s * t + t ^ 2) * (s ^ 6 - 11 * s ^ 5 * t + 30 * s ^ 4 * t ^ 2
    - 15 * s ^ 3 * t ^ 3 - 10 * s ^ 2 * t ^ 4 + 5 * s * t ^ 5 + t ^ 6) with hN
  set H : ℤ := s ^ 3 - 8 * s ^ 2 * t + 5 * s * t ^ 2 + t ^ 3 with hH
  have hH0 : (H : ℚ) ≠ 0 := by
    intro h0; apply hD
    have : d ^ 3 - 8 * d ^ 2 + 5 * d + 1 = (H : ℚ) / t ^ 3 := by
      rw [hb, hH]; push_cast; field_simp
    rw [this, h0]; simp
  have hj : j = (N : ℚ) ^ 3 / ((s : ℚ) ^ 7 * (t : ℚ) ^ 7 * (u : ℚ) ^ 7 * (H : ℚ)) := by
    rw [hjdef, hb, hN, hH, hu]; push_cast; field_simp
  have hN0 : (N : ℚ) ≠ 0 := by
    intro h0
    rw [hj, h0] at hvpos
    simp at hvpos
  have hvj : padicValRat p j = 3 * (padicValInt p N : ℤ) - 7 * (padicValInt p s : ℤ)
      - 7 * (padicValInt p t : ℤ) - 7 * (padicValInt p u : ℤ) - (padicValInt p H : ℤ) := by
    have h1 : (s : ℚ) ^ 7 ≠ 0 := pow_ne_zero _ hs0
    have h2 : (t : ℚ) ^ 7 ≠ 0 := pow_ne_zero _ ht0
    have h3 : (u : ℚ) ^ 7 ≠ 0 := pow_ne_zero _ hu0
    rw [hj, padicValRat.div (pow_ne_zero _ hN0) (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3)
      hH0), padicValRat.mul (mul_ne_zero (mul_ne_zero h1 h2) h3) hH0,
      padicValRat.mul (mul_ne_zero h1 h2) h3, padicValRat.mul h1 h2,
      vr p N, vr p s, vr p t, vr p u, padicValRat.of_int]
    push_cast; ring
  rw [hval] at hvj
  have hpH : ((H : ℤ) : ZMod p) = 0 := by
    by_contra hHp
    have hHv := vp_zero p H hHp
    by_cases hs : ((s : ℤ) : ZMod p) = 0
    · have ht := coprime_zmod d p s t hsd htd hs
      have hNv : padicValInt p N = 0 := vp_zero p N (by
        rw [hN]; push_cast; rw [hs]; simpa using ht)
      have huv : padicValInt p u = 0 := vp_zero p u (by
        rw [hu]; push_cast; rw [hs]; simpa using ht)
      rw [hHv, hNv, huv, vp_zero p t ht] at hvj
      exact hv ⟨padicValInt p s, by omega⟩
    · by_cases ht : ((t : ℤ) : ZMod p) = 0
      · have hNv : padicValInt p N = 0 := vp_zero p N (by
          rw [hN]; push_cast; rw [ht]; simpa using hs)
        have huv : padicValInt p u = 0 := vp_zero p u (by
          rw [hu]; push_cast; rw [ht]; simpa using hs)
        rw [hHv, hNv, huv, vp_zero p s hs] at hvj
        exact hv ⟨padicValInt p t, by omega⟩
      · by_cases hu' : ((u : ℤ) : ZMod p) = 0
        · have hst : ((t : ℤ) : ZMod p) = ((s : ℤ) : ZMod p) := by
            rw [hu] at hu'; push_cast at hu'; linear_combination -hu'
          have hNv : padicValInt p N = 0 := vp_zero p N (by
            rw [hN]; push_cast; rw [hst]
            have : ((s : ℤ) : ZMod p) ^ 8 ≠ 0 := pow_ne_zero _ hs
            convert this using 1; ring)
          rw [hHv, hNv, vp_zero p s hs, vp_zero p t ht] at hvj
          exact hv ⟨padicValInt p u, by omega⟩
        · rw [hHv, vp_zero p s hs, vp_zero p t ht, vp_zero p u hu'] at hvj
          omega
  have ht : ((t : ℤ) : ZMod p) ≠ 0 := by
    intro ht
    have hs : ((s : ℤ) : ZMod p) = 0 := by
      have := hpH; rw [hH] at this; push_cast at this; rw [ht] at this
      simpa using this
    exact coprime_zmod d p s t hsd htd hs ht
  apply root7 p hp7 ((s : ZMod p) * (t : ZMod p)⁻¹)
  rw [hH] at hpH; push_cast at hpH
  field_simp
  linear_combination hpH


end OMA.X_mo_361253

open OMA.X_mo_361253 in
theorem OMA.solution : type_of% @OMA.S_mo_361253.main := by
  intro ℓ hℓ E _ P hP p _ hpl _ hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl
  · obtain ⟨b, hD, hj⟩ := tate5 E P hP
    rw [hj] at hv
    exact nt5 b hD p hpl hv
  · obtain ⟨d, hD, hj⟩ := tate7 E P hP
    rw [hj] at hv
    exact nt7 d hD p hpl hv
