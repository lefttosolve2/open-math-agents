import OMAStatements.S_mo_418911

open OMA.S_mo_418911

namespace OMA.P_mo_418911

open WeierstrassCurve Polynomial

lemma cubic_double_root {K : Type*} [Field K] [IsAlgClosed K]
    (P : Cubic K) (ha : P.a ≠ 0) (hd : P.discr = 0) :
    ∃ x : K, P.a * x^3 + P.b * x^2 + P.c * x + P.d = 0 ∧
      P.a * 3 * x^2 + P.b * 2 * x + P.c = 0 := by
  classical
  have hs : (P.toPoly.map (RingHom.id K)).Splits := IsAlgClosed.splits _
  have hm : Cubic.map (RingHom.id K) P = P := by cases P; rfl
  have hn : ¬ P.toPoly.roots.Nodup := by
    intro h
    apply (Cubic.discr_ne_zero_iff_roots_nodup (φ := RingHom.id K) ha hs).mpr
      (by rw [hm, Cubic.roots]; exact h) hd
  rw [Multiset.nodup_iff_count_le_one, not_forall] at hn
  obtain ⟨x, hx⟩ := hn
  rw [Polynomial.count_roots, not_le] at hx
  obtain ⟨h1, h2⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot
    (Cubic.ne_zero_of_a_ne_zero ha)).mp hx
  refine ⟨x, ?_, ?_⟩
  · simpa [Polynomial.IsRoot, Cubic.toPoly] using h1
  · simp [Polynomial.IsRoot, Cubic.toPoly, Polynomial.derivative_add,
      Polynomial.derivative_C_mul_X_pow, Polynomial.derivative_C_mul_X] at h2
    linear_combination h2

lemma smooth_discriminant {K : Type*} [Field K] [IsAlgClosed K]
    (W : WeierstrassCurve K)
    (hs : ∀ x y, W.toAffine.Equation x y → W.toAffine.Nonsingular x y) :
    W.Δ ≠ 0 := by
  intro hd
  by_cases htwo : (2 : K) = 0
  · letI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero htwo
    by_cases ha : W.a₁ = 0
    · have hc : W.a₃ = 0 := by
        rw [W.Δ_of_char_two, ha] at hd
        simpa using hd
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq W.a₄ (n := 2) (by decide)
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq
        (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆) (n := 2) (by decide)
      have he : W.toAffine.Equation x y := by
        rw [Affine.equation_iff]
        simpa [ha, hc] using hy
      have h := (Affine.nonsingular_iff' x y).mp (hs x y he)
      have hxx : W.a₁*y - (3*x^2 + 2*W.a₂*x + W.a₄) = 0 := by
        linear_combination y*ha - 3*hx - (W.a₂*x + 2*W.a₄)*htwo
      have hyy : 2*y + W.a₁*x + W.a₃ = 0 := by
        simp [htwo, ha, hc]
      exact h.2.elim (fun hh => hh hxx) (fun hh => hh hyy)
    · let x := -W.a₃ / W.a₁
      let y := (3*x^2 + 2*W.a₂*x + W.a₄) / W.a₁
      have hxx : W.a₁*y = 3*x^2 + 2*W.a₂*x + W.a₄ := by
        dsimp [y]
        field_simp
      have hyy : W.a₃ + x*W.a₁ = 0 := by
        dsimp [x]
        field_simp
        <;> ring
      let V := (VariableChange.mk 1 x 0 y) • W
      have hV1 : V.a₁ = W.a₁ := by
        simp [V, variableChange_a₁]
      have hV3 : V.a₃ = 0 := by
        simpa [V, variableChange_a₃, htwo] using hyy
      have hV4 : V.a₄ = 0 := by
        simp [V, variableChange_a₄]
        linear_combination -hxx
      have hVd : V.Δ = 0 := by
        simp [V, variableChange_Δ, hd]
      rw [V.Δ_of_char_two, hV3, V.b₈_of_char_two, hV4, hV1] at hVd
      have hV6 : V.a₆ = 0 := by
        simpa [hV3, ha] using hVd
      have he : W.toAffine.Equation x y := by
        rw [Affine.equation_iff_variableChange, Affine.equation_zero]
        exact hV6
      have hn := hs x y he
      rw [Affine.nonsingular_iff_variableChange, Affine.nonsingular_zero] at hn
      exact hn.2.elim (fun h => h hV3) (fun h => h hV4)
  · let P : Cubic K := ⟨4, W.b₂, 2*W.b₄, W.b₆⟩
    have hfour : (4 : K) ≠ 0 := by
      convert mul_ne_zero htwo htwo using 1 <;> ring
    have hPd : P.discr = 0 := by
      change W.b₂^2*(2*W.b₄)^2 - 4*4*(2*W.b₄)^3 -
        4*W.b₂^3*W.b₆ - 27*4^2*W.b₆^2 + 18*4*W.b₂*(2*W.b₄)*W.b₆ = 0
      unfold WeierstrassCurve.Δ at hd
      linear_combination 16*hd + 4*W.b₂^2*W.b_relation
    obtain ⟨x, hx, hdx⟩ := cubic_double_root P hfour hPd
    change 4*x^3 + W.b₂*x^2 + (2*W.b₄)*x + W.b₆ = 0 at hx
    change 4*3*x^2 + W.b₂*2*x + 2*W.b₄ = 0 at hdx
    let y := -(W.a₁*x + W.a₃)/2
    have hy : 2*y + W.a₁*x + W.a₃ = 0 := by
      dsimp [y]
      field_simp
      <;> ring
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hx hdx
    have he : W.toAffine.Equation x y := by
      rw [Affine.equation_iff]
      apply (mul_left_cancel₀ hfour : (4 : K)*_ = 4*_ → _)
      linear_combination -hx + (2*y+W.a₁*x+W.a₃)*hy
    have hxx : W.a₁*y - (3*x^2 + 2*W.a₂*x + W.a₄) = 0 := by
      apply (mul_left_cancel₀ hfour)
      linear_combination -hdx + 2*W.a₁*hy
    have hn := (Affine.nonsingular_iff' x y).mp (hs x y he)
    exact hn.2.elim (fun h => h hxx) (fun h => h hy)

end OMA.P_mo_418911

theorem OMA.solution : type_of% @OMA.S_mo_418911.main := by
  intro p hp hsmall W h
  have hd : (geometricReduction p W).Δ ≠ 0 :=
    OMA.P_mo_418911.smooth_discriminant _ h.1
  apply (PadicComplexInt.integers p).one_of_isUnit
  apply (IsLocalRing.residue_ne_zero_iff_isUnit W.Δ).mp
  intro hz
  apply hd
  simp [geometricReduction, WeierstrassCurve.map_Δ, hz]
