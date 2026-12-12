import OMAStatements.S_mo_503625

namespace OMA.P_mo_503625

open OMA.S_mo_503625

/-! ### Part 1: Complementary 3-frame decomposition -/

private theorem complementary_frame :
    (∀ x : Int, ∀ c : Vec3, stdToFrame x (frameToStd x c) = c) ∧
    (∀ x : Int, ∀ v : Vec3, frameToStd x (stdToFrame x v) = v) := by
  refine ⟨fun x ⟨c1, c2, c3⟩ => ?_, fun x ⟨v1, v2, v3⟩ => ?_⟩
  · unfold stdToFrame frameToStd add3 smul3 X1 X2 X3
    dsimp only
    have h1 : c1 * 1 + (c2 * 0 + c3 * 0) = c1 := by omega
    have h2 : c1 * 0 + (c2 * 1 + c3 * 0) = c2 := by omega
    have h3 : c1 * 0 + (c2 * x + c3 * 1) - x * (c1 * 0 + (c2 * 1 + c3 * 0)) = c3 := by
      have hcomm : x * c2 = c2 * x := Int.mul_comm x c2
      simp only [Int.mul_zero, Int.mul_one, Int.zero_add, Int.add_zero]
      omega
    rw [h3, h1, h2]
  · unfold frameToStd stdToFrame add3 smul3 X1 X2 X3
    dsimp only
    have h1 : v1 * 1 + (v2 * 0 + (v3 - x * v2) * 0) = v1 := by omega
    have h2 : v1 * 0 + (v2 * 1 + (v3 - x * v2) * 0) = v2 := by omega
    have h3 : v1 * 0 + (v2 * x + (v3 - x * v2) * 1) = v3 := by
      have hcomm : x * v2 = v2 * x := Int.mul_comm x v2
      simp only [Int.mul_zero, Int.mul_one, Int.zero_add]
      omega
    rw [h1, h2, h3]

/-! ### Part 2: Non-integrability of `D_1 ⊕ D_2` and obstruction to adapted charts -/

private theorem contact_obstruction :
    (∀ x : Int, alphaForm x X1 = 0 ∧ alphaForm x (X2 x) = 0 ∧ alphaForm x X3 = 1) ∧
    (∀ x f g df2 dg1 : Int, alphaForm x (heisBracket x f g df2 dg1) = f * g) ∧
    (∀ x f g df2 dg1 : Int, f ≠ 0 → g ≠ 0 → heisBracket x f g df2 dg1 ≠ ⟨0, 0, 0⟩) := by
  have halpha : ∀ x f g df2 dg1 : Int, alphaForm x (heisBracket x f g df2 dg1) = f * g := by
    intro x f g df2 dg1
    unfold alphaForm heisBracket add3 smul3 X1 X2 X3
    dsimp only
    have hcomm : x * (f * dg1) = f * dg1 * x := Int.mul_comm x (f * dg1)
    simp only [Int.mul_zero, Int.mul_one, Int.zero_add, Int.add_zero]
    omega
  refine ⟨fun x => ?_, halpha, fun x f g df2 dg1 hf hg heq => ?_⟩
  · unfold alphaForm X1 X2 X3
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · omega
    · simp only [Int.mul_one]
      omega
    · omega
  · have hfg : f * g = 0 := by
      rw [← halpha x f g df2 dg1, heq]
      unfold alphaForm
      dsimp only
      omega
    cases Int.mul_eq_zero.mp hfg with
    | inl hf0 => exact hf hf0
    | inr hg0 => exact hg hg0

/-! ### Part 3: Positive involutive counterpart with global adapted product chart -/

private theorem positive_adapted_chart :
    (∀ x y z : Int,
      let p := prodChart x y z
      prodChartInv p.1 p.2.1 p.2.2 = (x, y, z)) ∧
    (∀ u v w : Int,
      let q := prodChartInv u v w
      prodChart q.1 q.2.1 q.2.2 = (u, v, w)) ∧
    (∀ u v w : Int,
      dProdChartInv u v w 0 = X1 ∧
      dProdChartInv u v w 1 = Y2 (prodChartInv u v w).2.1 ∧
      dProdChartInv u v w 2 = X3) := by
  refine ⟨fun x y z => ?_, fun u v w => ?_, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  · dsimp only [prodChart, prodChartInv]
    have hz : z - y * y + y * y = z := by omega
    rw [hz]
  · dsimp only [prodChart, prodChartInv]
    have hw : w + v * v - v * v = w := by omega
    rw [hw]

end OMA.P_mo_503625

open OMA.S_mo_503625 OMA.P_mo_503625 in
theorem OMA.solution : type_of% @OMA.S_mo_503625.main :=
  ⟨complementary_frame,
   contact_obstruction,
   positive_adapted_chart⟩
