import OMAStatements.S_mse_253518
import Mathlib.Tactic

/-!
# Proof for MSE 253518 (Four-piece dissection of the unit square into a diamond)

We verify all four parts of `OMA.S_mse_253518.main`: splitting the unit square into `lower`
and `upper`, identifying `upper` as the half-turn image of `lower`, covering `diamond` by
the four quarter-turn rotations of `lower`, and proving pairwise disjointness off the axes.
-/

/-- Proves `OMA.S_mse_253518.main`. -/
theorem OMA.solution : type_of% @OMA.S_mse_253518.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_union, OMA.S_mse_253518.lower, OMA.S_mse_253518.upper,
      OMA.S_mse_253518.square, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hx0, hy0, hxy⟩ | ⟨hx1, hy1, hxy⟩) <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨hx0, hx1, hy0, hy1⟩
      by_cases h : x + y ≤ 1
      · exact Or.inl ⟨hx0, hy0, h⟩
      · exact Or.inr ⟨hx1, hy1, by linarith⟩
  · ext ⟨x, y⟩
    simp only [OMA.S_mse_253518.upper, OMA.S_mse_253518.halfTurn, OMA.S_mse_253518.lower,
      Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hx1, hy1, hxy⟩
      refine ⟨(1 - x, 1 - y), ⟨by linarith, by linarith, by linarith⟩, by ring, by ring⟩
    · rintro ⟨⟨u, v⟩, ⟨hu0, hv0, huv⟩, rfl, rfl⟩
      exact ⟨by linarith, by linarith, by linarith⟩
  · intro ⟨x, y⟩
    constructor
    · intro hp
      simp only [OMA.S_mse_253518.diamond, Set.mem_ofPred_eq] at hp
      rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
      · refine ⟨2, (-x, -y), ⟨by linarith, by linarith, ?_⟩, ?_⟩
        · have hxabs : |x| = -x := abs_of_nonpos hx
          have hyabs : |y| = -y := abs_of_nonpos hy
          linarith
        · simp [OMA.S_mse_253518.rotate]
      · refine ⟨1, (y, -x), ⟨by linarith, by linarith, ?_⟩, ?_⟩
        · have hxabs : |x| = -x := abs_of_nonpos hx
          have hyabs : |y| = y := abs_of_nonneg hy
          linarith
        · simp [OMA.S_mse_253518.rotate]
      · refine ⟨3, (-y, x), ⟨by linarith, by linarith, ?_⟩, ?_⟩
        · have hxabs : |x| = x := abs_of_nonneg hx
          have hyabs : |y| = -y := abs_of_nonpos hy
          linarith
        · simp [OMA.S_mse_253518.rotate]
      · refine ⟨0, (x, y), ⟨by linarith, by linarith, ?_⟩, ?_⟩
        · have hxabs : |x| = x := abs_of_nonneg hx
          have hyabs : |y| = y := abs_of_nonneg hy
          linarith
        · simp [OMA.S_mse_253518.rotate]
    · rintro ⟨i, ⟨u, v⟩, ⟨hu0, hv0, huv⟩, hrot⟩
      fin_cases i <;>
        simp [OMA.S_mse_253518.rotate] at hrot <;>
        obtain ⟨rfl, rfl⟩ := hrot <;>
        simp only [OMA.S_mse_253518.diamond, Set.mem_ofPred_eq]
      · rw [abs_of_nonneg hu0, abs_of_nonneg hv0]; exact huv
      · rw [abs_neg, abs_of_nonneg hv0, abs_of_nonneg hu0]; linarith
      · rw [abs_neg, abs_neg, abs_of_nonneg hu0, abs_of_nonneg hv0]; exact huv
      · rw [abs_neg, abs_of_nonneg hv0, abs_of_nonneg hu0]; linarith
  · intro ⟨x, y⟩ i j hx0 hy0 hi hj
    rcases hi with ⟨⟨u, v⟩, ⟨hu0, hv0, _⟩, hui⟩
    rcases hj with ⟨⟨w, z⟩, ⟨hw0, hz0, _⟩, hwj⟩
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mse_253518.rotate] at hui hwj <;>
      (first
        | rfl
        | (exfalso
           dsimp only at hx0 hy0 hu0 hv0 hw0 hz0
           first | exact hx0 (by linarith) | exact hy0 (by linarith)))
