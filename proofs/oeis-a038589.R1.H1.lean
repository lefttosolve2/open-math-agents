import OMAReductions.R_oeis_a038589_R1

namespace A038589Investigation

/-- Over the reals, the slice is the closed interval between its two roots. -/
theorem row_iff_real_root_bounds (n x y : ℝ)
    (hnx : 0 ≤ 4 * n - 3 * x ^ 2) :
    x ^ 2 + x * y + y ^ 2 ≤ n ↔
      (-x - Real.sqrt (4 * n - 3 * x ^ 2)) / 2 ≤ y ∧
        y ≤ (-x + Real.sqrt (4 * n - 3 * x ^ 2)) / 2 := by
  let d := 4 * n - 3 * x ^ 2
  have hd : 0 ≤ d := hnx
  have hs : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd
  constructor
  · intro h
    have hq : (2 * y + x) ^ 2 ≤ d := by nlinarith [h]
    have habs : |2 * y + x| ≤ Real.sqrt d := by
      rw [← hsq, sq_le_sq] at hq
      simpa [abs_of_nonneg hs] using hq
    constructor <;> nlinarith [abs_le.mp habs]
  · rintro ⟨hlo, hhi⟩
    have hzlo : -Real.sqrt d ≤ 2 * y + x := by nlinarith
    have hzhi : 2 * y + x ≤ Real.sqrt d := by nlinarith
    have hq : (2 * y + x) ^ 2 ≤ Real.sqrt d ^ 2 := by
      rw [sq_le_sq]
      simpa [abs_of_nonneg hs] using (abs_le.mpr ⟨hzlo, hzhi⟩)
    nlinarith [hsq]

/-- The integer ordinates lie between the ceiling and floor of the two roots. -/
theorem row_iff_rounded_root_bounds (n x : ℝ) (y : ℤ)
    (hnx : 0 ≤ 4 * n - 3 * x ^ 2) :
    x ^ 2 + x * (y : ℝ) + (y : ℝ) ^ 2 ≤ n ↔
      ⌈(-x - Real.sqrt (4 * n - 3 * x ^ 2)) / 2⌉ ≤ y ∧
        y ≤ ⌊(-x + Real.sqrt (4 * n - 3 * x ^ 2)) / 2⌋ := by
  rw [row_iff_real_root_bounds n x (y : ℝ) hnx]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨Int.ceil_le.mpr hlo, Int.le_floor.mpr hhi⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨Int.ceil_le.mp hlo, Int.le_floor.mp hhi⟩


theorem rowIndex_iff (n : ℕ) (x : ℤ) :
    x ∈ Finset.Icc (-(⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ))
        (⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ) ↔
      0 ≤ 4 * (n : ℝ) - 3 * (x : ℝ) ^ 2 := by
  let r := Real.sqrt (4 * (n : ℝ) / 3)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 4 * (n : ℝ) / 3 := Real.sq_sqrt (by positivity)
  change x ∈ Finset.Icc (-(⌊r⌋₊ : ℤ)) (⌊r⌋₊ : ℤ) ↔ _
  rw [Finset.mem_Icc, Int.natCast_floor_eq_floor hr, neg_le, Int.le_floor, Int.le_floor,
    Int.cast_neg, neg_le, ← abs_le]
  have he : |(x : ℝ)| ≤ r ↔ (x : ℝ) ^ 2 ≤ r ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hr]
  rw [he, hr2]
  constructor <;> intro h <;> linarith

/-- The exact row-count hypothesis in the submitted reduction. -/
theorem exactRows : OMA.R_oeis_a038589_R1.H1 := by
  classical
  intro n
  let indices := Finset.Icc (-(⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ))
      (⌊Real.sqrt (4 * (n : ℝ) / 3)⌋₊ : ℤ)
  let disc (x : ℤ) := Real.sqrt (4 * (n : ℝ) - 3 * (x : ℝ) ^ 2)
  let lo (x : ℤ) := ⌈(-(x : ℝ) - disc x) / 2⌉
  let hi (x : ℤ) := ⌊(disc x - (x : ℝ)) / 2⌋
  let row (x : ℤ) := (Finset.Icc (lo x) (hi x)).map
      (⟨fun y : ℤ => (x, y), fun _ _ h => congrArg Prod.snd h⟩ : ℤ ↪ ℤ × ℤ)
  have mem_row (x u v : ℤ) : (u,v) ∈ row x ↔ x = u ∧ lo x ≤ v ∧ v ≤ hi x := by
    simp [row, Finset.mem_map, Finset.mem_Icc, Prod.ext_iff]
    aesop
  have eq_set : {p : ℤ × ℤ | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ (n : ℤ)} =
      (↑(indices.biUnion row) : Set (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    change x ^ 2 + x * y + y ^ 2 ≤ (n : ℤ) ↔ (x, y) ∈ indices.biUnion row
    rw [Finset.mem_biUnion]
    have hcast : x ^ 2 + x * y + y ^ 2 ≤ (n : ℤ) ↔
        (x : ℝ) ^ 2 + x * (y : ℝ) + (y : ℝ) ^ 2 ≤ n := by exact_mod_cast Iff.rfl
    rw [hcast]
    constructor
    · intro h
      have hd : 0 ≤ 4 * (n : ℝ) - 3 * (x : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (2 * (y : ℝ) + x)]
      refine ⟨x, (rowIndex_iff n x).mpr hd, (mem_row x x y).mpr ⟨rfl, ?_⟩⟩
      simpa [lo, hi, disc, sub_eq_add_neg, add_comm] using
        (row_iff_rounded_root_bounds n x y hd).mp h
    · rintro ⟨j, hj, h⟩
      obtain ⟨rfl, hBounds⟩ := (mem_row j x y).mp h
      apply (row_iff_rounded_root_bounds n j y ((rowIndex_iff n j).mp hj)).mpr
      simpa [lo, hi, disc, sub_eq_add_neg, add_comm] using hBounds
  have disjoint : (indices : Set ℤ).PairwiseDisjoint row := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ h₁ h₂
    exact hij (((mem_row i u v).mp h₁).1.trans ((mem_row j u v).mp h₂).1.symm)
  change (OMA.S_oeis_a038589.a n : ℝ) =
    ∑ x ∈ indices, (((hi x - lo x + 1).toNat : ℕ) : ℝ)
  unfold OMA.S_oeis_a038589.a
  rw [eq_set, Set.ncard_coe_finset, Finset.card_biUnion disjoint, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [row, Int.card_Icc, sub_add_eq_add_sub]

end A038589Investigation

theorem OMA.solution : OMA.R_oeis_a038589_R1.H1 := by
  exact A038589Investigation.exactRows
