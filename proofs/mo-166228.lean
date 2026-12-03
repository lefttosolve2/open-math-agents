import OMAStatements.S_mo_166228
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by
  have key : ∀ (T : Set (ℝ × ℝ)) (p : ℝ × ℝ) (u v c : ℝ),
      (∀ q ∈ T, q ≠ p → c ≤ u * q.1 + v * q.2) → u * p.1 + v * p.2 < c →
        p ∉ convexHull ℝ (T \ {p}) := by
    intro T p u v c hT hp hmem
    have hconv : Convex ℝ {q : ℝ × ℝ | c ≤ u * q.1 + v * q.2} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at *
      have e : u * (a * x.1 + b * y.1) + v * (a * x.2 + b * y.2) =
          a * (u * x.1 + v * x.2) + b * (u * y.1 + v * y.2) := by ring
      have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
    have := convexHull_min (fun q hq => hT q hq.1 hq.2) hconv hmem
    exact absurd (show c ≤ u * p.1 + v * p.2 from this) (not_le.mpr hp)
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp hc => ?_⟩
  · refine ⟨hp, ?_⟩
    simp only [OMA.S_mo_166228.G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact key _ _ 1 1 1 (by
        intro q hq hne; simp only [OMA.S_mo_166228.G₁] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num) (by norm_num)
    · exact key _ _ (-1) 1 0 (by
        intro q hq hne; simp only [OMA.S_mo_166228.G₁] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num) (by norm_num)
    · exact key _ _ (-1) (-1) (-1) (by
        intro q hq hne; simp only [OMA.S_mo_166228.G₁] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num) (by norm_num)
    · exact key _ _ 1 (-1) 0 (by
        intro q hq hne; simp only [OMA.S_mo_166228.G₁] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num) (by norm_num)
  · refine ⟨hp, ?_⟩
    simp only [OMA.S_mo_166228.G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact key _ _ 1 1 3 (by
        intro q hq hne; simp only [OMA.S_mo_166228.G₂] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num) (by norm_num)
    · exact key _ _ (-1) 1 (-2) (by
        intro q hq hne; simp only [OMA.S_mo_166228.G₂] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num) (by norm_num)
    · exact key _ _ (-1) (-1) (-3) (by
        intro q hq hne; simp only [OMA.S_mo_166228.G₂] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num) (by norm_num)
    · exact key _ _ 1 (-1) 2 (by
        intro q hq hne; simp only [OMA.S_mo_166228.G₂] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num) (by norm_num)
  · apply hc.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact segment_subset_convexHull (x := ((0 : ℝ), (0 : ℝ))) (y := ((2 : ℝ), (0 : ℝ)))
        (by simp only [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; norm_num)
        (by simp only [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; norm_num)
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
    · exact segment_subset_convexHull (x := ((0 : ℝ), (1 : ℝ))) (y := ((2 : ℝ), (1 : ℝ)))
        (by simp only [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; norm_num)
        (by simp only [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; norm_num)
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
    · exact segment_subset_convexHull (x := ((1 : ℝ), (0 : ℝ))) (y := ((3 : ℝ), (0 : ℝ)))
        (by simp only [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; norm_num)
        (by simp only [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; norm_num)
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
    · exact segment_subset_convexHull (x := ((1 : ℝ), (1 : ℝ))) (y := ((3 : ℝ), (1 : ℝ)))
        (by simp only [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; norm_num)
        (by simp only [OMA.S_mo_166228.G₁, OMA.S_mo_166228.G₂, Set.mem_diff, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; norm_num)
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
