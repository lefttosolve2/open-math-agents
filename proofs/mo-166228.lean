import OMAStatements.S_mo_166228
open OMA.S_mo_166228
namespace OMAAux_S_mo_166228

theorem main_aux :
    (∀ p ∈ G₁, IsCorner G₁ p) ∧ (∀ p ∈ G₂, IsCorner G₂ p) ∧
      ∀ p ∈ ({(1, 0), (1, 1), (2, 0), (2, 1)} : Set (ℝ × ℝ)), ¬ IsCorner (G₁ ∪ G₂) p  := by
  have corner : ∀ (T : Set (ℝ × ℝ)) (p : ℝ × ℝ) (u v : ℝ), p ∈ T →
      (∀ q ∈ T, q ≠ p → u * q.1 + v * q.2 < u * p.1 + v * p.2) → OMA.S_mo_166228.IsCorner T p := by
    intro T p u v hp h
    refine ⟨hp, fun hc => ?_⟩
    have conv : Convex ℝ {q : ℝ × ℝ | u * q.1 + v * q.2 < u * p.1 + v * p.2} := by
      refine convex_halfSpace_lt (f := fun q : ℝ × ℝ => u * q.1 + v * q.2) ?_ _
      exact ⟨fun x y => by simp only [Prod.fst_add, Prod.snd_add]; ring,
        fun c x => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
    have := convexHull_min (s := T \ {p}) (fun q hq => h q hq.1 hq.2) conv hc
    exact lt_irrefl (u * p.1 + v * p.2) this
  have mid : ∀ (T : Set (ℝ × ℝ)) (p a b : ℝ × ℝ), a ∈ T → b ∈ T → a ≠ p → b ≠ p →
      (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = p → ¬ OMA.S_mo_166228.IsCorner T p := by
    intro T p a b ha hb na nb e h
    apply h.2
    rw [← e]
    refine convex_convexHull ℝ _ (subset_convexHull ℝ _ ?_) (subset_convexHull ℝ _ ?_) (by norm_num) (by norm_num) (by norm_num)
    · rw [e]
      exact ⟨ha, na⟩
    · rw [e]
      exact ⟨hb, nb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hp' := hp
    unfold OMA.S_mo_166228.G₁ at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · refine corner _ _ (-1) (-1) hp fun q hq hne => ?_
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine corner _ _ 1 (-1) hp fun q hq hne => ?_
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine corner _ _ 1 1 hp fun q hq hne => ?_
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine corner _ _ (-1) 1 hp fun q hq hne => ?_
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
  · intro p hp
    have hp' := hp
    unfold OMA.S_mo_166228.G₂ at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · refine corner _ _ (-1) (-1) hp fun q hq hne => ?_
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine corner _ _ 1 (-1) hp fun q hq hne => ?_
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine corner _ _ 1 1 hp fun q hq hne => ?_
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · refine corner _ _ (-1) 1 hp fun q hq hne => ?_
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
  · have m1 : ∀ q : ℝ × ℝ, q ∈ ({(0, 0), (1, 0), (1, 1), (0, 1)} : Set (ℝ × ℝ)) → q ∈ OMA.S_mo_166228.G₁ ∪ OMA.S_mo_166228.G₂ :=
      fun q h => Or.inl h
    have m2 : ∀ q : ℝ × ℝ, q ∈ ({(2, 0), (3, 0), (3, 1), (2, 1)} : Set (ℝ × ℝ)) → q ∈ OMA.S_mo_166228.G₁ ∪ OMA.S_mo_166228.G₂ :=
      fun q h => Or.inr h
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine mid _ _ (0, 0) (2, 0) (m1 _ (by simp)) (m2 _ (by simp)) (by norm_num) (by norm_num) ?_
      norm_num
    · refine mid _ _ (0, 1) (2, 1) (m1 _ (by simp)) (m2 _ (by simp)) (by norm_num) (by norm_num) ?_
      norm_num
    · refine mid _ _ (1, 0) (3, 0) (m1 _ (by simp)) (m2 _ (by simp)) (by norm_num) (by norm_num) ?_
      norm_num
    · refine mid _ _ (1, 1) (3, 1) (m1 _ (by simp)) (m2 _ (by simp)) (by norm_num) (by norm_num) ?_
      norm_num
end OMAAux_S_mo_166228

theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by exact @OMAAux_S_mo_166228.main_aux
