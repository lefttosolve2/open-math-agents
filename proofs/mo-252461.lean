import OMAStatements.S_mo_252461
open OMA.S_mo_252461
open scoped BigOperators
open Set
namespace OMAAux_S_mo_252461
open Set
theorem main_aux :
    let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
    let T : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
    ContinuousOn squarePower S ∧ squarePower '' S = T ∧
      squarePower (0, 0) = (0, 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, squarePower (t, 0) = squarePower (0, t)  := by
  intro S T
  set f := OMA.S_mo_252461.squarePower with hf
  have e1 : ∀ x y : ℝ, 0 ≤ y → 2 * y ≤ x → f (x, y) = (x, 4 * y - x) := by
    intro x y hy h
    have h' : y ≤ x := by linarith
    simp only [hf, OMA.S_mo_252461.squarePower, if_pos h', if_pos h]
  have e2 : ∀ x y : ℝ, x ≤ 2 * y → y ≤ x → f (x, y) = (3 * x - 4 * y, x) := by
    intro x y h h'
    by_cases h2 : 2 * y ≤ x
    · have : x = 2 * y := le_antisymm h h2
      simp only [hf, OMA.S_mo_252461.squarePower, if_pos h', if_pos h2, Prod.mk.injEq]
      constructor <;> linarith
    · simp only [hf, OMA.S_mo_252461.squarePower, if_pos h', if_neg h2]
  have e3 : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 2 * x → f (x, y) = (-y, 4 * x - 3 * y) := by
    intro x y hx h h'
    by_cases h2 : y ≤ x
    · have hxy : x = y := le_antisymm h h2
      by_cases h3 : 2 * y ≤ x
      · have : x = 0 := by linarith
        simp only [hf, OMA.S_mo_252461.squarePower, if_pos h2, if_pos h3, Prod.mk.injEq]
        constructor <;> linarith
      · simp only [hf, OMA.S_mo_252461.squarePower, if_pos h2, if_neg h3, Prod.mk.injEq]
        constructor <;> linarith
    · simp only [hf, OMA.S_mo_252461.squarePower, if_neg h2, if_pos h']
  have e4 : ∀ x y : ℝ, 0 ≤ x → 2 * x ≤ y → f (x, y) = (y - 4 * x, -y) := by
    intro x y hx h
    by_cases h2 : y ≤ x
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      subst hx0 hy0
      simp [hf, OMA.S_mo_252461.squarePower]
    · by_cases h3 : y ≤ 2 * x
      · have : y = 2 * x := le_antisymm h3 h
        simp only [hf, OMA.S_mo_252461.squarePower, if_neg h2, if_pos h3, Prod.mk.injEq]
        constructor <;> linarith
      · simp only [hf, OMA.S_mo_252461.squarePower, if_neg h2, if_neg h3]
  have hS : ∀ p : ℝ × ℝ, p ∈ S ↔ (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) := fun p => Iff.rfl
  have hT : ∀ p : ℝ × ℝ, p ∈ T ↔ (-1 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-1 ≤ p.2 ∧ p.2 ≤ 1) := fun p => Iff.rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hSc : IsClosed S := isClosed_Icc.prod isClosed_Icc
    have hx : Continuous fun p : ℝ × ℝ => p.1 := continuous_fst
    have hy : Continuous fun p : ℝ × ℝ => p.2 := continuous_snd
    set P1 : Set (ℝ × ℝ) := {p | 2 * p.2 ≤ p.1} with hP1
    set P2 : Set (ℝ × ℝ) := {p | p.1 ≤ 2 * p.2} ∩ {p | p.2 ≤ p.1} with hP2
    set P3 : Set (ℝ × ℝ) := {p | p.1 ≤ p.2} ∩ {p | p.2 ≤ 2 * p.1} with hP3
    set P4 : Set (ℝ × ℝ) := {p | 2 * p.1 ≤ p.2} with hP4
    have c1 : IsClosed P1 := isClosed_le (continuous_const.mul hy) hx
    have c2 : IsClosed P2 := (isClosed_le hx (continuous_const.mul hy)).inter (isClosed_le hy hx)
    have c3 : IsClosed P3 := (isClosed_le hx hy).inter (isClosed_le hy (continuous_const.mul hx))
    have c4 : IsClosed P4 := isClosed_le (continuous_const.mul hx) hy
    have k1 : ContinuousOn f (S ∩ P1) := by
      have hg : Continuous fun p : ℝ × ℝ => (p.1, 4 * p.2 - p.1) := by fun_prop
      exact hg.continuousOn.congr fun p hp => e1 p.1 p.2 ((hS p).1 hp.1).2.1 hp.2
    have k2 : ContinuousOn f (S ∩ P2) := by
      have hg : Continuous fun p : ℝ × ℝ => (3 * p.1 - 4 * p.2, p.1) := by fun_prop
      exact hg.continuousOn.congr fun p hp => e2 p.1 p.2 hp.2.1 hp.2.2
    have k3 : ContinuousOn f (S ∩ P3) := by
      have hg : Continuous fun p : ℝ × ℝ => (-p.2, 4 * p.1 - 3 * p.2) := by fun_prop
      exact hg.continuousOn.congr fun p hp => e3 p.1 p.2 ((hS p).1 hp.1).1.1 hp.2.1 hp.2.2
    have k4 : ContinuousOn f (S ∩ P4) := by
      have hg : Continuous fun p : ℝ × ℝ => (p.2 - 4 * p.1, -p.2) := by fun_prop
      exact hg.continuousOn.congr fun p hp => e4 p.1 p.2 ((hS p).1 hp.1).1.1 hp.2
    have u12 := k1.union_of_isClosed k2 (hSc.inter c1) (hSc.inter c2)
    have u34 := k3.union_of_isClosed k4 (hSc.inter c3) (hSc.inter c4)
    have u := u12.union_of_isClosed u34 ((hSc.inter c1).union (hSc.inter c2))
      ((hSc.inter c3).union (hSc.inter c4))
    refine u.mono fun p hp => ?_
    rcases le_total p.2 p.1 with h | h
    · rcases le_total (2 * p.2) p.1 with h' | h'
      · exact Or.inl (Or.inl ⟨hp, h'⟩)
      · exact Or.inl (Or.inr ⟨hp, h', h⟩)
    · rcases le_total p.2 (2 * p.1) with h' | h'
      · exact Or.inr (Or.inl ⟨hp, h, h'⟩)
      · exact Or.inr (Or.inr ⟨hp, h'⟩)
  · apply Set.Subset.antisymm
    · rintro q ⟨⟨x, y⟩, hp, rfl⟩
      obtain ⟨⟨a, b⟩, c, d⟩ := (hS _).1 hp
      simp only at a b c d
      rw [hT]
      rcases le_total y x with h | h
      · rcases le_total (2 * y) x with h' | h'
        · rw [e1 x y c h']
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · rw [e2 x y h' h]
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · rcases le_total y (2 * x) with h' | h'
        · rw [e3 x y a h h']
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · rw [e4 x y a h']
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨u, v⟩ hq
      obtain ⟨⟨a, b⟩, c, d⟩ := (hT _).1 hq
      simp only at a b c d
      have key : (-u ≤ v ∧ v ≤ u) ∨ (-v ≤ u ∧ u ≤ v) ∨ (u ≤ v ∧ v ≤ -u) ∨ (v ≤ u ∧ u ≤ -v) := by
        rcases le_total v u with h1 | h1 <;> rcases le_total (-u) v with h2 | h2
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h1, by linarith⟩))
        · exact Or.inr (Or.inl ⟨by linarith, h1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h1, by linarith⟩))
      rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨(u, (v + u) / 4), (hS _).2 ?_, ?_⟩
        · exact ⟨⟨by dsimp only; linarith, b⟩, by dsimp only; linarith, by dsimp only; linarith⟩
        · rw [e1 _ _ (by linarith) (by linarith), Prod.mk.injEq]
          exact ⟨rfl, by ring⟩
      · refine ⟨(v, (3 * v - u) / 4), (hS _).2 ?_, ?_⟩
        · exact ⟨⟨by dsimp only; linarith, d⟩, by dsimp only; linarith, by dsimp only; linarith⟩
        · rw [e2 _ _ (by linarith) (by linarith), Prod.mk.injEq]
          exact ⟨by ring, rfl⟩
      · refine ⟨((v - 3 * u) / 4, -u), (hS _).2 ?_, ?_⟩
        · exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, by dsimp only; linarith,
            by dsimp only; linarith⟩
        · rw [e3 _ _ (by linarith) (by linarith) (by linarith), Prod.mk.injEq]
          exact ⟨by ring, by ring⟩
      · refine ⟨((-v - u) / 4, -v), (hS _).2 ?_, ?_⟩
        · exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, by dsimp only; linarith,
            by dsimp only; linarith⟩
        · rw [e4 _ _ (by linarith) (by linarith), Prod.mk.injEq]
          exact ⟨by ring, by ring⟩
  · rw [e1 0 0 le_rfl (by norm_num)]
    simp
  · intro t ht
    rw [e1 t 0 le_rfl (by simpa using ht.1), e4 0 t le_rfl (by simpa using ht.1), Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
end OMAAux_S_mo_252461

theorem OMA.solution : type_of% @OMA.S_mo_252461.main := by exact @OMAAux_S_mo_252461.main_aux
