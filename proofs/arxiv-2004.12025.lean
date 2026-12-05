import OMAStatements.S_arxiv_2004_12025

namespace OMA.S_arxiv_2004_12025

private lemma regularize_self (χ : ℝ → ℝ) (a : ℝ) : regularize χ a a = a := by
  unfold regularize
  ring

private lemma regularize_neg {χ : ℝ → ℝ} (hodd : Function.Odd χ) (a b : ℝ) :
    regularize χ (-b) (-a) = -regularize χ a b := by
  unfold regularize
  have h1 : (-a + -b) / (-a - -b) = -((b + a) / (b - a)) := by ring
  rw [h1, hodd]
  ring

private lemma regularize_of_nonneg {χ : ℝ → ℝ} (hge1 : ∀ s ≥ 1, χ s = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : regularize χ a b = b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact regularize_self χ a
  · unfold regularize
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hs : 1 ≤ (b + a) / (b - a) := (one_le_div hpos).mpr (by linarith)
    rw [hge1 _ hs]
    ring

private lemma regularize_of_nonpos {χ : ℝ → ℝ} (hle1 : ∀ s ≤ -1, χ s = -1)
    {a b : ℝ} (hb : b ≤ 0) (hab : a ≤ b) : regularize χ a b = a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact regularize_self χ a
  · unfold regularize
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have hs : (b + a) / (b - a) ≤ -1 := (div_le_iff₀ hpos).mpr (by linarith)
    rw [hle1 _ hs]
    ring

private lemma regularize_mem_interval {χ : ℝ → ℝ}
    (hIcc : ∀ s, χ s ∈ Set.Icc (-1) 1)
    (hge_id : ∀ s ∈ Set.Icc 0 1, s ≤ χ s)
    {x b : ℝ} (hx : x ≤ 0) (hb : 0 < b) :
    b + 2 * x ≤ regularize χ x b ∧ regularize χ x b ≤ b := by
  have hpos : 0 < b - x := by linarith
  set s : ℝ := (b + x) / (b - x)
  have hχ := hIcc s
  constructor
  · by_cases hsum : 0 ≤ b + x
    · have hs0 : 0 ≤ s := div_nonneg hsum (le_of_lt hpos)
      have hs1 : s ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hχs : s ≤ χ s := hge_id s ⟨hs0, hs1⟩
      have hmul : (b - x) / 2 * s = (b + x) / 2 := by
        dsimp only [s]
        field_simp [ne_of_gt hpos]
      unfold regularize
      change b + 2 * x ≤ (b + x) / 2 + (b - x) / 2 * χ s
      have hge : (b - x) / 2 * s ≤ (b - x) / 2 * χ s :=
        mul_le_mul_of_nonneg_left hχs (by linarith)
      linarith
    · push Not at hsum
      unfold regularize
      change b + 2 * x ≤ (b + x) / 2 + (b - x) / 2 * χ s
      have hge : (b - x) / 2 * (-1) ≤ (b - x) / 2 * χ s :=
        mul_le_mul_of_nonneg_left hχ.1 (by linarith)
      linarith
  · unfold regularize
    change (b + x) / 2 + (b - x) / 2 * χ s ≤ b
    have hle : (b - x) / 2 * χ s ≤ (b - x) / 2 * 1 :=
      mul_le_mul_of_nonneg_left hχ.2 (by linarith)
    linarith

private lemma regularize_left_step {χ : ℝ → ℝ}
    (hIcc : ∀ s, χ s ∈ Set.Icc (-1) 1)
    (hle1 : ∀ s ≤ -1, χ s = -1)
    (hge1 : ∀ s ≥ 1, χ s = 1)
    (hge_id : ∀ s ∈ Set.Icc 0 1, s ≤ χ s)
    {z a b : ℝ} (hza : z ≤ a) (hab : a ≤ b) :
    |regularize χ z b - regularize χ a b| ≤ 2 * |z| := by
  by_cases hz : 0 ≤ z
  · rw [regularize_of_nonneg hge1 hz (le_trans hza hab),
      regularize_of_nonneg hge1 (le_trans hz hza) hab, sub_self, abs_zero]
    positivity
  · push Not at hz
    have habs : |z| = -z := abs_of_neg hz
    by_cases hb : b ≤ 0
    · rw [regularize_of_nonpos hle1 hb (le_trans hza hab),
        regularize_of_nonpos hle1 hb hab, habs]
      rw [abs_le]
      constructor <;> linarith
    · push Not at hb
      have hzI := regularize_mem_interval hIcc hge_id (le_of_lt hz) hb
      have haI : b + 2 * z ≤ regularize χ a b ∧ regularize χ a b ≤ b := by
        by_cases ha : 0 ≤ a
        · rw [regularize_of_nonneg hge1 ha hab]
          exact ⟨by linarith, le_rfl⟩
        · push Not at ha
          have ha' := regularize_mem_interval hIcc hge_id (le_of_lt ha) hb
          exact ⟨by linarith, ha'.2⟩
      rw [habs, abs_le]
      constructor <;> linarith

private lemma regularize_right_step {χ : ℝ → ℝ}
    (hodd : Function.Odd χ)
    (hIcc : ∀ s, χ s ∈ Set.Icc (-1) 1)
    (hle1 : ∀ s ≤ -1, χ s = -1)
    (hge1 : ∀ s ≥ 1, χ s = 1)
    (hge_id : ∀ s ∈ Set.Icc 0 1, s ≤ χ s)
    {a b z : ℝ} (hab : a ≤ b) (hbz : b ≤ z) :
    |regularize χ a z - regularize χ a b| ≤ 2 * |z| := by
  have h1 := regularize_left_step hIcc hle1 hge1 hge_id (z := -z) (a := -b) (b := -a)
    (by linarith) (by linarith)
  rw [regularize_neg hodd, regularize_neg hodd, abs_neg] at h1
  have heq : -regularize χ a z - -regularize χ a b = -(regularize χ a z - regularize χ a b) := by
    ring
  rw [heq, abs_neg] at h1
  exact h1

private lemma min?_cons_eq {z a : ℝ} {xs : List ℝ} (h : xs.min? = some a) :
    (z :: xs).min? = some (min z a) := by
  rw [List.min?_eq_some_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · by_cases hza : z ≤ a
    · rw [min_eq_left hza]
      exact List.mem_cons_self
    · rw [min_eq_right (le_of_not_ge hza)]
      exact List.mem_cons_of_mem z h.1
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hys
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (h.2 y hys)

private lemma max?_cons_eq {z b : ℝ} {xs : List ℝ} (h : xs.max? = some b) :
    (z :: xs).max? = some (max z b) := by
  rw [List.max?_eq_some_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · by_cases hzb : z ≤ b
    · rw [max_eq_right hzb]
      exact List.mem_cons_of_mem z h.1
    · rw [max_eq_left (le_of_not_ge hzb)]
      exact List.mem_cons_self
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hys
    · exact le_max_left _ _
    · exact le_trans (h.2 y hys) (le_max_right _ _)

end OMA.S_arxiv_2004_12025

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12025.main := by
  intro χ _ hodd hIcc hle1 hge1 _ _ hge_id z xs
  cases xs with
  | nil =>
    simp only [OMA.S_arxiv_2004_12025.multiplier, List.min?_cons', List.max?_cons',
      List.min?_nil, List.max?_nil, List.foldl_nil, sub_zero]
    rw [OMA.S_arxiv_2004_12025.regularize_self]
    linarith [abs_nonneg z]
  | cons x ys =>
    set a : ℝ := ys.foldl min x
    set b : ℝ := ys.foldl max x
    have ha : (x :: ys).min? = some a := List.min?_cons'
    have hb : (x :: ys).max? = some b := List.max?_cons'
    have ha_mem : a ∈ x :: ys := (List.min?_eq_some_iff.mp ha).1
    have hab : a ≤ b := (List.max?_eq_some_iff.mp hb).2 a ha_mem
    have hmin_cons := OMA.S_arxiv_2004_12025.min?_cons_eq (z := z) ha
    have hmax_cons := OMA.S_arxiv_2004_12025.max?_cons_eq (z := z) hb
    simp only [OMA.S_arxiv_2004_12025.multiplier, ha, hb, hmin_cons, hmax_cons]
    by_cases hza : z ≤ a
    · rw [min_eq_left hza, max_eq_right (le_trans hza hab)]
      exact OMA.S_arxiv_2004_12025.regularize_left_step hIcc hle1 hge1 hge_id hza hab
    · push Not at hza
      by_cases hbz : b ≤ z
      · rw [min_eq_right (le_of_lt hza), max_eq_left hbz]
        exact OMA.S_arxiv_2004_12025.regularize_right_step hodd hIcc hle1 hge1 hge_id hab hbz
      · push Not at hbz
        rw [min_eq_right (le_of_lt hza), max_eq_right (le_of_lt hbz), sub_self, abs_zero]
        positivity
