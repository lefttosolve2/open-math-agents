import OMAStatements.S_mo_66390

open Set

private lemma isSigma_empty_and_univ {α : Type*} [TopologicalSpace α] :
    ∀ k : ℕ, OMA.S_mo_66390.IsSigma k (∅ : Set α) ∧ OMA.S_mo_66390.IsSigma k (Set.univ : Set α)
  | 0 => ⟨isOpen_empty, isOpen_univ⟩
  | k + 1 => by
    have ih := isSigma_empty_and_univ (α := α) k
    refine ⟨⟨fun _ => ∅, fun _ => by simpa using ih.2, by simp⟩,
            ⟨fun _ => Set.univ, fun _ => by simpa using ih.1, (Set.iUnion_const (ι := ℕ) Set.univ).symm⟩⟩

private lemma isDelta_empty {α : Type*} [TopologicalSpace α] (n : ℕ) :
    OMA.S_mo_66390.IsDelta n (∅ : Set α) := by
  have h := isSigma_empty_and_univ (α := α) (n - 1)
  exact ⟨h.1, by simpa using h.2⟩

private lemma isDelta_univ {α : Type*} [TopologicalSpace α] (n : ℕ) :
    OMA.S_mo_66390.IsDelta n (Set.univ : Set α) := by
  have h := isSigma_empty_and_univ (α := α) (n - 1)
  exact ⟨h.2, by simpa using h.1⟩

theorem OMA.solution : type_of% @OMA.S_mo_66390.main := by
  intro n _ S X Y hX hY hSX hSY
  let Z : ℕ → ℕ → Set (ℕ → ℕ) := fun i j =>
    if i % 2 = 0 then
      match j with
      | 0 => ∅
      | j + 1 => Y (i / 2) j
    else
      match j with
      | 0 => Set.univ
      | j + 1 => X (i / 2) j
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro i j
    dsimp only [Z]
    split_ifs
    · cases j with
      | zero => exact isDelta_empty n
      | succ j => exact hY (i / 2) j
    · cases j with
      | zero => exact isDelta_univ n
      | succ j => exact hX (i / 2) j
  · rw [hSX]
    ext x
    simp only [mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨2 * k + 1, fun j => ?_⟩
      dsimp only [Z]
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [if_neg hmod]
      cases j with
      | zero => trivial
      | succ j => rw [hdiv]; exact hk j
    · rintro ⟨i, hi⟩
      by_cases hmod : i % 2 = 0
      · have h0 := hi 0
        dsimp only [Z] at h0
        rw [if_pos hmod] at h0
        exact h0.elim
      · refine ⟨i / 2, fun j => ?_⟩
        have hj := hi (j + 1)
        dsimp only [Z] at hj
        rw [if_neg hmod] at hj
        exact hj
  · rw [hSY]
    ext x
    simp only [mem_iInter, mem_iUnion]
    constructor
    · intro h i
      by_cases hmod : i % 2 = 0
      · obtain ⟨j, hj⟩ := h (i / 2)
        refine ⟨j + 1, ?_⟩
        dsimp only [Z]
        rw [if_pos hmod]
        exact hj
      · refine ⟨0, ?_⟩
        dsimp only [Z]
        rw [if_neg hmod]
        trivial
    · intro h k
      obtain ⟨j, hj⟩ := h (2 * k)
      dsimp only [Z] at hj
      have hmod : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      rw [if_pos hmod] at hj
      cases j with
      | zero => exact hj.elim
      | succ j =>
        rw [hdiv] at hj
        exact ⟨j, hj⟩
