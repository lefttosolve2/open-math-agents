import OMAStatements.S_mo_66390
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

open Set
open OMA.S_mo_66390

private lemma isSigma_empty_and_univ {α : Type*} [TopologicalSpace α] (k : ℕ) :
    IsSigma k (∅ : Set α) ∧ IsSigma k (univ : Set α) := by
  induction k with
  | zero => exact ⟨isOpen_empty, isOpen_univ⟩
  | succ k ih =>
      obtain ⟨h_empty, h_univ⟩ := ih
      exact ⟨⟨fun _ => (∅ : Set α), fun _ => by simpa using h_univ, by ext x; simp⟩,
             ⟨fun _ => (univ : Set α), fun _ => by simpa using h_empty, by ext x; simp⟩⟩

private lemma isDelta_empty {α : Type*} [TopologicalSpace α] {n : ℕ} (hn : 0 < n) :
    IsDelta n (∅ : Set α) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  obtain ⟨h_empty, h_univ⟩ := isSigma_empty_and_univ (α := α) k
  exact ⟨h_empty, by simpa using h_univ⟩

private lemma isDelta_univ {α : Type*} [TopologicalSpace α] {n : ℕ} (hn : 0 < n) :
    IsDelta n (univ : Set α) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  obtain ⟨h_empty, h_univ⟩ := isSigma_empty_and_univ (α := α) k
  exact ⟨h_univ, by simpa using h_empty⟩

theorem OMA.solution : type_of% @OMA.S_mo_66390.main := by
  intro n hn S X Y hX hY hSX hSY
  let Z : ℕ → ℕ → Set (ℕ → ℕ) := fun row j =>
    if (Nat.unpair row).1 = 0 then
      if j = 0 then univ else X (Nat.unpair row).2 (j - 1)
    else
      if j = 0 then ∅ else Y (Nat.unpair row).2 (j - 1)
  have hZ0 : ∀ i j, Z (Nat.pair 0 i) j = (if j = 0 then univ else X i (j - 1)) := by
    intro i j
    have h_unpair : Nat.unpair (Nat.pair 0 i) = (0, i) := Nat.unpair_pair 0 i
    show (if (Nat.unpair (Nat.pair 0 i)).1 = 0 then
      (if j = 0 then univ else X (Nat.unpair (Nat.pair 0 i)).2 (j - 1))
      else (if j = 0 then ∅ else Y (Nat.unpair (Nat.pair 0 i)).2 (j - 1)))
      = (if j = 0 then univ else X i (j - 1))
    rw [h_unpair]
    simp
  have hZ1 : ∀ i j, Z (Nat.pair 1 i) j = (if j = 0 then ∅ else Y i (j - 1)) := by
    intro i j
    have h_unpair : Nat.unpair (Nat.pair 1 i) = (1, i) := Nat.unpair_pair 1 i
    show (if (Nat.unpair (Nat.pair 1 i)).1 = 0 then
      (if j = 0 then univ else X (Nat.unpair (Nat.pair 1 i)).2 (j - 1))
      else (if j = 0 then ∅ else Y (Nat.unpair (Nat.pair 1 i)).2 (j - 1)))
      = (if j = 0 then ∅ else Y i (j - 1))
    rw [h_unpair]
    simp
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro i j
    dsimp only [Z]
    by_cases ha : (Nat.unpair i).1 = 0
    · rw [if_pos ha]
      by_cases hj : j = 0
      · rw [if_pos hj]; exact isDelta_univ hn
      · rw [if_neg hj]; exact hX _ _
    · rw [if_neg ha]
      by_cases hj : j = 0
      · rw [if_pos hj]; exact isDelta_empty hn
      · rw [if_neg hj]; exact hY _ _
  · rw [hSX]
    apply le_antisymm
    · intro x hx
      rw [Set.mem_iUnion] at hx ⊢
      obtain ⟨i, hi⟩ := hx
      rw [Set.mem_iInter] at hi
      refine ⟨Nat.pair 0 i, ?_⟩
      rw [Set.mem_iInter]
      intro j
      rw [hZ0 i j]
      by_cases hj : j = 0
      · rw [if_pos hj]; exact Set.mem_univ _
      · rw [if_neg hj]; exact hi (j - 1)
    · intro x hx
      rw [Set.mem_iUnion] at hx ⊢
      obtain ⟨row, hrow⟩ := hx
      rw [Set.mem_iInter] at hrow
      by_cases ha : (Nat.unpair row).1 = 0
      · refine ⟨(Nat.unpair row).2, ?_⟩
        rw [Set.mem_iInter]
        intro j
        have h := hrow (j + 1)
        have key : Z row (j + 1) = X (Nat.unpair row).2 ((j + 1) - 1) := by
          dsimp only [Z]
          rw [if_pos ha]
          rw [if_neg (by simp : j + 1 ≠ 0)]
        rw [key] at h
        simpa using h
      · exfalso
        have h := hrow 0
        have key : Z row 0 = ∅ := by
          dsimp only [Z]
          rw [if_neg ha]
          simp
        rw [key] at h
        simpa using h
  · rw [hSY]
    apply le_antisymm
    · intro x hx
      rw [Set.mem_iInter] at hx ⊢
      intro row
      rw [Set.mem_iUnion]
      by_cases ha : (Nat.unpair row).1 = 0
      · refine ⟨0, ?_⟩
        have key : Z row 0 = univ := by
          dsimp only [Z]
          rw [if_pos ha]
          simp
        rw [key]
        exact Set.mem_univ _
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hx (Nat.unpair row).2)
        refine ⟨j + 1, ?_⟩
        have key : Z row (j + 1) = Y (Nat.unpair row).2 ((j + 1) - 1) := by
          dsimp only [Z]
          rw [if_neg ha]
          rw [if_neg (by simp : j + 1 ≠ 0)]
        rw [key]
        simpa using hj
    · intro x hx
      rw [Set.mem_iInter] at hx ⊢
      intro i
      have h := hx (Nat.pair 1 i)
      rw [Set.mem_iUnion] at h ⊢
      obtain ⟨j, hj⟩ := h
      rw [hZ1 i j] at hj
      by_cases hj0 : j = 0
      · rw [if_pos hj0] at hj
        exact absurd hj (by simp)
      · rw [if_neg hj0] at hj
        exact ⟨j - 1, by simpa using hj⟩
