import OMAStatements.S_mo_254753

open Finset OMA.S_mo_254753

private lemma cut_inter {n} {H G : Graph n} (h : G ⊆ H) (A : Finset (Fin n)) :
    cut G A = cut H A ∩ G := by
  ext e
  simp only [cut, mem_filter, mem_inter]
  tauto

private lemma misses_iff {n} {H G : Graph n} (h : G ⊆ H) (k : ℕ) :
    (∀ W ∈ forbidden H k, ¬Disjoint W G) ↔ atLeast G k := by
  classical
  constructor
  · intro ok A hA
    by_contra! bad
    have sub : cut G A ⊆ cut H A := by rw [cut_inter h]; exact inter_subset_left
    apply ok (cut H A \ cut G A) (mem_biUnion.mpr ⟨A,hA,mem_image.mpr
      ⟨cut G A, mem_filter.mpr ⟨mem_powerset.mpr sub, bad⟩,rfl⟩⟩)
    rw [cut_inter h]
    exact disjoint_left.mpr fun e he hg => (mem_sdiff.mp he).2 (mem_inter.mpr ⟨(mem_sdiff.mp he).1,hg⟩)
  · intro ok W hw hd
    obtain ⟨A,hA,hb⟩ := mem_biUnion.mp hw
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
    have sub : cut G A ⊆ B := by
      rw [cut_inter h]
      intro e he
      by_contra he'
      exact disjoint_left.mp hd (mem_sdiff.mpr ⟨(mem_inter.mp he).1,he'⟩) (mem_inter.mp he).2
    have := card_le_card sub
    exact (not_lt_of_ge (ok A hA)) (lt_of_le_of_lt this (mem_filter.mp hB).2)

open Classical in
private lemma formula {n} (H : Graph n) (j : ℕ) (F : Graph n) (ws : List (Graph n)) :
    avoid H j F ws = ∑ G ∈ H.powersetCard j,
      (if Disjoint F G ∧ ∀ W ∈ ws, ¬Disjoint W G then (1:ℤ) else 0) := by
  classical
  induction ws generalizing F with
  | nil =>
    have hs : ((H.powersetCard j).filter fun G => Disjoint F G) = (H \ F).powersetCard j := by
      ext G
      simp only [mem_filter,mem_powersetCard,subset_sdiff,disjoint_comm]
      tauto
    simp only [avoid, List.not_mem_nil, false_implies, implies_true, and_true]
    rw [← sum_filter, hs, sum_const, nsmul_one, card_powersetCard]
  | cons W ws ih =>
    rw [avoid, ih, ih, ← sum_sub_distrib]
    apply sum_congr rfl
    intro G _
    have hq : (∀ X ∈ W :: ws, ¬Disjoint X G) ↔ ¬Disjoint W G ∧ ∀ X ∈ ws, ¬Disjoint X G := by simp
    by_cases hF : Disjoint F G <;> by_cases hW : Disjoint W G <;>
      by_cases h : ∀ X ∈ ws, ¬Disjoint X G <;> simp [hF,hW,h,hq,disjoint_union_left]

private lemma counts {n} (H : Graph n) (k j : ℕ) :
    countAt H k j = (((levelGraphs H k).filter fun G => G.card = j).card : ℤ) := by
  classical
  have hs : ((levelGraphs H k).filter fun G => G.card = j) =
      ((H.powersetCard j).filter fun G => atLeast G k ∧ ¬atLeast G (k+1)) := by
    ext; simp [levelGraphs, mem_powersetCard, and_assoc,and_comm,and_left_comm]
  rw [countAt, formula, formula, ← sum_sub_distrib, hs]
  have eqn (G : Graph n) (hg : G ∈ H.powersetCard j) (r : ℕ) :
      (∀ W ∈ (forbidden H r).toList, ¬Disjoint W G) ↔ atLeast G r := by
    simpa using misses_iff (mem_powersetCard.mp hg).1 r
  rw [← sum_boole]
  apply sum_congr rfl
  intro G hg
  simp only [disjoint_empty_left, true_and, eqn G hg]
  have mono : atLeast G (k+1) → atLeast G k := fun h A ha => (Nat.le_succ k).trans (h A ha)
  by_cases a : atLeast G k <;> by_cases b : atLeast G (k+1) <;> simp_all

private lemma group_by_size {n} (H : Graph n) (k : ℕ) (f : ℕ → ℝ) :
    (∑ G ∈ levelGraphs H k, f G.card) =
    ∑ j ∈ range (H.card+1), ((((levelGraphs H k).filter fun G => G.card = j).card : ℕ) : ℝ) * f j := by
  classical
  calc
    _ = ∑ G ∈ levelGraphs H k, ∑ j ∈ range (H.card+1), if G.card = j then f j else 0 := by
      apply sum_congr rfl
      intro G hG
      have h := card_le_card (mem_powerset.mp (mem_filter.mp (show G ∈ levelGraphs H k from hG)).1)
      simp [mem_range.mpr (show G.card < H.card+1 by omega)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_254753.main := by
  intro n _ H k
  refine ⟨counts H k, ?_⟩
  intro p _ _ _
  unfold weight
  rw [group_by_size H k (fun j => (j:ℝ)* (p^j*(1-p)^(H.card-j))),
    group_by_size H k (fun j => p^j*(1-p)^(H.card-j))]
  simp only [massAt, counts, Int.cast_natCast]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring
