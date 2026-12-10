import OMAStatements.S_mo_254753
import Mathlib

-- Problem: mo-254753
-- Upstream: https://mathoverflow.net/questions/254753
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux254753
open OMA.S_mo_254753 Finset

theorem avoid_eq {n : ℕ} (H : Graph n) (j : ℕ) : ∀ (ws : List (Graph n)) (F : Graph n),
    avoid H j F ws = (((H.powersetCard j).filter fun G =>
      Disjoint G F ∧ ∀ W ∈ ws, (G ∩ W).Nonempty).card : ℤ) := by
  intro ws
  induction ws with
  | nil =>
    intro F
    simp only [avoid, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    congr 1
    rw [← Finset.card_powersetCard]
    congr 1
    ext G
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    tauto
  | cons W ws ih =>
    intro F
    simp only [avoid, ih]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (H.powersetCard j).filter fun G => Disjoint G F ∧ ∀ W ∈ ws, (G ∩ W).Nonempty)
      (fun G => (G ∩ W).Nonempty)
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    have e1 : ((H.powersetCard j).filter fun G =>
        (Disjoint G F ∧ ∀ W ∈ ws, (G ∩ W).Nonempty) ∧ (G ∩ W).Nonempty) =
        ((H.powersetCard j).filter fun G =>
        Disjoint G F ∧ ∀ W' ∈ W :: ws, (G ∩ W').Nonempty) := by
      ext G; simp only [mem_filter, List.mem_cons, forall_eq_or_imp]; tauto
    have e2 : ((H.powersetCard j).filter fun G =>
        (Disjoint G F ∧ ∀ W ∈ ws, (G ∩ W).Nonempty) ∧ ¬ (G ∩ W).Nonempty) =
        ((H.powersetCard j).filter fun G =>
        Disjoint G (F ∪ W) ∧ ∀ W ∈ ws, (G ∩ W).Nonempty) := by
      ext G
      simp only [mem_filter, disjoint_union_right, Finset.not_nonempty_iff_eq_empty,
        ← Finset.disjoint_iff_inter_eq_empty]
      tauto
    rw [e1, e2] at hsplit
    omega

theorem cut_sub {n : ℕ} {G H : Graph n} (h : G ⊆ H) (A : Finset (Fin n)) :
    cut G A = G ∩ cut H A := by
  ext e; simp only [cut, mem_filter, mem_inter]
  constructor
  · rintro ⟨hG, hc⟩; exact ⟨hG, h hG, hc⟩
  · rintro ⟨hG, _, hc⟩; exact ⟨hG, hc⟩

theorem meets_iff {n : ℕ} (H G : Graph n) (k : ℕ) (hGH : G ⊆ H) :
    (∀ W ∈ (forbidden H k).toList, (G ∩ W).Nonempty) ↔ atLeast G k := by
  simp only [Finset.mem_toList]
  constructor
  · intro hW A hA
    by_contra hlt
    push Not at hlt
    have hmem : cut H A \ cut G A ∈ forbidden H k := by
      simp only [forbidden, mem_biUnion, mem_image, mem_filter, mem_powerset]
      refine ⟨A, hA, cut G A, ⟨?_, hlt⟩, rfl⟩
      rw [cut_sub hGH]; exact inter_subset_right
    obtain ⟨x, hx⟩ := hW _ hmem
    simp only [mem_inter, mem_sdiff] at hx
    apply hx.2.2
    rw [cut_sub hGH]; exact mem_inter.mpr ⟨hx.1, hx.2.1⟩
  · intro hG W hW
    simp only [forbidden, mem_biUnion, mem_image, mem_filter, mem_powerset] at hW
    obtain ⟨A, hA, B, ⟨hB, hBk⟩, rfl⟩ := hW
    have hk := hG A hA
    obtain ⟨x, hx1, hx2⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le hBk hk)
    rw [cut_sub hGH] at hx1
    exact ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx1).1, mem_sdiff.mpr ⟨(mem_inter.mp hx1).2, hx2⟩⟩⟩

theorem atLeast_mono {n : ℕ} (G : Graph n) (k : ℕ) (h : atLeast G (k+1)) : atLeast G k :=
  fun A hA => Nat.le_of_succ_le (h A hA)

theorem count_eq {n : ℕ} (H : Graph n) (k j : ℕ) :
    countAt H k j = (((levelGraphs H k).filter fun G => G.card = j).card : ℤ) := by
  classical
  unfold countAt
  rw [avoid_eq, avoid_eq]
  simp only [disjoint_empty_right, true_and]
  have hk : ∀ m, ((H.powersetCard j).filter fun G =>
      ∀ W ∈ (forbidden H m).toList, (G ∩ W).Nonempty) =
      ((H.powersetCard j).filter fun G => atLeast G m) := by
    intro m
    apply Finset.filter_congr
    intro G hG
    exact meets_iff H G m (mem_powersetCard.mp hG).1
  rw [hk, hk]
  have hsub : ((H.powersetCard j).filter fun G => atLeast G (k+1)) ⊆
      ((H.powersetCard j).filter fun G => atLeast G k) := by
    intro G; simp only [mem_filter]; exact fun ⟨a, b⟩ => ⟨a, atLeast_mono G k b⟩
  rw [← Nat.cast_sub (card_le_card hsub), ← card_sdiff_of_subset hsub]
  apply congrArg (fun s : Finset (Graph n) => (s.card : ℤ))
  ext G
  simp only [levelGraphs, mem_sdiff, mem_filter, mem_powersetCard, mem_powerset]
  tauto

end OMA.Aux254753

open OMA.S_mo_254753 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_254753.main := by
  classical
  intro n _ H k
  refine ⟨fun j => OMA.Aux254753.count_eq H k j, ?_⟩
  intro p _ _ _
  have key : ∀ f : ℕ → ℝ, (∑ G ∈ levelGraphs H k, f G.card) =
      ∑ j ∈ range (H.card+1), (countAt H k j : ℝ) * f j := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (s := levelGraphs H k) (t := range (H.card+1))
      (g := fun G => G.card)]
    · apply Finset.sum_congr rfl
      intro j _
      rw [OMA.Aux254753.count_eq]
      push_cast
      rw [Finset.sum_congr rfl (fun G hG => by rw [(mem_filter.mp hG).2]), Finset.sum_const,
        nsmul_eq_mul]
    · intro G hG
      simp only [levelGraphs, mem_filter, mem_powerset] at hG
      exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card hG.1))
  have h1 := key (fun c => (c : ℝ) * (p ^ c * (1 - p) ^ (H.card - c)))
  have h2 := key (fun c => p ^ c * (1 - p) ^ (H.card - c))
  simp only [weight, massAt]
  rw [h1, h2]
  congr 1
  · apply Finset.sum_congr rfl; intro j _; ring
  · apply Finset.sum_congr rfl; intro j _; ring
