import FormalConjectures.ErdosProblems.«787»

/-! Descending greedy selection gives Klarner's logarithmic lower bound. -/

open Erdos787 Filter Finset

private lemma kg {P : Finset ℝ} {s : ℝ} (hP : ∀ x ∈ P, 0 < s * x) (D : Finset ℝ) :
    ∃ B ⊆ P \ D, P.card + 1 ≤ 2 ^ B.card * (D.card + 1) ∧
      ∀ a ∈ B, ∀ b ∈ B, a ≠ b → a + b ∉ P := by
  rcases (P \ D).eq_empty_or_nonempty with h | h
  · exact ⟨∅, by simp, by simpa using card_le_card (sdiff_eq_empty_iff_subset.1 h), by simp⟩
  obtain ⟨x, hx, hmax⟩ := (P \ D).exists_max_image (s * ·) h
  let E := D.image (· - x)
  let D' := insert x (D ∪ E)
  have hsub : P \ D' ⊆ P \ D :=
    sdiff_subset_sdiff Subset.rfl (subset_union_left.trans (subset_insert _ _))
  have hlt : (P \ D').card < (P \ D).card :=
    card_lt_card ((ssubset_iff_of_subset hsub).2 ⟨x, hx, by simp [D']⟩)
  obtain ⟨B, hB, hcard, hfree⟩ := kg hP D'
  have hnew {y} (hy : y ∈ B) : x + y ∉ P := fun hsum => by
    have ⟨hyP, hyD'⟩ := mem_sdiff.1 (hB hy)
    simp [D', E] at hyD'
    have := hmax (x + y) (mem_sdiff.2 ⟨hsum, fun h => hyD'.2.2 _ h (add_sub_cancel_left x y)⟩)
    rw [mul_add] at this
    linarith [hP y hyP]
  refine ⟨insert x B, insert_subset hx (hB.trans hsub), ?_, ?_⟩
  · have : D'.card ≤ (D ∪ E).card + 1 := card_insert_le _ _
    have := card_union_le D E
    have : E.card ≤ D.card := card_image_le
    rw [card_insert_of_notMem fun h => by simpa [D'] using hB h, pow_succ]
    nlinarith [show D'.card + 1 ≤ 2 * (D.card + 1) by omega]
  · intro a ha b hb hne hsum
    rcases mem_insert.1 ha with rfl | h1 <;> rcases mem_insert.1 hb with rfl | h2
    exacts [hne rfl, hnew h2 hsum, hnew h1 (add_comm a b ▸ hsum), hfree a h1 b h2 hne hsum]
termination_by (P \ D).card

theorem OMA.solution : type_of% @Erdos787.erdos_787.variants.klarner := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : n < 2 ^ (g ℝ n + 1) := by
    by_contra! h
    suffices g ℝ n + 1 ≤ g ℝ n by omega
    refine le_g fun A hA => ?_
    let f (s : ℝ) := A.filter (0 < s * ·)
    have ⟨s, hs⟩ : ∃ s, A.card ≤ 2 * (f s).card + 1 := by
      have := card_le_card (show A ⊆ insert 0 (f 1 ∪ f (-1)) from fun a ha => by
        rcases lt_trichotomy a 0 with h | rfl | h <;> simp [f, ha, h])
      have := card_insert_le 0 (f 1 ∪ f (-1))
      have := card_union_le (f 1) (f (-1))
      rcases le_total (f 1).card (f (-1)).card with _ | _
      exacts [⟨-1, by omega⟩, ⟨1, by omega⟩]
    obtain ⟨B, hB, hcard, hfree⟩ := kg (P := f s) (fun _ hx => (mem_filter.1 hx).2) ∅
    rw [sdiff_empty] at hB
    refine ⟨B, hB.trans (filter_subset _ _),
      Nat.lt_succ_iff.1 <| (Nat.pow_lt_pow_iff_right one_lt_two).1 <| by
        simp [pow_succ'] at hcard ⊢; omega,
      (disjoint_restrictedSumset_iff A B).2 fun a ha b hb hne hsum =>
        hfree a ha b hb hne (mem_filter.2 ⟨hsum, ?_⟩)⟩
    rw [mul_add]
    exact add_pos (mem_filter.1 (hB ha)).2 (mem_filter.1 (hB hb)).2
  have hlog : Real.log n ≤ Real.log ((2 : ℝ) ^ (g ℝ n + 1)) :=
    Real.log_le_log (by positivity) (mod_cast hn2.le)
  rw [Real.log_pow] at hlog
  have := Real.log_le_sub_one_of_pos zero_lt_two
  push_cast at hlog
  nlinarith [show (1 : ℝ) ≤ g ℝ n by
    exact_mod_cast Nat.pos_of_ne_zero fun h => by simp [h] at hn2; omega]
