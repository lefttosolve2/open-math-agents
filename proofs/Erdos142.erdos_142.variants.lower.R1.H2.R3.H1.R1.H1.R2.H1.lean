import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2

-- Caro–Wei induction from the merged proof by @ivillar.
namespace OMA.CaroWei

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree of x inside the vertex set W. -/
def dg (W : Finset V) (x : V) : ℕ := #(W.filter (G.Adj x))

lemma dg_mono {W W' : Finset V} (h : W' ⊆ W) (x : V) : dg G W' x ≤ dg G W x :=
  card_le_card (filter_subset_filter _ h)

lemma cw : ∀ k, ∀ W : Finset V, #W = k →
    ∃ I ⊆ W, G.IsIndepSet (I : Set V) ∧
      (∑ x ∈ W, (1 : ℝ) / ((dg G W x : ℝ) + 1)) ≤ #I := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro W hWk
  rcases W.eq_empty_or_nonempty with hW | hW
  · exact ⟨∅, empty_subset _, by simp, by simp [hW]⟩
  obtain ⟨v, hvW, hvmin⟩ := W.exists_min_image (dg G W) hW
  set W' := W.filter (fun x => x ≠ v ∧ ¬ G.Adj v x) with hW'
  have hW'W : W' ⊆ W := filter_subset _ _
  have hvW' : v ∉ W' := by simp [hW']
  have hcard : #W' < k := by
    rw [← hWk]
    exact card_lt_card ⟨hW'W, fun h => hvW' (h hvW)⟩
  obtain ⟨I', hI'W', hI'ind, hI'bound⟩ := ih #W' hcard W' rfl
  have hvI' : v ∉ I' := fun h => hvW' (hI'W' h)
  refine ⟨insert v I', ?_, ?_, ?_⟩
  · exact insert_subset hvW (hI'W'.trans hW'W)
  · rw [coe_insert]
    exact hI'ind.insert fun x hx _ => ⟨(mem_filter.mp (hI'W' hx)).2.2, fun h => (mem_filter.mp (hI'W' hx)).2.2 h.symm⟩
  · rw [card_insert_of_notMem hvI']
    push_cast
    have hsplit := sum_filter_add_sum_filter_not W (fun x => x = v ∨ G.Adj v x)
      (fun x => (1 : ℝ) / ((dg G W x : ℝ) + 1))
    have hnot : W.filter (fun x => ¬ (x = v ∨ G.Adj v x)) = W' := by
      rw [hW']
      congr 1
      ext x
      simp only [not_or]
    rw [hnot] at hsplit
    rw [← hsplit]
    have hA : ∑ x ∈ W.filter (fun x => x = v ∨ G.Adj v x), (1 : ℝ) / ((dg G W x : ℝ) + 1)
        ≤ 1 := by
      have hle : ∀ x ∈ W.filter (fun x => x = v ∨ G.Adj v x),
          (1 : ℝ) / ((dg G W x : ℝ) + 1) ≤ 1 / ((dg G W v : ℝ) + 1) := by
        intro x hx
        have := hvmin x (mem_filter.mp hx).1
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right this 1
      calc _ ≤ ∑ x ∈ W.filter (fun x => x = v ∨ G.Adj v x), (1 : ℝ) / ((dg G W v : ℝ) + 1) :=
            sum_le_sum hle
        _ = #(W.filter (fun x => x = v ∨ G.Adj v x)) * (1 / ((dg G W v : ℝ) + 1)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ((dg G W v : ℝ) + 1) * (1 / ((dg G W v : ℝ) + 1)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hsub : W.filter (fun x => x = v ∨ G.Adj v x) ⊆ insert v (W.filter (G.Adj v)) := by
              intro x hx
              rcases (mem_filter.mp hx).2 with h | h
              · exact h ▸ mem_insert_self _ _
              · exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hx).1, h⟩)
            have := (card_le_card hsub).trans (card_insert_le _ _)
            have h2 : (#(W.filter (fun x => x = v ∨ G.Adj v x)) : ℝ) ≤ #(W.filter (G.Adj v)) + 1 := by
              exact_mod_cast this
            unfold dg
            exact h2
        _ = 1 := by field_simp
    have hB : ∑ x ∈ W', (1 : ℝ) / ((dg G W x : ℝ) + 1) ≤
        ∑ x ∈ W', (1 : ℝ) / ((dg G W' x : ℝ) + 1) := by
      apply sum_le_sum
      intro x _
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right (dg_mono G hW'W x) 1
    linarith

end OMA.CaroWei


open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2.H1 := by
  classical
  intro V A E hloop
  let G : SimpleGraph V :=
    { Adj := fun x y => (x,y) ∈ E ∨ (y,x) ∈ E
      symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
      loopless := ⟨fun x h => (hloop (x,x) (h.elim id id)) rfl⟩ }
  obtain ⟨B, hBA, hB, hcw⟩ := OMA.CaroWei.cw G A.card A rfl
  refine ⟨B, hBA, ?_, fun e he hx hy => hB hx hy (hloop e he) (Or.inl he)⟩
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  let deg := OMA.CaroWei.dg G A
  have hdeg (x : V) : deg x ≤ (E.filter (fun e => e.1 = x)).card +
      (E.filter (fun e => e.2 = x)).card := by
    let out := E.filter fun e => e.1 = x
    let inc := E.filter fun e => e.2 = x
    have hsub : A.filter (G.Adj x) ⊆ out.image Prod.snd ∪ inc.image Prod.fst := by
      intro y hy
      rcases (mem_filter.mp hy).2 with h | h
      · exact mem_union_left _ (mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨h,rfl⟩,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(y,x), mem_filter.mpr ⟨h,rfl⟩,rfl⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))
  have hsum : ∑ x ∈ A, deg x ≤ 2 * E.card := by
    refine (sum_le_sum (fun x _ => hdeg x)).trans ?_
    rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter E A Prod.fst, sum_card_fiberwise_eq_card_filter E A Prod.snd, two_mul]
    exact Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)
  let w := fun x => (deg x : ℝ) + 1
  have hw (x : V) : 0 < w x := by dsimp [w]; positivity
  have htotal : 0 < ∑ x ∈ A, w x := sum_pos (fun x _ => hw x) hA
  have htitu := sq_sum_div_le_sum_sq_div A (fun _ => (1 : ℝ)) (fun x _ => hw x)
  have hcs : (A.card : ℝ)^2 ≤ (B.card : ℝ) * ∑ x ∈ A, w x := by
    apply (div_le_iff₀ htotal).mp
    exact (by simpa using htitu : (A.card : ℝ)^2 / ∑ x ∈ A, w x ≤ ∑ x ∈ A, 1 / w x).trans hcw
  have htot : ∑ x ∈ A, w x ≤ (A.card : ℝ) + 2 * E.card := by
    simp only [w, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    have hr : ∑ x ∈ A, (deg x : ℝ) ≤ 2 * (E.card : ℝ) := by exact_mod_cast hsum
    linarith
  have := hcs.trans (mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg _))
  rw [mul_comm] at this
  exact_mod_cast this
