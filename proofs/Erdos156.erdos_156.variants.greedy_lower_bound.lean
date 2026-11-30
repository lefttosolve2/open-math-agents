import FormalConjectures.ErdosProblems.«156»

/-! Each integer skipped by the greedy Sidon sequence is a midpoint of a pair or a
sum-minus-element of a triple in the prefix (with elements themselves being diagonal
midpoints), giving `N ≤ m² + m³ ≤ (2m)³`. -/

open Finset Filter
open scoped Asymptotics

private def sp (k : ℕ) : Finset ℕ := (greedySidon.aux k).1.1

private lemma sp_ne (k : ℕ) : (sp k).Nonempty := by
  cases k with
  | zero => exact ⟨1, by simp [sp, greedySidon.aux]⟩
  | succ k => simp [sp, greedySidon.aux]

private lemma sp_step (k : ℕ) : sp (k + 1) = insert (greedySidon (k + 1)) (sp k) := by
  simp only [sp, greedySidon, greedySidon.aux]; ext; simp [or_comm]

private lemma sn_ge (k : ℕ) (h : (sp k).Nonempty) : (sp k).max' h + 1 ≤ greedySidon (k + 1) := by
  rw [greedySidon, greedySidon.aux]; dsimp only
  change (greedySidon.aux k).1.1.Nonempty at h
  rw [dif_pos h]; exact (greedySidon.go _ _ _).property.1

private lemma sp_top (k : ℕ) : greedySidon k ∈ sp k := by
  cases k with
  | zero => simp [sp, greedySidon, greedySidon.aux]
  | succ k => rw [sp_step]; exact mem_insert_self _ _

private lemma sp_le (k : ℕ) {x : ℕ} (hx : x ∈ sp k) : x ≤ greedySidon k := by
  cases k with
  | zero =>
    have : x = 1 := by simpa [sp, greedySidon.aux] using hx
    subst x; exact le_rfl
  | succ k =>
    rw [sp_step] at hx
    rcases mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · exact (le_max' _ x hx).trans ((Nat.le_succ _).trans (sn_ge k (sp_ne k)))

private lemma end_ge (k : ℕ) : k + 1 ≤ greedySidon k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have := le_max' (sp k) _ (sp_top k); have := sn_ge k (sp_ne k); omega

private lemma sp_skip (N k x : ℕ) (hpos : 1 ≤ x) (hxN : x ≤ N)
    (hxk : x ≤ greedySidon k) (hx : x ∉ sp k) :
    ¬ IsSidon (((sp k).filter (· ≤ N) : Set ℕ) ∪ {x}) := by
  induction k with
  | zero =>
    have : x = 1 := by change x ≤ 1 at hxk; omega
    subst x; exact (hx (sp_top 0)).elim
  | succ k ih =>
    intro hs
    have hsub : sp k ⊆ sp (k + 1) := by rw [sp_step]; exact subset_insert _ _
    have hxprev : x ∉ sp k := fun h => hx (hsub h)
    by_cases hle : x ≤ greedySidon k
    · refine ih hle hxprev (Set.IsSidon.subset hs (Set.union_subset_union (fun y hy => ?_) le_rfl))
      rw [mem_coe, mem_filter] at hy ⊢; exact ⟨hsub hy.1, hy.2⟩
    · have hall (y : ℕ) (hy : y ∈ sp k) : y < x := (sp_le k hy).trans_lt (lt_of_not_ge hle)
      have hnew : IsSidon ((sp k : Set ℕ) ∪ {x}) :=
        Set.IsSidon.subset hs (Set.union_subset_union (fun y hy => mem_filter.mpr ⟨hsub hy, (hall y hy).le.trans hxN⟩) le_rfl)
      have h := sp_ne k
      have hstep : (sp k).max' h + 1 ≤ x := Nat.succ_le_of_lt (hall _ (max'_mem _ h))
      have hmin : greedySidon (k + 1) ≤ x := by
        rw [greedySidon, greedySidon.aux]; dsimp only
        change (greedySidon.aux k).1.1.Nonempty at h
        rw [dif_pos h, greedySidon.go, dif_pos h]
        exact Nat.find_min' _ ⟨hstep, hxprev, by simpa [sp] using hnew⟩
      exact hx (le_antisymm hmin hxk ▸ sp_top (k + 1))

theorem OMA.solution : type_of% @Erdos156.erdos_156.variants.greedy_lower_bound := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  let A := greedySidonBelow N
  let m := A.card
  let pairs := (A ×ˢ A).image fun z => (z.1 + z.2) / 2
  let triples := (A ×ˢ (A ×ˢ A)).image fun z => z.2.1 + z.2.2 - z.1
  have hcover : Icc 1 N ⊆ pairs ∪ triples := by
    intro x hx
    by_contra hx'
    rw [mem_union, not_or] at hx'
    have hxA : x ∉ A := fun h => hx'.1 (mem_image.mpr ⟨(x, x), mem_product.mpr ⟨h, h⟩, by dsimp; omega⟩)
    have hxI := mem_Icc.mp hx
    have hxnot : x ∉ sp N := fun h => hxA (mem_filter.mpr ⟨h, hxI.2⟩)
    refine sp_skip N N x hxI.1 hxI.2 (hxI.2.trans ((Nat.le_succ _).trans (end_ge N))) hxnot ?_
    refine (Set.IsSidon.insert (Erdos156.greedySidonSet_isSidon N)).2 (Or.inr fun a ha b hb => ⟨fun hab => ?_, fun c hc hab => ?_⟩)
    · exact hx'.1 (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, by dsimp; omega⟩)
    · exact hx'.2 (mem_image.mpr ⟨(a, b, c), mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, hc⟩⟩, by dsimp; omega⟩)
  have hpair : pairs.card ≤ m * m := by rw [← card_product]; exact card_image_le
  have htriple : triples.card ≤ m * (m * m) := by rw [← card_product, ← card_product]; exact card_image_le
  have hN' : N ≤ m * m + m * (m * m) :=
    calc N = (Icc 1 N).card := by simp [Nat.card_Icc]
      _ ≤ (pairs ∪ triples).card := card_le_card hcover
      _ ≤ pairs.card + triples.card := card_union_le _ _
      _ ≤ _ := Nat.add_le_add hpair htriple
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by nlinarith)
  have hbound : (N : ℝ) ≤ (m : ℝ) * m + (m : ℝ) * ((m : ℝ) * m) := by exact_mod_cast hN'
  have hp : (N : ℝ) ≤ (2 * (m : ℝ)) ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show (0 : ℝ) ≤ (m : ℝ) ^ 2 by positivity)]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (N : ℝ) ^ (1 / 3 : ℝ) ≤ ((2 * (m : ℝ)) ^ 3) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hp (by norm_num)
    _ = 2 * (m : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
