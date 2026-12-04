import OMAStatements.S_arxiv_2606_17366

open OMA.S_arxiv_2606_17366

private def unknottedPerm : Polygon where
  toFun := ![0, 1, 4, 3, 6, 2, 5]
  invFun := ![0, 1, 5, 3, 2, 6, 4]
  left_inv := by decide
  right_inv := by decide

private def trefoilPerm : Polygon where
  toFun := ![0, 1, 4, 2, 5, 3, 6]
  invFun := ![0, 1, 3, 5, 2, 4, 6]
  left_inv := by decide
  right_inv := by decide

private lemma apex_dist_le : ∀ u v : Vertex, u ≠ 0 → v ≠ 0 → u ≠ v →
    squaredDistance 0 u ≤ squaredDistance u v := by decide

private lemma sqdist_symm : ∀ u v : Vertex,
    squaredDistance v u = squaredDistance u v := by decide

private lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b h
  decide

private def myMergeFuel {α : Type} (le : α → α → Bool) : ℕ → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
      if le x y then x :: myMergeFuel le k xs (y :: ys)
      else y :: myMergeFuel le k (x :: xs) ys

private lemma myMergeFuel_eq {α : Type} (le : α → α → Bool) :
    ∀ (k : ℕ) (xs ys : List α), xs.length + ys.length ≤ k →
      myMergeFuel le k xs ys = List.merge xs ys le
  | 0, [], [], _ => by simp [myMergeFuel]
  | 0, _ :: _, _, h => by simp at h
  | 0, [], _ :: _, h => by simp at h
  | k + 1, [], ys, _ => by simp [myMergeFuel]
  | k + 1, x :: xs, [], _ => by simp [myMergeFuel]
  | k + 1, x :: xs, y :: ys, h => by
    rw [myMergeFuel, List.merge]
    split_ifs
    · congr 1; exact myMergeFuel_eq le k xs (y :: ys) (by simp at h ⊢; omega)
    · congr 1; exact myMergeFuel_eq le k (x :: xs) ys (by simp at h ⊢; omega)

private def myMerge {α : Type} (le : α → α → Bool) (xs ys : List α) : List α :=
  myMergeFuel le (xs.length + ys.length) xs ys

private lemma myMerge_eq {α : Type} (le : α → α → Bool) (xs ys : List α) :
    myMerge le xs ys = List.merge xs ys le :=
  myMergeFuel_eq le (xs.length + ys.length) xs ys le_rfl

private lemma ms2 {α : Type} (a b : α) (le : α → α → Bool) :
    [a, b].mergeSort le = myMerge le [a] [b] := by
  rw [myMerge_eq, List.mergeSort]
  simp only [List.MergeSort.Internal.splitInTwo, List.splitAt_eq, List.length_cons, List.length_nil]
  norm_num

private lemma ms3 {α : Type} (a b c : α) (le : α → α → Bool) :
    [a, b, c].mergeSort le = myMerge le (myMerge le [a] [b]) [c] := by
  rw [myMerge_eq, myMerge_eq, List.mergeSort]
  simp only [List.MergeSort.Internal.splitInTwo, List.splitAt_eq, List.length_cons, List.length_nil]
  norm_num
  rw [ms2, myMerge_eq]

private def trefoilDiag : List Crossing :=
  [⟨0, 4, 132, 31, 58, 192⟩, ⟨2, 4, 290, 109, 215, -1098⟩, ⟨2, 6, 95, 65, 45, 525⟩]

private def trefoilVisits : List Visit :=
  [⟨0, 31, 132, 0, true⟩, ⟨2, 109, 290, 1, false⟩, ⟨2, 65, 95, 2, true⟩,
   ⟨4, 58, 132, 0, false⟩, ⟨4, 215, 290, 1, true⟩, ⟨6, 45, 95, 2, false⟩]

private lemma hdiag_trefoil : diagram trefoilPerm = trefoilDiag := by decide +kernel

private lemma hvis_trefoil : visits trefoilPerm = trefoilVisits := by
  unfold visits
  rw [hdiag_trefoil]
  have hraw : (trefoilDiag.zipIdx.flatMap fun (c, label) =>
      [⟨c.first, c.firstParameter, c.denominator, label, decide (0 < c.heightGap)⟩,
       ⟨c.second, c.secondParameter, c.denominator, label, decide (c.heightGap < 0)⟩] : List Visit) =
      [⟨0, 31, 132, 0, true⟩, ⟨4, 58, 132, 0, false⟩, ⟨2, 109, 290, 1, false⟩,
       ⟨4, 215, 290, 1, true⟩, ⟨2, 65, 95, 2, true⟩, ⟨6, 45, 95, 2, false⟩] := by decide
  rw [hraw]
  rw [List.mergeSort]
  simp only [List.MergeSort.Internal.splitInTwo, List.splitAt_eq, List.length_cons, List.length_nil]
  norm_num
  rw [ms3, ms3, ← myMerge_eq]
  unfold trefoilVisits
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_17366.main := by
  refine ⟨by decide, by unfold projectedGeneralPosition; decide, ?_, ?_⟩
  · refine ⟨unknottedPerm, trefoilPerm, ?_, by decide +kernel, ?_, ?_⟩
    · rw [unknottedPerm.surjective.range_comp, trefoilPerm.surjective.range_comp]
    · unfold regularDiagram
      rw [hdiag_trefoil, hvis_trefoil]
      exact ⟨by decide, by decide⟩
    · unfold gaussWord
      rw [hvis_trefoil]
      decide
  · intro s c
    let f : ConeChain s :=
      { coeff := fun u v => if u = 0 ∨ v = 0 then 0 else c.coeff u v
        symm := fun u v => by
          by_cases hu : u = 0
          · simp [hu]
          · by_cases hv : v = 0
            · simp [hv]
            · simp [hu, hv, c.symm u v]
        diagonal := fun u => by
          by_cases hu : u = 0
          · simp [hu]
          · simp [hu, c.diagonal u]
        apex := fun u => by simp
        supported := fun u v hne => by
          have hu : u ≠ 0 := fun h => hne (by simp [h])
          have hv : v ≠ 0 := fun h => hne (by simp [h])
          have hne_c : c.coeff u v ≠ 0 := by simpa [hu, hv] using hne
          have huv : u ≠ v := fun h => hne_c (by subst h; exact c.diagonal u)
          have hle_uv : (squaredDistance u v : ℝ) ≤ s := by
            by_contra hgt
            push_neg at hgt
            exact hne_c (c.supported u v hgt)
          have h0u : (squaredDistance 0 u : ℝ) ≤ (squaredDistance u v : ℝ) := by
            exact_mod_cast apex_dist_le u v hu hv huv
          have h0v : (squaredDistance 0 v : ℝ) ≤ (squaredDistance u v : ℝ) := by
            rw [← sqdist_symm u v]
            exact_mod_cast apex_dist_le v u hv hu huv.symm
          exact ⟨hle_uv, h0u.trans hle_uv, h0v.trans hle_uv⟩ }
    have hsum_nz : ∀ w : Vertex, w ≠ 0 → ∑ k : Vertex, f.coeff w k = c.coeff w 0 := by
      intro w hw
      have hsplit : ∑ k : Vertex, c.coeff w k =
          c.coeff w 0 + ∑ k ∈ Finset.univ.erase (0 : Vertex), c.coeff w k :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Vertex))).symm
      have hf_split : ∑ k : Vertex, f.coeff w k =
          ∑ k ∈ Finset.univ.erase (0 : Vertex), c.coeff w k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Vertex))]
        simp only [f, or_true, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        simp [hw, hk0]
      have hcyc := c.closed w
      rw [hsplit] at hcyc
      rw [hf_split]
      exact (zmod2_eq_of_add_eq_zero hcyc).symm
    refine ⟨f, fun u v => ?_⟩
    unfold ConeChain.boundary
    by_cases huv : u = v
    · subst huv; simp [c.diagonal u]
    · by_cases hu : u = 0
      · subst hu
        have hv : v ≠ 0 := Ne.symm huv
        simp only [huv, ↓reduceIte, hsum_nz v hv, c.symm 0 v]
      · by_cases hv : v = 0
        · subst hv
          simp only [huv, hu, ↓reduceIte, hsum_nz u hu]
        · simp only [huv, hu, hv, ↓reduceIte, f, or_self]
