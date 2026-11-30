import OMAStatements.S_mo_449721

open scoped ENNReal
open OMA.S_mo_449721

private lemma idxEq_subset_idxLe (d j : ℕ) : idxEq d j ⊆ idxLe d j := by
  intro k hk
  simp only [idxEq, idxLe, Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hk.2.le⟩

private lemma holderLoc_le_holder {d : ℕ} (α : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    holderLoc α g ≤ holder α g := by
  refine iSup_le fun x => iSup_le fun y => iSup_le fun hpos => iSup_le fun _ => ?_
  exact le_iSup_of_le x <| le_iSup_of_le y <| le_iSup_of_le hpos le_rfl

private lemma holder_le_holderLoc_add_two_supNorm {d : ℕ} {α : ℝ} (hα : 0 < α)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    holder α g ≤ holderLoc α g + 2 * supNorm g := by
  refine iSup_le fun x => iSup_le fun y => iSup_le fun hpos => ?_
  by_cases hle : dist x y ≤ 1
  · have hmem : ENNReal.ofReal (|g x - g y| / dist x y ^ α) ≤ holderLoc α g := by
      unfold holderLoc
      exact le_iSup_of_le x <| le_iSup_of_le y <| le_iSup_of_le hpos <|
        le_iSup (fun _ : dist x y ≤ 1 => ENNReal.ofReal (|g x - g y| / dist x y ^ α)) hle
    exact le_trans hmem le_self_add
  · push Not at hle
    have hpow : (1 : ℝ) ≤ dist x y ^ α := Real.one_le_rpow hle.le hα.le
    have hdiv : |g x - g y| / dist x y ^ α ≤ |g x| + |g y| :=
      le_trans (div_le_self (abs_nonneg _) hpow) (abs_sub (g x) (g y))
    calc
      ENNReal.ofReal (|g x - g y| / dist x y ^ α)
          ≤ ENNReal.ofReal (|g x| + |g y|) := ENNReal.ofReal_le_ofReal hdiv
      _ = ENNReal.ofReal |g x| + ENNReal.ofReal |g y| :=
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ supNorm g + supNorm g :=
            add_le_add (le_iSup (fun z => ENNReal.ofReal |g z|) x)
              (le_iSup (fun z => ENNReal.ofReal |g z|) y)
      _ = 2 * supNorm g := (two_mul _).symm
      _ ≤ holderLoc α g + 2 * supNorm g := le_add_self

theorem OMA.solution : type_of% @OMA.S_mo_449721.main := by
  intro α hα _ d j _ _
  refine ⟨3, by simp, fun f _ => ⟨?_, ?_⟩⟩
  · unfold normH normC
    gcongr with k _
    exact holderLoc_le_holder α (D k f)
  · set S := ∑ k ∈ idxLe d j, supNorm (D k f)
    set H := ∑ k ∈ idxEq d j, holderLoc α (D k f)
    have hsum : ∑ k ∈ idxEq d j, holder α (D k f) ≤ H + 2 * S := by
      calc
        ∑ k ∈ idxEq d j, holder α (D k f)
            ≤ ∑ k ∈ idxEq d j, (holderLoc α (D k f) + 2 * supNorm (D k f)) :=
              Finset.sum_le_sum fun k _ => holder_le_holderLoc_add_two_supNorm hα (D k f)
        _ = H + ∑ k ∈ idxEq d j, 2 * supNorm (D k f) := Finset.sum_add_distrib
        _ = H + 2 * ∑ k ∈ idxEq d j, supNorm (D k f) := by rw [Finset.mul_sum]
        _ ≤ H + 2 * S := by
              gcongr
              exact Finset.sum_le_sum_of_subset (idxEq_subset_idxLe d j)
    calc
      normC d j α f = S + ∑ k ∈ idxEq d j, holder α (D k f) := rfl
      _ ≤ S + (H + 2 * S) := by gcongr
      _ = 3 * S + H := by ring
      _ ≤ 3 * S + 3 * H := by
            gcongr
            exact le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 3)
      _ = 3 * (S + H) := (mul_add 3 S H).symm
      _ = 3 * normH d j α f := rfl
