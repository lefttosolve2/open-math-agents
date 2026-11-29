import OMAReductions.R_Erdos12_erdos_12_parts_iii_R1

-- Credit: @Oceanswave
/-! Dyadic-shell reciprocal summability criterion (`Erdos12.erdos_12.parts.iii.R1.H1`). -/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos12_erdos_12_parts_iii_R1.H1 := by
  intro A hsum
  let g : ℕ → ℝ := fun k => (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)).card : ℝ) / (2 ^ k : ℝ)
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k => by dsimp only [g]; positivity
  refine summable_of_sum_le (c := ∑' k, g k) (fun n => by positivity) (fun s => ?_)
  let K : ℕ := (s.image (fun x : A => Nat.log 2 x.1)).sup id + 1
  have hbound : ∑ x ∈ s, (1 / (x.1 : ℝ)) ≤ ∑ k ∈ Finset.range K, g k := by
    let sPos : Finset A := s.filter (fun x => 0 < x.1)
    have hsum_pos : ∑ x ∈ s, (1 / (x.1 : ℝ)) = ∑ x ∈ sPos, (1 / (x.1 : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun x : A => 0 < x.1)]
      have hzero : ∑ x ∈ s.filter (fun x : A => ¬ 0 < x.1), (1 / (x.1 : ℝ)) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hx0 : x.1 = 0 := by have := (Finset.mem_filter.mp hx).2; omega
          simp [hx0]
      linarith
    rw [hsum_pos]
    have hpart : sPos.image Subtype.val ⊆ (Finset.range K).biUnion
        (fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)) := by
      intro m hm
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hxs, hxpos⟩ := Finset.mem_filter.mp hx
      let k := Nat.log 2 x.1
      have hklt : k < K := by
        have hle : k ≤ (s.image (fun y : A => Nat.log 2 y.1)).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨x, hxs, rfl⟩)
        omega
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hklt, Finset.mem_filter.mpr ⟨?_, x.2⟩⟩
      exact Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hxpos.ne',
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.1⟩
    have hdisj : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)) := by
      intro k1 _ k2 _ hne
      refine Finset.disjoint_left.mpr fun m hm1 hm2 => ?_
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hm1).1
      have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hm2).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    calc ∑ x ∈ sPos, (1 / (x.1 : ℝ))
        = ∑ m ∈ sPos.image Subtype.val, (1 / (m : ℝ)) := by
          rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
      _ ≤ ∑ m ∈ (Finset.range K).biUnion (fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A)),
            (1 / (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ => by positivity
      _ = ∑ k ∈ Finset.range K,
            ∑ m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A), (1 / (m : ℝ)) :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ k ∈ Finset.range K, g k := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc ∑ m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A), (1 / (m : ℝ))
              ≤ ∑ _m ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ A), (1 / (2 ^ k : ℝ)) := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hmlo : (2 ^ k : ℝ) ≤ (m : ℝ) := by
                  exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
                exact one_div_le_one_div_of_le (by positivity) hmlo
            _ = g k := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  exact hbound.trans (hsum.sum_le_tsum (Finset.range K) (fun k _ => hg_nonneg k))
