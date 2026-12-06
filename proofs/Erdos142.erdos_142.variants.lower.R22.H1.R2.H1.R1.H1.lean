import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R2_H1_R1

/-! Group reciprocal weights into dyadic shells and estimate the shells by the tail of a convergent series. -/

-- Credit: @agentcarlosian

open Erdos142 Filter Real

private lemma card_le_extremal {k N : ℕ} {S : Finset ℕ} (hk : 3 ≤ k)
    (hS : S ⊆ Finset.Icc 1 N)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    simpa using Finset.card_le_card hU
  refine ⟨S, hS, ?_, rfl⟩
  rintro U hU ⟨a, d, hcard, he⟩
  have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ U := by
    rw [he]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsingle : U = {a} := by
      apply Set.Subset.antisymm
      · rw [he]
        rintro _ ⟨i, _, rfl⟩
        simp
      · exact Set.singleton_subset_iff.mpr (by simpa using hmem 0 (by omega))
    simpa [hsingle] using hcard.symm.le
  · exact (hno ⟨a, d, hd, fun i hi => hU (hmem i hi)⟩).elim

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R2_H1_R1.H1 := by
  intro k hk b hs hb ε hε
  have hn (j : ℕ) : 0 ≤ b j := by
    have h := (show (0 : ℝ) ≤ r k (2 ^ (j + 1)) by positivity).trans (hb j)
    exact nonneg_of_mul_nonneg_right h (by positivity : 0 < (2 : ℝ) ^ j)
  have hlim := hs.hasSum.tendsto_sum_nat
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).1
    ((∑' j, b j) - ε) (by linarith))
  refine ⟨2 ^ J, ?_⟩
  intro T hT hno
  let I := T.image (Nat.log 2)
  have hdis : Disjoint (Finset.range J) I := by
    rw [Finset.disjoint_left]
    intro j hj hI
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hI
    exact (Finset.mem_range.mp hj).not_ge (Nat.le_log_of_pow_le (by decide) (hT m hm).le)
  have htotal := hs.sum_le_tsum (Finset.range J ∪ I) (fun j _ => hn j)
  rw [Finset.sum_union hdis] at htotal
  have htail : ∑ j ∈ I, b j ≤ ε := by linarith [hJ J le_rfl]
  refine le_trans ?_ htail
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := I) (g := Nat.log 2) (fun m hm => Finset.mem_image_of_mem _ hm)
    (fun m : ℕ => (m : ℝ)⁻¹)]
  apply Finset.sum_le_sum
  intro j _
  let S := T.filter (fun m => Nat.log 2 m = j)
  have hpos (m : ℕ) (hm : m ∈ S) : 0 < m :=
    (Nat.zero_le _).trans_lt (hT m (Finset.mem_filter.mp hm).1)
  have hlo (m : ℕ) (hm : m ∈ S) : 2 ^ j ≤ m := by
    rw [← (Finset.mem_filter.mp hm).2]
    exact Nat.pow_log_le_self 2 (hpos m hm).ne'
  have hS : S ⊆ Finset.Icc 1 (2 ^ (j + 1)) := by
    intro m hm
    refine Finset.mem_Icc.mpr ⟨hpos m hm, ?_⟩
    rw [← (Finset.mem_filter.mp hm).2]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  have hcard : S.card ≤ r k (2 ^ (j + 1)) := by
    apply card_le_extremal hk hS
    rintro ⟨a, d, hd, hi⟩
    exact hno ⟨a, d, hd, fun i hik => (Finset.mem_filter.mp (hi i hik)).1⟩
  calc
    ∑ m ∈ S, (m : ℝ)⁻¹ ≤ ∑ _m ∈ S, ((2 : ℝ) ^ j)⁻¹ := by
      apply Finset.sum_le_sum
      intro m hm
      exact inv_anti₀ (by positivity) (by exact_mod_cast hlo m hm)
    _ = (S.card : ℝ) / (2 : ℝ) ^ j := by simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ b j := by
      apply (div_le_iff₀ (by positivity)).mpr
      rw [mul_comm]
      exact (show (S.card : ℝ) ≤ r k (2 ^ (j + 1)) by exact_mod_cast hcard).trans (hb j)
