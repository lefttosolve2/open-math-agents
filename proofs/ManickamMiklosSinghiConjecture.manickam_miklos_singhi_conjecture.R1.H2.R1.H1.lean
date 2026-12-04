import OMAReductions.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1

-- Step ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.R1.H2.R1
-- Credit: @ryanchard

open Finset ManickamMiklosSinghiConjecture

/-- Relabelling the coordinates does not change the count. -/
lemma OMA_mms_perm (n k : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    nonnegSubsetCount n k (x ∘ σ) = nonnegSubsetCount n k x := by
  unfold nonnegSubsetCount
  refine Finset.card_nbij' (fun S => S.map σ.toEmbedding) (fun S => S.map σ.symm.toEmbedding)
    ?_ ?_ ?_ ?_
  · intro S hS
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq] at hS ⊢
    refine ⟨by rw [card_map]; exact hS.1, ?_⟩
    rw [sum_map]; simpa using hS.2
  · intro S hS
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq] at hS ⊢
    refine ⟨by rw [card_map]; exact hS.1, ?_⟩
    rw [sum_map]; simpa using hS.2
  · intro S _
    simp [map_map]
  · intro S _
    simp [map_map]

/-- Positive rescaling does not change the count. -/
lemma OMA_mms_scale (n k : ℕ) (x : Fin n → ℝ) (c : ℝ) (hc : 0 < c) :
    nonnegSubsetCount n k (fun v => x v / c) = nonnegSubsetCount n k x := by
  unfold nonnegSubsetCount
  congr 1
  refine Finset.filter_congr fun S _ => ?_
  rw [← Finset.sum_div]
  exact div_nonneg_iff.trans ⟨fun h => h.elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hc)),
    fun h => Or.inl ⟨h, hc.le⟩⟩

theorem OMA.solution :
    OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1.H1 := by
  intro H n k hk hkn hn8 hdiv x hsum
  set c := ∑ v, |x v| with hc
  rcases (Finset.sum_nonneg (fun v _ => abs_nonneg (x v)) : 0 ≤ c).eq_or_lt with h0 | hpos
  · -- the zero vector: every k-subset counts
    have hx : ∀ v, x v = 0 := by
      intro v
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => abs_nonneg (x v))).1 h0.symm v
        (mem_univ v)
      exact abs_eq_zero.1 this
    have hall : nonnegSubsetCount n k x = n.choose k := by
      unfold nonnegSubsetCount
      rw [Finset.filter_true_of_mem (fun S _ => by simp [hx]), card_powersetCard, card_univ,
        Fintype.card_fin]
    rw [hall]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.choose_succ_succ]
    omega
  · -- sort, then normalise
    set σ := Tuple.sort x
    set y : Fin n → ℝ := fun v => (x ∘ σ) v / c with hy
    have hmono : Monotone y := fun a b hab =>
      div_le_div_of_nonneg_right (Tuple.monotone_sort x hab) hpos.le
    have hsumσ : ∑ v, (x ∘ σ) v = ∑ v, x v := Equiv.sum_comp σ x
    have habsσ : ∑ v, |(x ∘ σ) v| = ∑ v, |x v| := Equiv.sum_comp σ (fun v => |x v|)
    have hy0 : ∑ v, y v = 0 := by
      simp only [hy, ← Finset.sum_div, hsumσ, hsum, zero_div]
    have hy1 : ∑ v, |y v| = 1 := by
      simp only [hy, abs_div, ← Finset.sum_div, habsσ, ← hc]
      rw [abs_of_pos hpos]
      exact div_self hpos.ne'
    have := H n k hk hkn hn8 hdiv y hmono hy0 hy1
    rwa [hy, OMA_mms_scale n k (x ∘ σ) c hpos, OMA_mms_perm] at this
