import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1_H2_R1

namespace A8Kakeya

lemma cover_aux {E : Type*} [PseudoMetricSpace E] (F : Set E) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (h : ∀ (x : ℕ → E) (r : ℕ → ℝ), F ⊆ ⋃ j, Metric.ball (x j) (r j) → (∀ j, 0 < r j ∧ r j ≤ 1) →
      ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal (r j) ^ s)
    (x : ℕ → E) (r : ℕ → ℝ) (Z : Set E) (hZ : Z.Countable)
    (hF : F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j)) (hr : ∀ j, 0 ≤ r j ∧ r j ≤ 1) :
    ENNReal.ofReal (ε / 2) ≤ ∑' j, ENNReal.ofReal (r j) ^ s := by
  haveI : Nonempty E := ⟨x 0⟩
  obtain ⟨z, hz⟩ := Set.countable_iff_exists_subset_range.mp hZ
  set η : ℝ := min 1 (ε / 4) with hη
  have hη0 : 0 < η := lt_min one_pos (by linarith)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη4 : η ≤ ε / 4 := min_le_right _ _
  set a : ℕ → ℝ := fun j => η / 2 / 2 ^ j with ha
  have ha0 : ∀ j, 0 < a j := fun j => by simp only [ha]; positivity
  have ha1 : ∀ j, a j ≤ 1 := fun j => by
    simp only [ha]
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    rw [div_le_one (by positivity)]
    nlinarith
  set δ : ℕ → ℝ := fun j => a j ^ (1 / s) with hδ
  have hδ0 : ∀ j, 0 < δ j := fun j => Real.rpow_pos_of_pos (ha0 j) _
  have hδ1 : ∀ j, δ j ≤ 1 := fun j => Real.rpow_le_one (ha0 j).le (ha1 j) (by positivity)
  have hδs : ∀ j, ENNReal.ofReal (δ j) ^ s = ENNReal.ofReal (a j) := fun j => by
    rw [ENNReal.ofReal_rpow_of_nonneg (hδ0 j).le hs.le]
    congr 1
    simp only [hδ]
    rw [← Real.rpow_mul (ha0 j).le, one_div, inv_mul_cancel₀ hs.ne', Real.rpow_one]
  have hsum_a : ∑' j, ENNReal.ofReal (a j) = ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (ha0 j).le) (summable_geometric_two' η)]
    congr 1
    exact tsum_geometric_two' η
  set x' : ℕ → E := fun k => if k % 2 = 0 then x (k / 2) else z (k / 2) with hx'
  set r' : ℕ → ℝ := fun k => if k % 2 = 0 then max (r (k / 2)) (δ (k / 2)) else δ (k / 2) with hr'
  have e0 : ∀ j, (2 * j) % 2 = 0 ∧ (2 * j) / 2 = j := fun j => ⟨by omega, by omega⟩
  have e1 : ∀ j, ¬ (2 * j + 1) % 2 = 0 ∧ (2 * j + 1) / 2 = j := fun j => ⟨by omega, by omega⟩
  have hx0 : ∀ j, x' (2 * j) = x j := fun j => by simp only [hx', (e0 j).1, (e0 j).2, if_true]
  have hx1 : ∀ j, x' (2 * j + 1) = z j := fun j => by simp only [hx', (e1 j).1, (e1 j).2, if_false]
  have hr0 : ∀ j, r' (2 * j) = max (r j) (δ j) := fun j => by
    simp only [hr', (e0 j).1, (e0 j).2, if_true]
  have hr1 : ∀ j, r' (2 * j + 1) = δ j := fun j => by simp only [hr', (e1 j).1, (e1 j).2, if_false]
  have hcov : F ⊆ ⋃ k, Metric.ball (x' k) (r' k) := by
    intro y hy
    rcases hF hy with hyZ | hyB
    · obtain ⟨j, rfl⟩ := hz hyZ
      refine Set.mem_iUnion.mpr ⟨2 * j + 1, ?_⟩
      rw [hx1, hr1]
      exact Metric.mem_ball_self (hδ0 j)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyB
      refine Set.mem_iUnion.mpr ⟨2 * j, ?_⟩
      rw [hx0, hr0]
      exact Metric.ball_subset_ball (le_max_left _ _) hj
  have hpos : ∀ k, 0 < r' k ∧ r' k ≤ 1 := by
    intro k
    simp only [hr']
    split_ifs
    · exact ⟨lt_of_lt_of_le (hδ0 _) (le_max_right _ _), max_le (hr _).2 (hδ1 _)⟩
    · exact ⟨hδ0 _, hδ1 _⟩
  have hmain := h x' r' hcov hpos
  rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable] at hmain
  have heven : ∑' k, ENNReal.ofReal (r' (2 * k)) ^ s ≤
      ∑' j, ENNReal.ofReal (r j) ^ s + ENNReal.ofReal η := by
    rw [← hsum_a, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [hr0, ← hδs, ENNReal.ofReal_max]
    rcases le_total (ENNReal.ofReal (r j)) (ENNReal.ofReal (δ j)) with hle | hle
    · rw [max_eq_right hle]; exact le_add_self
    · rw [max_eq_left hle]; exact le_self_add
  have hodd : ∑' k, ENNReal.ofReal (r' (2 * k + 1)) ^ s = ENNReal.ofReal η := by
    rw [← hsum_a]
    congr 1
    funext j
    rw [hr1, hδs]
  rw [hodd] at hmain
  have htot : ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal (r j) ^ s + ENNReal.ofReal (ε / 2) := by
    calc ENNReal.ofReal ε ≤ _ := hmain
      _ ≤ ∑' j, ENNReal.ofReal (r j) ^ s + ENNReal.ofReal η + ENNReal.ofReal η := add_le_add heven le_rfl
      _ = ∑' j, ENNReal.ofReal (r j) ^ s + ENNReal.ofReal (η + η) := by
          rw [add_assoc, ENNReal.ofReal_add hη0.le hη0.le]
      _ ≤ _ := add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
  by_contra hlt
  push_neg at hlt
  have : ENNReal.ofReal ε < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
    lt_of_le_of_lt htot (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hlt)
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves] at this
  exact lt_irrefl _ this

end A8Kakeya

theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1.H1 := by
  intro h2 n hn F hF s hs hsn
  obtain ⟨ε, hε, hc⟩ := h2 hn F hF s hs hsn
  exact ⟨ENNReal.ofReal (ε / 2), ENNReal.ofReal_pos.mpr (by linarith),
    fun x r Z hZ hFZ hr => A8Kakeya.cover_aux F hs hε hc x r Z hZ hFZ hr⟩
