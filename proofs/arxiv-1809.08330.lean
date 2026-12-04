import OMAStatements.S_arxiv_1809_08330

open OMA.S_arxiv_1809_08330

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08330.main := by
  classical
  intro n p hp α hα i
  dsimp only
  let p' : Fin n → ℝ := Function.update p i 0
  let r : ℕ := rejectionCount p α
  let rZero : ℕ := rejectionCount p' α
  have hα_pos : 0 < α := hα.1
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hthresh_nn : ∀ k : ℕ, 0 ≤ threshold n α k := fun k => by
    unfold threshold
    positivity
  have hthresh_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → threshold n α k₁ ≤ threshold n α k₂ := by
    intro k₁ k₂ hle
    unfold threshold
    have hle' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hle
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle' hα_pos.le) hn_r.le
  have hbelow_sub : ∀ t : ℝ, 0 ≤ t → below p t ⊆ below p' t := by
    intro t ht j hj
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases hji : j = i
    · subst hji
      simp [p', ht]
    · simpa [p', hji] using hj
  have helig_sub : eligible p α ⊆ eligible p' α := by
    intro k hk
    simp only [eligible, Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, hk.2.trans (Finset.card_le_card (hbelow_sub _ (hthresh_nn k)))⟩
  have hr_mem : r ∈ eligible p α := Finset.max'_mem (eligible p α) ⟨0, by simp [eligible]⟩
  have hrZ_mem : rZero ∈ eligible p' α := Finset.max'_mem (eligible p' α) ⟨0, by simp [eligible]⟩
  have hr_le : r ≤ rZero := Finset.le_max' (eligible p' α) r (helig_sub hr_mem)
  have hbelow_eq : ∀ t : ℝ, p i ≤ t → below p' t = below p t := by
    intro t ht
    ext j
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hji : j = i
    · subst hji
      have h0 : 0 ≤ t := le_trans (hp j).1 ht
      simp [p', h0, ht]
    · simp [p', hji]
  have hpi_imp_eq : p i ≤ threshold n α rZero → rZero = r := by
    intro hpi
    have hrZ_elig : rZero ∈ eligible p α := by
      simp only [eligible, Finset.mem_filter] at hrZ_mem ⊢
      refine ⟨hrZ_mem.1, ?_⟩
      rw [hbelow_eq _ hpi] at hrZ_mem
      exact hrZ_mem.2
    have hle2 : rZero ≤ r := Finset.le_max' (eligible p α) rZero hrZ_elig
    omega
  have heq_imp_pi : rZero = r → p i ≤ threshold n α rZero := by
    intro heq
    rw [heq]
    by_contra hlt
    push_neg at hlt
    have hr_le_n : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
    have hr_card : r ≤ (below p (threshold n α r)).card := (Finset.mem_filter.mp hr_mem).2
    have hr_lt_n : r < n := by
      by_contra hge
      have hrn : r = n := by omega
      have hcard_univ : (below p (threshold n α r)).card = Fintype.card (Fin n) := by
        have hle_u : (below p (threshold n α r)).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hle_u ⊢
        omega
      have huniv : below p (threshold n α r) = Finset.univ := Finset.eq_univ_of_card _ hcard_univ
      have hi_mem : i ∈ below p (threshold n α r) := by rw [huniv]; exact Finset.mem_univ i
      have hi_le : p i ≤ threshold n α r := (Finset.mem_filter.mp hi_mem).2
      linarith
    have hi_not : i ∉ below p (threshold n α r) := by
      simp only [below, Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    have hsub_ins : insert i (below p (threshold n α r)) ⊆ below p' (threshold n α (r + 1)) := by
      intro j hj
      simp only [Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, p', Function.update_self]
        exact hthresh_nn (r + 1)
      · have hle_t : threshold n α r ≤ threshold n α (r + 1) := hthresh_mono (Nat.le_succ r)
        have hj' : j ∈ below p' (threshold n α r) := hbelow_sub _ (hthresh_nn r) hj
        simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
        exact hj'.trans hle_t
    have hcard_r1 : r + 1 ≤ (below p' (threshold n α (r + 1))).card := by
      calc r + 1 ≤ (below p (threshold n α r)).card + 1 := Nat.add_le_add_right hr_card 1
        _ = (insert i (below p (threshold n α r))).card := (Finset.card_insert_of_notMem hi_not).symm
        _ ≤ (below p' (threshold n α (r + 1))).card := Finset.card_le_card hsub_ins
    have hr1_elig : r + 1 ∈ eligible p' α :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcard_r1⟩
    have hr1_le : r + 1 ≤ rZero := Finset.le_max' (eligible p' α) (r + 1) hr1_elig
    omega
  constructor
  · constructor
    · intro hpi
      exact hpi.trans (hthresh_mono hr_le)
    · intro hpi
      change p i ≤ threshold n α r
      rw [← hpi_imp_eq hpi]
      exact hpi
  · exact ⟨hpi_imp_eq, heq_imp_pi⟩
