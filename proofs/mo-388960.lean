import OMAStatements.S_mo_388960

open OMA.S_mo_388960

/-- sign vector -/
noncomputable def sg (s : Fin 3 → Bool) : Fin 3 → ℝ := fun j => if s j then 1 else -1

lemma key (m : ℕ) (hm : m < 4) (v : Fin m → (Fin 3 → ℝ)) (hv : ∀ i, v i ≠ 0) :
    IsExtremal v := by
  classical
  -- bad sign vectors
  let bad : Fin m → Finset (Fin 3 → Bool) := fun i =>
    {fun j => decide (0 < v i j), fun j => decide (v i j < 0)}
  have hcard : (Finset.univ.biUnion bad).card < (Finset.univ : Finset (Fin 3 → Bool)).card := by
    calc (Finset.univ.biUnion bad).card ≤ ∑ i, (bad i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, 2 := Finset.sum_le_sum (fun i _ => Finset.card_le_two)
      _ = 2 * m := by simp [mul_comm]
      _ < (Finset.univ : Finset (Fin 3 → Bool)).card := by
        simp; omega
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists, bad,
    Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  have hsg : ∀ j, |sg s j| = 1 := by
    intro j; unfold sg; split_ifs <;> simp
  refine ⟨sg s, ?_, ?_⟩
  · apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j; rw [Real.norm_eq_abs, hsg]
    · have : ‖sg s 0‖ ≤ ‖sg s‖ := norm_le_pi_norm (sg s) 0
      rw [Real.norm_eq_abs, hsg] at this; exact this
  · intro i t hle
    by_contra hne
    have hlt : ‖sg s + t • v i‖ < 1 := lt_of_le_of_ne hle hne
    rw [pi_norm_lt_iff (by norm_num)] at hlt
    have hj : ∀ j, |sg s j + t * v i j| < 1 := by
      intro j; have := hlt j; simpa using this
    have ht : t ≠ 0 := by
      rintro rfl
      have := hj 0
      simp [hsg] at this
    have hcase : ∀ j, (s j = false → 0 < t * v i j) ∧ (s j = true → t * v i j < 0) := by
      intro j
      have h := hj j
      unfold sg at h
      rw [abs_lt] at h
      constructor
      · intro hsj; rw [hsj] at h; simp at h; linarith [h.1]
      · intro hsj; rw [hsj] at h; simp at h; linarith [h.2]
    have hi := hs i
    rcases lt_or_gt_of_ne ht with htn | htp
    · apply hi.1
      funext j
      obtain ⟨h1, h2⟩ := hcase j
      cases hsj : s j
      · have := h1 hsj
        have : 0 > v i j := by nlinarith
        simp [this.not_gt, not_lt.mpr this.le]
      · have := h2 hsj
        have : 0 < v i j := by nlinarith
        simp [this]
    · apply hi.2
      funext j
      obtain ⟨h1, h2⟩ := hcase j
      cases hsj : s j
      · have := h1 hsj
        have : 0 < v i j := by nlinarith
        simp [this.not_gt, not_lt.mpr this.le]
      · have := h2 hsj
        have : v i j < 0 := by nlinarith
        simp [this]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388960.main) := by
  intro hmain
  obtain ⟨b, hb⟩ := hmain (Fin 3 → ℝ)
  apply hb
  have h3 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  exact key _ (by omega) b (fun i => b.ne_zero i)
