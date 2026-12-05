import OMAStatements.S_mo_128672
import Mathlib

theorem OMA.mo128672_term_le (y T1 T2 : ℝ) (h1 : 0 < T1) (h12 : T1 ≤ T2) :
    y * Real.exp (y / T2) ≤ y * Real.exp (y / T1) := by
  have h2 : 0 < T2 := lt_of_lt_of_le h1 h12
  rcases le_or_gt 0 y with hy | hy
  · apply mul_le_mul_of_nonneg_left _ hy
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ h2 h1]
    nlinarith
  · apply mul_le_mul_of_nonpos_left _ hy.le
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ h1 h2]
    nlinarith

theorem OMA.mo128672_term_lt (y T1 T2 : ℝ) (h1 : 0 < T1) (h12 : T1 < T2) (hy : y ≠ 0) :
    y * Real.exp (y / T2) < y * Real.exp (y / T1) := by
  have h2 : 0 < T2 := lt_trans h1 h12
  rcases lt_or_gt_of_ne hy with hy | hy
  · apply mul_lt_mul_of_neg_left _ hy
    apply Real.exp_lt_exp.mpr
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith
  · apply mul_lt_mul_of_pos_left _ hy
    apply Real.exp_lt_exp.mpr
    rw [div_lt_div_iff₀ h2 h1]
    nlinarith

theorem OMA.mo128672_sum_le (x : ℕ → ℝ) (n : ℕ) (T1 T2 : ℝ) (h1 : 0 < T1) (h12 : T1 ≤ T2) :
    ∑ i ∈ Finset.range n, x i * Real.exp (x i / T2) ≤
      ∑ i ∈ Finset.range n, x i * Real.exp (x i / T1) :=
  Finset.sum_le_sum fun i _ => OMA.mo128672_term_le (x i) T1 T2 h1 h12

theorem OMA.mo128672_sum_lt (x : ℕ → ℝ) (n : ℕ) (T1 T2 : ℝ) (h1 : 0 < T1) (h12 : T1 < T2)
    (hx : ∃ i < n, x i ≠ 0) :
    ∑ i ∈ Finset.range n, x i * Real.exp (x i / T2) <
      ∑ i ∈ Finset.range n, x i * Real.exp (x i / T1) := by
  obtain ⟨i, hi, hxi⟩ := hx
  exact Finset.sum_lt_sum (fun i _ => OMA.mo128672_term_le (x i) T1 T2 h1 h12.le)
    ⟨i, Finset.mem_range.mpr hi, OMA.mo128672_term_lt (x i) T1 T2 h1 h12 hxi⟩

theorem OMA.mo128672_bracket (m : ℕ) (f : Fin (m + 2) → ℝ) (C : ℝ) (h0 : C ≤ f 0)
    (hl : f (Fin.last (m + 1)) ≤ C) :
    ∃ j : Fin (m + 1), f j.succ ≤ C ∧ C ≤ f j.castSucc := by
  by_contra hne
  push_neg at hne
  have key : ∀ k : Fin (m + 2), C ≤ f k := by
    intro k
    induction k using Fin.induction with
    | zero => exact h0
    | succ j ih =>
      by_contra hlt
      push_neg at hlt
      exact absurd ih (not_le.mpr (hne j hlt.le))
  have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
  have h1 := hne (Fin.last m) (by rw [hlast]; exact hl)
  have h2 := key (Fin.last m).castSucc
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_128672.main := by
  intro m grid hpos hmono
  refine ⟨fun _ => 0, fun s y => fun k => s k + y * Real.exp (y / grid k), ?_⟩
  intro x
  have hstate : ∀ n k, OMA.S_mo_128672.streamState (fun _ => (0 : ℝ))
      (fun (s : Fin (m + 2) → ℝ) (y : ℝ) => fun k => s k + y * Real.exp (y / grid k)) x n k =
      ∑ i ∈ Finset.range n, x i * Real.exp (x i / grid k) := by
    intro n
    induction n with
    | zero => intro k; simp [OMA.S_mo_128672.streamState]
    | succ n ih =>
      intro k
      simp only [OMA.S_mo_128672.streamState]
      rw [ih k, Finset.sum_range_succ]
  intro n C
  intro state
  have hs : ∀ k, state k = ∑ i ∈ Finset.range n, x i * Real.exp (x i / grid k) := hstate n
  refine ⟨hs, ?_, ?_, ?_⟩
  · rintro ⟨hl, h0⟩
    obtain ⟨j, hj1, hj2⟩ := OMA.mo128672_bracket m state C h0 hl
    refine ⟨j, hj1, hj2, ?_⟩
    have hab : grid j.castSucc ≤ grid j.succ := (hmono Fin.castSucc_lt_succ).le
    have hcont : ContinuousOn (fun T : ℝ => ∑ i ∈ Finset.range n, x i * Real.exp (x i / T))
        (Set.Icc (grid j.castSucc) (grid j.succ)) := by
      apply continuousOn_finsetSum
      intro i _
      apply ContinuousOn.mul continuousOn_const
      apply Real.continuous_exp.comp_continuousOn
      apply ContinuousOn.div continuousOn_const continuousOn_id
      intro T hT
      exact (lt_of_lt_of_le (hpos _) hT.1).ne'
    have hC : C ∈ Set.Icc
        ((fun T : ℝ => ∑ i ∈ Finset.range n, x i * Real.exp (x i / T)) (grid j.succ))
        ((fun T : ℝ => ∑ i ∈ Finset.range n, x i * Real.exp (x i / T)) (grid j.castSucc)) := by
      constructor
      · show ∑ i ∈ Finset.range n, x i * Real.exp (x i / grid j.succ) ≤ C
        rw [← hs]; exact hj1
      · show C ≤ ∑ i ∈ Finset.range n, x i * Real.exp (x i / grid j.castSucc)
        rw [← hs]; exact hj2
    obtain ⟨T, hT, hFT⟩ := intermediate_value_Icc' hab hcont hC
    have hFT' : ∑ i ∈ Finset.range n, x i * Real.exp (x i / T) = C := hFT
    have hTpos : 0 < T := lt_of_lt_of_le (hpos _) hT.1
    refine ⟨T, hT, hFT', ?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith [hT.1, hT.2]
    · intro hx T' hT' hFT''
      rcases lt_trichotomy T' T with h | h | h
      · have := OMA.mo128672_sum_lt x n T' T hT' h hx
        linarith
      · exact h
      · have := OMA.mo128672_sum_lt x n T T' hTpos h hx
        linarith
  · intro h T hT hF
    have h1 := OMA.mo128672_sum_le x n (grid 0) T (hpos 0) hT
    rw [hs 0] at h
    linarith
  · intro h T hT hTle hF
    have h1 := OMA.mo128672_sum_le x n T (grid (Fin.last (m + 1))) hT hTle
    rw [hs] at h
    linarith
