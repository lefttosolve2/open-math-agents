import OMAStatements.S_mo_128672
import Mathlib

/-!
Keep the partial sums at every grid point: the state is updated by adding `y * exp (y / grid k)`.
Each term `y * exp (y / T)` is antitone in `T > 0` (strictly when `y ≠ 0`), so the sum `g T` is
antitone and continuous on `(0, ∞)`. A discrete crossing gives an adjacent bracket, the intermediate
value theorem gives a root there, and strict antitonicity gives uniqueness and the out-of-range claims.
-/

theorem OMA.solution : type_of% @OMA.S_mo_128672.main := by
  have hcross : ∀ (N : ℕ) (s : Fin (N + 2) → ℝ) (C : ℝ), s (Fin.last (N + 1)) ≤ C → C ≤ s 0 →
      ∃ j : Fin (N + 1), s j.succ ≤ C ∧ C ≤ s j.castSucc := by
    intro N
    induction N with
    | zero => intro s C h1 h2; exact ⟨0, h1, h2⟩
    | succ N ih =>
      intro s C h1 h2
      by_cases h : s (0 : Fin (N + 2)).succ ≤ C
      · exact ⟨0, h, h2⟩
      · obtain ⟨j, hj1, hj2⟩ := ih (fun i => s i.succ) C h1 (le_of_lt (not_le.mp h))
        exact ⟨j.succ, hj1, hj2⟩
  have hterm : ∀ (y S T : ℝ), 0 < S → S ≤ T → y * Real.exp (y / T) ≤ y * Real.exp (y / S) := by
    intro y S T hS hST
    rcases le_or_gt 0 y with hy | hy
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hy hS hST)) hy
    · have h1 : -y / T ≤ -y / S := div_le_div_of_nonneg_left (by linarith) hS hST
      have h2 : y / S ≤ y / T := by rw [neg_div, neg_div] at h1; linarith
      exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr h2) hy.le
  have hterm' : ∀ (y S T : ℝ), y ≠ 0 → 0 < S → S < T →
      y * Real.exp (y / T) < y * Real.exp (y / S) := by
    intro y S T hy hS hST
    rcases lt_or_gt_of_ne hy with hy | hy
    · have h1 : -y / T < -y / S := div_lt_div_of_pos_left (by linarith) hS hST
      have h2 : y / S < y / T := by rw [neg_div, neg_div] at h1; linarith
      exact mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr h2) hy
    · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (div_lt_div_of_pos_left hy hS hST)) hy
  intro m grid hpos hmono
  have hstate : ∀ (x : ℕ → ℝ) (n : ℕ) (k : Fin (m + 2)),
      OMA.S_mo_128672.streamState (fun _ : Fin (m + 2) => (0 : ℝ))
        (fun (s : Fin (m + 2) → ℝ) (y : ℝ) (k : Fin (m + 2)) => s k + y * Real.exp (y / grid k))
        x n k = ∑ i ∈ Finset.range n, x i * Real.exp (x i / grid k) := by
    intro x n k
    induction n with
    | zero => rw [Finset.sum_range_zero]; rfl
    | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl
  refine ⟨fun _ : Fin (m + 2) => (0 : ℝ),
    fun (s : Fin (m + 2) → ℝ) (y : ℝ) (k : Fin (m + 2)) => s k + y * Real.exp (y / grid k), ?_⟩
  intro x n C state
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ T, g T = ∑ i ∈ Finset.range n, x i * Real.exp (x i / T) :=
    ⟨_, fun _ => rfl⟩
  have hs : ∀ k, state k = g (grid k) := fun k => (hstate x n k).trans (hg _).symm
  have hanti : ∀ S T : ℝ, 0 < S → S ≤ T → g T ≤ g S := by
    intro S T hS hST
    rw [hg, hg]
    exact Finset.sum_le_sum fun i _ => hterm (x i) S T hS hST
  have hstrict : (∃ i < n, x i ≠ 0) → ∀ S T : ℝ, 0 < S → S < T → g T < g S := by
    rintro ⟨i, hi, hxi⟩ S T hS hST
    rw [hg, hg]
    exact Finset.sum_lt_sum (fun k _ => hterm (x k) S T hS hST.le)
      ⟨i, Finset.mem_range.mpr hi, hterm' (x i) S T hxi hS hST⟩
  have hcont : ∀ a b : ℝ, 0 < a → ContinuousOn g (Set.Icc a b) := by
    intro a b ha
    rw [show g = fun T => ∑ i ∈ Finset.range n, x i * Real.exp (x i / T) from funext hg]
    exact continuousOn_finsetSum _ fun i _ T hT => (continuousAt_const.mul
      (continuousAt_const.div₀ continuousAt_id (lt_of_lt_of_le ha hT.1).ne').rexp).continuousWithinAt
  refine ⟨fun k => hstate x n k, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj1, hj2⟩ := hcross m state C h1 h2
    have hab : grid j.castSucc < grid j.succ := hmono (Fin.castSucc_lt_succ_iff.mpr le_rfl)
    have ha : 0 < grid j.castSucc := hpos _
    have hC : C ∈ Set.Icc (g (grid j.succ)) (g (grid j.castSucc)) :=
      ⟨(hs j.succ).symm.trans_le hj1, hj2.trans_eq (hs j.castSucc)⟩
    obtain ⟨T, hT, hgT⟩ := intermediate_value_Icc' hab.le (hcont _ _ ha) hC
    refine ⟨j, hj1, hj2, T, hT, (hg T).symm.trans hgT, ?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith [hT.1, hT.2]
    · rintro ⟨i, hi, hxi⟩ T' hT' hT'C
      have hgT' : g T' = C := (hg T').trans hT'C
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hstrict ⟨i, hi, hxi⟩ T' T hT' h
        linarith
      · have := hstrict ⟨i, hi, hxi⟩ T T' (lt_of_lt_of_le ha hT.1) h
        linarith
  · intro hC T hT h
    have := hanti (grid 0) T (hpos 0) hT
    linarith [hg T, hs 0]
  · intro hC T hT0 hT h
    have := hanti T (grid (Fin.last (m + 1))) hT0 hT
    linarith [hg T, hs (Fin.last (m + 1))]
