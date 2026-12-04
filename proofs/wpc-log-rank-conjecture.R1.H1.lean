import OMAReductions.R_wpc_log_rank_conjecture_R1

-- Step wpc-log-rank-conjecture.R1.H1: hypothesis H1 of reduction wpc-log-rank-conjecture.R1
-- Credit: @ProprietorIvan
-- H1 := (∃ (k C : ℕ), 1 ≤ C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),     2 ≤ (commMatrix f).rank →     (commComplexity f : ℝ) ≤ (C : ℝ) * Real.logb 2 (commMatrix f).rank ^ k) →   (∃ (k : ℕ) (C : ℝ), ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]     (f : X → Y → Bool),     (commComplexity f : ℝ) ≤ C * Real.logb 2 (commMatrix f).rank ^ k + C)

open OMA.S_wpc_log_rank_conjecture

theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R1.H1 := by
  rintro ⟨k, C, hC, h⟩
  have relabel : ∀ {A B A' B' : Type} (a : A → A') (b : B → B') (P : Protocol A' B'),
      ∃ Q : Protocol A B, Q.depth = P.depth ∧ ∀ x y, Q.eval x y = P.eval (a x) (b y) := by
    intro A B A' B' a b P
    induction P with
    | leaf v => exact ⟨Protocol.leaf v, rfl, fun _ _ => rfl⟩
    | alice t p q ihp ihq =>
      obtain ⟨p', hp1, hp2⟩ := ihp
      obtain ⟨q', hq1, hq2⟩ := ihq
      refine ⟨Protocol.alice (fun x => t (a x)) p' q', ?_, ?_⟩
      · simp [Protocol.depth, hp1, hq1]
      · intro x y
        simp [Protocol.eval, hp2, hq2]
    | bob t p q ihp ihq =>
      obtain ⟨p', hp1, hp2⟩ := ihp
      obtain ⟨q', hq1, hq2⟩ := ihq
      refine ⟨Protocol.bob (fun y => t (b y)) p' q', ?_, ?_⟩
      · simp [Protocol.depth, hp1, hq1]
      · intro x y
        simp [Protocol.eval, hp2, hq2]
  refine ⟨k, (C : ℝ) + 2, ?_⟩
  intro X Y _ _ _ _ f
  have hL : 0 ≤ Real.logb 2 ((commMatrix f).rank : ℝ) := by
    rcases Nat.eq_zero_or_pos (commMatrix f).rank with h0 | hpos
    · rw [h0]
      simp
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)
  have hLk : 0 ≤ Real.logb 2 ((commMatrix f).rank : ℝ) ^ k := pow_nonneg hL k
  have hCnn : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hCL : 0 ≤ (C : ℝ) * Real.logb 2 ((commMatrix f).rank : ℝ) ^ k := mul_nonneg hCnn hLk
  by_cases hr : 2 ≤ (commMatrix f).rank
  · let eX := Fintype.equivFin X
    let eY := Fintype.equivFin Y
    let g : Fin (Fintype.card X) → Fin (Fintype.card Y) → Bool :=
      fun i j => f (eX.symm i) (eY.symm j)
    have hrank : (commMatrix g).rank = (commMatrix f).rank :=
      Matrix.rank_submatrix (commMatrix f) eX.symm eY.symm
    have hcc : commComplexity f = commComplexity g := by
      unfold commComplexity
      congr 1
      ext d
      constructor
      · rintro ⟨P, hd, hP⟩
        obtain ⟨Q, hQ1, hQ2⟩ := relabel (fun i => eX.symm i) (fun j => eY.symm j) P
        exact ⟨Q, hQ1.trans hd, fun i j => (hQ2 i j).trans (hP _ _)⟩
      · rintro ⟨P, hd, hP⟩
        obtain ⟨Q, hQ1, hQ2⟩ := relabel (fun x => eX x) (fun y => eY y) P
        refine ⟨Q, hQ1.trans hd, fun x y => ?_⟩
        rw [hQ2, hP]
        show f (eX.symm (eX x)) (eY.symm (eY y)) = f x y
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hg := h _ _ g (by rw [hrank]; exact hr)
    rw [hrank, ← hcc] at hg
    linarith
  · have hr1 : (commMatrix f).rank ≤ 1 := by omega
    have minor : ∀ x x' y y', f x y' = true → f x' y = true → f x y = true := by
      intro x x' y y' h1 h2
      by_contra hxy
      have hxy' : f x y = false := by simpa using hxy
      have hdet : ((commMatrix f).submatrix ![x, x'] ![y, y']).det ≠ 0 := by
        rw [Matrix.det_fin_two]
        simp [commMatrix, hxy', h1, h2]
      have hrk := Matrix.rank_of_det_ne_zero hdet
      have hle := Matrix.rank_submatrix_le (commMatrix f) ![x, x'] ![y, y']
      rw [hrk] at hle
      simp at hle
      omega
    have hmem : (2 : ℕ) ∈ {d | ∃ P : Protocol X Y, P.depth = d ∧ ∀ x y, P.eval x y = f x y} := by
      classical
      refine ⟨Protocol.alice (fun x => decide (∃ y', f x y' = true)) (Protocol.leaf false)
        (Protocol.bob (fun y => decide (∃ x', f x' y = true)) (Protocol.leaf false)
          (Protocol.leaf true)), by simp [Protocol.depth], ?_⟩
      intro x y
      by_cases ha : ∃ y', f x y' = true
      · by_cases hb : ∃ x', f x' y = true
        · obtain ⟨y', hy'⟩ := ha
          obtain ⟨x', hx'⟩ := hb
          have hxy := minor x x' y y' hy' hx'
          have ha' : ∃ y', f x y' = true := ⟨y', hy'⟩
          have hb' : ∃ x', f x' y = true := ⟨x', hx'⟩
          simp [Protocol.eval, ha', hb', hxy]
        · have hxy : f x y = false := by
            by_contra hc
            exact hb ⟨x, by simpa using hc⟩
          simp [Protocol.eval, ha, hb, hxy]
      · have hxy : f x y = false := by
          by_contra hc
          exact ha ⟨y, by simpa using hc⟩
        simp [Protocol.eval, ha, hxy]
    have h2 : commComplexity f ≤ 2 := Nat.sInf_le hmem
    have h2' : (commComplexity f : ℝ) ≤ 2 := by exact_mod_cast h2
    linarith

