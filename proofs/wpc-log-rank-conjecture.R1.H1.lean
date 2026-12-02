import OMAReductions.R_wpc_log_rank_conjecture_R1

-- Step wpc-log-rank-conjecture.R1.H1: hypothesis H1 of reduction wpc-log-rank-conjecture.R1
-- Credit: @ryanchard

namespace OMA.WPCLogRankR1H1

open OMA.S_wpc_log_rank_conjecture

/-- Pull a protocol back along maps of the input sets. -/
def comap {X Y X' Y' : Type} (a : X' → X) (b : Y' → Y) : Protocol X Y → Protocol X' Y'
  | .leaf c => .leaf c
  | .alice g p q => .alice (g ∘ a) (comap a b p) (comap a b q)
  | .bob g p q => .bob (g ∘ b) (comap a b p) (comap a b q)

theorem comap_depth {X Y X' Y' : Type} (a : X' → X) (b : Y' → Y) (P : Protocol X Y) :
    (comap a b P).depth = P.depth := by
  induction P with
  | leaf c => rfl
  | alice g p q ihp ihq => simp [comap, Protocol.depth, ihp, ihq]
  | bob g p q ihp ihq => simp [comap, Protocol.depth, ihp, ihq]

theorem comap_eval {X Y X' Y' : Type} (a : X' → X) (b : Y' → Y) (P : Protocol X Y)
    (x : X') (y : Y') : (comap a b P).eval x y = P.eval (a x) (b y) := by
  induction P with
  | leaf c => rfl
  | alice g p q ihp ihq => simp [comap, Protocol.eval, ihp, ihq]
  | bob g p q ihp ihq => simp [comap, Protocol.eval, ihp, ihq]

theorem cc_equiv {X Y X' Y' : Type} (eX : X' ≃ X) (eY : Y' ≃ Y) (f : X → Y → Bool) :
    commComplexity (fun x y => f (eX x) (eY y)) = commComplexity f := by
  unfold commComplexity
  congr 1
  ext d
  constructor
  · rintro ⟨P, hd, hP⟩
    refine ⟨comap eX.symm eY.symm P, by rw [comap_depth, hd], fun x y => ?_⟩
    rw [comap_eval, hP]
    simp
  · rintro ⟨P, hd, hP⟩
    exact ⟨comap eX eY P, by rw [comap_depth, hd], fun x y => by rw [comap_eval, hP]⟩

theorem rank_equiv {X Y X' Y' : Type} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (eX : X' ≃ X) (eY : Y' ≃ Y) (f : X → Y → Bool) :
    (commMatrix (fun x y => f (eX x) (eY y))).rank = (commMatrix f).rank := by
  have : commMatrix (fun x y => f (eX x) (eY y)) = (commMatrix f).submatrix eX eY := rfl
  rw [this, Matrix.rank_submatrix]

theorem rect {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y → Bool)
    (hr : (commMatrix f).rank ≤ 1) (x0 : X) (y0 : Y) (h0 : f x0 y0 = true) :
    ∀ x y, commMatrix f x y = commMatrix f x y0 * commMatrix f x0 y := by
  set M := commMatrix f with hM
  unfold Matrix.rank at hr
  obtain ⟨v, hv⟩ := (finrank_le_one_iff).mp hr
  have hcol : ∀ y, ∃ c : ℝ, ∀ x, M x y = c * (v : X → ℝ) x := by
    intro y
    obtain ⟨c, hc⟩ := hv ⟨M.mulVec (Pi.single y 1), ⟨Pi.single y 1, rfl⟩⟩
    refine ⟨c, fun x => ?_⟩
    have := congrArg (fun w : LinearMap.range M.mulVecLin => (w : X → ℝ) x) hc
    simp at this
    rw [← this]
  have hx0 : M x0 y0 = 1 := by simp [hM, commMatrix, h0]
  intro x y
  obtain ⟨c0, hc0⟩ := hcol y0
  obtain ⟨c, hc⟩ := hcol y
  have h1 := hc0 x0
  rw [hc0 x, hc x0, hc x]
  rw [hx0] at h1
  linear_combination (c * (v : X → ℝ) x) * h1

theorem cc_le_two {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y → Bool)
    (hr : (commMatrix f).rank ≤ 1) : commComplexity f ≤ 2 := by
  by_cases h : ∃ x0 y0, f x0 y0 = true
  · obtain ⟨x0, y0, h0⟩ := h
    have key : ∀ x y, f x y = (f x y0 && f x0 y) := by
      intro x y
      have hr' := rect f hr x0 y0 h0 x y
      simp only [commMatrix] at hr'
      cases hb1 : f x y <;> cases hb2 : f x y0 <;> cases hb3 : f x0 y <;>
        simp [hb1, hb2, hb3] at hr' ⊢
    refine Nat.sInf_le ⟨.alice (fun x => f x y0) (.leaf false)
      (.bob (fun y => f x0 y) (.leaf false) (.leaf true)), rfl, ?_⟩
    intro x y
    rw [key x y]
    simp only [Protocol.eval]
    clear key
    split_ifs <;> simp_all
  · push Not at h
    refine le_trans (Nat.sInf_le ⟨.leaf false, rfl, fun x y => ?_⟩) (by simp [Protocol.depth])
    simp [Protocol.eval, h x y]

end OMA.WPCLogRankR1H1

open OMA.S_wpc_log_rank_conjecture in
theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R1.H1 := by
  rintro ⟨k, C, hC, h⟩
  refine ⟨k, max (C : ℝ) 2, ?_⟩
  intro X Y _ _ _ _ f
  have hnn : 0 ≤ Real.logb 2 ((commMatrix f).rank : ℝ) ^ k := by
    apply pow_nonneg
    rcases Nat.eq_zero_or_pos (commMatrix f).rank with h0 | h0
    · simp [h0]
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h0)
  have hmax : (C : ℝ) ≤ max (C : ℝ) 2 := le_max_left _ _
  have h2 : (2 : ℝ) ≤ max (C : ℝ) 2 := le_max_right _ _
  by_cases hr : 2 ≤ (commMatrix f).rank
  · have hcc := OMA.WPCLogRankR1H1.cc_equiv (Fintype.equivFin X).symm (Fintype.equivFin Y).symm f
    have hrk := OMA.WPCLogRankR1H1.rank_equiv (Fintype.equivFin X).symm (Fintype.equivFin Y).symm f
    have := h _ _ (fun i j => f ((Fintype.equivFin X).symm i) ((Fintype.equivFin Y).symm j))
      (hrk ▸ hr)
    rw [hcc, hrk] at this
    nlinarith [mul_le_mul_of_nonneg_right hmax hnn]
  · have h3 := OMA.WPCLogRankR1H1.cc_le_two f (by omega)
    have h4 : (commComplexity f : ℝ) ≤ 2 := by exact_mod_cast h3
    nlinarith [mul_nonneg (le_trans zero_le_two h2) hnn]
