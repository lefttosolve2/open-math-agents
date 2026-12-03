import OMAStatements.S_mo_243480

namespace OMA.P_mo_243480
open OMA.S_mo_243480

private lemma endpt_ge_one {η : ℝ} (hη : 0 < η) {bs : List Bool} (h : 1 ≤ |endpt η bs|) (b : Bool) :
    1 ≤ |endpt η (b :: bs)| := by
  unfold endpt
  rcases le_abs.mp h with h1 | h1
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact le_trans (by nlinarith) (le_abs_self _)
    · simp only [↓reduceIte]
      exact le_trans (by nlinarith) (le_abs_self _)
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact le_trans (by nlinarith) (neg_le_abs _)
    · simp only [↓reduceIte]
      exact le_trans (by nlinarith) (neg_le_abs _)

private lemma endpt_gt_one {η : ℝ} (hη : 0 < η) {bs : List Bool} (h : 1 < |endpt η bs|) (b : Bool) :
    1 < |endpt η (b :: bs)| := by
  unfold endpt
  rcases lt_abs.mp h with h1 | h1
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact lt_of_lt_of_le (by nlinarith) (le_abs_self _)
    · simp only [↓reduceIte]
      exact lt_of_lt_of_le (by nlinarith) (le_abs_self _)
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact lt_of_lt_of_le (by nlinarith) (neg_le_abs _)
    · simp only [↓reduceIte]
      exact lt_of_lt_of_le (by nlinarith) (neg_le_abs _)

private lemma hasHit_ge_one_iff {η : ℝ} (hη : 0 < η) (bs : List Bool) :
    hasHit (fun x => 1 ≤ |x|) η bs ↔ 1 ≤ |endpt η bs| := by
  induction bs with
  | nil =>
    simp [hasHit, endpt]
  | cons b bs ih =>
    constructor
    · rintro (h | h)
      · exact h
      · exact endpt_ge_one hη (ih.mp h) b
    · exact Or.inl

private lemma hasHit_eq_one_imp_ge_one {η : ℝ} (bs : List Bool)
    (h : hasHit (fun x => |x| = 1) η bs) : hasHit (fun x => 1 ≤ |x|) η bs := by
  induction bs with
  | nil =>
    simp [hasHit] at h
  | cons b bs ih =>
    rcases h with h | h
    · exact Or.inl (le_of_eq h.symm)
    · exact Or.inr (ih h)

private lemma hit_again_iff {η : ℝ} (hη : 0 < η) (b : Bool) (bs : List Bool) :
    (|endpt η (b :: bs)| = 1 ∧ hasHit (fun x => |x| = 1) η bs) ↔
      (endpt η bs = 1 ∧ b = false) ∨ (endpt η bs = -1 ∧ b = true) := by
  constructor
  · rintro ⟨heq, hhit⟩
    have hge : 1 ≤ |endpt η bs| :=
      (hasHit_ge_one_iff hη bs).mp (hasHit_eq_one_imp_ge_one bs hhit)
    have hnotgt : ¬ (1 < |endpt η bs|) := fun hgt =>
      ne_of_gt (endpt_gt_one hη hgt b) heq
    have habs : |endpt η bs| = 1 := le_antisymm (not_lt.mp hnotgt) hge
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with hpos | hneg
    · cases b
      · exact Or.inl ⟨hpos, rfl⟩
      · exfalso
        simp only [endpt, hpos, ↓reduceIte] at heq
        have hval : (1 + η) * 1 + η = 1 + 2 * η := by ring
        rw [hval, abs_of_pos (by linarith)] at heq
        linarith
    · cases b
      · exfalso
        simp only [endpt, hneg, Bool.false_eq_true, ↓reduceIte] at heq
        have hval : (1 + η) * (-1) + -η = -(1 + 2 * η) := by ring
        rw [hval, abs_neg, abs_of_pos (by linarith)] at heq
        linarith
      · exact Or.inr ⟨hneg, rfl⟩
  · rintro (⟨hpos, rfl⟩ | ⟨hneg, rfl⟩)
    · refine ⟨?_, ?_⟩
      · simp only [endpt, hpos, Bool.false_eq_true, ↓reduceIte]
        have : (1 + η) * 1 + -η = 1 := by ring
        rw [this]
        norm_num
      · cases bs with
        | nil => simp [endpt] at hpos
        | cons b' bs' => exact Or.inl (by rw [hpos]; norm_num)
    · refine ⟨?_, ?_⟩
      · simp only [endpt, hneg, ↓reduceIte]
        have : (1 + η) * (-1) + η = -1 := by ring
        rw [this]
        norm_num
      · cases bs with
        | nil => simp [endpt] at hneg
        | cons b' bs' => exact Or.inl (by rw [hneg]; norm_num)

private lemma avg_sub (n : ℕ) (F G : List Bool → ℝ) :
    avg n (fun bs => F bs - G bs) = avg n F - avg n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    have : (fun bs => (F (true :: bs) - G (true :: bs) + (F (false :: bs) - G (false :: bs))) / 2) =
        fun bs => (F (true :: bs) + F (false :: bs)) / 2 -
          (G (true :: bs) + G (false :: bs)) / 2 := by
      funext bs; ring
    rw [this, ih]

private lemma avg_div_two (n : ℕ) (F : List Bool → ℝ) :
    avg n (fun bs => F bs / 2) = avg n F / 2 := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    have : (fun bs => (F (true :: bs) / 2 + F (false :: bs) / 2) / 2) =
        fun bs => ((F (true :: bs) + F (false :: bs)) / 2) / 2 := by
      funext bs; ring
    rw [this, ih]

private lemma indicator_split (P Q : Prop) :
    indicator (P ∧ ¬ Q) = indicator P - indicator (P ∧ Q) := by
  classical
  simp only [indicator]
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem solution : ∀ (η : ℝ), 0 < η → ∀ n : ℕ,
    (avg (n+1) (fun bs => indicator (|endpt η bs| = 1 ∧
      ¬ hasHit (fun x => |x| = 1) η bs.tail)) = boundary η (n+1) - boundary η n / 2) ∧
    (avg n (fun bs => indicator (hasHit (fun x => 1 ≤ |x|) η bs)) =
      avg n (fun bs => indicator (1 ≤ |endpt η bs|))) := by
  intro η hη n
  constructor
  · unfold boundary
    rw [avg, avg, ← avg_div_two, ← avg_sub]
    congr 1
    funext bs
    simp only [List.tail_cons]
    rw [indicator_split, indicator_split]
    suffices hsum :
        (indicator (|endpt η (true :: bs)| = 1 ∧ hasHit (fun x => |x| = 1) η bs) +
          indicator (|endpt η (false :: bs)| = 1 ∧ hasHit (fun x => |x| = 1) η bs)) / 2 =
          indicator (|endpt η bs| = 1) / 2 by
      linarith
    have hT := hit_again_iff hη true bs
    have hF := hit_again_iff hη false bs
    simp only [indicator, hT, hF]
    by_cases hpos : endpt η bs = 1
    · simp [hpos]; norm_num
    · by_cases hneg : endpt η bs = -1
      · simp [hneg]; norm_num
      · have habs : |endpt η bs| ≠ 1 := by
          intro h
          rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h1 | h1
          · exact hpos h1
          · exact hneg h1
        simp [hpos, hneg, habs]
  · congr 1
    funext bs
    classical
    simp only [indicator]
    exact if_congr (hasHit_ge_one_iff hη bs) rfl rfl

end OMA.P_mo_243480

theorem OMA.solution : type_of% @OMA.S_mo_243480.main := OMA.P_mo_243480.solution
