import OMAStatements.S_mo_243480

/-! Minkov, MathOverflow 243480. The exterior is absorbing. At either boundary
one of the two signs stays there, while the other enters the strict exterior. -/
open OMA.S_mo_243480

private lemma mean_sub (n : ℕ) (f g : List Bool → ℝ) :
    avg n (fun s => f s - g s / 2) = avg n f - avg n g / 2 := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    rw [← ih]
    congr 1
    funext s
    ring

private lemma radius (η x : ℝ) (h : 0 < η) (hx : 1 ≤ |x|) (b : Bool) :
    |x| ≤ |(1+η)*x+(if b then η else -η)| := by
  by_cases z : 0 ≤ x
  · rw [abs_of_nonneg z] at hx ⊢
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      apply le_trans _ (le_abs_self _) <;> nlinarith [mul_nonneg h.le (sub_nonneg.mpr hx)]
  · rw [abs_of_neg (lt_of_not_ge z)] at hx ⊢
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      apply le_trans _ (neg_le_abs _) <;> nlinarith [mul_nonneg h.le (sub_nonneg.mpr hx)]

private lemma outside (η : ℝ) (h : 0 < η) (s : List Bool) :
    hasHit (fun x => 1 ≤ |x|) η s ↔ 1 ≤ |endpt η s| := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [hasHit, ih, or_iff_left_iff_imp]
    intro hs
    exact hs.trans (radius η _ h hs b)

private lemma afterHit (η : ℝ) (h : 0 < η) (s : List Bool)
    (hs : hasHit (fun x => |x| = 1) η s) : 1 ≤ |endpt η s| := by
  induction s with
  | nil => simpa [hasHit] using hs
  | cons b s ih =>
    rcases hs with hs | hs
    · exact hs.ge
    · have hr := ih hs
      exact hr.trans (radius η _ h hr b)

private lemma atHit (η : ℝ) (s : List Bool) (hs : |endpt η s| = 1) :
    hasHit (fun x => |x| = 1) η s := by
  cases s with
  | nil => exact hs
  | cons b s => exact Or.inl hs

theorem OMA.solution : type_of% @OMA.S_mo_243480.main := by
  intro η he n
  constructor
  · unfold boundary
    simp only [avg, List.tail_cons]
    rw [← mean_sub]
    congr 1
    funext s
    classical
    by_cases seen : hasHit (fun x => |x| = 1) η s
    · have hr := afterHit η he s seen
      by_cases hb : |endpt η s| = 1
      · have hpm : endpt η s = 1 ∨ endpt η s = -1 := by
          by_cases z : 0 ≤ endpt η s
          · left; simpa [abs_of_nonneg z] using hb
          · right; rw [abs_of_neg (lt_of_not_ge z)] at hb; linarith
        rcases hpm with hz | hz
        · have a : |1 + η + η| ≠ 1 := by rw [abs_of_pos (by linarith : 0 < 1+η+η)]; linarith
          norm_num [indicator,seen,endpt,hz,a]
        · have a : |-η + -1 + -η| ≠ 1 := by rw [abs_of_neg (by linarith : -η + -1 + -η < 0)]; linarith
          norm_num [indicator,seen,endpt,hz,a]
      · have hstrict : 1 < |endpt η s| := lt_of_le_of_ne hr (Ne.symm hb)
        have hno (b : Bool) : |endpt η (b::s)| ≠ 1 := ne_of_gt (hstrict.trans_le (radius η _ he hr b))
        simp [indicator,seen,hb,hno]
    · have hb : |endpt η s| ≠ 1 := fun hz => seen (atHit η s hz)
      simp [indicator,seen,hb]
  · congr 1
    funext s
    rw [outside η he s]
