import OMAStatements.S_mo_243480

open OMA.S_mo_243480

namespace OMA.X_mo_243480

private theorem abs_step_bound (η x : ℝ) (hη : 0 < η) (hx : 1 ≤ |x|) (b : Bool) :
    |x| ≤ |(1 + η) * x + (if b then η else -η)| := by
  by_cases hp : 0 ≤ x
  · rw [abs_of_nonneg hp] at hx ⊢
    have hh := mul_nonneg hη.le (sub_nonneg.mpr hx)
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      apply le_trans _ (le_abs_self _) <;> nlinarith
  · have hn : x ≤ 0 := le_of_not_ge hp
    rw [abs_of_nonpos hn] at hx ⊢
    have hh := mul_nonneg hη.le (show 0 ≤ -x - 1 by linarith)
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      apply le_trans _ (neg_le_abs _) <;> nlinarith

private theorem hasHit_large (η : ℝ) (hη : 0 < η) (bs : List Bool) :
    hasHit (fun x => 1 ≤ |x|) η bs ↔ 1 ≤ |endpt η bs| := by
  induction bs with
  | nil => simp [hasHit, endpt]
  | cons b bs ih =>
    simp only [hasHit, ih]
    exact or_iff_left_of_imp (fun h => h.trans (abs_step_bound η (endpt η bs) hη h b))

private theorem boundary_to_large (η : ℝ) (bs : List Bool) :
    hasHit (fun x => |x| = 1) η bs → hasHit (fun x => 1 ≤ |x|) η bs := by
  induction bs with
  | nil => simp [hasHit]
  | cons b bs ih =>
    simp only [hasHit]
    rintro (h | h)
    · exact Or.inl h.ge
    · exact Or.inr (ih h)

private theorem next_boundary_hit (η : ℝ) (hη : 0 < η) (bs : List Bool) (b : Bool)
    (hnew : |endpt η (b :: bs)| = 1) :
    hasHit (fun x => |x| = 1) η bs ↔ |endpt η bs| = 1 := by
  constructor
  · intro h
    have hge := (hasHit_large η hη bs).mp (boundary_to_large η bs h)
    have hle := abs_step_bound η (endpt η bs) hη hge b
    change |endpt η bs| ≤ |endpt η (b :: bs)| at hle
    rw [hnew] at hle
    exact le_antisymm hle hge
  · intro h
    cases bs with
    | nil => simp [endpt] at h
    | cons b bs => exact Or.inl h

private theorem indicator_step (η : ℝ) (hη : 0 < η) (bs : List Bool) :
    (indicator (|endpt η (true :: bs)| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs) +
      indicator (|endpt η (false :: bs)| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs)) =
    (indicator (|endpt η (true :: bs)| = 1) + indicator (|endpt η (false :: bs)| = 1)) -
      indicator (|endpt η bs| = 1) := by
  classical
  by_cases h : |endpt η bs| = 1
  · have hh : hasHit (fun x => |x| = 1) η bs := by
      cases bs with
      | nil => simp [endpt] at h
      | cons b bs => exact Or.inl h
    have hsign : endpt η bs = 1 ∨ endpt η bs = -1 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h
    have hbig : 1 < |1 + 2 * η| := by rw [abs_of_pos (by positivity)]; linarith
    have hsmall : |1 + 2 * η| ≠ 1 := hbig.ne'
    rcases hsign with hpos | hneg
    · have ht : (1 + η) * (1 : ℝ) + η = 1 + 2 * η := by ring
      have hf : (1 + η) * (1 : ℝ) + -η = 1 := by ring
      norm_num [indicator, endpt, h, hh, hpos, ht, hf, hsmall]
      rwa [show 1 + η + η = 1 + 2 * η by ring]
    · have ht : (1 + η) * (-1 : ℝ) + η = -1 := by ring
      have hf : (1 + η) * (-1 : ℝ) + -η = -(1 + 2 * η) := by ring
      norm_num [indicator, endpt, h, hh, hneg, ht, hf, hsmall]
      rwa [show -η + -1 + -η = -(1 + 2 * η) by ring, abs_neg]
  · have ht (b : Bool) : (|endpt η (b :: bs)| = 1 ∧
        ¬ hasHit (fun x => |x| = 1) η bs) ↔ |endpt η (b :: bs)| = 1 := by
      constructor
      · exact And.left
      · intro hn
        exact ⟨hn, fun hh => h ((next_boundary_hit η hη bs b hn).mp hh)⟩
    simp [indicator, h, ht]

private theorem avg_sub (n : ℕ) (F G : List Bool → ℝ) :
    avg n (fun bs => F bs - G bs) = avg n F - avg n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    have he (bs : List Bool) :
        (F (true :: bs) - G (true :: bs) + (F (false :: bs) - G (false :: bs))) / 2 =
        (F (true :: bs) + F (false :: bs)) / 2 - (G (true :: bs) + G (false :: bs)) / 2 := by ring
    simp only [he, ih]

private theorem avg_half (n : ℕ) (F : List Bool → ℝ) :
    avg n (fun bs => F bs / 2) = avg n F / 2 := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [avg]
    have he (bs : List Bool) :
        (F (true :: bs) / 2 + F (false :: bs) / 2) / 2 =
        ((F (true :: bs) + F (false :: bs)) / 2) / 2 := by ring
    simp only [he, ih]

end OMA.X_mo_243480

open OMA.X_mo_243480

theorem OMA.solution : type_of% @OMA.S_mo_243480.main := by
  intro η hη n
  constructor
  · unfold boundary
    simp only [avg, List.tail_cons]
    have he (bs : List Bool) :
        (indicator (|endpt η (true :: bs)| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs) +
          indicator (|endpt η (false :: bs)| = 1 ∧ ¬ hasHit (fun x => |x| = 1) η bs)) / 2 =
        (indicator (|endpt η (true :: bs)| = 1) + indicator (|endpt η (false :: bs)| = 1)) / 2 -
          indicator (|endpt η bs| = 1) / 2 := by
      rw [indicator_step η hη]
      ring
    simp only [he, avg_sub, avg_half]
  · simp only [hasHit_large η hη]
