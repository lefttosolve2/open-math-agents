import OMAReductions.R_mo_463426_R1

/-!
MO-463426, entry-rate comparison. Credit: @SimonkingCat.
The common unit-exponential tape couples the two rates. Slowing the entry clock
decreases each individual post-admission residence time.
-/

open OMA.S_mo_463426 MeasureTheory ProbabilityTheory

namespace TasepComparison

private theorem vertical_compare (N : ℕ) (p q x y : ℕ → ℝ)
    (hp : ∀ j, p (j + 1) - p j ≤ q (j + 1) - q j)
    (h0 : y 0 ≤ x 0) (hs : ∀ j, x (j + 1) = y (j + 1)) (j : ℕ) :
    nextRow N q y j - q (j + 1) ≤ nextRow N p x j - p (j + 1) := by
  induction j with
  | zero => simp [nextRow, h0]
  | succ j ih =>
    have hdiff : nextRow N q y j - q (j + 2) ≤ nextRow N p x j - p (j + 2) := by
      linarith [hp (j + 1)]
    simp only [nextRow, hs j]
    split_ifs <;> (try simp only [max_def]) <;> (try split_ifs) <;> linarith

/-- The whole output row of horizontal residence times is monotone in the
input row and antitone in the waiting time for injection. -/
private theorem next_horizontal (N : ℕ) (p q x y : ℕ → ℝ)
    (hp : ∀ j, p (j + 1) - p j ≤ q (j + 1) - q j)
    (h0 : y 0 ≤ x 0) (hs : ∀ j, x (j + 1) = y (j + 1)) (j : ℕ) :
    nextRow N p x (j + 1) - nextRow N p x j ≤
      nextRow N q y (j + 1) - nextRow N q y j := by
  have hv := vertical_compare N p q x y hp h0 hs j
  have hdiff : p (j + 2) - nextRow N p x j ≤ q (j + 2) - nextRow N q y j := by
    linarith [hp (j + 1)]
  simp only [nextRow, hs j]
  split_ifs <;> (try simp only [max_def]) <;> (try split_ifs) <;> linarith

/-- Compare arbitrary deterministic tapes, even with time-dependent clocks.
Only changing inlet waits is needed; all bulk and exit waits stay coupled. -/
private theorem departure_horizontal (N : ℕ) (x y : ℕ → ℕ → ℝ)
    (h0 : ∀ k, y k 0 ≤ x k 0) (hs : ∀ k j, x k (j + 1) = y k (j + 1)) (K : ℕ) :
    ∀ j, departure N x K (j + 1) - departure N x K j ≤
      departure N y K (j + 1) - departure N y K j := by
  induction K with
  | zero => simp [departure]
  | succ k ih => exact next_horizontal N _ _ _ _ ih (h0 k) (hs k)

theorem transit_antitone {N K : ℕ} {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (j : ℕ) (ω : Tape N K) : transit α j ω ≤ transit β j ω := by
  have hi (k : ℕ) : waitAt β ω k 0 ≤ waitAt α ω k 0 := by
    simp only [waitAt, ite_true]
    split_ifs <;> first | exact le_rfl | apply div_le_div_of_nonneg_left (le_max_left _ _) hα hαβ
  have hs (k n : ℕ) : waitAt α ω k (n + 1) = waitAt β ω k (n + 1) := by
    simp [waitAt]
  have hh := departure_horizontal N (waitAt α ω) (waitAt β ω) hi hs K
  induction j with
  | zero => simp [transit]
  | succ j ih =>
    unfold transit at ih ⊢
    linarith [hh j]


end TasepComparison

theorem OMA.solution : OMA.R_mo_463426_R1.H1 := fun _ _ j _ _ hα hαβ ω =>
  TasepComparison.transit_antitone hα hαβ j ω
