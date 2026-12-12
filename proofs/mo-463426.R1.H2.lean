import OMAReductions.R_mo_463426_R1

/-!
MO-463426, stochastic monotonicity in the label of the tagged entrant.
Credit: @SimonkingCat. Dropping the first row of the independent exponential
array preserves the product law. With the remaining rows shared, adding an
earlier particle can only increase the subsequent horizontal residence times.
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

private theorem next_horizontal_same (N : ℕ) (p q x : ℕ → ℝ)
    (h : ∀ j, p (j+1)-p j ≤ q (j+1)-q j) (j : ℕ) :
    nextRow N p x (j+1)-nextRow N p x j ≤ nextRow N q x (j+1)-nextRow N q x j := by
  exact next_horizontal N p q x x h (by rfl) (fun _ => rfl) j

private theorem departure_row_shift (N : ℕ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w 0 n) (K : ℕ) :
    ∀ j, departure N (fun k => w (k+1)) K (j+1) - departure N (fun k => w (k+1)) K j ≤
      departure N w (K+1) (j+1) - departure N w (K+1) j := by
  induction K with
  | zero =>
    intro j
    simp only [departure, nextRow, sub_self]
    split_ifs <;> linarith [le_max_left (nextRow N (fun _ => 0) (w 0) j) 0, hw (j+1)]
  | succ k ih => exact next_horizontal_same N _ _ _ ih

abbrev suffixIndex {N K : ℕ} (i : Fin K × Fin (N+1)) : Fin (K+1) × Fin (N+1) :=
  (i.1.succ, i.2)

abbrev dropRow {N K : ℕ} (ω : Tape N (K+1)) : Tape N K := fun i => ω (suffixIndex i)

private theorem suffix_preserves (N K : ℕ) :
    MeasurePreserving (@dropRow N K) (tapeLaw N (K+1)) (tapeLaw N K) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hi : Function.Injective (@suffixIndex N K) := by
    rintro ⟨a,b⟩ ⟨c,e⟩ h
    have h1 : a.succ = c.succ := congrArg Prod.fst h
    have h2 : b = e := congrArg Prod.snd h
    simp_all
  have ind : iIndepFun (fun (i : Fin (K+1) × Fin (N+1)) (ω : Tape N (K+1)) => ω i)
      (tapeLaw N (K+1)) :=
    iIndepFun_pi (μ := fun _ => expMeasure 1) (X := fun _ x => x) (fun _ => aemeasurable_id)
  have hs := ind.precomp hi
  refine ⟨by fun_prop, ?_⟩
  calc
    _ = Measure.pi (fun i : Fin K × Fin (N+1) => (tapeLaw N (K+1)).map (Function.eval (suffixIndex i))) :=
      iIndepFun.map_fun_eq_pi_map (fun i => (measurable_pi_apply (suffixIndex i)).aemeasurable) hs
    _ = _ := by
      unfold tapeLaw
      congr 1
      funext i
      exact (measurePreserving_eval (fun _ => expMeasure 1) (suffixIndex i)).map_eq

private theorem wait_shift {N K : ℕ} (α : ℝ) (ω : Tape N (K+1)) (k j : ℕ) :
    waitAt α (dropRow ω) k j = waitAt α ω (k+1) j := by
  by_cases hk : k < K <;> by_cases hj : j < N+1 <;> simp [waitAt, hk, hj, dropRow, suffixIndex]

private theorem measurable_transit (α : ℝ) (N K j : ℕ) : Measurable (@transit N K α j) := by
  have hw (k i : ℕ) : Measurable (fun ω : Tape N K => waitAt α ω k i) := by
    unfold waitAt
    split_ifs <;> fun_prop
  have hd (k : ℕ) : ∀ m, Measurable (fun ω : Tape N K => departure N (waitAt α ω) k m) := by
    induction k with
    | zero => intro m; exact measurable_const
    | succ k ih =>
      intro m
      change Measurable (fun ω : Tape N K => nextRow N (departure N (waitAt α ω) k) (waitAt α ω k) m)
      induction m with
      | zero => exact (ih 1).add (hw k 0)
      | succ t ht =>
        simp only [nextRow]
        split_ifs <;> first | exact (ht.max (ih (t+2))).add (hw k (t+1)) | exact ht.add (hw k (t+1))
  exact (hd K j).sub (hd K 0)

/-- The post-admission sojourn is stochastically nondecreasing in the label of
an admitted particle when the chain starts empty. -/
theorem tag_succ (N K j : ℕ) (x : ℝ) :
    tapeLaw N K {ω | x < transit 1 j ω} ≤ tapeLaw N (K+1) {ω | x < transit 1 j ω} := by
  have pp (ω : Tape N (K+1)) : transit 1 j (dropRow ω) ≤ transit 1 j ω := by
    have hw (k : ℕ) : 0 ≤ waitAt 1 ω 0 k := by
      simp only [waitAt]
      split_ifs <;> positivity
    have hh := departure_row_shift N (waitAt 1 ω) hw K
    have hshift : waitAt 1 (dropRow ω) = (fun k => waitAt 1 ω (k+1)) := by
      funext k i
      exact wait_shift _ _ _ _
    unfold transit
    rw [hshift]
    induction j with
    | zero => simp
    | succ j ih => linarith [hh j]
  have hmeas : MeasurableSet {ω : Tape N K | x < transit 1 j ω} :=
    measurableSet_lt measurable_const (measurable_transit 1 N K j)
  rw [← (suffix_preserves N K).measure_preimage hmeas.nullMeasurableSet]
  exact measure_mono fun ω hω => lt_of_lt_of_le hω (pp ω)

end TasepComparison

theorem OMA.solution : OMA.R_mo_463426_R1.H2 := TasepComparison.tag_succ
