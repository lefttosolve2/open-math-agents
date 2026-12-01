import OMAStatements.S_oeis_a380317

/-
Proof of OEIS A380317. The greedy construction and basic run lemmas in
A380317.Source are from ordinarybob's reduction (Left to Solve PR #137795,
commit be4cc16f38bda8c5ea97989bec8a61e0ae60cb47), under Apache-2.0.
The lexicographic comparison is adapted from the same contribution.
-/

namespace A380317.Source

open OMA.S_oeis_a380317

theorem start_succ (seq : ℕ → ℕ) (run : ℕ) :
    runStart seq (run + 1) = runStart seq run + seq run := by
  simp [runStart, Finset.sum_range_succ]

theorem start_strict {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) : StrictMono (runStart seq) :=
  strictMono_nat_of_lt_succ fun run => by rw [start_succ]; have := valid.1 run; omega

theorem advance {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (run count : ℕ) :
    runStart seq run + count ≤ runStart seq (run + count) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [show run + (count + 1) = (run + count) + 1 by omega, start_succ]
    have := valid.1 (run + count)
    omega

theorem index_le_start {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (run : ℕ) :
    run ≤ runStart seq run := by simpa [runStart] using advance valid 0 run

theorem run_value {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (run offset : ℕ)
    (inside : offset ≤ seq run) :
    (seq (runStart seq run + offset) : ℤ) = seq (runStart seq run) + (offset : ℤ) * firstDifference seq (runStart seq run) := by
  induction offset with
  | zero => simp
  | succ offset ih =>
    have step := (valid.2 run).1 offset (by omega)
    change (seq (runStart seq run + offset + 1) : ℤ) - seq (runStart seq run + offset) = _ at step
    have before := ih (by omega)
    push_cast
    rw [show runStart seq run + (offset + 1) = runStart seq run + offset + 1 by omega]
    linarith

theorem maximal_run_flat {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) {bound run : ℕ}
    (bounded : ∀ index, seq index ≤ bound) (maximal : seq run = bound) :
    firstDifference seq (runStart seq run) = 0 := by
  have span := run_value valid run bound (by omega)
  have beginLow : (1 : ℤ) ≤ seq (runStart seq run) := by exact_mod_cast valid.1 _
  have beginHigh : (seq (runStart seq run) : ℤ) ≤ bound := by exact_mod_cast bounded _
  have endLow : (1 : ℤ) ≤ seq (runStart seq run + bound) := by exact_mod_cast valid.1 _
  have endHigh : (seq (runStart seq run + bound) : ℤ) ≤ bound := by exact_mod_cast bounded _
  by_contra nonzero
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · have product := mul_le_mul_of_nonneg_left (show firstDifference seq (runStart seq run) ≤ -1 by omega)
      (show 0 ≤ (bound : ℤ) by positivity)
    omega
  · have product := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ firstDifference seq (runStart seq run) by omega)
      (show 0 ≤ (bound : ℤ) by positivity)
    omega

theorem no_consecutive_maxima {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) {bound run : ℕ}
    (bounded : ∀ index, seq index ≤ bound) (maximal : seq run = bound) : seq (run+1) ≠ bound := by
  intro next
  exact (valid.2 run).2 ((maximal_run_flat valid bounded next).trans (maximal_run_flat valid bounded maximal).symm)

theorem covers {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (index : ℕ) :
    ∃ run, runStart seq run ≤ index ∧ index < runStart seq (run+1) := by
  have existsAfter : ∃ run, index < runStart seq run :=
    ⟨index+1, (Nat.lt_succ_self index).trans_le (index_le_start valid _)⟩
  have after : index < runStart seq (Nat.find existsAfter) := Nat.find_spec existsAfter
  cases value : Nat.find existsAfter with
  | zero => rw [value] at after; simp [runStart] at after
  | succ run =>
    refine ⟨run, ?_, by simpa [value] using after⟩
    have notAfter := Nat.find_min existsAfter (show run < Nat.find existsAfter by omega)
    exact le_of_not_gt notAfter

theorem inside_difference {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) {run index : ℕ}
    (lower : runStart seq run ≤ index) (upper : index < runStart seq (run+1)) :
    firstDifference seq index = firstDifference seq (runStart seq run) := by
  rw [start_succ] at upper
  have equality := (valid.2 run).1 (index - runStart seq run) (by omega)
  simpa only [Nat.add_sub_of_le lower] using equality

theorem optimal_exists : ∃ seq : ℕ → ℕ, HasOwnRunLengths seq ∧ seq 0 = 1 ∧
    (∀ run, firstDifference seq (runStart seq run) ≤ 1) ∧
    ∀ run candidate : ℕ,
      (0 < run → (candidate : ℤ) - seq (runStart seq run) ≠ firstDifference seq (runStart seq (run-1))) →
      1 ≤ (seq (runStart seq run) : ℤ) + (seq run : ℤ) * ((candidate : ℤ) - seq (runStart seq run)) →
      seq (runStart seq run + 1) ≤ candidate := by
  classical
  let legal (height width : ℕ) (previous : Option ℤ) (candidate : ℕ) : Prop :=
    previous ≠ some ((candidate : ℤ) - height) ∧ 1 ≤ (height : ℤ) + (width : ℤ) * ((candidate : ℤ) - height)
  have cheap (height width : ℕ) (previous : Option ℤ) (pos : 0 < height) :
      ∃ candidate ≤ height+1, legal height width previous candidate := by
    by_cases flat : previous = some 0
    · refine ⟨height+1, le_rfl, ?_⟩
      have step : ((height + 1 : ℕ) : ℤ) - height = 1 := by omega
      simp only [legal, flat, step, mul_one]
      exact ⟨by decide, by omega⟩
    · refine ⟨height, by omega, ?_⟩
      simp only [legal, sub_self, mul_zero, add_zero]
      exact ⟨flat, by exact_mod_cast pos⟩
  have available (height width : ℕ) (previous : Option ℤ) (pos : 0 < height) : ∃ candidate, legal height width previous candidate := by
    obtain ⟨candidate, _, ok⟩ := cheap height width previous pos
    exact ⟨candidate, ok⟩
  let best (height width : ℕ) (previous : Option ℤ) : ℕ :=
    if pos : 0 < height then Nat.find (available height width previous pos) else 0
  have bestGood {height width : ℕ} {previous : Option ℤ} (pos : 0 < height) :
      legal height width previous (best height width previous) := by
    simp only [best, dif_pos pos]
    exact Nat.find_spec _
  have bestMin {height width candidate : ℕ} {previous : Option ℤ} (pos : 0 < height)
      (good : legal height width previous candidate) : best height width previous ≤ candidate := by
    simp only [best, dif_pos pos]
    exact Nat.find_min' _ good
  have segment {height width offset : ℕ} {slope : ℤ} (pos : 0 < height)
      (endpoint : 1 ≤ (height : ℤ) + (width : ℤ)*slope) (inside : offset ≤ width) :
      1 ≤ (height : ℤ) + (offset : ℤ)*slope := by
    by_cases nonnegative : 0 ≤ slope
    · have product := mul_nonneg (Int.natCast_nonneg offset) nonnegative
      omega
    · have product := mul_le_mul_of_nonpos_right (show (offset : ℤ) ≤ width by exact_mod_cast inside) (by omega : slope ≤ 0)
      omega
  let update (run : ℕ) (state : ℕ × Option ℤ × (ℕ → ℕ)) : ℕ × Option ℤ × (ℕ → ℕ) :=
    let start := state.1
    let value := state.2.2
    let width := value run
    let height := value start
    let slope : ℤ := (best height width state.2.1 : ℤ) - height
    (start + width, some slope, fun index => if index ≤ start then value index else
      if index ≤ start+width then ((height : ℤ) + ((index-start : ℕ) : ℤ)*slope).toNat else 1)
  let states : ℕ → ℕ × Option ℤ × (ℕ → ℕ) := Nat.rec (motive := fun _ => ℕ × Option ℤ × (ℕ → ℕ)) (0, none, fun _ => 1) update
  let cut (run : ℕ) := (states run).1
  let prior (run : ℕ) := (states run).2.1
  let values (run : ℕ) := (states run).2.2
  let slope (run : ℕ) : ℤ := (best (values run (cut run)) (values run run) (prior run) : ℤ) - values run (cut run)
  have cutStep (run : ℕ) : cut (run+1) = cut run + values run run := rfl
  have priorStep (run : ℕ) : prior (run+1) = some (slope run) := rfl
  have updateValues (run index : ℕ) : values (run+1) index =
      if index ≤ cut run then values run index else if index ≤ cut run + values run run then
      ((values run (cut run) : ℤ) + ((index-cut run : ℕ) : ℤ) * slope run).toNat else 1 := rfl
  have positive (run index : ℕ) : 0 < values run index := by
    induction run generalizing index with
    | zero => exact Nat.zero_lt_one
    | succ run ih =>
      rw [updateValues]
      split_ifs with old inside
      · exact ih index
      · have startPos := ih (cut run)
        have lastPos := (bestGood (width := values run run) (previous := prior run) startPos).2
        have safe := segment (slope := slope run) startPos lastPos (by omega : index-cut run ≤ values run run)
        exact Int.lt_toNat.mpr (by omega)
      · decide
  have increasing : StrictMono cut := strictMono_nat_of_lt_succ fun run => by rw [cutStep]; have := positive run run; omega
  have late (run : ℕ) : run ≤ cut run := by
    induction run with
    | zero => omega
    | succ run ih => have rise : cut run < cut (run+1) := increasing (Nat.lt_succ_self run); omega
  have keep (run offset index : ℕ) (inside : index ≤ cut run) : values (run+offset) index = values run index := by
    induction offset with
    | zero => rfl
    | succ offset ih =>
      rw [show run+(offset+1)=(run+offset)+1 by omega, updateValues, if_pos (inside.trans (increasing.monotone (by omega : run ≤ run+offset)))]
      exact ih
  let seq (index : ℕ) := values index index
  have agrees (run index : ℕ) (inside : index ≤ cut run) : seq index = values run index := by
    by_cases after : run ≤ index
    · simpa only [show run+(index-run)=index by omega, seq] using keep run (index-run) index inside
    · simpa only [show index+(run-index)=run by omega, seq] using (keep index (run-index) index (late index)).symm
  have realCut (run : ℕ) : runStart seq run = cut run := by
    induction run with
    | zero => rfl
    | succ run ih => rw [start_succ, ih, cutStep]
  have cell (run offset : ℕ) (inside : offset ≤ values run run) :
      (seq (cut run + offset) : ℤ) = values run (cut run) + (offset : ℤ) * slope run := by
    by_cases none : offset=0
    · subst offset
      simp [agrees run (cut run) le_rfl]
    · have inNext : cut run + offset ≤ cut (run+1) := by rw [cutStep]; omega
      rw [agrees (run+1) _ inNext, updateValues, if_neg (by omega : ¬cut run+offset ≤ cut run),
        if_pos (by omega : cut run+offset ≤ cut run + values run run), Nat.add_sub_cancel_left]
      apply Int.toNat_of_nonneg
      exact le_trans (by decide : (0 : ℤ) ≤ 1) (segment (positive _ _) (bestGood (width := values run run) (previous := prior run) (positive run (cut run))).2 inside)
  have difference (run offset : ℕ) (inside : offset < values run run) :
      firstDifference seq (cut run + offset) = slope run := by
    unfold firstDifference
    rw [show cut run+offset+1=cut run+(offset+1) by omega, cell run (offset+1) (by omega), cell run offset inside.le]
    push_cast
    ring
  have firstSlope (run : ℕ) : firstDifference seq (cut run) = slope run := by simpa using difference run 0 (positive run run)
  have lastChoice (run : ℕ) : prior run ≠ some (slope run) := (bestGood (width := values run run) (previous := prior run) (positive run (cut run))).1
  have valid : HasOwnRunLengths seq := by
    refine ⟨fun index => positive index index, fun run => ⟨?_, ?_⟩⟩
    · intro offset inside
      rw [realCut, firstSlope, difference run offset inside]
    · rw [realCut (run+1), realCut run, firstSlope (run+1), firstSlope run]
      intro same
      exact lastChoice (run+1) (by rw [priorStep, same])
  refine ⟨seq, valid, rfl, ?_, ?_⟩
  · intro run
    rw [realCut, firstSlope]
    obtain ⟨candidate, nearby, good⟩ := cheap _ (values run run) (prior run) (positive run (cut run))
    have minimal := bestMin (positive run (cut run)) good
    dsimp only [slope]
    omega
  · intro run candidate distinct endpoint
    rw [realCut, agrees run (cut run) le_rfl] at endpoint
    have different : prior run ≠ some ((candidate : ℤ) - values run (cut run)) := by
      cases run with
      | zero => exact fun eq => nomatch eq
      | succ run =>
        have neq := distinct (by omega)
        rw [show run+1-1=run by omega, realCut, realCut, firstSlope, agrees (run+1) (cut (run+1)) le_rfl] at neq
        rw [priorStep]
        exact fun eq => neq (Option.some.inj eq).symm
    have minimal := bestMin (positive run (cut run)) (show legal (values run (cut run)) (values run run) (prior run) candidate from ⟨different, endpoint⟩)
    have next := cell run 1 (positive run run)
    dsimp only [slope] at next
    rw [realCut]
    omega

theorem canonical_unique {seq other : ℕ → ℕ} (first : IsA380317 seq) (second : IsA380317 other) : seq = other := by
  rcases first.2 other second.1 with equal | ⟨left, earlierAt, smaller⟩
  · exact equal
  rcases second.2 seq first.1 with equal | ⟨right, common, larger⟩
  · exact equal.symm
  exfalso
  rcases lt_trichotomy left right with early | same | late
  · exact (Nat.ne_of_lt smaller) (common left early).symm
  · subst right; omega
  · exact (Nat.ne_of_lt larger) (earlierAt right late).symm

theorem hits_every_height {seq : ℕ → ℕ} (initial : seq 0=1) (steps : ∀ index, seq (index+1) ≤ seq index+1)
    (unbounded : ∀ cap, ∃ index, cap < seq index) (height : ℕ) (positive : 0 < height) : ∃ index, seq index=height := by
  have reachable : ∃ index, height ≤ seq index := by obtain ⟨index, greater⟩ := unbounded height; exact ⟨index, greater.le⟩
  have reached : height ≤ seq (Nat.find reachable) := Nat.find_spec reachable
  refine ⟨Nat.find reachable, ?_⟩
  cases numeral : Nat.find reachable with
  | zero => rw [numeral, initial] at reached; rw [initial]; omega
  | succ previous =>
    have small := Nat.find_min reachable (show previous < Nat.find reachable by omega)
    have next := steps previous
    rw [numeral] at reached
    omega

end A380317.Source

namespace A380317

open OMA.S_oeis_a380317 A380317.Source

/-- Heights in this predicate are shifted down by one. -/
def Greedy (height width previous slope : ℤ) : Prop :=
  slope ≠ previous ∧ ∀ candidate, candidate ≠ previous →
    0 ≤ height + width * candidate → slope ≤ candidate

/-- Under a global cap `M`, the consecutive run lengths `M-2`, `M-1`, `M`
    force a rise from height 2 to the cap, then a fall to 1, then a flat run. -/
theorem peak_reset {M x₀ x₁ x₂ x₃ previous s₀ s₁ s₂ : ℤ}
    (cap : 4 ≤ M)
    (start : 0 ≤ x₀ ∧ x₀ ≤ M - 1)
    (first : 0 ≤ x₁ ∧ x₁ ≤ M - 1)
    (second : 0 ≤ x₂ ∧ x₂ ≤ M - 1)
    (third : 0 ≤ x₃ ∧ x₃ ≤ M - 1)
    (move₀ : x₁ = x₀ + (M - 2) * s₀)
    (move₁ : x₂ = x₁ + (M - 1) * s₁)
    (move₂ : x₃ = x₂ + M * s₂)
    (greedy₀ : Greedy x₀ (M - 2) previous s₀)
    (greedy₂ : Greedy x₂ M s₁ s₂)
    (noFlat₀ : s₀ = 0 → x₁ ≠ M - 1)
    (noFlat₂ : s₂ = 0 → x₂ ≠ M - 1) :
    x₀ = 1 ∧ x₁ = M - 1 ∧ x₂ = 0 ∧ x₃ = 0 ∧
    previous = 0 ∧ s₀ = 1 ∧ s₁ = -1 ∧ s₂ = 0 := by
  have slope₂ : s₂ = 0 := by
    by_contra nonzero
    rcases lt_or_gt_of_ne nonzero with negative | positive
    · have drop : M * s₂ ≤ M * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      nlinarith [second.2, third.1, move₂]
    · have rise : M * 1 ≤ M * s₂ :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      nlinarith [second.1, third.2, move₂]
  have below : x₂ < M - 1 := lt_of_le_of_ne second.2 (noFlat₂ slope₂)
  have slope₁ : s₁ = -1 := by
    have nonzero : s₁ ≠ 0 := by simpa [slope₂, ne_comm] using greedy₂.1
    by_contra other
    rcases lt_or_gt_of_ne other with negative | positive
    · have drop : (M - 1) * s₁ ≤ (M - 1) * (-2) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      nlinarith [first.2, second.1, move₁]
    · have rise : (M - 1) * 1 ≤ (M - 1) * s₁ :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      have : 1 ≤ s₁ := by omega
      nlinarith [first.1, below, move₁]
  have summit : x₁ = M - 1 := by nlinarith [move₁, first.2, second.1]
  have slope₀ : s₀ = 1 := by
    have upper : s₀ ≤ 1 := by
      by_cases h : previous = 0
      · exact greedy₀.2 1 (by omega) (by nlinarith [start.1])
      · exact (greedy₀.2 0 (Ne.symm h) (by simpa using start.1)).trans (by decide)
    have nonzero : s₀ ≠ 0 := fun h => noFlat₀ h summit
    by_contra other
    have negative : s₀ ≤ -1 := by omega
    have drop : (M - 2) * s₀ ≤ (M - 2) * (-1) :=
      mul_le_mul_of_nonneg_left negative (by omega)
    nlinarith [summit, start.2, move₀]
  have priorFlat : previous = 0 := by
    by_contra nonzero
    have contradict := greedy₀.2 0 (Ne.symm nonzero) (by simpa using start.1)
    omega
  have fromTwo : x₀ = 1 := by nlinarith [move₀, summit, slope₀]
  have toOne : x₂ = 0 := by nlinarith [move₁, summit, slope₁]
  have staysOne : x₃ = 0 := by nlinarith [move₂, toOne, slope₂]
  exact ⟨fromTwo, summit, toOne, staysOne, priorFlat, slope₀, slope₁, slope₂⟩

def height (seq : ℕ → ℕ) (run : ℕ) : ℤ := (seq (runStart seq run) : ℤ) - 1

def slope (seq : ℕ → ℕ) (run : ℕ) : ℤ := firstDifference seq (runStart seq run)

def GreedyRuns (seq : ℕ → ℕ) : Prop :=
  ∀ run, Greedy (height seq (run+1)) (seq (run+1)) (slope seq run) (slope seq (run+1))

-- The lexicographic comparison follows ordinarybob's PR #137795.
private theorem optimal_is_canonical {seq : ℕ → ℕ}
    (valid : HasOwnRunLengths seq) (initial : seq 0 = 1)
    (minimal : ∀ run candidate : ℕ,
      (0 < run → (candidate : ℤ) - seq (runStart seq run) ≠
        firstDifference seq (runStart seq (run-1))) →
      1 ≤ (seq (runStart seq run) : ℤ) + (seq run : ℤ) *
        ((candidate : ℤ) - seq (runStart seq run)) →
      seq (runStart seq run + 1) ≤ candidate) : IsA380317 seq := by
  classical
  refine ⟨valid, ?_⟩
  intro other otherValid
  by_cases identical : seq = other
  · exact Or.inl identical
  right
  have differs : ∃ index, seq index ≠ other index := Function.ne_iff.mp identical
  let spot := Nat.find differs
  have unequal : seq spot ≠ other spot := Nat.find_spec differs
  have before {index : ℕ} (early : index < spot) : seq index = other index := by
    by_contra mismatch
    exact Nat.find_min differs early mismatch
  refine ⟨spot, fun _ early => before early, ?_⟩
  by_cases zero : spot = 0
  · rw [zero, initial] at unequal ⊢
    have := otherValid.1 0
    omega
  obtain ⟨run, begins, ends⟩ := covers valid (spot-1)
  have afterRun := index_le_start valid run
  have earlyRun : run < spot := by omega
  have earlyStart : runStart seq run < spot := by omega
  have startup {index : ℕ} (early : index ≤ spot) : runStart seq index = runStart other index := by
    unfold runStart
    apply Finset.sum_congr rfl
    intro earlier member
    exact before ((Finset.mem_range.mp member).trans_le early)
  have align := startup (index := run) earlyRun.le
  have sizes := before earlyRun
  have base := before earlyStart
  rw [start_succ] at ends
  have stepSpot : spot = runStart seq run + 1 := by
    by_contra notFirst
    have interior : runStart seq run + 1 < spot := by omega
    have sameSlope : firstDifference seq (runStart seq run) = firstDifference other (runStart other run) := by
      simp only [firstDifference, ← align, before interior, base]
    have offset : spot-runStart seq run ≤ seq run := by omega
    have place : runStart seq run+(spot-runStart seq run)=spot := by omega
    have first := run_value valid run _ offset
    have second := run_value otherValid run (spot-runStart seq run) (sizes ▸ offset)
    rw [place, base, sameSlope] at first
    rw [← align, place] at second
    rw [← align] at first
    exact unequal (by exact_mod_cast first.trans second.symm)
  have newSlope : (other spot : ℤ) - seq (runStart seq run) = firstDifference other (runStart other run) := by
    rw [firstDifference, ← align, base, ← stepSpot]
  have previous : 0 < run → (other spot : ℤ) - seq (runStart seq run) ≠ firstDifference seq (runStart seq (run-1)) := by
    intro nonzero
    have oldAlign := startup (index := run-1) (by omega)
    have oldEarly := start_strict valid (by omega : run-1 < run)
    have priorSlope : firstDifference seq (runStart seq (run-1)) = firstDifference other (runStart other (run-1)) := by
      simp only [firstDifference, ← oldAlign, before (by omega : runStart seq (run-1)+1 < spot),
        before (by omega : runStart seq (run-1) < spot)]
    have distinct := (otherValid.2 (run-1)).2
    rw [show run-1+1=run by omega] at distinct
    exact fun equal => distinct (newSlope.symm.trans (equal.trans priorSlope))
  have endpoint : 1 ≤ (seq (runStart seq run) : ℤ) + (seq run : ℤ) * ((other spot : ℤ) - seq (runStart seq run)) := by
    rw [newSlope, base, sizes, align, ← run_value otherValid run (other run) le_rfl]
    exact_mod_cast otherValid.1 _
  have lower := minimal run (other spot) previous endpoint
  rw [← stepSpot] at lower
  exact lt_of_le_of_ne lower unequal

theorem greedy_word_exists : ∃ seq, IsA380317 seq ∧ GreedyRuns seq ∧
    seq 0 = 1 ∧ seq 1 = 1 ∧ ∀ run, slope seq run ≤ 1 := by
  obtain ⟨seq, valid, initial, unitRise, minimal⟩ := optimal_exists
  have bound₁ := minimal 0 1 (by omega) (by simp [runStart, initial])
  have first : seq 1 = 1 := by
    have upper : seq 1 ≤ 1 := by simpa [runStart] using bound₁
    exact le_antisymm upper (valid.1 1)
  refine ⟨seq, optimal_is_canonical valid initial minimal, ?_, initial, first, unitRise⟩
  intro run
  refine ⟨(valid.2 run).2, ?_⟩
  intro candidate distinct endpoint
  let i := run+1
  let b := seq (runStart seq i)
  have pos : 0 < b := valid.1 _
  have widthNat := valid.1 i
  have width : (1 : ℤ) ≤ seq i := by exact_mod_cast widthNat
  change 0 ≤ (b : ℤ) - 1 + (seq i : ℤ) * candidate at endpoint
  have safe : 0 ≤ (b : ℤ) + candidate := by
    by_cases sign : 0 ≤ candidate
    · have : (0 : ℤ) ≤ b := by positivity
      omega
    · have product : (seq i : ℤ) * candidate ≤ candidate := by
        simpa using mul_le_mul_of_nonpos_right width (by omega : candidate ≤ 0)
      omega
  let next := ((b : ℤ) + candidate).toNat
  have nextValue : (next : ℤ) = (b : ℤ) + candidate := Int.toNat_of_nonneg safe
  have delta : (next : ℤ) - seq (runStart seq i) = candidate := by
    change (next : ℤ) - b = candidate
    omega
  have le := minimal i next (by
    intro _
    rw [delta, show i-1 = run by rfl]
    exact distinct) (by rw [delta]; change 1 ≤ (b : ℤ) + (seq i : ℤ) * candidate; omega)
  have leInt : (seq (runStart seq i+1) : ℤ) ≤ next := by exact_mod_cast le
  change (seq (runStart seq i+1) : ℤ) - b ≤ candidate
  omega

theorem word_peak_reset {seq : ℕ → ℕ} {bound run : ℕ}
    (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    (bounded : ∀ i, seq i ≤ bound) (cap : 4 ≤ bound) (prior : 0 < run)
    (width₀ : seq run = bound - 2) (width₁ : seq (run+1) = bound - 1)
    (width₂ : seq (run+2) = bound) :
    height seq run = 1 ∧ height seq (run+1) = (bound : ℤ)-1 ∧
    height seq (run+2) = 0 ∧ height seq (run+3) = 0 ∧
    slope seq (run-1) = 0 ∧ slope seq run = 1 ∧
    slope seq (run+1) = -1 ∧ slope seq (run+2) = 0 := by
  have limit (i : ℕ) : 0 ≤ height seq i ∧ height seq i ≤ (bound : ℤ)-1 := by
    have lo := valid.1 (runStart seq i)
    have hi := bounded (runStart seq i)
    unfold height
    omega
  have update (i : ℕ) : height seq (i+1) = height seq i + (seq i : ℤ) * slope seq i := by
    have h := run_value valid i (seq i) le_rfl
    rw [← start_succ] at h
    unfold height slope
    omega
  have width₀Int : (seq run : ℤ) = (bound : ℤ)-2 := by omega
  have width₁Int : (seq (run+1) : ℤ) = (bound : ℤ)-1 := by omega
  have width₂Int : (seq (run+2) : ℤ) = bound := by omega
  have g₀ := greedy (run-1)
  rw [show run-1+1=run by omega, width₀Int] at g₀
  have g₂ := greedy (run+1)
  rw [show run+1+1=run+2 by omega, width₂Int] at g₂
  have peakNotFlat (i : ℕ) (flat : slope seq i = 0) : height seq i ≠ (bound : ℤ)-1 := by
    intro h
    have top : seq (runStart seq i) = bound := by unfold height at h; omega
    have next := no_consecutive_maxima valid bounded top
    change (seq (runStart seq i+1) : ℤ) - seq (runStart seq i) = 0 at flat
    exact next (by omega)
  apply peak_reset (by omega : (4 : ℤ) ≤ bound) (limit run) (limit (run+1))
    (limit (run+2)) (limit (run+3)) (by simpa only [width₀Int] using update run)
    (by simpa only [width₁Int] using update (run+1))
    (by simpa only [width₂Int] using update (run+2)) g₀ g₂ ?_ (peakNotFlat (run+2))
  intro flat
  have h := update run
  rw [flat, mul_zero, add_zero] at h
  rw [h]
  exact peakNotFlat run flat

/-- A first visit to a global maximum of at least five occurs at the end of a
    rising run, and its final three terms are consecutive heights. -/
theorem first_maximum_has_triple {seq : ℕ → ℕ} {bound : ℕ}
    (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    (initial : seq 0 = 1) (unitRise : ∀ i, slope seq i ≤ 1)
    (bounded : ∀ i, seq i ≤ bound) (cap : 5 ≤ bound)
    (attains : ∃ i, seq i = bound) :
    ∃ i, 0 < i ∧ seq i = bound-2 ∧ seq (i+1) = bound-1 ∧ seq (i+2) = bound := by
  classical
  let top := Nat.find attains
  have atTop : seq top = bound := Nat.find_spec attains
  have positiveTop : 0 < top := by
    by_contra h
    have z : top = 0 := by omega
    rw [z, initial] at atTop
    omega
  have belowTop : seq (top-1) < bound := by
    refine lt_of_le_of_ne (bounded _) ?_
    exact Nat.find_min attains (by omega : top-1 < top)
  obtain ⟨run, starts, ends⟩ := covers valid (top-1)
  have up : slope seq run = 1 := by
    have d := inside_difference valid starts ends
    change (seq (top-1+1) : ℤ) - seq (top-1) = slope seq run at d
    rw [show top-1+1=top by omega, atTop] at d
    have le := unitRise run
    omega
  have endpoint : top = runStart seq (run+1) := by
    by_contra h
    have interior : top < runStart seq (run+1) := by omega
    have d := inside_difference valid (by omega : runStart seq run ≤ top) interior
    change (seq (top+1) : ℤ) - seq top = slope seq run at d
    have upper := bounded (top+1)
    omega
  have topValue := run_value valid run (seq run) le_rfl
  rw [← start_succ, ← endpoint, atTop] at topValue
  change (bound : ℤ) = seq (runStart seq run) + (seq run : ℤ) * slope seq run at topValue
  rw [up, mul_one] at topValue
  have positiveRun : 0 < run := by
    by_contra h
    have z : run = 0 := by omega
    rw [z, show runStart seq 0 = 0 by simp [runStart], initial] at topValue
    norm_num at topValue
    omega
  have g := greedy (run-1)
  rw [show run-1+1=run by omega] at g
  have lowStart : height seq run < seq run := by
    by_contra h
    have priorFlat : slope seq (run-1) = 0 := by
      by_contra nonzero
      have lo := valid.1 (runStart seq run)
      have smaller := g.2 0 (Ne.symm nonzero) (by unfold height; omega)
      omega
    have smaller := g.2 (-1) (by omega) (by nlinarith)
    omega
  have long : 3 ≤ seq run := by unfold height at lowStart; omega
  have topEq : top = runStart seq run + seq run := endpoint.trans (start_succ seq run)
  have before₂ := run_value valid run (seq run-2) (by omega)
  have before₁ := run_value valid run (seq run-1) (by omega)
  change (seq (runStart seq run+(seq run-2)) : ℤ) = _ + _ * slope seq run at before₂
  change (seq (runStart seq run+(seq run-1)) : ℤ) = _ + _ * slope seq run at before₁
  rw [up, mul_one] at before₂ before₁
  rw [show runStart seq run+(seq run-2)=top-2 by omega] at before₂
  rw [show runStart seq run+(seq run-1)=top-1 by omega] at before₁
  refine ⟨top-2, by omega, by omega, ?_, ?_⟩
  · rw [show top-2+1=top-1 by omega]
    omega
  · rwa [show top-2+2=top by omega]

theorem reaches_six {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq)
    (greedy : GreedyRuns seq) (initial : seq 0 = 1) (first : seq 1 = 1) : seq 15 = 6 := by
  have slopeIs (run width : ℕ) (x previous candidate : ℤ)
      (len : seq (run+1) = width) (base : height seq (run+1) = x)
      (prev : slope seq run = previous) (feasible : 0 ≤ x + (width : ℤ) * candidate)
      (optimal : Greedy x width previous candidate) :
      slope seq (run+1) = candidate := by
    have actual := greedy run
    rw [len, base, prev] at actual
    have endpoint := run_value valid (run+1) width (by omega)
    have positive := valid.1 (runStart seq (run+1) + width)
    change (seq (runStart seq (run+1) + width) : ℤ) =
      seq (runStart seq (run+1)) + (width : ℤ) * slope seq (run+1) at endpoint
    unfold height at base
    exact le_antisymm (actual.2 _ optimal.1 feasible) (optimal.2 _ actual.1 (by omega))
  have h₀ : runStart seq 0 = 0 := by simp [runStart]
  have h₁ : runStart seq 1 = 1 := by simpa [h₀, initial] using start_succ seq 0
  have d₀ : slope seq 0 = 0 := by simp [slope, firstDifference, h₀, initial, first]
  have d₁ : slope seq 1 = 1 := by
    apply slopeIs 0 1 0 0 1 first (by simp [height, h₁, first]) d₀ (by decide)
    constructor <;> omega
  have value (run offset : ℕ) (inside : offset ≤ seq run) :
      (seq (runStart seq run+offset) : ℤ) =
        seq (runStart seq run) + (offset : ℤ) * slope seq run := run_value valid run offset inside
  have a₂ : seq 2 = 2 := by
    have v := value 1 1 (by omega)
    rw [h₁, first, d₁] at v
    norm_num at v
    omega
  have h₂ : runStart seq 2 = 2 := by simpa [h₁, first] using start_succ seq 1
  have d₂ : slope seq 2 = 0 := by
    apply slopeIs 1 2 1 1 0 a₂ (by simp [height, h₂, a₂]) d₁ (by decide)
    constructor <;> omega
  have a₃ : seq 3 = 2 := by
    have v := value 2 1 (by omega)
    rw [h₂, a₂, d₂] at v
    norm_num at v
    omega
  have a₄ : seq 4 = 2 := by
    have v := value 2 2 (by omega)
    rw [h₂, a₂, d₂] at v
    norm_num at v
    omega
  have h₃ : runStart seq 3 = 4 := by simpa [h₂, a₂] using start_succ seq 2
  have d₃ : slope seq 3 = 1 := by
    apply slopeIs 2 2 1 0 1 a₃ (by simp [height, h₃, a₄]) d₂ (by decide)
    constructor <;> omega
  have a₅ : seq 5 = 3 := by
    have v := value 3 1 (by omega)
    rw [h₃, a₄, d₃] at v
    norm_num at v
    omega
  have a₆ : seq 6 = 4 := by
    have v := value 3 2 (by omega)
    rw [h₃, a₄, d₃] at v
    norm_num at v
    omega
  have h₄ : runStart seq 4 = 6 := by simpa [h₃, a₃] using start_succ seq 3
  have d₄ : slope seq 4 = -1 := by
    apply slopeIs 3 2 3 1 (-1) a₄ (by simp [height, h₄, a₆]) d₃ (by decide)
    constructor <;> omega
  have a₈ : seq 8 = 2 := by
    have v := value 4 2 (by omega)
    rw [h₄, a₆, d₄] at v
    norm_num at v
    omega
  have h₅ : runStart seq 5 = 8 := by simpa [h₄, a₄] using start_succ seq 4
  have d₅ : slope seq 5 = 0 := by
    apply slopeIs 4 3 1 (-1) 0 a₅ (by simp [height, h₅, a₈]) d₄ (by decide)
    constructor <;> omega
  have a₁₁ : seq 11 = 2 := by
    have v := value 5 3 (by omega)
    rw [h₅, a₈, d₅] at v
    norm_num at v
    omega
  have h₆ : runStart seq 6 = 11 := by simpa [h₅, a₅] using start_succ seq 5
  have d₆ : slope seq 6 = 1 := by
    apply slopeIs 5 4 1 0 1 a₆ (by simp [height, h₆, a₁₁]) d₅ (by decide)
    constructor <;> omega
  have v := value 6 4 (by omega)
  rw [h₆, a₁₁, d₆] at v
  norm_num at v
  omega

end A380317

namespace A380317

abbrev RunState := ℤ × ℤ

/-- The first entry is the height minus one, and the second is the last slope. -/
def advanceRun (width : ℕ) (state : RunState) : RunState :=
  let least := -(state.1 / (width : ℤ))
  let chosen := if least = state.2 then least + 1 else least
  (state.1 + (width : ℤ) * chosen, chosen)

theorem advance_spec (width : ℕ) (positive : 0 < width) (state : RunState) :
    0 ≤ (advanceRun width state).1 ∧
    Greedy state.1 width state.2 (advanceRun width state).2 := by
  obtain ⟨height, previous⟩ := state
  have length : (0 : ℤ) < width := by exact_mod_cast positive
  have rem₀ := Int.emod_nonneg height (by omega : (width : ℤ) ≠ 0)
  have rem₁ : height % (width : ℤ) < width := Int.emod_lt_of_pos _ length
  have split := Int.emod_add_mul_ediv height (width : ℤ)
  set least := -(height / (width : ℤ)) with hl
  have atLeast : height + (width : ℤ) * least = height % (width : ℤ) := by
    rw [hl, mul_neg]
    linarith
  have belowLeast {trial : ℤ} (safe : 0 ≤ height + (width : ℤ) * trial) : least ≤ trial := by
    by_contra h
    have mul := mul_le_mul_of_nonneg_left (show trial ≤ least-1 by omega) length.le
    rw [mul_sub, mul_one] at mul
    omega
  change 0 ≤ height + (width : ℤ) * (if least = previous then least+1 else least) ∧
    Greedy height width previous (if least = previous then least+1 else least)
  by_cases eq : least = previous
  · simp only [if_pos eq, mul_add, mul_one]
    refine ⟨by omega, by omega, ?_⟩
    intro trial distinct safe
    have := belowLeast safe
    omega
  · simp only [if_neg eq]
    exact ⟨by omega, eq, fun _ _ safe => belowLeast safe⟩

theorem advance_as {width : ℕ} (positive : 0 < width) {height previous chosen : ℤ}
    (distinct : chosen ≠ previous) (feasible : 0 ≤ height + (width : ℤ) * chosen)
    (minimal : height + (width : ℤ) * (chosen-1) < 0 ∨
      (chosen-1 = previous ∧ height + (width : ℤ) * (chosen-2) < 0)) :
    advanceRun width (height, previous) = (height + (width : ℤ) * chosen, chosen) := by
  obtain ⟨safe, greedy⟩ := advance_spec width positive (height, previous)
  have stepHeight : (advanceRun width (height, previous)).1 =
      height + (width : ℤ) * (advanceRun width (height, previous)).2 := rfl
  have upper := greedy.2 chosen distinct feasible
  have lower : chosen ≤ (advanceRun width (height, previous)).2 := by
    by_contra h
    let actual := (advanceRun width (height, previous)).2
    have forbidden := greedy.1
    change actual ≠ previous at forbidden
    rw [stepHeight] at safe
    change 0 ≤ height + (width : ℤ) * actual at safe
    change ¬chosen ≤ actual at h
    have w : (0 : ℤ) ≤ width := by positivity
    rcases minimal with early | ⟨same, early⟩
    · have low := mul_le_mul_of_nonneg_left (show actual ≤ chosen-1 by omega) w
      omega
    · have low := mul_le_mul_of_nonneg_left (show actual ≤ chosen-2 by omega) w
      omega
  have eq := le_antisymm upper lower
  exact Prod.ext (by rw [stepHeight, eq]) eq

def ramp (first : ℕ) (initial : RunState) (width : ℕ) : RunState :=
  Nat.rec initial (fun index state => advanceRun (index+first) state) (width-first)

abbrev ascending := ramp 2

theorem ramp_next {first : ℕ} (initial : RunState) {width : ℕ} (h : first ≤ width) :
    ramp first initial (width+1) = advanceRun width (ramp first initial width) := by
  unfold ramp
  rw [show width+1-first = (width-first)+1 by omega]
  change advanceRun (width-first+first) _ = advanceRun width _
  rw [show width-first+first = width by omega]

theorem ascending_next (initial : RunState) {width : ℕ} (h : 2 ≤ width) :
    ascending initial (width+1) = advanceRun width (ascending initial width) := by
  exact ramp_next initial h

private theorem kick_next_two {first : ℕ} (initial : RunState) {n : ℕ} (minWidth : 2 ≤ first) (hn : first ≤ n)
    (kick : ramp first initial n = (0, 0)) :
    ramp first initial (n+1) = ((n : ℤ), 1) ∧ ramp first initial (n+2) = ((n : ℤ), 0) := by
  have rise := advance_as (width := n) (by omega) (height := 0) (previous := 0) (chosen := 1)
    (by decide) (by positivity) (Or.inr ⟨by decide, by push_cast; omega⟩)
  have one : ramp first initial (n+1) = ((n : ℤ), 1) := by
    rw [ramp_next _ hn, kick, rise]
    simp
  have second := advance_as (width := n+1) (by omega) (height := (n : ℤ)) (previous := 1) (chosen := 0)
    (by decide) (by simp) (Or.inl (by push_cast; omega))
  have two : ramp first initial (n+2) = ((n : ℤ), 0) := by
    rw [show n+2=n+1+1 by omega, ramp_next _ (by omega), one, second]
    simp
  exact ⟨one, two⟩

private theorem ramp_block {first : ℕ} (initial : RunState) {n j : ℕ} (minWidth : 2 ≤ first) (hn : first ≤ n) (hj : j < n)
    (start : ramp first initial (n+2+3*j) = ((n : ℤ)-j, 0)) :
    ramp first initial (n+3+3*j) = (((2*n+2+2*j : ℕ) : ℤ), 1) ∧
    ramp first initial (n+4+3*j) = ((n : ℤ)-j-1, -1) ∧
    ramp first initial (n+2+3*(j+1)) = ((n : ℤ)-(j+1 : ℕ), 0) := by
  have rise := advance_as (width := n+2+3*j) (by omega)
    (height := (n : ℤ)-j) (previous := 0) (chosen := 1)
    (by decide) (by push_cast; omega) (Or.inr ⟨by decide, by push_cast; omega⟩)
  have high : ramp first initial (n+3+3*j) = (((2*n+2+2*j : ℕ) : ℤ), 1) := by
    rw [show n+3+3*j = (n+2+3*j)+1 by omega, ramp_next _ (by omega), start, rise]
    congr 1
    push_cast
    omega
  have drop := advance_as (width := n+3+3*j) (by omega)
    (height := ((2*n+2+2*j : ℕ) : ℤ)) (previous := 1) (chosen := -1)
    (by decide) (by push_cast; omega) (Or.inl (by push_cast; omega))
  have low : ramp first initial (n+4+3*j) = ((n : ℤ)-j-1, -1) := by
    rw [show n+4+3*j = (n+3+3*j)+1 by omega, ramp_next _ (by omega), high, drop]
    congr 1
    push_cast
    omega
  have flat := advance_as (width := n+4+3*j) (by omega)
    (height := (n : ℤ)-j-1) (previous := -1) (chosen := 0)
    (by decide) (by push_cast; omega) (Or.inr ⟨by decide, by push_cast; omega⟩)
  have rest : ramp first initial (n+2+3*(j+1)) = ((n : ℤ)-(j+1 : ℕ), 0) := by
    rw [show n+2+3*(j+1) = (n+4+3*j)+1 by omega, ramp_next _ (by omega), low, flat]
    congr 1
    push_cast
    omega
  exact ⟨high, low, rest⟩

private theorem between_kicks {first : ℕ} (initial : RunState) {n : ℕ} (minWidth : 2 ≤ first) (hn : first ≤ n)
    (kick : ramp first initial n = (0, 0)) (j : ℕ) (hj : j ≤ n) :
    ramp first initial (n+2+3*j) = ((n : ℤ)-j, 0) := by
  induction j with
  | zero => simpa using (kick_next_two initial minWidth hn kick).2
  | succ j ih => exact (ramp_block initial minWidth hn (by omega) (ih (by omega))).2.2

private theorem repeat_kick {first : ℕ} (initial : RunState) {n : ℕ} (minWidth : 2 ≤ first) (hn : first ≤ n)
    (kick : ramp first initial n = (0, 0)) :
    ramp first initial (4*n+2) = (0, 0) := by
  have h := between_kicks initial minWidth hn kick n le_rfl
  simpa only [show n+2+3*n=4*n+2 by omega, sub_self] using h

private theorem unique_low (initial : RunState) {n width : ℕ} (hn : 2 ≤ n)
    (kick : ascending initial n = (0, 0)) (after : n ≤ width) (before : width < 4*n+2)
    (one : ascending initial width = (1, 0)) : width = 4*n-1 := by
  change ramp 2 initial n = (0,0) at kick
  change ramp 2 initial width = (1,0) at one
  have late : n+2 ≤ width := by
    by_contra h
    have split : width = n ∨ width = n+1 := by omega
    rcases split with equal | equal
    · rw [equal, kick] at one
      cases one
    · rw [equal, (kick_next_two initial (by decide : 2 ≤ 2) hn kick).1] at one
      have eq := congrArg Prod.snd one
      norm_num at eq
  let j := (width-(n+2))/3
  have bound : j < n := by dsimp [j]; omega
  have h := between_kicks initial (by decide : 2 ≤ 2) hn kick j bound.le
  have casesWidth : width = n+2+3*j ∨ width = n+3+3*j ∨ width = n+4+3*j := by
    dsimp [j]
    omega
  rcases casesWidth with case₀ | case₁ | case₂
  · rw [case₀, h] at one
    have eq := congrArg Prod.fst one
    simp only at eq
    omega
  · rw [case₁, (ramp_block initial (by decide : 2 ≤ 2) hn bound h).1] at one
    have eq := congrArg Prod.snd one
    norm_num at eq
  · rw [case₂, (ramp_block initial (by decide : 2 ≤ 2) hn bound h).2.1] at one
    have eq := congrArg Prod.snd one
    norm_num at eq

def kickWidth (seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | index+1 => 4 * kickWidth seed index + 2

theorem kick_formula (seed index : ℕ) : 3 * kickWidth seed index + 2 = (3*seed+2) * 4^index := by
  induction index with
  | zero => simp [kickWidth]
  | succ index ih => rw [kickWidth, pow_succ, ← Nat.mul_assoc, ← ih]; omega

theorem kick_ge (seed index : ℕ) : seed ≤ kickWidth seed index := by
  induction index with
  | zero => rfl
  | succ i ih => simp only [kickWidth]; omega

theorem kick_state {first seed : ℕ} {initial : RunState} (lower : 2 ≤ first) (start : first ≤ seed)
    (reset : ramp first initial seed = (0,0)) (i : ℕ) : ramp first initial (kickWidth seed i) = (0,0) := by
  induction i with
  | zero => exact reset
  | succ i ih =>
      have within := start.trans (kick_ge seed i)
      exact repeat_kick initial lower within ih

theorem crest {first seed : ℕ} {initial : RunState} (lower : 2 ≤ first) (start : first ≤ seed)
    (reset : ramp first initial seed = (0,0)) (i j : ℕ) (inside : j < kickWidth seed i) :
    ramp first initial (kickWidth seed i+3+3*j) = (((2*kickWidth seed i+2+2*j : ℕ) : ℤ),1) := by
  have within := start.trans (kick_ge seed i)
  have atKick := kick_state lower start reset i
  exact (ramp_block initial lower within inside (between_kicks initial lower within atKick j inside.le)).1

theorem ascending_one {initial : RunState} {seed width : ℕ}
    (positive : 2 ≤ seed) (seedState : ascending initial seed = (0, 0))
    (after : seed ≤ width) (one : ascending initial width = (1, 0)) :
    ∃ index, width = 4 * kickWidth seed index - 1 := by
  have atKick (index : ℕ) : 2 ≤ kickWidth seed index ∧
      ascending initial (kickWidth seed index) = (0, 0) := by
    induction index with
    | zero => exact ⟨positive, seedState⟩
    | succ index ih =>
        constructor
        · simp only [kickWidth]; omega
        · exact repeat_kick initial (by decide : 2 ≤ 2) ih.1 ih.2
  have grows : StrictMono (kickWidth seed) := strictMono_nat_of_lt_succ fun index => by simp [kickWidth]; omega
  have above : ∃ index, width < kickWidth seed index := by
    have atleast (index : ℕ) : index ≤ kickWidth seed index := by
      induction index with
      | zero => omega
      | succ index ih =>
          have step : kickWidth seed index < kickWidth seed (index+1) := grows (Nat.lt_succ_self index)
          omega
    exact ⟨width+1, (Nat.lt_succ_self width).trans_le (atleast _)⟩
  let stop := Nat.find above
  have before := Nat.find_spec above
  have pos : 0 < stop := by
    by_contra h
    rw [show Nat.find above=0 by change stop=0; omega, kickWidth] at before
    omega
  have last : kickWidth seed (stop-1) ≤ width := Nat.le_of_not_gt (Nat.find_min above (by omega))
  have next : width < 4 * kickWidth seed (stop-1) + 2 := by
    change width < kickWidth seed ((stop-1)+1)
    rwa [show stop-1+1=stop by omega]
  exact ⟨stop-1, unique_low initial (atKick _).1 (atKick _).2 last next one⟩

end A380317

namespace A380317

open OMA.S_oeis_a380317 A380317.Source

def priorState (seq : ℕ → ℕ) (run : ℕ) : RunState := (height seq run, slope seq (run-1))

theorem word_advance {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    {run : ℕ} (pos : 0 < run) :
    priorState seq (run+1) = advanceRun (seq run) (priorState seq run) := by
  have actual := greedy (run-1)
  rw [show run-1+1=run by omega] at actual
  obtain ⟨safe, optimal⟩ := advance_spec (seq run) (valid.1 run) (priorState seq run)
  let result := advanceRun (seq run) (priorState seq run)
  have result_height : result.1 = height seq run + (seq run : ℤ) * result.2 := rfl
  have value := run_value valid run (seq run) le_rfl
  rw [← start_succ] at value
  have nextHeight : height seq (run+1) = height seq run + (seq run : ℤ) * slope seq run := by
    unfold height slope
    omega
  have positive := valid.1 (runStart seq (run+1))
  have nextSafe : 0 ≤ height seq (run+1) := by unfold height; omega
  have eq : slope seq run = result.2 := le_antisymm
    (actual.2 _ optimal.1 (by simpa only [← result_height] using safe))
    (optimal.2 _ actual.1 (by
      change 0 ≤ height seq run + (seq run : ℤ) * slope seq run
      rwa [← nextHeight]))
  refine Prod.ext ?_ ?_
  · change height seq (run+1) = result.1
    rw [nextHeight, eq, result_height]
  · change slope seq (run+1-1) = result.2
    simpa using eq

/-- A hypothetical maximum forces a block of `M+1` ones followed by `2,3,...,M`. -/
theorem forced_full_ramp {seq : ℕ → ℕ} {bound : ℕ}
    (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    (initial : seq 0 = 1) (unitRise : ∀ i, slope seq i ≤ 1)
    (bounded : ∀ i, seq i ≤ bound) (cap : 5 ≤ bound) (attains : ∃ i, seq i = bound) :
    ∃ p, 0 < p ∧ (∀ offset ≤ bound, seq (p+offset) = 1) ∧
      ∀ offset < bound, seq (p+bound+offset) = 1+offset := by
  obtain ⟨i, pos, width₀, width₁, width₂⟩ :=
    first_maximum_has_triple valid greedy initial unitRise bounded cap attains
  obtain ⟨base, summit, _, _, _, rise, fall, _⟩ :=
    word_peak_reset valid greedy bounded (by omega) pos width₀ width₁ width₂
  let j := runStart seq i + (bound-4)
  have after := index_le_start valid i
  have jpos : 0 < j := by dsimp [j]; omega
  have cell (r offset : ℕ) (within : offset ≤ seq r) :
      (seq (runStart seq r+offset) : ℤ) = height seq r + 1 + (offset : ℤ) * slope seq r := by
    have v := run_value valid r offset within
    unfold height slope
    omega
  have topRamp (offset : ℕ) (small : offset ≤ 2) : seq (j+offset) = bound-2+offset := by
    have v := cell i (bound-4+offset) (by omega)
    rw [base, rise, mul_one,
      show runStart seq i+(bound-4+offset)=j+offset by dsimp [j]; omega] at v
    omega
  have nextWidth : seq (j+3) = bound-1 := by
    have v := cell (i+1) 1 (by omega)
    rw [summit, fall, start_succ seq i, width₀,
      show runStart seq i+(bound-2)+1=j+3 by dsimp [j]; omega] at v
    norm_num at v
    omega
  have jw₀ : seq j = bound-2 := by simpa using topRamp 0 (by omega)
  have jw₁ : seq (j+1) = bound-1 := by have := topRamp 1 (by omega); omega
  have jw₂ : seq (j+2) = bound := by have := topRamp 2 (by omega); omega
  obtain ⟨_, _, one, oneAfter, _, _, _, flat⟩ :=
    word_peak_reset valid greedy bounded (by omega) jpos jw₀ jw₁ jw₂
  let p := runStart seq (j+2)
  have jj := index_le_start valid (j+2)
  have move := word_advance valid greedy (by omega : 0 < j+3)
  have start : priorState seq (j+3) = (0, 0) := by
    simp [priorState, oneAfter, flat]
  have next := advance_as (width := bound-1) (by omega) (height := 0) (previous := 0) (chosen := 1)
    (by decide) (by positivity) (Or.inr ⟨by decide, by push_cast; omega⟩)
  rw [nextWidth, start, next] at move
  have rising : slope seq (j+3) = 1 := by
    simpa [priorState] using congrArg Prod.snd move
  refine ⟨p, by dsimp [p]; omega, ?_, ?_⟩
  · intro offset small
    have v := cell (j+2) offset (by omega)
    rw [one, flat, mul_zero] at v
    dsimp [p]
    omega
  · intro offset small
    have v := cell (j+3) offset (by omega)
    rw [oneAfter, rising, mul_one, show j+3=j+2+1 by omega, start_succ, jw₂] at v
    dsimp [p]
    omega

abbrev OnePhase (state : RunState) : Prop :=
  state = (0,0) ∨ state = (1,1) ∨ state = (0,-1)

private theorem ones_stable {state : RunState} (phase : OnePhase state) :
    OnePhase (advanceRun 1 state) := by
  rcases phase with rfl | rfl | rfl <;> decide

private theorem ones_reset (state : RunState) :
    OnePhase (advanceRun 1 (advanceRun 1 (advanceRun 1 state))) := by
  obtain ⟨value, slope⟩ := state
  have first : advanceRun 1 (value, slope) = (1,1-value) ∨
      advanceRun 1 (value, slope) = (0,-value) := by
    by_cases same : -value = slope
    · left
      simp [advanceRun, same]
      omega
    · right
      simp [advanceRun, same]
  rcases first with one | zero
  · rw [one]
    by_cases same : (-1 : ℤ) = 1 - value
    · have step : advanceRun 1 (1, 1-value) = (1,0) := by
        have eq : value = 2 := by omega
        subst value
        decide
      rw [step]
      decide
    · have step : advanceRun 1 (1, 1-value) = (0,-1) := by simp [advanceRun, same]
      exact step ▸ ones_stable (by decide : OnePhase (0,-1))
  · rw [zero]
    by_cases same : (0 : ℤ) = -value
    · have step : advanceRun 1 (0, -value) = (1,1) := by
        have eq : value = 0 := by omega
        subst value
        decide
      exact step ▸ ones_stable (by decide : OnePhase (1,1))
    · have step : advanceRun 1 (0, -value) = (0,0) := by simp [advanceRun, same]
      exact step ▸ ones_stable (by decide : OnePhase (0,0))

private theorem plateau_phase {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    {p : ℕ} (pos : 0 < p) {count : ℕ} (long : 3 ≤ count)
    (plateau : ∀ offset < count, seq (p+offset) = 1) : OnePhase (priorState seq (p+count)) := by
  have move (i : ℕ) (small : i < count) : priorState seq (p+i+1) = advanceRun 1 (priorState seq (p+i)) := by
    simpa only [plateau i small] using word_advance valid greedy (by omega : 0 < p+i)
  have phase : OnePhase (priorState seq (p+3)) := by
    have h₁ := move 0 (by omega)
    have h₂ := move 1 (by omega)
    have h₃ := move 2 (by omega)
    simp only [Nat.add_zero] at h₁
    rw [show p+3=p+2+1 by omega, h₃, ← show p+1+1=p+2 by omega, h₂, h₁]
    exact ones_reset _
  have step (n : ℕ) (small : 3+n ≤ count) : OnePhase (priorState seq (p+(3+n))) := by
    induction n with
    | zero => exact phase
    | succ n ih =>
        rw [show p+(3+(n+1))=p+(3+n)+1 by omega, move (3+n) (by omega)]
        exact ones_stable (ih (by omega))
  simpa only [show 3+(count-3)=count by omega] using step (count-3) (by omega)

private theorem seed_of_phase {start : RunState} (phase : OnePhase start) {width : ℕ} (wide : 4 ≤ width)
    (one : ascending start width = (1,0)) :
    ∃ seed, (seed = 2 ∨ seed = 3 ∨ seed = 6) ∧ seed ≤ width ∧ ascending start seed = (0,0) := by
  rcases phase with rfl | rfl | rfl
  · exact ⟨2, Or.inl rfl, by omega, by decide⟩
  · have late : 6 ≤ width := by
      by_contra h
      have eq : width=4 ∨ width=5 := by omega
      rcases eq with rfl | rfl
      · exact (by decide : ascending (1,1) 4 ≠ (1,0)) one
      · exact (by decide : ascending (1,1) 5 ≠ (1,0)) one
    exact ⟨6, Or.inr (Or.inr rfl), late, by decide⟩
  · exact ⟨3, Or.inr (Or.inl rfl), by omega, by decide⟩

/-- Each possible largest value `M ≥ 6` obeys one of three geometric progressions. -/
theorem cap_is_sparse {seq : ℕ → ℕ} {cap : ℕ} (canonical : IsA380317 seq) (large : 6 ≤ cap)
    (bounded : ∀ i, seq i ≤ cap) (attains : ∃ i, seq i = cap) :
    ∃ e : ℕ, 0 < e ∧ (3*cap+5 = 8*4^e ∨ 3*cap+5 = 11*4^e ∨ 3*cap+5 = 20*4^e) := by
  obtain ⟨optimal, earliest, greedy, initial, _, slopes⟩ := greedy_word_exists
  have eq := canonical_unique canonical earliest
  subst seq
  obtain ⟨p, pos, plateau, ramp⟩ :=
    forced_full_ramp earliest.1 greedy initial slopes bounded (by omega) attains
  let t := p+cap+1
  let start := priorState optimal t
  have phase : OnePhase start := by
    change OnePhase (priorState optimal (p+(cap+1)))
    exact plateau_phase earliest.1 greedy pos (by omega) (fun offset less => plateau offset (by omega))
  have lengths (width : ℕ) (lo : 2 ≤ width) (hi : width ≤ cap) : optimal (t+(width-2)) = width := by
    have term := ramp (width-1) (by omega)
    rw [show p+cap+(width-1)=t+(width-2) by dsimp [t]; omega] at term
    omega
  have states (step : ℕ) (small : step+2 ≤ cap) :
      priorState optimal (t+step) = ascending start (step+2) := by
    induction step with
    | zero => rfl
    | succ step ih =>
        rw [show t+(step+1)=t+step+1 by omega, word_advance earliest.1 greedy (by dsimp [t]; omega),
          show step+1+2=step+2+1 by omega, ascending_next _ (by omega), ih (by omega)]
        congr 1
        simpa using lengths (step+2) (by omega) (by omega)
  let run := t+(cap-4)
  have w₀ : optimal run = cap-2 := by
    change optimal (t+(cap-4)) = cap-2
    rw [show cap-4=cap-2-2 by omega]
    exact lengths _ (by omega) (by omega)
  have w₁ : optimal (run+1) = cap-1 := by
    change optimal (t+(cap-4)+1) = cap-1
    rw [show t+(cap-4)+1=t+(cap-1-2) by omega]
    exact lengths _ (by omega) (by omega)
  have w₂ : optimal (run+2) = cap := by
    change optimal (t+(cap-4)+2) = cap
    rw [show t+(cap-4)+2=t+(cap-2) by omega]
    exact lengths _ (by omega) (by omega)
  obtain ⟨one, _, _, _, flat, _, _, _⟩ := word_peak_reset earliest.1 greedy bounded
    (by omega) (by dsimp [run, t]; omega) w₀ w₁ w₂
  have low : ascending start (cap-2) = (1,0) := by
    have alignment := states (cap-4) (by omega)
    rw [show cap-4+2=cap-2 by omega] at alignment
    rw [← alignment]
    exact Prod.ext one flat
  obtain ⟨seed, choices, later, ready⟩ := seed_of_phase phase (by omega) low
  have lowSeed : 2 ≤ seed := by rcases choices with rfl | rfl | rfl <;> omega
  obtain ⟨index, width⟩ := ascending_one lowSeed ready later low
  refine ⟨index+1, by omega, ?_⟩
  have nLarge : 2 ≤ kickWidth seed index := by
    induction index with
    | zero => exact lowSeed
    | succ index ih => simp only [kickWidth]; omega
  have formula : 3*cap+5 = (3*seed+2)*4^(index+1) := by
    rw [pow_succ, ← Nat.mul_assoc, ← kick_formula]
    omega
  rcases choices with rfl | rfl | rfl
  · exact Or.inl formula
  · exact Or.inr (Or.inl formula)
  · exact Or.inr (Or.inr formula)


end A380317

namespace A380317

/-- Read `count` consecutive descending widths starting at `first`. -/
def down (first : ℕ) (initial : RunState) (count : ℕ) : RunState :=
  Nat.rec initial (fun j state => advanceRun (first-j) state) count

theorem down_succ (first count : ℕ) (initial : RunState) :
    down first initial (count+1) = advanceRun (first-count) (down first initial count) := rfl

theorem down_add (first a b : ℕ) (initial : RunState) :
    down first initial (a+b) = down (first-a) (down first initial a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [show a+(b+1)=a+b+1 by omega, down_succ, ih, down_succ]
      congr 1
      omega

def downThrough (first last : ℕ) (initial : RunState) : RunState :=
  down first initial (first+1-last)

private theorem down_split {first next last : ℕ} {initial result : RunState}
    (chronological : next ≤ first) (contains : last ≤ next+1)
    (skip : down first initial (first-next) = result) :
    downThrough first last initial = downThrough next last result := by
  unfold downThrough
  rw [show first+1-last=(first-next)+(next+1-last) by omega, down_add, skip,
    show first-(first-next)=next by omega]

private theorem down_triple (w x : ℕ) (wide : x+3 < w) :
    down w ((x : ℤ),0) 3 = (((x+1 : ℕ) : ℤ),0) := by
  have rise := advance_as (width := w) (by omega) (height := (x : ℤ)) (previous := 0) (chosen := 1)
    (by decide) (by omega) (Or.inr ⟨by decide, by push_cast; omega⟩)
  have fall := advance_as (width := w-1) (by omega) (height := (x : ℤ)+(w : ℤ))
    (previous := 1) (chosen := -1) (by decide) (by omega) (Or.inl (by push_cast; omega))
  have none := advance_as (width := w-2) (by omega) (height := ((x+1 : ℕ) : ℤ))
    (previous := -1) (chosen := 0) (by decide) (by omega)
    (Or.inl (by push_cast; omega))
  have endFall : (x : ℤ)+(w : ℤ)+(↑(w-1) : ℤ)*(-1) = ((x+1 : ℕ) : ℤ) := by
    push_cast
    omega
  rw [show (3 : ℕ)=2+1 by decide, down_succ, show (2 : ℕ)=1+1 by decide, down_succ]
  change advanceRun (w-2) (advanceRun (w-1) (advanceRun w ((x : ℤ), 0))) = _
  rw [rise, mul_one, fall, endFall, none, mul_zero, add_zero]

theorem down_bulk {first r q : ℕ} (enough : r+4*q ≤ first) :
    down first ((r : ℤ),0) (3*q) = (((r+q : ℕ) : ℤ),0) := by
  induction q with
  | zero => simp [down]
  | succ q ih =>
      have earlier := ih (by omega)
      rw [show 3*(q+1)=3*q+3 by omega, down_add, earlier]
      apply down_triple
      omega

private theorem turn₀ {x : ℕ} (big : 3 ≤ x) :
    down x ((x : ℤ),0) 2 = (0,0) := by
  have fall := advance_as (width := x) (by omega) (height := (x : ℤ)) (previous := 0) (chosen := -1)
    (by decide) (by omega) (Or.inl (by omega))
  have flat := advance_as (width := x-1) (by omega) (height := 0) (previous := -1) (chosen := 0)
    (by decide) (by simp) (Or.inl (by push_cast; omega))
  change advanceRun (x-1) (advanceRun x ((x : ℤ),0)) = _
  rw [fall, mul_neg_one, add_neg_cancel, flat]
  simp

private theorem turn₁ {x : ℕ} (big : 3 ≤ x) :
    down (x+1) ((x : ℤ),0) 3 = (1,0) := by
  have rise := advance_as (width := x+1) (by omega) (height := (x : ℤ)) (previous := 0) (chosen := 1)
    (by decide) (by push_cast; omega) (Or.inr ⟨by decide, by push_cast; omega⟩)
  have fall := advance_as (width := x) (by omega) (height := (2*(x : ℤ)+1)) (previous := 1) (chosen := -2)
    (by decide) (by omega) (Or.inl (by omega))
  have flat := advance_as (width := x-1) (by omega) (height := 1) (previous := -2) (chosen := 0)
    (by decide) (by simp) (Or.inl (by push_cast; omega))
  have a : (x : ℤ)+(↑(x+1):ℤ)*1 = 2*(x : ℤ)+1 := by push_cast; omega
  have b : 2*(x : ℤ)+1+(x : ℤ)*(-2) = 1 := by omega
  change advanceRun (x+1-2) (advanceRun (x+1-1) (advanceRun (x+1) ((x : ℤ),0))) = _
  rw [show x+1-2=x-1 by omega, show x+1-1=x by omega, rise, a, fall, b, flat]
  simp

private theorem turn₂ {x : ℕ} (big : 3 ≤ x) :
    down (x+2) ((x : ℤ),0) 3 = (0,0) := by
  have rise := advance_as (width := x+2) (by omega) (height := (x : ℤ)) (previous := 0) (chosen := 1)
    (by decide) (by push_cast; omega) (Or.inr ⟨by decide, by push_cast; omega⟩)
  have fall := advance_as (width := x+1) (by omega) (height := (2*(x : ℤ)+2)) (previous := 1) (chosen := -2)
    (by decide) (by push_cast; omega) (Or.inl (by push_cast; omega))
  have flat := advance_as (width := x) (by omega) (height := 0) (previous := -2) (chosen := 0)
    (by decide) (by simp) (Or.inl (by omega))
  have a : (x : ℤ)+(↑(x+2):ℤ)*1 = 2*(x : ℤ)+2 := by push_cast; omega
  have b : 2*(x : ℤ)+2+(↑(x+1):ℤ)*(-2) = 0 := by push_cast; omega
  change advanceRun (x+2-2) (advanceRun (x+2-1) (advanceRun (x+2) ((x : ℤ),0))) = _
  rw [show x+2-2=x by omega, show x+2-1=x+1 by omega, rise, a, fall, b, flat]
  simp

private theorem turn₃ {x : ℕ} (big : 3 ≤ x) :
    down (x+3) ((x : ℤ),0) 5 = (1,0) := by
  have rise := advance_as (width := x+3) (by omega) (height := (x : ℤ)) (previous := 0) (chosen := 1)
    (by decide) (by push_cast; omega) (Or.inr ⟨by decide, by push_cast; omega⟩)
  have fall := advance_as (width := x+2) (by omega) (height := (2*(x : ℤ)+3)) (previous := 1) (chosen := -1)
    (by decide) (by push_cast; omega) (Or.inl (by push_cast; omega))
  have flat := advance_as (width := x+1) (by omega) (height := (x : ℤ)+1) (previous := -1) (chosen := 0)
    (by decide) (by omega) (Or.inr ⟨by decide, by push_cast; omega⟩)
  have fall' := advance_as (width := x) (by omega) (height := (x : ℤ)+1) (previous := 0) (chosen := -1)
    (by decide) (by omega) (Or.inl (by omega))
  have flat' := advance_as (width := x-1) (by omega) (height := 1) (previous := -1) (chosen := 0)
    (by decide) (by simp) (Or.inl (by push_cast; omega))
  have a : (x : ℤ)+(↑(x+3):ℤ)*1 = 2*(x : ℤ)+3 := by push_cast; omega
  have b : 2*(x : ℤ)+3+(↑(x+2):ℤ)*(-1) = (x : ℤ)+1 := by push_cast; omega
  have c : (x : ℤ)+1+(x : ℤ)*(-1) = 1 := by omega
  change advanceRun (x+3-4) (advanceRun (x+3-3) (advanceRun (x+3-2)
    (advanceRun (x+3-1) (advanceRun (x+3) ((x : ℤ),0))))) = _
  rw [show x+3-4=x-1 by omega, show x+3-3=x by omega,
    show x+3-2=x+1 by omega, show x+3-1=x+2 by omega,
    rise, a, fall, b, flat, mul_zero, add_zero, fall', c, flat']
  simp

theorem down_contract₀ {q last : ℕ} (large : 3 ≤ q) (before : last ≤ q-1) :
    downThrough (4*q) last (0,0) = downThrough (q-2) last (0,0) := by
  apply down_split (by omega) (by omega)
  have bulk : down (4*q) (0,0) (3*q) = (↑q,0) := by
    simpa using down_bulk (first := 4*q) (r := 0) (q := q) (by omega)
  rw [show 4*q-(q-2)=3*q+2 by omega, down_add, bulk]
  simpa only [Nat.zero_add, show 4*q-3*q=q by omega] using turn₀ large

theorem down_contract₁ {q last : ℕ} (large : 3 ≤ q) (before : last ≤ q-1) :
    downThrough (4*q+1) last (0,0) = downThrough (q-2) last (1,0) := by
  apply down_split (by omega) (by omega)
  have bulk : down (4*q+1) (0,0) (3*q) = (↑q,0) := by
    simpa using down_bulk (first := 4*q+1) (r := 0) (q := q) (by omega)
  rw [show 4*q+1-(q-2)=3*q+3 by omega, down_add, bulk]
  simpa only [Nat.zero_add, show 4*q+1-3*q=q+1 by omega] using turn₁ large

theorem down_contract₃ {q last : ℕ} (large : 3 ≤ q) (before : last ≤ q-1) :
    downThrough (4*q) last (1,0) = downThrough (q-2) last (1,0) := by
  apply down_split (by omega) (by omega)
  have bulk : down (4*q) (1,0) (3*(q-1)) = (↑q,0) := by
    simpa only [show 1+(q-1)=q by omega, Nat.cast_one] using
      down_bulk (first := 4*q) (r := 1) (q := q-1) (by omega)
  rw [show 4*q-(q-2)=3*(q-1)+5 by omega, down_add, bulk]
  simpa only [show 4*q-3*(q-1)=q+3 by omega] using turn₃ large

theorem down_contract_second {q last : ℕ} (large : 4 ≤ q) (before : last ≤ q) :
    downThrough (4*q-2) last (↑(4*q : ℕ),1) = downThrough (q-1) last (0,0) := by
  have fall := advance_as (width := 4*q-2) (by omega) (height := (↑(4*q : ℕ):ℤ))
    (previous := 1) (chosen := -1) (by decide) (by push_cast; omega) (Or.inl (by push_cast; omega))
  have flat := advance_as (width := 4*q-3) (by omega) (height := 2) (previous := -1) (chosen := 0)
    (by decide) (by simp) (Or.inl (by push_cast; omega))
  have early : down (4*q-2) (↑(4*q : ℕ),1) 2 = (2,0) := by
    change advanceRun (4*q-2-1) (advanceRun (4*q-2) (↑(4*q : ℕ),1)) = _
    rw [show 4*q-2-1=4*q-3 by omega, fall]
    have h : (↑(4*q : ℕ):ℤ) + (↑(4*q-2 : ℕ):ℤ)*(-1) = 2 := by push_cast; omega
    rw [h, flat]; simp
  apply down_split (by omega) (by omega)
  have bulk : down (4*q-4) (2,0) (3*(q-2)) = (↑q,0) := by
    simpa only [show 2+(q-2)=q by omega, Nat.cast_ofNat] using
      down_bulk (first := 4*q-4) (r := 2) (q := q-2) (by omega)
  rw [show 4*q-2-(q-1)=2+(3*(q-2)+3) by omega, down_add, early,
    show 4*q-2-2=4*q-4 by omega, down_add, bulk]
  simpa only [show 4*q-4-3*(q-2)=q+2 by omega] using turn₂ (by omega : 3 ≤ q)

def family (root : ℕ) : ℕ → ℕ
  | 0 => root
  | e+1 => 4 * family root e + 5

theorem family_formula (root e : ℕ) : 3 * family root e + 5 = (3*root+5)*4^e := by
  induction e with
  | zero => simp [family]
  | succ e ih => rw [family, pow_succ, ← Nat.mul_assoc, ← ih]; omega

theorem family_ge (root e : ℕ) : root ≤ family root e := by
  induction e with
  | zero => rfl
  | succ e ih => simp only [family]; omega

theorem family_mod3 (root e : ℕ) : family root e % 3 = (root+2*e)%3 := by
  induction e with
  | zero => simp [family]
  | succ e ih => simp only [family]; omega

theorem first_descent {root : ℕ} (big : 9 ≤ root) (e : ℕ) :
    downThrough (family root e-1) 3 (0,0) = downThrough (root-1) 3 (0,0) := by
  induction e with
  | zero => rfl
  | succ e ih =>
      have size := family_ge root e
      simp only [family]
      rw [show 4*family root e+5-1=4*(family root e+1) by omega,
        down_contract₀ (q := family root e+1) (by omega) (by omega),
        show family root e+1-2=family root e-1 by omega, ih]

private theorem final_descent {root : ℕ} (big : 9 ≤ root) (e : ℕ) :
    downThrough (family root e-1) 4 (1,0) = downThrough (root-1) 4 (1,0) := by
  induction e with
  | zero => rfl
  | succ e ih =>
      have size := family_ge root e
      simp only [family]
      rw [show 4*family root e+5-1=4*(family root e+1) by omega,
        down_contract₃ (q := family root e+1) (by omega) (by omega),
        show family root e+1-2=family root e-1 by omega, ih]

theorem second_descent {root : ℕ} (big : 9 ≤ root) (e : ℕ) :
    downThrough (family root (e+2)-3) 4 (↑(family root (e+2)-1),1) =
      downThrough (root-1) 4 (1,0) := by
  let m := family root (e+1)
  let q := m+1
  have size := family_ge root (e+1)
  have size' := family_ge root e
  have M : family root (e+2) = 4*q+1 := by change 4*m+5 = 4*q+1; dsimp [q]; omega
  rw [M, show 4*q+1-3=4*q-2 by omega, show 4*q+1-1=4*q by omega,
    down_contract_second (q := q) (by dsimp [q, m]; omega) (by dsimp [q, m]; omega),
    show q-1=m by rfl]
  have mForm : m=4*(family root e+1)+1 := by dsimp [m, family]; omega
  rw [mForm, down_contract₁ (q := family root e+1) (by omega) (by omega),
    show family root e+1-2=family root e-1 by omega, final_descent big e]

end A380317

namespace A380317

open OMA.S_oeis_a380317 A380317.Source

theorem value_in_run {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (run offset : ℕ)
    (inside : offset ≤ seq run) : (seq (runStart seq run+offset) : ℤ) =
      height seq run + 1 + (offset : ℤ)*slope seq run := by
  have v := run_value valid run offset inside
  unfold height slope
  omega

/-- We index the start of a suffix one term after the peak. -/
def ResetBefore (seq : ℕ → ℕ) (bound start : ℕ) : Prop :=
  4 ≤ start ∧ seq (start-3) = bound-2 ∧ seq (start-2) = bound-1 ∧ seq (start-1) = bound

theorem reset_state {seq : ℕ → ℕ} {bound start : ℕ} (valid : HasOwnRunLengths seq)
    (greedy : GreedyRuns seq) (bounded : ∀ i, seq i ≤ bound) (size : 4 ≤ bound)
    (reset : ResetBefore seq bound start) : priorState seq start = (0,0) := by
  obtain ⟨early, a, b, c⟩ := reset
  obtain ⟨_, _, _, after, _, _, _, flat⟩ := word_peak_reset valid greedy bounded size
    (by omega : 0 < start-3) a
    (by simpa only [show start-3+1=start-2 by omega] using b)
    (by simpa only [show start-3+2=start-1 by omega] using c)
  refine Prod.ext ?_ ?_
  · change height seq start = 0
    simpa only [show start-3+3=start by omega] using after
  · change slope seq (start-1) = 0
    simpa only [show start-3+2=start-1 by omega] using flat

theorem first_forced_descent {seq : ℕ → ℕ} {bound : ℕ}
    (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    (initial : seq 0 = 1) (unitRise : ∀ i, slope seq i ≤ 1)
    (bounded : ∀ i, seq i ≤ bound) (cap : 6 ≤ bound) (attains : ∃ i, seq i = bound) :
    ∃ start, ResetBefore seq bound start ∧ ∀ offset < bound-1, seq (start+offset) = bound-1-offset := by
  obtain ⟨i, pos, a, b, c⟩ :=
    first_maximum_has_triple valid greedy initial unitRise bounded (by omega) attains
  obtain ⟨base, summit, _, _, _, rise, fall, _⟩ :=
    word_peak_reset valid greedy bounded (by omega) pos a b c
  let start := runStart seq (i+1)+1
  have endRise : runStart seq (i+1) = runStart seq i + (bound-2) := by rw [start_succ, a]
  have early : i ≤ runStart seq i := index_le_start valid i
  have topThree (offset : ℕ) (small : offset ≤ 2) : seq (start-3+offset) = bound-2+offset := by
    have v := value_in_run valid i (bound-4+offset) (by omega)
    rw [base, rise, mul_one,
      show runStart seq i+(bound-4+offset)=start-3+offset by dsimp [start]; omega] at v
    omega
  refine ⟨start, ⟨by dsimp [start]; omega, ?_, ?_, ?_⟩, ?_⟩
  · simpa using topThree 0 (by omega)
  · have h := topThree 1 (by omega)
    rwa [show start-3+1=start-2 by omega, show bound-2+1=bound-1 by omega] at h
  · have h := topThree 2 (by omega)
    rwa [show start-3+2=start-1 by omega, show bound-2+2=bound by omega] at h
  · intro offset small
    have v := value_in_run valid (i+1) (1+offset) (by omega)
    rw [summit, fall, show runStart seq (i+1)+(1+offset)=start+offset by dsimp [start]; omega] at v
    push_cast at v
    omega

/-- After reading a reset and its first width `M-1`, the emitted peak provides another reset. -/
theorem regenerate_peak {seq : ℕ → ℕ} {bound start : ℕ} (valid : HasOwnRunLengths seq)
    (greedy : GreedyRuns seq) (bounded : ∀ i, seq i ≤ bound) (cap : 6 ≤ bound)
    (reset : ResetBefore seq bound start) (width : seq start = bound-1) :
    ResetBefore seq bound (runStart seq (start+1)+1) ∧
      priorState seq (start+1) = (↑(bound-1 : ℕ),1) := by
  have pos : 0 < start := by have h := reset.1; omega
  have move := word_advance valid greedy pos
  have rising := advance_as (width := bound-1) (by omega) (height := 0) (previous := 0) (chosen := 1)
    (by decide) (by positivity) (Or.inr ⟨by decide, by push_cast; omega⟩)
  rw [reset_state valid greedy bounded (by omega) reset, width, rising] at move
  have a : slope seq start = 1 := by simpa [priorState] using congrArg Prod.snd move
  have b : height seq start = 0 := congrArg Prod.fst (reset_state valid greedy bounded (by omega) reset)
  let next := runStart seq (start+1)+1
  have endRise : runStart seq (start+1) = runStart seq start + (bound-1) := by rw [start_succ, width]
  have early := index_le_start valid start
  have peak (offset : ℕ) (small : offset ≤ 2) : seq (next-3+offset) = bound-2+offset := by
    have v := value_in_run valid start (bound-3+offset) (by omega)
    rw [a, b, mul_one, show runStart seq start+(bound-3+offset)=next-3+offset by dsimp [next]; omega] at v
    omega
  change ResetBefore seq bound next ∧ _
  refine ⟨⟨by dsimp [next]; omega, ?_, ?_, ?_⟩, by simpa using move⟩
  · simpa using peak 0 (by omega)
  · have h := peak 1 (by omega)
    rwa [show next-3+1=next-2 by omega, show bound-2+1=bound-1 by omega] at h
  · have h := peak 2 (by omega)
    rwa [show next-3+2=next-1 by omega, show bound-2+2=bound by omega] at h

theorem forced_seed {seq : ℕ → ℕ} {bound : ℕ}
    (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    (initial : seq 0 = 1) (unitRise : ∀ i, slope seq i ≤ 1)
    (bounded : ∀ i, seq i ≤ bound) (cap : 6 ≤ bound) (attains : ∃ i, seq i = bound) :
    ∃ start, ResetBefore seq bound start ∧ ∀ offset < bound-2, seq (start+offset) = bound-1-offset := by
  obtain ⟨start, reset, falling⟩ := first_forced_descent valid greedy initial unitRise bounded cap attains
  obtain ⟨repeated, peakState⟩ := regenerate_peak valid greedy bounded cap reset
    (by simpa using falling 0 (by omega))
  have w₂ : seq (start+1) = bound-2 := by have h := falling 1 (by omega); omega
  have next := word_advance valid greedy (by omega : 0 < start+1)
  have drop := advance_as (width := bound-2) (by omega) (height := (↑(bound-1 : ℕ) : ℤ))
    (previous := 1) (chosen := -1) (by decide) (by omega) (Or.inl (by push_cast; omega))
  rw [peakState, w₂, drop] at next
  have d : slope seq (start+1) = -1 := by simpa [priorState] using congrArg Prod.snd next
  have base : height seq (start+1) = (↑(bound-1 : ℕ):ℤ) := congrArg Prod.fst peakState
  refine ⟨runStart seq (start+1)+1, repeated, ?_⟩
  intro offset small
  have v := value_in_run valid (start+1) (1+offset) (by omega)
  rw [d, base, show runStart seq (start+1)+(1+offset)=runStart seq (start+1)+1+offset by omega] at v
  push_cast at v
  omega

end A380317

namespace A380317

open OMA.S_oeis_a380317 A380317.Source

/-- The six consecutive pieces of the suffix used by the two-ascent argument. -/
structure Blocks (seq : ℕ → ℕ) (m p : ℕ) : Prop where
  reset : ResetBefore seq m p
  down₁ : ∀ k < m-3, seq (p+k) = m-1-k
  twos : ∀ k < m-2, seq (p+(m-3)+k) = 2
  up₁ : ∀ k < m-4, seq (p+(2*m-5)+k) = 3+k
  down₂ : ∀ k < m-6, seq (p+(3*m-9)+k) = m-3-k
  threes : ∀ k < m-5, seq (p+(4*m-15)+k) = 3
  up₂ : ∀ k < m-7, seq (p+(5*m-20)+k) = 4+k

theorem forced_blocks {seq : ℕ → ℕ} {m : ℕ}
    (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq) (initial : seq 0 = 1)
    (upward : ∀ i, slope seq i ≤ 1) (bounded : ∀ i, seq i ≤ m)
    (large : 10 ≤ m) (attains : ∃ i, seq i = m) : ∃ p, Blocks seq m p := by
  obtain ⟨start, reset, falling⟩ := forced_seed valid greedy initial upward bounded (by omega) attains
  have early := reset.1
  let c (j : ℕ) := runStart seq (start+j)
  let a (j : ℕ) := priorState seq (start+j)
  have w (j : ℕ) (early : j ≤ 6) : seq (start+j) = m-1-j := falling j (by omega)
  have width (j : ℕ) (early : j ≤ 6) : c (j+1) = c j+(m-1-j) := by
    unfold c
    rw [show start+(j+1)=(start+j)+1 by omega, start_succ, w j early]
  have move (j : ℕ) (early₀ : j ≤ 6) : a (j+1) = advanceRun (m-1-j) (a j) := by
    unfold a
    rw [show start+(j+1)=(start+j)+1 by omega, word_advance valid greedy (by omega), w j early₀]
  obtain ⟨reset', state₁⟩ := regenerate_peak valid greedy bounded (by omega) reset
    (by simpa using w 0 (by omega))
  change a 1 = _ at state₁
  have state₂ : a 2 = (1,-1) := by
    rw [show (2:ℕ)=1+1 by decide, move 1 (by omega), state₁]
    have drop := advance_as (width := m-2) (by omega) (height := (↑(m-1 : ℕ):ℤ))
      (previous := 1) (chosen := -1) (by decide) (by omega) (Or.inl (by push_cast; omega))
    rw [show m-1-1=m-2 by omega, drop]
    congr 1
    omega
  have state₃ : a 3 = (1,0) := by
    rw [show (3:ℕ)=2+1 by decide, move 2 (by omega), state₂]
    have flat := advance_as (width := m-3) (by omega) (height := 1)
      (previous := -1) (chosen := 0) (by decide) (by simp) (Or.inl (by push_cast; omega))
    rw [show m-1-2=m-3 by omega, flat]
    simp
  have state₄ : a 4 = (↑(m-3 : ℕ),1) := by
    rw [show (4:ℕ)=3+1 by decide, move 3 (by omega), state₃]
    have climb := advance_as (width := m-4) (by omega) (height := 1)
      (previous := 0) (chosen := 1) (by decide) (by positivity) (Or.inr ⟨by decide, by push_cast; omega⟩)
    rw [show m-1-3=m-4 by omega, climb]
    congr 1
    omega
  have state₅ : a 5 = (2,-1) := by
    rw [show (5:ℕ)=4+1 by decide, move 4 (by omega), state₄]
    have drop := advance_as (width := m-5) (by omega) (height := (↑(m-3 : ℕ):ℤ))
      (previous := 1) (chosen := -1) (by decide) (by omega) (Or.inl (by push_cast; omega))
    rw [show m-1-4=m-5 by omega, drop]
    congr 1
    omega
  have state₆ : a 6 = (2,0) := by
    rw [show (6:ℕ)=5+1 by decide, move 5 (by omega), state₅]
    have flat := advance_as (width := m-6) (by omega) (height := 2)
      (previous := -1) (chosen := 0) (by decide) (by simp) (Or.inl (by push_cast; omega))
    rw [show m-1-5=m-6 by omega, flat]
    simp
  have state₇ : a 7 = (↑(m-5 : ℕ),1) := by
    rw [show (7:ℕ)=6+1 by decide, move 6 (by omega), state₆]
    have climb := advance_as (width := m-7) (by omega) (height := 2)
      (previous := 0) (chosen := 1) (by decide) (by positivity) (Or.inr ⟨by decide, by push_cast; omega⟩)
    rw [show m-1-6=m-7 by omega, climb]
    congr 1
    omega
  have cell (j offset : ℕ) (early₀ : j ≤ 6) (short : offset ≤ m-1-j) :
      (seq (c j+offset) : ℤ) = (a j).1+1+(offset : ℤ)*(a (j+1)).2 := by
    have v := value_in_run valid (start+j) offset (by rw [w j early₀]; exact short)
    simpa only [a, c, priorState, show start+(j+1)-1=start+j by omega] using v
  let p := c 1+1
  have c₂ : c 2 = p+(m-3) := by
    have h : c 2 = c 1+(m-1-1) := width 1 (by omega)
    dsimp [p]
    omega
  have c₃ : c 3+1 = p+(2*m-5) := by have h : c 3 = c 2+(m-1-2) := width 2 (by omega); omega
  have c₄ : c 4+1 = p+(3*m-9) := by have h : c 4 = c 3+(m-1-3) := width 3 (by omega); omega
  have c₅ : c 5 = p+(4*m-15) := by have h : c 5 = c 4+(m-1-4) := width 4 (by omega); omega
  have c₆ : c 6+1 = p+(5*m-20) := by have h : c 6 = c 5+(m-1-5) := width 5 (by omega); omega
  refine ⟨p, ⟨reset', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k short
    have v := cell 1 (k+1) (by omega) (by omega)
    rw [state₁, state₂, show c 1+(k+1)=p+k by dsimp [p]; omega] at v
    simp only [mul_neg_one] at v
    omega
  · intro k short
    have v := cell 2 k (by omega) (by omega)
    rw [state₂, state₃, c₂] at v
    simp at v
    omega
  · intro k short
    have v := cell 3 (k+1) (by omega) (by omega)
    rw [state₃, state₄, show c 3+(k+1)=p+(2*m-5)+k by omega] at v
    simp only [mul_one] at v
    omega
  · intro k short
    have v := cell 4 (k+1) (by omega) (by omega)
    rw [state₄, state₅, show c 4+(k+1)=p+(3*m-9)+k by omega] at v
    simp only [mul_neg_one] at v
    omega
  · intro k short
    have v := cell 5 k (by omega) (by omega)
    rw [state₅, state₆, c₅] at v
    simp at v
    omega
  · intro k short
    have v := cell 6 (k+1) (by omega) (by omega)
    rw [state₆, state₇, show c 6+(k+1)=p+(5*m-20)+k by omega] at v
    simp only [mul_one] at v
    omega

end A380317

namespace A380317

open OMA.S_oeis_a380317 A380317.Source

def WordAt (seq : ℕ → ℕ) (index : ℕ) (word : List ℕ) : Prop :=
  ∀ i, (within : i < word.length) → seq (index+i) = word[i]

namespace WordAt

theorem cons_first {seq : ℕ → ℕ} {index head : ℕ} {tail : List ℕ}
    (whereAt : WordAt seq index (head::tail)) : seq index = head := by
  exact whereAt 0 (by simp)

theorem cons_tail {seq : ℕ → ℕ} {index head : ℕ} {tail : List ℕ}
    (whereAt : WordAt seq index (head::tail)) : WordAt seq (index+1) tail := by
  intro i within
  have found := whereAt (i+1) (by simp; omega)
  change seq (index+(i+1)) = tail[i] at found
  simpa only [show index+(i+1)=index+1+i by omega] using found

theorem append {seq : ℕ → ℕ} {index : ℕ} {first second : List ℕ}
    (left : WordAt seq index first) (right : WordAt seq (index+first.length) second) :
    WordAt seq index (first++second) := by
  intro i within
  by_cases early : i < first.length
  · rw [List.getElem_append_left early]
    exact left i early
  · have late : i-first.length < second.length := by simp at within; omega
    rw [List.getElem_append_right (by omega)]
    simpa only [show index+first.length+(i-first.length)=index+i by omega] using right _ late

theorem take {seq : ℕ → ℕ} {index : ℕ} {word : List ℕ}
    (origin : WordAt seq index word) (k : ℕ) : WordAt seq index (word.take k) := by
  intro i within
  rw [List.getElem_take]
  exact origin _ (by simp at within; omega)

theorem drop {seq : ℕ → ℕ} {index : ℕ} {word : List ℕ}
    (origin : WordAt seq index word) (k : ℕ) : WordAt seq (index+k) (word.drop k) := by
  intro i within
  rw [List.getElem_drop]
  simpa only [Nat.add_assoc] using origin (k+i) (by simp at within; omega)

end WordAt

def emitRun (state : RunState) (width : ℕ) : List ℕ :=
  let slope := (advanceRun width state).2
  (List.range width).map fun i => (state.1+1+((i+1 : ℕ) : ℤ)*slope).toNat

def emit (state : RunState) : List ℕ → List ℕ
  | [] => []
  | width :: widths => emitRun state width ++ emit (advanceRun width state) widths

theorem emit_occurs {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    {run : ℕ} {widths : List ℕ} (pos : 0 < run) (input : WordAt seq run widths) :
    WordAt seq (runStart seq run+1) (emit (priorState seq run) widths) := by
  induction widths generalizing run with
  | nil => simp [WordAt, emit]
  | cons width rest ih =>
    have len : seq run = width := input.cons_first
    have next := word_advance valid greedy pos
    rw [len] at next
    have slopeEq : slope seq run = (advanceRun width (priorState seq run)).2 := by
      simpa only [priorState, Prod.snd, Nat.add_sub_cancel] using congrArg Prod.snd next
    have piece : WordAt seq (runStart seq run+1) (emitRun (priorState seq run) width) := by
      intro i within
      simp only [emitRun, List.length_map, List.length_range] at within
      have cell := value_in_run valid run (i+1) (by omega)
      rw [slopeEq] at cell
      simp only [emitRun, List.getElem_map, List.getElem_range]
      change seq (runStart seq run+1+i) =
        (height seq run+1+((i+1 : ℕ) : ℤ)*(advanceRun width (priorState seq run)).2).toNat
      rw [← cell, Int.toNat_natCast, show runStart seq run+(i+1)=runStart seq run+1+i by omega]
    have restAt := ih (by omega : 0 < run+1) input.cons_tail
    have boundary : runStart seq (run+1)+1 =
        runStart seq run+1+(emitRun (priorState seq run) width).length := by
      rw [start_succ, len]
      simp [emitRun]
      omega
    rw [boundary, next] at restAt
    exact piece.append restAt

def exceeds (cap : ℕ) (state : RunState) : List ℕ → Bool
  | [] => false
  | width::tail =>
      let next := advanceRun width state
      decide ((cap : ℤ) ≤ next.1) || exceeds cap next tail

theorem no_excess {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    {cap run : ℕ} {widths : List ℕ} (bounded : ∀ i, seq i ≤ cap) (pos : 0 < run)
    (occurs : WordAt seq run widths) : exceeds cap (priorState seq run) widths = false := by
  induction widths generalizing run with
  | nil => rfl
  | cons width rest ih =>
    have w := occurs.cons_first
    have next := word_advance valid greedy pos
    rw [w] at next
    have high := bounded (runStart seq (run+1))
    have safe : ¬(cap : ℤ) ≤ (priorState seq (run+1)).1 := by unfold priorState height; omega
    rw [next] at safe
    have tail := ih (by omega : 0 < run+1) occurs.cons_tail
    rw [next] at tail
    simp [exceeds, safe, tail]

def regenerate (cap : ℕ) (word : List ℕ) : List ℕ :=
  ((emit (0,0) word).drop (cap-1)).take 1024

theorem regenerated_occurs {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    {cap run : ℕ} {word : List ℕ} (large : 6 ≤ cap) (bounded : ∀ i, seq i ≤ cap)
    (reset : ResetBefore seq cap run) (occurs : WordAt seq run word)
    (head : word.head? = some (cap-1)) :
    ∃ r, ResetBefore seq cap r ∧ WordAt seq r (regenerate cap word) := by
  have enough := reset.1
  have width : seq run = cap-1 := by
    cases word with
    | nil => simp at head
    | cons a tail => simpa [occurs.cons_first] using head
  have first := emit_occurs valid greedy (by omega : 0 < run) occurs
  rw [reset_state valid greedy bounded (by omega) reset] at first
  have rest := (first.drop (cap-1)).take 1024
  have indexEq : runStart seq run+1+(cap-1)=runStart seq (run+1)+1 := by rw [start_succ, width]; omega
  rw [indexEq] at rest
  exact ⟨_, (regenerate_peak valid greedy bounded large reset width).1, rest⟩

def rejects (cap : ℕ) : ℕ → List ℕ → Bool
  | 0, widths => exceeds cap (0,0) widths
  | depth+1, widths => exceeds cap (0,0) widths ||
      (decide (widths.head? = some (cap-1)) && rejects cap depth (regenerate cap widths))

theorem no_rejection {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    {cap : ℕ} (large : 6 ≤ cap) (bounded : ∀ i, seq i ≤ cap) (depth : ℕ)
    {run : ℕ} {word : List ℕ} (reset : ResetBefore seq cap run) (occurs : WordAt seq run word) :
    rejects cap depth word = false := by
  have safe {r : ℕ} {input : List ℕ} (peak : ResetBefore seq cap r) (atPeak : WordAt seq r input) :
      exceeds cap (0,0) input = false := by
    have pos := peak.1
    have checked := no_excess valid greedy bounded (by omega : 0 < r) atPeak
    rwa [reset_state valid greedy bounded (by omega) peak] at checked
  induction depth generalizing run word with
  | zero => exact safe reset occurs
  | succ depth ih =>
    by_cases head : word.head? = some (cap-1)
    · obtain ⟨r, fresh, emitted⟩ := regenerated_occurs valid greedy large bounded reset occurs head
      simpa [rejects, safe reset occurs, head] using ih fresh emitted
    · simp [rejects, safe reset occurs, head]

def seedWord (cap : ℕ) : List ℕ := (List.range (cap-2)).map fun i => cap-1-i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem reject_six_fin :
    ∀ cap ∈ ([9,13,25,41,57,105] : List ℕ), rejects cap 2 (seedWord cap) = true := by
  intro cap member
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem exclude_six {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    (initial : seq 0 = 1) (unitRise : ∀ i, slope seq i ≤ 1) {cap : ℕ}
    (bounded : ∀ i, seq i ≤ cap) (large : 6 ≤ cap) (attains : ∃ i, seq i = cap)
    (listed : cap ∈ ([9,13,25,41,57,105] : List ℕ)) : False := by
  obtain ⟨r, reset, seed⟩ := forced_seed valid greedy initial unitRise bounded large attains
  have word : WordAt seq r (seedWord cap) := by
    intro i within
    simp only [seedWord, List.length_map, List.length_range] at within
    simpa [seedWord] using seed i within
  have safe := no_rejection valid greedy large bounded 2 reset word
  rw [reject_six_fin cap listed] at safe
  contradiction

end A380317

namespace A380317

open OMA.S_oeis_a380317 A380317.Source

def plateau (width : ℕ) (initial : RunState) (count : ℕ) : RunState :=
  Nat.rec initial (fun _ s => advanceRun width s) count

private theorem plateau_add (width a b : ℕ) (initial : RunState) :
    plateau width initial (a+b) = plateau width (plateau width initial a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change advanceRun width (plateau width initial (a+b)) = _
    rw [ih]
    rfl

private theorem plateau_period {width : ℕ} {initial : RunState}
    (cycle : plateau width initial 3 = initial) (count : ℕ) :
    plateau width initial count = plateau width initial (count%3) := by
  induction count using Nat.strong_induction_on with
  | h count ih =>
    by_cases tiny : count < 3
    · rw [Nat.mod_eq_of_lt tiny]
    · rw [show count=3+(count-3) by omega, plateau_add, cycle,
        ih (count-3) (by omega), show (3+(count-3))%3=(count-3)%3 by omega]

private theorem plateau_reduce {width : ℕ} {initial : RunState}
    (cycle : plateau width initial 6 = plateau width initial 3) {count : ℕ} (large : 3 ≤ count) :
    plateau width initial count = plateau width initial (3+count%3) := by
  have loop : plateau width (plateau width initial 3) 3 = plateau width initial 3 := by
    rw [← plateau_add]
    exact cycle
  calc
    plateau width initial count = plateau width (plateau width initial 3) (count-3) := by
      rw [← plateau_add, show 3+(count-3)=count by omega]
    _ = plateau width (plateau width initial 3) (count%3) := by
      rw [plateau_period loop, show (count-3)%3=count%3 by omega]
    _ = _ := (plateau_add width 3 (count%3) initial).symm

private theorem read_down {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    {p first count : ℕ} (positive : 0 < p) (input : ∀ i < count, seq (p+i) = first-i) :
    priorState seq (p+count) = down first (priorState seq p) count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [show p+(count+1)=p+count+1 by omega, word_advance valid greedy (by omega),
      input count (by omega), down_succ, ih (fun i small => input i (by omega))]

private theorem read_flat {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    {p width count : ℕ} (positive : 0 < p) (input : ∀ i < count, seq (p+i) = width) :
    priorState seq (p+count) = plateau width (priorState seq p) count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [show p+(count+1)=p+count+1 by omega, word_advance valid greedy (by omega),
      input count (by omega), ih (fun i small => input i (by omega))]
    rfl

private theorem read_up {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    {p first count : ℕ} (positive : 0 < p) (input : ∀ i < count, seq (p+i) = first+i)
    {i : ℕ} (within : i ≤ count) : priorState seq (p+i) = ramp first (priorState seq p) (first+i) := by
  induction i with
  | zero => simp [ramp]
  | succ i ih =>
    rw [show p+(i+1)=p+i+1 by omega, word_advance valid greedy (by omega),
      input i (by omega), show first+(i+1)=first+i+1 by omega,
      ramp_next _ (by omega), ih (by omega)]

def firstPhase (root residue : ℕ) : RunState :=
  match root, residue with
  | 9, 0 => (0,-1)
  | 9, 1 => (2,1)
  | 9, _ => (0,0)
  | 13, 0 => (2,1)
  | 13, 1 => (0,0)
  | 13, _ => (0,-1)
  | _, 0 => (3,1)
  | _, 1 => (1,0)
  | _, _ => (1,-1)

def secondPhase (root : ℕ) : RunState :=
  if root=9 then (0,0) else if root=13 then (1,-1) else (2,-1)

private theorem first_phases {root e : ℕ} (familyRoot : root=9 ∨ root=13 ∨ root=25) :
    plateau 2 (downThrough (root-1) 3 (0,0)) (family root e-2) = firstPhase root (e%3) := by
  have big : 9 ≤ root := by rcases familyRoot with rfl | rfl | rfl <;> decide
  have size := family_ge root e
  have mod := family_mod3 root e
  have residue : e%3=0 ∨ e%3=1 ∨ e%3=2 := by omega
  rcases familyRoot with rfl | rfl | rfl <;>
    rw [plateau_reduce (by decide : plateau 2 (downThrough (_-1) 3 (0,0)) 6 = _) (by omega)] <;>
    rcases residue with h | h | h <;> rw [h]
  · rw [show (family 9 e-2)%3=1 by omega]; decide
  · rw [show (family 9 e-2)%3=0 by omega]; decide
  · rw [show (family 9 e-2)%3=2 by omega]; decide
  · rw [show (family 13 e-2)%3=2 by omega]; decide
  · rw [show (family 13 e-2)%3=1 by omega]; decide
  · rw [show (family 13 e-2)%3=0 by omega]; decide
  · rw [show (family 25 e-2)%3=2 by omega]; decide
  · rw [show (family 25 e-2)%3=1 by omega]; decide
  · rw [show (family 25 e-2)%3=0 by omega]; decide

private theorem second_phases {root e : ℕ} (familyRoot : root=9 ∨ root=13 ∨ root=25) (residue : e%3=1) :
    plateau 3 (downThrough (root-1) 4 (1,0)) (family root e-5) = secondPhase root := by
  have big : 9 ≤ root := by rcases familyRoot with rfl | rfl | rfl <;> decide
  have size := family_ge root e
  have mod := family_mod3 root e
  rcases familyRoot with rfl | rfl | rfl <;>
    rw [plateau_reduce (by decide : plateau 3 (downThrough (_-1) 4 (1,0)) 6 = _) (by omega)]
  · rw [show (family 9 e-5)%3=0 by omega]; decide
  · rw [show (family 13 e-5)%3=1 by omega]; decide
  · rw [show (family 25 e-5)%3=1 by omega]; decide

private theorem first_endpoint {root e : ℕ} (familyRoot : root=9 ∨ root=13 ∨ root=25)
    (large : 2 ≤ e) : ramp 3 (firstPhase root 1) (family root e-1) = (↑(family root e-1 : ℕ),1) := by
  have size := family_ge root e
  rcases familyRoot with rfl | rfl | rfl
  · let n := kickWidth 10 (e-1)
    have formula := kick_formula 10 (e-1)
    have familyEq := family_formula 9 e
    conv at familyEq => rhs; rw [show e=e-1+1 by omega, pow_succ]
    have eq : family 9 e = 4*n+1 := by dsimp [n]; omega
    have largeKick := kick_ge 10 (e-1)
    have h := crest (first := 3) (seed := 10) (initial := firstPhase 9 1) (by decide) (by decide)
      (by decide) (e-1) (n-1) (by dsimp [n]; omega)
    change ramp 3 (firstPhase 9 1) (n+3+3*(n-1)) = (↑(2*n+2+2*(n-1) : ℕ),1) at h
    rwa [show n+3+3*(n-1)=family 9 e-1 by dsimp [n]; omega,
      show 2*n+2+2*(n-1)=family 9 e-1 by dsimp [n]; omega] at h
  · let n := kickWidth 3 e
    have formula := kick_formula 3 e
    have familyEq := family_formula 13 e
    have eq : family 13 e = 4*n+1 := by dsimp [n]; omega
    have largeKick := kick_ge 3 e
    have h := crest (first := 3) (seed := 3) (initial := firstPhase 13 1) (by decide) (by decide)
      (by decide) e (n-1) (by dsimp [n]; omega)
    change ramp 3 (firstPhase 13 1) (n+3+3*(n-1)) = (↑(2*n+2+2*(n-1) : ℕ),1) at h
    rwa [show n+3+3*(n-1)=family 13 e-1 by dsimp [n]; omega,
      show 2*n+2+2*(n-1)=family 13 e-1 by dsimp [n]; omega] at h
  · let n := kickWidth 6 e
    have formula := kick_formula 6 e
    have familyEq := family_formula 25 e
    have eq : family 25 e = 4*n+1 := by dsimp [n]; omega
    have largeKick := kick_ge 6 e
    have h := crest (first := 3) (seed := 6) (initial := firstPhase 25 1) (by decide) (by decide)
      (by decide) e (n-1) (by dsimp [n]; omega)
    change ramp 3 (firstPhase 25 1) (n+3+3*(n-1)) = (↑(2*n+2+2*(n-1) : ℕ),1) at h
    rwa [show n+3+3*(n-1)=family 25 e-1 by dsimp [n]; omega,
      show 2*n+2+2*(n-1)=family 25 e-1 by dsimp [n]; omega] at h

private def SafeRamp (low stop : ℕ) (state : RunState) (cap : ℕ) : Prop :=
  ∀ w, low ≤ w → w ≤ stop+1 → (ramp low state w).1 < (cap : ℤ)

private theorem from_actual_up {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    {cap p low count : ℕ} (bounded : ∀ i, seq i ≤ cap) (positive : 0 < p) (positiveLow : 0 < low)
    (input : ∀ i < count, seq (p+i) = low+i) :
    SafeRamp low (low+count-1) (priorState seq p) cap := by
  intro width earliest latest
  have eq := read_up valid greedy positive input (i := width-low) (by omega)
  rw [show low+(width-low)=width by omega] at eq
  have top := bounded (runStart seq (p+(width-low)))
  rw [← eq]
  unfold priorState height
  omega

private theorem storm {first seed index cap stop : ℕ} {state : RunState}
    (firstSize : 2 ≤ first) (seedSize : first ≤ seed) (kick : ramp first state seed = (0,0))
    (safe : SafeRamp first stop state cap) (j : ℕ) (inside : j < kickWidth seed index)
    (inTime : kickWidth seed index+2+3*j ≤ stop) (aboveCap : cap < 2*kickWidth seed index+3+2*j) : False := by
  have nBig := seedSize.trans (kick_ge seed index)
  have v := safe (kickWidth seed index+3+3*j) (by omega) (by omega)
  rw [crest firstSize seedSize kick index j inside] at v
  omega

private theorem storm_mid {first seed index cap d : ℕ} {state : RunState}
    (firstSize : 2 ≤ first) (seedSize : first ≤ seed) (kick : ramp first state seed = (0,0))
    (safe : SafeRamp first (cap-d) state cap) (odd : cap%2=1)
    (low : 2*kickWidth seed index+3 ≤ cap) (high : cap+2*d+1 ≤ 4*kickWidth seed index) : False := by
  let n := kickWidth seed index
  let j := (cap-(2*n+1))/2
  have nonempty : d ≤ cap := by
    -- In the applications `d` is 2 or 4 and `cap` is already large.
    by_contra impossible
    omega
  have lower : 2 ≤ n := firstSize.trans (seedSize.trans (kick_ge seed index))
  have high' : cap+2*d+1 ≤ 4*n := high
  have low' : 2*n+3 ≤ cap := low
  exact storm (index := index) firstSize seedSize kick safe j
    (by change j < n; dsimp [j]; omega)
    (by change n+2+3*j ≤ cap-d; dsimp [j]; omega)
    (by change cap < 2*n+3+2*j; dsimp [j]; omega)

private theorem storm_first {first seed index cap d : ℕ} {state : RunState}
    (firstSize : 2 ≤ first) (seedSize : first ≤ seed) (kick : ramp first state seed = (0,0))
    (safe : SafeRamp first (cap-d) state cap)
    (low : kickWidth seed index+2+d ≤ cap) (high : cap < 2*kickWidth seed index+3) : False := by
  have large := firstSize.trans (seedSize.trans (kick_ge seed index))
  exact storm (index := index) firstSize seedSize kick safe 0 (by omega) (by omega) (by omega)

theorem exclude_large {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq) (greedy : GreedyRuns seq)
    (initial : seq 0 = 1) (unitRise : ∀ i, slope seq i ≤ 1)
    {root e : ℕ} (familyRoot : root=9 ∨ root=13 ∨ root=25) (exponent : 2 ≤ e)
    (bounded : ∀ i, seq i ≤ family root e) (attains : ∃ i, seq i = family root e) : False := by
  let m := family root e
  have bigRoot : 9 ≤ root := by rcases familyRoot with rfl | rfl | rfl <;> decide
  have large : 10 ≤ m := by
    obtain ⟨k, hk⟩ : ∃ k, e=k+1 := ⟨e-1, by omega⟩
    have size := family_ge root k
    dsimp [m]
    rw [hk, family]
    omega
  have odd : m%2=1 := by
    obtain ⟨k, hk⟩ : ∃ k, e=k+1 := ⟨e-1, by omega⟩
    dsimp [m]
    rw [hk, family]
    omega
  have power : 16 ≤ (4 : ℕ)^e := by
    have positive : 0 < (4 : ℕ)^(e-2) := by positivity
    conv_rhs => rw [show e=(e-2)+2 by omega, pow_add]
    norm_num
    omega
  obtain ⟨p, blocks⟩ := forced_blocks valid greedy initial unitRise bounded large attains
  have pos := blocks.reset.1
  have firstDown := read_down valid greedy (by omega : 0 < p) blocks.down₁
  rw [reset_state valid greedy bounded (by omega) blocks.reset] at firstDown
  have beforeTwos : priorState seq (p+(m-3)) = downThrough (root-1) 3 (0,0) := by
    rw [firstDown, ← first_descent bigRoot e]
    unfold downThrough
    congr 1
  have afterTwos := read_flat valid greedy (by omega : 0 < p+(m-3)) blocks.twos
  rw [beforeTwos, show p+(m-3)+(m-2)=p+(2*m-5) by omega, first_phases familyRoot] at afterTwos
  have firstSafe : SafeRamp 3 (m-2) (firstPhase root (e%3)) m := by
    have actual := from_actual_up valid greedy bounded (by omega : 0 < p+(2*m-5)) (by decide) blocks.up₁
    rwa [afterTwos, show 3+(m-4)-1=m-2 by omega] at actual
  have secondSafe (residue : e%3=1) : SafeRamp 4 (m-4) (secondPhase root) m := by
    have afterUp := read_up valid greedy (by omega : 0 < p+(2*m-5)) blocks.up₁ (i := m-4) (by omega)
    rw [afterTwos, residue, show p+(2*m-5)+(m-4)=p+(3*m-9) by omega,
      show 3+(m-4)=m-1 by omega, first_endpoint familyRoot exponent] at afterUp
    have secondDown := read_down valid greedy (by omega : 0 < p+(3*m-9)) blocks.down₂
    rw [afterUp, show p+(3*m-9)+(m-6)=p+(4*m-15) by omega] at secondDown
    have afterDown : priorState seq (p+(4*m-15)) = downThrough (root-1) 4 (1,0) := by
      have eq : e = (e-2)+2 := by omega
      have descend := second_descent bigRoot (e-2)
      rw [← eq] at descend
      rw [secondDown, ← descend]
      unfold downThrough
      congr 1
    have afterThrees := read_flat valid greedy (by omega : 0 < p+(4*m-15)) blocks.threes
    rw [afterDown, show p+(4*m-15)+(m-5)=p+(5*m-20) by omega, second_phases familyRoot residue] at afterThrees
    have actual := from_actual_up valid greedy bounded (by omega : 0 < p+(5*m-20)) (by decide) blocks.up₂
    rwa [afterThrees, show 4+(m-7)-1=m-4 by omega] at actual
  have residue : e%3=0 ∨ e%3=1 ∨ e%3=2 := by omega
  rcases familyRoot with rfl | rfl | rfl
  · have formula : 3*m+5=32*4^e := family_formula 9 e
    rcases residue with zero | one | two
    · rw [zero] at firstSafe
      have h := kick_formula 4 e
      exact storm_mid (seed := 4) (index := e) (by decide) (by decide) (by decide) firstSafe odd
        (by omega) (by omega)
    · have h := kick_formula 4 e
      exact storm_mid (seed := 4) (index := e) (by decide) (by decide) (by decide) (secondSafe one) odd
        (by omega) (by omega)
    · rw [two] at firstSafe
      have h := kick_formula 3 e
      exact storm_mid (seed := 3) (index := e) (by decide) (by decide) (by decide) firstSafe odd
        (by omega) (by omega)
  · have formula : 3*m+5=44*4^e := family_formula 13 e
    rcases residue with zero | one | two
    · rw [zero] at firstSafe
      have h := kick_formula 10 e
      exact storm_first (seed := 10) (index := e) (by decide) (by decide) (by decide) firstSafe
        (by omega) (by omega)
    · have h := kick_formula 8 e
      exact storm_first (seed := 8) (index := e) (by decide) (by decide) (by decide) (secondSafe one)
        (by omega) (by omega)
    · rw [two] at firstSafe
      have h := kick_formula 4 e
      exact storm_mid (seed := 4) (index := e) (by decide) (by decide) (by decide) firstSafe odd
        (by omega) (by omega)
  · have formula : 3*m+5=80*4^e := family_formula 25 e
    rcases residue with zero | one | two
    · rw [zero] at firstSafe
      have h : 3*kickWidth 5 (e+1)+2=68*4^e := calc
        _ = 17*4^(e+1) := kick_formula 5 (e+1)
        _ = _ := by rw [pow_succ]; ring
      exact storm_first (seed := 5) (index := e+1) (by decide) (by decide) (by decide) firstSafe
        (by omega) (by omega)
    · have h := kick_formula 11 e
      exact storm_mid (seed := 11) (index := e) (by decide) (by decide) (by decide) (secondSafe one) odd
        (by omega) (by omega)
    · rw [two] at firstSafe
      have h := kick_formula 7 e
      exact storm_mid (seed := 7) (index := e) (by decide) (by decide) (by decide) firstSafe odd
        (by omega) (by omega)


end A380317

namespace A380317

open OMA.S_oeis_a380317 A380317.Source

private theorem family_covers {cap : ℕ} {exp : ℕ} (positive : 0 < exp)
    (cases : 3*cap+5 = 8*4^exp ∨ 3*cap+5 = 11*4^exp ∨ 3*cap+5 = 20*4^exp) :
    ∃ root e, (root=9 ∨ root=13 ∨ root=25) ∧ cap = family root e := by
  let e := exp-1
  have power : (4 : ℕ)^exp = 4^e*4 := by
    conv_lhs => rw [show exp=e+1 by dsimp [e]; omega, pow_succ]
  rw [power] at cases
  rcases cases with h | h | h
  · have proof := family_formula 9 e
    have h' : 8*(4^e*4) = 32*4^e := by ring
    rw [h'] at h
    exact ⟨9,e,Or.inl rfl,by omega⟩
  · have proof := family_formula 13 e
    have h' : 11*(4^e*4) = 44*4^e := by ring
    rw [h'] at h
    exact ⟨13,e,Or.inr (Or.inl rfl),by omega⟩
  · have proof := family_formula 25 e
    have h' : 20*(4^e*4) = 80*4^e := by ring
    rw [h'] at h
    exact ⟨25,e,Or.inr (Or.inr rfl),by omega⟩

theorem all_heights : type_of% @OMA.S_oeis_a380317.main := by
  classical
  obtain ⟨seq, canonical, greedy, initial, first, slopes⟩ := greedy_word_exists
  have rises (i : ℕ) : seq (i+1) ≤ seq i+1 := by
    obtain ⟨run, lo, hi⟩ := covers canonical.1 i
    have rise := (inside_difference canonical.1 lo hi).le.trans (slopes run)
    unfold firstDifference at rise
    omega
  refine ⟨seq, canonical, hits_every_height initial rises ?_⟩
  intro target
  by_contra! finite
  have someBound : ∃ m, ∀ i, seq i ≤ m := ⟨target,finite⟩
  let cap := Nat.find someBound
  have bounded : ∀ i, seq i ≤ cap := Nat.find_spec someBound
  have large : 6 ≤ cap := by
    have h := bounded 15
    rwa [reaches_six canonical.1 greedy initial first] at h
  have attains : ∃ i, seq i = cap := by
    by_contra! absent
    have smaller : ∀ i, seq i ≤ cap-1 := fun i => by have := bounded i; have := absent i; omega
    exact Nat.find_min someBound (by omega : cap-1 < cap) smaller
  obtain ⟨exp, positive, possible⟩ := cap_is_sparse canonical large bounded attains
  obtain ⟨root, e, familyRoot, align⟩ := family_covers positive possible
  by_cases high : 2 ≤ e
  · exact exclude_large canonical.1 greedy initial slopes familyRoot high
      (by simpa only [← align] using bounded) (by simpa only [← align] using attains)
  · have exponent : e=0 ∨ e=1 := by omega
    have small : cap ∈ ([9,13,25,41,57,105] : List ℕ) := by
      rcases familyRoot with rfl | rfl | rfl <;> rcases exponent with rfl | rfl <;> rw [align] <;> decide
    exact exclude_six canonical.1 greedy initial slopes bounded large attains small


end A380317

theorem OMA.solution : type_of% @OMA.S_oeis_a380317.main := A380317.all_heights
