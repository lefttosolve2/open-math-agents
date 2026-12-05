import OMAReductions.R_oeis_a348059_R2

/- Uses coverIff, remainder, witness145 and witness155 from
   reductions/oeis-a348059.R2.lean (Apache-2.0). -/
open OMA.R_oeis_a348059_R2

private def Covered (n : ℕ) : Prop :=
  ∃ c t : ℕ, Squarefree c ∧ 0 < t ∧ t.primeFactors ⊆ c.primeFactors ∧
    n = t * ((∑ p ∈ c.primeFactors, c / p) % c)

private theorem factors_of_list (fs : List ℕ) (h : ∀ p ∈ fs, Nat.Prime p) :
    fs.prod.primeFactors = fs.toFinset := by
  induction fs with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (List.mem_cons_self ..)
    have ht : ∀ q ∈ ps, Nat.Prime q := fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    have hn : ps.prod ≠ 0 := (List.prod_pos (fun q hq ↦ (ht q hq).pos)).ne'
    simp [Nat.primeFactors_mul hp.ne_zero hn, hp.primeFactors, ih ht]

/-- Trial division up to the square root suffices for each listed factor. -/
private def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt + 1)).all (fun d ↦ decide (d < 2 ∨ p % d ≠ 0))

private theorem primeTest_sound {p : ℕ} (h : primeTest p = true) : p.Prime := by
  simp only [primeTest, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1, fun d hd hle hdvd ↦ ?_⟩
  exact ((h.2 d (by omega)).resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd hdvd)

/-- An empty row is used for the two witnesses already proved in the reduction. -/
private def valid (n : ℕ) (fs : List ℕ) : Bool :=
  decide (n = 145 ∨ n = 155) ||
    (fs.all primeTest && decide (n < fs.prod) &&
      decide (n = (∑ p ∈ fs.toFinset, fs.prod / p) % fs.prod))

private theorem valid_sound {n : ℕ} {fs : List ℕ} (h : valid n fs = true) : Covered n := by
  simp only [valid, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  apply coverIff.mpr
  rcases h with (rfl | rfl) | ⟨⟨hp, hk⟩, hr⟩
  · exact ⟨_, by decide, witness145⟩
  · exact ⟨_, by decide, witness155⟩
  · refine ⟨fs.prod, hk, (remainder (by omega)).mpr ?_⟩
    change n % fs.prod = (∑ p ∈ fs.prod.primeFactors, fs.prod / p) % fs.prod
    rwa [Nat.mod_eq_of_lt hk, factors_of_list fs (fun p hmem ↦ primeTest_sound (hp p hmem))]

private def checkRows (n : ℕ) : List (List ℕ) → Bool
  | [] => true
  | fs :: rest => valid n fs && checkRows (n + 1) rest

private theorem rows_sound (rows : List (List ℕ)) (n i : ℕ)
    (ok : checkRows n rows = true) (hi : i < rows.length) : Covered (n + i) := by
  induction rows generalizing n i with
  | nil => simp at hi
  | cons fs rest ih =>
    simp only [checkRows, Bool.and_eq_true] at ok
    obtain ⟨head, tail⟩ := ok
    cases i with
    | zero => exact valid_sound head
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih (n + 1) j tail hj

/-- Prime factors of the chosen k, with multiplicity, in order of the parameter n. -/
private def certificates : List (List ℕ) :=
  [[2], [2, 2], [3, 3], [2, 2, 2],
   [2, 3], [2, 2, 3, 3, 5], [2, 5], [3, 5],
   [2, 7], [2, 2, 3], [11, 11], [5, 7],
   [2, 11], [2, 2, 5], [2, 3, 3], [2, 2, 2, 2, 2],
   [17, 17], [2, 2, 7], [2, 17], [2, 2, 2, 3],
   [2, 19], [3, 19], [23, 23], [3, 3, 5],
   [2, 23], [2, 2, 11], [3, 3, 3, 3], [2, 2, 2, 5],
   [2, 3, 7, 13], [2, 2, 3, 3], [2, 29], [2, 2, 2, 2, 2, 2],
   [2, 31], [3, 31], [2, 5, 5], [2, 2, 2, 7],
   [2, 3, 5, 7], [2, 2, 17], [2, 37], [2, 2, 2, 2, 3],
   [2, 3, 7], [2, 2, 19], [2, 41], [3, 41],
   [2, 3, 3, 3], [3, 43], [2, 3, 5, 17], [3, 3, 13],
   [2, 47], [2, 2, 23], [2, 3, 3, 7, 43, 1789], [2, 2, 2, 11],
   [2, 3, 5, 23], [7, 47], [2, 53], [2, 2, 2, 2, 5],
   [2, 3, 3, 7, 23], [5, 53], [2, 5, 7], [2, 2, 2, 3, 3],
   [2, 3, 11], [2, 2, 29], [2, 7, 7], [2, 2, 2, 2, 2, 2, 2],
   [2, 3, 11, 19, 41], [2, 2, 31], [2, 3, 5, 37], [7, 61],
   [2, 67], [2, 2, 5, 5], [2, 3, 13], [2, 2, 2, 2, 7],
   [2, 71], [3, 71], [2, 73], [2, 2, 2, 17],
   [2, 3, 5, 47], [2, 2, 37], [79, 79], [2, 2, 2, 2, 2, 3],
   [2, 79], [2, 2, 3, 7], [2, 3, 5, 53], [2, 2, 2, 19],
   [2, 83], [2, 2, 41], [2, 5, 11], [5, 83],
   [2, 3, 5, 59], [2, 2, 3, 3, 3], [2, 3, 17], [3, 89],
   [2, 3, 3, 7, 11], [5, 89], [2, 3, 7, 47, 461, 2749], [3, 3, 29],
   [2, 3, 5, 67], [2, 2, 47], [2, 97], [2, 2, 2, 23],
   [2, 3, 19], [3, 3, 31], [3, 5, 11], [2, 2, 2, 2, 11],
   [2, 103], [3, 103], [2, 5, 7, 11, 13], [5, 103],
   [2, 107], [2, 2, 53], [2, 109], [2, 2, 2, 2, 2, 5],
   [2, 7, 11], [5, 109], [2, 113], [3, 113],
   [2, 3, 3, 3, 7, 29], [2, 2, 5, 7], [3, 5, 13], [2, 2, 2, 2, 3, 3],
   [2, 3, 23], [2, 2, 3, 11], [2, 3, 3, 7], [2, 2, 2, 29],
   [5, 5, 5, 5], [2, 2, 7, 7], [2, 3, 5, 97], [2, 2, 2, 2, 2, 2, 2, 2],
   [2, 5, 17], [3, 127], [2, 7, 13], [2, 2, 2, 31],
   [2, 131], [3, 131], [2, 3, 3, 3, 3], [5, 131],
   [2, 3, 5, 107], [2, 2, 67], [2, 137], [2, 2, 2, 5, 5],
   [2, 139], [2, 2, 3, 13], [2, 5, 19], [2, 2, 2, 2, 2, 7],
   [], [2, 2, 71], [2, 3, 3, 5, 19], [2, 2, 2, 3, 5, 7],
   [149, 149], [2, 2, 73], [2, 3, 29], [2, 2, 2, 2, 17],
   [2, 151], [3, 11, 11], [], [2, 2, 2, 37],
   [2, 3, 5, 127], [7, 151], [2, 157], [2, 2, 2, 2, 2, 2, 3],
   [2, 3, 31], [2, 2, 79], [163, 163], [2, 2, 2, 3, 7],
   [2, 163], [3, 163], [2, 7, 17], [2, 2, 2, 2, 19],
   [2, 167], [2, 2, 83], [2, 5, 23], [2, 2, 2, 41],
   [173, 173], [2, 2, 5, 11], [2, 5, 5, 5], [3, 173],
   [2, 3, 3, 5, 29], [5, 173], [2, 3, 5, 149], [2, 2, 2, 3, 3, 3],
   [2, 179], [2, 2, 3, 17], [2, 3, 3, 11], [3, 181],
   [2, 7, 19], [3, 3, 59], [2, 3, 5, 157], [7, 181],
   [2, 3, 3, 3, 3, 7, 7, 41], [11, 179], [2, 3, 37], [3, 3, 61],
   [2, 191], [3, 191], [2, 13, 13], [2, 2, 2, 47],
   [2, 3, 5, 167], [2, 2, 97], [3, 5, 23], [2, 2, 2, 2, 23],
   [2, 199], [2, 2, 3, 19], [2, 3, 7, 7, 13], [5, 199],
   [2, 3, 5, 5, 11], [2, 2, 101], [2, 3, 3, 3, 7, 19], [2, 2, 2, 2, 2, 11],
   [2, 3, 5, 179], [2, 2, 103], [2, 3, 41], [13, 199],
   [2, 3, 3, 13], [3, 211], [3, 11, 13], [3, 3, 3, 3, 5],
   [2, 3, 7, 7, 11], [2, 2, 107], [2, 3, 3, 5, 43], [2, 2, 2, 53],
   [2, 3, 43], [2, 2, 109], [2, 3, 5, 193], [2, 2, 2, 2, 2, 2, 5],
   [2, 223], [2, 2, 7, 11], [2, 5, 31], [3, 3, 73],
   [2, 227], [2, 2, 113], [2, 229], [3, 229],
   [233, 233], [3, 3, 3, 23], [2, 233], [2, 2, 2, 5, 7],
   [2, 3, 3, 7, 47, 379], [5, 233], [5, 7, 17], [2, 2, 2, 2, 2, 3, 3],
   [2, 3, 47], [2, 2, 3, 23], [2, 11, 17], [2, 2, 2, 3, 11],
   [2, 3, 5, 5, 19], [2, 2, 3, 3, 7], [3, 5, 29], [2, 2, 2, 2, 29],
   [2, 3, 3, 5, 53], [11, 239], [3, 7, 23], [2, 2, 2, 7, 7],
   [2, 251], [3, 251], [2, 3, 3, 7, 43, 1721], [2, 2, 2, 2, 2, 2, 2, 2, 2]]

set_option maxRecDepth 4096 in
private theorem verified : checkRows 1 certificates = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a348059_R2.H1 := by
  intro n hn hle
  change Covered n
  have size : certificates.length = 256 := by decide
  have hi : n - 1 < certificates.length := by omega
  simpa only [show 1 + (n - 1) = n by omega] using rows_sound certificates 1 (n - 1) verified hi
