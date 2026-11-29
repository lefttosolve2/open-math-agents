import OMAStatements.S_oeis_a339054
import Mathlib

/-!
# OEIS A339054: the first occurrences of initial blocks of A339052 in A339051 are unbounded

With `g x = floor (x + phi) - floor x - 1` (it is 1 when the fractional part of `x` is at least `2 - phi`
and 0 otherwise) we have `u n = g (2 n phi)` and `v n = g ((2 n + 1) phi)`.

* Density: for irrational `alpha` the points `y + i alpha` (`i` natural) meet every window modulo 1
  (Dirichlet's approximation theorem gives a nonzero step shorter than the window).
* Every initial block of `v` occurs in `u`: `g` is constant on a right neighbourhood of every point, so a shift
  `(2 j - 1) phi` with a tiny positive fractional part preserves the first `n` values.
* No shift works forever: for every `j` the fractional part `b` of `(2 j - 1) phi` is positive, and a point
  `(2 i + 1) phi` just below an integer (if `b < 2 - phi`) or just above one (otherwise) separates the two words.
* Hence `a n` lies in its defining set, and it eventually exceeds every bound.

Credit: @minilozio
-/

open OMA.S_oeis_a339054

/-- Steps of length `s` with `0 < s < q - p` cannot jump over the window `(p, q)` modulo 1. -/
theorem A339054_step_pos (s y p q : ℝ) (hs : 0 < s) (hsε : s < q - p) :
    ∃ t : ℕ, ∃ Z : ℤ, p < y + t * s - Z ∧ y + t * s - Z < q := by
  have hZ : y - p ≤ (⌈y - p⌉ : ℤ) := Int.le_ceil _
  have hd : 0 ≤ (p - y + (⌈y - p⌉ : ℤ)) / s := div_nonneg (by linarith) hs.le
  have h1 : (p - y + (⌈y - p⌉ : ℤ)) / s < (⌊(p - y + (⌈y - p⌉ : ℤ)) / s⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2 : (⌊(p - y + (⌈y - p⌉ : ℤ)) / s⌋₊ : ℝ) ≤ (p - y + (⌈y - p⌉ : ℤ)) / s := Nat.floor_le hd
  rw [div_lt_iff₀ hs] at h1
  rw [le_div_iff₀ hs] at h2
  refine ⟨⌊(p - y + (⌈y - p⌉ : ℤ)) / s⌋₊ + 1, ⌈y - p⌉, ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith

theorem A339054_step (s y p q : ℝ) (hs : s ≠ 0) (hsε : |s| < q - p) :
    ∃ t : ℕ, ∃ Z : ℤ, p < y + t * s - Z ∧ y + t * s - Z < q := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · rw [abs_of_neg hneg] at hsε
    obtain ⟨t, Z, h1, h2⟩ := A339054_step_pos (-s) (-y) (-q) (-p) (by linarith) (by linarith)
    refine ⟨t, -Z, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · rw [abs_of_pos hpos] at hsε
    exact A339054_step_pos s y p q hpos hsε

/-- The points `y + i α` (`i` a natural number, `α` irrational) meet every window modulo 1. -/
theorem A339054_dense (α : ℝ) (hα : Irrational α) (y p q : ℝ) (hpq : p < q) :
    ∃ i : ℕ, ∃ z : ℤ, p < y + i * α - z ∧ y + i * α - z < q := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hpq)
  obtain ⟨k, hk0, -, hk⟩ := Real.exists_nat_abs_mul_sub_round_le α (Nat.succ_pos n)
  have hs0 : (k : ℝ) * α - round ((k : ℝ) * α) ≠ 0 := by
    intro h
    exact (hα.natCast_mul hk0.ne').ne_int (round ((k : ℝ) * α)) (by linarith)
  have hsε : |(k : ℝ) * α - round ((k : ℝ) * α)| < q - p := by
    have h3 : (1 : ℝ) / (((n.succ : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le
      · positivity
      · push_cast
        linarith
    linarith
  obtain ⟨t, Z, h1, h2⟩ := A339054_step _ y p q hs0 hsε
  refine ⟨t * k, t * round ((k : ℝ) * α) + Z, ?_⟩
  have e : y + ((t * k : ℕ) : ℝ) * α - ((t * round ((k : ℝ) * α) + Z : ℤ) : ℝ)
      = y + t * ((k : ℝ) * α - round ((k : ℝ) * α)) - Z := by
    push_cast
    ring
  rw [e]
  exact ⟨h1, h2⟩

/-- The Fibonacci word as a function of a real point. -/
noncomputable def A339054_g (x : ℝ) : ℤ := ⌊x + Real.goldenRatio⌋ - ⌊x⌋ - 1

theorem A339054_g_zero (x : ℝ) (z : ℤ) (h1 : (z : ℝ) ≤ x) (h2 : x < z + 2 - Real.goldenRatio) :
    A339054_g x = 0 := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have e1 : ⌊x⌋ = z := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  have e2 : ⌊x + Real.goldenRatio⌋ = z + 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  unfold A339054_g
  rw [e1, e2]
  ring

theorem A339054_g_one (x : ℝ) (z : ℤ) (h1 : (z : ℝ) + 2 - Real.goldenRatio ≤ x) (h2 : x < z + 1) :
    A339054_g x = 1 := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have e1 : ⌊x⌋ = z := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  have e2 : ⌊x + Real.goldenRatio⌋ = z + 2 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  unfold A339054_g
  rw [e1, e2]
  ring

theorem A339054_u_eq (n : ℕ) : u n = A339054_g (2 * (n : ℝ) * Real.goldenRatio) := by
  have e1 : ((2 * n + 1 : ℕ) : ℝ) * Real.goldenRatio
      = 2 * (n : ℝ) * Real.goldenRatio + Real.goldenRatio := by
    push_cast
    ring
  have e2 : ((2 * n : ℕ) : ℝ) * Real.goldenRatio = 2 * (n : ℝ) * Real.goldenRatio := by
    push_cast
    ring
  unfold u A339054_g
  rw [e1, e2]

theorem A339054_v_eq (n : ℕ) : v n = A339054_g ((2 * (n : ℝ) + 1) * Real.goldenRatio) := by
  have e1 : ((2 * n + 2 : ℕ) : ℝ) * Real.goldenRatio
      = (2 * (n : ℝ) + 1) * Real.goldenRatio + Real.goldenRatio := by
    push_cast
    ring
  have e2 : ((2 * n + 1 : ℕ) : ℝ) * Real.goldenRatio = (2 * (n : ℝ) + 1) * Real.goldenRatio := by
    push_cast
    ring
  unfold v A339054_g
  rw [e1, e2]

theorem A339054_irr2 : Irrational (2 * Real.goldenRatio) := by
  have h := Real.goldenRatio_irrational.natCast_mul (m := 2) (by norm_num)
  simpa using h

/-- The word is constant on a small right neighbourhood of every point. -/
theorem A339054_rc (y : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 ≤ s → s < δ → ∀ z : ℤ,
    A339054_g (y + s + z) = A339054_g y := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hf0 := Int.floor_le y
  have hf1 := Int.lt_floor_add_one y
  by_cases hc : y - ⌊y⌋ < 2 - Real.goldenRatio
  · refine ⟨2 - Real.goldenRatio - (y - ⌊y⌋), by linarith, fun s hs0 hs1 z => ?_⟩
    rw [A339054_g_zero (y + s + z) (⌊y⌋ + z) (by push_cast; linarith) (by push_cast; linarith),
      A339054_g_zero y ⌊y⌋ hf0 (by linarith)]
  · refine ⟨1 - (y - ⌊y⌋), by linarith, fun s hs0 hs1 z => ?_⟩
    rw [A339054_g_one (y + s + z) (⌊y⌋ + z) (by push_cast; linarith) (by push_cast; linarith),
      A339054_g_one y ⌊y⌋ (by linarith) hf1]

theorem A339054_rc_fin (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ i < n, ∀ s : ℝ, 0 ≤ s → s < δ → ∀ z : ℤ,
    A339054_g ((2 * (i : ℝ) + 1) * Real.goldenRatio + s + z)
      = A339054_g ((2 * (i : ℝ) + 1) * Real.goldenRatio) := by
  induction n with
  | zero => exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    obtain ⟨δ', hδ', h'⟩ := A339054_rc ((2 * (n : ℝ) + 1) * Real.goldenRatio)
    refine ⟨min δ δ', lt_min hδ hδ', fun i hi s hs0 hs1 z => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact h i hlt s hs0 (lt_of_lt_of_le hs1 (min_le_left _ _)) z
    · exact h' s hs0 (lt_of_lt_of_le hs1 (min_le_right _ _)) z

/-- Every initial block of `v` occurs somewhere in `u`. -/
theorem A339054_nonempty (n : ℕ) : ∃ j : ℕ, ∀ i < n, v i = u (j + i) := by
  obtain ⟨δ, hδ, h⟩ := A339054_rc_fin n
  obtain ⟨j, z, h1, h2⟩ :=
    A339054_dense (2 * Real.goldenRatio) A339054_irr2 (-Real.goldenRatio) 0 δ hδ
  refine ⟨j, fun i hi => ?_⟩
  rw [A339054_v_eq, A339054_u_eq]
  have e : 2 * ((j + i : ℕ) : ℝ) * Real.goldenRatio
      = (2 * (i : ℝ) + 1) * Real.goldenRatio
        + (-Real.goldenRatio + j * (2 * Real.goldenRatio) - z) + z := by
    push_cast
    ring
  rw [e]
  exact (h i hi _ h1.le h2 z).symm

/-- No shift of `u` agrees with `v` forever. -/
theorem A339054_differ (j : ℕ) : ∃ i : ℕ, v i ≠ u (j + i) := by
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have hirr : Irrational (((2 * (j : ℤ) - 1 : ℤ) : ℝ) * Real.goldenRatio) :=
    Real.goldenRatio_irrational.intCast_mul (by omega)
  have hb0 : ((⌊((2 * (j : ℤ) - 1 : ℤ) : ℝ) * Real.goldenRatio⌋ : ℤ) : ℝ)
      < ((2 * (j : ℤ) - 1 : ℤ) : ℝ) * Real.goldenRatio :=
    lt_of_le_of_ne (Int.floor_le _) (fun h => hirr.ne_int _ h.symm)
  have hb1 := Int.lt_floor_add_one (((2 * (j : ℤ) - 1 : ℤ) : ℝ) * Real.goldenRatio)
  generalize ⌊((2 * (j : ℤ) - 1 : ℤ) : ℝ) * Real.goldenRatio⌋ = zb at hb0 hb1
  push_cast at hb0 hb1
  by_cases hc : (2 * (j : ℝ) - 1) * Real.goldenRatio - zb < 2 - Real.goldenRatio
  · obtain ⟨i, z, h1, h2⟩ := A339054_dense (2 * Real.goldenRatio) A339054_irr2 Real.goldenRatio
      (max (1 - ((2 * (j : ℝ) - 1) * Real.goldenRatio - zb)) (2 - Real.goldenRatio)) 1
      (by rw [max_lt_iff]; constructor <;> linarith)
    rw [max_lt_iff] at h1
    obtain ⟨h1a, h1b⟩ := h1
    refine ⟨i, ?_⟩
    have hv : v i = 1 := by
      rw [A339054_v_eq]
      apply A339054_g_one _ z <;> linarith
    have hu : u (j + i) = 0 := by
      rw [A339054_u_eq]
      apply A339054_g_zero _ (z + zb + 1) <;> push_cast <;> linarith
    rw [hv, hu]
    norm_num
  · obtain ⟨i, z, h1, h2⟩ := A339054_dense (2 * Real.goldenRatio) A339054_irr2 Real.goldenRatio
      0 (min (2 - Real.goldenRatio) (1 - ((2 * (j : ℝ) - 1) * Real.goldenRatio - zb)))
      (by rw [lt_min_iff]; constructor <;> linarith)
    rw [lt_min_iff] at h2
    obtain ⟨h2a, h2b⟩ := h2
    refine ⟨i, ?_⟩
    have hv : v i = 0 := by
      rw [A339054_v_eq]
      apply A339054_g_zero _ z <;> linarith
    have hu : u (j + i) = 1 := by
      rw [A339054_u_eq]
      apply A339054_g_one _ (z + zb) <;> push_cast <;> linarith
    rw [hv, hu]
    norm_num

theorem A339054_mem (n : ℕ) : 1 ≤ a n ∧ ∀ i < n, v i = u (a n - 1 + i) := by
  have hne : {k : ℕ | 1 ≤ k ∧ ∀ i < n, v i = u (k - 1 + i)}.Nonempty := by
    obtain ⟨j, hj⟩ := A339054_nonempty n
    exact ⟨j + 1, by omega, fun i hi => by simpa using hj i hi⟩
  exact Nat.sInf_mem hne

theorem A339054_grow (B : ℕ) : ∃ N : ℕ, ∀ n, N ≤ n → B < a n := by
  induction B with
  | zero => exact ⟨0, fun n _ => (A339054_mem n).1⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨i, hi⟩ := A339054_differ B
    refine ⟨max N (i + 1), fun n hn => ?_⟩
    have h1 := hN n (le_trans (le_max_left _ _) hn)
    have h2 : i < n := lt_of_lt_of_le (Nat.lt_succ_self i) (le_trans (le_max_right _ _) hn)
    by_contra hcon
    have h3 : a n = B + 1 := by omega
    have h4 := (A339054_mem n).2 i h2
    rw [h3] at h4
    exact hi (by simpa using h4)

theorem OMA.solution : type_of% @OMA.S_oeis_a339054.main := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨N, hN⟩ := A339054_grow B
  have h1 := hN (max N 1) (le_max_left _ _)
  have h2 : a (max N 1) ∈ a '' Set.Ici 1 := ⟨max N 1, Set.mem_Ici.mpr (le_max_right _ _), rfl⟩
  have h3 := hB h2
  omega
