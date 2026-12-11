import OMAReductions.R_oeis_a262922_R1

/-!
# Positive integer slopes in an affine tail

The integer slope `s` and signed offset `w` eventually satisfy `0 ≤ w ≤ 42`.
A finite overapproximation modulo twelve forces `(s,w)` to be `(2,4)` or `(3,9)`
at a sufficiently late index divisible by twelve. Choose such an index additionally
divisible by the factors of `R - 3` and `R - 4` needed in the two cases. An exact
gcd argument makes the next affine lane proportional, hence its successor resets.

The two remaining hypotheses have fractional slopes, separated by parity of their
reduced denominators.
-/

namespace OMA.R_oeis_a262922_R1_H1_R3

open OMA.S_oeis_a262922

-- Moving by a multiple of the signed affine offset preserves the gcd.
private theorem gcd_offset (a index slope : ℕ) :
    ((a : ℤ) - (index : ℤ) * slope).natAbs.gcd index = a.gcd index :=
  Int.gcd_sub_mul_left_left (index : ℤ) (a : ℤ) (slope : ℤ)

private theorem gcd_stride (a index slope T : ℕ) :
    let stride := T * ((a : ℤ) - (index : ℤ) * slope).natAbs
    (a + stride * slope).gcd (index + stride) = a.gcd index := by
  dsimp only
  generalize h : T * ((a : ℤ) - (index : ℤ) * slope).natAbs = stride
  have offset : ((a + stride * slope : ℕ) : ℤ) - ((index + stride : ℕ) : ℤ) * slope =
      (a : ℤ) - (index : ℤ) * slope := by push_cast; ring
  rw [← gcd_offset (a + stride * slope) (index + stride) slope, offset, ← h,
    Nat.gcd_add_mul_right_right, gcd_offset]

-- Comparing two lifts of one lane gives the slope of its successor.
private theorem lane_update {R T index a next s nextS : ℕ} (hT : 0 < T) (hi : 2 ≤ index)
    (update : ∀ k : ℕ,
      next + (T * k) * nextS =
        if (a + (T * k) * s).gcd (index + T * k) = 1 then
          a + (T * k) * s + (index + T * k) + R
        else (a + (T * k) * s) / (a + (T * k) * s).gcd (index + T * k)) :
    (a = index * s ∧ next = s ∧ nextS = 0) ∨
    (a.gcd index = 1 ∧ next = a + index + R ∧ nextS = s + 1) ∨
    (1 < a.gcd index ∧ a.gcd index * next = a ∧ a.gcd index * nextS = s) := by
  by_cases proportional : a = index * s
  · have all (k : ℕ) : next + (T * k) * nextS = s := by
      have hk : a + (T * k) * s = (index + T * k) * s := by rw [proportional, Nat.add_mul]
      have hg : ((index + T * k) * s).gcd (index + T * k) = index + T * k :=
        Nat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right _ _)
      have hne : ((index + T * k) * s).gcd (index + T * k) ≠ 1 :=
        fun he => (by omega : index + T * k ≠ 1) (hg.symm.trans he)
      rw [update k, hk, if_neg hne, hg]
      exact Nat.mul_div_cancel_left s (by omega)
    have first : next = s := by simpa using all 0
    have later := all 1
    rw [Nat.mul_one] at later
    have hz : T * nextS = 0 := by omega
    exact Or.inl ⟨proportional, first, (Nat.mul_eq_zero.mp hz).resolve_left (by omega)⟩
  · let k := ((a : ℤ) - (index : ℤ) * s).natAbs
    let stride := T * k
    have hk : 0 < k := by
      refine Nat.pos_of_ne_zero fun hz => proportional ?_
      have e := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)
      exact_mod_cast e
    have hs : 0 < stride := Nat.mul_pos hT hk
    let g := a.gcd index
    have hg : (a + stride * s).gcd (index + stride) = g := gcd_stride a index s T
    have base := update 0
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at base
    change next = (if g = 1 then a + index + R else a / g) at base
    have later := update k
    change next + stride * nextS =
      (if (a + stride * s).gcd (index + stride) = 1 then
        a + stride * s + (index + stride) + R
      else (a + stride * s) / (a + stride * s).gcd (index + stride)) at later
    by_cases hg1 : g = 1
    · rw [if_pos hg1] at base
      rw [if_pos (hg.trans hg1)] at later
      have hm : stride * nextS = stride * (s + 1) := by nlinarith only [base, later]
      exact Or.inr (Or.inl ⟨hg1, base, Nat.eq_of_mul_eq_mul_left hs hm⟩)
    · rw [if_neg hg1] at base
      rw [if_neg (fun h => hg1 (hg.symm.trans h))] at later
      have hga : g * next = a := by rw [base, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      have hgl : g * (next + stride * nextS) = a + stride * s := by
        rw [later, ← hg, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      have hm : stride * (g * nextS) = stride * s := by nlinarith only [hga, hgl]
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
      exact Or.inr (Or.inr ⟨by omega, hga, Nat.eq_of_mul_eq_mul_left hs hm⟩)

-- Taking the gcd with twelve allows both entries to be replaced by residues.
private theorem gcd_project_left (a b : ℤ) : ((a % 12).gcd b).gcd 12 = (a.gcd b).gcd 12 := by
  change (↑((a % 12).gcd b) : ℤ).gcd (12 : ℤ) = (↑(a.gcd b) : ℤ).gcd (12 : ℤ)
  rw [Int.gcd_right_comm (a % 12) b 12, Int.gcd_right_comm a b 12, Int.gcd_emod]

private theorem gcd_project_right (a b : ℤ) : (a.gcd (b % 12)).gcd 12 = (a.gcd b).gcd 12 := by
  rw [Int.gcd_comm a, Int.gcd_comm a]
  exact gcd_project_left b a

private theorem model_offset_mod (R s : ℕ) (w : ℤ) (hR : 1 ≤ R) :
    (((((R - 1) % 12 : ℕ) : ℤ) * s) - w) % 12 = (((R : ℤ) - 1) * s - w) % 12 := by
  have h : (((R - 1) % 12 : ℕ) : ℤ) ≡ (R : ℤ) - 1 [ZMOD 12] := by
    change (((R - 1) % 12 : ℕ) : ℤ) % 12 = ((R : ℤ) - 1) % 12
    rw [Int.natCast_mod]
    change ((↑(R - 1) : ℤ) % 12) % 12 = ((R : ℤ) - 1) % 12
    rw [Int.emod_emod, Int.natCast_sub hR, Int.natCast_one]
  exact (h.mul_right (s : ℤ)).sub_right w

private theorem eventually_at_most (f : ℕ → ℤ) (B : ℤ)
    (stable : ∀ n, f n ≤ B → f (n + 1) ≤ B)
    (decreases : ∀ n, B < f n → f (n + 1) < f n) :
    ∃ n, ∀ m ≥ n, f m ≤ B := by
  have hit : ∃ n, f n ≤ B := by
    by_contra! never
    have decay (n : ℕ) : f n + (n : ℤ) ≤ f 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        have h := decreases n (never n)
        push_cast
        omega
    have nonneg : 0 ≤ f 0 - B := by have h := never 0; omega
    have cast_eq := Int.toNat_of_nonneg nonneg
    have h := decay ((f 0 - B).toNat + 1)
    push_cast at h
    rw [cast_eq] at h
    have h' := never ((f 0 - B).toNat + 1)
    omega
  obtain ⟨start, hs⟩ := hit
  refine ⟨start, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => simpa using hs
  | succ k ih => exact stable (start + k) ih

-- Additions lower Z = 2w - s² by one. Divisions satisfy g * Z' ≤ Z + 48.
private theorem bounded_offset (s : ℕ → ℕ) (w : ℕ → ℤ)
    (slopes : ∀ n, 0 < s n ∧ s n ≤ 6)
    (edges : ∀ n, (s (n + 1) = s n + 1 ∧ w (n + 1) = w n + s n) ∨
      ∃ g : ℕ, 1 < g ∧ g * s (n + 1) = s n ∧ (g : ℤ) * w (n + 1) = w n + s n) :
    ∃ start, ∀ n ≥ start, 0 ≤ w n ∧ w n ≤ 42 := by
  let Z (n : ℕ) : ℤ := 2 * w n - (s n : ℤ) ^ 2
  have lower (n : ℕ) : (0 ≤ w n → 0 ≤ w (n + 1)) ∧ (w n < 0 → w n < w (n + 1)) := by
    have sPos : 0 < (s n : ℤ) := by exact_mod_cast (slopes n).1
    rcases edges n with ⟨_, hw⟩ | ⟨g, hg, _, hw⟩
    · constructor <;> omega
    · have gint : (2 : ℤ) ≤ g := by exact_mod_cast hg
      have negative (hn : w (n + 1) < 0) : w n + (s n : ℤ) ≤ w (n + 1) := by
        rw [← hw]
        nlinarith [mul_nonneg (show 0 ≤ (g : ℤ) - 1 by omega) (show 0 ≤ -w (n + 1) by omega)]
      constructor
      · intro hn
        by_contra! hneg
        have := negative hneg
        omega
      · intro hn
        by_cases hneg : w (n + 1) < 0
        · have := negative hneg
          omega
        · omega
  have upper (n : ℕ) : (Z n ≤ 48 → Z (n + 1) ≤ 48) ∧ (48 < Z n → Z (n + 1) < Z n) := by
    rcases edges n with ⟨hs, hw⟩ | ⟨g, hg, hs, hw⟩
    · have eq : Z (n + 1) = Z n - 1 := by dsimp [Z]; rw [hw, hs]; push_cast; ring
      constructor <;> omega
    · have gint : (2 : ℤ) ≤ g := by exact_mod_cast hg
      have sint : (s n : ℤ) ≤ 6 := by exact_mod_cast (slopes n).2
      have hsq : (s n : ℤ) ^ 2 + 2 * (s n : ℤ) ≤ 48 := by
        nlinarith [mul_nonneg (show 0 ≤ 6 - (s n : ℤ) by omega)
          (show 0 ≤ 8 + (s n : ℤ) by positivity)]
      have estimate : (g : ℤ) * Z (n + 1) ≤ Z n + 48 := by
        calc
          (g : ℤ) * Z (n + 1) = 2 * ((g : ℤ) * w (n + 1)) - (g : ℤ) * (s (n + 1) : ℤ) ^ 2 := by
            dsimp [Z]
            ring
          _ ≤ Z n + 48 := by
            rw [hw]
            dsimp [Z]
            nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (sq_nonneg (s (n + 1) : ℤ))]
      constructor
      · intro hz
        by_contra! hbad
        nlinarith [mul_nonneg (show 0 ≤ (g : ℤ) - 2 by omega) (show 0 ≤ Z (n + 1) by omega)]
      · intro hz
        by_contra! hbad
        nlinarith [mul_nonneg (show 0 ≤ (g : ℤ) - 2 by omega) (show 0 ≤ Z (n + 1) by omega)]
  obtain ⟨lo, hlo⟩ := eventually_at_most (fun n => -w n) 0
    (fun n hn => by have := (lower n).1 (by omega); omega)
    (fun n hn => by have := (lower n).2 (by omega); omega)
  obtain ⟨hi, hhi⟩ := eventually_at_most Z 48 (fun n => (upper n).1) (fun n => (upper n).2)
  refine ⟨max lo hi, fun n hn => ⟨?_, ?_⟩⟩
  · have natLe := le_max_left lo hi
    have h := hlo n (natLe.trans hn)
    omega
  · have hz := hhi n ((le_max_right lo hi).trans hn)
    have hs : (s n : ℤ) ≤ 6 := by exact_mod_cast (slopes n).2
    dsimp [Z] at hz
    nlinarith [mul_nonneg (show 0 ≤ 6 - (s n : ℤ) by omega)
      (show 0 ≤ 6 + (s n : ℤ) by positivity)]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 12000 in
private theorem integer_positive_impossible (R u T N : ℕ)
    (hR : 4 ≤ R) (hT : 0 < T) (d : ℕ → Fin (6 * T + 1))
    (periodic : ∀ n, d (n + T) = d n)
    (affine : ∀ n, sequence R u (N + n + T) = sequence R u (N + n) + (d n).val)
    (positive : ∀ n, 0 < (d n).val) (integral : ∀ n, T ∣ (d n).val) : False := by
  let a (n : ℕ) := sequence R u (N + n)
  let s (n : ℕ) := (d n).val / T
  let index (n : ℕ) := N + n + 2
  let w (n : ℕ) : ℤ := ((index n : ℤ) + R - 1) * s n - a n
  have d_eq (n : ℕ) : T * s n = (d n).val := Nat.mul_div_cancel' (integral n)
  have s_bound (n : ℕ) : s n ≤ 6 := by
    by_contra! hbad
    have too := Nat.mul_lt_mul_of_pos_left hbad hT
    rw [d_eq n] at too
    have hval := (d n).isLt
    omega
  have period_at (n k : ℕ) : d (n + T * k) = d n := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, periodic, ih]
  have lift_step (n : ℕ) : a (n + T) = a n + (d n).val := by
    simpa only [a, Nat.add_assoc] using affine n
  have lift (n k : ℕ) : a (n + T * k) = a n + T * k * s n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, lift_step, ih, period_at, ← d_eq n]
      ring
  have step_at (n : ℕ) : a (n + 1) =
      if (a n).gcd (index n) = 1 then a n + index n + R else a n / (a n).gcd (index n) := by
    dsimp only [a, index]
    rw [show N + (n + 1) = N + n + 1 by omega, OMA.S_oeis_a262922.sequence]
  have lane (n : ℕ) :
      (a n = index n * s n ∧ a (n + 1) = s n ∧ s (n + 1) = 0) ∨
      ((a n).gcd (index n) = 1 ∧ a (n + 1) = a n + index n + R ∧ s (n + 1) = s n + 1) ∨
      (1 < (a n).gcd (index n) ∧ (a n).gcd (index n) * a (n + 1) = a n ∧
        (a n).gcd (index n) * s (n + 1) = s n) := by
    apply lane_update hT (by dsimp [index]; omega)
    intro k
    have actual := step_at (n + T * k)
    have index_lift : index (n + T * k) = index n + T * k := by dsimp [index]; omega
    rw [show n + T * k + 1 = (n + 1) + T * k by omega, lift (n + 1) k, lift n k, index_lift] at actual
    exact actual
  have w_succ (n : ℕ) : w (n + 1) = ((index n : ℤ) + R) * s (n + 1) - a (n + 1) := by
    have hindex : index (n + 1) = index n + 1 := by dsimp [index]; omega
    dsimp only [w]
    rw [hindex, Nat.cast_add, Nat.cast_one]
    ring
  let g (n : ℕ) := (a n).gcd (index n)
  have s_pos (n : ℕ) : 0 < s n := by
    by_contra! h
    have hh : s n = 0 := by omega
    have he := d_eq n
    rw [hh, mul_zero] at he
    have := positive n
    omega
  have regular (n : ℕ) :
      (g n = 1 ∧ s (n + 1) = s n + 1 ∧ w (n + 1) = w n + s n) ∨
      (1 < g n ∧ g n * a (n + 1) = a n ∧ g n * s (n + 1) = s n ∧
        (g n : ℤ) * w (n + 1) = w n + s n) := by
    rcases lane n with ⟨_, _, h⟩ | ⟨hg, ha, hs⟩ | ⟨hg, ha, hs⟩
    · exact ((Nat.ne_of_gt (s_pos (n + 1))) h).elim
    · refine Or.inl ⟨hg, hs, ?_⟩
      rw [w_succ n, ha, hs]
      dsimp only [w]
      push_cast
      ring
    · change g n * a (n + 1) = a n at ha
      change g n * s (n + 1) = s n at hs
      have ha' : (g n : ℤ) * (a (n + 1) : ℤ) = a n := by exact_mod_cast ha
      have hs' : (g n : ℤ) * (s (n + 1) : ℤ) = s n := by exact_mod_cast hs
      refine Or.inr ⟨hg, ha, hs, ?_⟩
      rw [w_succ n]
      dsimp only [w]
      rw [← ha', ← hs']
      ring
  have g_bound (n : ℕ) : g n ≤ 6 := by
    rcases regular n with ⟨hg, _, _⟩ | ⟨_, _, hs, _⟩
    · omega
    · exact (Nat.le_of_dvd (s_pos n) ⟨s (n + 1), hs.symm⟩).trans (s_bound n)
  have not_proportional (n : ℕ) (big : 6 < index n) :
      (a n : ℤ) - (index n : ℤ) * s n ≠ 0 := by
    intro eq
    have h : a n = index n * s n := by exact_mod_cast (sub_eq_zero.mp eq)
    have hg : g n = index n := by
      dsimp only [g]
      rw [h]
      exact Nat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right _ _)
    have := g_bound n
    omega
  obtain ⟨onset, inside⟩ := bounded_offset s w (fun n => ⟨s_pos n, s_bound n⟩) (by
    intro n
    rcases regular n with ⟨_, hs, hw⟩ | ⟨hg, _, hs, hw⟩
    · exact Or.inl ⟨hs, hw⟩
    · exact Or.inr ⟨g n, hg, hs, hw⟩)

  -- Choose a landing index divisible by both factors needed in the final cases.
  let scale := index onset + 37
  let k := (R - 3) * max 1 (R - 4) * scale
  let stop := 12 * k - (N + 2)
  let start := stop - 36
  have factor_pos : 0 < (R - 3) * max 1 (R - 4) := by
    apply Nat.mul_pos (by omega)
    exact lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _)
  have hk : scale ≤ k := Nat.le_mul_of_pos_left _ factor_pos
  have hsize : N + onset + 2 + 37 ≤ k := hk
  have stop_index : index stop = 12 * k := by dsimp only [index, stop]; omega
  have time_bound : onset ≤ start := by dsimp only [start, stop]; omega
  have stop_eq : start + 36 = stop := by dsimp only [start, stop]; omega
  have start_mod : index start % 12 = 0 := by dsimp only [index, start, stop]; omega
  have large : 6 < index stop := by dsimp only [index, stop]; omega

  let K := (R - 1) % 12
  let projected (J r s : ℕ) (w : ℤ) := ((r : ℤ).gcd ((J : ℤ) * s - w)).gcd 12
  let moves (J r s : ℕ) (w : ℤ) : List (ℕ × ℤ) :=
    (if projected J r s w = 1 ∧ s < 6 then [(s + 1, w + s)] else []) ++
    ((List.range 7).filterMap fun q =>
      if 1 < q ∧ q.gcd 12 = projected J r s w ∧ q ∣ s ∧ w % (q : ℤ) = 0 then
        some (s / q, (w + s) / (q : ℤ)) else none)
  have check_step (n : ℕ) : (s (n + 1), w (n + 1)) ∈ moves K (index n % 12) (s n) (w n) := by
    let c := (K : ℤ) * s n - w n
    let δ := (a n : ℤ) - (index n : ℤ) * s n
    have offset : ((R : ℤ) - 1) * s n - w n = δ := by dsimp [w, δ]; ring
    have mod_eq : c % 12 = δ % 12 :=
      (model_offset_mod R (s n) (w n) (by omega)).trans (congrArg (· % 12) offset)
    have gcd_eq : projected K (index n % 12) (s n) (w n) = (g n).gcd 12 := by
      change (((index n % 12 : ℕ) : ℤ).gcd c).gcd 12 = _
      rw [Int.natCast_mod]
      change (((index n : ℤ) % 12).gcd c).gcd 12 = _
      rw [gcd_project_left, ← gcd_project_right (index n : ℤ) c, mod_eq,
        gcd_project_right, Int.gcd_comm (index n : ℤ) δ]
      exact congrArg (·.gcd 12) (gcd_offset (a n) (index n) (s n))
    apply List.mem_append.mpr
    rcases regular n with ⟨hg, hs, hw⟩ | ⟨hg, _, hs, hw⟩
    · have bits : projected K (index n % 12) (s n) (w n) = 1 ∧ s n < 6 := by
        rw [gcd_eq, hg]
        exact ⟨by decide, by have := s_bound (n + 1); omega⟩
      exact Or.inl (by rw [if_pos bits, hs, hw]; simp)
    · have hsDvd : g n ∣ s n := ⟨s (n + 1), hs.symm⟩
      have wDvd : w n % (g n : ℤ) = 0 := by
        apply Int.emod_eq_zero_of_dvd
        refine ⟨w (n + 1) - (s (n + 1) : ℤ), ?_⟩
        have hc : (g n : ℤ) * (s (n + 1) : ℤ) = s n := by exact_mod_cast hs
        calc
          w n = w n + (s n : ℤ) - s n := by ring
          _ = (g n : ℤ) * (w (n + 1) - (s (n + 1) : ℤ)) := by rw [← hw, ← hc]; ring
      have sDiv : s (n + 1) = s n / g n := by rw [← hs, Nat.mul_div_cancel_left _ (by omega)]
      have wDiv : w (n + 1) = (w n + s n) / (g n : ℤ) :=
        (Int.ediv_eq_of_eq_mul_right (by exact_mod_cast (by omega : g n ≠ 0)) hw.symm).symm
      apply Or.inr
      apply List.mem_filterMap.mpr
      refine ⟨g n, List.mem_range.mpr (by have := g_bound n; omega), ?_⟩
      rw [if_pos ⟨hg, gcd_eq.symm, hsDvd, wDvd⟩, sDiv, wDiv]

  -- Make the finite check independent of the actual value of R.
  let initial : List (ℕ × ℤ) := (List.range 6).flatMap fun s =>
    (List.range 43).map fun w => (s + 1, (w : ℤ))
  let travel (J : ℕ) : ℕ → List (ℕ × ℤ) := Nat.rec initial
    (fun t states => states.flatMap fun (s, w) => moves J (t % 12) s w)
  have certified : ∀ J : Fin 12,
      (travel J.val 36).all (fun x => decide (x = (2, 4) ∨ x = (3, 9))) = true := by decide +kernel
  have trace (t : ℕ) : (s (start + t), w (start + t)) ∈ travel K t := by
    induction t with
    | zero =>
      change (s start, w start) ∈ initial
      have ⟨h0, h42⟩ := inside start time_bound
      apply List.mem_flatMap.mpr
      refine ⟨s start - 1, List.mem_range.mpr (by have := s_bound start; omega), ?_⟩
      have hw : ((w start).toNat : ℤ) = w start := Int.toNat_of_nonneg h0
      have member : (w start).toNat ∈ List.range 43 := List.mem_range.mpr (by omega)
      refine (List.mem_map (f := fun n : ℕ => (s start - 1 + 1, (n : ℤ))) (l := List.range 43)).mpr
        ⟨(w start).toNat, member, ?_⟩
      rw [hw, show s start - 1 + 1 = s start by have := s_pos start; omega]
    | succ t ih =>
      change (s (start + (t + 1)), w (start + (t + 1))) ∈
        (travel K t).flatMap (fun (s, w) => moves K (t % 12) s w)
      apply List.mem_flatMap.mpr
      refine ⟨(s (start + t), w (start + t)), ih, ?_⟩
      have residue : index (start + t) % 12 = t % 12 := by
        rw [show index (start + t) = index start + t by dsimp [index]; omega, Nat.add_mod, start_mod]
        simp
      have h := check_step (start + t)
      rw [residue] at h
      simpa only [Nat.add_assoc] using h
  have member := trace 36
  rw [stop_eq] at member
  have cert := certified ⟨K, by exact Nat.mod_lt _ (by decide)⟩
  have pair : (s stop, w stop) = (2, 4) ∨ (s stop, w stop) = (3, 9) :=
    of_decide_eq_true ((List.all_eq_true.mp cert) _ member)
  obtain ⟨p, pcase, ps, pw⟩ : ∃ p : ℕ, (p = 2 ∨ p = 3) ∧ s stop = p ∧ w stop = (p : ℤ) ^ 2 := by
    rcases pair with a | a
    · exact ⟨2, Or.inl rfl, congrArg Prod.fst a, congrArg Prod.snd a⟩
    · exact ⟨3, Or.inr rfl, congrArg Prod.fst a, congrArg Prod.snd a⟩
  have ppos : 0 < p := by rcases pcase with rfl | rfl <;> decide
  have pLo : 2 ≤ p := by rcases pcase with rfl | rfl <;> decide
  have pHi : p ≤ 3 := by rcases pcase with rfl | rfl <;> decide
  let gap := R - (p + 1)
  have land : (a stop : ℤ) - (index stop : ℤ) * p = ((p * gap : ℕ) : ℤ) := by
    have h : (p : ℤ) ^ 2 = ((index stop : ℤ) + R - 1) * p - a stop := by
      simpa only [w, ps] using pw.symm
    dsimp only [gap]
    rw [Nat.cast_mul, Int.natCast_sub (by omega : p + 1 ≤ R)]
    push_cast
    nlinarith only [h]
  have gap_pos : 0 < gap := by
    by_contra! h
    have z : gap = 0 := by omega
    rw [z, mul_zero] at land
    exact not_proportional stop large (by simpa only [ps, Nat.cast_zero] using land)
  have anchor_dvd : p * gap ∣ index stop := by
    rw [stop_index]
    rcases pcase with rfl | rfl
    · refine ⟨6 * max 1 (R - 4) * scale, ?_⟩
      change 12 * k = 2 * (R - 3) * (6 * max 1 (R - 4) * scale)
      dsimp [k]
      ring
    · have hgap : 1 ≤ R - 4 := gap_pos
      refine ⟨4 * (R - 3) * scale, ?_⟩
      change 12 * k = 3 * (R - 4) * (4 * (R - 3) * scale)
      dsimp [k]
      rw [max_eq_right hgap]
      ring
  have gcd_dvd : p * gap ∣ g stop := by
    change p * gap ∣ (a stop).gcd (index stop)
    rw [← gcd_offset (a stop) (index stop) p, land]
    exact Nat.dvd_gcd (dvd_refl _) anchor_dvd
  have lowerG : p ≤ g stop :=
    (Nat.le_mul_of_pos_right p gap_pos).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) gcd_dvd)
  have next_lane : g stop * s (stop + 1) = p ∧ (g stop : ℤ) * w (stop + 1) = (p : ℤ)^2 + p := by
    rcases regular stop with ⟨hg, _, _⟩ | ⟨_, _, hs, hw⟩
    · omega
    · exact ⟨hs.trans ps, by simpa only [ps, pw] using hw⟩
  have upperG : g stop ≤ p := by
    rw [← next_lane.1]
    exact Nat.le_mul_of_pos_right _ (s_pos (stop + 1))
  have g_eq : g stop = p := le_antisymm upperG lowerG
  have prod_le : p * gap ≤ p := by
    have h : p * gap ≤ g stop := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) gcd_dvd
    rwa [g_eq] at h
  have prod_eq : p * gap = p := le_antisymm prod_le (Nat.le_mul_of_pos_right _ gap_pos)
  have gap_eq : gap = 1 := Nat.eq_of_mul_eq_mul_left ppos (by simpa only [mul_one] using prod_eq)
  have R_eq : R = p + 2 := by dsimp [gap] at gap_eq; omega
  have nextS : s (stop + 1) = 1 := Nat.eq_of_mul_eq_mul_left ppos (by simpa only [g_eq, mul_one] using next_lane.1)
  have nextW : w (stop + 1) = (p : ℤ) + 1 := by
    have h := next_lane.2
    rw [g_eq] at h
    have h' : (p : ℤ) * w (stop + 1) = (p : ℤ) * ((p : ℤ) + 1) := by rw [h]; ring
    exact mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt ppos)) h'
  apply not_proportional (stop + 1) (by dsimp [index] at *; omega)
  have h : (p : ℤ) + 1 = ((index (stop + 1) : ℤ) + R - 1) - a (stop + 1) := by
    simpa only [w, nextS, Nat.cast_one, mul_one] using nextW.symm
  rw [R_eq] at h
  push_cast at h
  rw [nextS, Nat.cast_one, mul_one]
  linarith

/-- Positive fractional slopes with only odd reduced denominators. -/
def H1 : Prop := ∀ R u T N : ℕ, 4 ≤ R → 0 < u → 0 < T →
  ∀ d : ℕ → Fin (6*T+1), (
    (∀ n, d (n+T) = d n) ∧
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) ∧
    (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) ∧
    ∃ r < T, T ≤ (d r).val) → (∀ n, 0 < (d n).val) → 
  (∃ n, ¬ T ∣ (d n).val) → (∀ n, Odd (T / T.gcd (d n).val)) → False

/-- Positive slopes with at least one even reduced denominator. -/
def H2 : Prop := ∀ R u T N : ℕ, 4 ≤ R → 0 < u → 0 < T →
  ∀ d : ℕ → Fin (6*T+1), (
    (∀ n, d (n+T) = d n) ∧
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) ∧
    (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) ∧
    ∃ r < T, T ≤ (d r).val) → (∀ n, 0 < (d n).val) → 
  (∃ n, Even (T / T.gcd (d n).val)) → False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R1.H1 := by
  intro oddCase evenCase R u T N hR hu hT d hdata hpositive
  by_cases allIntegral : ∀ n, T ∣ (d n).val
  · exact integer_positive_impossible R u T N hR hT d hdata.1 hdata.2.1 hpositive allIntegral
  · have fractional : ∃ n, ¬ T ∣ (d n).val := not_forall.mp allIntegral
    by_cases anEven : ∃ n, Even (T / T.gcd (d n).val)
    · exact evenCase R u T N hR hu hT d hdata hpositive anEven
    · have allOdd (n : ℕ) : Odd (T / T.gcd (d n).val) :=
        (Nat.even_or_odd _).resolve_left (fun h => anEven ⟨n, h⟩)
      exact oddCase R u T N hR hu hT d hdata hpositive fractional allOdd

end OMA.R_oeis_a262922_R1_H1_R3
