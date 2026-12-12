import OMAReductions.R_oeis_a262922_R1

/-!
# The constant-lane case of the affine tail

When every increment is divisible by the period, the recurrence has integer slopes.
At a transition from a positive slope to zero, the new value is that previous slope,
so it is between one and six. The state records the slope and a signed offset. Residues
modulo four give an overapproximation of the additions, divisions, and proportional
steps. The kernel checks that no such reset state permits 21 further steps.

The two remaining hypotheses distinguish odd and even reduced denominators.
-/

namespace OMA.R_oeis_a262922_R1_H2_R1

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

-- Taking the gcd with four allows both entries to be replaced by residues.
private theorem gcd_project_left (a b : ℤ) : ((a % 4).gcd b).gcd 4 = (a.gcd b).gcd 4 := by
  change (↑((a % 4).gcd b) : ℤ).gcd (4 : ℤ) = (↑(a.gcd b) : ℤ).gcd (4 : ℤ)
  rw [Int.gcd_right_comm (a % 4) b 4, Int.gcd_right_comm a b 4, Int.gcd_emod]

private theorem gcd_project_right (a b : ℤ) : (a.gcd (b % 4)).gcd 4 = (a.gcd b).gcd 4 := by
  rw [Int.gcd_comm a, Int.gcd_comm a]
  exact gcd_project_left b a

private theorem model_offset_mod (R s : ℕ) (w : ℤ) (hR : 1 ≤ R) :
    (((((R - 1) % 4 : ℕ) : ℤ) * s) - w) % 4 = (((R : ℤ) - 1) * s - w) % 4 := by
  have h : (((R - 1) % 4 : ℕ) : ℤ) ≡ (R : ℤ) - 1 [ZMOD 4] := by
    change (((R - 1) % 4 : ℕ) : ℤ) % 4 = ((R : ℤ) - 1) % 4
    rw [Int.natCast_mod]
    change ((↑(R - 1) : ℤ) % 4) % 4 = ((R : ℤ) - 1) % 4
    rw [Int.emod_emod, Int.natCast_sub hR, Int.natCast_one]
  exact (h.mul_right (s : ℤ)).sub_right w

-- The residue test allows each divisor at most six with the correct gcd with four.
private theorem projected_update {R index a b s t : ℕ} {w v : ℤ}
    (hR : 4 ≤ R) (ha : 0 < a) (hs : s ≤ 6) (ht : t ≤ 6)
    (small : s = 0 → a ≤ 6)
    (hw : w = ((index : ℤ) + R - 1) * s - a)
    (hv : v = ((index : ℤ) + R) * t - b)
    (update : (a = index * s ∧ b = s ∧ t = 0) ∨
      (a.gcd index = 1 ∧ b = a + index + R ∧ t = s + 1) ∨
      (1 < a.gcd index ∧ a.gcd index * b = a ∧ a.gcd index * t = s)) :
    let c := (((R - 1) % 4 : ℕ) : ℤ) * s - w
    let g := (((index % 4 : ℕ) : ℤ).gcd c).gcd 4
    ((0 < s ∧ 3 * (s : ℤ) ≤ w ∧ c % 4 = 0 ∧ t = 0 ∧ v = -(s : ℤ)) ∨
      (g = 1 ∧ s < 6 ∧ t = s + 1 ∧ v = w + s) ∨
      (∃ d : ℕ, 1 < d ∧ d ≤ 6 ∧ d.gcd 4 = g ∧ d ∣ s ∧ w % (d : ℤ) = 0 ∧
        t = s / d ∧ v = (w + s) / (d : ℤ))) ∧ (t = 0 → b ≤ 6) := by
  let c := (((R - 1) % 4 : ℕ) : ℤ) * s - w
  let g := (((index % 4 : ℕ) : ℤ).gcd c).gcd 4
  let δ := (a : ℤ) - (index : ℤ) * s
  have offset : ((R : ℤ) - 1) * s - w = δ := by rw [hw]; dsimp [δ]; ring
  have hm : c % 4 = δ % 4 := (model_offset_mod R s w (by omega)).trans (congrArg (· % 4) offset)
  have hg : g = (a.gcd index).gcd 4 := by
    dsimp only [g]
    rw [Int.natCast_mod]
    change (((index : ℤ) % 4).gcd c).gcd 4 = _
    rw [gcd_project_left, ← gcd_project_right (index : ℤ) c, hm,
      gcd_project_right, Int.gcd_comm (index : ℤ) δ]
    exact congrArg (·.gcd 4) (gcd_offset a index s)
  rcases update with ⟨haEq, hbEq, htEq⟩ | ⟨hcoprime, hadd, hsAdd⟩ | ⟨hgt, hdiv, hsDiv⟩
  · have hpositive : 0 < s := by
      by_contra! hz
      have hz' : s = 0 := by omega
      simp [hz'] at haEq
      omega
    have heq : w = ((R : ℤ) - 1) * s := by rw [hw, haEq]; push_cast; ring
    have hbound : 3 * (s : ℤ) ≤ w := by
      have hRi : (4 : ℤ) ≤ R := by exact_mod_cast hR
      rw [heq]
      nlinarith [mul_nonneg (show 0 ≤ (R : ℤ) - 4 by omega) (show 0 ≤ (s : ℤ) by positivity)]
    have hmodZero : c % 4 = 0 := by rw [hm]; simp [δ, haEq]
    exact ⟨Or.inl ⟨hpositive, hbound, hmodZero, htEq, by simp [hv, hbEq, htEq]⟩,
      fun _ => hbEq ▸ hs⟩
  · have hg1 : g = 1 := by rw [hg, hcoprime]; decide
    have heq : v = w + s := by rw [hw, hv, hadd, hsAdd]; push_cast; ring
    exact ⟨Or.inr (Or.inl ⟨hg1, by omega, hsAdd, heq⟩), fun h => by omega⟩
  · let divisor := a.gcd index
    change 1 < divisor at hgt
    change divisor * b = a at hdiv
    change divisor * t = s at hsDiv
    have dvd_s : divisor ∣ s := ⟨t, hsDiv.symm⟩
    have le_six : divisor ≤ 6 := by
      by_cases hs0 : s = 0
      · exact (Nat.le_of_dvd ha (Nat.gcd_dvd_left a index)).trans (small hs0)
      · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) dvd_s).trans hs
    have htq : t = s / divisor := by rw [← hsDiv, Nat.mul_div_cancel_left _ (by omega)]
    have hdv : (divisor : ℤ) * (b : ℤ) = a := by exact_mod_cast hdiv
    have hdts : (divisor : ℤ) * (t : ℤ) = s := by exact_mod_cast hsDiv
    have hwv : w + (s : ℤ) = (divisor : ℤ) * v := by
      rw [hw, hv, ← hdv, ← hdts]
      ring
    have hvq : v = (w + (s : ℤ)) / (divisor : ℤ) :=
      (Int.ediv_eq_of_eq_mul_right (by exact_mod_cast (by omega : divisor ≠ 0)) hwv).symm
    have hw0 : w % (divisor : ℤ) = 0 := by
      apply Int.emod_eq_zero_of_dvd
      refine ⟨v - t, ?_⟩
      calc
        w = w + (s : ℤ) - s := by ring
        _ = (divisor : ℤ) * (v - t) := by rw [hwv, ← hdts]; ring
    refine ⟨Or.inr (Or.inr ⟨divisor, hgt, le_six, hg.symm, dvd_s, hw0, htq, hvq⟩), ?_⟩
    intro ht0
    have hs0 : s = 0 := by simpa [ht0] using hsDiv.symm
    have hbq : b = a / divisor := by rw [← hdiv, Nat.mul_div_cancel_left _ (by omega)]
    rw [hbq]
    exact (Nat.div_le_self a divisor).trans (small hs0)

private theorem sequence_positive (R u : ℕ) (hu : 0 < u) (n : ℕ) : 0 < sequence R u n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [OMA.S_oeis_a262922.sequence]
    split
    · omega
    · exact Nat.div_pos (Nat.gcd_le_left _ ih) (Nat.gcd_pos_of_pos_left _ ih)

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 12000 in
private theorem integer_reset_impossible (R u T N : ℕ)
    (hR : 4 ≤ R) (hu : 0 < u) (hT : 0 < T) (d : ℕ → Fin (6 * T + 1))
    (periodic : ∀ n, d (n + T) = d n)
    (affine : ∀ n, sequence R u (N + n + T) = sequence R u (N + n) + (d n).val)
    (high : ∃ r < T, T ≤ (d r).val) (zero : ∃ n, (d n).val = 0)
    (integral : ∀ n, T ∣ (d n).val) : False := by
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

  -- A positive-to-zero transition supplies a seed for the finite check.
  obtain ⟨r, _, hr⟩ := high
  obtain ⟨z, hz⟩ := zero
  have rs : 0 < s r := by
    by_contra! h
    have h0 : s r = 0 := by omega
    have eq := d_eq r
    rw [h0, mul_zero] at eq
    omega
  have boundary : ∃ n, 0 < s n ∧ s (n + 1) = 0 := by
    by_contra! noBoundary
    have persist (k : ℕ) : 0 < s (r + k) := by
      induction k with
      | zero => simpa using rs
      | succ k ih => exact Nat.pos_of_ne_zero (noBoundary (r + k) ih)
    have lifted_zero : s (z + T * (r + 1)) = 0 := by simp [s, period_at, hz]
    have le_mul := Nat.mul_le_mul_right (r + 1) (show 1 ≤ T by omega)
    have le_zero : r ≤ z + T * (r + 1) := by
      simp only [Nat.one_mul] at le_mul
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le le_zero
    rw [hk] at lifted_zero
    exact (Nat.ne_of_gt (persist k)) lifted_zero
  obtain ⟨n, hnpos, hnzero⟩ := boundary
  have reset : a (n + 1) = s n := by
    rcases lane n with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact h
    · omega
    · rw [hnzero, mul_zero] at h
      omega

  let step (K r s : ℕ) (w : ℤ) : List (ℕ × ℤ) :=
    let c := (K : ℤ) * s - w
    let g := ((r : ℤ).gcd c).gcd 4
    let reset := if 0 < s ∧ 3 * (s : ℤ) ≤ w ∧ c % 4 = 0 then [(0, -(s : ℤ))] else []
    let add := if g = 1 ∧ s < 6 then [(s + 1, w + s)] else []
    let divide := (List.range 7).filterMap fun d =>
      if 1 < d ∧ d.gcd 4 = g ∧ d ∣ s ∧ w % (d : ℤ) = 0 then some (s / d, (w + s) / (d : ℤ)) else none
    reset ++ (add ++ divide)
  let paths (K r p : ℕ) : ℕ → List (ℕ × ℤ) :=
    Nat.rec [(0, -(p : ℤ))] (fun j states => states.flatMap (fun (s, w) => step K ((r + j) % 4) s w))
  have no_path : ∀ K r : Fin 4, ∀ p : Fin 6, paths K.val r.val (p.val + 1) 21 = [] := by
    decide +kernel

  have advance (j : ℕ) (small : s j = 0 → a j ≤ 6) :
      (s (j + 1), w (j + 1)) ∈ step ((R - 1) % 4) (index j % 4) (s j) (w j) ∧
        (s (j + 1) = 0 → a (j + 1) ≤ 6) := by
    obtain ⟨outcome, bound⟩ := projected_update (w := w j) (v := w (j + 1))
      hR (sequence_positive R u hu (N + j))
      (s_bound j) (s_bound (j + 1)) small rfl (w_succ j) (lane j)
    refine ⟨List.mem_append.mpr ?_, bound⟩
    rcases outcome with ⟨pos, wb, cz, sz, weq⟩ | ⟨g1, smalls, se, weq⟩ |
      ⟨div, divLarge, divSmall, gd, divs, dw, se, weq⟩
    · exact Or.inl (by rw [if_pos ⟨pos, wb, cz⟩, sz, weq]; simp)
    · exact Or.inr (List.mem_append.mpr (Or.inl (by rw [if_pos ⟨g1, smalls⟩, se, weq]; simp)))
    · apply Or.inr (List.mem_append.mpr (Or.inr ?_))
      apply List.mem_filterMap.mpr
      exact ⟨div, List.mem_range.mpr (by omega), by rw [if_pos ⟨divLarge, gd, divs, dw⟩, se, weq]⟩

  let start := n + 1
  have trace (j : ℕ) :
      (s (start + j), w (start + j)) ∈ paths ((R - 1) % 4) (index start % 4) (s n) j ∧
        (s (start + j) = 0 → a (start + j) ≤ 6) := by
    induction j with
    | zero =>
      change (s (n + 1), w (n + 1)) ∈ [(0, -(s n : ℤ))] ∧ (s (n + 1) = 0 → a (n + 1) ≤ 6)
      refine ⟨?_, fun _ => reset ▸ s_bound n⟩
      simp [w, hnzero, reset]
    | succ j ih =>
      have after := advance (start + j) ih.2
      have residue : (index start % 4 + j) % 4 = index (start + j) % 4 := by
        rw [Nat.mod_add_mod]
        congr 1
        dsimp [index]
        omega
      refine ⟨?_, by simpa only [Nat.add_assoc] using after.2⟩
      change (s (start + (j + 1)), w (start + (j + 1))) ∈
        (paths ((R - 1) % 4) (index start % 4) (s n) j).flatMap
          (fun (s, w) => step ((R - 1) % 4) ((index start % 4 + j) % 4) s w)
      apply List.mem_flatMap.mpr
      refine ⟨(s (start + j), w (start + j)), ih.1, ?_⟩
      rw [residue]
      simpa only [Nat.add_assoc] using after.1

  have empty := no_path ⟨(R - 1) % 4, Nat.mod_lt _ (by decide)⟩
    ⟨index start % 4, Nat.mod_lt _ (by decide)⟩ ⟨s n - 1, by have := s_bound n; omega⟩
  change paths ((R - 1) % 4) (index start % 4) (s n - 1 + 1) 21 = [] at empty
  rw [show s n - 1 + 1 = s n by omega] at empty
  have impossible := (trace 21).1
  rw [empty] at impossible
  exact List.not_mem_nil impossible

/-- A fractional slope occurs, and every reduced denominator is odd. -/
def H1 : Prop := ∀ R u T N : ℕ, 4 ≤ R → 0 < u → 0 < T →
  ∀ d : ℕ → Fin (6*T+1), (
    (∀ n, d (n+T) = d n) ∧
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) ∧
    (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) ∧
    ∃ r < T, T ≤ (d r).val) → (∃ n, (d n).val = 0) → 
  (∃ n, ¬ T ∣ (d n).val) → (∀ n, Odd (T / T.gcd (d n).val)) → False

/-- Some slope has an even reduced denominator. -/
def H2 : Prop := ∀ R u T N : ℕ, 4 ≤ R → 0 < u → 0 < T →
  ∀ d : ℕ → Fin (6*T+1), (
    (∀ n, d (n+T) = d n) ∧
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) ∧
    (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) ∧
    ∃ r < T, T ≤ (d r).val) → (∃ n, (d n).val = 0) → 
  (∃ n, Even (T / T.gcd (d n).val)) → False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R1.H2 := by
  intro oddCase evenCase R u T N hR hu hT d hdata hzero
  by_cases allIntegral : ∀ n, T ∣ (d n).val
  · exact integer_reset_impossible R u T N hR hu hT d hdata.1 hdata.2.1 hdata.2.2.2 hzero allIntegral
  · have fractional : ∃ n, ¬ T ∣ (d n).val := not_forall.mp allIntegral
    by_cases anEven : ∃ n, Even (T / T.gcd (d n).val)
    · exact evenCase R u T N hR hu hT d hdata hzero anEven
    · have allOdd (n : ℕ) : Odd (T / T.gcd (d n).val) :=
        (Nat.even_or_odd _).resolve_left (fun h => anEven ⟨n, h⟩)
      exact oddCase R u T N hR hu hT d hdata hzero fractional allOdd

end OMA.R_oeis_a262922_R1_H2_R1
