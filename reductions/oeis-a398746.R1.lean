import OMAStatements.S_oeis_a398746

namespace OMA.R_oeis_a398746_R1

open OMA.S_oeis_a398746 Filter Function
open scoped BigOperators Topology

/-- Bounded halting after the forced initial even step and at most `t` more steps. -/
private def short (t k : ℕ) : Prop :=
  advance^[t + 1] (some (2 * (k + 1), 0)) = none

private noncomputable def shortCount (t n : ℕ) : ℕ :=
  open Classical in ((Finset.range n).filter (short t)).card

private noncomputable def lateCount (t n : ℕ) : ℕ :=
  open Classical in ((Finset.range n).filter (fun k => Halts (2 * (k + 1)) ∧ ¬ short t k)).card

/-- Probability of a halt within the next `t` fair steps from counter `b`. -/
private noncomputable def ruin : ℕ → ℕ → ℝ
  | 0, _ => 0
  | t + 1, b => (ruin t (b + 2) + (if b = 0 then 1 else ruin t (b - 1))) / 2

private theorem shift_halts (t x b j : ℕ) :
    advance^[t] (some (x + 2 ^ t * j, b)) = none ↔
      advance^[t] (some (x, b)) = none := by
  induction t generalizing x b j with
  | zero => simp
  | succ t ih =>
    let q := 2 ^ t * j
    have hx : x + 2 ^ (t + 1) * j = x + 2 * q := by simp [q, pow_succ]; ring
    have hp : (x + 2 * q) % 2 = x % 2 := by omega
    have hstep : x + 2 * q + (x + 2 * q) / 2 = x + x / 2 + 3 * q := by omega
    have hshift : 3 * q = 2 ^ t * (3 * j) := by dsimp [q]; ring
    rw [hx]
    simp only [iterate_succ_apply, advance, hp, hstep, hshift]
    by_cases he : x % 2 = 0
    · simpa only [if_pos he] using ih (x + x / 2) (b + 2) (3 * j)
    · by_cases hb : b = 0
      · simp only [if_neg he, if_pos hb]
      · simpa only [if_neg he, if_neg hb] using ih (x + x / 2) (b - 1) (3 * j)

private theorem short_periodic (t : ℕ) : Periodic (short t) (2 ^ t) := by
  intro k
  have h : 2 * (k + 2 ^ t + 1) = 2 * (k + 1) + 2 ^ (t + 1) * 1 := by
    rw [pow_succ]
    ring
  exact propext (by simpa only [short, h] using shift_halts (t + 1) (2 * (k + 1)) 0 1)

private theorem proportion_eq_split (t n : ℕ) :
    proportion n = (shortCount t n : ℝ) / n + (lateCount t n : ℝ) / n := by
  classical
  let early := (Finset.range n).filter (short t)
  let late := (Finset.range n).filter (fun k => Halts (2 * (k + 1)) ∧ ¬ short t k)
  have disj : Disjoint early late := by
    refine Finset.disjoint_left.mpr fun k hk hl => ?_
    exact (Finset.mem_filter.mp hl).2.2 (Finset.mem_filter.mp hk).2
  have partition : early ∪ late = (Finset.range n).filter (fun k => Halts (2 * (k + 1))) := by
    ext k
    simp only [early, late, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hk, hs⟩ | ⟨hk, hh, _⟩)
      · exact ⟨hk, t + 1, hs⟩
      · exact ⟨hk, hh⟩
    · rintro ⟨hk, hh⟩
      by_cases hs : short t k
      · exact Or.inl ⟨hk, hs⟩
      · exact Or.inr ⟨hk, hh, hs⟩
  have hc := Finset.card_union_of_disjoint disj
  rw [partition] at hc
  unfold proportion shortCount lateCount
  rw [hc, Nat.cast_add, add_div]

private theorem periodic_count_limit (p : ℕ → Prop) {m : ℕ} (hm : 0 < m)
    (hp : Periodic p m) :
    let count (n : ℕ) := open Classical in ((Finset.range n).filter p).card
    Tendsto (fun n : ℕ => (count n : ℝ) / n) atTop (𝓝 ((count m : ℝ) / m)) := by
  classical
  dsimp only
  let v (i : ℕ) : ℝ := if p i then 1 else 0
  let s (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, v i
  have hcard (n : ℕ) : ((((Finset.range n).filter p).card : ℕ) : ℝ) = s n := by
    simp [s, v]
  have hshift (i : ℕ) : v (m + i) = v i := by
    simp only [v, Nat.add_comm m i, hp i]
  have hs (q r : ℕ) : s (q * m + r) = (q : ℝ) * s m + s r := by
    induction q with
    | zero => simp
    | succ q ih =>
      have he : (q + 1) * m + r = m + (q * m + r) := by ring
      rw [he]
      change (∑ i ∈ Finset.range (m + (q * m + r)), v i) = _
      rw [Finset.sum_range_add]
      simp only [hshift, Nat.cast_succ]
      change s m + s (q * m + r) = _
      rw [ih]
      ring
  have hnonneg (r : ℕ) : 0 ≤ s r := by rw [← hcard]; positivity
  have hle (r : ℕ) : s r ≤ r := by
    rw [← hcard]
    exact_mod_cast ((Finset.card_filter_le (Finset.range r) p).trans_eq (Finset.card_range r))
  simp only [hcard]
  have hM : 0 < (m : ℝ) := by exact_mod_cast hm
  have hErr : Tendsto (fun n : ℕ => (m : ℝ) / n) atTop (𝓝 0) := by
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (m : ℝ)) atTop (𝓝 m)).div_atTop
      tendsto_natCast_atTop_atTop
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0, (tendsto_order.mp hErr).2 ε hε] with n hn herr
  rw [Real.dist_eq]
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : ((n % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt n hm
  have hq : (n / m : ℕ) * m + n % m = n := by
    rw [add_comm, mul_comm, Nat.mod_add_div]
  have hqReal : ((n / m : ℕ) : ℝ) * m + (n % m : ℕ) = (n : ℝ) := by exact_mod_cast hq
  have hsn := hs (n / m) (n % m)
  rw [hq] at hsn
  have hc0 : 0 ≤ s m / m := div_nonneg (hnonneg m) hM.le
  have hc1 : s m / m ≤ 1 := (div_le_iff₀ hM).2 (by simpa using hle m)
  have hscaled : (n : ℝ) * (s m / m) = ((n / m : ℕ) : ℝ) * s m + (n % m : ℕ) * (s m / m) := by
    rw [← hqReal, add_mul]
    field_simp
  have heq : s n / n - s m / m = (s (n % m) - (n % m : ℕ) * (s m / m)) / n := by
    apply (eq_div_iff hN.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hN.ne', mul_comm (s m / m), hscaled, hsn]
    ring
  have hmul0 : 0 ≤ ((n % m : ℕ) : ℝ) * (s m / m) := mul_nonneg (by positivity) hc0
  have hmul1 : ((n % m : ℕ) : ℝ) * (s m / m) ≤ (n % m : ℕ) := by
    simpa using mul_le_mul_of_nonneg_left hc1 (show 0 ≤ ((n % m : ℕ) : ℝ) by positivity)
  have habs : |s (n % m) - (n % m : ℕ) * (s m / m)| ≤ m := by
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [hnonneg (n % m), hle (n % m)]
  rw [heq, abs_div, abs_of_pos hN]
  exact (div_le_div_of_nonneg_right habs hN.le).trans_lt herr

/-- In a full binary residue period the bounded halting frequency is the
finite-horizon ruin probability after the forced first step. -/
def H1 : Prop := ∀ t : ℕ, (shortCount t (2 ^ t) : ℝ) / (2 ^ t : ℕ) = ruin t 2

/-- The independent fair walk from counter two has the stated ruin probability. -/
def H2 : Prop := Tendsto (fun t => ruin t 2) atTop (𝓝 (Real.sqrt 5 - 2))

/-- Starts that eventually halt but survive the cutoff have vanishing upper density. -/
def H3 : Prop := ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, ∀ᶠ n : ℕ in atTop,
  (lateCount t n : ℝ) / n < ε

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a398746.main := by
  intro hperiod hwalk hlate
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hsmall : 0 < ε / 3 := by positivity
  obtain ⟨T, hT⟩ := hlate (ε / 3) hsmall
  obtain ⟨t, ht, hw⟩ := ((eventually_ge_atTop T).and
    (Metric.tendsto_nhds.mp hwalk (ε / 3) hsmall)).exists
  have hf : Tendsto (fun n : ℕ => (shortCount t n : ℝ) / n) atTop (𝓝 (ruin t 2)) := by
    rw [← hperiod t]
    exact periodic_count_limit (short t) (by positivity) (short_periodic t)
  rw [Real.dist_eq] at hw
  filter_upwards [hT t ht, Metric.tendsto_nhds.mp hf (ε / 3) hsmall] with n hd hs
  rw [Real.dist_eq] at hs ⊢
  let b : ℝ := (shortCount t n : ℝ) / n
  let d : ℝ := (lateCount t n : ℝ) / n
  change |b - ruin t 2| < ε / 3 at hs
  change d < ε / 3 at hd
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hsum : proportion n = b + d := proportion_eq_split t n
  rw [hsum, show b + d - (Real.sqrt 5 - 2) =
    ((b - ruin t 2) + (ruin t 2 - (Real.sqrt 5 - 2))) + d by ring]
  calc
    _ ≤ |(b - ruin t 2) + (ruin t 2 - (Real.sqrt 5 - 2))| + |d| := abs_add_le _ _
    _ ≤ (|b - ruin t 2| + |ruin t 2 - (Real.sqrt 5 - 2)|) + d := by
      rw [abs_of_nonneg hd0]
      linarith only [abs_add_le (b - ruin t 2) (ruin t 2 - (Real.sqrt 5 - 2))]
    _ < ε := by linarith

end OMA.R_oeis_a398746_R1
