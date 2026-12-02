import OMAReductions.R_oeis_a254595_R1
import Mathlib

/-!
# The first 100 representation counts

Each coordinate contributes a power of the radix. In the product of the three sums,
the digit at position `m` counts the triples with sum `m`, since the radix exceeds
the total number of triples under consideration.
-/

open OMA.S_oeis_a254595

private def xTerm (x : ℕ) : ℕ := x * (x + 1)
private def yTerm (y : ℕ) : ℕ := y * (3 * y + 1) / 2
private def zTerm (z : ℕ) : ℕ := z * (3 * z - 1) / 2

private def value (t : ℕ × ℕ × ℕ) : ℕ := xTerm t.1 + yTerm t.2.1 + zTerm t.2.2

private def coordinateRange : Finset ℕ := Finset.range 103
private def triples : Finset (ℕ × ℕ × ℕ) := coordinateRange ×ˢ (coordinateRange ×ˢ coordinateRange)

private theorem sq_le_yTerm (y : ℕ) : y * y ≤ yTerm y := by
  unfold yTerm
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  nlinarith

private theorem sq_le_zTerm (z : ℕ) : z * z ≤ zTerm z := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · decide
  unfold zTerm
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  calc
    z * z * 2 = z * (2 * z) := by ring
    _ ≤ z * (3 * z - 1) := Nat.mul_le_mul_left _ (by omega)

/-- For `m < 103²`, every representation has all three coordinates below `103`. -/
private theorem ways_eq_card {m : ℕ} (hm : m < 103 * 103) :
    ways m = (triples.filter (fun t => value t = m)).card := by
  have lt_range {a w : ℕ} (ha : a * a ≤ w) (hw : w ≤ m) : a < 103 :=
    Nat.mul_self_lt_mul_self_iff.1 (ha.trans_lt (hw.trans_lt hm))
  have hset : ({t | value t = m} : Set _) = ↑(triples.filter (fun t => value t = m)) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, triples, coordinateRange,
      Finset.mem_product, Finset.mem_range]
    refine ⟨fun ht => ⟨?_, ht⟩, fun ht => ht.2⟩
    unfold value at ht
    have hx : t.1 * t.1 ≤ xTerm t.1 := by unfold xTerm; nlinarith
    exact ⟨lt_range hx (by omega), lt_range (sq_le_yTerm _) (by omega),
      lt_range (sq_le_zTerm _) (by omega)⟩
  change {t | value t = m}.ncard = _
  rw [hset, Set.ncard_coe_finset]

/-- With fewer than `b` summands, the digit at `k` counts the summands of weight `k`. -/
private theorem digit_eq_card {α : Type*} (s : Finset α) (w : α → ℕ) (b k : ℕ)
    (hb : s.card < b) :
    (∑ a ∈ s, b ^ (w a)) / b ^ k % b = (s.filter (fun a => w a = k)).card := by
  let lower := s.filter (fun a => w a < k)
  let equal := s.filter (fun a => w a = k)
  let upper := s.filter (fun a => k < w a)
  have hbpos : 0 < b := (Nat.zero_le _).trans_lt hb
  have hlower : (∑ a ∈ lower, b ^ (w a)) < b ^ k := by
    cases k with
    | zero => simp [lower]
    | succ k =>
      calc
        _ ≤ ∑ a ∈ lower, b ^ k := Finset.sum_le_sum fun a ha =>
          Nat.pow_le_pow_right hbpos (Nat.lt_succ_iff.mp (Finset.mem_filter.1 ha).2)
        _ = lower.card * b ^ k := by simp
        _ < b * b ^ k := Nat.mul_lt_mul_of_pos_right
          ((Finset.card_filter_le _ _).trans_lt hb) (pow_pos hbpos _)
        _ = b ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
  have hequal : (∑ a ∈ equal, b ^ (w a)) = equal.card * b ^ k := by
    calc
      _ = ∑ a ∈ equal, b ^ k := Finset.sum_congr rfl fun a ha =>
        congrArg (b ^ ·) (Finset.mem_filter.1 ha).2
      _ = _ := by simp
  obtain ⟨q, hupper⟩ : b ^ (k + 1) ∣ ∑ a ∈ upper, b ^ (w a) :=
    Finset.dvd_sum fun a ha => pow_dvd_pow _ (Nat.succ_le_of_lt (Finset.mem_filter.1 ha).2)
  have hsplit : (∑ a ∈ s, b ^ (w a)) =
      (∑ a ∈ lower, b ^ (w a)) + (∑ a ∈ equal, b ^ (w a)) + (∑ a ∈ upper, b ^ (w a)) := by
    simp only [lower, equal, upper, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rcases lt_trichotomy (w a) k with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt_of_ge h.le]
  have hsum : (∑ a ∈ s, b ^ (w a)) =
      (∑ a ∈ lower, b ^ (w a)) + b ^ k * (equal.card + b * q) := by
    rw [hsplit, hequal, hupper, pow_succ]
    ring
  have hcard : equal.card < b := (Finset.card_filter_le _ _).trans_lt hb
  rw [hsum, Nat.add_mul_div_left _ _ (pow_pos hbpos _), Nat.div_eq_of_lt hlower, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcard]

private def radix : ℕ := 2 ^ 21

private def encoding : ℕ :=
  (∑ x ∈ coordinateRange, radix ^ (xTerm x)) *
  (∑ y ∈ coordinateRange, radix ^ (yTerm y)) *
  (∑ z ∈ coordinateRange, radix ^ (zTerm z))

private def countDigit (m : ℕ) : ℕ := encoding / radix ^ m % radix

private theorem ways_eq_countDigit {m : ℕ} (hm : m < 103 * 103) : ways m = countDigit m := by
  have hencoding : encoding = ∑ t ∈ triples, radix ^ (value t) := by
    simp only [encoding, triples, Finset.sum_product, value, pow_add,
      ← Finset.mul_sum, ← Finset.sum_mul]
  have hcard : triples.card < radix := by
    simp only [triples, coordinateRange, Finset.card_product, Finset.card_range]
    decide
  rw [ways_eq_card hm, countDigit, hencoding, digit_eq_card triples value radix m hcard]

/-- The entry at index `i` has `i + 1` representations. -/
private def witnesses : Vector ℕ 100 :=
  #v[1, 2, 9, 7, 14, 37, 64, 68, 57, 119,
   112, 168, 194, 147, 267, 259, 222, 477, 427, 404,
   519, 652, 567, 497, 512, 749, 722, 719, 952, 1209,
   904, 1139, 1267, 1184, 1069, 1737, 1594, 1667, 1734, 2077,
   1799, 1659, 1729, 1814, 1762, 1862, 2577, 2444, 2997, 2072,
   2457, 2842, 3029, 3249, 3094, 3589, 3999, 4208, 3479, 3232,
   4362, 3914, 4492, 4219, 4074, 5052, 3942, 4739, 5047, 4579,
   4942, 5447, 5572, 4954, 6557, 5894, 6734, 5272, 5619, 7483,
   7924, 7112, 7274, 6727, 5759, 7959, 8099, 7714, 8912, 8289,
   7449, 9114, 8407, 9672, 8034, 9464, 10134, 10487, 9584, 9352]

private theorem witnesses_spec : ∀ i : Fin 100,
    let m := witnesses.get i
    0 < m ∧ m < 103 * 103 ∧ countDigit m = i.val + 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a254595_R1.H1 := by
  intro n hn hpos
  let i : Fin 100 := ⟨n - 1, by omega⟩
  have hi : i.val + 1 = n := by dsimp [i]; omega
  obtain ⟨hmpos, hmbound, hcount⟩ := witnesses_spec i
  exact ⟨witnesses.get i, hmpos, (ways_eq_countDigit hmbound).trans (hcount.trans hi)⟩
