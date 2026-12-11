import OMAStatements.S_oeis_a275976

/-!
Sources: https://oeis.org/A275976 and https://math.dartmouth.edu/~carlp/fibint6.pdf

The cyclotomic Fibonacci factors give a base monoid. A finite multiplicative
cover of the Fibonacci integers by dilates of that monoid is estimated using
the weighted number of dilations, as in Luca–Pomerance–Wagner's upper bound.
-/

namespace OMA.R_oeis_a275976_R1

open OMA.S_oeis_a275976 Filter
open scoped Topology

private theorem base_count (P : ℕ → Prop) (y : ℝ) (hy : 0 ≤ y) :
    letI := Classical.decPred P
    ((Finset.range (⌊y⌋₊ + 1)).filter P).card =
      Set.ncard {m : ℕ | P m ∧ (m : ℝ) ≤ y} := by
  classical
  let S := (Finset.range (⌊y⌋₊ + 1)).filter P
  have hS : (S : Set ℕ) = {m : ℕ | P m ∧ (m : ℝ) ≤ y} := by
    ext m
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Nat.le_floor_iff hy, Set.mem_ofPred_eq]
    exact and_comm
  rw [← hS, Set.ncard_coe_finset]

private theorem cover_count (P : ℕ → Prop) (x : ℝ) (hx : 1 ≤ x) (W : Finset ℚ)
    (hw : ∀ w ∈ W, (1 : ℝ) ≤ (w : ℝ) ∧ (w : ℝ) ≤ x)
    (hcover : ∀ n : ℕ, FibInt n → (n : ℝ) ≤ x →
      ∃ w ∈ W, ∃ m : ℕ, P m ∧ (n : ℚ) = w * (m : ℚ)) :
    countF x ≤ ∑ w ∈ W, (Set.ncard {m : ℕ | P m ∧ (m : ℝ) ≤ x / (w : ℝ)} : ℝ) := by
  classical
  let base := fun w : ℚ => ((Finset.range (⌊x / (w : ℝ)⌋₊ + 1)).filter P)
  let block := fun w : ℚ => (base w).image (fun m : ℕ => w * (m : ℚ))
  let candidates := ((Finset.range (⌊x⌋₊ + 1)).filter FibInt).image (fun n : ℕ => (n : ℚ))
  have heq : (candidates.card : ℝ) = countF x := by
    have hi : Function.Injective (fun n : ℕ => (n : ℚ)) := Nat.cast_injective
    simp only [candidates, Finset.card_image_of_injective _ hi, countF]
    exact_mod_cast base_count FibInt x (by linarith)
  have hs : candidates ⊆ W.biUnion block := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hnx, hnF⟩ := Finset.mem_filter.1 hn
    have hnle : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).1
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hnx))
    obtain ⟨w, hW, m, hP, he⟩ := hcover n hnF hnle
    have hpos : (0 : ℝ) < w := lt_of_lt_of_le zero_lt_one (hw w hW).1
    have hcast : (n : ℝ) = (w : ℝ) * (m : ℝ) := by exact_mod_cast he
    have hm : (m : ℝ) ≤ x / (w : ℝ) := by
      apply (le_div_iff₀ hpos).2
      rw [mul_comm, ← hcast]
      exact hnle
    apply Finset.mem_biUnion.2
    refine ⟨w, hW, Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨?_, hP⟩, he.symm⟩⟩
    exact Finset.mem_range.2 (Nat.lt_succ_of_le ((Nat.le_floor_iff (div_nonneg (by linarith) hpos.le)).2 hm))
  rw [← heq]
  calc
    (candidates.card : ℝ) ≤ ((W.biUnion block).card : ℝ) := by exact_mod_cast Finset.card_le_card hs
    _ ≤ ∑ w ∈ W, ((block w).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le (s := W) (t := block)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro w hW
      have hw0 : (0 : ℝ) < w := lt_of_lt_of_le zero_lt_one (hw w hW).1
      rw [← base_count P (x / (w : ℝ)) (div_nonneg (by linarith) hw0.le)]
      exact_mod_cast (show (block w).card ≤ (base w).card from Finset.card_image_le)

private theorem constant_nonneg : 0 ≤ c := by
  have hz (s : ℕ) : 0 ≤ zeta s := by
    unfold zeta
    exact tsum_nonneg (fun k => by positivity)
  exact mul_nonneg (mul_nonneg (by norm_num) (hz 2)) (Real.sqrt_nonneg _)

private theorem sqrt_dilation (x w : ℝ) (hx : 1 < x) (hw : 1 ≤ w) (hwx : w ≤ x) :
    c * Real.sqrt (Real.log (x / w)) ≤
      c * Real.sqrt (Real.log x) - (c / (2 * Real.sqrt (Real.log x))) * Real.log w := by
  have hx₀ : 0 < x := by linarith
  have hw₀ : 0 < w := by linarith
  have hL := Real.log_pos hx
  have hy : 1 ≤ x / w := (le_div_iff₀ hw₀).2 (by simpa using hwx)
  have hylog := Real.log_nonneg hy
  have hs := Real.sqrt_pos.2 hL
  have hlog := Real.log_div hx₀.ne' hw₀.ne'
  have hxsq := Real.sq_sqrt hL.le
  have hysq := Real.sq_sqrt hylog
  have ht : Real.log w ≤ 2 * Real.sqrt (Real.log x) *
      (Real.sqrt (Real.log x) - Real.sqrt (Real.log (x / w))) := by
    nlinarith [sq_nonneg (Real.sqrt (Real.log x) - Real.sqrt (Real.log (x / w)))]
  have hd : Real.log w / (2 * Real.sqrt (Real.log x)) ≤
      Real.sqrt (Real.log x) - Real.sqrt (Real.log (x / w)) :=
    (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using ht)
  have hc := mul_le_mul_of_nonneg_left hd constant_nonneg
  have he : c * (Real.log w / (2 * Real.sqrt (Real.log x))) =
      (c / (2 * Real.sqrt (Real.log x))) * Real.log w := by ring
  rw [he] at hc
  linarith

/-- A uniform upper bound for the count in the cyclotomic Fibonacci monoid.
The additive constant permits the use of this estimate at all arguments at least one. -/
def H1 : Prop :=
  let cyclo := fun m : ℕ => ∏ d ∈ m.divisors,
    (Nat.fib (m / d) : ℚ) ^ (ArithmeticFunction.moebius d)
  let core := fun k : ℕ => ∃ l : List ℕ,
    (∀ m ∈ l, 2 < m ∧ m ≠ 6 ∧ m ≠ 12) ∧ (l.map cyclo).prod = (k : ℚ)
  ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, ∀ y : ℝ, 1 ≤ y →
    (Set.ncard {k : ℕ | core k ∧ (k : ℝ) ≤ y} : ℝ) ≤
      Real.exp (c * Real.sqrt (Real.log y) + (Real.log y) ^ δ + A)

/-- Fibonacci integers admit a finite cover by dilates of the cyclotomic monoid
whose normalized weight has subpower logarithmic growth. -/
def H2 : Prop :=
  let cyclo := fun m : ℕ => ∏ d ∈ m.divisors,
    (Nat.fib (m / d) : ℚ) ^ (ArithmeticFunction.moebius d)
  let core := fun k : ℕ => ∃ l : List ℕ,
    (∀ m ∈ l, 2 < m ∧ m ≠ 6 ∧ m ≠ 12) ∧ (l.map cyclo).prod = (k : ℚ)
  ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop, ∃ W : Finset ℚ,
    (∀ w ∈ W, (1 : ℝ) ≤ (w : ℝ) ∧ (w : ℝ) ≤ x) ∧
    (∀ n : ℕ, FibInt n → (n : ℝ) ≤ x →
      ∃ w ∈ W, ∃ m : ℕ, core m ∧ (n : ℚ) = w * (m : ℚ)) ∧
    (∑ w ∈ W, Real.exp (-(c / (2 * Real.sqrt (Real.log x))) * Real.log (w : ℝ))) ≤
      Real.exp ((Real.log x) ^ δ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275976.main := by
  intro hcore hcover e he
  let cyclo := fun m : ℕ => ∏ d ∈ m.divisors,
    (Nat.fib (m / d) : ℚ) ^ (ArithmeticFunction.moebius d)
  let core := fun k : ℕ => ∃ l : List ℕ,
    (∀ m ∈ l, 2 < m ∧ m ≠ 6 ∧ m ≠ 12) ∧ (l.map cyclo).prod = (k : ℚ)
  let δ := e / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A, hA⟩ := hcore δ hδ
  have hd : Tendsto (fun x : ℝ => (Real.log x) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp Real.tendsto_log_atTop
  filter_upwards [hcover δ hδ, eventually_gt_atTop (1 : ℝ), hd.eventually_gt_atTop (max 3 (|A| + 1))]
    with x hxcover hx hxlarge
  obtain ⟨W, hw, hWcover, hweight⟩ := hxcover
  let t := Real.log x
  let B := c * Real.sqrt t + t ^ δ + A
  let s := c / (2 * Real.sqrt t)
  have ht : 0 < t := Real.log_pos hx
  have hupper : countF x ≤ Real.exp (B + t ^ δ) := by
    calc
      countF x ≤ ∑ w ∈ W, (Set.ncard {m : ℕ | core m ∧ (m : ℝ) ≤ x / (w : ℝ)} : ℝ) :=
        cover_count core x hx.le W hw hWcover
      _ ≤ ∑ w ∈ W, Real.exp B * Real.exp (-s * Real.log (w : ℝ)) := by
        apply Finset.sum_le_sum
        intro w hwW
        obtain ⟨hw1, hwx⟩ := hw w hwW
        have hw0 : (0 : ℝ) < w := by linarith
        have hy : 1 ≤ x / (w : ℝ) := (le_div_iff₀ hw0).2 (by simpa using hwx)
        refine (hA (x / (w : ℝ)) hy).trans ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsqrt := sqrt_dilation x (w : ℝ) hx hw1 hwx
        have hlog_le : Real.log (x / (w : ℝ)) ≤ t :=
          Real.log_le_log (div_pos (by linarith) hw0) (div_le_self (by linarith) hw1)
        have hpow := Real.rpow_le_rpow (Real.log_nonneg hy) hlog_le hδ.le
        dsimp [B, s, t] at *
        linarith
      _ = Real.exp B * ∑ w ∈ W, Real.exp (-s * Real.log (w : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ Real.exp B * Real.exp (t ^ δ) :=
        mul_le_mul_of_nonneg_left hweight (Real.exp_pos _).le
      _ = Real.exp (B + t ^ δ) := (Real.exp_add _ _).symm
  refine hupper.trans_lt (Real.exp_lt_exp.mpr ?_)
  have hsquare : t ^ e = (t ^ δ) ^ 2 := by
    rw [sq, ← Real.rpow_add ht]
    congr 1
    dsimp [δ]
    ring
  have h3 : 3 < t ^ δ := (le_max_left _ _).trans_lt hxlarge
  have hA' : A < t ^ δ := (le_abs_self A).trans_lt ((by linarith : |A| < |A| + 1).trans_le
    ((le_max_right _ _).trans hxlarge.le))
  have hmul := mul_pos (sub_pos.mpr h3) (show 0 < t ^ δ by linarith)
  change B + t ^ δ < c * Real.sqrt t + t ^ e
  rw [hsquare]
  dsimp [B]
  nlinarith only [hmul, hA']

end OMA.R_oeis_a275976_R1
