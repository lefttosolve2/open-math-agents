import OMAStatements.S_oeis_a384618

/-!
Source: https://oeis.org/A384618
Credit: @max-otc

The two adjacent gaps are treated as shares of their total. The ratio
condition is the disjoint union of two strict one-third share events.
-/

namespace OMA.R_oeis_a384618_R1

open OMA.S_oeis_a384618 Filter
open scoped Topology

private theorem share_lt_third {b c : ℕ} (h : 0 < b + c) :
    (b : ℝ) / ((b : ℝ) + c) < 1 / 3 ↔ 2 * b < c := by
  have hpos : 0 < (b : ℝ) + c := by exact_mod_cast h
  rw [div_lt_iff₀ hpos]
  constructor
  · intro h'
    have hlt : (2 : ℝ) * b < c := by linarith only [h']
    exact_mod_cast hlt
  · intro h'
    have hlt : (2 : ℝ) * b < c := by exact_mod_cast h'
    linarith only [hlt]

private theorem gap_partition (p : ℕ) (hp : 3 ≤ p) :
    let b := gapBefore p
    let c := gapAfter p
    let L := (b : ℝ) / ((b : ℝ) + c) < 1 / 3
    let R := (c : ℝ) / ((b : ℝ) + c) < 1 / 3
    (2 * min b c < max b c ↔ L ∨ R) ∧ ¬ (L ∧ R) := by
  dsimp only
  have hbefore : 0 < gapBefore p := by
    unfold gapBefore
    have h := Nat.findGreatest_le (P := Nat.Prime) (p - 1)
    omega
  have hpos : 0 < gapBefore p + gapAfter p := by omega
  have hright := share_lt_third (b := gapAfter p) (c := gapBefore p) (by omega : 0 < gapAfter p + gapBefore p)
  rw [add_comm (↑(gapBefore p) : ℝ) (↑(gapAfter p) : ℝ), hright]
  rw [add_comm (↑(gapAfter p) : ℝ) (↑(gapBefore p) : ℝ), share_lt_third hpos]
  by_cases h : gapBefore p ≤ gapAfter p
  · rw [min_eq_left h, max_eq_right h]
    omega
  · have h' : gapAfter p ≤ gapBefore p := by omega
    rw [min_eq_right h', max_eq_left h']
    omega

open Classical in
private theorem prime_prefix_partition (x : ℕ) :
    let q := fun p : ℕ => (gapBefore p : ℝ) + gapAfter p
    let L := fun p : ℕ => 3 ≤ p ∧ (gapBefore p : ℝ) / q p < 1 / 3
    let R := fun p : ℕ => 3 ≤ p ∧ (gapAfter p : ℝ) / q p < 1 / 3
    Nat.count P (x + 1) = ((Nat.primesLE x).filter L).card + ((Nat.primesLE x).filter R).card := by
  intro q L R
  have hset : (Finset.range (x + 1)).filter P =
      ((Nat.primesLE x).filter L) ∪ ((Nat.primesLE x).filter R) := by
    ext p
    simp only [Nat.primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_union, P, L, R, and_assoc]
    constructor
    · rintro ⟨hx, hp, hp₃, hgap⟩
      rcases (gap_partition p hp₃).1.mp hgap with hl | hr
      · exact Or.inl ⟨hx, hp, hp₃, hl⟩
      · exact Or.inr ⟨hx, hp, hp₃, hr⟩
    · rintro (⟨hx, hp, hp₃, hl⟩ | ⟨hx, hp, hp₃, hr⟩)
      · exact ⟨hx, hp, hp₃, (gap_partition p hp₃).1.mpr (Or.inl hl)⟩
      · exact ⟨hx, hp, hp₃, (gap_partition p hp₃).1.mpr (Or.inr hr)⟩
  have hdisj : Disjoint ((Nat.primesLE x).filter L) ((Nat.primesLE x).filter R) := by
    apply Finset.disjoint_left.mpr
    intro p hpL hpR
    obtain ⟨hp₃, hl⟩ := (Finset.mem_filter.mp hpL).2
    exact (gap_partition p hp₃).2 ⟨hl, (Finset.mem_filter.mp hpR).2.2⟩
  rw [Nat.count_eq_card_filter_range, hset, Finset.card_union_of_disjoint hdisj]

private theorem nth_density (S : ℕ → Prop) [DecidablePred S] {d : ℝ} (hd : 0 < d)
    (h : Tendsto (fun x : ℕ => (Nat.count S (x + 1) : ℝ) / Nat.primeCounting x) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (n : ℝ) / Nat.primeCounting (Nat.nth S (n - 1))) atTop (𝓝 d) := by
  have hInf : {p | S p}.Infinite := by
    intro hfin
    have hup := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (hfin.toFinset.card : ℝ)).comp
      Nat.tendsto_primeCounting
    have hu (x : ℕ) : (Nat.count S (x + 1) : ℝ) / Nat.primeCounting x ≤
        (hfin.toFinset.card : ℝ) / Nat.primeCounting x :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le_card hfin (x + 1)) (Nat.cast_nonneg _)
    exact (not_le_of_gt hd) (le_of_tendsto_of_tendsto' h hup hu)
  have ha : Tendsto (fun n : ℕ => Nat.nth S (n - 1)) atTop atTop :=
    (Nat.nth_strictMono hInf).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  refine (h.comp ha).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  dsimp only [Function.comp_apply]
  rw [Nat.count_nth_succ_of_infinite hInf, Nat.sub_add_cancel hn]

open Classical in
/-- The lower-half distribution of the backward share of the total gap length. -/
def H1 : Prop :=
  let q := fun p : ℕ => (gapBefore p : ℝ) + gapAfter p
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → Tendsto (fun x : ℕ =>
    (((Nat.primesLE x).filter (fun p => 3 ≤ p ∧ (gapBefore p : ℝ) / q p < t)).card : ℝ) /
      Nat.primeCounting x) atTop (𝓝 t)

open Classical in
/-- The imbalance between the empirical forward and backward share frequencies vanishes. -/
def H2 : Prop :=
  let q := fun p : ℕ => (gapBefore p : ℝ) + gapAfter p
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → Tendsto (fun x : ℕ =>
    (((Nat.primesLE x).filter (fun p => 3 ≤ p ∧ (gapBefore p : ℝ) / q p < t)).card : ℝ) /
      Nat.primeCounting x -
    (((Nat.primesLE x).filter (fun p => 3 ≤ p ∧ (gapAfter p : ℝ) / q p < t)).card : ℝ) /
      Nat.primeCounting x) atTop (𝓝 0)

open Classical in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a384618.main := by
  intro hback hsym
  refine nth_density P (by norm_num : (0 : ℝ) < 2 / 3) ?_
  have hb := hback (1 / 3) (by norm_num) (by norm_num)
  have hs := hsym (1 / 3) (by norm_num) (by norm_num)
  let q := fun p : ℕ => (gapBefore p : ℝ) + gapAfter p
  let L := fun x : ℕ => (((Nat.primesLE x).filter (fun p => 3 ≤ p ∧ (gapBefore p : ℝ) / q p < 1 / 3)).card : ℝ) /
    Nat.primeCounting x
  let R := fun x : ℕ => (((Nat.primesLE x).filter (fun p => 3 ≤ p ∧ (gapAfter p : ℝ) / q p < 1 / 3)).card : ℝ) /
    Nat.primeCounting x
  change Tendsto L atTop (𝓝 (1 / 3)) at hb
  change Tendsto (fun x => L x - R x) atTop (𝓝 0) at hs
  have hr : Tendsto R atTop (𝓝 (1 / 3)) := by
    simpa only [sub_zero, sub_sub_cancel] using hb.sub hs
  have hsum : Tendsto (fun x => L x + R x) atTop (𝓝 (2 / 3)) := by
    convert hb.add hr using 1 <;> norm_num
  refine hsum.congr (fun x => ?_)
  dsimp only [L, R, q]
  rw [prime_prefix_partition x, Nat.cast_add, add_div]

end OMA.R_oeis_a384618_R1
