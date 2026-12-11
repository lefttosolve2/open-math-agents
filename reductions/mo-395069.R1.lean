import OMAStatements.S_mo_395069

-- Reduction mo-395069.R1 of Conjecture: The sequence {$π(2n+1)!$} is equidistributed in the interval (0,1)
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_395069_R1

open Filter
open scoped Topology

/-- Rounding a nonnegative number down to a multiple of `1 / m` costs less than `1 / m`. -/
private theorem floor_grid {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    let d := (⌊m * x⌋₊ : ℝ) / m
    0 ≤ d ∧ d ≤ x ∧ x < d + 1 / m := by
  dsimp
  refine ⟨by positivity, (div_le_iff₀ hm).2 ?_, ?_⟩
  · simpa only [mul_comm] using Nat.floor_le (mul_nonneg hm.le hx)
  · rw [← add_div]
    exact (lt_div_iff₀ hm).2 (by simpa only [mul_comm] using Nat.lt_floor_add_one (m * x))

private theorem divide_complement {u : ℕ → ℝ} (a : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (((Finset.Icc 1 n).filter fun k => u k < a).card : ℝ) / n =
      1 - (((Finset.Icc 1 n).filter fun k => a ≤ u k).card : ℝ) / n := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 n) (fun k => u k < a)
  simp only [not_lt, Nat.card_Icc, Nat.add_sub_cancel] at h
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at h'
  field_simp
  linarith

private theorem transfer_grid {u d : ℕ → ℝ} (hle : ∀ k, d k ≤ u k)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, u k < d k + ε)
    (hD : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      Tendsto (fun n : ℕ => (((Finset.Icc 1 n).filter fun k => d k < a).card : ℝ) / n)
        atTop (𝓝 a)) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    Tendsto (fun n : ℕ => (((Finset.Icc 1 n).filter fun k => u k < a).card : ℝ) / n)
      atTop (𝓝 a) := by
  classical
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · by_cases hc₀ : c < 0
    · exact Eventually.of_forall fun n => hc₀.trans_le (by positivity)
    let b := (c + a) / 2
    have hcb : c < b := by dsimp [b]; linarith
    have hba : b < a := by dsimp [b]; linarith
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hclose (a - b) (sub_pos.mpr hba))
    have hbound (n : ℕ) :
        (((Finset.Icc 1 n).filter fun k => d k < b).card : ℝ) / n - (K : ℝ) / n ≤
          (((Finset.Icc 1 n).filter fun k => u k < a).card : ℝ) / n := by
      let D := (Finset.Icc 1 n).filter fun k => d k < b
      let U := (Finset.Icc 1 n).filter fun k => u k < a
      have hsubset : D ⊆ U ∪ Finset.range K := by
        intro k hk
        obtain ⟨hkn, hdk⟩ := Finset.mem_filter.mp hk
        by_cases hkK : k < K
        · exact Finset.mem_union_right _ (Finset.mem_range.mpr hkK)
        · have hu := hK k (Nat.le_of_not_gt hkK)
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkn, by linarith⟩)
      have hcount : D.card ≤ U.card + K := by
        simpa using (Finset.card_le_card hsubset).trans (Finset.card_union_le U (Finset.range K))
      apply (sub_le_iff_le_add).2
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) (Nat.cast_nonneg n)
    have hlim := (hD b ((not_lt.mp hc₀).trans hcb.le) (hba.le.trans ha₁)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (K : ℝ))
    rw [sub_zero] at hlim
    filter_upwards [(tendsto_order.1 hlim).1 c hcb] with n hn
    exact hn.trans_le (hbound n)
  · filter_upwards [(tendsto_order.1 (hD a ha ha₁)).2 c hc] with n hn
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)) hn
    have hsubset : ((Finset.Icc 1 n).filter fun k => u k < a) ⊆
        ((Finset.Icc 1 n).filter fun k => d k < a) := by
      intro k hk
      obtain ⟨hkn, hku⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hkn, (hle k).trans_lt hku⟩
    exact_mod_cast Finset.card_le_card hsubset

/-- The total frequency of normalized next factorial digits in the paired tails
`[0,a)` and `[1-a,1)` tends to their combined length. -/
def H1 : Prop :=
  let d := fun k : ℕ =>
    let m : ℝ := (2 * k + 2 : ℕ)
    (⌊m * Int.fract (Real.pi * (Nat.factorial (2 * k + 1) : ℝ))⌋₊ : ℝ) / m
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 / 2 →
    Tendsto (fun n : ℕ =>
      (((Finset.Icc 1 n).filter fun k => d k < a).card : ℝ) / n +
        (((Finset.Icc 1 n).filter fun k => 1 - a ≤ d k).card : ℝ) / n)
      atTop (𝓝 (2 * a))

/-- The signed difference between the frequencies in the two factorial-digit tails vanishes. -/
def H2 : Prop :=
  let d := fun k : ℕ =>
    let m : ℝ := (2 * k + 2 : ℕ)
    (⌊m * Int.fract (Real.pi * (Nat.factorial (2 * k + 1) : ℝ))⌋₊ : ℝ) / m
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 / 2 →
    Tendsto (fun n : ℕ =>
      (((Finset.Icc 1 n).filter fun k => d k < a).card : ℝ) / n -
        (((Finset.Icc 1 n).filter fun k => 1 - a ≤ d k).card : ℝ) / n)
      atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_395069.main := by
  classical
  intro hmass hbias
  let u := fun k : ℕ => Int.fract (Real.pi * (Nat.factorial (2 * k + 1) : ℝ))
  let m := fun k : ℕ => ((2 * k + 2 : ℕ) : ℝ)
  let d := fun k : ℕ => (⌊m k * u k⌋₊ : ℝ) / m k
  let lower := fun a n => (((Finset.Icc 1 n).filter fun k => d k < a).card : ℝ) / n
  let upper := fun a n => (((Finset.Icc 1 n).filter fun k => 1 - a ≤ d k).card : ℝ) / n
  have hd (k : ℕ) : d k ≤ u k ∧ u k < d k + 1 / m k :=
    (floor_grid (Int.fract_nonneg _) (by dsimp [m]; positivity)).2
  have hlower (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
      Tendsto (lower a) atTop (𝓝 a) := by
    have h := ((hmass a ha ha').add (hbias a ha ha')).div_const 2
    convert h using 1
    · funext n
      change lower a n = (lower a n + upper a n + (lower a n - upper a n)) / 2
      ring
    · ring_nf
  have hupper (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
      Tendsto (upper a) atTop (𝓝 a) := by
    have h := ((hmass a ha ha').sub (hbias a ha ha')).div_const 2
    convert h using 1
    · funext n
      change upper a n = (lower a n + upper a n - (lower a n - upper a n)) / 2
      ring
    · ring_nf
  have hD (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) : Tendsto (lower a) atTop (𝓝 a) := by
    by_cases ha' : a ≤ 1 / 2
    · exact hlower a ha ha'
    have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have h := hOne.sub (hupper (1 - a) (sub_nonneg.mpr ha₁) (by linarith))
    rw [show (1 : ℝ) - (1 - a) = a by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h' := (divide_complement (u := d) a (show n ≠ 0 by omega)).symm
    simpa only [lower, upper, sub_sub_cancel] using h'
  have hclose (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop, u k < d k + ε := by
    have h := (tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).2 ε hε
    filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with k hk hk₁
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hm : (k : ℝ) ≤ m k := by dsimp [m]; exact_mod_cast (show k ≤ 2 * k + 2 by omega)
    have hsmall := (one_div_le_one_div_of_le hkpos hm).trans_lt hk
    exact (hd k).2.trans (by linarith)
  intro a b ha hab hb
  have h := (transfer_grid (fun k => (hd k).1) hclose hD (ha.trans hab) hb).sub
    (transfer_grid (fun k => (hd k).1) hclose hD ha (hab.trans hb))
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have heq : ((Finset.Icc 1 n).filter fun k => u k < b).filter (fun k => ¬ u k < a) =
      (Finset.Icc 1 n).filter fun k => u k ∈ Set.Ico a b := by
    rw [Finset.filter_filter]
    simp only [not_lt, Set.mem_Ico, and_comm]
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.Icc 1 n).filter fun k => u k < b) (fun k => u k < a)
  have hsub : ((Finset.Icc 1 n).filter fun k => u k < b).filter (fun k => u k < a) =
      (Finset.Icc 1 n).filter fun k => u k < a := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun k _ => ⟨And.right, fun hk => ⟨hk.trans_le hab, hk⟩⟩
  rw [heq, hsub] at hcard
  have hcast := congrArg (Nat.cast : ℕ → ℝ) hcard
  push_cast at hcast
  rw [← sub_div]
  congr 1
  change _ = (((Finset.Icc 1 n).filter fun k => u k ∈ Set.Ico a b).card : ℝ)
  linarith

end OMA.R_mo_395069_R1
