import OMAStatements.S_oeis_a048211

/-!
Source: https://oeis.org/A048211

Approximate the set for `n + 2` resistors by the values attainable by a final
series or parallel join with a side of at most `m` resistors. Count distinct
values in this approximation, irrespective of how many decompositions give them.
-/

namespace OMA.R_oeis_a048211_R1

open OMA.S_oeis_a048211 Filter
open scoped Topology

private theorem resSets_length (n : ℕ) : (resSets n).length = n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n _ ih => simp [resSets, ih]

private theorem resSets_first (n : ℕ) : (resSets (n + 1)).getD 0 ∅ = {1} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [resSets, List.getD_append _ _ _ _ (by rw [resSets_length]; omega)]
    exact ih

private theorem resSets_last (n : ℕ) :
    (resSets (n + 1)).getD n ∅ = (resSets (n + 1)).getLastD ∅ := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [resSets, List.getD_append_right _ _ _ _ (by rw [resSets_length])]
    simp [resSets_length]

private theorem resCount_step (n : ℕ) : resCount (n + 1) ≤ resCount (n + 2) := by
  let prev := resSets (n + 1)
  let current := (Finset.range (n + 1)).biUnion fun k =>
    combineRes (prev.getD k ∅) (prev.getD (n - k) ∅)
  have hcount : resCount (n + 2) = current.card := by simp [resCount, resSets, current, prev]
  let shifted := (prev.getD n ∅).image (fun r : ℚ => 1 + r)
  have hshift : shifted.card = resCount (n + 1) := by
    rw [show shifted = _ from rfl, Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)]
    exact congrArg Finset.card (resSets_last n)
  have hsubset : shifted ⊆ current := by
    intro r hr
    apply Finset.mem_biUnion.2
    refine ⟨0, Finset.mem_range.2 (by omega), ?_⟩
    simp only [Nat.sub_zero, prev, resSets_first, combineRes, Finset.singleton_biUnion]
    exact Finset.mem_union_left _ hr
  rw [← hshift, hcount]
  exact Finset.card_le_card hsubset

private theorem resCount_pos (n : ℕ) : 0 < resCount (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => exact lt_of_lt_of_le ih (resCount_step n)

private theorem tendsto_of_increasing_approximations (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ)
    (hg : ∀ k, ∃ L, Tendsto (g k) atTop (𝓝 L))
    (hmono : ∀ k l, k ≤ l → ∀ n, g k n ≤ g l n)
    (hle : ∀ k n, g k n ≤ f n)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ k, ∀ᶠ n in atTop, f n - g k n ≤ ε) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  choose L hL using hg
  have hLmono : Monotone L := fun k l h =>
    le_of_tendsto_of_tendsto' (hL k) (hL l) (hmono k l h)
  obtain ⟨k₀, hk₀⟩ := htail 1 (by norm_num)
  have hbound : BddAbove (Set.range L) := by
    refine ⟨L k₀ + 1, ?_⟩
    rintro _ ⟨k, rfl⟩
    apply le_of_tendsto_of_tendsto (hL k) ((hL k₀).add_const 1)
    filter_upwards [hk₀] with n hn
    have := hle k n
    linarith
  let b := ⨆ k, L k
  have hb : Tendsto L atTop (𝓝 b) := tendsto_atTop_ciSup hLmono hbound
  refine ⟨b, Metric.tendsto_atTop.2 ?_⟩
  intro ε hε
  obtain ⟨k₁, hk₁⟩ := htail (ε / 3) (by positivity)
  obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.1 hb (ε / 3) (by positivity)
  let k := max k₁ k₂
  have hbk := hk₂ k (le_max_right _ _)
  rw [Real.dist_eq, abs_lt] at hbk
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hk₁
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 (hL k) (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have htailn := hN₁ n ((le_max_left _ _).trans hn)
  have hloc := hN₂ n ((le_max_right _ _).trans hn)
  have hmk : g k₁ n ≤ g k n := hmono _ _ (le_max_left _ _) n
  have hlow := hle k n
  rw [Real.dist_eq, abs_lt] at hloc ⊢
  constructor <;> linarith only [hloc.1, hloc.2, hbk.1, hbk.2, htailn, hmk, hlow]

/-- For each fixed cap, the distinct values attainable with a side of at most
that many resistors have a limiting count relative to the previous total. -/
def H1 : Prop :=
  let capped := fun m n : ℕ =>
    let prev := resSets (n + 1)
    ((Finset.range (n + 1)).filter (fun k => min k (n - k) < m)).biUnion fun k =>
      combineRes (prev.getD k ∅) (prev.getD (n - k) ∅)
  ∀ m : ℕ, ∃ L : ℝ, Tendsto (fun n : ℕ => ((capped m n).card : ℝ) / resCount (n + 1))
    atTop (𝓝 L)

/-- Values that require both sides to exceed the cap contribute arbitrarily
little to the normalized count when the cap is large. -/
def H2 : Prop :=
  let capped := fun m n : ℕ =>
    let prev := resSets (n + 1)
    ((Finset.range (n + 1)).filter (fun k => min k (n - k) < m)).biUnion fun k =>
      combineRes (prev.getD k ∅) (prev.getD (n - k) ∅)
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ᶠ n : ℕ in atTop,
    ((((resSets (n + 2)).getLastD ∅ \ capped m n).card : ℝ) / resCount (n + 1)) ≤ ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a048211.main := by
  intro hcap htail
  let capped := fun m n : ℕ =>
    let prev := resSets (n + 1)
    ((Finset.range (n + 1)).filter (fun k => min k (n - k) < m)).biUnion fun k =>
      combineRes (prev.getD k ∅) (prev.getD (n - k) ∅)
  let f := fun n : ℕ => (resCount (n + 2) : ℝ) / resCount (n + 1)
  let g := fun m n : ℕ => ((capped m n).card : ℝ) / resCount (n + 1)
  have hsubset (m n : ℕ) : capped m n ⊆ (resSets (n + 2)).getLastD ∅ := by
    intro r hr
    obtain ⟨k, hk, hrk⟩ := Finset.mem_biUnion.1 hr
    have hfull : (resSets (n + 2)).getLastD ∅ = (Finset.range (n + 1)).biUnion
        (fun k => combineRes ((resSets (n + 1)).getD k ∅) ((resSets (n + 1)).getD (n - k) ∅)) := by
      simp [resSets]
    rw [hfull]
    exact Finset.mem_biUnion.2 ⟨k, (Finset.mem_filter.1 hk).1, hrk⟩
  have hmono (m l : ℕ) (hml : m ≤ l) (n : ℕ) : g m n ≤ g l n := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro r hr
    obtain ⟨k, hk, hrk⟩ := Finset.mem_biUnion.1 hr
    obtain ⟨hkn, hkm⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨hkn, hkm.trans_le hml⟩, hrk⟩
  have hle (m n : ℕ) : g m n ≤ f n :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hsubset m n))) (Nat.cast_nonneg _)
  have herr (ε : ℝ) (hε : 0 < ε) : ∃ m, ∀ᶠ n in atTop, f n - g m n ≤ ε := by
    obtain ⟨m, hm⟩ := htail ε hε
    refine ⟨m, ?_⟩
    filter_upwards [hm] with n hn
    change (((resSets (n + 2)).getLastD ∅).card : ℝ) / resCount (n + 1) -
      ((capped m n).card : ℝ) / resCount (n + 1) ≤ ε
    rw [← sub_div, ← Nat.cast_sub (Finset.card_le_card (hsubset m n)),
      ← Finset.card_sdiff_of_subset (hsubset m n)]
    exact hn
  obtain ⟨K, hK⟩ := tendsto_of_increasing_approximations f g hcap hmono hle herr
  have hKpos : (1 : ℝ) ≤ K := by
    apply ge_of_tendsto' hK
    intro n
    exact (one_le_div (Nat.cast_pos.mpr (resCount_pos n))).2 (Nat.cast_le.mpr (resCount_step n))
  refine ⟨K, by linarith, (tendsto_add_atTop_iff_nat 2).1 ?_⟩
  convert hK using 1
  funext n
  change (resCount (n + 2) : ℝ) / resCount (n + 2 - 1) =
    (resCount (n + 2) : ℝ) / resCount (n + 1)
  rw [show n + 2 - 1 = n + 1 by omega]

end OMA.R_oeis_a048211_R1
