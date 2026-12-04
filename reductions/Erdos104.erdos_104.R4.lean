import FormalConjectures.ErdosProblems.«104»
import Mathlib

/-!
# Pair-packing richness-cutoff reduction for Erdős Problem 104

Reduces Erdős Problem 104 (`maxUnitCircleCount n = o(n²)`) to fixed-richness
unit-circle configurations via a deterministic pair-packing tail bound:
- `H1`: Unit-circle center extraction and exact pair-packing tail bound —
  for every `P : Finset ℝ²`, there exists a finite set of centers `C : Finset ℝ²`
  with `unitCircleCount P ≤ C.card`, every `c ∈ C` at unit distance from at least
  3 points of `P`, and for every `k ≥ 2`,
  `k * (k - 1) * |{c ∈ C | k ≤ deg_P(c)}| ≤ 2 * |P| * (|P| - 1)`
  (from the elementary fact that two distinct planar points lie on at most 2 unit circles).
- `H2`: Open fixed-richness core — for every fixed `r ≥ 3` and every `ε > 0`,
  all sufficiently large planar sets `P` admit at most `ε * |P|²` distinct unit-circle
  centers containing *exactly* `r` points of `P`.

Inside `main`, given `ε > 0`, choosing `k` with `4 ≤ ε * k * (k - 1)` bounds all
`≥ k`-rich unit circles by `(ε / 2) * n²` via `H1`, and decomposes the remaining
centers into the `k - 3` fixed-richness slices `r ∈ [3, k)`, each bounded by
`(ε / (2 * (k - 3))) * n²` via `H2`.
-/

namespace OMA.R_Erdos104_erdos_104_R4

open EuclideanGeometry Filter Asymptotics Finset
open scoped Classical

/-- Unit-circle center extraction and deterministic pair-packing tail bound for all `k ≥ 2`. -/
def H1 : Prop :=
  ∀ P : Finset ℝ², ∃ C : Finset ℝ²,
    Erdos104.unitCircleCount P ≤ C.card ∧
    (∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card) ∧
    (∀ k : ℕ, 2 ≤ k →
      k * (k - 1) * (C.filter (fun c => k ≤ (P.filter (fun p => dist p c = 1)).card)).card ≤
        2 * P.card * (P.card - 1))

/-- Open fixed-richness core: for each fixed `r ≥ 3`, the number of unit-circle centers
containing *exactly* `r` points of `P` is `o(|P|²)`. -/
def H2 : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ P C : Finset ℝ², N ≤ P.card →
      (∀ c ∈ C, (P.filter (fun p => dist p c = 1)).card = r) →
      (C.card : ℝ) ≤ ε * (P.card : ℝ) ^ 2

theorem main : H1 → H2 → type_of% @Erdos104.erdos_104 := by
  intro h1 h2
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  let k : ℕ := max (m + 2) 4
  have hk4 : 4 ≤ k := le_max_right _ _
  have hk2 : 2 ≤ k := by omega
  have hkm : m + 2 ≤ k := le_max_left _ _
  have hk_tail : (2 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ ε / 2 := by
    have hk_gt : 4 / ε < (k : ℝ) := by
      have : (m : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : m < k)
      linarith
    have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hkk1_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by positivity
    rw [div_le_div_iff₀ hkk1_pos (by norm_num : (0 : ℝ) < 2)]
    have h4 : 4 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk_gt
    nlinarith
  let numSlices : ℕ := k - 3
  have hnum_pos : 0 < numSlices := by dsimp [numSlices]; omega
  let δ : ℝ := ε / (2 * (numSlices : ℝ))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  -- Choose a uniform threshold `N₀` covering all slices `r ∈ Ico 3 k`.
  have hslice_thresh : ∀ r ∈ Finset.Ico 3 k, ∃ N : ℕ, ∀ P C : Finset ℝ², N ≤ P.card →
      (∀ c ∈ C, (P.filter (fun p => dist p c = 1)).card = r) →
      (C.card : ℝ) ≤ δ * (P.card : ℝ) ^ 2 := by
    intro r hr
    exact h2 r (Finset.mem_Ico.mp hr).1 δ hδ_pos
  choose N_of hN_of using hslice_thresh
  let N₀ : ℕ := (Finset.Ico 3 k).attach.sup (fun r => N_of r.1 r.2)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos104.maxUnitCircleCount n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    unfold Erdos104.maxUnitCircleCount
    apply csSup_le'
    rintro b ⟨P, hPcard, rfl⟩
    apply Nat.le_floor
    obtain ⟨C, hCle, hC3, htail⟩ := h1 P
    have hcast : (Erdos104.unitCircleCount P : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hCle
    refine hcast.trans ?_
    let Ctail : Finset ℝ² := C.filter (fun c => k ≤ (P.filter (fun p => dist p c = 1)).card)
    let Cslice : ℕ → Finset ℝ² := fun r =>
      C.filter (fun c => (P.filter (fun p => dist p c = 1)).card = r)
    have hcov : C ⊆ Ctail ∪ (Finset.Ico 3 k).biUnion Cslice := by
      intro c hc
      by_cases hck : k ≤ (P.filter (fun p => dist p c = 1)).card
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hck⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
        refine ⟨(P.filter (fun p => dist p c = 1)).card, ?_, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
        exact Finset.mem_Ico.mpr ⟨hC3 c hc, by omega⟩
    have hCcard : (C.card : ℝ) ≤ (Ctail.card : ℝ) + ∑ r ∈ Finset.Ico 3 k, ((Cslice r).card : ℝ) := by
      have hnat : C.card ≤ Ctail.card + ∑ r ∈ Finset.Ico 3 k, (Cslice r).card := by
        calc C.card ≤ (Ctail ∪ (Finset.Ico 3 k).biUnion Cslice).card := Finset.card_le_card hcov
          _ ≤ Ctail.card + ((Finset.Ico 3 k).biUnion Cslice).card := Finset.card_union_le _ _
          _ ≤ Ctail.card + ∑ r ∈ Finset.Ico 3 k, (Cslice r).card :=
              Nat.add_le_add_left Finset.card_biUnion_le _
      have hR : (C.card : ℝ) ≤ ((Ctail.card + ∑ r ∈ Finset.Ico 3 k, (Cslice r).card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [Nat.cast_add, Nat.cast_sum] using hR
    have htail_R : (Ctail.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
      have ht := htail k hk2
      have ht_le : k * (k - 1) * Ctail.card ≤ 2 * P.card * P.card :=
        ht.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have ht_R : (k : ℝ) * ((k : ℝ) - 1) * (Ctail.card : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
        have hk1 : 1 ≤ k := by omega
        have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (R := ℝ) hk1
        have h1 : ((k * (k - 1) * Ctail.card : ℕ) : ℝ) ≤ ((2 * P.card * P.card : ℕ) : ℝ) := by
          exact_mod_cast ht_le
        push_cast [hsub, hPcard] at h1
        linarith
      have hkk1_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by
        have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        nlinarith
      calc (Ctail.card : ℝ)
          ≤ (2 * (n : ℝ) ^ 2) / ((k : ℝ) * ((k : ℝ) - 1)) :=
            (le_div_iff₀ hkk1_pos).mpr (by linarith)
        _ = (2 / ((k : ℝ) * ((k : ℝ) - 1))) * (n : ℝ) ^ 2 := by ring
        _ ≤ (ε / 2) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hk_tail (sq_nonneg _)
    have hslices_R : ∑ r ∈ Finset.Ico 3 k, ((Cslice r).card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
      have hterm : ∀ r ∈ Finset.Ico 3 k, ((Cslice r).card : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
        intro r hr
        have hNr : N_of r hr ≤ P.card := by
          rw [hPcard]
          have hle_sup : N_of r hr ≤ N₀ :=
            Finset.le_sup (f := fun x : {x // x ∈ Finset.Ico 3 k} => N_of x.1 x.2)
              (Finset.mem_attach _ ⟨r, hr⟩)
          exact hle_sup.trans hn
        have hbd := hN_of r hr P (Cslice r) hNr (fun c hc => (Finset.mem_filter.mp hc).2)
        rwa [hPcard] at hbd
      calc ∑ r ∈ Finset.Ico 3 k, ((Cslice r).card : ℝ)
          ≤ ∑ _r ∈ Finset.Ico 3 k, (δ * (n : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = ((Finset.Ico 3 k).card : ℝ) * (δ * (n : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (numSlices : ℝ) * (δ * (n : ℝ) ^ 2) := by
            rw [Nat.card_Ico]
        _ = (ε / 2) * (n : ℝ) ^ 2 := by
            dsimp [δ]
            have hnum_ne : (numSlices : ℝ) ≠ 0 := by exact_mod_cast hnum_pos.ne'
            field_simp [hnum_ne]
    linarith
  have hcast_max : (Erdos104.maxUnitCircleCount n : ℝ) ≤ (⌊ε * (n : ℝ) ^ 2⌋₊ : ℝ) := by
    exact_mod_cast hmax
  exact hcast_max.trans (Nat.floor_le (by positivity))

end OMA.R_Erdos104_erdos_104_R4
