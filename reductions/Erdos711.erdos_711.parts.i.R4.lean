import FormalConjectures.ErdosProblems.«711»
import Mathlib

/-!
# Hall's marriage theorem and LCM-periodicity reduction for Erdős Problem 711 (i)

Reduces Erdős Problem 711 (i) (`∃ error = o(1), ∀ᶠ n, ∀ m, ∃ L ≤ n^(1 + error n),
HasDivisibleDistinctTuple n m L`) directly to Hall's marriage condition on multiples
in `(m, m + L)` restricted to a single period `m < lcm(1, …, n)`:
- `H1`: Hall's marriage equivalence and LCM-periodicity — (i) `HasDivisibleDistinctTuple n m L`
  holds whenever every `S ⊆ Finset.Icc 1 n` has at least `S.card` integers in `Finset.Ioo m (m + L)`
  divisible by some `k ∈ S`; and (ii) `HasDivisibleDistinctTuple n (m % (Finset.Icc 1 n).lcm id) L`
  implies `HasDivisibleDistinctTuple n m L`. (Provable via `Finset.all_card_le_biUnion_card_iff_existsInjective'`.)
- `H2`: Open pure-`ℕ` Hall-condition core over a single LCM period: for every `j ≥ 1`, there
  exists `N` such that for every `n ≥ N` and every `m < (Finset.Icc 1 n).lcm id`, some `L` with
  `L ^ j ≤ n ^ (j + 1)` satisfies Hall's condition on `Finset.Icc 1 n`.

Inside `main`, a diagonal sequence `K n` (the largest `j ≤ n` whose threshold is passed)
satisfies `K n → ∞`, so `error n = 1 / K n` satisfies `error =o[atTop] 1` and
`L ^ (K n) ≤ n ^ (K n + 1)` implies `L ≤ n ^ (1 + error n)`.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R4

open Filter Asymptotics Finset Erdos711
open scoped Classical Topology

/-- Hall's marriage theorem and LCM-periodicity bridge for `HasDivisibleDistinctTuple` (provable). -/
def H1 : Prop :=
  (∀ n m L : ℕ,
    (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n →
      S.card ≤ ((Finset.Ioo m (m + L)).filter (fun x => ∃ k ∈ S, k ∣ x)).card) →
    HasDivisibleDistinctTuple n m L) ∧
  (∀ n m L : ℕ, 1 ≤ n →
    HasDivisibleDistinctTuple n (m % (Finset.Icc 1 n).lcm id) L →
    HasDivisibleDistinctTuple n m L)

/-- Open pure-`ℕ` Hall-condition core over a single LCM period `m < lcm(1, …, n)`. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ m : ℕ, m < (Finset.Icc 1 n).lcm id →
      ∃ L : ℕ, L ^ j ≤ n ^ (j + 1) ∧
        ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n →
          S.card ≤ ((Finset.Ioo m (m + L)).filter (fun x => ∃ k ∈ S, k ∣ x)).card

theorem main : H1 → H2 → type_of% @Erdos711.erdos_711.parts.i := by
  intro h1 h2
  obtain ⟨hhall, hper⟩ := h1
  choose N_of hN_of using fun j : ℕ => h2 (j + 1) (Nat.succ_pos j)
  let Nmax : ℕ → ℕ := fun r => (Finset.range (r + 1)).sup N_of
  have hNmax_mono : Monotone Nmax := fun a b hab =>
    Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hab 1))
  have hNmax_ge : ∀ r : ℕ, N_of r ≤ Nmax r := fun r =>
    Finset.le_sup (f := N_of) (Finset.mem_range.mpr (Nat.lt_succ_self r))
  -- For each `n`, let `K n` be the largest `j ∈ [1, n]` such that `Nmax (j - 1) ≤ n` (or `0`).
  let K : ℕ → ℕ := fun n =>
    ((Finset.Icc 1 n).filter (fun j => Nmax (j - 1) ≤ n)).sup id
  let err : ℕ → ℝ := fun n => if K n = 0 then 1 else 1 / (K n : ℝ)
  have hK_ge : ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, max (Nmax (j - 1)) j ≤ n → j ≤ K n := by
    intro j hj n hn
    have hmem : j ∈ (Finset.Icc 1 n).filter (fun i => Nmax (i - 1) ≤ n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, (le_max_right _ _).trans hn⟩,
        (le_max_left _ _).trans hn⟩
    exact Finset.le_sup (f := id) hmem
  have hK_mem : ∀ n : ℕ, 1 ≤ K n → Nmax (K n - 1) ≤ n := by
    intro n hKn
    let S := (Finset.Icc 1 n).filter (fun i => Nmax (i - 1) ≤ n)
    have hSne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : K n = 0 := by dsimp [K]; rw [show ((Finset.Icc 1 n).filter _) = ∅ from h]; simp
      omega
    obtain ⟨j, hjS, hjmax⟩ := Finset.exists_max_image S id hSne
    have hKeq : K n = j := by
      apply le_antisymm
      · exact Finset.sup_le fun i hi => hjmax i hi
      · exact Finset.le_sup (f := id) hjS
    rw [hKeq]
    exact (Finset.mem_filter.mp hjS).2
  have herr_o : err =o[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / c)
    have hj1 : 1 ≤ j := by
      have hpos : (0 : ℝ) < (j : ℝ) := lt_trans (by positivity) hj
      exact_mod_cast (by exact_mod_cast hpos : (0 : ℕ) < j)
    filter_upwards [eventually_ge_atTop (max (Nmax (j - 1)) j)] with n hn
    have hKn : j ≤ K n := hK_ge j hj1 n hn
    have hK_pos : 0 < K n := by omega
    have hK_R : (j : ℝ) ≤ (K n : ℝ) := by exact_mod_cast hKn
    have hK_Rpos : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast hK_pos
    have herr_eq : err n = 1 / (K n : ℝ) := by
      dsimp only [err]
      rw [if_neg hK_pos.ne']
    rw [herr_eq, Real.norm_of_nonneg (by positivity), norm_one, mul_one]
    have h1 : 1 / (K n : ℝ) ≤ 1 / (j : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hj1) hK_R
    have h2' : 1 / (j : ℝ) ≤ c := by
      rw [div_le_iff₀ (by exact_mod_cast hj1)]
      have := (div_lt_iff₀ hc).mp hj
      linarith
    exact h1.trans h2'
  refine ⟨err, herr_o, ?_⟩
  filter_upwards [eventually_ge_atTop (max (Nmax 0) 1)] with n hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hK1 : 1 ≤ K n := hK_ge 1 le_rfl n hn
  have hN_le : N_of (K n - 1) ≤ n := (hNmax_ge (K n - 1)).trans (hK_mem n hK1)
  have hlcm_pos : 0 < (Finset.Icc 1 n).lcm id := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hdvd : 1 ∣ (Finset.Icc 1 n).lcm id := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩)
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨k, hk, hk0⟩ := h0
    have := (Finset.mem_Icc.mp hk).1
    dsimp only [id] at hk0
    omega
  intro m
  let m' : ℕ := m % (Finset.Icc 1 n).lcm id
  have hm'_lt : m' < (Finset.Icc 1 n).lcm id := Nat.mod_lt m hlcm_pos
  obtain ⟨L, hLpow, hLhall⟩ := hN_of (K n - 1) n hN_le m' hm'_lt
  have hKsub : K n - 1 + 1 = K n := by omega
  rw [hKsub] at hLpow
  have hdt' : HasDivisibleDistinctTuple n m' L := hhall n m' L hLhall
  have hdt : HasDivisibleDistinctTuple n m L := hper n m L hn1 hdt'
  refine ⟨L, hdt, ?_⟩
  have herr_eq : err n = 1 / (K n : ℝ) := by
    dsimp only [err]
    rw [if_neg (by omega : K n ≠ 0)]
  rw [herr_eq]
  have hK_Rpos : (0 : ℝ) < (K n : ℝ) := by exact_mod_cast (by omega : 0 < K n)
  have hL_powR : (L : ℝ) ^ (K n) ≤ ((n : ℝ) ^ (1 + 1 / (K n : ℝ))) ^ (K n) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ _) (K n), ← Real.rpow_mul (Nat.cast_nonneg n)]
    have hexp : (1 + 1 / (K n : ℝ)) * (K n : ℝ) = ((K n + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hK_Rpos.ne']
    rw [hexp, Real.rpow_natCast]
    exact_mod_cast hLpow
  exact le_of_pow_le_pow_left₀ (by omega : K n ≠ 0) (Real.rpow_nonneg (Nat.cast_nonneg n) _) hL_powR

end OMA.R_Erdos711_erdos_711_parts_i_R4
