import OMAStatements.S_oeis_a231569

/-!
Source: https://oeis.org/A231569

For a term of A231569, doubling `n - 1` relaxes only the exponent of two
in the divisibility test. Separate the two cases within the strata defined by
that exponent, and control the mass of strata above a finite cutoff.
-/

namespace OMA.R_oeis_a231569_R1

open OMA.S_oeis_a231569 Filter
open scoped Topology

private theorem carmichael_iff_two {n : ℕ} (hn : n ∈ terms) :
    n ∈ carmichaelNumbers ↔
      (ArithmeticFunction.carmichael n).factorization 2 ≤ (n - 1).factorization 2 := by
  obtain ⟨hn₁, hn₂, hd⟩ := hn
  have hm : n - 1 ≠ 0 := by omega
  have htw : 2 * (n - 1) ≠ 0 := mul_ne_zero (by decide) hm
  have hnonzero : ArithmeticFunction.carmichael n ≠ 0 :=
    (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero htw)).ne'
  have hfac := (Nat.factorization_le_iff_dvd hnonzero htw).2 hd
  constructor
  · intro h
    exact (Finsupp.le_def.1 ((Nat.factorization_le_iff_dvd hnonzero hm).2 h.2.2)) 2
  · intro h
    refine ⟨hn₁, hn₂, (Nat.factorization_le_iff_dvd hnonzero hm).1 (Finsupp.le_def.2 ?_)⟩
    intro p
    by_cases hp : p = 2
    · simpa only [hp] using h
    · have htwo : (2 : ℕ).factorization p = 0 := by
        rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hp]
      have hp' := Finsupp.le_def.1 hfac p
      simpa only [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hm, Finsupp.add_apply,
        htwo, zero_add] using hp'

open Classical in
private theorem count_as_filter (s : Set ℕ) (N : ℕ) :
    countThrough s N = ((Finset.Icc 1 N).filter (fun n => n ∈ s)).card := by
  have heq : s ∩ Set.Icc 1 N = ((Finset.Icc 1 N).filter (fun n => n ∈ s) : Set ℕ) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    exact and_comm
  rw [countThrough, heq, Set.ncard_coe_finset]

private theorem limit_of_strata (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (hL : ∀ m, Tendsto (g m) atTop (𝓝 (L m)))
    (hm : ∀ m k, m ≤ k → ∀ N, g m N ≤ g k N)
    (hu : ∀ m N, g m N ≤ f N) (hf : ∀ N, f N ≤ 1)
    (herror : ∀ ε : ℝ, 0 < ε → ∃ m, ∀ᶠ N in atTop, f N - g m N ≤ ε) :
    ∃ d, Tendsto f atTop (𝓝 d) := by
  have hm' : Monotone L := fun m k h => le_of_tendsto_of_tendsto' (hL m) (hL k) (hm m k h)
  have hbound : BddAbove (Set.range L) := ⟨1, by
    rintro _ ⟨m, rfl⟩
    exact le_of_tendsto' (hL m) (fun N => (hu m N).trans (hf N))⟩
  let d := ⨆ m, L m
  have hd : Tendsto L atTop (𝓝 d) := tendsto_atTop_ciSup hm' hbound
  refine ⟨d, Metric.tendsto_atTop.2 ?_⟩
  intro ε hε
  obtain ⟨m, htail⟩ := herror (ε / 3) (by positivity)
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hd (ε / 3) (by positivity)
  let j := max m k
  have hj := hk j (le_max_right _ _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 htail
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 (hL j) (ε / 3) (by positivity)
  refine ⟨max N₀ N₁, fun N hN => ?_⟩
  have ht := hN₀ N ((le_max_left _ _).trans hN)
  have hg := hN₁ N ((le_max_right _ _).trans hN)
  have hmn := hm m j (le_max_left _ _) N
  have hun := hu j N
  rw [Real.dist_eq, abs_lt] at hj hg ⊢
  constructor <;> linarith only [hj.1, hj.2, hg.1, hg.2, ht, hmn, hun]

private theorem normalize_le_one (a b : ℕ) (h : a ≤ b) : (a : ℝ) / b ≤ 1 := by
  by_cases hb : b = 0
  · simp [hb]
  · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hb)).2 (by exact_mod_cast h)

/-- Each fixed exponent stratum has limits for its two divisibility cases,
and each case has positive limiting mass in some stratum. -/
def H1 : Prop :=
  let v := fun n : ℕ => (n - 1).factorization 2
  let good := fun n : ℕ => (ArithmeticFunction.carmichael n).factorization 2 ≤ v n
  ∃ L R : ℕ → ℝ, (∃ j, 0 < L j) ∧ (∃ j, 0 < R j) ∧ ∀ j : ℕ,
    Tendsto (fun N : ℕ =>
      (countThrough {n | n ∈ terms ∧ good n ∧ v n = j} N : ℝ) / countThrough terms N) atTop (𝓝 (L j)) ∧
    Tendsto (fun N : ℕ =>
      (countThrough {n | n ∈ terms ∧ ¬ good n ∧ v n = j} N : ℝ) / countThrough terms N) atTop (𝓝 (R j))

/-- Large exponents of two in `n - 1` account for arbitrarily little of the family. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ᶠ N : ℕ in atTop,
    (countThrough {n | n ∈ terms ∧ m ≤ (n - 1).factorization 2} N : ℝ) /
      countThrough terms N ≤ ε

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a231569.main := by
  classical
  intro hstrata htail
  let v := fun n : ℕ => (n - 1).factorization 2
  let good := fun n : ℕ => (ArithmeticFunction.carmichael n).factorization 2 ≤ v n
  let S := fun N : ℕ => (Finset.Icc 1 N).filter (fun n => n ∈ terms)
  let G := fun N : ℕ => (S N).filter good
  let B := fun N : ℕ => (S N).filter (fun n => ¬ good n)
  let whole := fun N : ℕ => (S N).card
  let f := fun N : ℕ => ((G N).card : ℝ) / whole N
  let g := fun m N : ℕ => (((G N).filter (fun n => v n ∈ Finset.range m)).card : ℝ) / whole N
  obtain ⟨L, R, ⟨j, hj⟩, ⟨k, hk⟩, hlimits⟩ := hstrata
  have hwhole (N : ℕ) : countThrough terms N = whole N := count_as_filter _ _
  have hgood (N : ℕ) : countThrough (terms ∩ carmichaelNumbers) N = (G N).card := by
    rw [count_as_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter, G, S, Set.mem_inter_iff, and_assoc]
    exact and_congr_right (fun _ => and_congr_right (fun hn => carmichael_iff_two hn))
  have hl (i : ℕ) : Tendsto (fun N : ℕ => (((G N).filter (fun n => v n = i)).card : ℝ) / whole N)
      atTop (𝓝 (L i)) := by
    refine ((hlimits i).1).congr fun N => ?_
    rw [hwhole, count_as_filter]
    congr 3
    ext n
    simp only [G, S, good, v, Finset.mem_filter, Set.mem_ofPred_eq, and_assoc]
  have hr (i : ℕ) : Tendsto (fun N : ℕ => (((B N).filter (fun n => v n = i)).card : ℝ) / whole N)
      atTop (𝓝 (R i)) := by
    refine ((hlimits i).2).congr fun N => ?_
    rw [hwhole, count_as_filter]
    congr 3
    ext n
    simp only [B, S, good, v, Finset.mem_filter, Set.mem_ofPred_eq, and_assoc]
  have hcap (m : ℕ) : Tendsto (g m) atTop (𝓝 (∑ i ∈ Finset.range m, L i)) := by
    refine (tendsto_finsetSum _ (fun i _ => hl i)).congr fun N => ?_
    simp only [g, ← Finset.sum_div, ← Nat.cast_sum,
      Finset.sum_card_fiberwise_eq_card_filter]
  have hle (m N : ℕ) : g m N ≤ f N := by
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (Nat.cast_nonneg _)
  have hu (N : ℕ) : f N ≤ 1 := normalize_le_one _ _ (Finset.card_le_card (Finset.filter_subset _ _))
  have hmono (m l : ℕ) (hml : m ≤ l) (N : ℕ) : g m N ≤ g l N := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro n hn
    obtain ⟨hnG, hnm⟩ := Finset.mem_filter.1 hn
    exact Finset.mem_filter.2 ⟨hnG, Finset.range_mono hml hnm⟩
  have ht (ε : ℝ) (hε : 0 < ε) : ∃ m, ∀ᶠ N in atTop, f N - g m N ≤ ε := by
    obtain ⟨m, hm⟩ := htail ε hε
    refine ⟨m, ?_⟩
    filter_upwards [hm] with N hN
    have hsplit := Finset.card_filter_add_card_filter_not (s := G N)
      (p := fun n => v n ∈ Finset.range m)
    have htailEq : countThrough {n | n ∈ terms ∧ m ≤ v n} N =
        ((S N).filter (fun n => v n ∉ Finset.range m)).card := by
      rw [count_as_filter]
      congr 1
      ext n
      simp only [S, Finset.mem_filter, Finset.mem_range, not_lt, Set.mem_setOf_eq, and_assoc]
    rw [htailEq, hwhole] at hN
    have hsub : ((G N).filter (fun n => v n ∉ Finset.range m)) ⊆
        ((S N).filter (fun n => v n ∉ Finset.range m)) := by
      intro n hn
      obtain ⟨hnG, hv⟩ := Finset.mem_filter.1 hn
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hnG).1, hv⟩
    have hineq := div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card hsub) : (_ : ℝ) ≤ _) (Nat.cast_nonneg (whole N))
    have hcast := congrArg (fun c : ℕ => (c : ℝ)) hsplit
    push_cast at hcast
    dsimp only [f, g]
    rw [← sub_div, ← hcast, add_sub_cancel_left]
    exact hineq.trans hN
  obtain ⟨d, hd⟩ := limit_of_strata f g (fun m => ∑ i ∈ Finset.range m, L i) hcap hmono hle hu ht
  have hd₀ : 0 < d := hj.trans_le (le_of_tendsto_of_tendsto' (hl j) hd (fun N =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
      (Nat.cast_nonneg _)))
  have hd₁ : d + R k ≤ 1 := by
    apply le_of_tendsto' (hd.add (hr k))
    intro N
    rw [← add_div, ← Nat.cast_add]
    apply normalize_le_one
    have h := Finset.card_filter_add_card_filter_not (s := S N) (p := good)
    exact (Nat.add_le_add_left (Finset.card_le_card (Finset.filter_subset _ _)) _).trans_eq h
  refine ⟨d, hd₀, by linarith, hd.congr fun N => ?_⟩
  rw [hgood, hwhole]

end OMA.R_oeis_a231569_R1
