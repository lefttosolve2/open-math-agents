import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H2_R1

/-!
Between successive integers the denominator is unchanged, and the real
exceptional set is contained in the exceptional set at the lower integer.
-/

namespace Erdos417.FloorBridge

open Finset Filter
open scoped Classical Topology

private def totientsFrom (x : ℝ) : Set ℕ :=
  Nat.totient '' {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ x}

private def exceptions (x : ℝ) : Set ℕ :=
  {k : ℕ | k ∈ Set.range Nat.totient ∧ (k : ℝ) ≤ x} \
    ({k : ℕ | (k : ℝ) ≤ x} ∩ totientsFrom (2 * x))

private theorem totientsFrom_eq_image (x : ℝ) (hx : 0 ≤ x) :
    totientsFrom x = (((Icc 1 ⌊x⌋₊).image Nat.totient : Finset ℕ) : Set ℕ) := by
  ext k
  constructor
  · rintro ⟨j, ⟨hj, hjx⟩, rfl⟩
    change Nat.totient j ∈ (Icc 1 ⌊x⌋₊).image Nat.totient
    exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj, (Nat.le_floor_iff hx).mpr hjx⟩, rfl⟩
  · intro hk
    change k ∈ (Icc 1 ⌊x⌋₊).image Nat.totient at hk
    obtain ⟨j, hj, hjk⟩ := mem_image.mp hk
    obtain ⟨hj1, hjn⟩ := mem_Icc.mp hj
    exact ⟨j, ⟨hj1, (Nat.le_floor_iff hx).mp hjn⟩, hjk⟩

private theorem exceptions_subset (x : ℝ) (hx : 0 ≤ x) :
    exceptions x ⊆
      (((range (⌊x⌋₊ + 1)).filter (· ∈ Set.range Nat.totient) \
        ((Icc 1 (2 * ⌊x⌋₊)).image Nat.totient) : Finset ℕ) : Set ℕ) := by
  intro k hk
  have hkle : (k : ℝ) ≤ x := hk.1.2
  have htot : k ∈ Set.range Nat.totient := hk.1.1
  change k ∈ (range (⌊x⌋₊ + 1)).filter (· ∈ Set.range Nat.totient) \
    (Icc 1 (2 * ⌊x⌋₊)).image Nat.totient
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.le_floor_iff hx).mpr hkle)), htot⟩, ?_⟩
  intro hfind
  obtain ⟨j, hj, hjk⟩ := mem_image.mp hfind
  obtain ⟨hj1, hjn⟩ := mem_Icc.mp hj
  have hjreal : (j : ℝ) ≤ 2 * ((⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hjn
  have hjx : (j : ℝ) ≤ 2 * x :=
    hjreal.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num))
  exact hk.2 ⟨hkle, ⟨j, ⟨hj1, hjx⟩, hjk⟩⟩

theorem discretization : OMA.R_Erdos417_erdos_417_parts_ii_R1_H2_R1.H1 := by
  intro bound
  change Tendsto (fun x : ℝ => ((exceptions x).ncard : ℝ) / (totientsFrom x).ncard)
    atTop (𝓝 0)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN, hcount⟩ := bound (m + 1) (by omega)
  refine ⟨(N : ℝ), ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := (Nat.cast_nonneg N).trans hx
  let n := ⌊x⌋₊
  have hNn : N ≤ n := (Nat.le_floor_iff hx0).mpr hx
  have hn1 : 1 ≤ n := hN.trans hNn
  have hdenEq : (totientsFrom x).ncard = ((Icc 1 n).image Nat.totient).card := by
    rw [totientsFrom_eq_image x hx0, Set.ncard_coe_finset]
  have hnum :
      (exceptions x).ncard ≤
        (((range (n + 1)).filter (· ∈ Set.range Nat.totient)) \
          ((Icc 1 (2 * n)).image Nat.totient)).card := by
    simpa only [Set.ncard_coe_finset] using
      Set.ncard_le_ncard (exceptions_subset x hx0) (Finset.finite_toSet _)
  have hscaled : (m + 1) * (exceptions x).ncard ≤ (totientsFrom x).ncard := by
    rw [hdenEq]
    exact (Nat.mul_le_mul_left (m + 1) hnum).trans (hcount n hNn)
  have hden : 0 < (totientsFrom x).ncard := by
    rw [hdenEq]
    exact card_pos.mpr ⟨1, mem_image.mpr
      ⟨1, mem_Icc.mpr ⟨le_rfl, hn1⟩, Nat.totient_one⟩⟩
  have hdenReal : (0 : ℝ) < (totientsFrom x).ncard := by exact_mod_cast hden
  have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hscaledReal :
      ((m : ℝ) + 1) * ((exceptions x).ncard : ℝ) ≤ (totientsFrom x).ncard := by
    exact_mod_cast hscaled
  have hratio :
      ((exceptions x).ncard : ℝ) / (totientsFrom x).ncard ≤ 1 / ((m : ℝ) + 1) := by
    apply (div_le_div_iff₀ hdenReal hmpos).mpr
    simpa only [one_mul, mul_comm] using hscaledReal
  have hnonneg : 0 ≤ ((exceptions x).ncard : ℝ) / (totientsFrom x).ncard := by positivity
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hratio.trans_lt hm

end Erdos417.FloorBridge

theorem OMA.solution : OMA.R_Erdos417_erdos_417_parts_ii_R1_H2_R1.H1 :=
  Erdos417.FloorBridge.discretization
