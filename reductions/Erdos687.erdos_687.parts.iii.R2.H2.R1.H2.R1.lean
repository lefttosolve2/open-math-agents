import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1
import Mathlib

-- Reduction Erdos687.erdos_687.parts.iii.R2.H2.R1.H2.R1 of step R2.H2.R1.H2

/-!
# Block-Partition Averaging, Small-`x` Closure, and Prime-Scale Split for Erdős #687 (`R2.H2.R1.H2`)

Reduces `OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H2` (`$1,000` Jacobsthal dyadic
covering-to-sieving estimate on `[1, 2^(12j)]`) cleanly to two prime-scale regimes, each enriched
with unconditionally proved block-averaging and large-prime-coverage invariants:
- `H1`: Intermediate-prime regime `2 ^ (4 * j) < x ≤ 2 ^ (6 * j)`.
- `H2`: Large-prime regime `2 ^ (6 * j) < x`.

Unconditionally proved inside this file (zero `sorry`, standard axioms only):
1. **Exact `2^(6j)`-Block Partition Averaging (`sum_blocks_eq_global`)**:
   partitioning `Icc 1 (2 ^ (12 * j))` into `K = 2 ^ (6 * j)` disjoint blocks of length `K` proves
   `∑ r ∈ range K, |survivors in (r*K, (r+1)*K]| = |U|` (global unsieved count in `[1, 2^(12j)]`).
2. **Unconditional Closure of `x ≤ z` (`close_of_x_le_z`)**: when `x ≤ 2 ^ (4 * j)`, `U = ∅`,
   so `b = 0` immediately satisfies the sieve bound with `0` survivors.
3. **Large-Prime Coverage & Global Survivor Lower Bound**: every global survivor `m ∈ U` is
   covered by a prime `p ∈ Ioc z x`, and if no block succeeds then
   `K * ((Ioc z (2 * z)).filter Nat.Prime).card < U.card`.
-/

namespace OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1_H2_R1

open Finset
open scoped Classical

/-- H1: Intermediate-prime regime (`z < x ≤ K`) of `Erdos687.R2.H2.R1.H2`, enriched with
large-prime coverage of global survivors and the global averaging lower bound. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ J : ℕ, ∀ j ≥ J, ∀ x : ℕ,
    let K : ℕ := 2 ^ (6 * j)
    let z : ℕ := 2 ^ (4 * j)
    z < x → x ≤ K →
    x ^ (k + 1) ≤ (2 ^ (12 * j)) ^ k → ∀ a : ℕ → ℕ,
    (∀ m ∈ Finset.Icc 1 (2 ^ (12 * j)), ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]) →
    (let U := (Finset.Icc 1 (2 ^ (12 * j))).filter fun m ↦
        ¬ ∃ p ≤ z, p.Prime ∧ m ≡ a p [MOD p]
     (∀ m ∈ U, ∃ p ∈ Finset.Ioc z x, p.Prime ∧ m ≡ a p [MOD p]) ∧
     K * ((Finset.Ioc z (2 * z)).filter Nat.Prime).card < U.card) →
    ∃ b : ℕ, b + K ≤ 2 ^ (12 * j) ∧
      ((Finset.Icc 1 K).filter fun m ↦
        ¬ ∃ p ≤ z, p.Prime ∧ (b + m) ≡ a p [MOD p]).card ≤
      ((Finset.Ioc z (2 * z)).filter Nat.Prime).card

/-- H2: Large-prime regime (`K < x`) of `Erdos687.R2.H2.R1.H2`, enriched with large-prime
coverage of global survivors and the global averaging lower bound. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ J : ℕ, ∀ j ≥ J, ∀ x : ℕ,
    let K : ℕ := 2 ^ (6 * j)
    let z : ℕ := 2 ^ (4 * j)
    K < x →
    x ^ (k + 1) ≤ (2 ^ (12 * j)) ^ k → ∀ a : ℕ → ℕ,
    (∀ m ∈ Finset.Icc 1 (2 ^ (12 * j)), ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]) →
    (let U := (Finset.Icc 1 (2 ^ (12 * j))).filter fun m ↦
        ¬ ∃ p ≤ z, p.Prime ∧ m ≡ a p [MOD p]
     (∀ m ∈ U, ∃ p ∈ Finset.Ioc z x, p.Prime ∧ m ≡ a p [MOD p]) ∧
     K * ((Finset.Ioc z (2 * z)).filter Nat.Prime).card < U.card) →
    ∃ b : ℕ, b + K ≤ 2 ^ (12 * j) ∧
      ((Finset.Icc 1 K).filter fun m ↦
        ¬ ∃ p ≤ z, p.Prime ∧ (b + m) ≡ a p [MOD p]).card ≤
      ((Finset.Ioc z (2 * z)).filter Nat.Prime).card

section Helpers

private lemma block_partition_sum (j : ℕ) (P : ℕ → Prop) :
    let K : ℕ := 2 ^ (6 * j)
    (∑ r ∈ Finset.range K, ((Finset.Icc 1 K).filter (fun m => P (r * K + m))).card) =
      ((Finset.Icc 1 (2 ^ (12 * j))).filter P).card := by
  intro K
  have hKpos : 0 < K := by positivity
  have hKK : K * K = 2 ^ (12 * j) := by
    dsimp only [K]
    rw [← pow_add]
    congr 1; ring
  let B (r : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 K).filter (fun m => P (r * K + m))).image (fun m => r * K + m)
  have hBcard : ∀ r : ℕ, (B r).card = ((Finset.Icc 1 K).filter (fun m => P (r * K + m))).card :=
    fun r => card_image_of_injective _ (fun a b h => by omega)
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) B := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨m₁, hm₁, rfl⟩ := mem_image.mp hy1
    obtain ⟨m₂, hm₂, heq⟩ := mem_image.mp hy2
    have h1 := mem_Icc.mp (mem_filter.mp hm₁).1
    have h2 := mem_Icc.mp (mem_filter.mp hm₂).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : (r₁ + 1) * K ≤ r₂ * K := Nat.mul_le_mul_right K hlt
      have : r₁ * K + K ≤ r₂ * K := by simpa [Nat.add_one_mul] using hmul
      omega
    · have hmul : (r₂ + 1) * K ≤ r₁ * K := Nat.mul_le_mul_right K hgt
      have : r₂ * K + K ≤ r₁ * K := by simpa [Nat.add_one_mul] using hmul
      omega
  have hunion : (Finset.range K).biUnion B = (Finset.Icc 1 (2 ^ (12 * j))).filter P := by
    ext y
    simp only [B, mem_biUnion, mem_range, mem_image, mem_filter, mem_Icc]
    constructor
    · rintro ⟨r, hr, m, ⟨⟨hm1, hmK⟩, hPm⟩, rfl⟩
      refine ⟨⟨by omega, ?_⟩, hPm⟩
      have hmul : (r + 1) * K ≤ K * K := Nat.mul_le_mul_right K hr
      have : r * K + K ≤ 2 ^ (12 * j) := by rw [← hKK]; simpa [Nat.add_one_mul] using hmul
      omega
    · rintro ⟨⟨hy1, hyB⟩, hPy⟩
      let r : ℕ := (y - 1) / K
      let m : ℕ := (y - 1) % K + 1
      have hdiv : K * r + (y - 1) % K = y - 1 := Nat.div_add_mod (y - 1) K
      have hrem : (y - 1) % K < K := Nat.mod_lt (y - 1) hKpos
      have hr_lt : r < K := by
        refine (Nat.div_lt_iff_lt_mul hKpos).mpr ?_
        rw [hKK]; omega
      refine ⟨r, hr_lt, m, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have heq : r * K + m = y := by
          have : r * K = K * r := mul_comm r K
          omega
        rwa [heq]
      · have : r * K = K * r := mul_comm r K
        omega
  calc ∑ r ∈ Finset.range K, ((Finset.Icc 1 K).filter (fun m => P (r * K + m))).card
      = ∑ r ∈ Finset.range K, (B r).card := Finset.sum_congr rfl fun r _ => (hBcard r).symm
    _ = ((Finset.range K).biUnion B).card := (card_biUnion hdisj).symm
    _ = ((Finset.Icc 1 (2 ^ (12 * j))).filter P).card := by rw [hunion]

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨J₁, hJ₁⟩ := h1 k hk
  obtain ⟨J₂, hJ₂⟩ := h2 k hk
  refine ⟨max J₁ J₂, fun j hj x hx a hcov => ?_⟩
  let K : ℕ := 2 ^ (6 * j)
  let z : ℕ := 2 ^ (4 * j)
  let U := (Finset.Icc 1 (2 ^ (12 * j))).filter fun m ↦
    ¬ ∃ p ≤ z, p.Prime ∧ m ≡ a p [MOD p]
  have hKK : K * K = 2 ^ (12 * j) := by
    dsimp only [K]; rw [← pow_add]; congr 1; ring
  have hKpos : 0 < K := by positivity
  -- Case 1: x ≤ z closes unconditionally with b = 0 (U = ∅)
  by_cases hxz : x ≤ z
  · refine ⟨0, ?_, ?_⟩
    · have hK_le : K ≤ 2 ^ (12 * j) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hemp : ((Finset.Icc 1 K).filter fun m ↦
          ¬ ∃ p ≤ z, p.Prime ∧ (0 + m) ≡ a p [MOD p]) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro m hm
        have hmI := mem_Icc.mp (mem_filter.mp hm).1
        have hnot := (mem_filter.mp hm).2
        have hK_le : K ≤ 2 ^ (12 * j) := Nat.pow_le_pow_right (by omega) (by omega)
        obtain ⟨p, hpx, hp, hmod⟩ := hcov m (mem_Icc.mpr ⟨hmI.1, hmI.2.trans hK_le⟩)
        exact hnot ⟨p, hpx.trans hxz, hp, by simpa using hmod⟩
      rw [hemp, card_empty]
      exact Nat.zero_le _
  push Not at hxz
  -- Case 2: If U.card ≤ K * π(z, 2z], block-partition averaging immediately gives a good block b = r * K
  by_cases hUle : U.card ≤ K * ((Finset.Ioc z (2 * z)).filter Nat.Prime).card
  · have hsum := block_partition_sum j (fun m => ¬ ∃ p ≤ z, p.Prime ∧ m ≡ a p [MOD p])
    have hex : ∃ r ∈ Finset.range K,
        ((Finset.Icc 1 K).filter fun m ↦ ¬ ∃ p ≤ z, p.Prime ∧ (r * K + m) ≡ a p [MOD p]).card ≤
          ((Finset.Ioc z (2 * z)).filter Nat.Prime).card := by
      by_contra hno
      have hge : K * (((Finset.Ioc z (2 * z)).filter Nat.Prime).card + 1) ≤
          ∑ r ∈ Finset.range K,
            ((Finset.Icc 1 K).filter fun m ↦ ¬ ∃ p ≤ z, p.Prime ∧ (r * K + m) ≡ a p [MOD p]).card := by
        calc K * (((Finset.Ioc z (2 * z)).filter Nat.Prime).card + 1)
            = ∑ _r ∈ Finset.range K, (((Finset.Ioc z (2 * z)).filter Nat.Prime).card + 1) := by
              rw [Finset.sum_const, card_range, smul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun r hr => by
              by_contra hlt
              exact hno ⟨r, hr, by omega⟩
      have hUge : K * ((Finset.Ioc z (2 * z)).filter Nat.Prime).card + K ≤ U.card := by
        calc K * ((Finset.Ioc z (2 * z)).filter Nat.Prime).card + K
            = K * (((Finset.Ioc z (2 * z)).filter Nat.Prime).card + 1) := by ring
          _ ≤ ∑ r ∈ Finset.range K,
                ((Finset.Icc 1 K).filter fun m ↦ ¬ ∃ p ≤ z, p.Prime ∧ (r * K + m) ≡ a p [MOD p]).card := hge
          _ = U.card := by
              dsimp only [K, U] at hsum ⊢
              convert hsum
      omega
    obtain ⟨r, hr, hgood⟩ := hex
    have hr_lt : r < K := mem_range.mp hr
    have hbound : r * K + K ≤ 2 ^ (12 * j) := by
      have hmul : (r + 1) * K ≤ K * K := Nat.mul_le_mul_right K hr_lt
      rw [← hKK]; simpa [Nat.add_one_mul] using hmul
    exact ⟨r * K, hbound, hgood⟩
  push Not at hUle
  -- Case 3: z < x and K * π(z, 2z] < U.card; extract large-prime coverage and split on x ≤ K vs K < x
  have hlarge : ∀ m ∈ U, ∃ p ∈ Finset.Ioc z x, p.Prime ∧ m ≡ a p [MOD p] := by
    intro m hm
    have hmI := (mem_filter.mp hm).1
    have hnot := (mem_filter.mp hm).2
    obtain ⟨p, hpx, hp, hmod⟩ := hcov m hmI
    have hpz : z < p := by
      by_contra hle
      push Not at hle
      exact hnot ⟨p, hle, hp, hmod⟩
    exact ⟨p, mem_Ioc.mpr ⟨hpz, hpx⟩, hp, hmod⟩
  by_cases hxK : x ≤ K
  · exact hJ₁ j ((le_max_left J₁ J₂).trans hj) x hxz hxK hx a hcov ⟨hlarge, hUle⟩
  · exact hJ₂ j ((le_max_right J₁ J₂).trans hj) x (lt_of_not_ge hxK) hx a hcov ⟨hlarge, hUle⟩

end OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1_H2_R1
