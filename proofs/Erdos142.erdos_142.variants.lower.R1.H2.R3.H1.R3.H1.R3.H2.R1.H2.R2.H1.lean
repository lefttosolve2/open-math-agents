import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R3.H2.R1.H2.R2.H1
-- Credit: @tsik2011-dev

/-!
# Trivial Cardinality Bound and Tiling Block-Submultiplicativity (`r 4 N ≤ N` and `r 4 (q * N) ≤ q * r 4 N`)

Proves both components of `H1`:
1. Any subset of `Finset.Icc 1 N` has cardinality at most `N`.
2. Partitioning `{1, ..., q * N}` into `q` contiguous shifted blocks of length `N`, an AP-free
   subset intersects each block in an AP-free subset of `{1, ..., N}` of size at most `r 4 N`.
-/

namespace OMA.Proof_Erdos142_R3_H2_R1_H2_R2_H1

open Erdos142

private lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

private lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma r_le_self (N : ℕ) : r 4 N ≤ N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine csSup_le ?_ ?_
  · refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    rw [apFree_iff (by norm_num)]
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by norm_num)
  · rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS

lemma r_mul_le (q N : ℕ) (hN : 0 < N) : r 4 (q * N) ≤ q * r 4 N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine csSup_le ?_ ?_
  · refine ⟨0, ∅, Finset.empty_subset _, ?_, Finset.card_empty⟩
    rw [apFree_iff (by norm_num)]
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by norm_num)
  · rintro _ ⟨S, hS, hSfree, rfl⟩
    let B (j : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter (fun x => j * N + x ∈ S)
    have hB_le : ∀ j : ℕ, (B j).card ≤ r 4 N := by
      intro j
      apply card_le_r (Finset.filter_subset _ _)
      rw [apFree_iff (by norm_num)]
      rintro ⟨a, d, hd, hmem⟩
      refine ((apFree_iff (by norm_num)).mp hSfree) ⟨j * N + a, d, hd, fun i hi => ?_⟩
      have hmi : j * N + (a + i * d) ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp (hmem i hi))).2
      have heq : j * N + a + i * d = j * N + (a + i * d) := by omega
      rwa [heq]
    have hcover : S ⊆ (Finset.range q).biUnion (fun j => (B j).image (fun x => j * N + x)) := by
      intro y hy
      have hy_bnd := Finset.mem_Icc.mp (hS hy)
      let j : ℕ := (y - 1) / N
      let x : ℕ := (y - 1) % N + 1
      have hj : j ∈ Finset.range q := by
        have hlt : y - 1 < N * q := by rw [Nat.mul_comm N q]; omega
        exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hlt)
      have hmod : (y - 1) % N < N := Nat.mod_lt (y - 1) hN
      have hdm : N * j + (y - 1) % N = y - 1 := Nat.div_add_mod (y - 1) N
      have hrec : j * N + x = y := by
        dsimp [x]
        rw [Nat.mul_comm j N]
        omega
      refine Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨x, ?_, hrec⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rwa [hrec]
    calc
      S.card ≤ ((Finset.range q).biUnion (fun j => (B j).image (fun x => j * N + x))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ j ∈ Finset.range q, ((B j).image (fun x => j * N + x)).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range q, (B j).card := Finset.sum_le_sum (fun j _ => Finset.card_image_le)
      _ ≤ ∑ _j ∈ Finset.range q, r 4 N := Finset.sum_le_sum (fun j _ => hB_le j)
      _ = q * r 4 N := by simp

end OMA.Proof_Erdos142_R3_H2_R1_H2_R2_H1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R2.H1 :=
  ⟨OMA.Proof_Erdos142_R3_H2_R1_H2_R2_H1.r_le_self,
   OMA.Proof_Erdos142_R3_H2_R1_H2_R2_H1.r_mul_le⟩
