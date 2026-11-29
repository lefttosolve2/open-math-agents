import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R3
import Mathlib

/-!
# The block bound for sets without `k`-term progressions (step `H1`)

A subset `S` of `[1, N]` without a `k`-term progression, `k ≥ 2`, has `k |S| ≤ (k - 1) (N + k - 1)`.

Proof. `j ↦ (j - 1) / k` maps `S` into `range ((N + k - 1) / k)`. A fibre lies in a block of `k` consecutive
integers, and it is not the whole block, because the block is a `k`-term progression. So every fibre has at most
`k - 1` points.

The lemma `apFree_iff` is taken from the merged proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R3.H1` (credit: DPS0340).
-/

namespace E142BlocksK

-- From the merged proof `proofs/Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R3.H1.lean`, written by DPS0340.
lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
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

theorem h1_main : ∀ (k N : ℕ) (S : Finset ℕ), 2 ≤ k → S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree k → k * S.card ≤ (k - 1) * (N + k - 1) := by
  intro k N S hk hS hfree
  have hS0 := (apFree_iff (by omega)).mp hfree
  have hfiber : ∀ t ∈ S.image (fun j => (j - 1) / k),
      (S.filter (fun j => (j - 1) / k = t)).card ≤ k - 1 := by
    intro t _
    by_contra hcon
    have hge : k ≤ (S.filter (fun j => (j - 1) / k = t)).card := by omega
    have hsub : S.filter (fun j => (j - 1) / k = t) ⊆ Finset.Icc (t * k + 1) (t * k + k) := by
      intro j hj
      obtain ⟨hjS, hjt⟩ := Finset.mem_filter.mp hj
      have hj1 := (Finset.mem_Icc.mp (hS hjS)).1
      have h1 : (j - 1) / k * k ≤ j - 1 := Nat.div_mul_le_self _ _
      have h2 : j - 1 < (j - 1) / k * k + k := Nat.lt_div_mul_add (by omega)
      rw [hjt] at h1 h2
      rw [Finset.mem_Icc]
      omega
    have hIcc : (Finset.Icc (t * k + 1) (t * k + k)).card = k := by
      rw [Nat.card_Icc]
      omega
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hIcc]; exact hge)
    apply hS0
    refine ⟨t * k + 1, 1, one_pos, fun i hi => ?_⟩
    have hin : t * k + 1 + i * 1 ∈ Finset.Icc (t * k + 1) (t * k + k) := by
      rw [Finset.mem_Icc]
      omega
    rw [← heq] at hin
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp hin).1
  have hT : (S.image (fun j => (j - 1) / k)).card ≤ (N + k - 1) / k := by
    have hsub : S.image (fun j => (j - 1) / k) ⊆ Finset.range ((N + k - 1) / k) := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      have hj1 := Finset.mem_Icc.mp (hS hj)
      rw [Finset.mem_range]
      have e : N + k - 1 = (N - 1) + k := by omega
      rw [e, Nat.add_div_right _ (by omega : 0 < k)]
      have h3 : (j - 1) / k ≤ (N - 1) / k := Nat.div_le_div_right (by omega)
      omega
    have h := Finset.card_le_card hsub
    rwa [Finset.card_range] at h
  have h1 := Finset.card_le_mul_card_image S (k - 1) hfiber
  have h2 : k * ((N + k - 1) / k) ≤ N + k - 1 := Nat.mul_div_le _ _
  calc k * S.card ≤ k * ((k - 1) * ((N + k - 1) / k)) :=
        Nat.mul_le_mul_left k (h1.trans (Nat.mul_le_mul_left _ hT))
    _ = (k - 1) * (k * ((N + k - 1) / k)) := by ring
    _ ≤ (k - 1) * (N + k - 1) := Nat.mul_le_mul_left _ h2

end E142BlocksK

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R3.H1 :=
  E142BlocksK.h1_main
