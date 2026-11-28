import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3
import Mathlib

/-!
# Square-Root Doubly-Exponential Sub-Interval Covering Reduction (`4^(2^m)` to `2^(2^m)`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3.H1` into:

1. `H1` (interval covering submultiplicativity): `4 ≤ k → N ≤ q * M → r k N ≤ q * r k M`.
2. `H2` (base-2 doubly-exponential bound): for each `k ≥ 4`, eventually
   `2 ^ m * r k (2 ^ (2 ^ m)) * (m + 1) ^ 2 ≤ 2 ^ (2 ^ m)`.

Since `4 ^ (2 ^ m) = 2 ^ (2 ^ m) * 2 ^ (2 ^ m)`, partitioning `[1, 4 ^ (2 ^ m)]` into `2 ^ (2 ^ m)`
sub-intervals of length `2 ^ (2 ^ m)` scales the extremal bound linearly and forces `r k (4^(2^m)) < S.card`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R2

open Erdos142 Filter

/-- Interval covering submultiplicativity of `r k` for `k ≥ 4`. -/
def H1 : Prop :=
  ∀ k q M N : ℕ, 4 ≤ k → N ≤ q * M → r k N ≤ q * r k M

/-- Doubly-exponential condensed extremal bound along base-2 scales `2 ^ (2 ^ m)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ᶠ m : ℕ in atTop,
    2 ^ m * r k (2 ^ (2 ^ m)) * (m + 1) ^ 2 ≤ 2 ^ (2 ^ m)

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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3.H1 := by
  intro h1 h2 k hk
  filter_upwards [h2 k hk] with m hm S hS hgt
  let M : ℕ := 2 ^ (2 ^ m)
  let N : ℕ := 4 ^ (2 ^ m)
  have hNeq : N = M * M := by
    dsimp [N, M]
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hr_sub : r k N ≤ M * r k M := h1 k M M N hk hNeq.le
  have hr_prod : 2 ^ m * r k N * (m + 1) ^ 2 ≤ N := by
    calc
      2 ^ m * r k N * (m + 1) ^ 2
        ≤ 2 ^ m * (M * r k M) * (m + 1) ^ 2 :=
          Nat.mul_le_mul_right ((m + 1) ^ 2) (Nat.mul_le_mul_left (2 ^ m) hr_sub)
      _ = M * (2 ^ m * r k M * (m + 1) ^ 2) := by ring
      _ ≤ M * M := Nat.mul_le_mul_left M hm
      _ = N := hNeq.symm
  by_contra hno
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    exact hno ⟨a, d, hd, fun i hi => Finset.mem_coe.mp (hmem i hi)⟩
  have hScard : S.card ≤ r k N := card_le_r hS hfree
  have hS_prod : 2 ^ m * S.card * (m + 1) ^ 2 ≤ N :=
    (Nat.mul_le_mul_right ((m + 1) ^ 2) (Nat.mul_le_mul_left (2 ^ m) hScard)).trans hr_prod
  exact (not_le_of_gt hgt) hS_prod

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R2
