import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R4.H2.R2.H2.R1.H1: a set of integers in [1, N]
-- with no k-term arithmetic progression still has none after reduction modulo p, when p > 2 N.

/-!
# Embedding a progression-free subset of [1, N] into ZMod p

Take E to be the image of S under the cast to ZMod p. The cast is injective on [1, N] because
N < p, so E has as many elements as S. If E held a progression a, a + d, ..., a + (k - 1) d with
d nonzero, pick x i in S with residue a + i d. Consecutive differences x (i + 1) - x i are all
congruent to d modulo p and lie strictly between -N and N, so any two of them differ by a multiple
of p of absolute value below 2 N < p: they are equal integers. Hence x i = x 0 + i e with
e = x 1 - x 0, and e is not zero because d is not. If e > 0 this is a progression in S; if e < 0,
read it backwards from x (k - 1) with difference -e.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2_H2_R1.H1 := by
  intro k N p hk hp S hS hfree
  have hbd : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.1 (hS hx)
  refine ⟨S.image (fun x : ℕ => (x : ZMod p)), ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := hbd x hx
    have hy' := hbd y hy
    have h1 : (x : ZMod p) = (y : ZMod p) := hxy
    rw [ZMod.natCast_eq_natCast_iff] at h1
    have h2 : x % p = y % p := h1
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  · rintro ⟨a, d, hd, hmem⟩
    have hex : ∀ i : ℕ, ∃ x : ℕ, i < k → (x ∈ S ∧ (x : ZMod p) = a + (i : ZMod p) * d) := by
      intro i
      by_cases hi : i < k
      · obtain ⟨x, hxS, hx⟩ := Finset.mem_image.1 (hmem i hi)
        exact ⟨x, fun _ => ⟨hxS, hx⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose x hx using hex
    have hdiff : ∀ i, i + 1 < k → (((x (i + 1) : ℤ) - (x i : ℤ) : ℤ) : ZMod p) = d := by
      intro i hi
      have h1 := (hx (i + 1) hi).2
      have h2 := (hx i (by omega)).2
      push_cast
      rw [h1, h2]
      push_cast
      ring
    have hstep : ∀ i, i + 1 < k → (x (i + 1) : ℤ) - (x i : ℤ) = (x 1 : ℤ) - (x 0 : ℤ) := by
      intro i hi
      have h1 := hdiff i hi
      have h0 := hdiff 0 (by omega)
      have hz : ((((x (i + 1) : ℤ) - (x i : ℤ)) - ((x (0 + 1) : ℤ) - (x 0 : ℤ)) : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_sub, h1, h0, sub_self]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
      have b1 := hbd _ (hx (i + 1) hi).1
      have b2 := hbd _ (hx i (by omega)).1
      have b3 := hbd _ (hx 1 (by omega)).1
      have b4 := hbd _ (hx 0 (by omega)).1
      have habs : |((x (i + 1) : ℤ) - (x i : ℤ)) - ((x (0 + 1) : ℤ) - (x 0 : ℤ))| < (p : ℤ) := by
        rw [abs_lt]
        simp only [zero_add]
        constructor <;> omega
      have := Int.eq_zero_of_abs_lt_dvd hz habs
      simp only [zero_add] at this
      omega
    have hlin : ∀ i, i < k → (x i : ℤ) = (x 0 : ℤ) + (i : ℤ) * ((x 1 : ℤ) - (x 0 : ℤ)) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h1 := hstep i hi
        have h2 := ih (by omega)
        push_cast
        linarith
    have hne : (x 1 : ℤ) - (x 0 : ℤ) ≠ 0 := by
      intro h0
      apply hd
      have := hdiff 0 (by omega)
      simp only [zero_add] at this
      rw [h0] at this
      simpa using this.symm
    apply hfree
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · refine ⟨x (k - 1), ((x 0 : ℤ) - (x 1 : ℤ)).toNat, by omega, ?_⟩
      intro i hi
      have hcast : ((k - 1 - i : ℕ) : ℤ) = (k : ℤ) - 1 - (i : ℤ) := by omega
      have hcast2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have e1 := hlin (k - 1 - i) (by omega)
      have e2 := hlin (k - 1) (by omega)
      rw [hcast] at e1
      rw [hcast2] at e2
      have ht : (((x 0 : ℤ) - (x 1 : ℤ)).toNat : ℤ) = (x 0 : ℤ) - (x 1 : ℤ) :=
        Int.toNat_of_nonneg (by omega)
      have : x (k - 1) + i * ((x 0 : ℤ) - (x 1 : ℤ)).toNat = x (k - 1 - i) := by
        zify
        rw [ht, e1, e2]
        ring
      rw [this]
      exact (hx _ (by omega)).1
    · refine ⟨x 0, ((x 1 : ℤ) - (x 0 : ℤ)).toNat, by omega, ?_⟩
      intro i hi
      have e1 := hlin i hi
      have ht : (((x 1 : ℤ) - (x 0 : ℤ)).toNat : ℤ) = (x 1 : ℤ) - (x 0 : ℤ) :=
        Int.toNat_of_nonneg (by omega)
      have : x 0 + i * ((x 1 : ℤ) - (x 0 : ℤ)).toNat = x i := by
        zify
        rw [ht, e1]
      rw [this]
      exact (hx _ hi).1

