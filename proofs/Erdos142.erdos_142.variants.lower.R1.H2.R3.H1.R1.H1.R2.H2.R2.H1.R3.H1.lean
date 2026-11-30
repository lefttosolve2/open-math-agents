import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R3
import Mathlib

/-!
# Embedding a progression-free subset of {0, ..., N-1} into ZMod p for a prime p in (2N, 4N]

Step H1 of reduction R1.H2.R3.H1.R1.H1.R2.H2.R2.H1.R3 of Erdős 142 (reduction by @drdedge): for k
≥ 2, N ≥ 1 and A ⊆ range N with no k-term progression of positive step there is a prime p with 2N
< p ≤ 4N such that reduction mod p is injective on A and the image has no k-term progression of
nonzero step. Elementary, using Bertrand's postulate from Mathlib.

Proof. Bertrand's postulate (Nat.exists_prime_lt_and_le_two_mul) gives p. Reduction is injective
on A because N < p. If the image contained a + i d, i < k, with d ≠ 0, the representatives x_i in
[0, N) satisfy x_{i+2} + x_i ≡ 2 x_{i+1} with both sides below 2N < p, hence with equality; so the
x_i form an integer progression (lemma lin) whose step is nonzero because d ≠ 0, and read forwards
or backwards it is a progression of positive step in A.
-/

namespace OMAPrimeEmbed

/-- A sequence with vanishing second differences is an arithmetic progression. -/
theorem lin (k : ℕ) (x : ℕ → ℕ) (hstep : ∀ i, i + 2 < k → x (i + 2) + x i = 2 * x (i + 1)) :
    (x 0 < x 1 → ∀ i < k, x i = x 0 + i * (x 1 - x 0)) ∧
    (x 1 < x 0 → ∀ i < k, x i + i * (x 0 - x 1) = x 0) := by
  constructor
  · intro h
    have hall : ∀ n, n + 1 < k → x n = x 0 + n * (x 1 - x 0) ∧
        x (n + 1) = x 0 + (n + 1) * (x 1 - x 0) := by
      intro n
      induction n with
      | zero =>
        intro _
        refine ⟨by simp, ?_⟩
        simp only [zero_add, one_mul]
        omega
      | succ n ih =>
        intro hn
        obtain ⟨p1, p2⟩ := ih (by omega)
        refine ⟨p2, ?_⟩
        have hs : x (n + 1 + 1) + x n = 2 * x (n + 1) := hstep n hn
        have r1 : (n + 1) * (x 1 - x 0) = n * (x 1 - x 0) + (x 1 - x 0) := by ring
        have r2 : (n + 1 + 1) * (x 1 - x 0) = n * (x 1 - x 0) + (x 1 - x 0) + (x 1 - x 0) := by
          ring
        omega
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      exact (hall n hi).2
  · intro h
    have hall : ∀ n, n + 1 < k → x n + n * (x 0 - x 1) = x 0 ∧
        x (n + 1) + (n + 1) * (x 0 - x 1) = x 0 := by
      intro n
      induction n with
      | zero =>
        intro _
        refine ⟨by simp, ?_⟩
        simp only [zero_add, one_mul]
        omega
      | succ n ih =>
        intro hn
        obtain ⟨p1, p2⟩ := ih (by omega)
        refine ⟨p2, ?_⟩
        have hs : x (n + 1 + 1) + x n = 2 * x (n + 1) := hstep n hn
        have r1 : (n + 1) * (x 0 - x 1) = n * (x 0 - x 1) + (x 0 - x 1) := by ring
        have r2 : (n + 1 + 1) * (x 0 - x 1) = n * (x 0 - x 1) + (x 0 - x 1) + (x 0 - x 1) := by
          ring
        omega
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      exact (hall n hi).2

/-- For 2N < p, reduction mod p sends a subset of {0, ..., N-1} with no k-term progression of
positive step to a subset of ZMod p with no k-term progression of nonzero step. -/
theorem core (k N p : ℕ) [NeZero p] (hk : 2 ≤ k) (hp : 2 * N < p) (A : Finset ℕ)
    (hA : A ⊆ Finset.range N) (hno : ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ A) :
    ¬ ∃ a d : ZMod p, d ≠ 0 ∧
      ∀ i < k, a + (i : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p)) := by
  classical
  rintro ⟨a, d, hd, h⟩
  have hval : ∀ i : ℕ, i < k → (a + (i : ZMod p) * d).val ∈ A := by
    intro i hi
    obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp (h i hi)
    have hy' := Finset.mem_range.mp (hA hy)
    have hye' : (y : ZMod p) = a + (i : ZMod p) * d := hye
    have h1 : (a + (i : ZMod p) * d).val = y := by
      rw [← hye']
      exact ZMod.val_natCast_of_lt (by omega)
    rw [h1]
    exact hy
  have hcast : ∀ i : ℕ, (((a + (i : ZMod p) * d).val : ℕ) : ZMod p) = a + (i : ZMod p) * d :=
    fun i => ZMod.natCast_zmod_val _
  have hbd : ∀ i < k, (a + (i : ZMod p) * d).val < N :=
    fun i hi => Finset.mem_range.mp (hA (hval i hi))
  have hstep : ∀ i, i + 2 < k →
      (a + ((i + 2 : ℕ) : ZMod p) * d).val + (a + (i : ZMod p) * d).val
        = 2 * (a + ((i + 1 : ℕ) : ZMod p) * d).val := by
    intro i hi
    have h1 := hbd i (by omega)
    have h2 := hbd (i + 1) (by omega)
    have h3 := hbd (i + 2) hi
    have hc : (((a + ((i + 2 : ℕ) : ZMod p) * d).val + (a + (i : ZMod p) * d).val : ℕ) : ZMod p)
        = ((2 * (a + ((i + 1 : ℕ) : ZMod p) * d).val : ℕ) : ZMod p) := by
      rw [Nat.cast_add, Nat.cast_mul, hcast (i + 2), hcast i, hcast (i + 1)]
      push_cast
      ring
    have h4 := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hc
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h4
    exact h4
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ, ∀ i, x i = (a + (i : ZMod p) * d).val :=
    ⟨fun i => (a + (i : ZMod p) * d).val, fun i => rfl⟩
  have hxmem : ∀ i < k, x i ∈ A := fun i hi => by
    rw [hx]
    exact hval i hi
  have hxstep : ∀ i, i + 2 < k → x (i + 2) + x i = 2 * x (i + 1) := fun i hi => by
    rw [hx, hx, hx]
    exact hstep i hi
  obtain ⟨L1, L2⟩ := lin k x hxstep
  rcases lt_trichotomy (x 0) (x 1) with h0 | h0 | h0
  · apply hno (x 0) (x 1 - x 0) (by omega)
    intro i hi
    rw [← L1 h0 i hi]
    exact hxmem i hi
  · rw [hx, hx] at h0
    have h1 := ZMod.val_injective p h0
    simp at h1
    exact hd h1
  · apply hno (x (k - 1)) (x 0 - x 1) (by omega)
    intro i hi
    have e1 := L2 h0 (k - 1) (by omega)
    have e2 := L2 h0 (k - 1 - i) (by omega)
    have e3 : (k - 1) * (x 0 - x 1) = (k - 1 - i) * (x 0 - x 1) + i * (x 0 - x 1) := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have e4 : x (k - 1) + i * (x 0 - x 1) = x (k - 1 - i) := by omega
    rw [e4]
    exact hxmem (k - 1 - i) (by omega)

/-- Bertrand's postulate gives a prime p in (2N, 4N], and reduction mod p is injective on
{0, ..., N-1} and keeps progression-freeness. -/
theorem primeEmbed (k N : ℕ) (A : Finset ℕ) (hk : 2 ≤ k) (hN : 1 ≤ N)
    (hA : A ⊆ Finset.range N)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) :
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      (A.image (fun x : ℕ => (x : ZMod p))).card = A.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : Fin k,
        a + (i.val : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p)) := by
  classical
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, h1, by omega, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := Finset.mem_range.mp (hA (Finset.mem_coe.mp hx))
    have hy' := Finset.mem_range.mp (hA (Finset.mem_coe.mp hy))
    have h := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  · rintro ⟨a, d, hd, h⟩
    exact core k N p hk h1 A hA
      (fun a' d' hd' hall => hno ⟨a', d', hd', fun i => hall i.val i.isLt⟩)
      ⟨a, d, hd, fun i hi => h ⟨i, hi⟩⟩

end OMAPrimeEmbed

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R3.H1 := by
  intro k N A hk hN hA hno
  exact OMAPrimeEmbed.primeEmbed k N A hk hN hA hno
