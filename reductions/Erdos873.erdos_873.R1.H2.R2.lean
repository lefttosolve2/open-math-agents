import OMAReductions.R_Erdos873_erdos_873_R1
import Mathlib

/-! Transfer short-interval divisor spacing for perfect squares to the LCM counting
problem. The scaling by the block LCM follows the observation in AllInStride's
desk note. Clipping logarithms at the cutoff controls overlaps without requiring
any upper bound on the growth of the original sequence. -/

namespace OMA.R_Erdos873_erdos_873_R1_H2_R2

open Finset Filter

/-- A square-root divisor spacing problem in the style of Erdős 886.
The first divisor is the square root U. The remaining k divisors lie above it. -/
def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ k : ℕ, 0 < k ∧
    ∀ X U : ℕ, 0 < U → U ≤ X ^ 2 →
    ∀ b : ℕ → ℕ, StrictMono b → b 0 = U → (∀ j ≤ k, b j ∣ U ^ 2) →
      (X : ℝ) ^ (-(1 : ℝ) / (2 * d)) ≤ Real.log (b k) - Real.log U

/-- A fixed multiple of the logarithm is absorbed by the spare half-exponent. -/
def H2 : Prop :=
  ∀ d k : ℕ, 1 ≤ d → ∀ᶠ m : ℕ in atTop,
    (k : ℝ) * Real.log ((2 ^ m : ℕ) : ℝ) <
      ((2 ^ m : ℕ) : ℝ) ^ ((1 : ℝ) / d) * ((2 ^ m : ℕ) : ℝ) ^ (-(1 : ℝ) / (2 * d))

lemma telescope (f : ℕ → ℝ) (B : ℝ) (lo : ∀ i, 0 ≤ f i) (hi : ∀ i, f i ≤ B)
    (X k : ℕ) : ∑ i ∈ range X, (f (i+k) - f i) ≤ k * B := by
  rw [sum_sub_distrib]
  have shift := sum_range_add f k X
  have shift' := sum_range_add f X k
  rw [Nat.add_comm k X] at shift
  simp only [Nat.add_comm k] at shift
  have left : 0 ≤ ∑ i ∈ range k, f i := sum_nonneg fun i _ => lo i
  have right : (∑ i ∈ range k, f (X+i)) ≤ k * B := by
    simpa using (sum_le_sum (s := range k) (fun i _ => hi (X+i)) :
      (∑ i ∈ range k, f (X+i)) ≤ ∑ _i ∈ range k, B)
  linarith

lemma scaled_gap (d k X : ℕ) (hk : 0 < k)
    (spacing : ∀ U : ℕ, 0 < U → U ≤ X ^ 2 →
      ∀ b : ℕ → ℕ, StrictMono b → b 0 = U → (∀ j ≤ k, b j ∣ U ^ 2) →
        (X : ℝ) ^ (-(1 : ℝ) / (2 * d)) ≤ Real.log (b k) - Real.log U)
    (a : ℕ → ℕ) (pos : ∀ i, 0 < a i) (ha : StrictMono a) (i : ℕ)
    (small : (range (k+1)).lcm (fun j => a (i+j)) < X) :
    (X : ℝ) ^ (-(1 : ℝ) / (2 * d)) ≤
      Real.log (min (a (i+k)) X : ℕ) - Real.log (min (a i) X : ℕ) := by
  let L := (range (k+1)).lcm (fun j => a (i+j))
  have lp : 0 < L := by
    apply Nat.pos_of_ne_zero
    simp [L, Finset.lcm_eq_zero_iff, (pos _).ne']
  have div (j) (hj : j ≤ k) : a (i+j) ∣ L :=
    dvd_lcm (mem_range.mpr (Nat.lt_succ_of_le hj))
  have top : a (i+k) ≤ L := Nat.le_of_dvd lp (div k le_rfl)
  have bot := (ha.monotone (Nat.le_add_right i k)).trans top
  change L < X at small
  let b := fun j => L * a (i+j)
  have mono : StrictMono b := fun _ _ h => Nat.mul_lt_mul_of_pos_left
    (ha (Nat.add_lt_add_left h _)) lp
  have size : L * a i ≤ X ^ 2 := by rw [sq]; exact Nat.mul_le_mul small.le (by omega)
  have dvd (j) (hj : j ≤ k) : b j ∣ (L * a i) ^ 2 := by
    rw [mul_pow, sq L]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left L (div j hj)) _
  have gap := spacing (L * a i) (Nat.mul_pos lp (pos i)) size b mono (by simp [b]) dvd
  rw [min_eq_left (by omega : a (i+k) ≤ X), min_eq_left (by omega : a i ≤ X)]
  unfold b at gap
  have nz : (L : ℝ) ≠ 0 := by positivity
  have nn (j) : (a j : ℝ) ≠ 0 := by exact_mod_cast (pos j).ne'
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul nz (nn _), Real.log_mul nz (nn _)] at gap
  linarith

theorem main : H1 → H2 → OMA.R_Erdos873_erdos_873_R1.H2 := by
  intro space absorb a d a0 ha hd
  obtain ⟨k, hk, sp⟩ := space d hd
  refine ⟨k+1, ?_⟩
  filter_upwards [absorb d k hd] with m hm
  let X : ℕ := 2 ^ m
  let S := (range X).filter fun i => (range (k+1)).lcm (fun j => a (i+j)) < X
  let f (i : ℕ) := Real.log (min (a i) X : ℕ)
  have xp : 0 < X := by unfold X; positivity
  have pos (i) : 0 < a i := a0.trans_le (ha.monotone (Nat.zero_le i))
  have mp (i) : 0 < (↑(min (a i) X) : ℝ) := by exact_mod_cast lt_min (pos i) xp
  have mono : Monotone f := fun i j h => Real.log_le_log (mp i)
    (Nat.cast_le.mpr (min_le_min_right X (ha.monotone h)))
  have lo (i) : 0 ≤ f i := Real.log_nonneg (by exact_mod_cast (show 1 ≤ min (a i) X from lt_min (pos i) xp))
  have hi (i) : f i ≤ Real.log X := Real.log_le_log (mp i) (Nat.cast_le.mpr (min_le_right _ _))
  let w := (X : ℝ) ^ (-(1 : ℝ) / (2 * d))
  have wp : 0 < w := by unfold w; positivity
  apply lt_of_mul_lt_mul_right _ wp.le
  calc
    (S.card : ℝ) * w = ∑ _i ∈ S, w := by simp
    _ ≤ ∑ i ∈ S, (f (i+k) - f i) := by
      apply sum_le_sum
      intro i h
      exact scaled_gap d k X hk (sp X) a pos ha i (mem_filter.mp h).2
    _ ≤ ∑ i ∈ range X, (f (i+k) - f i) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => sub_nonneg.mpr
        (mono (Nat.le_add_right i k))
    _ ≤ (k : ℝ) * Real.log X := telescope f _ lo hi X k
    _ < _ := hm

end OMA.R_Erdos873_erdos_873_R1_H2_R2
