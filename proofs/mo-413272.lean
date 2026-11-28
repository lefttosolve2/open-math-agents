import OMAStatements.S_mo_413272
import Mathlib

-- Problem: mo-413272, the convexity (Jensen) inequality for π*(n) = ∑_{k ≤ n} π(k) π(n - k).
-- Credit: @ivillar
--
-- Write χ for the indicator of the primes, so π(k) = ∑_{a ≤ k} χ(a). Expanding and counting the
-- k with a ≤ k ≤ m - b gives π*(m) = ∑_{a, b ≤ N} χ(a) χ(b) (m + 1 - a - b) (truncated
-- subtraction) for every N ≥ m. Each map m ↦ (m + 1 - s) truncated at 0 satisfies
-- n (μ + 1 - s) ≤ ∑_i (x_i + 1 - s) when ∑_i x_i = n μ, and the inequality follows term by term.

namespace MO413272

open Finset OMA.S_mo_413272

/-- Indicator of the primes. -/
def chi (a : ℕ) : ℕ := if a.Prime then 1 else 0

lemma pc_eq (k N : ℕ) (h : k ≤ N) :
    Nat.primeCounting k = ∑ a ∈ range (N + 1), if a ≤ k then chi a else 0 := by
  rw [← Finset.sum_filter]
  have hf : (range (N + 1)).filter (fun a => a ≤ k) = range (k + 1) := by
    ext a; simp only [mem_filter, mem_range]; omega
  rw [hf, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
    Finset.card_filter]
  rfl

lemma inner (m a b : ℕ) (c : ℕ) :
    ∑ k ∈ range (m + 1), (if a ≤ k then c else 0) * (if b ≤ m - k then 1 else 0) =
      c * (m + 1 - a - b) := by
  have h1 : ∀ k ∈ range (m + 1), (if a ≤ k then c else 0) * (if b ≤ m - k then 1 else 0) =
      if (a ≤ k ∧ b ≤ m - k) then c else 0 := by
    intro k _
    by_cases ha : a ≤ k <;> by_cases hb : b ≤ m - k <;> simp [ha, hb]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hf : (range (m + 1)).filter (fun k => a ≤ k ∧ b ≤ m - k) = Ico a (m + 1 - b) := by
    ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [hf, Nat.card_Ico, mul_comm]
  congr 1
  omega

lemma piStar_eq (m N : ℕ) (hm : m ≤ N) :
    piStar m = ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), chi a * chi b * (m + 1 - a - b) := by
  unfold piStar
  have step1 : ∀ k ∈ range (m + 1), Nat.primeCounting k * Nat.primeCounting (m - k) =
      ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1),
        (if a ≤ k then chi a else 0) * (if b ≤ m - k then chi b else 0) := by
    intro k hk
    rw [mem_range] at hk
    rw [pc_eq k N (by omega), pc_eq (m - k) N (by omega), Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have h2 : ∀ k ∈ range (m + 1), (if a ≤ k then chi a else 0) * (if b ≤ m - k then chi b else 0)
      = chi b * ((if a ≤ k then chi a else 0) * (if b ≤ m - k then 1 else 0)) := by
    intro k _
    by_cases hb : b ≤ m - k <;> simp [hb, mul_comm]
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, inner]
  ring

lemma key (n μ s : ℕ) (x : Fin n → ℕ) (hsum : ∑ i, x i = n * μ) :
    n * (μ + 1 - s) ≤ ∑ i, (x i + 1 - s) := by
  rcases le_or_gt s (μ + 1) with h | h
  · have h1 : ∀ i ∈ (univ : Finset (Fin n)), ((x i : ℤ) + 1 - s) ≤ ((x i + 1 - s : ℕ) : ℤ) := by
      intro i _; omega
    have h2 := Finset.sum_le_sum h1
    have h3 : ∑ i, ((x i : ℤ) + 1 - s) = (n : ℤ) * μ + n - n * s := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : ∑ i, (x i : ℤ) = ((∑ i, x i : ℕ) : ℤ) := by push_cast; rfl
      rw [this, hsum]
      push_cast
      ring
    have h4 : ((n * (μ + 1 - s) : ℕ) : ℤ) = n * μ + n - n * s := by
      rw [Nat.cast_mul, Nat.cast_sub h]
      push_cast
      ring
    have h5 : ((∑ i, (x i + 1 - s) : ℕ) : ℤ) = ∑ i, ((x i + 1 - s : ℕ) : ℤ) := by
      push_cast; rfl
    have : ((n * (μ + 1 - s) : ℕ) : ℤ) ≤ ((∑ i, (x i + 1 - s) : ℕ) : ℤ) := by
      rw [h4, h5]; linarith
    exact_mod_cast this
  · have : μ + 1 - s = 0 := by omega
    rw [this, mul_zero]
    exact Nat.zero_le _

end MO413272

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_413272.main := by
  intro n x μ _ hsum
  set N := μ + ∑ i, x i with hN
  have hxN : ∀ i, x i ≤ N := by
    intro i
    have := Finset.single_le_sum (f := x) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  rw [MO413272.piStar_eq μ N (by omega)]
  have hR : ∑ i, OMA.S_mo_413272.piStar (x i) =
      ∑ i, ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1),
        MO413272.chi a * MO413272.chi b * (x i + 1 - a - b) :=
    Finset.sum_congr rfl (fun i _ => MO413272.piStar_eq (x i) N (hxN i))
  have hR2 : (∑ i, ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1),
        MO413272.chi a * MO413272.chi b * (x i + 1 - a - b)) =
      ∑ a ∈ range (N + 1), ∑ i, ∑ b ∈ range (N + 1),
        MO413272.chi a * MO413272.chi b * (x i + 1 - a - b) := Finset.sum_comm
  have hR3 : ∀ a, (∑ i, ∑ b ∈ range (N + 1),
        MO413272.chi a * MO413272.chi b * (x i + 1 - a - b)) =
      ∑ b ∈ range (N + 1), ∑ i, MO413272.chi a * MO413272.chi b * (x i + 1 - a - b) :=
    fun a => Finset.sum_comm
  rw [hR, Finset.mul_sum, hR2]
  apply Finset.sum_le_sum
  intro a _
  rw [hR3 a, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [← Finset.mul_sum]
  have hk := MO413272.key n μ (a + b) x hsum
  have e1 : μ + 1 - a - b = μ + 1 - (a + b) := by omega
  have e2 : ∀ i, x i + 1 - a - b = x i + 1 - (a + b) := fun i => by omega
  simp only [e1, e2]
  calc n * (MO413272.chi a * MO413272.chi b * (μ + 1 - (a + b)))
      = MO413272.chi a * MO413272.chi b * (n * (μ + 1 - (a + b))) := by ring
    _ ≤ MO413272.chi a * MO413272.chi b * ∑ i, (x i + 1 - (a + b)) :=
        Nat.mul_le_mul_left _ hk
