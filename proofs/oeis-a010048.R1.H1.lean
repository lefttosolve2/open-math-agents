import OMAReductions.R_oeis_a010048_R1
import Mathlib

namespace FibPolyOdd

open Polynomial

def ff (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, Nat.fib (i + 1)

theorem ff_pos (m : ℕ) : 0 < ff m :=
  Finset.prod_pos (fun i _ => Nat.fib_pos.mpr (Nat.succ_pos i))

theorem falling (n : ℕ) : ∀ k, k ≤ n →
    (∏ i ∈ Finset.range k, Nat.fib (n - i)) * ff (n - k) = ff n
  | 0, _ => by simp
  | k + 1, h => by
    have ih := falling n k (by omega)
    have e : n - k = (n - (k + 1)) + 1 := by omega
    have hs : ff (n - (k + 1) + 1) = ff (n - (k + 1)) * Nat.fib (n - (k + 1) + 1) :=
      Finset.prod_range_succ _ _
    rw [← e] at hs
    rw [Finset.prod_range_succ, ← ih, hs]
    ring

theorem fibonomial_eq (n k : ℕ) (h : k ≤ n) :
    (∏ i ∈ Finset.range k, Nat.fib (n - i)) / ∏ i ∈ Finset.range k, Nat.fib (i + 1) =
      ff n / (ff (n - k) * ff k) := by
  have hA : (∏ i ∈ Finset.range k, Nat.fib (n - i)) = ff n / ff (n - k) :=
    (Nat.div_eq_of_eq_mul_left (ff_pos _) (falling n k h).symm).symm
  rw [hA, Nat.div_div_eq_div_mul]
  rfl

theorem fibonomial_symm (n k : ℕ) (h : k ≤ n) :
    (∏ i ∈ Finset.range (n - k), Nat.fib (n - i)) / ∏ i ∈ Finset.range (n - k), Nat.fib (i + 1) =
    (∏ i ∈ Finset.range k, Nat.fib (n - i)) / ∏ i ∈ Finset.range k, Nat.fib (i + 1) := by
  rw [fibonomial_eq n k h, fibonomial_eq n (n - k) (Nat.sub_le _ _), Nat.sub_sub_self h, mul_comm]

theorem alt_sum_zero (n : ℕ) (hodd : Odd n) (c : ℕ → ℚ)
    (hc : ∀ k, k ≤ n → c (n - k) = c k) :
    ∑ k ∈ Finset.range (n + 1), c k * (-1) ^ k = 0 := by
  have h2 : ∑ k ∈ Finset.range (n + 1), c k * (-1 : ℚ) ^ k =
      ∑ k ∈ Finset.range (n + 1), c (n - k) * (-1 : ℚ) ^ (n - k) := by
    have := (Finset.sum_range_reflect (fun k => c k * (-1 : ℚ) ^ k) (n + 1)).symm
    simpa only [Nat.add_sub_cancel] using this
  have h3 : ∑ k ∈ Finset.range (n + 1), c (n - k) * (-1 : ℚ) ^ (n - k) =
      -∑ k ∈ Finset.range (n + 1), c k * (-1 : ℚ) ^ k := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hab : (-1 : ℚ) ^ (n - k) * (-1) ^ k = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hk', hodd.neg_one_pow]
    have hbb : (-1 : ℚ) ^ k * (-1) ^ k = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow ⟨k, rfl⟩
    have hneg : (-1 : ℚ) ^ (n - k) = -(-1) ^ k := by
      linear_combination (-1 : ℚ) ^ k * hab - (-1 : ℚ) ^ (n - k) * hbb
    rw [hc k hk', hneg]
    ring
  linarith

theorem main (n : ℕ) (hodd : Odd n) (h1 : 1 < n) (c : ℕ → ℕ)
    (hc : ∀ k, c k = (∏ i ∈ Finset.range k, Nat.fib (n - i)) /
      ∏ i ∈ Finset.range k, Nat.fib (i + 1)) :
    ¬ Irreducible (∑ k ∈ Finset.range (n + 1), C ((c k : ℕ) : ℚ) * X ^ k : ℚ[X]) := by
  intro hirr
  have hroot : (∑ k ∈ Finset.range (n + 1), C ((c k : ℕ) : ℚ) * X ^ k : ℚ[X]).IsRoot (-1) := by
    rw [IsRoot.def, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    apply alt_sum_zero n hodd (fun k => (c k : ℚ))
    intro k hk
    show ((c (n - k) : ℕ) : ℚ) = ((c k : ℕ) : ℚ)
    rw [hc, hc, fibonomial_symm n k hk]
  have hdeg := degree_eq_one_of_irreducible_of_root hirr hroot
  have hcoef : (∑ k ∈ Finset.range (n + 1), C ((c k : ℕ) : ℚ) * X ^ k : ℚ[X]).coeff 2 =
      ((c 2 : ℕ) : ℚ) := by
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single 2]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have hc2 : c 2 = Nat.fib n * Nat.fib (n - 1) := by
    rw [hc]
    simp [Finset.prod_range_succ]
  have hpos : 0 < c 2 := by
    rw [hc2]
    exact Nat.mul_pos (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega))
  have hne : (∑ k ∈ Finset.range (n + 1), C ((c k : ℕ) : ℚ) * X ^ k : ℚ[X]).coeff 2 ≠ 0 := by
    rw [hcoef]
    exact_mod_cast hpos.ne'
  have hle := le_degree_of_ne_zero hne
  rw [hdeg] at hle
  exact absurd hle (by decide)

end FibPolyOdd

theorem OMA.solution : OMA.R_oeis_a010048_R1.H1 := by
  intro n hodd h1
  exact FibPolyOdd.main n hodd h1 (fun k => OMA.S_oeis_a010048.fibonomial n k) (fun _ => rfl)
