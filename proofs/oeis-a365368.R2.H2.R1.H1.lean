import OMAReductions.R_oeis_a365368_R2_H2_R1

/-!
Exact division by 3^k recovers u k. The recurrence then gives strict
growth, a real-size bound, and divisibility for a repeated sign block.
-/

namespace SignedOrbit

open Finset

private theorem step (n : ℕ) (s u : ℕ → ℤ)
    (hu : ∀ k : ℕ, 5^k * (n:ℤ) + (∑ j ∈ range k, (3:ℤ)^j * 5^(k-1-j) * s j)
      = 3^k * u k) (k : ℕ) : 3 * u (k+1) = 5 * u k + s k := by
  have eq : (∑ j ∈ range k, (3:ℤ)^j * 5^(k+1-1-j) * s j)
      = 5*(∑ j ∈ range k, (3:ℤ)^j * 5^(k-1-j) * s j) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    have := mem_range.mp hj
    rw [show k+1-1-j = k-1-j+1 by omega,pow_succ]
    ring
  have h := hu (k+1)
  rw [sum_range_succ,eq,show k+1-1-k=0 by omega,pow_zero,pow_succ,pow_succ] at h
  apply mul_left_cancel₀ (show (3:ℤ)^k ≠ 0 by positivity)
  linear_combination 5*(hu k) - h

private theorem diff (s u : ℕ → ℤ) (he : ∀ k, 3*u (k+1) = 5*u k + s k)
    (a b k : ℕ) (hw : ∀ i < k, s (a+i) = s (b+i)) :
    3^k * (u (b+k) - u (a+k)) = 5^k * (u b - u a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha := he (a+k)
    rw [hw k (by omega)] at ha
    have hi := ih (fun i h => hw i (by omega))
    rw [← Nat.add_assoc,← Nat.add_assoc,pow_succ,pow_succ]
    linear_combination 3^k * (he (b+k)) - 3^k * ha + 5*hi

end SignedOrbit

open SignedOrbit

theorem OMA.solution : OMA.R_oeis_a365368_R2_H2_R1.H1 := by
  intro n hn s hs hd a b k hab hw
  unfold Dvd.dvd at hd
  choose u hu using hd
  have h0 : u 0 = n := by simpa using (hu 0).symm
  have he := step n s u hu
  have pos (j : ℕ) : 0 < u j := by
    induction j with
    | zero => omega
    | succ j ih => have := he j; have := hs j; omega
  have mono : StrictMono u := by
    apply strictMono_nat_of_lt_succ
    intro j
    have := he j
    have := hs j
    have := pos j
    omega
  have bound (j : ℕ) : 3^j * (u j + 1) ≤ 5^j * ((n:ℤ)+1) := by
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      have h : 3*(u (j+1)+1) ≤ 5*(u j+1) := by
        have := he j; have := hs j; omega
      rw [pow_succ,pow_succ]
      linarith [mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ 3^j by positivity)]
  have cp : IsCoprime ((3:ℤ)^k) (5^k) :=
    (show IsCoprime (3:ℤ) 5 from ⟨2,-1,by decide⟩).pow
  have dvd : (3:ℤ)^k ∣ (u b - u a) :=
    cp.dvd_of_dvd_mul_left ⟨_,(diff s u he a b k hw).symm⟩
  have hdif := Int.le_of_dvd (sub_pos.mpr (mono hab)) dvd
  have small : (3:ℤ)^k < u b + 1 := by have := pos a; omega
  rw [mul_comm]
  exact (mul_lt_mul_of_pos_left small (show (0:ℤ) < 3^b by positivity)).trans_le (bound b)
