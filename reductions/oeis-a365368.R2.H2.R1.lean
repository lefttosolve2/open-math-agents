import OMAReductions.R_oeis_a365368_R2

/-!
# A lower bound for the length of an initial non-repeating segment

An infinite signed expansion induces a strictly increasing integer orbit u.
Equality between two blocks of length k forces 3^k to divide the difference
of the two starting values. Combining this with the growth bound on u
shows that positions 0 through 2k have pairwise distinct length-k words
as soon as k ≥ 13n. The remaining obstruction concerns only such sequences.
-/

namespace OMA.R_oeis_a365368_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ s : ℕ → ℤ, (∀ j, s j = 1 ∨ s j = -1) →
    (∀ k : ℕ, (3:ℤ)^k ∣ 5^k * (n:ℤ) +
      ∑ j ∈ range k, (3:ℤ)^j * 5^(k-1-j) * s j) →
    ∀ a b k : ℕ, a < b → (∀ i < k, s (a+i) = s (b+i)) →
      (3:ℤ)^k * 3^b < 5^b * ((n:ℤ)+1)

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ s : ℕ → ℤ, (∀ j, s j = 1 ∨ s j = -1) →
    (∀ k : ℕ, 13*n ≤ k → ∀ a b : ℕ, a < b → b ≤ 2*k →
      ∃ i < k, s (a+i) ≠ s (b+i)) →
    ∃ k : ℕ, ¬ (3:ℤ)^k ∣ 5^k * (n:ℤ) +
      ∑ j ∈ range k, (3:ℤ)^j * 5^(k-1-j) * s j

private theorem grow (k : ℕ) : ((25:ℤ)+2*k)*25^k ≤ 25*27^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ,pow_succ]
    have h : 0 ≤ (k:ℤ)*25^k := by positivity
    linarith

private theorem bound (n k b : ℕ) (hk : 13*n ≤ k) (hb : b ≤ 2*k) :
    5^b * ((n:ℤ)+1) ≤ 3^k * 3^b := by
  have base : (25:ℤ)^k * (n+1) ≤ 27^k := by
    have t : 25*((n:ℤ)+1) ≤ 25+2*k := by omega
    have h := mul_le_mul_of_nonneg_right t (show (0:ℤ) ≤ 25^k by positivity)
    linarith [grow k]
  have h : (5:ℤ)^(2*k) * (n+1) ≤ 3^k * 3^(2*k) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact base
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hb
  rw [hd,pow_add,pow_add] at h
  have z : (3:ℤ)^d ≤ 5^d := by gcongr; norm_num
  apply le_of_mul_le_mul_right _ (show (0:ℤ) < 5^d by positivity)
  calc
    _ = (5:ℤ)^b * 5^d * (n+1) := by ring
    _ ≤ 3^k * (3^b * 3^d) := h
    _ ≤ 3^k * (3^b * 5^d) := by gcongr
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_oeis_a365368_R2.H2 := by
  intro repeatBound obstruction n hn s hs _
  by_contra! all
  apply (not_exists.mpr (fun k => not_not.mpr (all k))) (obstruction n hn s hs ?_)
  intro k hk a b hab hb
  by_contra! he
  exact (not_lt.mpr (bound n k b hk hb)) (repeatBound n hn s hs all a b k hab he)

end OMA.R_oeis_a365368_R2_H2_R1
