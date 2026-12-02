import OMAReductions.R_oeis_a033093_R1_H2_R1
import Mathlib

open OMA.S_oeis_a033093

/-- The binary repunit of length `l` has value `2 ^ l - 1`. -/
lemma ofDigits_two_replicate_one : ∀ l : ℕ, Nat.ofDigits 2 (List.replicate l 1) = 2 ^ l - 1
  | 0 => rfl
  | l + 1 => by
      rw [List.replicate_succ, Nat.ofDigits_cons, ofDigits_two_replicate_one l, pow_succ]
      have h : 1 ≤ 2 ^ l := Nat.one_le_two_pow
      omega

/-- A nonnegative integer with no zero binary digits is one less than a power of two. -/
lemma eq_two_pow_sub_one_of_no_zero_binary_digit {p : ℕ}
    (h0 : 0 ∉ Nat.digits 2 p) : p = 2 ^ (Nat.digits 2 p).length - 1 := by
  have hall : ∀ d ∈ Nat.digits 2 p, d = 1 := by
    intro d hd
    have hlt : d < 2 := Nat.digits_lt_base (by norm_num) hd
    have hd0 : d ≠ 0 := by
      intro hdz
      subst hdz
      exact h0 hd
    omega
  have hrep : Nat.digits 2 p = List.replicate (Nat.digits 2 p).length 1 :=
    List.eq_replicate_length.mpr hall
  calc
    p = Nat.ofDigits 2 (Nat.digits 2 p) := (Nat.ofDigits_digits 2 p).symm
    _ = Nat.ofDigits 2 (List.replicate (Nat.digits 2 p).length 1) := congrArg (Nat.ofDigits 2) hrep
    _ = 2 ^ (Nat.digits 2 p).length - 1 := ofDigits_two_replicate_one _

/-- If a positive integer is not one less than a power of two, its binary expansion contains
a zero digit. -/
lemma zero_mem_digits_two_of_not_mersenne {p : ℕ} (hm : ∀ k : ℕ, p ≠ 2 ^ k - 1) :
    0 ∈ Nat.digits 2 p := by
  by_contra h0
  exact hm (Nat.digits 2 p).length (eq_two_pow_sub_one_of_no_zero_binary_digit h0)

/-- Base `p` itself contributes the final zero in the two-digit expansion `10`. -/
lemma zero_digit_base_self {p : ℕ} (hp : p.Prime) :
    1 ≤ ((Nat.digits p p).filter (· = 0)).length := by
  have hp2 : 2 ≤ p := hp.two_le
  exact OMA.R_oeis_a033093_R1.zero_digit hp2 hp.pos (dvd_refl p)

theorem OMA.solution : OMA.R_oeis_a033093_R1_H2_R1.H1 := by
  intro p hp hm hp2 hp3 hp7
  have hbinzero : 0 ∈ Nat.digits 2 p := zero_mem_digits_two_of_not_mersenne hm
  have hbinmem : 0 ∈ (Nat.digits 2 p).filter (· = 0) :=
    List.mem_filter_of_mem hbinzero rfl
  have hbin : 1 ≤ ((Nat.digits 2 p).filter (· = 0)).length :=
    Nat.succ_le_of_lt (List.length_pos_of_mem hbinmem)
  have hbase : 1 ≤ ((Nat.digits p p).filter (· = 0)).length := zero_digit_base_self hp
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hsub : ({2, p} : Finset ℕ) ⊆ Finset.Icc 2 (p + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Icc]
    rcases hx with h2 | hp_eq
    · rw [h2]
      exact ⟨le_rfl, by omega⟩
    · rw [hp_eq]
      exact ⟨hp_ge2, Nat.le_succ p⟩
  have hle := Finset.sum_le_sum_of_subset
    (s := ({2, p} : Finset ℕ)) (t := Finset.Icc 2 (p + 1))
    (f := fun b => ((Nat.digits b p).filter (· = 0)).length) hsub
  have hne : (2 : ℕ) ≠ p := by omega
  rw [Finset.sum_pair hne] at hle
  unfold a
  omega
