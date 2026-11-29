import OMAStatements.S_oeis_a075362
import Mathlib

/-!
OEIS A075362 / A023855: the antidiagonal sums of the triangle n * k.

The antidiagonal sum for m = n + 1 is the sum of (m - k) k over 0 ≤ k ≤ m / 2. For s ≤ m,
  6 * sum_{k ≤ s} (m - k) k + s (s + 1) (2 s + 1) = 3 m s (s + 1)
by induction on s. Taking s = m / 2 and separating the parities of n gives the two closed forms.
-/

namespace OMA.A075362

open OMA.S_oeis_a075362

lemma sum_formula (m : ℕ) : ∀ s : ℕ, s ≤ m →
    6 * (∑ k ∈ Finset.range (s + 1), (m - k) * k) + s * (s + 1) * (2 * s + 1) =
      3 * m * s * (s + 1) := by
  intro s
  induction s with
  | zero =>
    intro _
    simp
  | succ s ih =>
    intro hs
    rw [Finset.sum_range_succ]
    have h := ih (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, m = s + 1 + d := ⟨m - (s + 1), by omega⟩
    have e : s + 1 + d - (s + 1) = d := by omega
    rw [e]
    linear_combination h

lemma antidiag_eq (m : ℕ) (hm : 2 ≤ m) :
    antidiag m = ∑ k ∈ Finset.range (m / 2 + 1), (m - k) * k := by
  unfold antidiag tri
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

end OMA.A075362

open OMA.S_oeis_a075362 OMA.A075362 in
theorem OMA.solution : type_of% @OMA.S_oeis_a075362.main := by
  intro n hn
  rw [antidiag_eq (n + 1) (by omega)]
  have hf := sum_formula (n + 1) ((n + 1) / 2) (by omega)
  unfold a023855
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · have e : (2 * t + 1) / 2 = t := by omega
    rw [e] at hf ⊢
    rw [if_neg (by omega)]
    have h12 : 12 * (∑ k ∈ Finset.range (t + 1), (2 * t + 1 - k) * k) =
        2 * t * (2 * t + 1) * (2 * t + 2) := by
      linear_combination 2 * hf
    rw [← h12]
    exact (Nat.mul_div_cancel_left _ (by norm_num)).symm
  · have e : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    rw [e] at hf ⊢
    rw [if_pos (by omega)]
    have h24 : 24 * (∑ k ∈ Finset.range (t + 1 + 1), (2 * t + 1 + 1 - k) * k) =
        (2 * t + 1 + 1) * (2 * t + 1 + 3) * (2 * (2 * t + 1) + 1) := by
      linear_combination 4 * hf
    rw [← h24]
    exact (Nat.mul_div_cancel_left _ (by norm_num)).symm
