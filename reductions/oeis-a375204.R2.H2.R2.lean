import OMAReductions.R_oeis_a375204_R2

/-!
# A375204 and rotations with denominator three
Credit: @billylubanski

At norm 2 modulo 3 there are two available integral reflections through
planes normal to signed permutations of (1,1,1). The companion proof
settles this class uniformly, without the restriction on prime factors.
The other classes lack this uniform pair of reflections and remain open.
-/

namespace OMA.R_oeis_a375204_R2_H2_R2

open OMA.S_oeis_a375204

def H1 : Prop := ∀ n p : ℕ, 753 < n → ¬ 4 ∣ n → n % 3 = 0 →
    p.Prime → 5 < p → p ∣ (a n).toNat → 12 * (a n).toNat ^ 2 ≤ n

def H2 : Prop := ∀ n p : ℕ, 753 < n → ¬ 4 ∣ n → n % 3 = 1 →
    p.Prime → 5 < p → p ∣ (a n).toNat → 12 * (a n).toNat ^ 2 ≤ n

def H3 : Prop := ∀ n : ℕ, 11 < n → ¬ 4 ∣ n → n % 3 = 2 →
    12 * (a n).toNat ^ 2 ≤ n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a375204_R2.H2 := by
  intro h0 h1 h2 n p hn h4 hp h5 hd
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h | h | h
  · exact h0 n p hn h4 h hp h5 hd
  · exact h1 n p hn h4 h hp h5 hd
  · exact h2 n (by omega) h4 h

end OMA.R_oeis_a375204_R2_H2_R2
