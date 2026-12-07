import OMAReductions.R_oeis_a263319_R1

namespace OMA.R_oeis_a263319_R1_H1_R1

open OMA.S_oeis_a263319

/-- A lower bound for the totient, sharper at odd arguments. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 2 * n.totient ^ 2 ∧ (Odd n → n ≤ n.totient ^ 2)

/-- Possible collisions are restricted to the range not covered by the totient bound
and Bertrand's postulate. -/
def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → m < n →
    (n < 2 * m.totient ^ 2 ∨ n ^ 2 < 2 * m ^ 2) → a m ≠ a n

lemma counting_lt {x y : ℕ} (hx : x ≠ 0) (hy : 2 * x ≤ y) :
    x.primeCounting < y.primeCounting := by
  obtain ⟨p, hp, hxp, hpy⟩ := Nat.exists_prime_lt_and_le_two_mul x hx
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro q hq
    rcases Nat.mem_primesLE.mp hq with ⟨hqx, hq⟩
    exact Nat.mem_primesLE.mpr ⟨by omega, hq⟩
  · intro h
    have hmem := Nat.mem_primesLE.mpr ⟨hpy.trans hy, hp⟩
    rw [← h] at hmem
    exact (not_le_of_gt hxp) (Nat.mem_primesLE.mp hmem).1

lemma separated (bound : H1) {m n : ℕ} (hm : 0 < m)
    (hφ : 2 * m.totient ^ 2 ≤ n) (hs : 2 * m ^ 2 ≤ n ^ 2) : a m < a n := by
  have hφle : m.totient ≤ n.totient := by
    by_contra! h
    have hsq := Nat.pow_lt_pow_left h (show 2 ≠ 0 by decide)
    have lower := (bound n).1
    omega
  have hπ := counting_lt (x := m ^ 2) (by positivity) hs
  have hπQ : ((m ^ 2 : ℕ).primeCounting : ℚ) < ((n ^ 2 : ℕ).primeCounting : ℚ) := by
    exact_mod_cast hπ
  have hφQ : (m.totient : ℚ) ≤ n.totient := by exact_mod_cast hφle
  have hmQ : 0 < (m.totient : ℚ) := by exact_mod_cast Nat.totient_pos.mpr hm
  exact div_lt_div_of_pos_right
    ((mul_lt_mul_of_pos_right hπQ hmQ).trans_le (mul_le_mul_of_nonneg_left hφQ (by positivity)))
    (by norm_num)

theorem main : H1 → H2 → OMA.R_oeis_a263319_R1.H1 := by
  intro bound remaining m n hm hn eq
  have ordered {u v : ℕ} (hu : 0 < u) (hlt : u < v) : a u ≠ a v := by
    by_cases hφ : 2 * u.totient ^ 2 ≤ v
    · by_cases hs : 2 * u ^ 2 ≤ v ^ 2
      · exact ne_of_lt (separated bound hu hφ hs)
      · exact remaining u v hu hlt (Or.inr (Nat.lt_of_not_ge hs))
    · exact remaining u v hu hlt (Or.inl (Nat.lt_of_not_ge hφ))
  rcases lt_trichotomy m n with h | h | h
  · exact (ordered hm h eq).elim
  · exact h
  · exact (ordered hn h eq.symm).elim

end OMA.R_oeis_a263319_R1_H1_R1
