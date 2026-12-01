import OMAStatements.S_oeis_a071071

-- Reduction oeis-a071071.R1 of A071071 (Shallit): the minimal set of powers of 2 in base 10.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a071071_R1

/-- Every power of 2 outside the five listed ones contains a smaller power of 2 as a subword
(the open core of Shallit's conjecture). -/
def H1 : Prop :=
  ∀ m : ℕ, ((∃ k : ℕ, m = 2 ^ k) ∧ ∀ k : ℕ, _root_.OMA.S_oeis_a071071.IsSubword (2 ^ k) m → 2 ^ k = m) → (m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 ∨ m = 65536)

/-- Each of the five listed numbers is a power of 2 whose only power-of-2 subword is itself
(a finite check: a subword has no more digits, so the exponent is forced below 17). -/
def H2 : Prop :=
  ∀ m : ℕ, (m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 ∨ m = 65536) → ((∃ k : ℕ, m = 2 ^ k) ∧ ∀ k : ℕ, _root_.OMA.S_oeis_a071071.IsSubword (2 ^ k) m → 2 ^ k = m)

/-- A power of 2 that is a subword of a number of at most five digits has exponent at most 16.
This is what turns the unbounded quantifier into a finite check. -/
lemma kbound {m k : ℕ} (hlen : (Nat.digits 10 m).length ≤ 5)
    (hs : _root_.OMA.S_oeis_a071071.IsSubword (2 ^ k) m) : k ≤ 16 := by
  have hs2 : List.Sublist (Nat.digits 10 (2 ^ k)) (Nat.digits 10 m) := hs
  have h2 : (Nat.digits 10 (2 ^ k)).length ≤ 5 := le_trans hs2.length_le hlen
  have h3 : 2 ^ k < 10 ^ 5 :=
    lt_of_lt_of_le (Nat.lt_base_pow_length_digits (by norm_num))
      (Nat.pow_le_pow_right (by norm_num) h2)
  norm_num at h3
  by_contra hk
  have h17 : (17 : ℕ) ≤ k := by omega
  have h4 : (131072 : ℕ) ≤ 2 ^ k := by
    calc (131072 : ℕ) = 2 ^ 17 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h17
  omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
lemma h2_true : H2 := by
  intro m hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · refine ⟨⟨0, by norm_num⟩, ?_⟩
    intro k hs
    have hk := kbound (by norm_num) hs
    interval_cases k <;> revert hs <;>
      simp only [_root_.OMA.S_oeis_a071071.IsSubword] <;> decide +kernel
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    intro k hs
    have hk := kbound (by norm_num) hs
    interval_cases k <;> revert hs <;>
      simp only [_root_.OMA.S_oeis_a071071.IsSubword] <;> decide +kernel
  · refine ⟨⟨2, by norm_num⟩, ?_⟩
    intro k hs
    have hk := kbound (by norm_num) hs
    interval_cases k <;> revert hs <;>
      simp only [_root_.OMA.S_oeis_a071071.IsSubword] <;> decide +kernel
  · refine ⟨⟨3, by norm_num⟩, ?_⟩
    intro k hs
    have hk := kbound (by norm_num) hs
    interval_cases k <;> revert hs <;>
      simp only [_root_.OMA.S_oeis_a071071.IsSubword] <;> decide +kernel
  · refine ⟨⟨16, by norm_num⟩, ?_⟩
    intro k hs
    have hk := kbound (by norm_num) hs
    interval_cases k <;> revert hs <;>
      simp only [_root_.OMA.S_oeis_a071071.IsSubword] <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071071.main := by
  intro h1 h2
  ext m
  simp only [_root_.OMA.S_oeis_a071071.minimalPowersOfTwo, Set.mem_setOf_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun h => h1 m h, fun h => h2 m h⟩

end OMA.R_oeis_a071071_R1
