import OMAStatements.S_oeis_a019337

private lemma OMA.hsq7 (r : ℕ) (hr : r < 7) :
    IsSquare (r : ZMod 7) ↔ r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4 := by
  interval_cases r <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a019337.main := by
  rintro p ⟨hp, hord⟩ hp2
  have := Fact.mk hp
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp7 : p ≠ 7 := by
    rintro rfl
    have h0 : (7 : ZMod 7) = 0 := rfl
    rw [h0, orderOf_zero] at hord; omega
  have h7ne : (7 : ZMod p) ≠ 0 := fun h =>
    hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).1
      ((ZMod.natCast_eq_zero_iff 7 p).1 (mod_cast h)))
  have hnsq : ¬ IsSquare (7 : ZMod p) := fun hsq => by
    have hd := orderOf_dvd_of_pow_eq_one ((ZMod.euler_criterion p h7ne).1 hsq)
    have := Nat.le_of_dvd (by omega) (hord ▸ hd); omega
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  have hr0 : p % 7 ≠ 0 := fun h0 =>
    hp7 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).1 (Nat.dvd_of_mod_eq_zero h0)).symm
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4
  · have key := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 7) h4 (by decide)
    rw [Nat.cast_ofNat, ← ZMod.natCast_mod p 7, OMA.hsq7 _ (Nat.mod_lt _ (by decide))] at key
    have := mt key.2 hnsq; omega
  · have key := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 7) h4 (by decide) hp7
    rw [Nat.cast_ofNat, ← ZMod.natCast_mod p 7, OMA.hsq7 _ (Nat.mod_lt _ (by decide))] at key
    have : p % 7 = 0 ∨ p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by by_contra h; exact hnsq (key.2 h)
    omega
