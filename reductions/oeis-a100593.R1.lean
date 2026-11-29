import OMAStatements.S_oeis_a100593

-- Reduction oeis-a100593.R1 of A100593: Greatest positive integer that can be represented as the sum of exactly two semiprimes in exactly n ways.
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split by parity. The finite part (33 is not a sum of two semiprimes) and the passage from
-- "every n > 33 is a sum of two semiprimes" to `a 0 = 33` (counting with `ways`, then `sSup`)
-- are proved here; what remains is the even case (H1) and the odd case (H2).

namespace OMA.R_oeis_a100593_R1

/-- Every even integer greater than 33 is a sum of two semiprimes. -/
def H1 : Prop :=
  ∀ n : ℕ, 33 < n → Even n → ∃ s t : ℕ,
    OMA.S_oeis_a100593.Semiprime s ∧ OMA.S_oeis_a100593.Semiprime t ∧ n = s + t

/-- Every odd integer greater than 33 is a sum of two semiprimes. -/
def H2 : Prop :=
  ∀ n : ℕ, 33 < n → Odd n → ∃ s t : ℕ,
    OMA.S_oeis_a100593.Semiprime s ∧ OMA.S_oeis_a100593.Semiprime t ∧ n = s + t

open OMA.S_oeis_a100593 in
/-- A bounded (hence decidable) form of `Semiprime`. -/
theorem semiprime_iff_bounded (n : ℕ) :
    Semiprime n ↔ ∃ p < n + 1, ∃ q < n + 1, p.Prime ∧ q.Prime ∧ n = p * q := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    refine ⟨p, ?_, q, ?_, hp, hq, rfl⟩
    · have := Nat.le_mul_of_pos_right p hq.pos; omega
    · have := Nat.le_mul_of_pos_left q hp.pos; omega
  · rintro ⟨p, -, q, -, hp, hq, h⟩
    exact ⟨p, q, hp, hq, h⟩

open OMA.S_oeis_a100593 in
/-- 33 is not a sum of two semiprimes. -/
theorem ways_33 : ways 33 = 0 := by
  classical
  unfold ways
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs
  simp only [semiprime_iff_bounded]
  have hs' : s < 17 := by simpa using hs
  revert s
  decide

open OMA.S_oeis_a100593 in
/-- A representation `m = s + t` gives a nonzero count. -/
theorem ways_ne_zero {m s t : ℕ} (hs : Semiprime s) (ht : Semiprime t) (h : m = s + t) :
    ways m ≠ 0 := by
  classical
  -- order the pair so that the smaller summand is at most m / 2
  wlog hst : s ≤ t generalizing s t
  · exact this ht hs (by omega) (by omega)
  unfold ways
  rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
  refine ⟨s, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, ?_⟩
  have : m - s = t := by omega
  rw [this]
  exact ⟨hs, ht⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100593.main := by
  intro h1 h2
  unfold OMA.S_oeis_a100593.a
  apply IsGreatest.csSup_eq
  refine ⟨ways_33, ?_⟩
  intro m hm
  by_contra hle
  have hlt : 33 < m := not_le.mp hle
  obtain ⟨s, t, hs, ht, h⟩ :=
    (Nat.even_or_odd m).elim (fun he => h1 m hlt he) (fun ho => h2 m hlt ho)
  exact ways_ne_zero hs ht h hm

end OMA.R_oeis_a100593_R1
