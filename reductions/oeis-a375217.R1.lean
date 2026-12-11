import OMAStatements.S_oeis_a375217

-- Reduction oeis-a375217.R1 of A375217: Primes p such that p^64 + 2^64 is prime.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a375217_R1

private theorem first_or_second_eq_two {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : (p ^ 2 ^ k + q ^ 2 ^ k).Prime) : p = 2 ∨ q = 2 := by
  by_contra! h
  have hpOdd : Odd (p ^ 2 ^ k) := (hp.odd_of_ne_two h.1).pow
  have hqOdd : Odd (q ^ 2 ^ k) := (hq.odd_of_ne_two h.2).pow
  have heq := (Nat.dvd_prime_two_le hs (le_refl 2)).mp
    (hpOdd.add_odd hqOdd).two_dvd
  have hpBound : 2 ≤ p ^ 2 ^ k := hp.two_le.trans (Nat.le_pow (by positivity))
  have hqBound : 2 ≤ q ^ 2 ^ k := hq.two_le.trans (Nat.le_pow (by positivity))
  omega

/-- The two coordinates can be exchanged, and one coordinate is forced to be two. -/
private theorem primePair_infinite_iff (k : ℕ) :
    {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧
      (pq.1 ^ 2 ^ k + pq.2 ^ 2 ^ k).Prime}.Infinite ↔
    {p : ℕ | p.Prime ∧ (p ^ 2 ^ k + 2 ^ 2 ^ k).Prime}.Infinite := by
  let s : Set ℕ := {p | p.Prime ∧ (p ^ 2 ^ k + 2 ^ 2 ^ k).Prime}
  have hsplit : {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧
      (pq.1 ^ 2 ^ k + pq.2 ^ 2 ^ k).Prime} =
      (fun p => (p, 2)) '' s ∪ (fun q => (2, q)) '' s := by
    ext ⟨p, q⟩
    change p.Prime ∧ q.Prime ∧ (p ^ 2 ^ k + q ^ 2 ^ k).Prime ↔ _
    rw [Set.mem_union]
    constructor
    · rintro ⟨hp, hq, hs⟩
      rcases first_or_second_eq_two hp hq hs with rfl | rfl
      · exact Or.inr ⟨q, ⟨hq, by simpa only [add_comm] using hs⟩, rfl⟩
      · exact Or.inl ⟨p, ⟨hp, hs⟩, rfl⟩
    · rintro (⟨r, hr, heq⟩ | ⟨r, hr, heq⟩) <;> cases heq
      · exact ⟨hr.1, Nat.prime_two, hr.2⟩
      · exact ⟨Nat.prime_two, hr.1, by simpa only [add_comm] using hr.2⟩
  have hleft : Function.Injective (fun p : ℕ => (p, (2 : ℕ))) :=
    fun _ _ h => congrArg Prod.fst h
  have hright : Function.Injective (fun q : ℕ => ((2 : ℕ), q)) :=
    fun _ _ h => congrArg Prod.snd h
  simp only [hsplit, Set.infinite_union, Set.infinite_image_iff hleft.injOn,
    Set.infinite_image_iff hright.injOn, or_self, s]

/-- The exponent one case is the twin prime conjecture. -/
def H1 : Prop := {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite

/-- For higher powers, only the prime other than two needs to vary. -/
def H2 : Prop := ∀ k : ℕ, 0 < k →
  {p : ℕ | p.Prime ∧ (p ^ 2 ^ k + 2 ^ 2 ^ k).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375217.main := by
  intro h1 h2 k
  rw [primePair_infinite_iff]
  cases k with
  | zero => simpa only [pow_zero, pow_one, H1] using h1
  | succ k => exact h2 (k + 1) (Nat.succ_pos k)

end OMA.R_oeis_a375217_R1
