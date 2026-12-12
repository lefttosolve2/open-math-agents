import OMAReductions.R_oeis_a354717_R1

/-!
# A growth criterion for the full A354717 permutation conjecture

Two estimates on sizes suffice, with no recurrence or divisibility assumptions.
For any fixed positive m, a prefix of length N with maximum at most N+E misses
at most E of the numbers m*q for primes q ≤ N/m. Removing its first B terms
costs at most B more. Hence H1 supplies arbitrarily late values m*q.

At a slot j occupied by m*q, each of the three preceding neighbors coprime to
m*q is coprime to m. Every other neighbor must be in a non-isolated pair with
j. By H2 their distance is smaller than q, so they cannot both be divisible
by q. They therefore share a factor of m. Thus m has exactly the right
coprimality relations at j. This argument works even for composite m.
The local description and the lexicographically least sequence are from the
parent reduction, PR #163027.
-/

namespace OMA.R_oeis_a354717_R1_H1_R1

open Finset OMA.S_oeis_a354717

/-- A prefix maximum estimate. For instance, an excess o(N / log N) along
an unbounded sequence of prefix lengths would suffice. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ C : ℕ, 0 < C → ∀ B : ℕ, ∃ N E : ℕ,
    (∀ i < N, a i ≤ N + E) ∧ B + E < Nat.primeCounting (N / C)

/-- Relative jumps tend to zero on the non-isolated part of a window. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ C : ℕ, ∃ B : ℕ, ∀ j ≥ B, j % 4 ≠ 0 →
    ∀ i < j, j ≤ i + 3 → i % 4 ≠ 0 → C * Nat.dist (a i) (a j) < a j

lemma late_multiple {a : ℕ → ℕ} (ha : LexLeast a) (bound : H1) {p : ℕ}
    (hp : 0 < p) (B : ℕ) : ∃ j ≥ B, ∃ q : ℕ, q.Prime ∧ a j = p * q := by
  obtain ⟨N, E, top, count⟩ := bound a ha p hp B
  let S := (Ico B N).image a
  let T := (Nat.primesLE (N / p)).image (fun q => p * q)
  have hs : S.card = N - B := by
    unfold S
    rw [card_image_of_injective _ ha.1.1, Nat.card_Ico]
  have ht : T.card = Nat.primeCounting (N / p) := by
    have inj : Function.Injective (fun q : ℕ => p * q) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h
    unfold T
    rw [card_image_of_injective _ inj, Nat.primesLE_card_eq_primeCounting]
  have subset : S ∪ T ⊆ Icc 1 (N + E) := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact mem_Icc.mpr ⟨ha.1.2.1 i, top i (mem_Ico.mp hi).2⟩
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp h
      obtain ⟨hqle, hqp⟩ := Nat.mem_primesLE.mp hq
      have hle := Nat.mul_le_mul_left p hqle
      exact mem_Icc.mpr ⟨Nat.mul_pos hp hqp.pos,
        (hle.trans (Nat.mul_div_le N p)).trans (Nat.le_add_right _ _)⟩
  by_contra! skip
  have disj : Disjoint S T := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
    obtain ⟨q, hq, heq⟩ := mem_image.mp hz'
    exact skip j (mem_Ico.mp hj).1 q (Nat.mem_primesLE.mp hq).2 heq.symm
  have := card_le_card subset
  rw [card_union_of_disjoint disj, hs, ht, Nat.card_Icc] at this
  omega

lemma smaller_than_cofactor {x m q : ℕ} (hq : q.Prime)
    (hne : x ≠ m * q) (hshare : ¬x.Coprime (m * q))
    (hjump : m * Nat.dist x (m * q) < m * q) : ¬x.Coprime m := by
  intro cop
  have hd : q ∣ x := by
    by_contra hnq
    exact hshare (cop.mul_right (hq.coprime_iff_not_dvd.mpr hnq).symm)
  have hd' : q ∣ Nat.dist x (m * q) := by
    rcases le_total x (m*q) with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      exact Nat.dvd_sub (dvd_mul_left _ _) hd
    · rw [Nat.dist_eq_sub_of_le_right h]
      exact Nat.dvd_sub hd (dvd_mul_left _ _)
  exact (not_lt_of_ge (Nat.mul_le_mul_left m
    (Nat.le_of_dvd (Nat.dist_pos_of_ne hne) hd'))) hjump

lemma criterion {a : ℕ → ℕ} (ha : LexLeast a) (one : a 0 = 1)
    (bound : H1) (jumps : H2) (m : ℕ) (hm : 0 < m) (K : ℕ) :
    ∃ n ≥ K, ∀ i < n, n ≤ i + 3 → ((a i).Coprime m ↔ i % 4 = 0 ∨ n % 4 = 0) := by
  obtain ⟨B, hB⟩ := jumps a ha m
  obtain ⟨j, hj, q, hq, heq⟩ := late_multiple ha bound hm (B + K)
  refine ⟨j, by omega, fun i hi near => ?_⟩
  have rule : (a i).Coprime (m*q) ↔ i % 4 = 0 ∨ j % 4 = 0 := by
    rw [← heq]
    exact FourCoprime.local_rule ha.1 one hi near
  constructor
  · intro cop
    by_contra! bad
    have gap := hB j (by omega) bad.2 i hi near bad.1
    rw [heq] at gap
    exact smaller_than_cofactor hq (fun h => hi.ne (ha.1.1 (h.trans heq.symm)))
      (fun h => (rule.mp h).elim bad.1 bad.2) gap cop
  · exact fun h => Nat.Coprime.of_dvd_right (dvd_mul_right _ _) (rule.mpr h)

theorem permutation_of_growth (bound : H1) (jumps : H2) :
    ∃ a : ℕ → ℕ, LexLeast a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  refine ⟨_, FourCoprime.lexicographically_least, fun m hm => ?_⟩
  exact FourCoprime.hits_of_frequent hm
    (criterion FourCoprime.lexicographically_least (FourCoprime.start (by decide : 0 < 4))
      bound jumps m hm)

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1.H1 := by
  intro bound jumps p hp K
  exact criterion FourCoprime.lexicographically_least (FourCoprime.start (by decide : 0 < 4))
    bound jumps p hp.pos K

end OMA.R_oeis_a354717_R1_H1_R1
