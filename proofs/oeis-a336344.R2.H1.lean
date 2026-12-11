import OMAReductions.R_oeis_a336344_R2

/-!
Affine witnesses for the seven residue families in the second reduction.
Each proof builds the Euclidean quotient chains from their last quotient.
The three smaller values with exceptional witnesses are handled separately.
-/

namespace OMA.A336344AffineWitnesses

open OMA.S_oeis_a336344 OMA.R_oeis_a336344_R2

lemma transferred {a b a' b' len : ℕ}
    (chain : 0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ cfLen a b = len)
    (ha : a = a') (hb : b = b') : Nat.gcd a' b' = 1 ∧ cfLen a' b' = len := by
  simpa only [ha, hb] using chain.2.2

set_option maxHeartbeats 2000000 in
lemma family1 (t : ℕ) :
    1 ≤ (72 * t + 155) ∧ (72 * t + 155) ≤ (108 * t + 234) ∧ Nat.gcd (108 * t + 234) (72 * t + 155) = 1 ∧
    cfLen ((108 * t + 234) ^ 2) ((72 * t + 155) ^ 2) = 2 * cfLen (108 * t + 234) (72 * t + 155) := by
  have linear0 := terminal (3) (by omega)
  have linear1 := prepend (12 * t + 25) (by omega) linear0
  have linear2 := prepend (1) (by omega) linear1
  have linear3 := prepend (1) (by omega) linear2
  have linear4 := prepend (1) (by omega) linear3
  have squared0 := terminal (3) (by omega)
  have squared1 := prepend (9 * t + 19) (by omega) squared0
  have squared2 := prepend (9) (by omega) squared1
  have squared3 := prepend (1) (by omega) squared2
  have squared4 := prepend (1) (by omega) squared3
  have squared5 := prepend (2) (by omega) squared4
  have squared6 := prepend (t + 1) (by omega) squared5
  have squared7 := prepend (1) (by omega) squared6
  have squared8 := prepend (3) (by omega) squared7
  have squared9 := prepend (2) (by omega) squared8
  have linear : Nat.gcd (108 * t + 234) (72 * t + 155) = 1 ∧ cfLen (108 * t + 234) (72 * t + 155) = 5 :=
    transferred linear4 (by grind only) (by grind only)
  have squareLen : cfLen ((108 * t + 234) ^ 2) ((72 * t + 155) ^ 2) = 10 :=
    (transferred squared9 (by grind only) (by grind only)).2
  exact ⟨by omega, by omega, linear.1, by rw [linear.2, squareLen]⟩

set_option maxHeartbeats 2000000 in
lemma family2 (t : ℕ) :
    1 ≤ (54 * t + 77) ∧ (54 * t + 77) ≤ (54 * t + 80) ∧ Nat.gcd (54 * t + 80) (54 * t + 77) = 1 ∧
    cfLen ((54 * t + 80) ^ 2) ((54 * t + 77) ^ 2) = 2 * cfLen (54 * t + 80) (54 * t + 77) := by
  have linear0 := terminal (2) (by omega)
  have linear1 := prepend (1) (by omega) linear0
  have linear2 := prepend (18 * t + 25) (by omega) linear1
  have linear3 := prepend (1) (by omega) linear2
  have squared0 := terminal (27) (by omega)
  have squared1 := prepend (t + 1) (by omega) squared0
  have squared2 := prepend (2) (by omega) squared1
  have squared3 := prepend (2) (by omega) squared2
  have squared4 := prepend (1) (by omega) squared3
  have squared5 := prepend (1) (by omega) squared4
  have squared6 := prepend (9 * t + 12) (by omega) squared5
  have squared7 := prepend (1) (by omega) squared6
  have linear : Nat.gcd (54 * t + 80) (54 * t + 77) = 1 ∧ cfLen (54 * t + 80) (54 * t + 77) = 4 :=
    transferred linear3 (by grind only) (by grind only)
  have squareLen : cfLen ((54 * t + 80) ^ 2) ((54 * t + 77) ^ 2) = 8 :=
    (transferred squared7 (by grind only) (by grind only)).2
  exact ⟨by omega, by omega, linear.1, by rw [linear.2, squareLen]⟩

set_option maxHeartbeats 2000000 in
lemma family3 (t : ℕ) :
    1 ≤ (18 * t + 41) ∧ (18 * t + 41) ≤ (54 * t + 120) ∧ Nat.gcd (54 * t + 120) (18 * t + 41) = 1 ∧
    cfLen ((54 * t + 120) ^ 2) ((18 * t + 41) ^ 2) = 2 * cfLen (54 * t + 120) (18 * t + 41) := by
  have linear0 := terminal (2) (by omega)
  have linear1 := prepend (1) (by omega) linear0
  have linear2 := prepend (6 * t + 12) (by omega) linear1
  have linear3 := prepend (1) (by omega) linear2
  have linear4 := prepend (2) (by omega) linear3
  have squared0 := terminal (8) (by omega)
  have squared1 := prepend (1) (by omega) squared0
  have squared2 := prepend (t + 1) (by omega) squared1
  have squared3 := prepend (2) (by omega) squared2
  have squared4 := prepend (1) (by omega) squared3
  have squared5 := prepend (3) (by omega) squared4
  have squared6 := prepend (3) (by omega) squared5
  have squared7 := prepend (t + 1) (by omega) squared6
  have squared8 := prepend (1) (by omega) squared7
  have squared9 := prepend (8) (by omega) squared8
  have linear : Nat.gcd (54 * t + 120) (18 * t + 41) = 1 ∧ cfLen (54 * t + 120) (18 * t + 41) = 5 :=
    transferred linear4 (by grind only) (by grind only)
  have squareLen : cfLen ((54 * t + 120) ^ 2) ((18 * t + 41) ^ 2) = 10 :=
    (transferred squared9 (by grind only) (by grind only)).2
  exact ⟨by omega, by omega, linear.1, by rw [linear.2, squareLen]⟩

set_option maxHeartbeats 2000000 in
lemma family4 (t : ℕ) :
    1 ≤ (18 * t + 29) ∧ (18 * t + 29) ≤ (54 * t + 90) ∧ Nat.gcd (54 * t + 90) (18 * t + 29) = 1 ∧
    cfLen ((54 * t + 90) ^ 2) ((18 * t + 29) ^ 2) = 2 * cfLen (54 * t + 90) (18 * t + 29) := by
  have linear0 := terminal (2) (by omega)
  have linear1 := prepend (1) (by omega) linear0
  have linear2 := prepend (6 * t + 9) (by omega) linear1
  have linear3 := prepend (3) (by omega) linear2
  have squared0 := terminal (3) (by omega)
  have squared1 := prepend (9 * t + 14) (by omega) squared0
  have squared2 := prepend (2) (by omega) squared1
  have squared3 := prepend (2) (by omega) squared2
  have squared4 := prepend (1) (by omega) squared3
  have squared5 := prepend (1) (by omega) squared4
  have squared6 := prepend (t + 1) (by omega) squared5
  have squared7 := prepend (9) (by omega) squared6
  have linear : Nat.gcd (54 * t + 90) (18 * t + 29) = 1 ∧ cfLen (54 * t + 90) (18 * t + 29) = 4 :=
    transferred linear3 (by grind only) (by grind only)
  have squareLen : cfLen ((54 * t + 90) ^ 2) ((18 * t + 29) ^ 2) = 8 :=
    (transferred squared7 (by grind only) (by grind only)).2
  exact ⟨by omega, by omega, linear.1, by rw [linear.2, squareLen]⟩

set_option maxHeartbeats 2000000 in
lemma family5 (t : ℕ) :
    1 ≤ (18 * t + 37) ∧ (18 * t + 37) ≤ (54 * t + 114) ∧ Nat.gcd (54 * t + 114) (18 * t + 37) = 1 ∧
    cfLen ((54 * t + 114) ^ 2) ((18 * t + 37) ^ 2) = 2 * cfLen (54 * t + 114) (18 * t + 37) := by
  have linear0 := terminal (3) (by omega)
  have linear1 := prepend (6 * t + 12) (by omega) linear0
  have linear2 := prepend (3) (by omega) linear1
  have squared0 := terminal (9) (by omega)
  have squared1 := prepend (t + 1) (by omega) squared0
  have squared2 := prepend (1) (by omega) squared1
  have squared3 := prepend (35) (by omega) squared2
  have squared4 := prepend (t + 2) (by omega) squared3
  have squared5 := prepend (9) (by omega) squared4
  have linear : Nat.gcd (54 * t + 114) (18 * t + 37) = 1 ∧ cfLen (54 * t + 114) (18 * t + 37) = 3 :=
    transferred linear2 (by grind only) (by grind only)
  have squareLen : cfLen ((54 * t + 114) ^ 2) ((18 * t + 37) ^ 2) = 6 :=
    (transferred squared5 (by grind only) (by grind only)).2
  exact ⟨by omega, by omega, linear.1, by rw [linear.2, squareLen]⟩

set_option maxHeartbeats 2000000 in
lemma family6 (t : ℕ) :
    1 ≤ (72 * t + 163) ∧ (72 * t + 163) ≤ (108 * t + 246) ∧ Nat.gcd (108 * t + 246) (72 * t + 163) = 1 ∧
    cfLen ((108 * t + 246) ^ 2) ((72 * t + 163) ^ 2) = 2 * cfLen (108 * t + 246) (72 * t + 163) := by
  have linear0 := terminal (2) (by omega)
  have linear1 := prepend (1) (by omega) linear0
  have linear2 := prepend (12 * t + 26) (by omega) linear1
  have linear3 := prepend (1) (by omega) linear2
  have linear4 := prepend (1) (by omega) linear3
  have linear5 := prepend (1) (by omega) linear4
  have squared0 := terminal (2) (by omega)
  have squared1 := prepend (3) (by omega) squared0
  have squared2 := prepend (1) (by omega) squared1
  have squared3 := prepend (t + 1) (by omega) squared2
  have squared4 := prepend (2) (by omega) squared3
  have squared5 := prepend (35) (by omega) squared4
  have squared6 := prepend (1) (by omega) squared5
  have squared7 := prepend (1) (by omega) squared6
  have squared8 := prepend (t + 1) (by omega) squared7
  have squared9 := prepend (1) (by omega) squared8
  have squared10 := prepend (3) (by omega) squared9
  have squared11 := prepend (2) (by omega) squared10
  have linear : Nat.gcd (108 * t + 246) (72 * t + 163) = 1 ∧ cfLen (108 * t + 246) (72 * t + 163) = 6 :=
    transferred linear5 (by grind only) (by grind only)
  have squareLen : cfLen ((108 * t + 246) ^ 2) ((72 * t + 163) ^ 2) = 12 :=
    (transferred squared11 (by grind only) (by grind only)).2
  exact ⟨by omega, by omega, linear.1, by rw [linear.2, squareLen]⟩

set_option maxHeartbeats 2000000 in
lemma family7 (t : ℕ) :
    1 ≤ (72 * t + 139) ∧ (72 * t + 139) ≤ (108 * t + 210) ∧ Nat.gcd (108 * t + 210) (72 * t + 139) = 1 ∧
    cfLen ((108 * t + 210) ^ 2) ((72 * t + 139) ^ 2) = 2 * cfLen (108 * t + 210) (72 * t + 139) := by
  have linear0 := terminal (2) (by omega)
  have linear1 := prepend (1) (by omega) linear0
  have linear2 := prepend (12 * t + 22) (by omega) linear1
  have linear3 := prepend (1) (by omega) linear2
  have linear4 := prepend (1) (by omega) linear3
  have linear5 := prepend (1) (by omega) linear4
  have squared0 := terminal (2) (by omega)
  have squared1 := prepend (3) (by omega) squared0
  have squared2 := prepend (1) (by omega) squared1
  have squared3 := prepend (t + 1) (by omega) squared2
  have squared4 := prepend (6) (by omega) squared3
  have squared5 := prepend (3) (by omega) squared4
  have squared6 := prepend (1) (by omega) squared5
  have squared7 := prepend (5) (by omega) squared6
  have squared8 := prepend (t + 1) (by omega) squared7
  have squared9 := prepend (1) (by omega) squared8
  have squared10 := prepend (3) (by omega) squared9
  have squared11 := prepend (2) (by omega) squared10
  have linear : Nat.gcd (108 * t + 210) (72 * t + 139) = 1 ∧ cfLen (108 * t + 210) (72 * t + 139) = 6 :=
    transferred linear5 (by grind only) (by grind only)
  have squareLen : cfLen ((108 * t + 210) ^ 2) ((72 * t + 139) ^ 2) = 12 :=
    (transferred squared11 (by grind only) (by grind only)).2
  exact ⟨by omega, by omega, linear.1, by rw [linear.2, squareLen]⟩

set_option maxHeartbeats 2000000 in
lemma exception126 :
    1 ≤ 47 ∧ 47 ≤ 126 ∧ Nat.gcd 126 47 = 1 ∧
    cfLen (126 ^ 2) (47 ^ 2) = 2 * cfLen 126 47 := by
  have linear0 := terminal (2) (by omega)
  have linear1 := prepend (7) (by omega) linear0
  have linear2 := prepend (2) (by omega) linear1
  have linear3 := prepend (1) (by omega) linear2
  have linear4 := prepend (2) (by omega) linear3
  have squared0 := terminal (2) (by omega)
  have squared1 := prepend (1) (by omega) squared0
  have squared2 := prepend (2) (by omega) squared1
  have squared3 := prepend (1) (by omega) squared2
  have squared4 := prepend (1) (by omega) squared3
  have squared5 := prepend (6) (by omega) squared4
  have squared6 := prepend (1) (by omega) squared5
  have squared7 := prepend (2) (by omega) squared6
  have squared8 := prepend (5) (by omega) squared7
  have squared9 := prepend (7) (by omega) squared8
  have linear : Nat.gcd 126 47 = 1 ∧ cfLen 126 47 = 5 :=
    transferred linear4 (by grind only) (by grind only)
  have squareLen : cfLen (126 ^ 2) (47 ^ 2) = 10 :=
    (transferred squared9 (by grind only) (by grind only)).2
  exact ⟨by omega, by omega, linear.1, by rw [linear.2, squareLen]⟩

set_option maxHeartbeats 2000000 in
lemma exception138 :
    1 ≤ 29 ∧ 29 ≤ 138 ∧ Nat.gcd 138 29 = 1 ∧
    cfLen (138 ^ 2) (29 ^ 2) = 2 * cfLen 138 29 := by
  have linear0 := terminal (7) (by omega)
  have linear1 := prepend (3) (by omega) linear0
  have linear2 := prepend (1) (by omega) linear1
  have linear3 := prepend (4) (by omega) linear2
  have squared0 := terminal (18) (by omega)
  have squared1 := prepend (1) (by omega) squared0
  have squared2 := prepend (2) (by omega) squared1
  have squared3 := prepend (4) (by omega) squared2
  have squared4 := prepend (1) (by omega) squared3
  have squared5 := prepend (1) (by omega) squared4
  have squared6 := prepend (1) (by omega) squared5
  have squared7 := prepend (22) (by omega) squared6
  have linear : Nat.gcd 138 29 = 1 ∧ cfLen 138 29 = 4 :=
    transferred linear3 (by grind only) (by grind only)
  have squareLen : cfLen (138 ^ 2) (29 ^ 2) = 8 :=
    (transferred squared7 (by grind only) (by grind only)).2
  exact ⟨by omega, by omega, linear.1, by rw [linear.2, squareLen]⟩

set_option maxHeartbeats 2000000 in
lemma exception102 :
    1 ≤ 29 ∧ 29 ≤ 102 ∧ Nat.gcd 102 29 = 1 ∧
    cfLen (102 ^ 2) (29 ^ 2) = 2 * cfLen 102 29 := by
  have linear0 := terminal (14) (by omega)
  have linear1 := prepend (1) (by omega) linear0
  have linear2 := prepend (1) (by omega) linear1
  have linear3 := prepend (3) (by omega) linear2
  have squared0 := terminal (13) (by omega)
  have squared1 := prepend (1) (by omega) squared0
  have squared2 := prepend (1) (by omega) squared1
  have squared3 := prepend (3) (by omega) squared2
  have squared4 := prepend (2) (by omega) squared3
  have squared5 := prepend (1) (by omega) squared4
  have squared6 := prepend (2) (by omega) squared5
  have squared7 := prepend (12) (by omega) squared6
  have linear : Nat.gcd 102 29 = 1 ∧ cfLen 102 29 = 4 :=
    transferred linear3 (by grind only) (by grind only)
  have squareLen : cfLen (102 ^ 2) (29 ^ 2) = 8 :=
    (transferred squared7 (by grind only) (by grind only)).2
  exact ⟨by omega, by omega, linear.1, by rw [linear.2, squareLen]⟩

end OMA.A336344AffineWitnesses

open OMA.A336344AffineWitnesses

theorem OMA.solution : OMA.R_oeis_a336344_R2.H1 := by
  intro n hn residues
  rcases residues with h | h | h | h | h | h | h
  · by_cases small : n = 126
    · subst n
      exact ⟨47, exception126⟩
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 108 * t + 234 := ⟨(n - 234) / 108, by omega⟩
      exact ⟨72 * t + 155, family1 t⟩
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 54 * t + 80 := ⟨(n - 80) / 54, by omega⟩
    exact ⟨54 * t + 77, family2 t⟩
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 54 * t + 120 := ⟨(n - 120) / 54, by omega⟩
    exact ⟨18 * t + 41, family3 t⟩
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 54 * t + 90 := ⟨(n - 90) / 54, by omega⟩
    exact ⟨18 * t + 29, family4 t⟩
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 54 * t + 114 := ⟨(n - 114) / 54, by omega⟩
    exact ⟨18 * t + 37, family5 t⟩
  · by_cases small : n = 138
    · subst n
      exact ⟨29, exception138⟩
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 108 * t + 246 := ⟨(n - 246) / 108, by omega⟩
      exact ⟨72 * t + 163, family6 t⟩
  · by_cases small : n = 102
    · subst n
      exact ⟨29, exception102⟩
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 108 * t + 210 := ⟨(n - 210) / 108, by omega⟩
      exact ⟨72 * t + 139, family7 t⟩
