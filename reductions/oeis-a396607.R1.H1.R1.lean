import OMAReductions.R_oeis_a396607_R1

-- Reduction oeis-a396607.R1.H1.R1 of step oeis-a396607.R1.H1
-- Credit: @survexman
-- If some bit length k+1 never occurs, then 2^k is never used and, the terms being distinct,
-- eventually every term exceeds 2^k; so 2^k must stay ineligible forever. H1 (proved below as
-- h1_proof) says 2^k is eligible as soon as its provisional cell is free; H2 says that each
-- offset cell after the current start is free infinitely often.

namespace OMA.R_oeis_a396607_R1_H1_R1

open OMA.S_oeis_a396607

private theorem bitLength_two_pow (k : ℕ) : bitLength (2 ^ k) = k + 1 := by
  unfold bitLength
  rw [Nat.log2_two_pow]

private theorem oneAt_two_pow (s k i : ℕ) : OneAt s (2 ^ k) i ↔ i = s := by
  unfold OneAt
  rw [bitLength_two_pow]
  constructor
  · rintro ⟨m, hm, rfl, hb⟩
    rw [Nat.testBit_two_pow] at hb
    have : k = k + 1 - 1 - m := by simpa using hb
    omega
  · rintro rfl
    refine ⟨0, by omega, by simp, ?_⟩
    rw [Nat.testBit_two_pow]
    simp

private theorem diag_symm {u v : ℤ × ℤ} (h : DiagonallyAdjacent u v) : DiagonallyAdjacent v u := by
  unfold DiagonallyAdjacent at *
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← h1, ← Int.natAbs_neg]; congr 1; ring
  · rw [← h2, ← Int.natAbs_neg]; congr 1; ring

private theorem not_diag_self (u : ℤ × ℤ) : ¬ DiagonallyAdjacent u u := by
  unfold DiagonallyAdjacent
  simp

/-- Eligibility criterion for the power of two `2^k` (a single leading one): from the third
term on, `2^k` is an eligible next term as soon as it is unused and its provisional cell
`start + k + 1` is not diagonally adjacent to any earlier 1-cell nor to the start cell. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ n k : ℕ, 2 ≤ n → (∀ j < n, a j ≠ 2 ^ k) →
      (∀ i : ℕ, ((∃ j : ℕ, j < n ∧ OneAt (bitOffset a j) (a j) i) ∨ i = bitOffset a n) →
        ¬ DiagonallyAdjacent (position i) (position (bitOffset a n + (k + 1)))) →
      Eligible a n (2 ^ k)

/-- For every offset `l ≥ 1`, infinitely often the cell `l` places after the start of the
current term is not diagonally adjacent to any earlier 1-cell nor to the start cell. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n : ℕ, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ l : ℕ, 1 ≤ l → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∀ i : ℕ, ((∃ j : ℕ, j < n ∧ OneAt (bitOffset a j) (a j) i) ∨ i = bitOffset a n) →
        ¬ DiagonallyAdjacent (position i) (position (bitOffset a n + l))

theorem main : H1 → H2 → OMA.R_oeis_a396607_R1.H1 := by
  intro h1 h2 a ha0 ha k
  by_contra hne
  push_neg at hne
  -- distinctness of the terms
  have hdist : ∀ m n : ℕ, m < n → a m ≠ a n := by
    intro m n hmn
    have := (ha n (by omega)).1
    exact this.2.1 m hmn
  have hinj : Function.Injective a := by
    intro m n h
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · exact absurd h (hdist m n hmn)
    · rfl
    · exact absurd h.symm (hdist n m hmn)
  have hfin : Set.Finite {n : ℕ | a n < 2 ^ k} := by
    have : Set.Finite (a ⁻¹' (Set.Iio (2 ^ k))) :=
      Set.Finite.preimage (hinj.injOn) (Set.finite_Iio _)
    simpa [Set.preimage] using this
  obtain ⟨B, hB⟩ := hfin.bddAbove
  -- 2^k never occurs
  have hnot : ∀ j, a j ≠ 2 ^ k := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [ha0] at hj; exact absurd hj.symm (by positivity)
    · exact hne j hjpos (by rw [hj, bitLength_two_pow])
  obtain ⟨n, hNn, hfree⟩ := h2 a ha0 ha (k + 1) (by omega) (B + 2)
  have helig := h1 a ha0 ha n k (by omega) (fun j _ => hnot j) hfree
  have hle : a n ≤ 2 ^ k := (ha n (by omega)).2 helig
  have hlt : a n < 2 ^ k := lt_of_le_of_ne hle (hnot n)
  have : n ≤ B := hB hlt
  omega

/-- H1 holds (to be submitted as the step H1 once this reduction is merged). -/
private theorem h1_proof : H1 := by
  intro a _ ha n k hn hunused hfree
  have hprev := (ha (n - 1) (by omega)).1
  obtain ⟨_, _, hpairs⟩ := hprev
  have hoff : bitOffset a n = bitOffset a (n - 1) + bitLength (a (n - 1)) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this]
    rfl
  -- old cells: earlier 1-cells or the start cell
  have hold : ∀ i, ((∃ j : ℕ, j < n ∧ OneAt (bitOffset a j) (a j) i) ∨ i = bitOffset a n) →
      ((∃ j : ℕ, j < n - 1 ∧ OneAt (bitOffset a j) (a j) i) ∨
        OneAt (bitOffset a (n - 1)) (a (n - 1)) i ∨
        i = bitOffset a (n - 1) + bitLength (a (n - 1))) := by
    rintro i (⟨j, hj, hi⟩ | rfl)
    · by_cases hjn : j < n - 1
      · exact Or.inl ⟨j, hjn, hi⟩
      · have : j = n - 1 := by omega
        subst this
        exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hoff)
  refine ⟨by positivity, hunused, ?_⟩
  intro i hi j hj
  simp only [Set.mem_setOf_eq, oneAt_two_pow, bitLength_two_pow] at hi hj
  have hcase : ∀ x, ((∃ j : ℕ, j < n ∧ OneAt (bitOffset a j) (a j) x) ∨ x = bitOffset a n ∨
      x = bitOffset a n + (k + 1)) →
      ((∃ j : ℕ, j < n ∧ OneAt (bitOffset a j) (a j) x) ∨ x = bitOffset a n) ∨
        x = bitOffset a n + (k + 1) := by
    rintro x (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rcases hcase i hi with hi' | rfl <;> rcases hcase j hj with hj' | rfl
  · exact hpairs i (hold i hi') j (hold j hj')
  · exact hfree i hi'
  · exact fun h => hfree j hj' (diag_symm h)
  · exact not_diag_self _

end OMA.R_oeis_a396607_R1_H1_R1
