import OMAStatements.S_mo_381384

-- Reduction mo-381384.R1 of What is the complexity class of this problem without Cramer's conjecture?
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_381384_R1

open OMA.S_mo_381384

/-- Polynomial advice can cover all empty intervals longer than a polynomial in
the input width by listing prime-free blocks. The blocks themselves may be long. -/
def H1 : Prop :=
  ∃ e C k : ℕ, ∀ m : ℕ, ∃ gaps : List (ℕ × ℕ),
    gaps.length ≤ C * (m + 1) ^ k ∧
    (∀ g ∈ gaps, g.1 ≤ g.2 ∧ g.2 < 2 ^ m ∧
      ∀ p : ℕ, g.1 ≤ p → p ≤ g.2 → ¬ p.Prime) ∧
    ∀ a b : ℕ, 0 < a → a < b → b < 2 ^ m → (m + 1) ^ e < b - a →
      (¬ ∃ p : ℕ, a ≤ p ∧ p ≤ b ∧ p.Prime) →
      ∃ g ∈ gaps, g.1 ≤ a ∧ b ≤ g.2

/-- A short-interval test can scan a polynomial number of candidates, checking
primality and the interval bounds. Its output is false on long intervals. -/
def H2 : Prop :=
  ∀ e : ℕ, ∃ C k : ℕ, ∀ m : ℕ, ∃ short : List (Gate m),
    short.length ≤ C * (m + 1) ^ k ∧
    (∀ i : Fin short.length, (short.get i).Valid i.val) ∧
    ∀ a b : ℕ, 0 < a → a < b → b < 2 ^ m →
      (output short (endpoints a b) = true ↔
        b - a ≤ (m + 1) ^ e ∧ ¬ ∃ p : ℕ, a ≤ p ∧ p ≤ b ∧ p.Prime)

/-- Against fixed endpoints, membership in each rectangle uses two binary
comparators. Append these tests to a circuit and reject if any test is true. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ (m : ℕ) (short : List (Gate m)) (blocks : List (ℕ × ℕ)),
    (∀ i : Fin short.length, (short.get i).Valid i.val) →
    (∀ g ∈ blocks, g.1 ≤ g.2 ∧ g.2 < 2 ^ m) →
    ∃ circuit : List (Gate m),
      circuit.length ≤ short.length + C * (m + 1) * (blocks.length + 1) ∧
      (∀ i : Fin circuit.length, (circuit.get i).Valid i.val) ∧
      ∀ a b : ℕ, a < 2 ^ m → b < 2 ^ m →
        (output circuit (endpoints a b) = true ↔
          output short (endpoints a b) ≠ true ∧
            ∀ g ∈ blocks, ¬ (g.1 ≤ a ∧ b ≤ g.2))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_381384.main := by
  intro hLong hShort hCombine
  obtain ⟨e, Clong, klong, long⟩ := hLong
  obtain ⟨Cshort, kshort, short⟩ := hShort e
  obtain ⟨Ccombine, combine⟩ := hCombine
  let k := max kshort (klong + 1)
  refine ⟨Cshort + Ccombine * (Clong + 1), k, fun m => ?_⟩
  obtain ⟨gaps, gapSize, gapSound, cover⟩ := long m
  obtain ⟨near, nearSize, nearValid, nearSpec⟩ := short m
  obtain ⟨circuit, size, valid, spec⟩ := combine m near gaps nearValid
    (fun g hg => ⟨(gapSound g hg).1, (gapSound g hg).2.1⟩)
  have gapSize' : gaps.length + 1 ≤ (Clong + 1) * (m + 1) ^ klong := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add gapSize (Nat.one_le_pow _ _ (by omega))
  have nearPow : (m + 1) ^ kshort ≤ (m + 1) ^ k :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have gapPow : (m + 1) ^ (klong + 1) ≤ (m + 1) ^ k :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have totalSize : circuit.length ≤ (Cshort + Ccombine * (Clong + 1)) * (m + 1) ^ k := by
    calc
      circuit.length ≤ near.length + Ccombine * (m + 1) * (gaps.length + 1) := size
      _ ≤ Cshort * (m + 1) ^ kshort +
          Ccombine * (m + 1) * ((Clong + 1) * (m + 1) ^ klong) :=
        Nat.add_le_add nearSize (Nat.mul_le_mul_left _ gapSize')
      _ = Cshort * (m + 1) ^ kshort +
          (Ccombine * (Clong + 1)) * (m + 1) ^ (klong + 1) := by
        rw [pow_succ]
        ac_rfl
      _ ≤ (Cshort + Ccombine * (Clong + 1)) * (m + 1) ^ k := by
        rw [Nat.add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ nearPow) (Nat.mul_le_mul_left _ gapPow)
  refine ⟨circuit, totalSize, valid, ?_⟩
  intro a b ha hab hb
  rw [spec a b (hab.trans hb) hb]
  constructor
  · rintro ⟨hnear, hgap⟩
    by_contra! noPrime
    by_cases small : b - a ≤ (m + 1) ^ e
    · exact hnear ((nearSpec a b ha hab hb).mpr ⟨small, by simpa using noPrime⟩)
    · obtain ⟨g, hg, contains⟩ := cover a b ha hab hb (lt_of_not_ge small)
        (by simpa using noPrime)
      exact hgap g hg contains
  · rintro ⟨p, hap, hpb, hp⟩
    refine ⟨fun h => ((nearSpec a b ha hab hb).mp h).2 ⟨p, hap, hpb, hp⟩, ?_⟩
    rintro g hg ⟨hga, hbg⟩
    exact (gapSound g hg).2.2 p (hga.trans hap) (hpb.trans hbg) hp

end OMA.R_mo_381384_R1
