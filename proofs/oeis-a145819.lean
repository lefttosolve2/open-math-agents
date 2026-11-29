import OMAStatements.S_oeis_a145819

open OMA.S_oeis_a145819

private theorem appendBit {n d : ℕ} (h : BinaryBaseFour n) (hd : d ≤ 1) :
    BinaryBaseFour (4 * n + d) := by
  have cases : d = 0 ∨ d = 1 := by omega
  rcases cases with rfl | rfl
  · simpa using BinaryBaseFour.appendZero h
  · exact BinaryBaseFour.appendOne h

private theorem splitBits (n : ℕ) :
    ∃ a b : ℕ, BinaryBaseFour a ∧ BinaryBaseFour b ∧ n = a + 2 * b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨0, 0, .zero, .zero, by decide⟩
    obtain ⟨a, b, ha, hb, he⟩ := ih (n / 4) (by omega)
    exact ⟨4 * a + n % 2, 4 * b + n % 4 / 2,
      appendBit ha (by omega), appendBit hb (by omega), by omega⟩

private theorem covered {x : ℕ} (hx : support x) : 0 < withoutRepetition x := by
  classical
  simp [withoutRepetition, hx]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a145819.main) := by
  intro h
  have hstrict : ∀ x ≥ 1, countTo withoutRepetition x < catalogCount x := by
    intro x hx
    simp [countTo, catalogCount, hx]
  obtain ⟨n, hpos, hn, missing⟩ :=
    h withoutRepetition (fun x hx => (hstrict x hx).le) ⟨1, hstrict⟩
  obtain ⟨k, hk⟩ := hn
  obtain ⟨a, b, ha, hb, hsplit⟩ := splitBits (k - 1)
  apply missing
  refine ⟨1 + 2 * a, 1 + 4 * b, by omega, by omega, ?_, ?_, by omega⟩
  · exact covered (Or.inl ⟨a, ha, rfl⟩)
  · exact covered (Or.inr ⟨b, hb, rfl⟩)
