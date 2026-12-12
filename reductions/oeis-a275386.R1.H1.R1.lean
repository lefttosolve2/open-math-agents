import OMAReductions.R_oeis_a275386_R1

-- Reduction oeis-a275386.R1.H1.R1 of step oeis-a275386.R1.H1
-- Credit: @MacChan1203

/-!
The last digit argument alone does not handle the infimum of an empty set.
For a current value x, look only at candidates m = x + k with k positive.
For d decimal digits of m the concatenation is x + k * (10^d + 1).
We find a progression of lengths on which this linear form has no fixed
prime divisor. H3 is a sufficient prime distribution conjecture on these
lengths. It is stronger than mere existence of a successor, and is open.
-/

namespace OMA.R_oeis_a275386_R1_H1_R1

open OMA.S_oeis_a275386

/-- A nonempty decimal prefix and a positive suffix force a prime
concatenation to end in 1, 3, 7 or 9. -/
def H1 : Prop := ∀ d m : ℕ, 0 < d → 0 < m → (cat d m).Prime →
    m % 2 = 1 ∧ m % 10 ≠ 5

/-- An arithmetic progression of lengths free of local obstructions. -/
def H2 : Prop := ∀ x : ℕ, x % 2 = 1 → x % 10 ≠ 5 →
    ∃ t : ℕ, 0 < t ∧ ∀ j : ℕ, Nat.Coprime x (10 ^ (t * j) + 1)

/-- At arbitrarily large lengths in an admissible progression, find a
prime in the block in which x + k has exactly t * j decimal digits. -/
def H3 : Prop := ∀ x t : ℕ, x % 2 = 1 → x % 10 ≠ 5 → 0 < t →
    (∀ j : ℕ, Nat.Coprime x (10 ^ (t * j) + 1)) →
    ∀ B : ℕ, ∃ j k : ℕ, B < j ∧ 10 ^ (t * j - 1) ≤ x + k ∧
      x + k < 10 ^ (t * j) ∧ (x + k * (10 ^ (t * j) + 1)).Prime

lemma extend (h₂ : H2) (h₃ : H3) (x : ℕ)
    (ho : x % 2 = 1) (hf : x % 10 ≠ 5) (B : ℕ) :
    ∃ m : ℕ, B < m ∧ (cat (Int.natAbs ((x : ℤ) - m)) m).Prime := by
  obtain ⟨t, ht, hcop⟩ := h₂ x ho hf
  obtain ⟨j, k, hj, hlo, hhi, hp⟩ := h₃ x t ho hf ht hcop (B + x)
  have hjd : j ≤ t * j := Nat.le_mul_of_pos_left j ht
  have hl : t * j - 1 < (Nat.digits 10 (x+k)).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr hlo
  have hu : (Nat.digits 10 (x+k)).length ≤ t * j :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr hhi
  have hlen : (Nat.digits 10 (x+k)).length = t * j := by omega
  have hg : t * j - 1 < 10 ^ (t * j - 1) := Nat.lt_pow_self (by decide)
  refine ⟨x + k, by omega, ?_⟩
  have habs : Int.natAbs ((x : ℤ) - ↑(x + k)) = k := by omega
  rw [habs, cat, hlen, show k * 10 ^ (t * j) + (x + k) =
    x + k * (10 ^ (t * j) + 1) by ring]
  exact hp

lemma successor (h₁ : H1) (h₂ : H2) (h₃ : H3) (L : List ℕ)
    (ho : L.headD 0 % 2 = 1) (hf : L.headD 0 % 10 ≠ 5) :
    OMA.S_oeis_a275386.next L % 2 = 1 ∧ OMA.S_oeis_a275386.next L % 10 ≠ 5 := by
  obtain ⟨m, hm, hp⟩ := extend h₂ h₃ (L.headD 0) ho hf L.sum
  let S := {u : ℕ | 0 < u ∧ u ∉ L ∧ (cat (Int.natAbs ((L.headD 0 : ℤ) - u)) u).Prime}
  have hS : S.Nonempty := ⟨m, by omega, fun h => (Nat.not_le_of_gt hm) (List.le_sum_of_mem h), hp⟩
  have hs : sInf S ∈ S := Nat.sInf_mem hS
  have he : L.headD 0 ∈ L := by
    cases L with
    | nil => simp at ho
    | cons u l => simp
  have hne : L.headD 0 ≠ sInf S := fun h => hs.2.1 (h ▸ he)
  exact h₁ _ (sInf S) (by omega) hs.1 hs.2.2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a275386_R1.H1 := by
  intro h₁ h₂ h₃
  have inv (n : ℕ) : (terms n).headD 0 % 2 = 1 ∧ (terms n).headD 0 % 10 ≠ 5 := by
    induction n with
    | zero => simp [terms]
    | succ i ih => exact successor h₁ h₂ h₃ (terms i) ih.1 ih.2
  intro n _
  exact inv (n - 1)

end OMA.R_oeis_a275386_R1_H1_R1
