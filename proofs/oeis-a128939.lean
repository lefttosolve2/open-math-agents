import OMAStatements.S_oeis_a128939

namespace OMA.S_oeis_a128939.Proof
open OMA.S_oeis_a128939

private lemma pin (n : ℕ) : prediction n ∈ products n := by
  unfold products prediction
  split
  · exact ⟨List.replicate n 1, by simp, by simp, by simp⟩
  · split
    · exact ⟨7 :: List.replicate (n / 4 - 1) 4, by simp, by simp; omega, by simp⟩
    · exact ⟨List.replicate (n / 4) 4 ++ List.replicate (n % 4) 1, by intro p; simp; omega, by simp; omega, by simp⟩

private lemma ps : ∀ n, prediction n ≤ prediction (n + 1)
  | 0 | 1 | 2 | 3 => by decide
  | n + 4 => by
    simp only [prediction, show ¬(n + 4 < 4) by omega, show ¬(n + 5 < 4) by omega, ↓reduceIte]
    split <;> split
    · omega
    · rw [show (n + 5) / 4 = (n + 4) / 4 - 1 + 2 by omega, Nat.pow_succ, Nat.pow_succ]; omega
    · rw [show (n + 4) / 4 = (n + 4 + 1) / 4 - 1 + 1 by omega, Nat.pow_succ]; omega
    · rw [show (n + 5) / 4 = (n + 4) / 4 by omega]; exact Nat.le_refl _

private lemma pm {a b} (h : a ≤ b) : prediction a ≤ prediction b := by
  induction h with | refl => exact Nat.le_refl _ | step _ ih => exact Nat.le_trans ih (ps _)

private lemma p4 : ∀ m, 4 * prediction m ≤ prediction (m + 4)
  | 0 | 1 | 2 | 3 => by decide
  | m + 4 => by
    simp only [prediction, show ¬(m + 4 < 4) by omega, show ¬(m + 8 < 4) by omega, ↓reduceIte,
      show (m + 8) % 4 = (m + 4) % 4 by omega]
    split
    · rw [show (m + 8) / 4 - 1 = (m + 4) / 4 - 1 + 1 by omega, Nat.pow_succ]; omega
    · rw [show (m + 8) / 4 = (m + 4) / 4 + 1 by omega, Nat.pow_succ]; omega

private lemma pq : ∀ q m, 4 ^ q * prediction m ≤ prediction (4 * q + m)
  | 0, m => by simp
  | q + 1, m => by
    rw [Nat.pow_succ, Nat.mul_assoc, show 4 * (q + 1) + m = 4 * q + (m + 4) by omega]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (p4 m)) (pq q (m + 4))

private lemma p7 : ∀ m, 7 * prediction m ≤ prediction (m + 7)
  | 0 | 1 | 2 | 3 => by decide
  | m + 4 => by
    simp only [prediction, show ¬(m + 4 < 4) by omega, show ¬(m + 11 < 4) by omega, ↓reduceIte]
    split <;> split
    · omega
    · rw [show (m + 11) / 4 = (m + 4) / 4 - 1 + 3 by omega, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
    · rw [show (m + 11) / 4 - 1 = (m + 4) / 4 by omega]; exact Nat.le_refl _
    · rw [show (m + 11) / 4 = (m + 4) / 4 + 2 by omega, Nat.pow_succ, Nat.pow_succ]; omega

private lemma p8 : ∀ q, 2 ≤ q → 4 * q + 3 ≤ 4 ^ q
  | 0, h | 1, h => by omega
  | 2, _ => by decide
  | q + 3, _ => by have := p8 (q + 2) (by omega); rw [Nat.pow_succ]; omega

private lemma ple : ∀ ps : List ℕ, (∀ p ∈ ps, p % 3 = 1) → ps.prod ≤ prediction ps.sum
  | [], _ => by simp [prediction]
  | p :: ps, h => by
    have hp := h p (by simp)
    have ih := ple ps fun q hq => h q (by simp [hq])
    refine Nat.le_trans (Nat.mul_le_mul_left p ih) ?_
    by_cases h8 : 8 ≤ p
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (by have := p8 (p / 4) (by omega); omega))
        (Nat.le_trans (pq (p / 4) ps.sum) (pm (by simp; omega)))
    · rcases (by omega : p = 1 ∨ p = 4 ∨ p = 7) with rfl | rfl | rfl
      · simpa using pm (Nat.le_add_left ps.sum 1)
      · simpa [Nat.add_comm] using p4 ps.sum
      · simpa [Nat.add_comm] using p7 ps.sum

theorem main_proof : ∀ n : ℕ, 1 ≤ n → IsGreatest (products n) (prediction n) :=
  fun n _ => ⟨pin n, by rintro _ ⟨ps, hp, rfl, rfl⟩; exact ple ps hp⟩

end OMA.S_oeis_a128939.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a128939.main :=
  OMA.S_oeis_a128939.Proof.main_proof
