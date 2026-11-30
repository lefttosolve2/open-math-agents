import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-! Split the prime sieve into a fixed finite range and a moving tail. -/
namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- Beyond a cutoff allowed to depend on the progression, the prime tail
leaves a uniform proportion of indices uncovered along arbitrarily long prefixes. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, k + 1 < M →
    ∃ P : ℕ, ∀ N : ℕ, ∃ T ≥ N,
      let A := (range T).filter fun t =>
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ P < p ∧ 2 * i < p ∧
          ∃ m ≤ (M * (t + 1) - 1 - i) / p,
            p * Nat.ofDigits p (((p + 1) / 2).digits m) = M * (t + 1) - 1 - i
      A.card + T / D ≤ T

/-- A fixed finite set of odd primes has zero upper density of hits along
the shifted progressions, even with the square-root boundary term included. -/
def H2 : Prop :=
  ∀ k M P d : ℕ, k + 1 < M → 0 < d → ∃ N : ℕ, ∀ T ≥ N,
    let F := (range T).filter fun t =>
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ P ∧ 2 * i < p ∧
          ∃ m ≤ (M * (t + 1) - 1 - i) / p,
            p * Nat.ofDigits p (((p + 1) / 2).digits m) = M * (t + 1) - 1 - i
    F.card + (k + 1) * (Nat.sqrt (M * T) + 1) < T / d

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro tail finite k
  obtain ⟨D, hD, htail⟩ := tail k
  let B := (2 * D) * (k + 1)
  have hB : 2 ≤ B := by dsimp [B]; nlinarith
  have hk : k < B := by dsimp [B]; nlinarith
  refine ⟨B, hB, hk, ?_⟩
  intro M hM _
  obtain ⟨P, hP⟩ := htail M hM
  obtain ⟨N, hN⟩ := finite k M P (2 * D) hM (by omega)
  obtain ⟨T, hT, ha⟩ := hP N
  have hf := hN T hT
  let A := (range T).filter fun t =>
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ P < p ∧ 2 * i < p ∧
          ∃ m ≤ (M * (t + 1) - 1 - i) / p,
            p * Nat.ofDigits p (((p + 1) / 2).digits m) = M * (t + 1) - 1 - i
  let F := (range T).filter fun t =>
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ P ∧ 2 * i < p ∧
          ∃ m ≤ (M * (t + 1) - 1 - i) / p,
            p * Nat.ofDigits p (((p + 1) / 2).digits m) = M * (t + 1) - 1 - i
  let E := (range T).filter fun t =>
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ 2 * i < p ∧
          ∃ m ≤ (M * (t + 1) - 1 - i) / p,
            p * Nat.ofDigits p (((p + 1) / 2).digits m) = M * (t + 1) - 1 - i
  change A.card + T / D ≤ T at ha
  change F.card + _ < T / (2 * D) at hf
  refine ⟨T, ?_⟩
  change E.card + _ < T
  have hs : E ⊆ A ∪ F := by
    intro t ht
    obtain ⟨ht, i, hi, p, hp, hb, hip, hm⟩ := mem_filter.mp ht
    by_cases h : P < p
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, i, hi, p, hp, h, hip, hm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht, i, hi, p, hp, by omega, by omega, hip, hm⟩)
  have hc := (card_le_card hs).trans (card_union_le A F)
  have hq : (k + 1) * (T / B) ≤ T / (2 * D) := by
    apply (Nat.le_div_iff_mul_le (by omega)).2
    calc
      _ = T / B * B := by dsimp [B]; ring
      _ ≤ T := Nat.div_mul_le_self _ _
  have hd : 2 * (T / (2 * D)) ≤ T / D := by
    apply (Nat.le_div_iff_mul_le hD).2
    calc
      _ = T / (2 * D) * (2 * D) := by ring
      _ ≤ T := Nat.div_mul_le_self _ _
  rw [show T / B + Nat.sqrt (M * T) + 1 = T / B + (Nat.sqrt (M * T) + 1) by omega, Nat.mul_add]
  omega

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
