import OMAReductions.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1
import Mathlib

/-! The exact number of available lifts of a small primorial phase gives
the finite counting step for the diagonal empty-interval criterion. -/

open scoped BigOperators Classical
open Finset

namespace Fleet687.Diagonal

/-- A covered residue class modulo the smaller primorial gives every one of its
lifts as a covered residue class modulo the larger primorial. -/
theorem phase_lift :
    ∀ x X : ℕ, x ≤ X →
      (let P := (range (x + 1)).filter Nat.Prime
       let Q := (range (X + 1)).filter Nat.Prime
       let px := ∏ p ∈ P, p
       let pq := ∏ p ∈ Q, p
       (∃ b < px, ∀ m ∈ Finset.Icc 1 X, ∃ p ∈ P, m % p = b % p) →
         pq ≤ px * ((range pq).filter fun t =>
           ∀ m ∈ Finset.Icc 1 X, ∃ p ∈ Q, m % p = t % p).card) := by
  intro x X hx
  let P := (range (x + 1)).filter Nat.Prime
  let Q := (range (X + 1)).filter Nat.Prime
  let px := ∏ p ∈ P, p
  let pq := ∏ p ∈ Q, p
  let B := (range pq).filter fun t =>
    ∀ m ∈ Finset.Icc 1 X, ∃ p ∈ Q, m % p = t % p
  change (∃ b < px, ∀ m ∈ Finset.Icc 1 X, ∃ p ∈ P, m % p = b % p) → pq ≤ px * B.card
  rintro ⟨b, hb, hcover⟩
  have hpx : 0 < px := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  have sub : P ⊆ Q := by
    intro p hp
    obtain ⟨hpr, hpp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr
      (lt_of_lt_of_le (mem_range.mp hpr) (Nat.succ_le_succ hx)), hpp⟩
  have div : px ∣ pq := prod_dvd_prod_of_subset P Q (fun p : ℕ => p) sub
  obtain ⟨k, hk⟩ := div
  let lift : ℕ → ℕ := fun j => b + px * j
  have maps : Set.MapsTo lift (↑(range k) : Set ℕ) (↑B : Set ℕ) := by
    intro j hj
    have hjk : j + 1 ≤ k := mem_range.mp hj
    apply (@mem_filter ℕ
      (fun t => ∀ m ∈ Finset.Icc 1 X, ∃ p ∈ Q, m % p = t % p)
      (fun _ => Classical.propDecidable _) (range pq) (lift j)).mpr
    constructor
    · apply mem_range.mpr
      calc
        lift j < px + px * j := Nat.add_lt_add_right hb _
        _ = px * (j + 1) := by rw [Nat.mul_succ, Nat.add_comm]
        _ ≤ pq := hk ▸ Nat.mul_le_mul_left px hjk
    · intro m hm
      obtain ⟨p, hp, hmp⟩ := hcover m hm
      refine ⟨p, sub hp, hmp.trans ?_⟩
      have hdiv : p ∣ px := dvd_prod_of_mem (fun p : ℕ => p) hp
      obtain ⟨d, hd⟩ := hdiv
      dsimp only [lift]
      rw [hd, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have inj : Set.InjOn lift (↑(range k) : Set ℕ) := by
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hpx (Nat.add_left_cancel he)
  have hcount : k ≤ B.card := by
    simpa only [card_range] using Finset.card_le_card_of_injOn lift maps inj
  exact hk.trans_le (Nat.mul_le_mul_left px hcount)

end Fleet687.Diagonal

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1_H2_R1.H1 := Fleet687.Diagonal.phase_lift
