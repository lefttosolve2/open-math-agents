import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_R1
import Mathlib

namespace OMA.Pollock
open PollocksConjecture

def addS (B : ℕ) (L : List ℕ) : ℕ := L.foldl (fun a x => a ||| (B <<< x)) 0
def L1 : List ℕ := (List.range 54).map tetrahedral
def L5 : List ℕ := (List.range 128).map tetrahedral
def B1 : ℕ := addS 1 L1
def B2 : ℕ := addS B1 L1
def B3 : ℕ := addS B2 L1
def B4 : ℕ := addS B3 L1
def B5 : ℕ := addS B4 L5

lemma addS_bit (B : ℕ) (L : List ℕ) (r : ℕ) (h : (addS B L).testBit r = true) :
    ∃ x ∈ L, x ≤ r ∧ B.testBit (r - x) = true := by
  have go : ∀ (L : List ℕ) (acc : ℕ), (L.foldl (fun a x => a ||| (B <<< x)) acc).testBit r = true →
      acc.testBit r = true ∨ ∃ x ∈ L, x ≤ r ∧ B.testBit (r - x) = true := by
    intro L; induction L with
    | nil => intro acc h; exact .inl h
    | cons y L ih =>
      intro acc h; simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | ⟨x, hx, h2⟩
      · rw [Nat.testBit_lor, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact .inl h1
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h1
          exact .inr ⟨y, List.mem_cons_self .., h1⟩
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, h2⟩
  exact (go L 0 h).resolve_left (by simp)

lemma mem_T {n x : ℕ} (h : x ∈ (List.range n).map tetrahedral) : ∃ a, x = tetrahedral a := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 h; exact ⟨a, rfl⟩

lemma B5_ok : B5 &&& (2 ^ 343868 - 1) = 2 ^ 343868 - 1 := by decide +kernel

end OMA.Pollock

open OMA.Pollock PollocksConjecture in
theorem OMA.solution : OMA.R_PollocksConjecture_pollock_tetrahedral_R1.H2 := by
  intro n hn
  have h5 : B5.testBit n = true := by
    have h := congrArg (fun x => x.testBit n) B5_ok
    simp only [Nat.testBit_land, Nat.testBit_two_pow_sub_one, show decide (n < 343868) = true from decide_eq_true (by omega), Bool.and_true] at h
    exact h
  obtain ⟨x5, hx5, hle5, h4⟩ := addS_bit B4 L5 n h5
  obtain ⟨x4, hx4, hle4, h3⟩ := addS_bit B3 L1 (n - x5) h4
  obtain ⟨x3, hx3, hle3, h2⟩ := addS_bit B2 L1 (n - x5 - x4) h3
  obtain ⟨x2, hx2, hle2, h1⟩ := addS_bit B1 L1 (n - x5 - x4 - x3) h2
  obtain ⟨x1, hx1, hle1, h0⟩ := addS_bit 1 L1 (n - x5 - x4 - x3 - x2) h1
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h0
  obtain ⟨a5, rfl⟩ := mem_T hx5; obtain ⟨a4, rfl⟩ := mem_T hx4
  obtain ⟨a3, rfl⟩ := mem_T hx3; obtain ⟨a2, rfl⟩ := mem_T hx2; obtain ⟨a1, rfl⟩ := mem_T hx1
  refine ⟨![a1, a2, a3, a4, a5], ?_⟩; simp [Fin.sum_univ_five]; omega
