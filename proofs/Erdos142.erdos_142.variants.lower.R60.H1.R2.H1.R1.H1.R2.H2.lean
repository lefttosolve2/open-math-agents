import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2.H2 := by
  classical
  intro N hN A
  let q := 4 * N + 1
  let B : ZMod q → Finset ℕ := fun x =>
    (Finset.range N).filter fun b => x + (b : ZMod q) ∈ A
  have hcount (b : ℕ) :
      (∑ x : ZMod q, if x + (b : ZMod q) ∈ A then 1 else 0) = A.card := by
    rw [← Finset.sum_filter]
    have himg : (Finset.univ.filter fun x : ZMod q => x + (b : ZMod q) ∈ A) =
        A.image fun a => a - (b : ZMod q) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        refine ⟨x + (b : ZMod q), hx, ?_⟩
        simp [sub_add_cancel]
      · rintro ⟨a, ha, rfl⟩
        simpa [sub_add_cancel] using ha
    rw [himg, Finset.sum_const, nsmul_eq_mul, mul_one]
    apply Finset.card_image_of_injective
    intro x y hxy
    have := congrArg (fun z : ZMod q => z + (b : ZMod q)) hxy
    simpa [sub_add_cancel] using this
  have hsum : (∑ x : ZMod q, (B x).card) = N * A.card := by
    have hx (x : ZMod q) :
        (B x).card = ∑ b ∈ Finset.range N, if x + (b : ZMod q) ∈ A then 1 else 0 := by
      dsimp [B]
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl (fun x _ => hx x), Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun b _ => hcount b)]
    simp
  have hex : ∃ x : ZMod q, A.card ≤ 5 * (B x).card := by
    by_contra hnone
    push_neg at hnone
    have hlt : (∑ x : ZMod q, 5 * (B x).card) < ∑ _x : ZMod q, A.card := by
      apply Finset.sum_lt_sum
      · intro x _
        exact (hnone x).le
      · refine ⟨0, Finset.mem_univ _, hnone 0⟩
    have hleft : (∑ x : ZMod q, 5 * (B x).card) = 5 * (N * A.card) := by
      rw [← Finset.mul_sum, hsum]
    have hright : (∑ _x : ZMod q, A.card) = q * A.card := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    rw [hleft, hright] at hlt
    have hcoef : q * A.card ≤ 5 * N * A.card := by
      exact Nat.mul_le_mul_right _ (by omega)
    have hnorm : 5 * (N * A.card) = 5 * N * A.card := by ring
    rw [hnorm] at hlt
    exact (not_lt_of_ge hcoef) hlt
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, B x, Finset.filter_subset _ _, hx, ?_⟩
  intro b hb
  exact (Finset.mem_filter.mp hb).2
