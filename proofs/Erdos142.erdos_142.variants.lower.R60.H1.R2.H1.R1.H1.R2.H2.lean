import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2
import Mathlib

/-!
Double-counting over all translates `x : ZMod (4 * N + 1)` shows that the average intersection
of `A` with `x + {0, ..., N - 1}` is `N * A.card / (4 * N + 1) ≥ A.card / 5` for `0 < N`.
-/

namespace OMA.P_Erdos142_R60_H1_R2_H1_R1_H1_R2_H2

open Finset

private lemma sum_translate_card (N : ℕ) (A : Finset (ZMod (4 * N + 1))) :
    ∑ x : ZMod (4 * N + 1),
      ((Finset.range N).filter (fun b : ℕ => x + (b : ZMod (4 * N + 1)) ∈ A)).card =
      N * A.card := by
  classical
  have h1 : ∀ x : ZMod (4 * N + 1),
      ((Finset.range N).filter (fun b : ℕ => x + (b : ZMod (4 * N + 1)) ∈ A)).card =
        ∑ b ∈ Finset.range N, if x + (b : ZMod (4 * N + 1)) ∈ A then 1 else 0 := by
    intro x
    rw [Finset.sum_boole, Nat.cast_id]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ b ∈ Finset.range N,
      (∑ x : ZMod (4 * N + 1), if x + (b : ZMod (4 * N + 1)) ∈ A then 1 else 0) = A.card := by
    intro b _
    have heq := Fintype.sum_equiv (Equiv.addRight (b : ZMod (4 * N + 1)))
      (fun x => if x + (b : ZMod (4 * N + 1)) ∈ A then (1 : ℕ) else 0)
      (fun y => if y ∈ A then (1 : ℕ) else 0)
      (fun x => rfl)
    rw [heq, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext y
    simp
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, smul_eq_mul]

end OMA.P_Erdos142_R60_H1_R2_H1_R1_H1_R2_H2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2.H2 := by
  classical
  intro N hN A
  let B : ZMod (4 * N + 1) → Finset ℕ := fun x =>
    (Finset.range N).filter (fun b : ℕ => x + (b : ZMod (4 * N + 1)) ∈ A)
  have hsum : ∑ x : ZMod (4 * N + 1), (B x).card = N * A.card :=
    OMA.P_Erdos142_R60_H1_R2_H1_R1_H1_R2_H2.sum_translate_card N A
  have hex : ∃ x : ZMod (4 * N + 1), A.card ≤ 5 * (B x).card := by
    by_contra! hlt
    have hne : (Finset.univ : Finset (ZMod (4 * N + 1))).Nonempty :=
      ⟨0, Finset.mem_univ 0⟩
    have hsumlt :
        ∑ x : ZMod (4 * N + 1), 5 * (B x).card <
          ∑ _x : ZMod (4 * N + 1), A.card :=
      Finset.sum_lt_sum_of_nonempty hne (fun x _ => hlt x)
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul] at hsumlt
    have hle : (4 * N + 1) * A.card ≤ 5 * (N * A.card) := by
      calc (4 * N + 1) * A.card
          ≤ (5 * N) * A.card := Nat.mul_le_mul_right _ (by omega)
        _ = 5 * (N * A.card) := by ring
    omega
  obtain ⟨x, hx⟩ := hex
  exact ⟨x, B x, Finset.filter_subset _ _, hx, fun b hb => (Finset.mem_filter.mp hb).2⟩
