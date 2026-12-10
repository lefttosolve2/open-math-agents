/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Cyril (upstream commit bcb61393bd7d5f03d19c7ff53a3497a9945e1b14).
Proof from @PetrouilFan (PR #129184, commit bdba66b55e7362d2d1207e5c973948f6f3602ff3).
Source: https://github.com/lefttosolve2/open-math-agents/blob/bdba66b55e7362d2d1207e5c973948f6f3602ff3/proofs/oeis-a000001.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a000001
-- Credit: @PetrouilFan

namespace OMA.P_oeis_a000001

open OMA.S_oeis_a000001

private lemma isoRel_true (n : ℕ) (G H : Group (Fin n)) : IsoRel n G H :=
  ⟨MulEquiv.refl (Fin n)⟩

private lemma quot_subsingleton (n : ℕ) : Subsingleton (Quot (IsoRel n)) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind with
  | _ G =>
    induction b using Quot.ind with
    | _ H =>
      exact Quot.sound (isoRel_true n G H)

private lemma gnu_zero : gnu 0 = 0 := by
  have : IsEmpty (Quot (IsoRel 0)) := by
    refine ⟨fun q => ?_⟩
    induction q using Quot.ind with
    | _ G =>
      exact Fin.elim0 G.one
  simp [gnu]

private lemma group_fin_nonempty (n : ℕ) (hn : 1 ≤ n) : Nonempty (Group (Fin n)) := by
  cases n with
  | zero => omega
  | succ m =>
    exact ⟨(Multiplicative.ofAdd : Fin (m + 1) ≃ Multiplicative (Fin (m + 1))).group⟩

private lemma gnu_pos (n : ℕ) (hn : 1 ≤ n) : gnu n = 1 := by
  have : Subsingleton (Quot (IsoRel n)) := quot_subsingleton n
  obtain ⟨G⟩ := group_fin_nonempty n hn
  have : Unique (Quot (IsoRel n)) := ⟨⟨Quot.mk (IsoRel n) G⟩, fun _ => Subsingleton.elim _ _⟩
  exact Nat.card_unique

end OMA.P_oeis_a000001

theorem OMA.solution : type_of% @OMA.S_oeis_a000001.main := by
  constructor
  · intro n hn
    exact ⟨1, by simpa using OMA.P_oeis_a000001.gnu_pos n hn⟩
  · intro i j
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [OMA.P_oeis_a000001.gnu_zero]
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [OMA.P_oeis_a000001.gnu_zero]
      · have hij : 1 ≤ i * j := Nat.mul_pos hi hj
        rw [OMA.P_oeis_a000001.gnu_pos i hi, OMA.P_oeis_a000001.gnu_pos j hj,
          OMA.P_oeis_a000001.gnu_pos (i * j) hij]
