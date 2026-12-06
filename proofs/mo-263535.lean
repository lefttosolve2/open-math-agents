import OMAStatements.S_mo_263535
import Mathlib

/-!
# Proof of mo-263535

Proves that any finite simple 3-regular graph has an even number of vertices
by the handshaking lemma `3 * n = 2 * |E|`.
-/

open OMA.S_mo_263535

theorem OMA.solution : type_of% @OMA.S_mo_263535.main := by
  intro n G _ hdeg
  have h := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin n, G.degree v = n * 3 := by
    rw [Finset.sum_congr rfl fun v _ => hdeg v, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [hsum] at h
  exact ⟨n / 2, by omega⟩
