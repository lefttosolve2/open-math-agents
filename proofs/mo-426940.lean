import OMAStatements.S_mo_426940
import Mathlib

namespace OMA.P426940

open OMA.S_mo_426940

theorem memL (r m : ℕ) (hm : m ≤ r) (S : Finset (Fin r)) : S ∈ L (layer r m) ↔ S.card ≤ m := by
  simp only [L, layer, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, hSy⟩
    rw [← hy]
    exact Finset.card_le_card hSy
  · intro h
    obtain ⟨t, hSt, ht⟩ := Finset.exists_superset_card_eq h (by simpa using hm)
    exact ⟨t, ht, hSt⟩

theorem step_le (r m : ℕ) (hm : m ≤ r) : plus (layer r m) = layer r (m + 1) := by
  ext S
  simp only [plus, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, memL r m hm]
  simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and]
  push_neg
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    obtain ⟨t, htS, ht⟩ := Finset.exists_subset_card_eq (show m + 1 ≤ S.card by omega)
    have := h2 t (by omega) htS
    rw [this] at ht
    exact hne ht
  · intro h
    refine ⟨by omega, fun y hy hyS => ?_⟩
    exact Finset.eq_of_subset_of_card_le hyS (by omega)

theorem layer_big (r : ℕ) : layer r (r + 1) = ∅ := by
  ext S
  simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  have := Finset.card_le_univ S
  simp at this
  omega

theorem step_top (r : ℕ) : plus (layer r (r + 1)) = layer r 0 := by
  rw [layer_big]
  have hL : L (∅ : Finset (Finset (Fin r))) = ∅ := by
    ext x
    simp [L]
  ext S
  unfold plus
  rw [hL, Finset.sdiff_empty]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, layer, Finset.card_eq_zero]
  constructor
  · intro h
    exact (h ∅ trivial (Finset.empty_subset S)).symm
  · rintro rfl y _ hy
    exact Finset.subset_empty.mp hy

theorem step (r m : ℕ) (hm : m ≤ r + 1) : plus (layer r m) = layer r ((m + 1) % (r + 2)) := by
  rcases Nat.lt_or_ge m (r + 1) with h | h
  · rw [step_le r m (by omega), Nat.mod_eq_of_lt (by omega)]
  · have e : m = r + 1 := by omega
    subst e
    rw [step_top, show r + 1 + 1 = r + 2 by ring, Nat.mod_self]

end OMA.P426940

theorem OMA.solution : type_of% @OMA.S_mo_426940.main := by
  intro r k hk n
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih,
      OMA.P426940.step r _ (by have := Nat.mod_lt (k + n) (show 0 < r + 2 by omega); omega)]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    ring_nf
