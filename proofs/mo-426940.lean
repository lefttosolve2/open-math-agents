import OMAStatements.S_mo_426940

open Finset OMA.S_mo_426940

namespace OMA.X_mo_426940

lemma mem_L {r m : ℕ} (x : Finset (Fin r)) : x ∈ L (layer r m) ↔ m ≤ r ∧ x.card ≤ m := by
  classical
  simp only [L, layer, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine ⟨?_, ?_⟩
    · rw [← hy]
      simpa using card_le_univ y
    · simpa [hy] using card_le_card hxy
  · rintro ⟨hm, hx⟩
    obtain ⟨y, hxy, _, hcard⟩ := exists_subsuperset_card_eq (subset_univ x) hx
      (by simpa using hm)
    exact ⟨y, hcard, hxy⟩

lemma step (r m : ℕ) (hm : m < r + 2) :
    plus (layer r m) = layer r ((m + 1) % (r + 2)) := by
  classical
  ext x
  rw [show x ∈ layer r ((m + 1) % (r + 2)) ↔ x.card = (m + 1) % (r + 2) by simp [layer]]
  simp only [plus, mem_filter, mem_sdiff, mem_univ, true_and, mem_L]
  by_cases h : m ≤ r
  · simp only [h, true_and, Nat.mod_eq_of_lt (show m + 1 < r + 2 by omega)]
    constructor
    · rintro ⟨hx, hmin⟩
      obtain ⟨y, hy, hc⟩ := exists_subset_card_eq (show m + 1 ≤ x.card by omega)
      have he := hmin y (by omega) hy
      simpa [he] using hc
    · intro hx
      refine ⟨by omega, fun y hy hsub => ?_⟩
      exact eq_of_subset_of_card_le hsub (by omega)
  · have he : m + 1 = r + 2 := by omega
    simp only [h, false_and, not_false_eq_true, true_and, he, Nat.mod_self]
    constructor
    · intro hx
      exact card_eq_zero.2 (hx ∅ trivial (empty_subset _) |>.symm)
    · intro hx y _ hy
      have hx' := card_eq_zero.1 hx
      rw [hx'] at hy ⊢
      exact subset_empty.1 hy

end OMA.X_mo_426940

open OMA.X_mo_426940

theorem OMA.solution : type_of% @OMA.S_mo_426940.main := by
  intro r k hk n
  induction n with
  | zero => simp [Nat.mod_eq_of_lt (show k < r + 2 by omega)]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, step _ _ (Nat.mod_lt _ (by omega)),
      Nat.mod_add_mod]
    rfl
