import OMAStatements.S_mo_426940
import Mathlib

open OMA.S_mo_426940

namespace OMA.P_mo_426940

theorem mem_L (r m : ℕ) (hm : m ≤ r) (x : Finset (Fin r)) : x ∈ L (layer r m) ↔ x.card ≤ m := by
  simp only [L, layer, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [← hy]; exact Finset.card_le_card hxy
  · intro hx
    obtain ⟨t, hxt, ht⟩ := Finset.exists_superset_card_eq hx (by simpa using hm)
    exact ⟨t, ht, hxt⟩

theorem plus_layer (r m : ℕ) (hm : m ≤ r) : plus (layer r m) = layer r (m + 1) := by
  have key : ∀ y : Finset (Fin r), y ∉ L (layer r m) ↔ m < y.card := fun y => by
    rw [mem_L r m hm]; omega
  ext x
  simp only [plus, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, key]
  simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, hmin⟩
    by_contra hne
    have hx2 : m + 2 ≤ x.card := by omega
    obtain ⟨a, ha⟩ : x.Nonempty := Finset.card_pos.mp (by omega)
    have h2 := Finset.card_erase_of_mem ha
    have h1 := hmin (x.erase a) (by omega) (Finset.erase_subset a x)
    rw [h1] at h2
    omega
  · intro hx
    refine ⟨by omega, fun y hy hyx => ?_⟩
    exact Finset.eq_of_subset_of_card_le hyx (by omega)

theorem layer_empty (r : ℕ) : layer r (r + 1) = ∅ := by
  ext x
  simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h
  have := Finset.card_le_univ x
  simp at this
  omega

theorem plus_last (r : ℕ) : plus (layer r (r + 1)) = layer r 0 := by
  rw [layer_empty]
  have hL : L (∅ : Finset (Finset (Fin r))) = ∅ := by ext; simp [L]
  ext x
  simp only [plus, hL, Finset.sdiff_empty, Finset.mem_filter, Finset.mem_univ, true_and, layer,
    Finset.card_eq_zero]
  constructor
  · intro h
    exact (h ∅ trivial (Finset.empty_subset x)).symm
  · rintro rfl y _ hy
    exact Finset.subset_empty.mp hy

theorem plus_step (r m : ℕ) (hm : m < r + 2) :
    plus (layer r m) = layer r ((m + 1) % (r + 2)) := by
  rcases Nat.lt_or_ge m (r + 1) with h | h
  · rw [plus_layer r m (by omega), Nat.mod_eq_of_lt (by omega)]
  · have : m = r + 1 := by omega
    subst this
    rw [plus_last, show r + 1 + 1 = r + 2 by ring, Nat.mod_self]

end OMA.P_mo_426940

open OMA.P_mo_426940 in
theorem OMA.solution : type_of% @OMA.S_mo_426940.main := by
  intro r k hk n
  induction n with
  | zero => simp [Nat.mod_eq_of_lt (by omega : k < r + 2)]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, plus_step r _ (Nat.mod_lt _ (by omega))]
    congr 1
    rw [Nat.mod_add_mod, Nat.add_assoc]
