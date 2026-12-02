import OMAStatements.S_mo_436350
import Mathlib

namespace W266_436

open OMA.S_mo_436350

lemma combine_eq (N : ℕ) (hN : 0 < N) : ∀ l : List ℕ, (∀ a ∈ l, a < N) →
    combine N l = l.sum % N := by
  intro l
  induction l with
  | nil => intro _; simp [combine]
  | cons a t ih =>
    intro h
    have ha : a < N := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [combine, List.sum_cons]
    rw [ht]
    have hc : t.sum % N < N := Nat.mod_lt _ hN
    have key : (a + t.sum) % N = (a + t.sum % N) % N := by
      rw [Nat.add_mod a t.sum, Nat.add_mod a (t.sum % N), Nat.mod_mod]
    rw [key]
    split_ifs with hs
    · have h1 : a + t.sum % N - N < N := by omega
      rw [← Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod hs]
    · rw [Nat.mod_eq_of_lt (a := a + t.sum % N) (by omega)]

end W266_436

theorem OMA.solution : type_of% @OMA.S_mo_436350.main := by
  intro k p hp hc _hpr
  intro N z hz0 hzN
  have hNdef : N = ((List.finRange k).map p).prod := by
    show (List.ofFn p).prod = _
    rw [List.ofFn_eq_map]
  have hN0 : 0 < N := by
    rw [hNdef]
    apply Nat.pos_of_ne_zero
    simp only [ne_eq, List.prod_eq_zero_iff, List.mem_map, not_exists, not_and]
    intro j _ hj; exact hp j hj
  set L : Fin k → ℕ := fun i => OMA.S_mo_436350.lookup p hp hc i (z % p i) with hL
  have hLlt : ∀ i, L i < N := by
    intro i
    rw [hNdef]
    exact Nat.chineseRemainderOfList_lt_prod _ _ _ _ (fun j _ => hp j)
  have hLmod : ∀ i j, L i ≡ (if j = i then z % p i else 0) [MOD p j] := by
    intro i j
    exact (Nat.chineseRemainderOfList (fun j => if j = i then z % p i else 0) p
      (List.finRange k) hc).prop j (List.mem_finRange j)
  have hsum : (List.ofFn L).sum ≡ z [MOD N] := by
    rw [hNdef]
    refine (Nat.modEq_list_map_prod_iff hc).mpr ?_
    intro j _
    rw [← ZMod.natCast_eq_natCast_iff, List.sum_ofFn, Nat.cast_sum]
    have : ∀ i, ((L i : ℕ) : ZMod (p j)) = (((if j = i then z % p i else 0 : ℕ)) : ZMod (p j)) :=
      fun i => (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hLmod i j)
    simp only [this]
    simp only [Nat.cast_ite, Nat.cast_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ZMod.natCast_mod]
  have hcomb : OMA.S_mo_436350.combine N (List.ofFn L) = z := by
    rw [W266_436.combine_eq N hN0]
    · rw [hsum, Nat.mod_eq_of_lt hzN]
    · intro a ha
      rw [List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      exact hLlt i
  show OMA.S_mo_436350.combine N (List.ofFn L) < (N + 1) / 2 ↔ 2 * z < N
  rw [hcomb]
  omega
