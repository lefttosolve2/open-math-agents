import OMAStatements.S_mo_85826
import Mathlib

/-!
For `k ≤ n` let `G k` be the bipartite graph joining `inl i` to `inr (i + t)` for `t < k`.
Every vertex of `G k` has exactly `k` neighbours, since `t ↦ (t : ZMod n)` is injective on
`t < k ≤ n`. Taking `P = p.map G`, the degree of every vertex has law `p.map Fin.val`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_85826.main := by
  intro n _ p
  obtain ⟨G, hG⟩ : ∃ G : Fin (n + 1) → SimpleGraph (ZMod n ⊕ ZMod n), ∀ k a b,
      (G k).Adj a b ↔ ∃ t : ℕ, t < (k : ℕ) ∧ ∃ i : ZMod n,
        (a = Sum.inl i ∧ b = Sum.inr (i + t)) ∨ (a = Sum.inr (i + t) ∧ b = Sum.inl i) :=
    ⟨fun k =>
      { Adj := fun a b => ∃ t : ℕ, t < (k : ℕ) ∧ ∃ i : ZMod n,
          (a = Sum.inl i ∧ b = Sum.inr (i + t)) ∨ (a = Sum.inr (i + t) ∧ b = Sum.inl i)
        symm := by
          constructor
          rintro a b ⟨t, ht, i, h⟩
          exact ⟨t, ht, i, h.symm.imp And.symm And.symm⟩
        loopless := by
          constructor
          rintro a ⟨t, _, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact Sum.inl_ne_inr (h1.symm.trans h2)
          · exact Sum.inr_ne_inl (h1.symm.trans h2) }, fun _ _ _ => Iff.rfl⟩
  have hcast : ∀ (k : Fin (n + 1)) (a b : Fin (k : ℕ)),
      ((a : ℕ) : ZMod n) = ((b : ℕ) : ZMod n) → a = b := by
    intro k a b h
    have ha := a.2
    have hb := b.2
    have hk := k.2
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h
    exact Fin.ext h
  have hdeg : ∀ (k : Fin (n + 1)) (v : ZMod n ⊕ ZMod n),
      OMA.S_mo_85826.degreeOf (G k) v = k := by
    intro k v
    rcases v with i | j
    · let f : Fin (k : ℕ) → (G k).neighborSet (Sum.inl i) := fun t =>
        ⟨Sum.inr (i + ((t : ℕ) : ZMod n)),
          (hG k (Sum.inl i) _).2 ⟨t, t.2, i, Or.inl ⟨rfl, rfl⟩⟩⟩
      have hf : Function.Bijective f := by
        constructor
        · intro a b hab
          have h1 : (Sum.inr (i + ((a : ℕ) : ZMod n)) : ZMod n ⊕ ZMod n) =
              Sum.inr (i + ((b : ℕ) : ZMod n)) := congrArg Subtype.val hab
          exact hcast k a b (add_left_cancel (Sum.inr.inj h1))
        · rintro ⟨w, hw⟩
          obtain ⟨t, ht, i', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hG k (Sum.inl i) w).1 hw
          · obtain rfl := Sum.inl.inj h1
            exact ⟨⟨t, ht⟩, Subtype.ext h2.symm⟩
          · exact absurd h1 Sum.inl_ne_inr
      rw [OMA.S_mo_85826.degreeOf, ← Nat.card_eq_of_bijective f hf, Nat.card_fin]
    · let f : Fin (k : ℕ) → (G k).neighborSet (Sum.inr j) := fun t =>
        ⟨Sum.inl (j - ((t : ℕ) : ZMod n)),
          (hG k (Sum.inr j) _).2 ⟨t, t.2, j - ((t : ℕ) : ZMod n),
            Or.inr ⟨congrArg Sum.inr (sub_add_cancel j _).symm, rfl⟩⟩⟩
      have hf : Function.Bijective f := by
        constructor
        · intro a b hab
          have h1 : (Sum.inl (j - ((a : ℕ) : ZMod n)) : ZMod n ⊕ ZMod n) =
              Sum.inl (j - ((b : ℕ) : ZMod n)) := congrArg Subtype.val hab
          exact hcast k a b (sub_right_inj.1 (Sum.inl.inj h1))
        · rintro ⟨w, hw⟩
          obtain ⟨t, ht, i', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hG k (Sum.inr j) w).1 hw
          · exact absurd h1 Sum.inr_ne_inl
          · refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
            show Sum.inl (j - ((t : ℕ) : ZMod n)) = w
            rw [h2, Sum.inr.inj h1, add_sub_cancel_right]
      rw [OMA.S_mo_85826.degreeOf, ← Nat.card_eq_of_bijective f hf, Nat.card_fin]
  refine ⟨p.map G, fun v => ?_⟩
  rw [PMF.map_comp]
  congr 1
  funext k
  exact hdeg k v
