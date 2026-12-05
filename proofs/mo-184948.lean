import OMAStatements.S_mo_184948
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_184948.main := by
  intro n u v huv
  letI : DecidableRel (OMA.S_mo_184948.coverGraph n).Adj := Classical.decRel _
  let G := OMA.S_mo_184948.coverGraph n
  have hedge : ∀ {a b : Equiv.Perm (Fin n)}, G.Adj a b →
      OMA.S_mo_184948.inversions b = OMA.S_mo_184948.inversions a + 1 ∨
      OMA.S_mo_184948.inversions a = OMA.S_mo_184948.inversions b + 1 := by
    intro a b h
    rcases h with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  have hbound : ∀ {a b : Equiv.Perm (Fin n)} (p : G.Walk a b),
      OMA.S_mo_184948.inversions b ≤ OMA.S_mo_184948.inversions a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a b c e p ih =>
        have he := hedge e
        simp at ih ⊢
        omega
  have hasc : ∀ {a b : Equiv.Perm (Fin n)} (p : G.Walk a b),
      OMA.S_mo_184948.ascends p →
      OMA.S_mo_184948.inversions b = OMA.S_mo_184948.inversions a + p.length := by
    intro a b p
    induction p with
    | nil => intro; simp
    | @cons a b c e p ih =>
        intro h
        have he := h.1.2
        have hp := ih h.2
        simp at hp ⊢
        omega
  have hcon : ∀ {a b : Equiv.Perm (Fin n)} (p : G.Walk a b),
      p.length = OMA.S_mo_184948.inversions b - OMA.S_mo_184948.inversions a →
      OMA.S_mo_184948.ascends p := by
    intro a b p
    induction p with
    | nil => intro; simp [OMA.S_mo_184948.ascends]
    | @cons a b c e p ih =>
        intro h
        simp at h
        rcases e with e | e
        · have he := e.2
          have hca : OMA.S_mo_184948.inversions b ≤ OMA.S_mo_184948.inversions c := by
            have := hbound p
            omega
          have hi : p.length = OMA.S_mo_184948.inversions c - OMA.S_mo_184948.inversions b := by
            omega
          exact ⟨e, ih hi⟩
        · exfalso
          have hb := hbound p
          have he := e.2
          omega
  have hlen : ∀ (p : G.Walk u v),
      p.length = OMA.S_mo_184948.inversions v - OMA.S_mo_184948.inversions u ↔
      OMA.S_mo_184948.ascends p := by
    intro p
    constructor
    · exact hcon p
    · intro h
      have hh := hasc p h
      omega
  have heq : {p : G.Walk u v // OMA.S_mo_184948.ascends p} ≃
      {p : G.Walk u v // p.length = OMA.S_mo_184948.inversions v - OMA.S_mo_184948.inversions u} := by
    exact Equiv.setCongr (by ext p; exact (hlen p).symm)
  rw [Nat.card_congr heq]
  have hh := SimpleGraph.adjMatrix_pow_apply_eq_card_walk
      (G := G) (α := ℕ) (OMA.S_mo_184948.inversions v - OMA.S_mo_184948.inversions u) u v
  rw [Nat.card_eq_fintype_card]
  let k := OMA.S_mo_184948.inversions v - OMA.S_mo_184948.inversions u
  let s := G.finsetWalkLength k u v
  have hc := SimpleGraph.card_set_walk_length_eq (G := G) u v
    (OMA.S_mo_184948.inversions v - OMA.S_mo_184948.inversions u)
  change Fintype.card (↑{p : G.Walk u v | p.length =
    OMA.S_mo_184948.inversions v - OMA.S_mo_184948.inversions u}) = _
  rw [hc]
  simpa [G] using hh.symm
