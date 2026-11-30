import OMAStatements.S_mo_92869

open SimpleGraph
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_92869.main := by
  intro V _ _ G _ htrans ⟨c⟩
  have deg {H K : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel K.Adj] (e : H ≃g K) (v : V) :
      H.degree v = K.degree (e v) := by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    apply Fintype.card_congr
    exact e.toEquiv.subtypeEquiv (fun x => (e.map_rel_iff (a := v) (b := x)).symm)
  have reg (v w : V) : G.degree v = G.degree w := by
    obtain ⟨e, he⟩ := htrans v w
    exact (deg e v).trans (congrArg (fun w => G.degree w) he)
  have half (v : V) : 2 * G.degree v + 1 = Fintype.card V := by
    have h := deg c v
    rw [degree_compl, ← reg v (c v)] at h
    have := G.degree_lt_card_verts v
    omega
  refine ⟨?_, half⟩
  cases isEmpty_or_nonempty V with
  | inl h => exact Or.inl (Fintype.card_eq_zero)
  | inr h =>
    obtain ⟨v⟩ := h
    right
    have hd := G.sum_degrees_eq_twice_card_edges
    simp only [reg _ v, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hd
    have hp : Fintype.card V % 2 = 1 := by have := half v; omega
    have hm := Nat.mul_mod (Fintype.card V) (G.degree v) 2
    rw [hd, hp, one_mul] at hm
    simp at hm
    have := half v
    omega
