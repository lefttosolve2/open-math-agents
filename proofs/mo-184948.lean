import OMAStatements.S_mo_184948

namespace OMA.P_mo_184948

open OMA.S_mo_184948

private lemma walk_inversions_bound {n : ℕ} :
    ∀ {u v : Equiv.Perm (Fin n)} (p : (coverGraph n).Walk u v),
      inversions v ≤ inversions u + p.length
  | _, _, .nil => le_rfl
  | _, _, .cons hadj q => by
    have hq := walk_inversions_bound q
    simp only [SimpleGraph.Walk.length_cons]
    rcases hadj with h | h
    · have := h.2; omega
    · have := h.2; omega

private lemma ascends_length_eq {n : ℕ} :
    ∀ {u v : Equiv.Perm (Fin n)} (p : (coverGraph n).Walk u v),
      ascends p → inversions v = inversions u + p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hp => by
    unfold ascends at hp
    rcases hp with ⟨hcov, hq⟩
    have ih := ascends_length_eq q hq
    simp only [SimpleGraph.Walk.length_cons]
    have := hcov.2
    omega

private lemma ascends_of_length_eq {n : ℕ} :
    ∀ {u v : Equiv.Perm (Fin n)} (p : (coverGraph n).Walk u v),
      inversions v = inversions u + p.length → ascends p
  | _, _, .nil, _ => trivial
  | _, _, .cons hadj q, hlen => by
    simp only [SimpleGraph.Walk.length_cons] at hlen
    have hq := walk_inversions_bound q
    rcases hadj with hcov | hcov
    · refine ⟨hcov, ascends_of_length_eq q ?_⟩
      have := hcov.2
      omega
    · have := hcov.2
      omega

theorem solution : type_of% @OMA.S_mo_184948.main := by
  intro n u v huv
  classical
  set k : ℕ := inversions v - inversions u
  have hk : inversions v = inversions u + k := by omega
  let e : {p : (coverGraph n).Walk u v // ascends p} ≃
      {p : (coverGraph n).Walk u v // p.length = k} :=
    { toFun := fun ⟨p, hp⟩ => ⟨p, by
        have := ascends_length_eq p hp
        omega⟩
      invFun := fun ⟨p, hp⟩ => ⟨p, ascends_of_length_eq p (by omega)⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hwalk := (SimpleGraph.adjMatrix_pow_apply_eq_card_walk (α := ℕ) (G := coverGraph n) k u v).symm
  simp only [Nat.cast_id] at hwalk
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  convert hwalk using 1
  exact Fintype.card_congr (Equiv.refl _)

end OMA.P_mo_184948

theorem OMA.solution : type_of% @OMA.S_mo_184948.main :=
  OMA.P_mo_184948.solution
