import OMAStatements.S_mo_480706

namespace OMA.P_mo_480706

open Finset OMA.S_mo_480706

private def ValidPaths {V : Type} (adj : V → V → Prop) (dest : V) (k : ℕ) (u : V) (S : Finset V) :=
  {l : List V // l.length = k ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧
    (u :: l).IsChain adj ∧ (u :: l).getLastD u = dest}

private lemma getLastD_cons_cons {V : Type} (a b : V) (l : List V) (d : V) :
    (a :: b :: l).getLastD d = (b :: l).getLastD b := by
  cases l <;> rfl

private def validPathsStepEquiv {V : Type} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (dest : V) (k : ℕ) (u : V) (S : Finset V) :
    ValidPaths adj dest (k + 1) u S ≃
      Σ v : {v : V // v ∈ S.filter (adj u)}, ValidPaths adj dest k v.1 (S.erase v.1) where
  toFun p :=
    match hl : p.1 with
    | [] => absurd (by have h := p.2.1; rw [hl] at h; exact h) (Nat.succ_ne_zero k).symm
    | v :: rest =>
      have hp := p.2
      have hlen : rest.length = k := by
        have := hp.1; rw [hl, List.length_cons] at this; exact Nat.succ.inj this
      have hnodup : (v :: rest).Nodup := hl ▸ hp.2.1
      have hmem : ∀ x ∈ v :: rest, x ∈ S := hl ▸ hp.2.2.1
      have hchain : (u :: v :: rest).IsChain adj := hl ▸ hp.2.2.2.1
      have hlast : (u :: v :: rest).getLastD u = dest := hl ▸ hp.2.2.2.2
      have hv_mem : v ∈ S := hmem v List.mem_cons_self
      have huv : adj u v := (List.isChain_cons_cons.mp hchain).1
      have hv_filt : v ∈ S.filter (adj u) := Finset.mem_filter.mpr ⟨hv_mem, huv⟩
      have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
      have hv_not_rest : v ∉ rest := (List.nodup_cons.mp hnodup).1
      have hrest_mem : ∀ x ∈ rest, x ∈ S.erase v := fun x hx =>
        Finset.mem_erase.mpr ⟨fun hxv => hv_not_rest (hxv ▸ hx), hmem x (List.mem_cons_of_mem v hx)⟩
      have hrest_chain : (v :: rest).IsChain adj := (List.isChain_cons_cons.mp hchain).2
      have hrest_last : (v :: rest).getLastD v = dest := by
        rw [← getLastD_cons_cons u v rest u]; exact hlast
      ⟨⟨v, hv_filt⟩, ⟨rest, hlen, hrest_nodup, hrest_mem, hrest_chain, hrest_last⟩⟩
  invFun q :=
    let v := q.1.1
    have hv_filt : v ∈ S.filter (adj u) := q.1.2
    have hv_mem : v ∈ S := (Finset.mem_filter.mp hv_filt).1
    have huv : adj u v := (Finset.mem_filter.mp hv_filt).2
    let rest := q.2.1
    have hq := q.2.2
    have hlen : (v :: rest).length = k + 1 := by
      change rest.length + 1 = k + 1
      exact congrArg (· + 1) hq.1
    have hv_not_rest : v ∉ rest := fun hv =>
      (Finset.mem_erase.mp (hq.2.2.1 v hv)).1 rfl
    have hnodup : (v :: rest).Nodup := List.nodup_cons.mpr ⟨hv_not_rest, hq.2.1⟩
    have hmem : ∀ x ∈ v :: rest, x ∈ S := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hv_mem
      · exact (Finset.mem_erase.mp (hq.2.2.1 x hx')).2
    have hchain : (u :: v :: rest).IsChain adj := List.isChain_cons_cons.mpr ⟨huv, hq.2.2.2.1⟩
    have hlast : (u :: v :: rest).getLastD u = dest := by
      rw [getLastD_cons_cons]; exact hq.2.2.2.2
    ⟨v :: rest, hlen, hnodup, hmem, hchain, hlast⟩
  left_inv p := by
    rcases p with ⟨l, hp⟩
    cases l with
    | nil => exact absurd hp.1 (Nat.succ_ne_zero k).symm
    | cons v rest => rfl
  right_inv q := by
    rcases q with ⟨⟨v, hv⟩, ⟨rest, hq⟩⟩
    rfl

private lemma finite_validPaths {V : Type} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (dest : V) (k : ℕ) (u : V) (S : Finset V) :
    Finite (ValidPaths adj dest k u S) := by
  induction k generalizing u S with
  | zero =>
    refine Finite.of_injective (fun _ : ValidPaths adj dest 0 u S => ()) ?_
    intro a b _
    apply Subtype.ext
    cases ha : a.1 with
    | nil =>
      cases hb : b.1 with
      | nil => rfl
      | cons _ _ => exact absurd (hb ▸ b.2.1) (Nat.succ_ne_zero _)
    | cons _ _ => exact absurd (ha ▸ a.2.1) (Nat.succ_ne_zero _)
  | succ k ih =>
    haveI : ∀ v : {v : V // v ∈ S.filter (adj u)}, Finite (ValidPaths adj dest k v.1 (S.erase v.1)) :=
      fun v => ih v.1 (S.erase v.1)
    exact Finite.of_equiv _ (validPathsStepEquiv adj dest k u S).symm

private lemma card_validPaths {V : Type} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (dest : V) (k : ℕ) (u : V) (S : Finset V) :
    Nat.card (ValidPaths adj dest k u S) = continuations adj dest k u S := by
  induction k generalizing u S with
  | zero =>
    unfold continuations
    by_cases hud : u = dest
    · rw [if_pos hud]
      have huniq : Unique (ValidPaths adj dest 0 u S) :=
        { default := ⟨[], rfl, List.nodup_nil, fun _ h => absurd h (List.not_mem_nil),
            List.isChain_singleton u, hud⟩
          uniq := fun a => by
            apply Subtype.ext
            cases ha : a.1 with
            | nil => rfl
            | cons _ _ => exact absurd (ha ▸ a.2.1) (Nat.succ_ne_zero _) }
      exact Nat.card_unique
    · rw [if_neg hud]
      have hemp : IsEmpty (ValidPaths adj dest 0 u S) := ⟨fun a => by
        cases ha : a.1 with
        | nil => exact hud (by simpa [ha] using a.2.2.2.2.2)
        | cons _ _ => exact absurd (ha ▸ a.2.1) (Nat.succ_ne_zero _)⟩
      exact Nat.card_eq_zero.mpr (Or.inl hemp)
  | succ k ih =>
    unfold continuations
    rw [Nat.card_congr (validPathsStepEquiv adj dest k u S)]
    haveI : ∀ v : {v : V // v ∈ S.filter (adj u)}, Finite (ValidPaths adj dest k v.1 (S.erase v.1)) :=
      fun v => finite_validPaths adj dest k v.1 (S.erase v.1)
    rw [Nat.card_sigma]
    simp_rw [ih]
    rw [Finset.sum_coe_sort (S.filter (adj u)) (fun v => continuations adj dest k v (S.erase v))]

theorem solution : type_of% @OMA.S_mo_480706.main := by
  intro n _
  letI : DecidableRel (@latticeAdj (n + 1)) := fun u v => inferInstanceAs (Decidable (_ = 1))
  let e : CornerPaths n ≃
      ValidPaths latticeAdj (Fin.last n, Fin.last n) ((n + 1) ^ 2 - 1)
        (0, 0) (univ.erase (0, 0)) :=
    { toFun := fun p =>
        ⟨p.1, p.2.1, (List.nodup_cons.mp p.2.2.1).2,
          fun x hx => Finset.mem_erase.mpr
            ⟨fun hx0 => (List.nodup_cons.mp p.2.2.1).1 (hx0 ▸ hx), Finset.mem_univ x⟩,
          p.2.2.2.1, p.2.2.2.2⟩
      invFun := fun q =>
        ⟨q.1, q.2.1,
          List.nodup_cons.mpr ⟨fun h0 => (Finset.mem_erase.mp (q.2.2.2.1 (0, 0) h0)).1 rfl, q.2.2.1⟩,
          q.2.2.2.2.1, q.2.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  exact card_validPaths latticeAdj (Fin.last n, Fin.last n) ((n + 1) ^ 2 - 1)
    (0, 0) (univ.erase (0, 0))

end OMA.P_mo_480706

theorem OMA.solution : type_of% @OMA.S_mo_480706.main :=
  OMA.P_mo_480706.solution
