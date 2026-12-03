import OMAStatements.S_mo_480706

namespace OMA.X_mo_480706

open Finset OMA.S_mo_480706

section Generic

variable {V : Type} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (dest : V)

/-- Self-avoiding chains of `k` further steps inside `S`, starting at `u`, ending at `dest`. -/
def T (k : ℕ) (u : V) (S : Finset V) : Type :=
  {l : List V // l.length = k ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧
    (u :: l).IsChain adj ∧ (u :: l).getLastD u = dest}

/-- Splitting off the first step. -/
def split (k : ℕ) (u : V) (S : Finset V) :
    T adj dest (k + 1) u S ≃ Σ v : (S.filter (adj u)), T adj dest k v.1 (S.erase v.1) where
  toFun x := by
    obtain ⟨l, hlen, hnd, hS, hch, hlast⟩ := x
    match l, hlen, hnd, hS, hch, hlast with
    | v :: l', hlen, hnd, hS, hch, hlast =>
      rw [List.nodup_cons] at hnd
      rw [List.isChain_cons_cons] at hch
      exact ⟨⟨v, Finset.mem_filter.mpr ⟨hS v List.mem_cons_self, hch.1⟩⟩,
        ⟨l', by simpa using hlen, hnd.2,
          fun x hx => Finset.mem_erase.mpr ⟨fun e => hnd.1 (by subst e; exact hx),
            hS x (List.mem_cons_of_mem _ hx)⟩,
          hch.2, by
            rw [List.getLastD_cons, List.getLastD_cons] at hlast
            rw [List.getLastD_cons]; exact hlast⟩⟩
  invFun y := by
    obtain ⟨⟨v, hv⟩, ⟨l', hlen, hnd, hS, hch, hlast⟩⟩ := y
    rw [Finset.mem_filter] at hv
    exact ⟨v :: l', by simp [hlen],
      List.nodup_cons.mpr ⟨fun h => (Finset.mem_erase.mp (hS v h)).1 rfl, hnd⟩,
      fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hv.1
        · exact (Finset.mem_erase.mp (hS x hx)).2,
      List.isChain_cons_cons.mpr ⟨hv.2, hch⟩,
      by
        rw [List.getLastD_cons, List.getLastD_cons]
        rw [List.getLastD_cons] at hlast; exact hlast⟩
  left_inv x := by
    obtain ⟨l, hlen, hnd, hS, hch, hlast⟩ := x
    match l, hlen, hnd, hS, hch, hlast with
    | v :: l', hlen, hnd, hS, hch, hlast => rfl
  right_inv y := by
    obtain ⟨⟨v, hv⟩, ⟨l', hlen, hnd, hS, hch, hlast⟩⟩ := y
    rfl

theorem count : ∀ (k : ℕ) (u : V) (S : Finset V),
    Finite (T adj dest k u S) ∧ Nat.card (T adj dest k u S) = continuations adj dest k u S
  | 0, u, S => by
    by_cases h : u = dest
    · subst h
      have : Unique (T adj u 0 u S) :=
        { default := ⟨[], rfl, List.nodup_nil, by simp, List.isChain_singleton _, rfl⟩
          uniq := fun x => by
            obtain ⟨l, hlen, -⟩ := x
            apply Subtype.ext
            exact List.eq_nil_of_length_eq_zero hlen }
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_unique]
      simp [continuations]
    · have : IsEmpty (T adj dest 0 u S) := ⟨fun x => by
        obtain ⟨l, hlen, -, -, -, hlast⟩ := x
        rw [List.eq_nil_of_length_eq_zero hlen] at hlast
        exact h hlast⟩
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_of_isEmpty]
      simp [continuations, h]
  | k + 1, u, S => by
    have ih : ∀ v : V, Finite (T adj dest k v (S.erase v)) := fun v => (count k v _).1
    have e := split adj dest k u S
    refine ⟨Finite.of_equiv _ e.symm, ?_⟩
    rw [Nat.card_congr e, Nat.card_sigma]
    simp only [continuations]
    rw [← Finset.sum_coe_sort (S.filter (adj u))]
    exact Finset.sum_congr rfl fun v _ => (count k v.1 _).2

end Generic

theorem X_main : ∀ n : ℕ, Odd (n + 1) →
    letI : DecidableRel (@latticeAdj (n + 1)) := fun u v => inferInstanceAs (Decidable (_ = 1))
    Nat.card (CornerPaths n) =
      continuations latticeAdj (Fin.last n, Fin.last n) ((n + 1) ^ 2 - 1)
        (0, 0) (univ.erase (0, 0)) := by
  intro n _
  refine (Nat.card_congr ?_).trans
    (@count _ _ latticeAdj (fun _ _ => inferInstanceAs (Decidable (_ = 1)))
      (Fin.last n, Fin.last n) ((n + 1) ^ 2 - 1) (0, 0) (univ.erase (0, 0))).2
  refine Equiv.subtypeEquivRight fun l => ?_
  rw [List.nodup_cons]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
    exact ⟨h1, h3, fun x hx => Finset.mem_erase.mpr ⟨fun e => h2 (e ▸ hx), Finset.mem_univ _⟩,
      h4, h5⟩
  · rintro ⟨h1, h3, h2, h4, h5⟩
    exact ⟨h1, ⟨fun h => (Finset.mem_erase.mp (h2 _ h)).1 rfl, h3⟩, h4, h5⟩

end OMA.X_mo_480706

theorem OMA.solution : type_of% @OMA.S_mo_480706.main := OMA.X_mo_480706.X_main
