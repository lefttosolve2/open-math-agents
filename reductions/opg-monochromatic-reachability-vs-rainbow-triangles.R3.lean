import OMAStatements.S_opg_monochromatic_reachability_vs_rainbow_triangles

/-!
# The Hamiltonian cycle in a smallest counterexample

After deleting a vertex, a monochromatic king of the remaining tournament
can fail to reach only the deleted vertex. These kings are distinct, so each
vertex has exactly one missed vertex. The resulting permutation has one
orbit, since any proper orbit would itself have a monochromatic king.
Its arcs point from each missed vertex to the vertex that misses it.
A cycle of length three would have to be rainbow.

The Hamiltonian cycle argument is due to Shen Minggang, as presented in
Georgakopoulos and Sprüssel, On 3-coloured tournaments, arXiv:0904.1967.
The two steps distinguish whether that cycle omits any of the three colors.
-/

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R3

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles
open Function

/-- A counterexample whose missing-reach cycle omits some color. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G →
    (¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) →
    ∀ p : Equiv.Perm V,
      (∀ v, G.Adj (p v) v) →
      (∀ u v, ∃ n : ℕ, ((p : V → V)^[n]) u = v) →
      (∀ v, p (p (p v)) ≠ v) →
      (∀ v w, w ≠ v →
        ((∃ k : Fin 3, Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w) ↔
          w ≠ p v)) →
      (∃ k, ∀ v, col (p v) v ≠ k) → False

/-- A counterexample whose missing-reach cycle uses all three colors. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G →
    (¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) →
    ∀ p : Equiv.Perm V,
      (∀ v, G.Adj (p v) v) →
      (∀ u v, ∃ n : ℕ, ((p : V → V)^[n]) u = v) →
      (∀ v, p (p (p v)) ≠ v) →
      (∀ v w, w ≠ v →
        ((∃ k : Fin 3, Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w) ↔
          w ≠ p v)) →
      (∀ k, ∃ v, col (p v) v = k) → False

theorem main : H1 → H2 → type_of% @OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles.main := by
  intro h1 h2
  classical
  have king : ∀ n : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V], Fintype.card V = n →
      ∀ (G : Digraph V) (col : V → V → Fin 3), IsTournament G →
      (¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
        col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a) →
      ∃ v : V, ∀ w, w ≠ v → ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V _ _ hn G col hT hRainbow
      let R : V → V → Prop := fun v w => ∃ k : Fin 3,
        Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) v w
      change ∃ v, ∀ w, w ≠ v → R v w
      by_contra hKing
      have hmiss (v : V) : ∃ w, w ≠ v ∧ ¬ R v w := by
        by_contra! hv
        exact hKing ⟨v, hv⟩
      have proper_king (P : V → Prop) (inside outside : V)
          (hin : P inside) (hout : ¬ P outside) :
          ∃ v, P v ∧ ∀ w, P w → w ≠ v → R v w := by
        let : Nonempty {v : V // P v} := ⟨⟨inside, hin⟩⟩
        let D : Digraph {v : V // P v} := ⟨fun v w => G.Adj v.val w.val⟩
        let dc : {v : V // P v} → {v : V // P v} → Fin 3 := fun v w => col v.val w.val
        have hDT : IsTournament D := by
          refine ⟨fun v => hT.1 v.val, fun v w hvw => ?_⟩
          exact hT.2 v.val w.val (fun h => hvw (Subtype.ext h))
        have hDR : ¬ ∃ a b c, D.Adj a b ∧ D.Adj b c ∧ D.Adj c a ∧
            dc a b ≠ dc b c ∧ dc b c ≠ dc c a ∧ dc a b ≠ dc c a := by
          rintro ⟨a, b, c, hab, hbc, hca, h₁, h₂, h₃⟩
          exact hRainbow ⟨a.val, b.val, c.val, hab, hbc, hca, h₁, h₂, h₃⟩
        have hlt : Fintype.card {v : V // P v} < n :=
          hn ▸ Fintype.card_subtype_lt hout
        obtain ⟨v, hv⟩ := ih _ hlt _ rfl D dc hDT hDR
        refine ⟨v.val, v.property, fun w hw hne => ?_⟩
        obtain ⟨k, hk⟩ := hv ⟨w, hw⟩ (fun h => hne (congrArg Subtype.val h))
        exact ⟨k, Relation.TransGen.lift
          (r := fun x y : {v : V // P v} => D.Adj x y ∧ dc x y = k)
          (p := fun x y : V => G.Adj x y ∧ col x y = k)
          Subtype.val (fun _ _ h => h) v ⟨w, hw⟩ hk⟩
      have near_king (w : V) : ∃ v, v ≠ w ∧ ∀ z, z ≠ w → z ≠ v → R v z := by
        obtain ⟨u, hne, _⟩ := hmiss w
        exact proper_king (· ≠ w) u w hne (not_not_intro rfl)
      choose f hf using near_king
      have only_miss (w : V) : ¬ R (f w) w := by
        obtain ⟨z, hne, hz⟩ := hmiss (f w)
        have heq : z = w := by
          by_contra hz'
          exact hz ((hf w).2 z hz' hne)
        simpa only [heq] using hz
      have hf_inj : Injective f := by
        intro x y hxy
        by_contra hne
        exact only_miss x (hxy.symm ▸ (hf y).2 x hne ((hxy ▸ (hf x).1).symm))
      let e : Equiv.Perm V := Equiv.ofBijective f ⟨hf_inj, Finite.surjective_of_injective hf_inj⟩
      let p : Equiv.Perm V := e.symm
      have hp (v : V) : f (p v) = v := e.apply_symm_apply v
      have hp_ne (v : V) : p v ≠ v := by
        simpa only [hp v] using ((hf (p v)).1).symm
      have hnot (v : V) : ¬ R v (p v) := by
        simpa only [hp v] using only_miss (p v)
      have hall (v w : V) (hw : w ≠ v) : R v w ↔ w ≠ p v := by
        constructor
        · rintro h rfl
          exact hnot v h
        · intro h
          simpa only [hp v] using (hf (p v)).2 w h (by simpa only [hp v] using hw)
      have hadj (v : V) : G.Adj (p v) v := by
        apply (hT.2 (p v) v (hp_ne v)).mpr
        intro h
        exact hnot v ⟨col v (p v), Relation.TransGen.single ⟨h, rfl⟩⟩
      have horbit (u v : V) : ∃ m : ℕ, ((p : V → V)^[m]) u = v := by
        by_contra hv
        let P : V → Prop := fun w => ∃ m : ℕ, ((p : V → V)^[m]) u = w
        obtain ⟨x, hx, hreach⟩ := proper_king P u v ⟨0, rfl⟩ hv
        have hpx : P (p x) := by
          obtain ⟨m, hm⟩ := hx
          exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm]⟩
        exact hnot x (hreach (p x) hpx (hp_ne x))
      have two_step {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
          (hc : col a b = col b c) : R a c :=
        ⟨col a b, Relation.TransGen.tail
          (Relation.TransGen.single ⟨hab, rfl⟩) ⟨hbc, hc.symm⟩⟩
      have hno_three (v : V) : p (p (p v)) ≠ v := by
        intro hv
        have ha := hadj v
        have hb := hadj (p v)
        have hc := hadj (p (p v))
        rw [hv] at hc
        apply hRainbow
        refine ⟨p (p v), p v, v, hb, ha, hc, ?_, ?_, ?_⟩
        · intro h
          exact hnot (p (p v)) (hv.symm ▸ two_step hb ha h)
        · intro h
          exact hnot (p v) (two_step ha hc h)
        · intro h
          exact hnot v (two_step hc hb h.symm)
      by_cases homit : ∃ k, ∀ v, col (p v) v ≠ k
      · exact h1 V G col hT hRainbow p hadj horbit hno_three hall homit
      · push Not at homit
        exact h2 V G col hT hRainbow p hadj horbit hno_three hall homit
  intro V _ _ G col hT
  by_cases h : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a
  · exact Or.inl h
  · exact Or.inr (king _ V rfl G col hT h)

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R3
