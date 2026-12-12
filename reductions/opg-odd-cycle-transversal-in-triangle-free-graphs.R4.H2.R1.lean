import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R4

/-!
A vertex separation of order at most one lets the two parts use independent
edge-deletion certificates. Reverse one bipartition when necessary to align
at the common vertex. Both parts fit the original quadratic budget even
when they overlap at that vertex. The remaining cases separate graphs by
whether they contain a four-cycle.
-/

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R4_H2_R1

open SimpleGraph Finset

private theorem even_walk {V : Type} {G : SimpleGraph V} (f : V → Bool)
    (hf : ∀ ⦃x y⦄, G.Adj x y → f x ≠ f y) {x y : V} (p : G.Walk x y) :
    Even p.length ↔ f x = f y := by
  induction p with
  | nil => simp
  | @cons x z y h p ih =>
    have hne : f x ≠ f z := hf h
    rw [Walk.length_cons, Nat.even_add_one, ih]
    cases hx : f x <;> cases hz : f z <;> cases hy : f y <;> simp_all

private theorem quadratic_budget {a b m n : ℕ} (hm : m ≤ 1) (ha : a < n)
    (hb : b < n) (hn : a + b = n + m) : (a : ℝ)^2 + (b : ℝ)^2 ≤ (n : ℝ)^2 := by
  have he : (a : ℝ) + b = (n : ℝ) + m := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos m with rfl | hp
  · push_cast at he
    have hab : 0 ≤ (a : ℝ) * b := by positivity
    nlinarith [congrArg (fun x : ℝ => x^2) he]
  · have h1 : m = 1 := by omega
    have ha' : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
    have hb' : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    rw [h1, Nat.cast_one] at he
    have hprod := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
    nlinarith [sq_nonneg ((a : ℝ) - b), sub_nonneg.mpr ha', sub_nonneg.mpr hb',
      congrArg (fun x : ℝ => x^2) he]

private theorem glue {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) (hu : A ∪ B = univ) (hi : (A ∩ B).card ≤ 1)
    (hA : A ≠ univ) (hB : B ≠ univ)
    (hside : ∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))
    (SA : Finset (Sym2 A)) (fA : A → Bool)
    (hSA : (SA.card : ℝ) ≤ (Fintype.card A : ℝ)^2 / 25)
    (hfA : ∀ x y : A, (G.induce (A : Set V)).Adj x y → fA x = fA y → s(x,y) ∈ SA)
    (SB : Finset (Sym2 B)) (fB : B → Bool)
    (hSB : (SB.card : ℝ) ≤ (Fintype.card B : ℝ)^2 / 25)
    (hfB : ∀ x y : B, (G.induce (B : Set V)).Adj x y → fB x = fB y → s(x,y) ∈ SB) :
    ∃ S : Finset (Sym2 V), ∃ f : V → Bool, (S.card : ℝ) ≤ (Fintype.card V : ℝ)^2 / 25 ∧
      ∀ x y, G.Adj x y → f x = f y → s(x,y) ∈ S := by
  classical
  have halign : ∃ flip : Bool, ∀ x (hx : x ∈ A) (hy : x ∈ B),
      (if flip then !fB ⟨x,hy⟩ else fB ⟨x,hy⟩) = fA ⟨x,hx⟩ := by
    by_cases hn : (A ∩ B).Nonempty
    · obtain ⟨v,hv⟩ := hn
      obtain ⟨hva,hvb⟩ := mem_inter.mp hv
      have unique (x : V) (hx : x ∈ A ∩ B) : x = v := (card_le_one.mp hi) x hx v hv
      have hex : ∃ flip : Bool, (if flip then !fB ⟨v,hvb⟩ else fB ⟨v,hvb⟩) = fA ⟨v,hva⟩ := by
        cases fA ⟨v,hva⟩ <;> cases fB ⟨v,hvb⟩
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
      obtain ⟨flip,hflip⟩ := hex
      refine ⟨flip, fun x hx hy => ?_⟩
      have he := unique x (mem_inter.mpr ⟨hx,hy⟩)
      subst x
      exact hflip
    · exact ⟨false, fun x hx hy => (hn ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩).elim⟩
  obtain ⟨flip,hflip⟩ := halign
  let gB (x : B) := if flip then !fB x else fB x
  have hcover (x : V) : x ∈ A ∨ x ∈ B := by rw [← mem_union, hu]; exact mem_univ _
  let f (x : V) := if hx : x ∈ A then fA ⟨x,hx⟩ else gB ⟨x,(hcover x).resolve_left hx⟩
  have fa (x : V) (hx : x ∈ A) : f x = fA ⟨x,hx⟩ := dif_pos hx
  have fb (x : V) (hx : x ∈ B) : f x = gB ⟨x,hx⟩ := by
    by_cases hx' : x ∈ A
    · exact (fa x hx').trans (hflip x hx' hx).symm
    · exact dif_neg hx'
  let DA := SA.image (Sym2.map (Subtype.val : A → V))
  let DB := SB.image (Sym2.map (Subtype.val : B → V))
  refine ⟨DA ∪ DB, f, ?_, ?_⟩
  · have hc := card_union_add_card_inter A B
    rw [hu, card_univ] at hc
    have hltA : A.card < Fintype.card V := by
      rw [← card_univ]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hA⟩)
    have hltB : B.card < Fintype.card V := by
      rw [← card_univ]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hB⟩)
    have hq := quadratic_budget hi hltA hltB hc.symm
    simp only [Fintype.card_coe] at hSA hSB
    have hle : (DA ∪ DB).card ≤ SA.card + SB.card :=
      (card_union_le DA DB).trans (Nat.add_le_add card_image_le card_image_le)
    have hler : ((DA ∪ DB).card : ℝ) ≤ (SA.card : ℝ) + SB.card := by exact_mod_cast hle
    linarith
  · intro x y hxy hfx
    rcases hside x y hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · have he : fA ⟨x,hx⟩ = fA ⟨y,hy⟩ := (fa x hx).symm.trans (hfx.trans (fa y hy))
      exact mem_union_left _ (mem_image.mpr ⟨_,hfA ⟨x,hx⟩ ⟨y,hy⟩ hxy he,rfl⟩)
    · have he : gB ⟨x,hx⟩ = gB ⟨y,hy⟩ := (fb x hx).symm.trans (hfx.trans (fb y hy))
      have he' : fB ⟨x,hx⟩ = fB ⟨y,hy⟩ := by
        cases flip <;> simpa [gB] using he
      exact mem_union_right _ (mem_image.mpr ⟨_,hfB ⟨x,hx⟩ ⟨y,hy⟩ hxy he',rfl⟩)

/-- The graph has a four-cycle and no proper vertex separation of order at most one. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ A B : Finset V, A ∪ B = univ → (A ∩ B).card ≤ 1 →
      (∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) → A = univ ∨ B = univ) →
    (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 4) →
    ∃ (S : Finset (Sym2 V)) (f : V → Bool), (S.card : ℝ) ≤ (Fintype.card V : ℝ)^2 / 25 ∧
      ∀ x y, G.Adj x y → f x = f y → s(x,y) ∈ S

/-- The graph has no four-cycle and no proper vertex separation of order at most one. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ A B : Finset V, A ∪ B = univ → (A ∩ B).card ≤ 1 →
      (∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) → A = univ ∨ B = univ) →
    (¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 4) →
    ∃ (S : Finset (Sym2 V)) (f : V → Bool), (S.card : ℝ) ≤ (Fintype.card V : ℝ)^2 / 25 ∧
      ∀ x y, G.Adj x y → f x = f y → s(x,y) ∈ S

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R4.H2 := by
  classical
  intro h₁ h₂
  have assemble : ∀ n : ℕ, ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V), G.CliqueFree 3 →
      ∃ (S : Finset (Sym2 V)) (f : V → Bool), (S.card : ℝ) ≤ (Fintype.card V : ℝ)^2 / 25 ∧
        ∀ x y, G.Adj x y → f x = f y → s(x,y) ∈ S := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro V _ hcard G hG
      by_cases hsep : ∀ A B : Finset V, A ∪ B = univ → (A ∩ B).card ≤ 1 →
          (∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) → A = univ ∨ B = univ
      · by_cases hc : ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 4
        · exact h₁ V G hG hsep hc
        · exact h₂ V G hG hsep hc
      · push Not at hsep
        obtain ⟨A,B,hu,hi,hsides,hA,hB⟩ := hsep
        have proper (C : Finset V) (hC : C ≠ univ) : Fintype.card C < n := by
          rw [Fintype.card_coe, ← hcard, ← card_univ]
          exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hC⟩)
        have induced (C : Finset V) : (G.induce (C : Set V)).CliqueFree 3 :=
          (cliqueFree_induce_iff G (C : Set V) 3).mpr (fun t _ ht => hG t ht)
        obtain ⟨SA,fA,hSA,hfA⟩ := ih _ (proper A hA) A rfl (G.induce (A : Set V)) (induced A)
        obtain ⟨SB,fB,hSB,hfB⟩ := ih _ (proper B hB) B rfl (G.induce (B : Set V)) (induced B)
        exact glue G A B hu hi hA hB hsides SA fA hSA hfA SB fB hSB hfB
  intro V _ G hG _
  obtain ⟨S,f,hcard,hmono⟩ := assemble (Fintype.card V) V rfl G hG
  have hcolor : ∀ ⦃x y : V⦄, (G.deleteEdges (S : Set (Sym2 V))).Adj x y → f x ≠ f y := by
    intro x y h he
    have hh := (deleteEdges_adj.mp h)
    exact hh.2 (hmono x y hh.1 he)
  exact ⟨S, hcard, fun v p _ => (even_walk f (fun {_ _} h => hcolor h) p).mpr rfl⟩

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R4_H2_R1
