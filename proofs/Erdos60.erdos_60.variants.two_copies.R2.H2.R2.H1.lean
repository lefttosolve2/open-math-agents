import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R2_H2_R2

/-!
# Adding a vertex to a diameter-two host

The four-cycle-free bound is Lemma 2.3, equation (2.4), of Howe, Huffman,
Kohlmeyer and Kruer (https://hexagonmath.org/pdf/2611.00751v1). Here the
deleted host edges identify colors on their endpoints. The surviving colors
satisfy a pairwise orientation, and a four-cycle would be forced by any
vertex with two differently colored neighbors. Deleting one edge per copy
then gives the bound with an arbitrary number of four-cycles.
-/

open SimpleGraph

namespace Attachment

/-- Starting with a separate color for each vertex of T, making the
endpoints of D monochromatic costs at most one represented color per edge. -/
private theorem colors {V : Type*} [DecidableEq V] (T : Finset V) (D : Finset (Sym2 V)) :
    ∃ (S : Finset V) (f : V → Option V),
      (∀ x, x ∉ T → f x = none) ∧ (∀ x ∈ S, f x = some x) ∧
      (∀ x y, s(x,y) ∈ D → f x = f y) ∧ T.card ≤ D.card + S.card := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨T, fun x => if x ∈ T then some x else none, by simp, by simp, by simp, by simp⟩
  | @insert e D he ih =>
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨S, f, outside, reps, same, bound⟩ := ih
      have extend (g : Option V → Option V) (S' : Finset V)
          (gn : g none = none) (gr : ∀ x ∈ S', g (f x) = some x)
          (ge : g (f u) = g (f v)) (gs : S.card ≤ S'.card + 1) :
          ∃ (S' : Finset V) (f' : V → Option V),
            (∀ x, x ∉ T → f' x = none) ∧ (∀ x ∈ S', f' x = some x) ∧
            (∀ x y, s(x,y) ∈ insert s(u,v) D → f' x = f' y) ∧
            T.card ≤ (insert s(u,v) D).card + S'.card := by
        refine ⟨S', fun x => g (f x), fun x hx => (congrArg g (outside x hx)).trans gn,
          gr, ?_, ?_⟩
        · intro x y h
          rcases Finset.mem_insert.mp h with h | h
          · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ge
            · exact ge.symm
          · exact congrArg g (same x y h)
        · rw [Finset.card_insert_of_notMem he]
          omega
      by_cases eq : f u = f v
      · exact extend id S rfl reps eq (by omega)
      have merge (a : V) (b : Option V)
          (h : (if f u = some a then b else f u) = (if f v = some a then b else f v)) := by
        refine extend (fun c => if c = some a then b else c) (S.erase a) (by simp) ?_ h ?_
        · intro x hx
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
          simp [reps x hmem, hne]
        · by_cases ha : a ∈ S
          · have hc := Finset.card_erase_add_one ha
            omega
          · simp [Finset.erase_eq_of_notMem ha]
      cases hu : f u with
      | some a => exact merge a (f v) (by simp [hu])
      | none =>
        cases hv : f v with
        | none => exact (eq (hu.trans hv.symm)).elim
        | some a => exact merge a none (by simp [hu, hv])


/-- Two distinct vertices in a four-cycle-free graph have at most one common neighbor. -/
private theorem unique_neighbor {V : Type*} {G : SimpleGraph V}
    (free : (cycleGraph 4).Free G) {z w x y : V} (hw : w ≠ z)
    (hzx : G.Adj z x) (hzy : G.Adj z y) (hwx : G.Adj w x) (hwy : G.Adj w y) : x = y := by
  classical
  by_contra hxy
  let f : Fin 4 → V := ![z, x, w, y]
  have inj : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hzx.ne, hzy.ne, hwx.ne, hwy.ne, Ne.symm]
  apply free
  refine ⟨⟨⟨f, ?_⟩, inj⟩⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | exact hzx | exact hzx.symm | exact hzy | exact hzy.symm
    | exact hwx | exact hwx.symm | exact hwy | exact hwy.symm
    | exact False.elim ((by decide : ¬ _) h)

private theorem few_colors {V : Type*} (G : SimpleGraph V) (S : Finset V) (f : V → Option V)
    (reps : ∀ x ∈ S, f x = some x)
    (pair : ∀ {a b x y}, a ≠ b → f x = some a → f y = some b →
      (∃ u, G.Adj x u ∧ f u = some b) ∨ (∃ u, G.Adj y u ∧ f u = some a))
    (unique : ∀ {v x y a b c}, f v = some a → f x = some b → f y = some c →
      G.Adj v x → G.Adj v y → x = y) : S.card ≤ 2 := by
  classical
  let points (a b : V) := ∀ x, f x = some a → ∃ y, G.Adj x y ∧ f y = some b
  have orient {a b : V} (hne : a ≠ b) : points a b ∨ points b a := by
    by_cases h : points a b
    · exact Or.inl h
    · change ¬∀ x, f x = some a → ∃ y, G.Adj x y ∧ f y = some b at h
      obtain ⟨x, hx⟩ := Classical.not_forall.mp h
      have fx : f x = some a := by by_contra hn; exact hx (fun h => (hn h).elim)
      exact Or.inr fun y fy => (pair hne fx fy).resolve_left (fun p => hx (fun _ => p))
  have out {a b c : V} (ha : a ∈ S) (ab : points a b) (ac : points a c) : b = c := by
    obtain ⟨x, ax, fx⟩ := ab a (reps a ha)
    obtain ⟨y, ay, fy⟩ := ac a (reps a ha)
    obtain rfl := unique (reps a ha) fx fy ax ay
    exact Option.some.inj (fx.symm.trans fy)
  have chain {a b c : V} (ha : a ∈ S) (ab : points a b) (bc : points b c) : a = c := by
    obtain ⟨x, ax, fx⟩ := ab a (reps a ha)
    obtain ⟨y, xy, fy⟩ := bc x fx
    obtain rfl := unique fx (reps a ha) fy ax.symm xy
    exact Option.some.inj ((reps a ha).symm.trans fy)
  by_contra! many
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp many
  rcases orient hab with ab | ba
  · rcases orient hac with ac | ca
    · exact hbc (out ha ab ac)
    · exact hbc (chain hc ca ab).symm
  · rcases orient hbc with bc | cb
    · exact hac (out hb ba bc)
    · exact hac (chain hc cb ba).symm


/-- The attachment bound with no four-cycles. A retained common neighbor
cannot meet two vertices of the new neighborhood. -/
private theorem free_bound {V : Type*} [Fintype V] (G P : SimpleGraph V) (z : V)
    (free : (cycleGraph 4).Free G) (sub : G.deleteIncidenceSet z ≤ P)
    (diam : ∀ x y, x ≠ z → y ≠ z → x ≠ y →
      P.Adj x y ∨ ∃ w, w ≠ z ∧ P.Adj x w ∧ P.Adj y w) :
    G.edgeSet.ncard ≤ P.edgeSet.ncard + 2 := by
  classical
  let T := G.neighborFinset z
  let D := P.edgeFinset \ (G.deleteIncidenceSet z).edgeFinset
  obtain ⟨S, f, outside, reps, same, count⟩ := colors T D
  have neighbor {x a : V} (h : f x = some a) : G.Adj z x := by
    by_contra hn
    have ht : x ∉ T := by simpa [T] using hn
    simp [outside x ht] at h
  have edge {x y : V} (p : P.Adj x y) : G.Adj x y ∨ f x = f y := by
    by_cases g : G.Adj x y
    · exact Or.inl g
    · apply Or.inr
      apply same x y
      apply Finset.mem_sdiff.mpr
      refine ⟨mem_edgeFinset.mpr p, ?_⟩
      intro he
      exact g ((G.deleteIncidenceSet_le z) (mem_edgeFinset.mp he))
  have small : S.card ≤ 2 := by
    apply few_colors G S f reps
    · intro a b x y hab fx fy
      have xy : x ≠ y := by rintro rfl; exact hab (Option.some.inj (fx.symm.trans fy))
      have different : f x ≠ f y := by simpa [fx, fy] using hab
      have zx := neighbor fx
      have zy := neighbor fy
      rcases diam x y zx.ne.symm zy.ne.symm xy with p | ⟨w, hw, px, py⟩
      · exact Or.inl ⟨y, (edge p).resolve_right different, fy⟩
      · rcases edge px with gx | ex <;> rcases edge py with gy | ey
        · exact (xy (unique_neighbor free hw zx zy gx.symm gy.symm)).elim
        · exact Or.inl ⟨w, gx, ey.symm.trans fy⟩
        · exact Or.inr ⟨w, gy, ex.symm.trans fx⟩
        · exact (different (ex.trans ey.symm)).elim
    · intro v x y a b c fv fx fy vx vy
      exact unique_neighbor free (neighbor fv).ne.symm (neighbor fx) (neighbor fy) vx vy
  have delta : D.card + (G.deleteIncidenceSet z).edgeFinset.card = P.edgeFinset.card :=
    Finset.card_sdiff_add_card_eq_card (edgeFinset_mono sub)
  have degree : T.card = G.degree z := G.card_neighborFinset_eq_degree z
  have old := G.card_edgeFinset_deleteIncidenceSet z
  have enough := G.degree_le_card_edgeFinset z
  rw [OMA.R_Erdos60_erdos_60_variants_two_copies_R2.edgeCount,
    OMA.R_Erdos60_erdos_60_variants_two_copies_R2.edgeCount]
  omega

end Attachment

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R2_H2_R2.H1 := by
  classical
  intro n G P z sub diam
  let F := G.killCopies (cycleGraph 4)
  have free : (cycleGraph 4).Free F :=
    free_killCopies OMA.R_Erdos60_erdos_60_variants_two_copies_R2.cycleGraph_four_ne_bot
  have old : F.deleteIncidenceSet z ≤ P := by
    intro x y h
    obtain ⟨g, hx, hy⟩ := deleteIncidenceSet_adj.mp h
    exact sub (deleteIncidenceSet_adj.mpr ⟨killCopies_le_left g, hx, hy⟩)
  have ub := Attachment.free_bound F P z free old diam
  have del := le_card_edgeFinset_killCopies_add_copyCount (G := G) (H := cycleGraph 4)
  rw [← OMA.R_Erdos60_erdos_60_variants_two_copies_R2.edgeCount,
    ← OMA.R_Erdos60_erdos_60_variants_two_copies_R2.edgeCount] at del
  change G.edgeSet.ncard ≤ F.edgeSet.ncard + G.copyCount (cycleGraph 4) at del
  omega
