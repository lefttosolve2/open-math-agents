import OMAReductions.R_opg_arc_disjoint_out_branching_and_in_branching_R1

/-!
Move the in-root along a path avoiding the out-branching, or move the
out-root backwards along a path avoiding the in-branching. If neither
move is possible, every common-root pair at either endpoint supplies a
separating cut. Its arcs have distinct heads on the out-branching side
and distinct tails on the in-branching side. The cut size is at least
the assumed arc connectivity.
-/

namespace OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H2_R1

open OMA.S_opg_arc_disjoint_out_branching_and_in_branching
open Relation (ReflTransGen)

private theorem move_in_root_one {V : Type} {D : Digraph V} {B C : Set (V × V)}
    {a b : V} (hC : IsInBranching D a C) (hdis : Disjoint B C)
    (hab : D.Adj a b) (hfree : (a, b) ∉ B) :
    ∃ C', IsInBranching D b C' ∧ Disjoint B C' := by
  classical
  by_cases heq : a = b
  · exact ⟨C, heq ▸ hC, hdis⟩
  let C' : Set (V × V) := {p | p = (a, b) ∨ p ∈ C ∧ p.1 ≠ b}
  refine ⟨C', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases hp with rfl | ⟨hp, _⟩
    · exact hab
    · exact hC.1 p hp
  · intro x hx
    rcases hx with h | ⟨_, h⟩
    · exact heq (congrArg Prod.fst h).symm
    · exact h rfl
  · intro w hw
    by_cases hwa : w = a
    · subst w
      refine ⟨b, Or.inl rfl, ?_⟩
      intro y hy
      rcases hy with h | ⟨h, _⟩
      · exact congrArg Prod.snd h
      · exact (hC.2.1 y h).elim
    · obtain ⟨p, hp, huniq⟩ := hC.2.2.1 w hwa
      refine ⟨p, Or.inr ⟨hp, hw⟩, ?_⟩
      intro y hy
      rcases hy with h | ⟨h, _⟩
      · exact (hwa (congrArg Prod.fst h)).elim
      · exact huniq y h
  · intro w
    induction hC.2.2.2 w using ReflTransGen.head_induction_on with
    | refl => exact ReflTransGen.single (Or.inl rfl)
    | @head x y hxy _ ih =>
      by_cases hx : x = b
      · subst x
        exact .refl
      · exact ih.head (Or.inr ⟨hxy, hx⟩)
  · apply Set.disjoint_left.mpr
    intro p hp hnew
    rcases hnew with rfl | ⟨hold, _⟩
    · exact hfree hp
    · exact Set.disjoint_left.mp hdis hp hold

private theorem move_in_root {V : Type} {D : Digraph V} {B C : Set (V × V)}
    {u v : V} (hC : IsInBranching D u C) (hdis : Disjoint B C)
    (hp : ReflTransGen (fun x y => D.Adj x y ∧ (x, y) ∉ B) u v) :
    ∃ C', IsInBranching D v C' ∧ Disjoint B C' := by
  induction hp with
  | refl => exact ⟨C, hC, hdis⟩
  | tail _ he ih =>
    obtain ⟨C₀, hC₀, hd₀⟩ := ih
    exact move_in_root_one hC₀ hd₀ he.1 he.2

private theorem move_out_root {V : Type} {D : Digraph V} {B C : Set (V × V)}
    {u v : V} (hB : IsOutBranching D v B) (hdis : Disjoint B C)
    (hp : ReflTransGen (fun x y => D.Adj x y ∧ (x, y) ∉ C) u v) :
    ∃ B', IsOutBranching D u B' ∧ Disjoint B' C := by
  let E : Digraph V := ⟨fun x y => D.Adj y x⟩
  let Bᵣ : Set (V × V) := Prod.swap ⁻¹' B
  let Cᵣ : Set (V × V) := Prod.swap ⁻¹' C
  have hb : IsInBranching E v Bᵣ :=
    ⟨fun p h => hB.1 p.swap h, hB.2.1, hB.2.2.1, fun x => (hB.2.2.2 x).swap⟩
  have hd : Disjoint Cᵣ Bᵣ := Set.disjoint_left.mpr fun _ hc hb =>
    Set.disjoint_left.mp hdis hb hc
  have hr : ReflTransGen (fun x y => E.Adj x y ∧ (x, y) ∉ Cᵣ) v u := hp.swap
  obtain ⟨R, hR, hDR⟩ := move_in_root hb hd hr
  refine ⟨Prod.swap ⁻¹' R, ⟨fun p h => hR.1 p.swap h, hR.2.1, hR.2.2.1,
    fun x => (hR.2.2.2 x).swap⟩, ?_⟩
  apply Set.disjoint_left.mpr
  intro p hp hc
  have hc' : p.swap ∈ Cᵣ := by
    change p.swap.swap ∈ C
    simpa only [Prod.swap_swap] using hc
  exact Set.disjoint_left.mp hDR hc' hp

private theorem heads_injective {V : Type} {D : Digraph V} {B : Set (V × V)} {u : V}
    (hB : IsOutBranching D u B) : Set.InjOn Prod.snd B := by
  rintro ⟨a, x⟩ ha ⟨b, y⟩ hb (h : x = y)
  subst y
  by_cases hx : x = u
  · subst x
    exact (hB.2.1 a ha).elim
  · obtain ⟨_, _, unique⟩ := hB.2.2.1 x hx
    exact Prod.ext ((unique a ha).trans (unique b hb).symm) rfl

private theorem tails_injective {V : Type} {D : Digraph V} {C : Set (V × V)} {v : V}
    (hC : IsInBranching D v C) : Set.InjOn Prod.fst C := by
  rintro ⟨x, a⟩ ha ⟨y, b⟩ hb (h : x = y)
  subst y
  by_cases hx : x = v
  · subst x
    exact (hC.2.1 a ha).elim
  · obtain ⟨_, _, unique⟩ := hC.2.2.1 x hx
    exact Prod.ext rfl ((unique a ha).trans (unique b hb).symm)

private theorem separating_cut {V : Type} [Fintype V] {D : Digraph V} {w : ℕ}
    {F : Set (V × V)} {u v : V} {endpoint : V × V → V}
    (hstrong : IsArcStrong D w) (hinj : Set.InjOn endpoint F)
    (hblocked : ¬ ReflTransGen (fun x y => D.Adj x y ∧ (x, y) ∉ F) u v) :
    ∃ S : Set V, u ∈ S ∧ v ∉ S ∧
      let cut := {p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2}
      w ≤ cut.ncard ∧ cut ⊆ F ∧ Set.InjOn endpoint cut := by
  classical
  let S : Set V := {x | ReflTransGen (fun a b => D.Adj a b ∧ (a, b) ∉ F) u x}
  have hu : u ∈ S := .refl
  have hv : v ∉ S := hblocked
  let cut : Set (V × V) := {p | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2}
  have hsub : cut ⊆ F := by
    rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    by_contra hfree
    exact hb (ha.tail ⟨hab, hfree⟩)
  refine ⟨S, hu, hv, ?_, hsub, hinj.mono hsub⟩
  change w ≤ cut.ncard
  by_contra! hsmall
  have hcard : cut.toFinset.card < w := by
    rw [← Set.ncard_eq_toFinset_card']
    exact hsmall
  have hstay (x : V)
      (hpath : ReflTransGen (fun a b => D.Adj a b ∧ (a, b) ∉ cut.toFinset) u x) : x ∈ S := by
    induction hpath with
    | refl => exact hu
    | @tail a b _ hab ih =>
      by_contra hb
      exact hab.2 (Set.mem_toFinset.mpr (show (a, b) ∈ cut from ⟨ih, hb, hab.1⟩))
  exact hv (hstay v (hstrong cut.toFinset hcard u v))

/-- Root transfer in one layer after both one-sided rerooting routes are blocked by cuts. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V) (w : ℕ), k ≤ w →
    IsArcStrong D w →
    ∀ (m : ℕ) (label : V → ZMod m), 4 ≤ m → w ≤ m → Even m →
    (∀ x y, D.Adj x y → label y = label x + 1) →
    (∀ x, let d := {y | D.Adj x y}.ncard; w ≤ d ∧ d ≤ w + 1) →
    (∀ x, let d := {y | D.Adj y x}.ncard; w ≤ d ∧ d ≤ w + 1) →
    (∀ x, {y | D.Adj x y}.ncard + {y | D.Adj y x}.ncard ≤ 2 * w + 1) →
    (∀ x : V, ∃ B C : Set (V × V), IsOutBranching D x B ∧ IsInBranching D x C ∧ Disjoint B C) →
    ∀ u v : V, u ≠ v → label u = label v →
    (∀ B C, IsOutBranching D u B → IsInBranching D u C → Disjoint B C →
      ∃ S : Set V, u ∈ S ∧ v ∉ S ∧
        let cut := {p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2}
        w ≤ cut.ncard ∧ cut ⊆ B ∧ Set.InjOn Prod.snd cut) →
    (∀ B C, IsOutBranching D v B → IsInBranching D v C → Disjoint B C →
      ∃ S : Set V, u ∈ S ∧ v ∉ S ∧
        let cut := {p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2}
        w ≤ cut.ncard ∧ cut ⊆ C ∧ Set.InjOn Prod.fst cut) →
    ∃ B C : Set (V × V), IsOutBranching D u B ∧ IsInBranching D v C ∧ Disjoint B C

/-- Root transfer between different layers under the same separating-cut obstructions. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V) (w : ℕ), k ≤ w →
    IsArcStrong D w →
    ∀ (m : ℕ) (label : V → ZMod m), 4 ≤ m → w ≤ m → Even m →
    (∀ x y, D.Adj x y → label y = label x + 1) →
    (∀ x, let d := {y | D.Adj x y}.ncard; w ≤ d ∧ d ≤ w + 1) →
    (∀ x, let d := {y | D.Adj y x}.ncard; w ≤ d ∧ d ≤ w + 1) →
    (∀ x, {y | D.Adj x y}.ncard + {y | D.Adj y x}.ncard ≤ 2 * w + 1) →
    (∀ x : V, ∃ B C : Set (V × V), IsOutBranching D x B ∧ IsInBranching D x C ∧ Disjoint B C) →
    ∀ u v : V, label u ≠ label v →
    (∀ B C, IsOutBranching D u B → IsInBranching D u C → Disjoint B C →
      ∃ S : Set V, u ∈ S ∧ v ∉ S ∧
        let cut := {p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2}
        w ≤ cut.ncard ∧ cut ⊆ B ∧ Set.InjOn Prod.snd cut) →
    (∀ B C, IsOutBranching D v B → IsInBranching D v C → Disjoint B C →
      ∃ S : Set V, u ∈ S ∧ v ∉ S ∧
        let cut := {p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2}
        w ≤ cut.ncard ∧ cut ⊆ C ∧ Set.InjOn Prod.fst cut) →
    ∃ B C : Set (V × V), IsOutBranching D u B ∧ IsInBranching D v C ∧ Disjoint B C

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1.H2 := by
  classical
  rintro ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
  refine ⟨max k₁ k₂, ?_⟩
  rintro V _ D w hw hstrong ⟨⟨m, label, hm, hwm, heven, hstep⟩, hout, hin, hsum⟩ pairs u v hne
  by_cases hu : ∃ B C, IsOutBranching D u B ∧ IsInBranching D u C ∧ Disjoint B C ∧
      ReflTransGen (fun x y => D.Adj x y ∧ (x, y) ∉ B) u v
  · obtain ⟨B, C, hB, hC, hd, hp⟩ := hu
    obtain ⟨C', hc', hd'⟩ := move_in_root hC hd hp
    exact ⟨B, C', hB, hc', hd'⟩
  by_cases hv : ∃ B C, IsOutBranching D v B ∧ IsInBranching D v C ∧ Disjoint B C ∧
      ReflTransGen (fun x y => D.Adj x y ∧ (x, y) ∉ C) u v
  · obtain ⟨B, C, hB, hC, hd, hp⟩ := hv
    obtain ⟨B', hb', hd'⟩ := move_out_root hB hd hp
    exact ⟨B', C, hb', hC, hd'⟩
  have hcutsB (B C : Set (V × V)) (hB : IsOutBranching D u B) (hC : IsInBranching D u C)
      (hd : Disjoint B C) := separating_cut hstrong (heads_injective hB)
        (fun hp => hu ⟨B, C, hB, hC, hd, hp⟩)
  have hcutsC (B C : Set (V × V)) (hB : IsOutBranching D v B) (hC : IsInBranching D v C)
      (hd : Disjoint B C) := separating_cut hstrong (tails_injective hC)
        (fun hp => hv ⟨B, C, hB, hC, hd, hp⟩)
  by_cases hl : label u = label v
  · exact h₁ V D w ((le_max_left _ _).trans hw) hstrong m label hm hwm heven hstep
      hout hin hsum pairs u v hne hl hcutsB hcutsC
  · exact h₂ V D w ((le_max_right _ _).trans hw) hstrong m label hm hwm heven hstep
      hout hin hsum pairs u v hl hcutsB hcutsC

end OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R1_H2_R1
