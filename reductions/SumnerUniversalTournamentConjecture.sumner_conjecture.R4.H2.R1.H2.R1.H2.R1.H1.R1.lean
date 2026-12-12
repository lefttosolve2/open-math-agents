import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.Hall.Finite

/-!
# Attaching source leaves at distinct parents

A set of candidate parents that violates Hall must dominate every unused
vertex outside its candidate union. The outdegree cap then bounds its own
internal tournament degrees.
-/

open Finset Digraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H2_R1

/-
Six distinct parents of source leaves suffice under the outdegree cap n+1.
At the boundary with five parents, one outgoing core arc to a non-parent
also suffices. H1 is the general Hall bound for a prescribed core embedding.
H2 retains the residual tree configurations. The two negative criteria omitted
from H2 already imply embedding in their positive cases, by the parent reductions.
-/
-- Credit: @magnusbjorklof

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H2_R1_H1_R1

private theorem attach (matching : ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (G : Digraph V) [DecidableRel G.Adj], G.IsTournament →
    ∀ n d : ℕ, 2 ≤ n → Fintype.card V = 2*n-2 → (∀ v, #{u | G.Adj v u} ≤ n-2+d) →
    ∀ C : Finset V, C.card + Fintype.card I = n → ∀ p : I ↪ V, (∀ i, p i ∈ C) →
      (2*d ≤ Fintype.card I ∨
      (2*d = Fintype.card I + 1 ∧ ∃ i v, v ∈ C ∧ v ∉ univ.map p ∧ G.Adj (p i) v)) →
    ∃ g : I → V, Function.Injective g ∧ ∀ i, g i ∉ C ∧ G.Adj (g i) (p i)) {n d : ℕ} (hn : 2 ≤ n)
    (ih : ∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (tree : IsOrientedTree D) (S : Finset W)
    (hs : 0 < S.card) (hsn : S.card < n) (par : ↥S ↪ ↥(Sᶜ : Finset W)) (source : ∀ l : S, ∀ w, ¬ D.Adj w l.1)
    (unique : ∀ l : S, ∀ w, D.Adj l.1 w → w = (par l).1)
    (enough : 2*d ≤ S.card ∨ (2*d = S.card+1 ∧
      ∃ (l : S) (v : ↥(Sᶜ : Finset W)), (∀ i, par i ≠ v) ∧ D.Adj (par l).1 v.1))
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (size : Fintype.card V = 2*n-2) (tourn : G.IsTournament)
    (cap : ∀ v, #{u | G.Adj v u} ≤ n-2+d) : Embeds D G := by
  classical
  let A := Sᶜ
  have cardA : A.card = n-S.card := by rw [show A = Sᶜ from rfl, card_compl, hW]
  obtain ⟨f0,inj0⟩ := embeds_induced_forest_of_ih ih tree (A := A) (by omega) (by omega) tourn
    (U := univ) (by simp [size]; omega) (by simp [size]; omega)
  let f : A ↪ V := ⟨fun a => (f0 a).1,fun _ _ h => inj0 (Subtype.ext h)⟩
  let C := univ.map f
  have hC (a : A) : f a ∈ C := mem_map.mpr ⟨a,mem_univ _,rfl⟩
  obtain ⟨g,inj,hit⟩ := matching G tourn n d hn size cap C (by
    simp only [C,card_map,card_univ,Fintype.card_coe]; omega)
    (par.trans f) (fun l => hC (par l)) (by
      rcases enough with many | ⟨border,l,v,notPar,edge⟩
      · exact Or.inl (by simpa using many)
      refine Or.inr ⟨by simpa using border,l,f v,hC v,?_,?_⟩
      · intro hv
        obtain ⟨i,_,he⟩ := mem_map.mp hv
        exact notPar i (f.injective he)
      · exact f0.map_adj' (u := par l) (v := v) edge)
  let F (w : W) := if h : w ∈ S then g ⟨w,h⟩ else f ⟨w,mem_compl.mpr h⟩
  have atLeaf (l : S) : F l.1 = g l := dif_pos l.2
  have atCore (a : A) : F a.1 = f a := dif_neg (mem_compl.mp a.2)
  refine ⟨⟨F,?_⟩,?_⟩
  · intro a b edge
    by_cases ha : a ∈ S
    · let l : S := ⟨a,ha⟩
      have hb := unique l b edge
      change G.Adj (F l.1) (F b)
      rw [hb,atLeaf,atCore]
      exact (hit l).2
    · have hb : b ∉ S := fun h => source ⟨b,h⟩ a edge
      change G.Adj (F a) (F b)
      rw [atCore ⟨a,mem_compl.mpr ha⟩,atCore ⟨b,mem_compl.mpr hb⟩]
      exact f0.map_adj' (u := ⟨a,mem_compl.mpr ha⟩) (v := ⟨b,mem_compl.mpr hb⟩) edge
  · intro a b eq
    change F a = F b at eq
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · exact congrArg Subtype.val (inj ((atLeaf ⟨a,ha⟩).symm.trans (eq.trans (atLeaf ⟨b,hb⟩))))
    · have h := (atLeaf ⟨a,ha⟩).symm.trans (eq.trans (atCore ⟨b,mem_compl.mpr hb⟩))
      exact ((hit ⟨a,ha⟩).1 (h ▸ hC ⟨b,mem_compl.mpr hb⟩)).elim
    · have h := (atLeaf ⟨b,hb⟩).symm.trans (eq.symm.trans (atCore ⟨a,mem_compl.mpr ha⟩))
      exact ((hit ⟨b,hb⟩).1 (h ▸ hC ⟨a,mem_compl.mpr ha⟩)).elim
    · exact congrArg Subtype.val (f.injective
        ((atCore ⟨a,mem_compl.mpr ha⟩).symm.trans (eq.trans (atCore ⟨b,mem_compl.mpr hb⟩))))

def H1 : Prop :=
  ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (G : Digraph V) [DecidableRel G.Adj], G.IsTournament →
    ∀ n d : ℕ, 2 ≤ n → Fintype.card V = 2*n-2 → (∀ v, #{u | G.Adj v u} ≤ n-2+d) →
    ∀ C : Finset V, C.card + Fintype.card I = n → ∀ p : I ↪ V, (∀ i, p i ∈ C) →
      (2*d ≤ Fintype.card I ∨
      (2*d = Fintype.card I + 1 ∧ ∃ i v, v ∈ C ∧ v ∉ univ.map p ∧ G.Adj (p i) v)) →
    ∃ g : I → V, Function.Injective g ∧ ∀ i, g i ∉ C ∧ G.Adj (g i) (p i)

def H2 : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
  (∀ m, 2 ≤ m → m < n →
  ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
  Fintype.card W = m → IsOrientedTree D →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
  Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
  ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
  Fintype.card W = n → IsOrientedTree D →
  ∀ L : Finset W, (∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1) →
  4 < L.card → n + 4 ≤ 3 * L.card → 5 ≤ n - L.card → 7 ≤ L.card →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
  Fintype.card V = 2 * n - 2 → G.IsTournament →
  (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
  (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
  (∀ x : V, #{u | G.Adj x u} ≤ n + 1) → (∃ x : V, #{u | G.Adj x u} + 4 < n) →
  (¬ ∃ (S : Finset W) (p : S ↪ ↥(Sᶜ : Finset W)), 0 < S.card ∧ S.card < n ∧
    (∀ l : S, ∀ w, ¬ D.Adj w l.1) ∧ (∀ l : S, ∀ w, D.Adj l.1 w → w = (p l).1) ∧
    (6 ≤ S.card ∨ (S.card = 5 ∧ ∃ (l : S) (v : ↥(Sᶜ : Finset W)),
      (∀ i, p i ≠ v) ∧ D.Adj (p l).1 v.1))) →
  Embeds D G

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro matchFree rest n hn ih W _ _ D _ hW tree L leaf h4 share core h7 V _ _ G _ size tourn strong _ _ cap low
  classical
  apply Classical.byContradiction
  intro no
  apply no
  apply rest n hn ih D hW tree L leaf h4 share core h7 G size tourn strong cap low
  rintro ⟨S,par,hs,hsn,source,unique,many⟩
  apply no
  refine attach (matching := @matchFree) (d := 3) (by omega) ih D hW tree S hs hsn par source unique ?_ G size tourn ?_
  · rcases many with six | ⟨five,extra⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega,extra⟩
  · intro v
    have := cap v
    omega

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H2_R1_H2_R1_H1_R1
